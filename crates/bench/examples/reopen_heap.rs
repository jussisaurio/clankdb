//! cargo run --release -p clank-bench --example reopen_heap -- 131072 8
//! Arguments are total rows (power of two >= 256), cache frames,
//! optional peak heap limit, and optional indexed WAL page traffic limit.
//! Both limits are in bytes. Page traffic counts completed VFS reads and
//! writes on the page file during open, independent of physical I/O.
//! Hold row count and 512-byte payloads fixed while growing transactions.
//! Each open runs in a new process. The kernel cache is uncontrolled.
//! Measure requested Rust heap bytes on all threads relative to startup,
//! excluding allocator overhead, temporary realloc copies, stacks and RSS.
#![deny(unsafe_code)]
#![expect(clippy::disallowed_methods, reason = "benchmark driver: files and child processes")]

#[path = "../src/bin/clank-bench/measure.rs"]
pub mod measure;
use clank::{
    pages::PAGE_FILE,
    vfs::{DatabaseLock, StdVfs, VFile, Vfs},
    Database, Options, Value,
};
use std::io;
use std::path::Path;
use std::process::Command;
use std::sync::{
    atomic::{AtomicBool, AtomicU64, Ordering::Relaxed},
    Arc,
};

#[global_allocator]
static ALLOC: measure::Counting<true> = measure::Counting;

// Each probe owns a fresh process. Snapshot the counters before any queries.
static READ: AtomicU64 = AtomicU64::new(0);
static WRITTEN: AtomicU64 = AtomicU64::new(0);

// A scan could give the right answers even if recovery lost the index.
// Observe that it exists among eligible paths without forcing its use.
static SAW_INDEX: AtomicBool = AtomicBool::new(false);
#[derive(Debug)]
struct ObserveIndex;
impl clank::ScanPolicy for ObserveIndex {
    fn use_index(&self, _: u32, _: u32, columns: &[usize]) -> bool {
        if columns == [1] {
            SAW_INDEX.store(true, Relaxed);
        }
        true
    }
}

struct PageFile(Arc<dyn VFile>);

impl VFile for PageFile {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.0.read_at(off, buf)?;
        READ.fetch_add(n as u64, Relaxed);
        Ok(n)
    }
    fn write_at(&self, off: u64, data: &[u8]) -> io::Result<()> {
        self.0.write_at(off, data)?;
        WRITTEN.fetch_add(data.len() as u64, Relaxed);
        Ok(())
    }
    fn len(&self) -> io::Result<u64> {
        self.0.len()
    }
    fn sync(&self) -> io::Result<()> {
        self.0.sync()
    }
}

fn count_pages(name: &str, file: Arc<dyn VFile>) -> Arc<dyn VFile> {
    if name == PAGE_FILE {
        Arc::new(PageFile(file))
    } else {
        file
    }
}

struct CountingVfs(StdVfs);

impl Vfs for CountingVfs {
    fn lock_database(&self) -> io::Result<DatabaseLock> {
        self.0.lock_database()
    }
    fn open(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        Ok(count_pages(name, self.0.open(name)?))
    }
    fn create(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        Ok(count_pages(name, self.0.create(name)?))
    }
    fn create_new(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        Ok(count_pages(name, self.0.create_new(name)?))
    }
    fn exists(&self, name: &str) -> bool {
        self.0.exists(name)
    }
    fn remove(&self, name: &str) -> io::Result<()> {
        self.0.remove(name)
    }
    fn list(&self) -> io::Result<Vec<String>> {
        self.0.list()
    }
    fn sync_dir(&self) -> io::Result<()> {
        self.0.sync_dir()
    }
}

fn payload(i: i64) -> Value {
    Value::Text(vec![b'a' + (i % 26) as u8; 512])
}

fn open(path: &Path, pool_pages: usize) -> clank::Result<(Database, clank::OpenInfo)> {
    Database::open_info(
        Arc::new(CountingVfs(StdVfs::new(path)?)),
        Options {
            pool_pages,
            checkpoint_bytes: u64::MAX,
            scan_policy: Some(Arc::new(ObserveIndex)),
            ..Options::default()
        },
    )
}

fn probe(
    path: &Path,
    rows: i64,
    frames: usize,
    batch: i64,
    stage: &str,
    limit: usize,
    page_limit: usize,
) -> clank::Result<()> {
    let before = measure::LIVE.load(Relaxed);
    measure::PEAK.store(before, Relaxed);
    let (db, info) = open(path, frames)?;
    let live = measure::LIVE.load(Relaxed).saturating_sub(before);
    let peak = measure::PEAK.load(Relaxed).saturating_sub(before);

    let read = READ.load(Relaxed);
    let written = WRITTEN.load(Relaxed);
    // Each DDL statement is its own epoch.
    let epochs = match stage {
        "wal" => rows / batch + 1,
        "indexed_wal" => 3,
        "checkpoint" | "indexed" => 0,
        _ => panic!("unknown stage"),
    };
    assert_eq!(info.replayed_records, epochs as u64);
    let mut c = db.connect();
    let sum = Value::Int(rows * (rows - 1) / 2);
    assert_eq!(
        c.query("SELECT count(*),sum(id),sum(g) FROM t", &[])?.rows,
        vec![vec![Value::Int(rows), sum.clone(), sum]]
    );
    for id in [0, rows / 2 + 1, rows - 1] {
        let g = id * 7919 % rows;
        let got = c.query("SELECT id,payload FROM t WHERE g=?", &[g.into()])?;
        assert_eq!(got.rows, vec![vec![Value::Int(id), payload(id)]]);
    }
    println!("{stage},{rows},{batch},{frames},{},{live},{peak},{read},{written}", info.replayed_records);
    if stage == "indexed_wal" && page_limit != usize::MAX {
        assert!(SAW_INDEX.load(Relaxed), "missing index on g");
        assert!(written > 0, "no page writes observed, use fewer frames for the traffic gate");
        let bytes = read + written;
        assert!(bytes <= page_limit as u64, "indexed WAL replay used {bytes} page bytes, limit {page_limit}");
    }
    assert!(peak <= limit, "{stage} open exceeded {limit} bytes for {batch} rows per transaction");
    Ok(())
}

fn prepare(path: &Path, rows: i64, batch: i64, indexed: bool) -> clank::Result<()> {
    let (db, _) = open(path, 32)?;
    let mut c = db.connect();
    c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, g INTEGER, payload TEXT)")?;
    if indexed {
        // Scattered keys amplify repeated index maintenance per decoder
        // batch. Creating the index only after loading misses that cost.
        c.execute("CREATE INDEX ix ON t(g)")?;
    }
    let sql = format!("INSERT INTO t VALUES {}", vec!["(?,?,?)"; 256].join(","));
    for first in (0..rows).step_by(batch as usize) {
        c.execute("BEGIN")?;
        for start in (first..first + batch).step_by(256) {
            let params: Vec<_> =
                (start..start + 256).flat_map(|i| [Value::Int(i), Value::Int(i * 7919 % rows), payload(i)]).collect();
            c.execute_with(&sql, &params)?;
        }
        c.execute("COMMIT")?;
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let mut number = |default: usize| args.next().map_or(default, |n| n.to_str().unwrap().parse().expect("number"));
    let n = number(32768);
    let frames = number(8);
    let limit = number(usize::MAX);
    let page_limit = number(usize::MAX);
    assert!((256..=1 << 30).contains(&n) && n.is_power_of_two());
    let n = n as i64;
    if let Some(stage) = args.next() {
        let batch = args.next().unwrap();
        let path = args.next().unwrap();
        return Ok(probe(
            Path::new(&path),
            n,
            frames,
            batch.to_str().unwrap().parse()?,
            stage.to_str().unwrap(),
            limit,
            page_limit,
        )?);
    }

    println!("stage,rows,rows_per_txn,frames,replayed,live_bytes,peak_bytes,page_read_bytes,page_written_bytes");
    let path = std::env::temp_dir().join(format!("clank-reopen-{}", std::process::id()));
    let batches = std::iter::successors(Some(256i64), |&b| (b < n).then(|| (b * 4).min(n)));
    for (batch, indexed) in batches.map(|b| (b, false)).chain([(n, true)]) {
        // Exclusive creation avoids reusing or deleting another process's data.
        std::fs::create_dir(&path)?;
        let run = |stage: &str| -> std::io::Result<()> {
            let status = Command::new(std::env::current_exe()?)
                .args([n.to_string(), frames.to_string(), limit.to_string(), page_limit.to_string()])
                .arg(stage)
                .arg(batch.to_string())
                .arg(&path)
                .status()?;
            if !status.success() {
                return Err(std::io::Error::other(format!("{stage} failed: {status}")));
            }
            Ok(())
        };
        let result = (|| -> Result<(), Box<dyn std::error::Error>> {
            prepare(&path, n, batch, indexed)?;
            if indexed {
                run("indexed_wal")?;
                return Ok(());
            }
            run("wal")?;
            if batch == n {
                open(&path, 32)?.0.checkpoint()?;
                run("checkpoint")?;
                let (db, _) = open(&path, 32)?;
                db.connect().execute("CREATE INDEX ix ON t(g)")?;
                db.checkpoint()?;
                drop(db);
                run("indexed")?;
            }
            Ok(())
        })();
        std::fs::remove_dir_all(&path)?;
        result?;
    }
    Ok(())
}
