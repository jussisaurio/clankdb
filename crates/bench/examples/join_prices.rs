//! Compare complete cached-query times with both competing plans on warm pages.
//! cargo run --release -p clank-bench --example join_prices
use clank::{optimizer::JoinCosts, vfs::SimVfs, Database, Options, ScanPolicy, Value};
use std::sync::Arc;
use std::time::Instant;

#[derive(Debug, Clone, Copy)]
enum Mode {
    Hash,
    Probe,
    Model,
}

impl ScanPolicy for Mode {
    fn join_costs(&self) -> JoinCosts {
        let costs = JoinCosts::default();
        match self {
            Self::Hash => JoinCosts { build_row: 0, ..costs },
            Self::Probe => JoinCosts { build_row: u64::MAX, ..costs },
            Self::Model => costs,
        }
    }
}

fn main() -> clank::Result<()> {
    println!("right,mode,key,left,median_ns");
    for size in [1000_i64, 10000, 50000] {
        for mode in [Mode::Hash, Mode::Probe, Mode::Model] {
            let db = Database::open_with(
                Arc::new(SimVfs::new()),
                Options { scan_policy: Some(Arc::new(mode)), ..Options::default() },
            )?;
            let mut c = db.connect();
            c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, g INTEGER, v INTEGER)")?;
            c.execute("BEGIN")?;
            let permute = |i: i64| i * 7919 % size;
            for i in 0..size {
                c.execute_with("INSERT INTO t VALUES(?,?,?)", &[i.into(), permute(i).into(), i.into()])?;
            }
            c.execute("COMMIT")?;
            c.execute("CREATE INDEX iv ON t(v)")?;
            for key in ["id", "v"] {
                let sql = format!("SELECT b.g FROM t a JOIN t b ON a.g=b.{key} WHERE a.id<?");
                for n in [2, 8, 32, 64, 128, 256, 512, 1024, 2048, 4096] {
                    if n > size {
                        continue;
                    }
                    let want: Vec<_> = (0..n).map(|i| vec![Value::Int(permute(permute(i)))]).collect();
                    assert_eq!(c.query(&sql, &[n.into()])?.rows, want);
                    let mut times = [0; 9];
                    for t in &mut times {
                        #[expect(clippy::disallowed_methods, reason = "benchmark driver clock")]
                        let start = Instant::now();
                        let result = c.query(&sql, &[n.into()])?;
                        *t = start.elapsed().as_nanos();
                        assert_eq!(result.rows, want);
                    }
                    times.sort_unstable();
                    println!("{size},{mode:?},{key},{n},{}", times[4]);
                }
            }
        }
    }
    Ok(())
}
