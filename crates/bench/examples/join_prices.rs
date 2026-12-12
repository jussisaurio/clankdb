//! Compare complete cached-query times with both competing plans at a chosen frame capacity.
//! cargo run --release -p clank-bench --example join_prices -- 8 shuffled
//! Arguments are pool frames and left key order (shuffled, ordered or repeated).
//! Keep every median on stdout. Report the ratio to the faster forced
//! alternative on stderr. Timing noise can put this ratio below one.
use clank::{
    optimizer::{JoinInputs, JoinWork},
    vfs::SimVfs,
    Database, Options, ScanPolicy, Value,
};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::Instant;

#[derive(Debug, Clone, Copy)]
enum Mode {
    Hash,
    Probe,
    Model,
}

impl ScanPolicy for Mode {
    fn join_cost(&self, _input: JoinInputs, work: JoinWork) -> u128 {
        match self {
            Self::Model => unreachable!("model uses the default planner"),
            Self::Hash => u128::from(work != JoinWork::Build),
            Self::Probe => u128::from(work == JoinWork::Build),
        }
    }
}

fn main() -> clank::Result<()> {
    let pool_pages = std::env::args().nth(1).map_or(Options::default().pool_pages, |s| s.parse().expect("frame count"));
    eprintln!("pool_pages={pool_pages}");
    let order = std::env::args().nth(2).unwrap_or_else(|| "shuffled".to_owned());
    let stride = match order.as_str() {
        "shuffled" => 7919,
        "ordered" => 1,
        "repeated" => 0,
        _ => panic!("expected shuffled, ordered or repeated"),
    };
    let mut best = BTreeMap::new();
    let mut ratios = Vec::new();
    println!("right,mode,key,left,median_ns");
    for size in [1000_i64, 10000, 50000] {
        for mode in [Mode::Hash, Mode::Probe, Mode::Model] {
            let db = Database::open_with(
                Arc::new(SimVfs::new()),
                Options {
                    pool_pages,
                    scan_policy: match mode {
                        Mode::Model => None,
                        _ => Some(Arc::new(mode)),
                    },
                    ..Options::default()
                },
            )?;
            let mut c = db.connect();
            c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, g INTEGER, v INTEGER)")?;
            c.execute("BEGIN")?;
            let permute = |i: i64| i * stride % size;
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
                    let elapsed = times[4];
                    println!("{size},{mode:?},{key},{n},{elapsed}");
                    let id = (size, key, n);
                    match mode {
                        Mode::Hash | Mode::Probe => {
                            let t = best.entry(id).or_insert(elapsed);
                            *t = (*t).min(elapsed);
                        },
                        Mode::Model => {
                            let ratio = elapsed as f64 / best[&id].max(1) as f64;
                            ratios.push((ratio, id));
                        },
                    }
                }
            }
        }
    }
    ratios.sort_by(|x, y| x.0.total_cmp(&y.0));
    let (worst, (size, key, n)) = ratios.last().unwrap();
    let median = (ratios[(ratios.len() - 1) / 2].0 + ratios[ratios.len() / 2].0) / 2.0;
    eprintln!("{order}: model / faster forced plan over {} cases, median {median:.2}x, worst {worst:.2}x (right={size}, key={key}, left={n})",ratios.len());
    Ok(())
}
