//! `clank [DIR]`: an interactive SQL shell.
#![forbid(unsafe_code)]
#![expect(clippy::disallowed_methods, reason = "shell driver")]
use clank::{Database, Output, QueryResult, Value};
use std::io::{BufRead, Write};
use std::time::Instant;

fn show(v: &Value) -> String {
    match v {
        Value::Text(t) => String::from_utf8_lossy(t).into_owned(),
        other => other.to_string(),
    }
}

fn print_table(r: &QueryResult) {
    let cells: Vec<Vec<String>> = r.rows.iter().map(|row| row.iter().map(show).collect()).collect();
    let mut w: Vec<usize> = r.columns.iter().map(|c| c.chars().count()).collect();
    for row in &cells {
        for (i, c) in row.iter().enumerate() {
            w[i] = w[i].max(c.chars().count());
        }
    }
    let line = |vals: &[String]| {
        let parts: Vec<String> = vals.iter().zip(&w).map(|(v, n)| format!("{v:<n$}")).collect();
        println!("{}", parts.join(" | ").trim_end());
    };
    line(&r.columns);
    println!("{}", w.iter().map(|n| "-".repeat(*n)).collect::<Vec<_>>().join("-+-"));
    for row in &cells {
        line(row);
    }
    println!("({} row{})", r.rows.len(), if r.rows.len() == 1 { "" } else { "s" });
}

fn main() {
    let dir = std::env::args().nth(1).unwrap_or_else(|| "clank.db".into());
    let db = match Database::open(&dir) {
        Ok(db) => db,
        Err(e) => {
            eprintln!("cannot open {dir}: {e}");
            std::process::exit(1);
        },
    };
    let mut conn = db.connect();
    let mut timer = false;
    let mut buf = String::new();
    let stdin = std::io::stdin();
    let interactive = std::io::IsTerminal::is_terminal(&stdin);
    if interactive {
        println!("ClankDB shell. Database: {dir}. Type .help for commands.");
    }
    let mut lines = stdin.lock().lines();
    loop {
        if interactive {
            print!("{}", if buf.is_empty() { "clank> " } else { "   ...> " });
            let _ = std::io::stdout().flush();
        }
        let Some(Ok(line)) = lines.next() else { break };
        let t = line.trim();
        if buf.is_empty() && t.starts_with('.') {
            match t.split_whitespace().next().unwrap_or("") {
                ".quit" | ".exit" => break,
                ".tables" => {
                    for d in db.tables() {
                        println!("{}", d.name_str());
                    }
                },
                ".schema" => {
                    for d in db.tables() {
                        println!("{};", clank::table_sql(&d));
                    }
                },
                ".checkpoint" => match db.checkpoint() {
                    Ok(()) => println!("checkpoint written at epoch {}", db.epoch()),
                    Err(e) => eprintln!("error: {e}"),
                },
                ".timer" => {
                    timer = !timer;
                    println!("timer {}", if timer { "on" } else { "off" });
                },
                _ => println!(".tables  .schema  .checkpoint  .timer  .quit"),
            }
            continue;
        }
        buf.push_str(&line);
        buf.push('\n');
        if !t.ends_with(';') {
            continue;
        }
        let sql = std::mem::take(&mut buf);
        let start = Instant::now();
        match conn.execute(&sql) {
            Ok(Output::Rows(r)) => print_table(&r),
            Ok(Output::Affected(n)) => println!("{n} row{} affected", if n == 1 { "" } else { "s" }),
            Ok(Output::Ok) => {},
            Err(e) => eprintln!("error: {e}"),
        }
        if timer {
            println!("time: {:.3} ms", start.elapsed().as_secs_f64() * 1e3);
        }
    }
}
