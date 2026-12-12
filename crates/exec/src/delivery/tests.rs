use super::*;

#[test]
fn every_partition_of_a_short_match_stream() {
    let limits = [None, Some(0), Some(1), Some(3), Some(8), Some(u64::MAX)];
    for evaluate in limits {
        for limit in limits {
            for offset in [0, 1, 3, 7, 9, u64::MAX] {
                let expected: Vec<u64> = (0..9)
                    .filter(|&i| {
                        evaluate.is_none_or(|stop| i < stop) && i >= offset && limit.is_none_or(|n| i - offset < n)
                    })
                    .collect();
                for cuts in 0..256 {
                    let mut d = Delivery::new(evaluate, offset, limit);
                    let mut seen = Vec::new();
                    let mut base = 0;
                    for end in 1..=9 {
                        if end != 9 && cuts & (1 << (end - 1)) == 0 {
                            continue;
                        }
                        let empty = d.window(0);
                        assert_eq!(empty.slice(), (0, 0));
                        d = empty.finish(Ok::<_, ()>(())).unwrap();
                        let w = d.window(end - base);
                        let (start, n) = w.slice();
                        assert!(start + n <= end - base);
                        seen.extend((0..n).map(|k| (base + start + k) as u64));
                        d = w.finish(Ok::<_, ()>(())).unwrap();
                        assert_eq!(d.stop(), evaluate.map(|v| v.saturating_sub(end as u64)));
                        base = end;
                    }
                    assert_eq!(seen, expected);
                }
            }
        }
    }
}

#[test]
fn failure_never_issues_a_continuation() {
    let first = Delivery::new(None, 0, Some(1)).projected(Ok(())).unwrap();
    assert_eq!(first.slice(), (0, 1));
    assert!(matches!(first.finish(Err("cancelled")), Err("cancelled")));
    for (offset, limit) in [(0, Some(0)), (u64::MAX, None)] {
        let d = Delivery::new(None, offset, limit);
        assert!(matches!(d.projected(Err(EvalError::DivByZero)), Err(EvalError::DivByZero)));
    }
}

#[test]
fn no_cumulative_position_overflow() {
    // No row storage or total row counter is needed.
    let mut d = Delivery::new(None, u64::MAX, Some(2));
    let chunk = usize::try_from(u64::MAX).unwrap_or(usize::MAX);
    let first = d.window(chunk);
    assert_eq!(first.slice(), (chunk, 0));
    d = first.finish(Ok::<_, ()>(())).unwrap();
    let w = d.window(3);
    if usize::BITS == 64 {
        assert_eq!(w.slice(), (0, 2));
    } else {
        assert_eq!(w.slice(), (3, 0));
    }
}
