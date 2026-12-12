//! Fuse a family of SUM(x + k) calls over a nullable integer column.
//! The summary retains the exact sum, even when SUM(x) itself would fail
//! at finish. Extrema detect overflow of any individual addition, including
//! overflows hidden by cancellation in the final aggregate.
//!
//! The summary borrows a column only during feed. Its projection for every
//! offset is the ordinary unfinalized SUM state, or an arithmetic error.
use crate::expr::EvalError;
#[cfg(verus_keep_ghost)]
use crate::{
    agg::*,
    expr::{eval_binary, BinOp},
};
use clank_spec::*;
use vstd::prelude::*;

verus! {

pub struct AffineSum {
    n: i64,
    sum: i128,
    min: i64,
    max: i64,
}

/// Evaluate the SQL expression before the SUM input reaches its accumulator.
/// A previous error wins over the current row.
pub open spec fn shift_step(state: Result<AggAbs, EvalError>, x: Val, k: i64) -> Result<AggAbs, EvalError> {
    match state {
        Err(e) => Err(e),
        Ok(s) => match eval_binary(BinOp::Add, x, Val::Int(k)) {
            Err(e) => Err(e),
            Ok(v) => agg_step(AggFn::Sum, s, v),
        },
    }
}

pub open spec fn shift_rows(state: Result<AggAbs, EvalError>, col: Column, start: int, end: int, k: i64)
    -> Result<AggAbs, EvalError>
    decreases end - start,
{
    if end <= start {
        state
    } else {
        shift_step(shift_rows(state, col, start, end - 1, k), col.val(end - 1), k)
    }
}

pub open spec fn present(col: Column, start: int, end: int) -> int
    decreases end - start,
{
    if end <= start {
        0
    } else {
        present(col, start, end - 1) + if col.val(end - 1) is Null { 0int } else { 1int }
    }
}

proof fn prefix_count(col: Column, start: int, middle: int, end: int)
    requires start <= middle <= end,
    ensures present(col, start, middle) <= present(col, start, end),
    decreases end - middle,
{
    if middle < end {
        prefix_count(col, start, middle, end - 1);
    }
}

impl AffineSum {
    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool {
        &&& 0 <= self.n
        &&& self.n * i64::MIN <= self.sum <= self.n * i64::MAX
        &&& self.n == 0 ==> self.min == i64::MAX && self.max == i64::MIN
        &&& self.n > 0 ==> self.min <= self.max
    }

    pub closed spec fn count(&self) -> int { self.n as int }

    pub closed spec fn project(&self, k: i64) -> Result<AggAbs, EvalError> {
        if self.n > 0 && (self.min + k < i64::MIN || self.max + k > i64::MAX) {
            Err(EvalError::Overflow)
        } else {
            Ok(AggAbs { n: self.n as int, sum: self.sum + self.n * k, ext: None })
        }
    }

    pub fn empty() -> (s: Self)
        ensures
            s.count() == 0,
            forall|k: i64| #[trigger] s.project(k) == Ok::<AggAbs, EvalError>(agg_init()),
    {
        Self { n: 0, sum: 0, min: i64::MAX, max: i64::MIN }
    }

    #[inline(always)]
    fn push(self, x: i64) -> (s: Self)
        requires self.count() < i64::MAX,
        ensures
            s.count() == self.count() + 1,
            forall|k: i64| #[trigger] s.project(k) == shift_step(self.project(k), Val::Int(x), k),
    {
        proof {
            use_type_invariant(&self);
            let n = self.n as int;
            assert((n + 1) * i64::MIN == n * i64::MIN + i64::MIN) by (nonlinear_arith);
            assert((n + 1) * i64::MAX == n * i64::MAX + i64::MAX) by (nonlinear_arith);
        }
        let s = Self {
            n: self.n + 1,
            sum: self.sum + x as i128,
            min: if x < self.min { x } else { self.min },
            max: if x > self.max { x } else { self.max },
        };
        assert forall|k: i64| #[trigger] s.project(k) == shift_step(self.project(k), Val::Int(x), k) by {
            assert((self.n + 1) * k == self.n * k + k) by (nonlinear_arith);
        }
        s
    }

    /// Decline malformed slices, non-integer sources, or too many non-NULL input
    /// rows. Callers must validate the source type before dispatch.
    pub fn feed(self, col: &Column, start: usize, end: usize) -> (r: Option<Self>)
        ensures
            r is Some <==> col.wf() && col.ty() == ColType::Int && start <= end <= col.spec_len()
                && self.count() + present(*col, start as int, end as int) <= i64::MAX,
            r matches Some(s) ==> s.count() == self.count() + present(*col, start as int, end as int)
                && forall|k: i64| #[trigger] s.project(k) == shift_rows(self.project(k), *col, start as int, end as int, k),
    {
        let (vals, valid) = match col {
            Column::Int { vals, valid } => (vals, valid),
            _ => return None,
        };
        proof { use_type_invariant(&self); }
        if vals.len() != valid.len() || start > end || end > vals.len() {
            return None;
        }
        let mut i = start;
        let mut s = self;
        while i < end
            invariant
                col matches Column::Int { vals: v, valid: m } && *vals == v && *valid == m,
                start <= i <= end <= valid.len() == vals.len(),
                s.count() == self.count() + present(*col, start as int, i as int),
                forall|k: i64| #[trigger] s.project(k) == shift_rows(self.project(k), *col, start as int, i as int, k),
            decreases end - i,
        {
            let ghost prev = s;
            if valid[i] {
                if s.n == i64::MAX {
                    proof { prefix_count(*col, start as int, i + 1, end as int); }
                    return None;
                }
                s = s.push(vals[i]);
            }
            assert forall|k: i64| #[trigger] s.project(k) == shift_rows(self.project(k), *col, start as int, i + 1, k) by {
                assert(prev.project(k) == shift_rows(self.project(k), *col, start as int, i as int, k));
            }
            i += 1;
        }
        Some(s)
    }

    /// Check only input arithmetic. Intermediate sums need not fit i64.
    pub fn check(&self, k: i64) -> (r: Result<(), EvalError>)
        ensures match self.project(k) {
            Err(e) => r == Err::<(), EvalError>(e),
            Ok(_) => r is Ok,
        },
    {
        proof { use_type_invariant(self); }
        if self.n == 0 { return Ok(()); }
        if self.min as i128 + (k as i128) < i64::MIN as i128 || self.max as i128 + (k as i128) > i64::MAX as i128 {
            return Err(EvalError::Overflow);
        }
        Ok(())
    }

    pub fn finish(&self, k: i64) -> (r: Result<Value, EvalError>)
        ensures match self.project(k) {
            Err(e) => r == Err::<Value, EvalError>(e),
            Ok(s) => match agg_finish(AggFn::Sum, s) {
                Err(e) => r == Err::<Value, EvalError>(e),
                Ok(v) => r is Ok && r->Ok_0@ == v,
            },
        },
    {
        proof { use_type_invariant(self); }
        if self.n == 0 { return Ok(Value::Null); }
        self.check(k)?;
        proof {
            assert(self.n * i64::MIN <= self.n * k <= self.n * i64::MAX) by (nonlinear_arith)
                requires 0 <= self.n;
        }
        let sum = self.sum + (self.n as i128) * (k as i128);
        if sum < i64::MIN as i128 || sum > i64::MAX as i128 {
            Err(EvalError::Overflow)
        } else {
            Ok(Value::Int(sum as i64))
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{arith_exec, Acc, AggFn, BinOp};

    #[test]
    fn affine_equals_checked_add_then_sum_with_arbitrary_windows() {
        let cases =
            [None, Some(i64::MIN), Some(i64::MIN + 1), Some(-1), Some(0), Some(1), Some(i64::MAX - 1), Some(i64::MAX)];
        for a in cases {
            for b in cases {
                for c in cases {
                    let input = [a, b, c];
                    let col = Column::Int {
                        vals: input.iter().map(|x| x.unwrap_or(i64::MIN)).collect(),
                        valid: input.iter().map(Option::is_some).collect(),
                    };
                    for split in 0..=input.len() {
                        let head = AffineSum::empty().feed(&col, 0, split).unwrap();
                        let all = head.feed(&col, split, input.len()).unwrap();
                        for k in [i64::MIN, -89, -1, 0, 1, 89, i64::MAX] {
                            let mut reference = Acc::new(AggFn::Sum);
                            let step = input.iter().flatten().try_for_each(|&x| {
                                let val = arith_exec(BinOp::Add, x, k)?;
                                reference.update(&Value::Int(val))
                            });
                            assert_eq!(all.check(k), step);
                            assert_eq!(
                                all.finish(k),
                                step.and_then(|_| reference.finish()),
                                "{input:?} k={k} split={split}"
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn affine_capacity_counts_only_present_inputs() {
        let almost_full = AffineSum { n: i64::MAX - 1, sum: 0, min: 0, max: 0 };
        let col = Column::Int { vals: vec![i64::MAX, 1, i64::MIN, 2], valid: vec![false, true, false, true] };
        let full = almost_full.feed(&col, 0, 3).unwrap();
        assert_eq!(full.finish(0), Ok(Value::Int(1)));
        assert_eq!(full.finish(1), Err(EvalError::Overflow));
        let full = full.feed(&col, 0, 1).unwrap();
        assert!(full.feed(&col, 3, 4).is_none());
    }

    #[test]
    fn affine_rejects_malformed_and_noninteger_columns() {
        let malformed = Column::Int { vals: vec![], valid: vec![true] };
        let empty = Column::Int { vals: vec![], valid: vec![] };
        let text = Column::Text { offsets: vec![0], data: vec![], valid: vec![] };
        assert!(AffineSum::empty().feed(&malformed, 0, 0).is_none());
        assert!(AffineSum::empty().feed(&text, 0, 0).is_none());
        assert!(AffineSum::empty().feed(&empty, 1, 0).is_none());
        assert!(AffineSum::empty().feed(&empty, 0, 1).is_none());
        assert_eq!(AffineSum::empty().feed(&empty, 0, 0).unwrap().finish(i64::MAX), Ok(Value::Null));
    }
}
