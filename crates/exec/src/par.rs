//! Data parallelism for the verified kernels.
use vstd::prelude::*;

verus! {

/// Apply `f` to every item, possibly in parallel, and return the results in
/// item order.
///
/// TRUSTED (`external_body`): this is the only scheduling code the proofs
/// rely on. Its contract is purely functional: result `i` is a result of
/// `f(items[i])`. So nothing proven about a caller depends on how the work
/// is scheduled.
#[verifier::external_body]
pub fn par_map<T: Copy + Send + Sync, R: Send, F: Fn(T) -> R + Send + Sync>(items: &[T], f: F) -> (out: Vec<R>)
    requires
        forall|i: int| 0 <= i < items@.len() ==> #[trigger] f.requires((items@[i],)),
    ensures
        out@.len() == items@.len(),
        forall|i: int| 0 <= i < items@.len() ==> #[trigger] f.ensures((items@[i],), out@[i]),
{
    use rayon::prelude::*;
    if items.len() <= 1 {
        // One morsel: run inline (no thread-pool round trip).
        items.iter().map(|&x| f(x)).collect()
    } else {
        // `collect` on an indexed parallel iterator keeps item order.
        items.par_iter().map(|&x| f(x)).collect()
    }
}

} // verus!
