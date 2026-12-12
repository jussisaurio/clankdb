//! The two counts of the performance gate, taken around a workload's
//! region (`perf::measured`).
//!
//! * Allocations: the bench's global allocator is the system one, with a
//!   count per thread of the calls that allocate (`alloc`, `alloc_zeroed`,
//!   `realloc`). A perf workload runs on one thread, so the difference of
//!   that thread's count after and before the region is exactly the
//!   region's allocations. The count costs a thread-local increment per
//!   allocation, in the report's ClankDB runs too.
//! * Instructions: `collect` is Callgrind's client request that switches
//!   its collection on or off, and the xtask starts Callgrind with
//!   collection off. Outside Valgrind the request is five instructions
//!   that change nothing.
//!
//! So neither count depends on how Callgrind tracks calls and returns,
//! which moves with code generation: it can miss a function's return (and
//! so the end of `--toggle-collect` on it), and it charges a tail call
//! into `malloc` to whichever function it takes for the caller.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

thread_local! {
    /// Const-initialized and without a destructor, so an access never
    /// allocates and never fails, even while the thread exits.
    static COUNT: Cell<u64> = const { Cell::new(0) };
}

fn count() {
    COUNT.with(|c| c.set(c.get().wrapping_add(1)));
}

/// The allocations this thread has made.
pub fn allocations() -> u64 {
    COUNT.with(Cell::get)
}

/// The default counts calls on one thread. Only the fresh-process
/// recovery example enables process-wide live heap accounting.
pub struct Counting<const HEAP: bool = false>;

pub static LIVE: AtomicUsize = AtomicUsize::new(0);
pub static PEAK: AtomicUsize = AtomicUsize::new(0);

fn added(n: usize) {
    let before = LIVE.fetch_add(n, Relaxed);
    PEAK.fetch_max(before.wrapping_add(n), Relaxed);
}

#[expect(unsafe_code, reason = "listed in checks/allows.txt")]
// SAFETY: each method forwards its arguments unchanged to `System`, which
// meets `GlobalAlloc`'s contract; the count touches no allocation.
unsafe impl<const HEAP: bool> GlobalAlloc for Counting<HEAP> {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if !HEAP {
            count();
        }
        // SAFETY: the caller's guarantees for `l` are `System.alloc`'s.
        let p = unsafe { System.alloc(l) };
        if HEAP && !p.is_null() {
            added(l.size());
        }
        p
    }

    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if !HEAP {
            count();
        }
        // SAFETY: as for `alloc`.
        let p = unsafe { System.alloc_zeroed(l) };
        if HEAP && !p.is_null() {
            added(l.size());
        }
        p
    }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        if !HEAP {
            count();
        }
        // SAFETY: `p` was allocated by this allocator, that is by `System`,
        // with layout `l`; the caller's guarantees for `n` carry over.
        let q = unsafe { System.realloc(p, l, n) };
        if HEAP && !q.is_null() {
            if n > l.size() {
                added(n - l.size());
            } else {
                LIVE.fetch_sub(l.size() - n, Relaxed);
            }
        }
        q
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if HEAP {
            LIVE.fetch_sub(l.size(), Relaxed);
        }
        // SAFETY: `p` was allocated by `System` with layout `l`.
        unsafe { System.dealloc(p, l) }
    }
}

/// Switch Callgrind's collection on or off (valgrind's
/// `CALLGRIND_TOGGLE_COLLECT`).
#[cfg(target_arch = "aarch64")]
#[expect(unsafe_code, reason = "listed in checks/allows.txt")]
pub fn collect() {
    /// `VG_USERREQ_TOOL_BASE('C', 'T') + 2` (valgrind's callgrind.h).
    const TOGGLE_COLLECT: u64 = 0x4354_0002;
    let args: [u64; 6] = [TOGGLE_COLLECT, 0, 0, 0, 0, 0];
    // SAFETY: this is valgrind.h's client request for arm64. Natively it
    // changes no register or memory: the four rotations of x12 add up to
    // 128 bits, and `orr x10, x10, x10` is a no-op. Under Valgrind it reads
    // `args` (live for the block) through x4 and writes its result to x3,
    // which is declared clobbered.
    unsafe {
        std::arch::asm!(
            "ror x12, x12, #3",
            "ror x12, x12, #13",
            "ror x12, x12, #51",
            "ror x12, x12, #61",
            "orr x10, x10, x10",
            inout("x3") 0_u64 => _,
            in("x4") args.as_ptr(),
            options(nostack),
        );
    }
}

/// On other architectures, nothing: the gate runs on arm64 (the xtask's
/// `PLATFORM`), and a run in which Callgrind counts nothing fails it.
#[cfg(not(target_arch = "aarch64"))]
pub fn collect() {}
