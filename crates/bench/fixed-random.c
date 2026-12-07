/* Fixed "random" bytes for the performance gate.
 *
 * `cargo xtask perf` runs each workload with this library in LD_PRELOAD,
 * inside the perf image only. Rust's standard library seeds every
 * HashMap's SipHash keys from getrandom(2); with random keys a map's probe
 * lengths and iteration order change from run to run, and so do the
 * instruction and allocation counts. These bytes make every run hash the
 * same way. Nothing else in a gate run asks for random bytes (the
 * database runs in simulation mode with a fixed seed).
 */
#include <stddef.h>
#include <sys/types.h>

ssize_t getrandom(void *buf, size_t len, unsigned int flags) {
    unsigned char *p = buf;
    (void)flags;
    for (size_t i = 0; i < len; i++)
        p[i] = (unsigned char)(i * 131 + 7);
    return (ssize_t)len;
}
