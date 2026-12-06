use vstd::prelude::*;

verus! {

/// CRC32C (Castagnoli). Uninterpreted: proofs never depend on its value,
/// only on the exec function computing it (trust ledger entry).
pub uninterp spec fn spec_crc32c(b: Seq<u8>) -> u32;

/// Hardware-accelerated CRC32C.
#[verifier::external_body]
pub fn crc32c(b: &[u8]) -> (r: u32)
    ensures
        r == spec_crc32c(b@),
{
    crate::crc::imp::crc32c(b)
}

} // verus!

pub(crate) mod imp {
    const POLY: u32 = 0x82F6_3B78;

    const fn make_table() -> [u32; 256] {
        let mut t = [0u32; 256];
        let mut i = 0;
        while i < 256 {
            let mut c = i as u32;
            let mut k = 0;
            while k < 8 {
                c = if c & 1 != 0 { (c >> 1) ^ POLY } else { c >> 1 };
                k += 1;
            }
            t[i] = c;
            i += 1;
        }
        t
    }

    static TABLE: [u32; 256] = make_table();

    pub fn crc32c_sw(b: &[u8]) -> u32 {
        let mut c = !0u32;
        for &x in b {
            c = TABLE[((c ^ x as u32) & 0xff) as usize] ^ (c >> 8);
        }
        !c
    }

    #[cfg(target_arch = "aarch64")]
    pub fn crc32c(b: &[u8]) -> u32 {
        if std::arch::is_aarch64_feature_detected!("crc") {
            unsafe { crc32c_arm(b) }
        } else {
            crc32c_sw(b)
        }
    }

    #[cfg(target_arch = "aarch64")]
    #[target_feature(enable = "crc")]
    unsafe fn crc32c_arm(b: &[u8]) -> u32 {
        use std::arch::aarch64::{__crc32cb, __crc32cd};
        let mut c = !0u32;
        let mut chunks = b.chunks_exact(8);
        for ch in &mut chunks {
            c = __crc32cd(c, u64::from_le_bytes(ch.try_into().unwrap()));
        }
        for &x in chunks.remainder() {
            c = __crc32cb(c, x);
        }
        !c
    }

    #[cfg(target_arch = "x86_64")]
    pub fn crc32c(b: &[u8]) -> u32 {
        if std::arch::is_x86_feature_detected!("sse4.2") {
            unsafe { crc32c_x86(b) }
        } else {
            crc32c_sw(b)
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "sse4.2")]
    unsafe fn crc32c_x86(b: &[u8]) -> u32 {
        use std::arch::x86_64::{_mm_crc32_u64, _mm_crc32_u8};
        let mut c = !0u32 as u64;
        let mut chunks = b.chunks_exact(8);
        for ch in &mut chunks {
            c = _mm_crc32_u64(c, u64::from_le_bytes(ch.try_into().unwrap()));
        }
        let mut c = c as u32;
        for &x in chunks.remainder() {
            c = _mm_crc32_u8(c, x);
        }
        !c
    }

    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    pub fn crc32c(b: &[u8]) -> u32 {
        crc32c_sw(b)
    }

    #[cfg(test)]
    mod tests {
        #[test]
        fn known_vector() {
            // RFC 3720 test vector: 32 bytes of zeros.
            assert_eq!(super::crc32c(&[0u8; 32]), 0x8A91_36AA);
            assert_eq!(super::crc32c_sw(&[0u8; 32]), 0x8A91_36AA);
            assert_eq!(super::crc32c(b"123456789"), 0xE306_9283);
            let v: Vec<u8> = (0..1000u32).map(|i| (i * 7 + 3) as u8).collect();
            assert_eq!(super::crc32c(&v), super::crc32c_sw(&v));
        }
    }
}
