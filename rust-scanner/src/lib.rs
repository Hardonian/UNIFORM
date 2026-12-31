//! UNIFORM Rust library: zero-float exact rational arithmetic, Sturm root isolation,
//! and independent `uniform-cert-v1` certificate verification.

#![forbid(unsafe_code)]

pub mod cert;
pub mod exact_rat;
pub mod sturm;

mod replay;
pub mod strict;
mod witness;
