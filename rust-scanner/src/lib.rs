//! UNIFORM Rust library: zero-float exact rational arithmetic, Sturm root isolation,
//! and independent `uniform-cert-v1` certificate verification.

#![forbid(unsafe_code)]

pub mod cert;
pub mod exact_rat;
pub mod solvers;
pub mod sturm;

mod replay;
pub mod strict;
mod witness;

#[cfg(feature = "wasm")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn verify(raw: &str) -> String {
    serde_json::to_string(&cert::verify_certificate_str(raw)).unwrap()
}

#[cfg(feature = "wasm")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn sturm_check(coefficients: &str, lo: &str, hi: &str) -> Result<bool, String> {
    use exact_rat::BigRat as Q;
    if coefficients.len() > 8192 || coefficients.split(',').count() > 65 {
        return Err("degree or input limit".into());
    }
    let p = sturm::QPoly::new(
        coefficients
            .split(',')
            .map(Q::parse_str)
            .collect::<Result<_, _>>()?,
    );
    Ok(sturm::is_square_free(&p)?
        && sturm::certify_sturm_interval(&p, &Q::parse_str(lo)?, &Q::parse_str(hi)?).is_ok())
}

/// Evaluate a univariate payoff polynomial on the inclusive probability grid.
pub fn rational_grid(p: &sturm::QPoly, denominator: i64) -> Result<Vec<exact_rat::BigRat>, String> {
    use rayon::prelude::*;
    if !(1..=1_000_000).contains(&denominator) {
        return Err("grid limit".into());
    }
    (0..=denominator)
        .into_par_iter()
        .map(|i| Ok(p.evaluate(&exact_rat::BigRat::from_ratio(i, denominator)?)))
        .collect()
}
