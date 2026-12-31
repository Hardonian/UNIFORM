//! Replay the hash-bound auxiliary proofs independently of the Python producer.
use crate::{
    exact_rat::BigRat as Q,
    strict::{array, ensure, interval, oracle, q},
};
use serde_json::Value as V;

pub(crate) fn check(v: &V) -> Result<(), String> {
    let claim = &v["nonexistence_claim"];
    let kind = claim["excluded_class"].as_str().unwrap_or("");
    let meta = &v["game_definition"]["metadata"];
    if meta.get("proof").is_none() && !matches!(kind, "farkas" | "sturm") {
        return Ok(());
    }
    ensure(
        v["certificate_kind"] == "nonexistence_certificate",
        "proof needs a claim",
    )?;
    let p = &meta["proof"];
    let fields = p.as_object().ok_or("missing auxiliary proof")?.len();
    let gap = match kind {
        "farkas" => {
            ensure(
                fields == 3 && claim["statement"] == "No vector x satisfies all rows of A x <= b.",
                "bad Farkas claim",
            )?;
            let a = array(&p["matrix"])?;
            let b = array(&p["bounds"])?;
            let w = array(&p["multipliers"])?;
            ensure(
                !a.is_empty() && a.len() == b.len() && b.len() == w.len(),
                "invalid dimensions",
            )?;
            let n = array(&a[0])?.len();
            ensure(n > 0, "empty matrix")?;
            let mut sums = vec![Q::zero(); n];
            let mut rhs = Q::zero();
            for (i, row) in a.iter().enumerate() {
                let weight = q(&w[i])?;
                ensure(
                    !weight.is_negative() && array(row)?.len() == n,
                    "bad row or multiplier",
                )?;
                for (j, x) in sums.iter_mut().enumerate() {
                    *x = &*x + &(&weight * &q(&row[j])?);
                }
                rhs = &rhs + &(&weight * &q(&b[i])?);
            }
            ensure(
                sums.iter().all(Q::is_zero) && rhs.is_negative(),
                "invalid Farkas dot products",
            )?;
            -rhs
        }
        "sturm" => {
            ensure(
                fields == 5
                    && claim["statement"] == "No two distinct real roots lie in the open interval.",
                "bad Sturm claim",
            )?;
            let coeffs = array(&p["poly_coeffs"])?;
            ensure(
                coeffs.len() >= 2 && !q(coeffs.last().unwrap())?.is_zero(),
                "invalid polynomial",
            )?;
            let expected = oracle(p)?;
            for k in ["chain", "count", "variations"] {
                ensure(p[k] == expected[k], "Sturm proof mismatch")?;
            }
            ensure(p["count"] == 1, "not isolated")?;
            let (lo, hi) = interval(&p["interval"])?;
            &hi - &lo
        }
        _ => return Err("unknown proof".into()),
    };
    ensure(gap == q(&v["epsilon"])?, "proof margin mismatch")
}
