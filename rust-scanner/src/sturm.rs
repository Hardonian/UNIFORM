//! Zero-float exact Sturm-sequence root isolation over `Q[x]`.
//!
//! Independently mirrors `tools/uniform_cert/sturm.py` and `Uniform.Phase8.SturmCert`
//! using arbitrary-precision `BigRat` arithmetic (zero floats).

use crate::exact_rat::BigRat;

/// Univariate polynomial over `Q` in ascending-degree coefficient order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QPoly {
    coeffs: Vec<BigRat>,
}

impl QPoly {
    pub fn new(mut coeffs: Vec<BigRat>) -> Self {
        while coeffs.len() > 1 && coeffs.last().is_some_and(BigRat::is_zero) {
            coeffs.pop();
        }
        if coeffs.is_empty() {
            coeffs.push(BigRat::zero());
        }
        Self { coeffs }
    }

    pub fn zero() -> Self {
        Self {
            coeffs: vec![BigRat::zero()],
        }
    }

    pub fn constant(c: BigRat) -> Self {
        Self { coeffs: vec![c] }
    }

    pub fn coeffs(&self) -> &[BigRat] {
        &self.coeffs
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.len() == 1 && self.coeffs[0].is_zero()
    }

    pub fn degree(&self) -> isize {
        if self.is_zero() {
            -1
        } else {
            (self.coeffs.len() - 1) as isize
        }
    }

    pub fn leading(&self) -> &BigRat {
        self.coeffs.last().expect("non-empty polynomial")
    }

    pub fn evaluate(&self, x: &BigRat) -> BigRat {
        let mut acc = BigRat::zero();
        for c in self.coeffs.iter().rev() {
            acc = &(&acc * x) + c;
        }
        acc
    }

    pub fn derivative(&self) -> Self {
        if self.degree() <= 0 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.coeffs.len() - 1);
        for (i, c) in self.coeffs.iter().enumerate().skip(1) {
            let k = BigRat::from_i64(i as i64);
            out.push(&k * c);
        }
        Self::new(out)
    }

    pub fn neg(&self) -> Self {
        Self::new(self.coeffs.iter().map(|c| -c).collect())
    }

    pub fn monic(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        let lead = self.leading();
        Self::new(self.coeffs.iter().map(|c| c / lead).collect())
    }

    pub fn div_rem(&self, divisor: &Self) -> Result<(Self, Self), String> {
        if divisor.is_zero() {
            return Err("polynomial division by zero".to_string());
        }
        if self.degree() < divisor.degree() {
            return Ok((Self::zero(), self.clone()));
        }
        let mut rem = self.coeffs.clone();
        let d_len = divisor.coeffs.len();
        let d_lead = divisor.leading();
        let mut quot = vec![BigRat::zero(); (self.degree() - divisor.degree() + 1) as usize];

        loop {
            while rem.len() > 1 && rem.last().is_some_and(BigRat::is_zero) {
                rem.pop();
            }
            if (rem.len() == 1 && rem[0].is_zero()) || rem.len() < d_len {
                break;
            }
            let shift = rem.len() - d_len;
            let factor = rem.last().unwrap() / d_lead;
            quot[shift] = factor.clone();
            for (idx, dc) in divisor.coeffs.iter().enumerate() {
                let prod = &factor * dc;
                rem[idx + shift] = &rem[idx + shift] - &prod;
            }
        }
        Ok((Self::new(quot), Self::new(rem)))
    }

    pub fn rem(&self, divisor: &Self) -> Result<Self, String> {
        Ok(self.div_rem(divisor)?.1)
    }
}

pub fn poly_gcd(left: &QPoly, right: &QPoly) -> Result<QPoly, String> {
    let mut a = left.clone();
    let mut b = right.clone();
    while !b.is_zero() {
        let r = a.rem(&b)?;
        a = b;
        b = r;
    }
    Ok(a.monic())
}

pub fn is_square_free(poly: &QPoly) -> Result<bool, String> {
    if poly.degree() < 1 {
        return Ok(false);
    }
    let g = poly_gcd(poly, &poly.derivative())?;
    Ok(g.degree() == 0)
}

pub fn sturm_chain(poly: &QPoly) -> Result<Vec<QPoly>, String> {
    if poly.degree() < 1 {
        return Err("Sturm chain requires polynomial of degree >= 1".to_string());
    }
    let mut chain = vec![poly.clone(), poly.derivative()];
    while !chain.last().unwrap().is_zero() {
        let n = chain.len();
        let rem = chain[n - 2].rem(&chain[n - 1])?;
        if rem.is_zero() {
            break;
        }
        chain.push(rem.neg());
    }
    Ok(chain)
}

pub fn sign_variations(chain: &[QPoly], at: &BigRat) -> usize {
    let signs: Vec<i8> = chain
        .iter()
        .map(|p| p.evaluate(at).signum())
        .filter(|&s| s != 0)
        .collect();
    signs.windows(2).filter(|w| w[0] != w[1]).count()
}

pub fn sturm_root_count(poly: &QPoly, lo: &BigRat, hi: &BigRat) -> Result<isize, String> {
    if lo >= hi {
        return Err(format!(
            "isolating interval requires lo < hi, got [{lo}, {hi}]"
        ));
    }
    if !is_square_free(poly)? {
        return Err("polynomial is not square-free (gcd(p, p') has degree >= 1)".to_string());
    }
    if poly.evaluate(lo).is_zero() || poly.evaluate(hi).is_zero() {
        return Err("isolating interval endpoints must not be roots of p".to_string());
    }
    let chain = sturm_chain(poly)?;
    let v_lo = sign_variations(&chain, lo) as isize;
    let v_hi = sign_variations(&chain, hi) as isize;
    Ok(v_lo - v_hi)
}

pub fn certify_sturm_interval(poly: &QPoly, lo: &BigRat, hi: &BigRat) -> Result<usize, String> {
    let count = sturm_root_count(poly, lo, hi)?;
    if count != 1 {
        return Err(format!(
            "Sturm interval [{lo}, {hi}] is ambiguous/invalid: expected exactly 1 sign change, found {count}"
        ));
    }
    if poly.evaluate(lo).signum() == poly.evaluate(hi).signum() {
        return Err(format!(
            "square-free polynomial failed endpoint sign-change check on [{lo}, {hi}]"
        ));
    }
    Ok(1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sv_quartic_and_golden_poly_parity() {
        // Solan-Vieille quartic: 27z^4 - 121z^3 + 179z^2 - 96z + 15
        let sv = QPoly::new(vec![
            BigRat::from_i64(15),
            BigRat::from_i64(-96),
            BigRat::from_i64(179),
            BigRat::from_i64(-121),
            BigRat::from_i64(27),
        ]);
        assert!(is_square_free(&sv).unwrap());
        assert_eq!(
            sturm_root_count(&sv, &BigRat::from_i64(0), &BigRat::from_i64(1)).unwrap(),
            2
        );
        assert_eq!(
            certify_sturm_interval(
                &sv,
                &BigRat::from_ratio(1, 4).unwrap(),
                &BigRat::from_ratio(27, 100).unwrap(),
            )
            .unwrap(),
            1
        );
        assert!(certify_sturm_interval(&sv, &BigRat::from_i64(0), &BigRat::from_i64(1)).is_err());

        // Golden quadratic: x^2 + x - 1
        let golden = QPoly::new(vec![
            BigRat::from_i64(-1),
            BigRat::from_i64(1),
            BigRat::from_i64(1),
        ]);
        assert_eq!(
            certify_sturm_interval(
                &golden,
                &BigRat::from_ratio(1, 2).unwrap(),
                &BigRat::from_ratio(2, 3).unwrap(),
            )
            .unwrap(),
            1
        );

        // Non-square-free (x - 1/2)^2 = 1/4 - x + x^2 must fail
        let repeated = QPoly::new(vec![
            BigRat::from_ratio(1, 4).unwrap(),
            BigRat::from_i64(-1),
            BigRat::from_i64(1),
        ]);
        assert!(!is_square_free(&repeated).unwrap());
        assert!(
            certify_sturm_interval(&repeated, &BigRat::from_i64(0), &BigRat::from_i64(1)).is_err()
        );
    }
}
