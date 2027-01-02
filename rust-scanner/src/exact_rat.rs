//! Zero-float arbitrary-precision signed integer (`BigInt`) and exact reduced rational (`BigRat`).
//!
//! Uses base `10^9` little-endian `u32` limbs with zero external dependencies and zero
//! IEEE-754 floating-point arithmetic.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::str::FromStr;

const BASE: u64 = 1_000_000_000;
const BASE_DIGITS: usize = 9;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigInt {
    /// `true` iff strictly negative (`limbs` is never empty when `neg` is `true`).
    neg: bool,
    /// Little-endian base-`10^9` limbs; empty represents `0`.
    limbs: Vec<u32>,
}

impl BigInt {
    fn small(&self) -> Option<i128> {
        self.limbs.iter().rev().try_fold(0_i128, |v, &digit| {
            let d = i128::from(digit);
            v.checked_mul(i128::from(BASE))?
                .checked_add(if self.neg { -d } else { d })
        })
    }

    fn expanded(value: i128) -> Self {
        let mut mag = value.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % u128::from(BASE)) as u32);
            mag /= u128::from(BASE);
        }
        Self {
            neg: value < 0,
            limbs,
        }
    }

    pub fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    pub fn one() -> Self {
        Self::from_i64(1)
    }

    pub fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mag = v.unsigned_abs();
        Self::from_u64_with_sign(mag, neg)
    }

    pub fn from_u64(v: u64) -> Self {
        Self::from_u64_with_sign(v, false)
    }

    fn from_u64_with_sign(mut mag: u64, neg: bool) -> Self {
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % BASE) as u32);
            mag /= BASE;
        }
        let mut out = Self { neg, limbs };
        out.normalize();
        out
    }

    fn normalize(&mut self) {
        while matches!(self.limbs.last(), Some(&0)) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_negative(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    pub fn is_positive(&self) -> bool {
        !self.neg && !self.limbs.is_empty()
    }

    pub fn is_one(&self) -> bool {
        !self.neg && self.limbs.len() == 1 && self.limbs[0] == 1
    }

    pub fn abs(&self) -> Self {
        Self {
            neg: false,
            limbs: self.limbs.clone(),
        }
    }

    fn cmp_abs(a: &[u32], b: &[u32]) -> Ordering {
        match a.len().cmp(&b.len()) {
            Ordering::Equal => {
                for i in (0..a.len()).rev() {
                    match a[i].cmp(&b[i]) {
                        Ordering::Equal => continue,
                        non_eq => return non_eq,
                    }
                }
                Ordering::Equal
            }
            non_eq => non_eq,
        }
    }

    fn add_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let s = av + bv + carry;
            out.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Precondition: `a >= b` in magnitude.
    fn sub_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for (i, &digit) in a.iter().enumerate() {
            let av = digit as i64;
            let bv = *b.get(i).unwrap_or(&0) as i64;
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while matches!(out.last(), Some(&0)) {
            out.pop();
        }
        out
    }

    fn mul_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u64; a.len() + b.len()];
        for (i, &av) in a.iter().enumerate() {
            let av64 = av as u64;
            let mut carry: u64 = 0;
            for (j, &bv) in b.iter().enumerate() {
                let prod = av64 * (bv as u64) + out[i + j] + carry;
                out[i + j] = prod % BASE;
                carry = prod / BASE;
            }
            let mut k = i + b.len();
            while carry > 0 {
                let s = out[k] + carry;
                out[k] = s % BASE;
                carry = s / BASE;
                k += 1;
            }
        }
        let mut res: Vec<u32> = out.into_iter().map(|v| v as u32).collect();
        while matches!(res.last(), Some(&0)) {
            res.pop();
        }
        res
    }

    fn mul_small_abs(a: &[u32], m: u64) -> Vec<u32> {
        if a.is_empty() || m == 0 {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(a.len() + 1);
        let mut carry: u64 = 0;
        for &av in a {
            let prod = (av as u64) * m + carry;
            out.push((prod % BASE) as u32);
            carry = prod / BASE;
        }
        while carry > 0 {
            out.push((carry % BASE) as u32);
            carry /= BASE;
        }
        out
    }

    /// Exact unsigned quotient and remainder `(q, r)` with `a = q * b + r`, `0 <= r < b`.
    fn div_rem_abs(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        assert!(!b.is_empty(), "BigInt division by zero");
        match Self::cmp_abs(a, b) {
            Ordering::Less => return (Vec::new(), a.to_vec()),
            Ordering::Equal => return (vec![1], Vec::new()),
            Ordering::Greater => {}
        }
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem: u64 = 0;
            for i in (0..a.len()).rev() {
                let cur = rem * BASE + (a[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while matches!(q.last(), Some(&0)) {
                q.pop();
            }
            let r = if rem == 0 {
                Vec::new()
            } else {
                vec![rem as u32]
            };
            return (q, r);
        }

        // Base-10^9 long division with exact binary search per quotient limb.
        let mut q = vec![0u32; a.len()];
        let mut rem: Vec<u32> = Vec::new();
        for i in (0..a.len()).rev() {
            // rem = rem * BASE + a[i]
            if !rem.is_empty() || a[i] != 0 {
                rem.insert(0, a[i]);
            }
            if Self::cmp_abs(&rem, b) == Ordering::Less {
                q[i] = 0;
                continue;
            }
            let mut lo: u64 = 1;
            let mut hi: u64 = BASE - 1;
            let mut best: u64 = 0;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = Self::mul_small_abs(b, mid);
                match Self::cmp_abs(&prod, &rem) {
                    Ordering::Less | Ordering::Equal => {
                        best = mid;
                        lo = mid + 1;
                    }
                    Ordering::Greater => {
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    }
                }
            }
            q[i] = best as u32;
            let prod = Self::mul_small_abs(b, best);
            rem = Self::sub_abs(&rem, &prod);
        }
        while matches!(q.last(), Some(&0)) {
            q.pop();
        }
        (q, rem)
    }

    pub fn div_rem(&self, rhs: &Self) -> (Self, Self) {
        assert!(!rhs.is_zero(), "BigInt division by zero");
        let (q_limbs, r_limbs) = Self::div_rem_abs(&self.limbs, &rhs.limbs);
        let mut q = Self {
            neg: self.neg != rhs.neg,
            limbs: q_limbs,
        };
        let mut r = Self {
            neg: self.neg,
            limbs: r_limbs,
        };
        q.normalize();
        r.normalize();
        (q, r)
    }

    pub fn gcd(a: &Self, b: &Self) -> Self {
        if let (Some(x), Some(y)) = (a.small(), b.small()) {
            let (mut m, mut n) = (x.unsigned_abs(), y.unsigned_abs());
            while n != 0 {
                (m, n) = (n, m % n);
            }
            if let Ok(g) = i128::try_from(m) {
                return Self::expanded(g);
            }
        }
        let mut x = a.abs();
        let mut y = b.abs();
        while !y.is_zero() {
            let (_, r) = x.div_rem(&y);
            x = y;
            y = r;
        }
        x
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_abs(&self.limbs, &other.limbs),
            (true, true) => Self::cmp_abs(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for &BigInt {
    type Output = BigInt;
    fn neg(self) -> BigInt {
        if self.is_zero() {
            BigInt::zero()
        } else {
            BigInt {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }
}

impl Neg for BigInt {
    type Output = BigInt;
    fn neg(mut self) -> BigInt {
        if !self.is_zero() {
            self.neg = !self.neg;
        }
        self
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, rhs: &BigInt) -> BigInt {
        if let Some(v) = self.small().and_then(|x| x.checked_add(rhs.small()?)) {
            return BigInt::expanded(v);
        }
        if self.neg == rhs.neg {
            let mut out = BigInt {
                neg: self.neg,
                limbs: BigInt::add_abs(&self.limbs, &rhs.limbs),
            };
            out.normalize();
            out
        } else {
            match BigInt::cmp_abs(&self.limbs, &rhs.limbs) {
                Ordering::Equal => BigInt::zero(),
                Ordering::Greater => {
                    let mut out = BigInt {
                        neg: self.neg,
                        limbs: BigInt::sub_abs(&self.limbs, &rhs.limbs),
                    };
                    out.normalize();
                    out
                }
                Ordering::Less => {
                    let mut out = BigInt {
                        neg: rhs.neg,
                        limbs: BigInt::sub_abs(&rhs.limbs, &self.limbs),
                    };
                    out.normalize();
                    out
                }
            }
        }
    }
}

impl Sub for &BigInt {
    type Output = BigInt;
    fn sub(self, rhs: &BigInt) -> BigInt {
        let neg_rhs = -rhs;
        self + &neg_rhs
    }
}

impl Mul for &BigInt {
    type Output = BigInt;
    fn mul(self, rhs: &BigInt) -> BigInt {
        if let Some(v) = self.small().and_then(|x| x.checked_mul(rhs.small()?)) {
            return BigInt::expanded(v);
        }
        let mut out = BigInt {
            neg: self.neg != rhs.neg,
            limbs: BigInt::mul_abs(&self.limbs, &rhs.limbs),
        };
        out.normalize();
        out
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.limbs.is_empty() {
            return f.write_str("0");
        }
        if self.neg {
            f.write_str("-")?;
        }
        let last = self.limbs.len() - 1;
        write!(f, "{}", self.limbs[last])?;
        for i in (0..last).rev() {
            write!(f, "{:0width$}", self.limbs[i], width = BASE_DIGITS)?;
        }
        Ok(())
    }
}

impl FromStr for BigInt {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let trimmed = s.trim();
        if trimmed.is_empty() {
            return Err("empty integer string".to_string());
        }
        let (neg, digits) = if let Some(rest) = trimmed.strip_prefix('-') {
            (true, rest)
        } else if let Some(rest) = trimmed.strip_prefix('+') {
            (false, rest)
        } else {
            (false, trimmed)
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid integer literal '{s}'"));
        }
        let mut limbs = Vec::new();
        let mut end = digits.len();
        while end > 0 {
            let start = end.saturating_sub(BASE_DIGITS);
            let chunk = &digits[start..end];
            let val: u32 = chunk
                .parse()
                .map_err(|_| format!("invalid integer chunk '{chunk}'"))?;
            limbs.push(val);
            end = start;
        }
        let mut out = Self { neg, limbs };
        out.normalize();
        Ok(out)
    }
}

/// Exact canonical reduced rational `num / den` with `den > 0` and `gcd(|num|, den) = 1`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigRat {
    num: BigInt,
    den: BigInt,
}

impl BigRat {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigInt::one(),
        }
    }

    pub fn from_i64(v: i64) -> Self {
        Self {
            num: BigInt::from_i64(v),
            den: BigInt::one(),
        }
    }

    pub fn from_ratio(num: i64, den: i64) -> Result<Self, String> {
        Self::new(BigInt::from_i64(num), BigInt::from_i64(den))
    }

    pub fn new(mut num: BigInt, mut den: BigInt) -> Result<Self, String> {
        if den.is_zero() {
            return Err("rational denominator must be nonzero".to_string());
        }
        if num.is_zero() {
            return Ok(Self::zero());
        }
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        let g = BigInt::gcd(&num, &den);
        if !g.is_one() {
            let (qn, _) = num.div_rem(&g);
            let (qd, _) = den.div_rem(&g);
            num = qn;
            den = qd;
        }
        Ok(Self { num, den })
    }

    pub fn num(&self) -> &BigInt {
        &self.num
    }

    pub fn den(&self) -> &BigInt {
        &self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    pub fn signum(&self) -> i8 {
        if self.num.is_positive() {
            1
        } else if self.num.is_negative() {
            -1
        } else {
            0
        }
    }

    pub fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, String> {
        let trimmed = s.trim();
        if let Some((n, d)) = trimmed.split_once('/') {
            let num = BigInt::from_str(n)?;
            let den = BigInt::from_str(d)?;
            Self::new(num, den)
        } else {
            let num = BigInt::from_str(trimmed)?;
            Ok(Self {
                num,
                den: BigInt::one(),
            })
        }
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = &self.num * &other.den;
        let rhs = &other.num * &self.den;
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for &BigRat {
    type Output = BigRat;
    fn neg(self) -> BigRat {
        BigRat {
            num: -&self.num,
            den: self.den.clone(),
        }
    }
}

impl Neg for BigRat {
    type Output = BigRat;
    fn neg(self) -> BigRat {
        -&self
    }
}

impl Add for &BigRat {
    type Output = BigRat;
    fn add(self, rhs: &BigRat) -> BigRat {
        let num = &(&self.num * &rhs.den) + &(&rhs.num * &self.den);
        let den = &self.den * &rhs.den;
        BigRat::new(num, den).expect("nonzero denominator")
    }
}

impl Sub for &BigRat {
    type Output = BigRat;
    fn sub(self, rhs: &BigRat) -> BigRat {
        let num = &(&self.num * &rhs.den) - &(&rhs.num * &self.den);
        let den = &self.den * &rhs.den;
        BigRat::new(num, den).expect("nonzero denominator")
    }
}

impl Mul for &BigRat {
    type Output = BigRat;
    fn mul(self, rhs: &BigRat) -> BigRat {
        let num = &self.num * &rhs.num;
        let den = &self.den * &rhs.den;
        BigRat::new(num, den).expect("nonzero denominator")
    }
}

impl Div for &BigRat {
    type Output = BigRat;
    fn div(self, rhs: &BigRat) -> BigRat {
        assert!(!rhs.is_zero(), "BigRat division by zero");
        let num = &self.num * &rhs.den;
        let den = &self.den * &rhs.num;
        BigRat::new(num, den).expect("nonzero denominator")
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bigint_arithmetic_and_gcd() {
        let a = BigInt::from_str("123456789012345678901234567890").unwrap();
        let b = BigInt::from_str("987654321098765432109876543210").unwrap();
        let sum = &a + &b;
        assert_eq!(sum.to_string(), "1111111110111111111011111111100");
        let prod = &a * &b;
        let (q, r) = prod.div_rem(&b);
        assert_eq!(q, a);
        assert!(r.is_zero());
        let g = BigInt::gcd(&BigInt::from_i64(462), &BigInt::from_i64(1071));
        assert_eq!(g, BigInt::from_i64(21));
    }

    #[test]
    fn bigrat_reduction_and_order() {
        let r1 = BigRat::from_ratio(6, 8).unwrap();
        let r2 = BigRat::from_ratio(3, 4).unwrap();
        assert_eq!(r1, r2);
        assert_eq!(r1.to_string(), "3/4");
        let r3 = BigRat::from_ratio(-2, -4).unwrap();
        assert_eq!(r3.to_string(), "1/2");
        assert!(r3 < r1);
        assert_eq!((&r1 + &r3).to_string(), "5/4");
        assert_eq!((&r1 / &r3).to_string(), "3/2");
    }
}

#[test]
fn promotion_is_exact() {
    let a = BigInt::expanded(i128::MAX);
    let b = BigInt::expanded(i128::MIN);
    assert_eq!(
        (&a + &BigInt::one()).to_string(),
        i128::MIN.unsigned_abs().to_string()
    );
    assert_eq!(
        (&b * &b).to_string(),
        "28948022309329048855892746252171976963317496166410141009864396001978282409984"
    );
}
