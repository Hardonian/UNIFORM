//! Exact best responses over Q or a shared real root. Keep expressions reduced
//! modulo the defining polynomial and resolve signs at the selected root.
use crate::{
    exact_rat::BigRat as Q,
    strict::{array, ensure, interval, poly, q, size, string},
    sturm::{QPoly as N, certify_sturm_interval, poly_gcd},
};
use serde_json::Value as V;
type Check<T> = Result<T, String>;
type Matrix = Vec<Vec<N>>;
fn z() -> N {
    N::zero()
}
fn one() -> N {
    N::constant(Q::one())
}
fn add(a: &N, b: &N) -> N {
    let mut c = a.coeffs().to_vec();
    c.resize(c.len().max(b.coeffs().len()), Q::zero());
    for (v, w) in c.iter_mut().zip(b.coeffs()) {
        *v = &*v + w;
    }
    N::new(c)
}
fn sub(a: &N, b: &N) -> N {
    add(a, &b.neg())
}
fn product(a: &N, b: &N) -> N {
    if a.is_zero() || b.is_zero() {
        return z();
    }
    let mut c = vec![Q::zero(); a.coeffs().len() + b.coeffs().len() - 1];
    for (i, x) in a.coeffs().iter().enumerate() {
        for (j, y) in b.coeffs().iter().enumerate() {
            c[i + j] = &c[i + j] + &(x * y);
        }
    }
    N::new(c)
}

#[derive(Default)]
struct Field(Option<(N, Q, Q)>);
impl Field {
    fn collect(&mut self, v: &V) -> Check<()> {
        if v["kind"] == "algebraic_sturm" {
            let p = poly(&v["poly_coeffs"])?.monic();
            let (mut a, mut b) = interval(&v["interval"])?;
            if let Some((prev, l, h)) = &self.0 {
                ensure(*prev == p, "incompatible defining polynomials")?;
                a = a.max(l.clone());
                b = b.min(h.clone());
            }
            certify_sturm_interval(&p, &a, &b)?;
            self.0 = Some((p, a, b));
        } else if let Some(rows) = v.as_array() {
            for row in rows {
                self.collect(row)?;
            }
        } else if let Some(obj) = v.as_object() {
            for row in obj.values() {
                self.collect(row)?;
            }
        }
        Ok(())
    }
    fn reduce(&self, v: N) -> N {
        if let Some((p, _, _)) = &self.0
            && v.degree() >= p.degree()
        {
            return v.rem(p).expect("nonconstant modulus");
        }
        v
    }
    fn mul(&self, a: &N, b: &N) -> N {
        self.reduce(product(a, b))
    }
    fn num(&self, v: &V) -> Check<N> {
        if v["kind"] == "algebraic_sturm" {
            let expr = match v.get("expr_coeffs") {
                Some(c) => poly(c)?,
                None => N::new(vec![Q::zero(), Q::one()]),
            };
            Ok(self.reduce(expr))
        } else {
            Ok(N::constant(q(v)?))
        }
    }
    fn row(&self, v: &V, n: usize) -> Check<Vec<N>> {
        let row = array(v)?;
        ensure(row.len() == n, "vector length mismatch")?;
        row.iter().map(|x| self.num(x)).collect()
    }
    fn sign(&self, x: &N) -> Check<i8> {
        if x.degree() <= 0 {
            return Ok(x.leading().signum());
        }
        let (p, lo, hi) = self.0.as_ref().ok_or("missing root")?;
        let g = poly_gcd(p, x)?;
        if g.degree() > 0 && g.evaluate(lo).signum() != g.evaluate(hi).signum() {
            return Ok(0);
        }
        let (mut a, mut b) = (lo.clone(), hi.clone());
        let s = p.evaluate(lo).signum();
        for _ in 0..512 {
            let (mut low, mut high) = (Q::zero(), Q::zero());
            for c in x.coeffs().iter().rev() {
                let t = [&low * &a, &low * &b, &high * &a, &high * &b];
                low = t.iter().min().unwrap() + c;
                high = t.iter().max().unwrap() + c;
            }
            if low.is_positive() {
                return Ok(1);
            }
            if high.is_negative() {
                return Ok(-1);
            }
            let m = &(&a + &b) / &Q::from_i64(2);
            match p.evaluate(&m).signum() {
                0 => return Ok(x.evaluate(&m).signum()),
                t if t == s => a = m,
                _ => b = m,
            }
        }
        Err("sign refinement exhausted".into())
    }
    fn inv(&self, x: &N) -> Check<N> {
        ensure(self.sign(x)? != 0, "division by zero")?;
        if x.degree() == 0 {
            return Ok(N::constant(&Q::one() / x.leading()));
        }
        let (p, _, _) = self.0.as_ref().ok_or("missing root")?;
        // Strip factors not vanishing at the chosen root before applying Bezout.
        let mut a = p.div_rem(&poly_gcd(p, x)?)?.0;
        let mut b = x.clone();
        let (mut u, mut v) = (z(), one());
        while !b.is_zero() {
            let (quot, r) = a.div_rem(&b)?;
            (a, b) = (b, r);
            (u, v) = (v.clone(), sub(&u, &product(&quot, &v)));
        }
        ensure(a.degree() == 0, "noninvertible element")?;
        Ok(self.mul(&u, &N::constant(&Q::one() / a.leading())))
    }
    fn simplex(&self, row: &[N]) -> Check<()> {
        let mut sum = z();
        for x in row {
            ensure(self.sign(x)? >= 0, "negative probability")?;
            sum = add(&sum, x);
        }
        ensure(self.sign(&sub(&sum, &one()))? == 0, "unnormalized simplex")
    }
    // Discounted Bellman equations or average reward gain/bias system:
    // (I-P)g=0 and g+(I-P)h=r. Bias is nonunique, gain is unique.
    fn solve(&self, p: &Matrix, r: &Matrix, lam: Option<&Q>) -> Check<Matrix> {
        let n = p.len();
        let m = r[0].len();
        let k = if lam.is_some() { n } else { 2 * n };
        let mut a = vec![vec![z(); k + m]; k];
        for i in 0..n {
            for j in 0..n {
                let delta = if i == j { one() } else { z() };
                let diff = sub(&delta, &p[i][j]);
                if let Some(l) = lam {
                    a[i][j] = add(&diff, &self.mul(&N::constant(l.clone()), &p[i][j]));
                } else {
                    a[i][j] = diff.clone();
                    a[i + n][j + n] = diff;
                    a[i + n][j] = delta;
                }
            }
            for j in 0..m {
                if let Some(l) = lam {
                    a[i][k + j] = self.mul(&N::constant(l.clone()), &r[i][j]);
                } else {
                    a[i + n][k + j] = r[i][j].clone();
                }
            }
        }
        let mut rank = 0;
        for col in 0..k {
            let mut pivot = rank;
            while pivot < k && self.sign(&a[pivot][col])? == 0 {
                pivot += 1;
            }
            if pivot == k {
                ensure(col >= n, "singular gain system")?;
                continue;
            }
            a.swap(rank, pivot);
            let inv = self.inv(&a[rank][col])?;
            for val in &mut a[rank][col..] {
                *val = self.mul(val, &inv);
            }
            let lead = a[rank].clone();
            for (i, row) in a.iter_mut().enumerate() {
                if i == rank || row[col].is_zero() {
                    continue;
                }
                let coef = row[col].clone();
                for j in col..k + m {
                    row[j] = sub(&row[j], &self.mul(&lead[j], &coef));
                }
            }
            rank += 1;
        }
        Ok(a[..n].iter().map(|row| row[k..].to_vec()).collect())
    }
}

struct Outcome {
    actions: Vec<usize>,
    reward: Vec<N>,
    next: Vec<N>,
    exit: N,
    live: Vec<N>,
}
struct Game<'a> {
    f: &'a Field,
    states: Vec<String>,
    rows: Vec<Vec<Outcome>>,
    mix: Vec<Matrix>,
    lam: Option<Q>,
    continuation: Option<Vec<N>>,
    absorbing: bool,
}
fn combos(sizes: &[usize]) -> Check<Vec<Vec<usize>>> {
    let mut out = vec![vec![]];
    for &n in sizes {
        ensure(
            n > 0 && n.saturating_mul(out.len()) <= 65536,
            "policy search limit",
        )?;
        out = out
            .into_iter()
            .flat_map(|p| {
                (0..n).map(move |a| {
                    let mut v = p.clone();
                    v.push(a);
                    v
                })
            })
            .collect();
    }
    Ok(out)
}
impl<'a> Game<'a> {
    fn parse(v: &V, f: &'a Field, n: usize) -> Check<Self> {
        let g = &v["game_definition"];
        let s = &v["strategy_profile"];
        let family = string(&v["game_family"])?;
        let quitting = matches!(family, "quitting" | "cyclic");
        let absorbing = family == "absorbing";
        let markov = family == "multi_state_non_absorbing";
        let expected = if quitting {
            "periodic_quitting"
        } else if absorbing {
            "stationary_absorbing"
        } else if markov {
            "stationary_markov"
        } else {
            "mixed_normal_form"
        };
        ensure(s["kind"] == expected, "strategy kind mismatch")?;
        let states: Vec<String> = if quitting {
            let count = array(&s["phases"])?.len();
            ensure(
                count <= 16 && s.get("period").is_none_or(|p| size(p) == Ok(count)),
                "period mismatch or limit",
            )?;
            (0..count).map(|i| format!("phase_{i}")).collect()
        } else if markov {
            array(&g["states"])?
                .iter()
                .map(|x| Ok(string(x)?.to_owned()))
                .collect::<Check<_>>()?
        } else {
            vec![String::new()]
        };
        ensure(
            states.len() <= 128
                && states
                    .iter()
                    .collect::<std::collections::BTreeSet<_>>()
                    .len()
                    == states.len(),
            "invalid state count",
        )?;
        let dc = &g["discount_convention"];
        let lam = if markov && v["payoff_semantics"] == "discounted_normalized" {
            ensure(
                dc["mode"] == "lambda_normalized",
                "missing normalized discount",
            )?;
            let l = q(&dc["lambda"])?;
            ensure(l.is_positive() && l < Q::one(), "invalid lambda")?;
            if let Some(scale) = dc.get("scaling_factor") {
                let k = q(scale)?;
                ensure(
                    k == Q::one() || &k * &l == Q::one(),
                    "discount scaling mismatch",
                )?;
            }
            Some(l)
        } else {
            ensure(dc["mode"] != "lambda_normalized", "unexpected discount")?;
            None
        };
        let mut mix = vec![];
        let mut rows = vec![];
        for (i, state) in states.iter().enumerate() {
            let mut strat = vec![];
            if quitting || absorbing {
                let probs = if quitting {
                    &s["phases"][i]
                } else {
                    &s["quit_probabilities"]
                };
                for x in f.row(probs, n)? {
                    strat.push(vec![sub(&one(), &x), x]);
                }
            } else {
                let (acts, mixed) = if markov {
                    (&g["state_actions"][state], &s["state_strategies"][state])
                } else {
                    (&g["actions"], &s["mixed_strategies"])
                };
                ensure(
                    array(acts)?.len() == n && array(mixed)?.len() == n,
                    "wrong player count",
                )?;
                for j in 0..n {
                    strat.push(f.row(&mixed[j], array(&acts[j])?.len())?);
                }
            }
            for row in &strat {
                f.simplex(row)?;
            }
            let mut outcomes = vec![];
            let sizes = strat.iter().map(Vec::len).collect::<Vec<_>>();
            for actions in combos(&sizes)? {
                let mut next = vec![];
                let mut exit = one();
                let mut live = vec![];
                let reward = if quitting || absorbing {
                    let mask = actions.iter().rev().fold(0, |m, a| 2 * m + a);
                    let key = mask.to_string();
                    if absorbing {
                        let t = &g["absorbing_table"];
                        exit = f.num(&t["exit_prob"][&key])?;
                        f.simplex(&[exit.clone(), sub(&one(), &exit)])?;
                        live = f.row(&t["live_payoff"][&key], n)?;
                        f.row(&t["exit_payoff"][&key], n)?
                    } else if mask == 0 {
                        exit = z();
                        vec![z(); n]
                    } else {
                        f.row(&g["payoffs"][&key], n)?
                    }
                } else {
                    let key = actions
                        .iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join(",");
                    if markov {
                        let dist = g["transitions"][state][&key]
                            .as_object()
                            .ok_or("missing distribution")?;
                        ensure(
                            dist.keys().all(|k| states.contains(k)),
                            "unknown next state",
                        )?;
                        for name in &states {
                            next.push(match dist.get(name) {
                                Some(x) => f.num(x)?,
                                None => z(),
                            });
                        }
                        f.simplex(&next)?;
                        f.row(&g["stage_rewards"][state][&key], n)?
                    } else {
                        f.row(&g["payoff_tensor"][&key], n)?
                    }
                };
                outcomes.push(Outcome {
                    actions,
                    reward,
                    next,
                    exit,
                    live,
                });
            }
            rows.push(outcomes);
            mix.push(strat);
        }
        let continuation = if quitting {
            Some(f.row(&g["continuation"], n)?)
        } else {
            None
        };
        Ok(Self {
            f,
            states,
            rows,
            mix,
            lam,
            continuation,
            absorbing,
        })
    }
    fn eval(&self, dev: Option<(usize, &[usize])>) -> Check<Matrix> {
        let n = self.mix[0].len();
        let k = self.states.len();
        let f = self.f;
        let mut r = vec![vec![z(); n]; k];
        let mut p = vec![vec![z(); k]; k];
        let mut live = vec![z(); n];
        let mut survival = vec![one(); k];
        for (i, rows) in self.rows.iter().enumerate() {
            for o in rows {
                let mut w = one();
                for (j, &a) in o.actions.iter().enumerate() {
                    if let Some((player, choices)) = dev
                        && j == player
                    {
                        if choices[i] != a {
                            w = z();
                            break;
                        }
                    } else {
                        w = f.mul(&w, &self.mix[i][j][a]);
                    }
                }
                if w.is_zero() {
                    continue;
                }
                let exit = f.mul(&w, &o.exit);
                survival[i] = sub(&survival[i], &exit);
                for (x, y) in r[i].iter_mut().zip(&o.reward) {
                    *x = add(x, &f.mul(&exit, y));
                }
                for (x, y) in live.iter_mut().zip(&o.live) {
                    *x = add(x, &f.mul(&w, y));
                }
                for (x, y) in p[i].iter_mut().zip(&o.next) {
                    *x = add(x, &f.mul(&w, y));
                }
            }
        }
        if self.continuation.is_some() || self.absorbing {
            let d = sub(&one(), &survival.iter().fold(one(), |x, y| f.mul(&x, y)));
            if f.sign(&d)? == 0 {
                return Ok(vec![self.continuation.clone().unwrap_or(live); k]);
            }
            let inv = f.inv(&d)?;
            let mut out = vec![vec![z(); n]; k];
            for (start, row) in out.iter_mut().enumerate() {
                let mut prefix = inv.clone();
                for offset in 0..k {
                    let i = (start + offset) % k;
                    for (x, y) in row.iter_mut().zip(&r[i]) {
                        *x = add(x, &f.mul(&prefix, y));
                    }
                    prefix = f.mul(&prefix, &survival[i]);
                }
            }
            Ok(out)
        } else if self.rows[0][0].next.is_empty() {
            Ok(r)
        } else {
            f.solve(&p, &r, self.lam.as_ref())
        }
    }
}
pub fn verify(v: &V, out: &mut Option<String>) -> Check<()> {
    crate::witness::check(v)?;
    let mut f = Field::default();
    for key in [
        "epsilon",
        "value_vector",
        "strategy_profile",
        "p2_bounds",
        "max_unilateral_regret",
        "payoff_bound",
        "nonexistence_claim",
    ] {
        f.collect(&v[key])?;
    }
    let eps = f.num(&v["epsilon"])?;
    ensure(f.sign(&eps)? >= 0, "negative epsilon")?;
    let n = size(&v["game_definition"]["players"])?;
    ensure(n <= 128, "player limit")?;
    if v["certificate_kind"] == "nonexistence_certificate" {
        let threshold = f.num(&v["nonexistence_claim"]["threshold_epsilon"])?;
        ensure(
            f.sign(&eps)? > 0 && f.sign(&sub(&eps, &threshold))? == 0,
            "invalid threshold",
        )?;
        return ensure(v.get("p2_bounds").is_none(), "P2 requires values");
    }
    let game = Game::parse(v, &f, n)?;
    let base = game.eval(None)?;
    let values = &v["value_vector"];
    for (i, row) in base.iter().enumerate() {
        let raw = if values.is_array() && (game.continuation.is_some() || game.states[0].is_empty())
        {
            if i > 0 {
                continue;
            }
            values
        } else {
            ensure(
                !game.states[0].is_empty()
                    && values.as_object().is_some_and(|o| o.len() == base.len()),
                "wrong value map",
            )?;
            &values[&game.states[i]]
        };
        for (a, b) in f.row(raw, n)?.iter().zip(row) {
            ensure(f.sign(&sub(a, b))? == 0, "value mismatch")?;
        }
    }
    if let Some(bounds) = v.get("p2_bounds") {
        let lo = f.row(&bounds["liminf_lower"], n)?;
        let hi = f.row(&bounds["limsup_upper"], n)?;
        for j in 0..n {
            ensure(
                f.sign(&sub(&sub(&hi[j], &lo[j]), &add(&eps, &eps)))? <= 0,
                "P2 width",
            )?;
            // P2 periodic envelopes refer to the initial phase, as in the Python oracle.
            for row in if game.continuation.is_some() {
                &base[..1]
            } else {
                &base[..]
            } {
                ensure(
                    f.sign(&sub(&row[j], &lo[j]))? >= 0 && f.sign(&sub(&hi[j], &row[j]))? >= 0,
                    "P2 containment",
                )?;
            }
        }
    }
    let mut max = z();
    for player in 0..n {
        let sizes = game.mix.iter().map(|s| s[player].len()).collect::<Vec<_>>();
        use rayon::prelude::*;
        let best = combos(&sizes)?
            .into_par_iter()
            .map(|actions| -> Check<N> {
                let mut max = z();
                let alt = game.eval(Some((player, &actions)))?;
                for (r, s) in alt.iter().zip(&base) {
                    let diff = sub(&r[player], &s[player]);
                    if f.sign(&sub(&diff, &max))? > 0 {
                        max = diff;
                    }
                }
                Ok(max)
            })
            .try_reduce(z, |a, b| Ok(if f.sign(&sub(&a, &b))? > 0 { a } else { b }))?;
        if f.sign(&sub(&best, &max))? > 0 {
            max = best;
        }
    }
    if max.degree() <= 0 {
        *out = Some(max.leading().to_string());
    }
    ensure(
        f.sign(&sub(&max, &f.num(&v["max_unilateral_regret"])?))? == 0,
        "regret mismatch",
    )?;
    ensure(f.sign(&sub(&max, &eps))? <= 0, "regret exceeds epsilon")?;
    if v["certificate_kind"] == "exact_equilibrium_witness" {
        ensure(f.sign(&eps)? == 0, "nonzero exact epsilon")?;
    }
    let bound = &v["payoff_bound"];
    if let Some(scale) = bound.get("scale_factor") {
        let x = f.num(scale)?;
        ensure(f.sign(&x)? > 0, "invalid scale")?;
        if let Some(reg) = bound.get("rescaled_max_regret") {
            ensure(
                f.sign(&sub(&f.mul(&max, &x), &f.num(reg)?))? == 0,
                "rescaled regret mismatch",
            )?;
        }
    }
    Ok(())
}
