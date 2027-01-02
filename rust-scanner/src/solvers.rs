//! Small exact games. LP convention: maximize c.x subject to Ax <= b, x >= 0.
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde_json::{Value, json};
use std::str::FromStr;
type Row = Vec<Q>;
type Mat = Vec<Row>;
type Res<T> = Result<T, String>;
fn zero(n: usize) -> Row {
    vec![Q::zero(); n]
}
fn dot(x: &Row, y: &Row) -> Q {
    x.iter().zip(y).map(|(a, b)| a * b).sum()
}
fn text(x: &Row) -> Vec<String> {
    x.iter().map(ToString::to_string).collect()
}
fn rows(x: &Mat) -> Vec<Vec<String>> {
    x.iter().map(text).collect()
}
fn array(v: &Value) -> Res<&Vec<Value>> {
    v.as_array()
        .filter(|a| !a.is_empty() && a.len() <= 256)
        .ok_or("array dimension".into())
}
fn number(v: &Value) -> Res<Q> {
    let s = v.as_str().ok_or("use rational strings")?;
    if s.len() > 256 {
        return Err("integer limit".into());
    }
    Q::from_str(s).map_err(|_| "invalid rational".into())
}
fn row(v: &Value) -> Res<Row> {
    array(v)?.iter().map(number).collect()
}
fn matrix(v: &Value) -> Res<Mat> {
    let a: Mat = array(v)?.iter().map(row).collect::<Res<_>>()?;
    if a.iter().any(|r| r.len() != a[0].len()) {
        return Err("ragged matrix".into());
    }
    Ok(a)
}
fn transpose(a: &Mat) -> Mat {
    (0..a[0].len())
        .map(|j| a.iter().map(|r| r[j].clone()).collect())
        .collect()
}
fn submul(r: &mut Row, p: &Row, k: Q) {
    if !k.is_zero() {
        for (x, y) in r.iter_mut().zip(p) {
            *x -= y * &k;
        }
    }
}
fn pivot(t: &mut Mat, i: usize, j: usize) {
    let d = t[i][j].clone();
    for x in &mut t[i] {
        *x /= &d
    }
    let p = t[i].clone();
    for (l, r) in t.iter_mut().enumerate() {
        if i != l {
            let k = r[j].clone();
            submul(r, &p, k)
        }
    }
}
fn ratio(t: &[Row], base: &[usize], j: usize) -> Option<usize> {
    (0..base.len())
        .filter(|&i| t[i][j] > Q::zero())
        .min_by_key(|&i| (t[i].last().unwrap() / &t[i][j], base[i]))
}
enum Solution {
    Optimal(Row, Q),
    Infeasible(Row),
    Unbounded,
}
fn lp(a: &Mat, b: &Row, c: &Row) -> Res<Solution> {
    let (n, m) = (c.len(), a.len());
    if m != b.len() || a.iter().any(|r| r.len() != n) || m > 512 || n > 256 {
        return Err("LP dimensions".into());
    }
    let h = n + m;
    let rhs = h + m;
    let mut t = vec![zero(rhs + 1); m + 1];
    let mut base = Vec::new();
    for (i, r) in a.iter().enumerate() {
        t[i][..n].clone_from_slice(r);
        t[i][n + i] = Q::one();
        t[i][rhs] = b[i].clone();
        if b[i] < Q::zero() {
            for x in &mut t[i] {
                *x = -x.clone()
            }
            t[i][h + i] = Q::one();
            base.push(h + i)
        } else {
            base.push(n + i)
        }
    }
    for phase in 0..2 {
        let mut obj = zero(rhs + 1);
        if phase == 0 {
            obj[h..rhs].fill(Q::one())
        } else {
            for (j, x) in c.iter().enumerate() {
                obj[j] = -x
            }
        }
        for (i, &j) in base.iter().enumerate() {
            let k = obj[j].clone();
            submul(&mut obj, &t[i], k)
        }
        t[m] = obj;
        let mut count = 0;
        while let Some(j) = (0..h).find(|&j| t[m][j] < Q::zero()) {
            count += 1;
            if count > 10000 {
                return Err("pivot limit".into());
            }
            let Some(i) = ratio(&t, &base, j) else {
                return Ok(Solution::Unbounded);
            };
            pivot(&mut t, i, j);
            base[i] = j;
        }
        if phase == 0 {
            if t[m][rhs] < Q::zero() {
                return Ok(Solution::Infeasible(t[m][n..h].to_vec()));
            }
            for (i, slot) in base.iter_mut().enumerate() {
                if *slot >= h
                    && let Some(j) = (0..h).find(|&j| !t[i][j].is_zero())
                {
                    pivot(&mut t, i, j);
                    *slot = j
                }
            }
        }
    }
    let mut x = zero(n);
    for (i, &j) in base.iter().enumerate() {
        if j < n {
            x[j] = t[i][rhs].clone()
        }
    }
    Ok(Solution::Optimal(x, t[m][rhs].clone()))
}
fn simplex(a: &Mat, b: &Row, c: &Row) -> Res<Value> {
    Ok(match lp(a, b, c)? {
        Solution::Optimal(x, v) => json!({"status":"optimal","x":text(&x),"value":v.to_string()}),
        Solution::Unbounded => json!({"status":"unbounded"}),
        Solution::Infeasible(y) => json!({"status":"infeasible","farkas":text(&y)}),
    })
}
fn mass(a: &mut Mat, b: &mut Row, n: usize) {
    for s in [Q::one(), -Q::one()] {
        a.push(vec![s.clone(); n]);
        b.push(s)
    }
}
fn correlated(a: &Mat, b: &Mat) -> Res<Value> {
    let (m, n) = (a.len(), a[0].len());
    let mut constraints = Vec::new();
    for (r, c, u, flip) in [(m, n, a.clone(), false), (n, m, transpose(b), true)] {
        for i in 0..r {
            for j in 0..r {
                if i != j {
                    let mut d = zero(m * n);
                    for k in 0..c {
                        d[if flip { k * n + i } else { i * n + k }] = &u[j][k] - &u[i][k]
                    }
                    constraints.push(d)
                }
            }
        }
    }
    let mut rhs = zero(constraints.len());
    mass(&mut constraints, &mut rhs, m * n);
    simplex(&constraints, &rhs, &zero(m * n))
}
fn positive(a: &Mat) -> Mat {
    let shift = Q::one() - a.iter().flatten().min().unwrap();
    a.iter()
        .map(|r| r.iter().map(|x| x + &shift).collect())
        .collect()
}
fn normalize(v: &mut [Q]) -> Res<()> {
    let s: Q = v.iter().sum();
    if s.is_zero() {
        return Err("empty strategy".into());
    }
    for x in v {
        *x /= &s
    }
    Ok(())
}
fn lemke(a: &Mat, b: &Mat, drop: usize) -> Res<Option<Row>> {
    let m = a.len();
    let n = m + a[0].len();
    let mut t = vec![zero(2 * n + 1); n];
    let mut basis: Vec<_> = (n..2 * n).collect();
    for (i, r) in t.iter_mut().enumerate() {
        r[n + i] = Q::one();
        r[2 * n] = Q::one()
    }
    for (i, r) in positive(a).into_iter().enumerate() {
        t[i][m..n].clone_from_slice(&r)
    }
    for (i, r) in transpose(&positive(b)).into_iter().enumerate() {
        t[m + i][..m].clone_from_slice(&r)
    }
    let mut j = drop;
    for _ in 0..2000 {
        let Some(i) = ratio(&t, &basis, j) else {
            return Ok(None);
        };
        pivot(&mut t, i, j);
        let left = std::mem::replace(&mut basis[i], j);
        if left % n == drop {
            let mut v = zero(n);
            for (k, &l) in basis.iter().enumerate() {
                if l < n {
                    v[l] = t[k][2 * n].clone()
                }
            }
            if normalize(&mut v[..m]).is_err() || normalize(&mut v[m..]).is_err() {
                return Ok(None);
            }
            return Ok(Some(v));
        }
        j = (left + n) % (2 * n);
    }
    Ok(None)
}
// Find a distribution on J making every action in I a best response.
fn response(a: &Mat, i: usize, j: usize) -> Res<Option<Row>> {
    let n = a[0].len();
    let mut lhs = Vec::new();
    for (k, r) in a.iter().enumerate() {
        if i >> k & 1 == 1 {
            for other in a {
                lhs.push(other.iter().zip(r).map(|(x, y)| x - y).collect())
            }
        }
    }
    for k in 0..n {
        if j >> k & 1 == 0 {
            let mut e = zero(n);
            e[k] = Q::one();
            lhs.push(e)
        }
    }
    let mut rhs = zero(lhs.len());
    mass(&mut lhs, &mut rhs, n);
    if let Solution::Optimal(v, _) = lp(&lhs, &rhs, &zero(n))? {
        Ok(Some(v))
    } else {
        Ok(None)
    }
}
fn nash(a: &Mat, b: &Mat, support: bool) -> Res<(Row, Row)> {
    let m = a.len();
    let n = a[0].len();
    let bt = transpose(b);
    if !support {
        for d in 0..m + n {
            if let Some(mut v) = lemke(a, b, d)? {
                let y = v.split_off(m);
                return Ok((v, y));
            }
        }
    }
    if m + n > 13 {
        return Err("support enumeration limit".into());
    }
    for i in 1..1 << m {
        for j in 1..1 << n {
            if let Some(y) = response(a, i, j)?
                && let Some(x) = response(&bt, j, i)?
            {
                return Ok((x, y));
            }
        }
    }
    Err("no solution".into())
}
fn solve(mut a: Mat, b: Row) -> Option<Row> {
    let n = b.len();
    for (r, x) in a.iter_mut().zip(b) {
        r.push(x)
    }
    for j in 0..n {
        let i = (j..n).find(|&i| !a[i][j].is_zero())?;
        a.swap(i, j);
        pivot(&mut a, j, j)
    }
    Some(a.into_iter().map(|mut r| r.pop().unwrap()).collect())
}
fn shapley(v: &Value) -> Res<Value> {
    let g: Vec<Mat> = array(&v["rewards"])?
        .iter()
        .map(matrix)
        .collect::<Res<_>>()?;
    let p: Vec<Mat> = array(&v["transitions"])?
        .iter()
        .map(matrix)
        .collect::<Res<_>>()?;
    let n = g.len();
    if n > 16
        || p.len() != n
        || g.iter().zip(&p).any(|(r, t)| {
            r.len() + r[0].len() > 12
                || t.len() != r.len() * r[0].len()
                || t.iter().any(|x| {
                    x.len() != n
                        || x.iter().any(|q| q < &Q::zero())
                        || x.iter().sum::<Q>() != Q::one()
                })
        })
    {
        return Err("transition dimensions or mass".into());
    }
    let steps = v["steps"].as_u64().unwrap_or(12);
    if !(1..=128).contains(&steps) {
        return Err("step limit".into());
    }
    let mut out = Vec::new();
    let mut candidates = Vec::new();
    let mut previous = Q::one();
    for l in row(&v["lambdas"])? {
        if l <= Q::zero() || l > previous {
            return Err("expected decreasing discounts in (0,1]".into());
        }
        previous = l.clone();
        let d = Q::one() - &l;
        let mut values = zero(n);
        let mut fixed = false;
        let mut residual = Q::zero();
        for step in 0..=steps {
            let mut update = Vec::new();
            let mut lhs = Vec::new();
            let mut rhs = Vec::new();
            for (s, r) in g.iter().enumerate() {
                let k = r[0].len();
                let a: Mat = r
                    .iter()
                    .enumerate()
                    .map(|(i, x)| {
                        x.iter()
                            .enumerate()
                            .map(|(j, y)| &l * y + &d * dot(&p[s][i * k + j], &values))
                            .collect()
                    })
                    .collect();
                let neg: Mat = a.iter().map(|r| r.iter().map(|x| -x).collect()).collect();
                let (x, y) = nash(&a, &neg, false)?;
                let expected =
                    |m: &Mat| -> Q { x.iter().zip(m).map(|(w, row)| w * dot(row, &y)).sum() };
                update.push(expected(&a));
                let mut eq = zero(n);
                eq[s] = Q::one();
                for (i, w) in x.iter().enumerate() {
                    for (j, z) in y.iter().enumerate() {
                        submul(&mut eq, &p[s][i * k + j], &d * w * z)
                    }
                }
                lhs.push(eq);
                rhs.push(&l * expected(r));
            }
            residual = values
                .iter()
                .zip(&update)
                .map(|(a, b)| if a > b { a - b } else { b - a })
                .max()
                .unwrap();
            fixed = residual.is_zero();
            if fixed || step == steps {
                break;
            }
            values = if v["method"] == "policy" {
                solve(lhs, rhs).ok_or("singular policy")?
            } else {
                update
            };
            if values
                .iter()
                .any(|q| q.numer().bits().max(q.denom().bits()) > 8192)
            {
                return Err("iterate bit limit".into());
            }
        }
        out.push(json!({"lambda":l.to_string(),"values":text(&values),"fixed":fixed,"residual":residual.to_string(),"error_bound":(&residual/&l).to_string()}));
        candidates.push(values);
    }
    let asymptote = if candidates.len() >= 3 {
        let tail = &candidates[candidates.len() - 3..];
        let gap = |a: &Row, b: &Row| -> Q { a.iter().zip(b).map(|(u, v)| (u - v) * (u - v)).sum() };
        if gap(&tail[1], &tail[2]) <= gap(&tail[0], &tail[1]) {
            Some(text(&tail[2]))
        } else {
            None
        }
    } else {
        None
    };
    Ok(json!({"sequence":out,"asymptote_candidate":asymptote,"status":"PROPOSED"}))
}
fn clip(v: Mat, a: &Row, b: &Q) -> Res<Mat> {
    let distances: Row = v.iter().map(|x| dot(x, a) - b).collect();
    let mut out = Vec::new();
    for (i, x) in v.iter().enumerate() {
        if distances[i] > Q::zero() {
            continue;
        }
        out.push(x.clone());
        if distances[i].is_zero() {
            continue;
        }
        for (j, y) in v.iter().enumerate() {
            if distances[j] > Q::zero() {
                let t = &distances[i] / (&distances[i] - &distances[j]);
                out.push(x.iter().zip(y).map(|(l, h)| l + &t * (h - l)).collect())
            }
        }
    }
    out.sort();
    out.dedup();
    if out.len() > 256 {
        return Err("vertex limit".into());
    }
    // Discard intersections on non-edges by exact convex membership.
    let mut result = Vec::new();
    for (i, x) in out.iter().enumerate() {
        if out.len() == 1 {
            result.push(x.clone());
            break;
        }
        let mut lhs = Vec::new();
        let mut rhs = Vec::new();
        for (k, z) in x.iter().enumerate() {
            let r: Row = out
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, y)| y[k].clone())
                .collect();
            lhs.push(r.iter().map(|q| -q).collect());
            rhs.push(-z);
            lhs.push(r);
            rhs.push(z.clone())
        }
        mass(&mut lhs, &mut rhs, out.len() - 1);
        if matches!(
            lp(&lhs, &rhs, &zero(out.len() - 1))?,
            Solution::Infeasible(_)
        ) {
            result.push(x.clone())
        }
    }
    Ok(result)
}
fn poly(v: &Value) -> Res<Value> {
    let mut points = matrix(&v["vertices"])?;
    let n = points[0].len();
    if n > 32 {
        return Err("dimension limit".into());
    }
    if v["op"] == "aps" {
        let i = v["player"]
            .as_u64()
            .filter(|&k| k < n as u64)
            .ok_or("player")? as usize;
        let q = row(&v["quit"])?;
        if q.len() != n {
            return Err("payoff dimension".into());
        }
        points.push(q);
        let mut e = zero(n);
        e[i] = Q::one();
        points = clip(points, &e, &Q::zero())?;
        for j in 0..n {
            let mut d = zero(n);
            d[j] = -Q::one();
            points = clip(points, &d, &Q::zero())?
        }
    } else {
        for h in array(&v["halfspaces"])? {
            let mut a = row(h)?;
            if a.len() != n + 1 {
                return Err("halfspace dimension".into());
            }
            let b = a.pop().unwrap();
            points = clip(points, &a, &b)?
        }
    }
    Ok(json!({"vertices":rows(&points)}))
}
pub fn request(raw: &str) -> Res<String> {
    if raw.len() > 1_000_000 {
        return Err("input limit".into());
    }
    let v: Value = serde_json::from_str(raw).map_err(|e| e.to_string())?;
    let result = match v["op"].as_str().ok_or("op")? {
        "lp" => simplex(&matrix(&v["a"])?, &row(&v["b"])?, &row(&v["c"])?)?,
        "aps" | "clip" => poly(&v)?,
        "shapley" => shapley(&v)?,
        op @ ("ce" | "nash" | "pns") => {
            let a = matrix(&v["a"])?;
            let b = matrix(&v["b"])?;
            if a.len() != b.len() || a[0].len() != b[0].len() || a.len() + a[0].len() > 24 {
                return Err("game dimensions".into());
            }
            if op == "ce" {
                correlated(&a, &b)?
            } else {
                let (x, y) = nash(&a, &b, op == "pns")?;
                json!({"x":text(&x),"y":text(&y)})
            }
        }
        _ => return Err("unknown operation".into()),
    };
    Ok(result.to_string())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn infeasible() {
        let result = request(r#"{"op":"lp","a":[["1"],["-1"]],"b":["1","-2"],"c":["1"]}"#).unwrap();
        assert!(result.contains("farkas"));
    }
    #[test]
    fn matching() {
        for op in ["nash", "pns"] {
            let a = json!([["1", "-1"], ["-1", "1"]]);
            let b = json!([["-1", "1"], ["1", "-1"]]);
            let result = request(&json!({"op":op,"a":a,"b":b}).to_string()).unwrap();
            assert_eq!(result.matches("1/2").count(), 4)
        }
    }
}
