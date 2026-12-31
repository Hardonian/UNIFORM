use crate::{
    cert,
    exact_rat::BigRat as Q,
    sturm::{self, QPoly as Poly},
};
use serde::de::{Deserialize, Deserializer, Error, MapAccess, SeqAccess, Visitor};
use serde_json::{Value as V, json};

type Check<T> = Result<T, String>;
pub(crate) fn ensure(ok: bool, msg: &str) -> Check<()> {
    if ok { Ok(()) } else { Err(msg.into()) }
}
pub(crate) fn array(v: &V) -> Check<&Vec<V>> {
    v.as_array().ok_or_else(|| "expected array".into())
}
pub(crate) fn string(v: &V) -> Check<&str> {
    v.as_str().ok_or_else(|| "expected string".into())
}
pub(crate) fn size(v: &V) -> Check<usize> {
    v.as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| "expected natural".into())
}
pub(crate) fn q(v: &V) -> Check<Q> {
    ensure(
        v["kind"] == "rational" && v.as_object().is_some_and(|o| o.len() == 3),
        "expected rational",
    )?;
    cert::parse_canonical_rational(v, "rational")
}
pub(crate) fn poly(v: &V) -> Check<Poly> {
    Ok(Poly::new(array(v)?.iter().map(q).collect::<Check<_>>()?))
}
pub(crate) fn interval(v: &V) -> Check<(Q, Q)> {
    ensure(array(v)?.len() == 2, "expected pair")?;
    Ok((q(&v[0])?, q(&v[1])?))
}
pub fn oracle(v: &V) -> Check<V> {
    let p = poly(&v["poly_coeffs"])?;
    let (lo, hi) = interval(&v["interval"])?;
    let count = sturm::sturm_root_count(&p, &lo, &hi)?;
    let seq = sturm::sturm_chain(&p)?;
    let a = sturm::sign_variations(&seq, &lo);
    let b = sturm::sign_variations(&seq, &hi);
    let rows: Vec<Vec<String>> = seq
        .iter()
        .map(|row| row.coeffs().iter().map(Q::to_string).collect())
        .collect();
    let mut out = json!({"chain":rows,"variations":[a,b],"count":count});
    if let Some(raw) = v.get("max_width") {
        let width = q(raw)?;
        ensure(
            width.is_positive() && count == 1,
            "invalid refinement request",
        )?;
        let sign = p.evaluate(&lo).signum();
        let (mut l, mut h) = (lo, hi);
        while &h - &l > width {
            let mid = &(&l + &h) / &Q::from_i64(2);
            let s = p.evaluate(&mid).signum();
            if s == 0 {
                let eps = (&width / &Q::from_i64(2)).min(&(&h - &l) / &Q::from_i64(4));
                l = &mid - &eps;
                h = &mid + &eps;
                break;
            }
            if s == sign {
                l = mid;
            } else {
                h = mid;
            }
        }
        out["refined"] = json!([l.to_string(), h.to_string()]);
    }
    Ok(out)
}

struct Strict(V);
impl<'de> Deserialize<'de> for Strict {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Reader;
        impl<'de> Visitor<'de> for Reader {
            type Value = Strict;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("integer-only JSON")
            }
            fn visit_str<E: Error>(self, s: &str) -> Result<Strict, E> {
                Ok(Strict(s.into()))
            }
            fn visit_i64<E: Error>(self, n: i64) -> Result<Strict, E> {
                Ok(Strict(n.into()))
            }
            fn visit_u64<E: Error>(self, n: u64) -> Result<Strict, E> {
                Ok(Strict(n.into()))
            }
            fn visit_bool<E: Error>(self, b: bool) -> Result<Strict, E> {
                Ok(Strict(b.into()))
            }
            fn visit_unit<E: Error>(self) -> Result<Strict, E> {
                Ok(Strict(V::Null))
            }
            fn visit_map<M: MapAccess<'de>>(self, mut m: M) -> Result<Strict, M::Error> {
                let mut out = serde_json::Map::new();
                while let Some(k) = m.next_key::<String>()? {
                    if out.contains_key(&k) {
                        return Err(M::Error::custom("duplicate key"));
                    }
                    out.insert(k, m.next_value::<Strict>()?.0);
                }
                Ok(Strict(V::Object(out)))
            }
            fn visit_seq<S: SeqAccess<'de>>(self, mut s: S) -> Result<Strict, S::Error> {
                let mut out = vec![];
                while let Some(Strict(v)) = s.next_element()? {
                    out.push(v);
                }
                Ok(Strict(V::Array(out)))
            }
        }
        d.deserialize_any(Reader)
    }
}
pub const LIMIT: usize = 2_000_000;
pub fn parse(raw: &[u8]) -> Check<V> {
    ensure(raw.len() <= LIMIT, "size limit")?;
    // Keep decimal/exponent forms and overflowing integers out of serde's float parser.
    let (mut quoted, mut escape, mut depth, mut digits) = (false, false, 0, 0);
    for &b in raw {
        if quoted {
            if escape {
                escape = false;
            } else if b == b'\\' {
                escape = true;
            } else if b == b'"' {
                quoted = false;
            }
            continue;
        }
        if b.is_ascii_digit() {
            digits += 1;
            ensure(digits <= 19, "integer out of range")?;
            continue;
        }
        if digits > 0 {
            ensure(!matches!(b, b'.' | b'e' | b'E'), "float forbidden")?;
            digits = 0;
        }
        match b {
            b'"' => quoted = true,
            b'[' | b'{' => {
                depth += 1;
                ensure(depth <= 32, "depth limit")?;
            }
            b']' | b'}' => depth -= 1,
            _ => (),
        }
    }
    serde_json::from_slice::<Strict>(raw)
        .map(|s| s.0)
        .map_err(|e| e.to_string())
}

// Interpret the closed vocabulary used by the checked-in v1 schema.
// Conditional witness/claim requirements are enforced in replay::verify.
fn validate(v: &V, s: &V, root: &V) -> Check<()> {
    if let Some(r) = s["$ref"].as_str() {
        let target = root.pointer(&r[1..]).ok_or("unknown schema ref")?;
        validate(v, target, root)?;
        if r.ends_with("/rational_number") {
            q(v)?;
        }
        if r.ends_with("/algebraic_sturm_number") {
            let p = poly(&v["poly_coeffs"])?;
            ensure(
                p.coeffs().len() == array(&v["poly_coeffs"])?.len(),
                "zero leading coefficient",
            )?;
            let (lo, hi) = interval(&v["interval"])?;
            sturm::certify_sturm_interval(&p, &lo, &hi)?;
        }
        return Ok(());
    }
    if let Some(c) = s.get("const") {
        ensure(v == c, "wrong constant")?;
    }
    if let Some(opts) = s["enum"].as_array() {
        ensure(opts.contains(v), "invalid enum")?;
    }
    if let Some(opts) = s["oneOf"].as_array() {
        ensure(
            opts.iter().filter(|x| validate(v, x, root).is_ok()).count() == 1,
            "invalid variant",
        )?;
    }
    if s["type"].is_array() {
        return ensure(v.is_null() || v.is_string(), "expected nullable string");
    }
    match s["type"].as_str() {
        Some("object") => {
            let obj = v.as_object().ok_or("expected object")?;
            if let Some(req) = s["required"].as_array() {
                for k in req {
                    ensure(obj.contains_key(string(k)?), "missing field")?;
                }
            }
            for (k, item) in obj {
                if let Some(prop) = s["properties"].get(k) {
                    validate(item, prop, root).map_err(|e| format!("{k}: {e}"))?;
                } else if let Some(extra) = s.get("additionalProperties") {
                    ensure(extra != false, "unexpected field")?;
                    if extra.is_object() {
                        validate(item, extra, root)?;
                    }
                }
            }
        }
        Some("array") => {
            let items = array(v)?;
            ensure(
                items.len() >= size(&s["minItems"]).unwrap_or(0)
                    && items.len() <= size(&s["maxItems"]).unwrap_or(usize::MAX),
                "wrong array size",
            )?;
            for item in items {
                validate(item, &s["items"], root)?;
            }
        }
        Some("integer") => ensure(
            size(v)? >= size(&s["minimum"]).unwrap_or(0),
            "invalid integer",
        )?,
        Some("boolean") => ensure(v.is_boolean(), "expected boolean")?,
        Some("string") => {
            let t = string(v)?;
            ensure(
                t.len() >= size(&s["minLength"]).unwrap_or(0),
                "empty string",
            )?;
            if let Some(pattern) = s["pattern"].as_str() {
                let hex = t
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase());
                ensure(
                    match pattern {
                        "^[a-zA-Z0-9._:-]+$" => t
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b"._:-".contains(&b)),
                        "^[0-9a-f]{64}$" => hex && t.len() == 64,
                        "^([0-9a-f]{7,40}|unknown)$" => {
                            t == "unknown" || (hex && (7..=40).contains(&t.len()))
                        }
                        "^-?(0|[1-9][0-9]*)$" | "^[1-9][0-9]*$" => true, // checked by Q::parse
                        _ => false,
                    },
                    "pattern mismatch",
                )?;
            }
        }
        Some("null") => ensure(v.is_null(), "expected null")?,
        None => (),
        _ => return Err("unknown schema type".into()),
    }
    Ok(())
}
pub fn verify(v: &V) -> Check<()> {
    let s: V = serde_json::from_str(include_str!("../../schemas/uniform-cert-v1.schema.json"))
        .map_err(|e| e.to_string())?;
    validate(v, &s, &s)?;
    let g = &v["game_definition"];
    ensure(g["family"] == v["game_family"], "family mismatch")?;
    ensure(
        v.get("signature").is_none(),
        "signed documents require Python signature verification",
    )?;
    let prov = &v["provenance"];
    if prov["verification_status"] == "LEAN_VERIFIED" {
        ensure(
            prov["axiom_gate_status"] == "clean_standard_axioms_only"
                && prov["lean_module"].as_str().is_some_and(|m| !m.is_empty()),
            "invalid Lean provenance",
        )?;
    }
    Ok(())
}
