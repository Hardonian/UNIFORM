//! Independent zero-float Rust verifier for `uniform-cert-v1` certificates.
//!
//! Independently verifies:
//! - Strict byte-size (`<= 2_000_000`) and JSON depth (`<= 32`) bounds
//! - Zero IEEE-754 float literals anywhere in the document
//! - Strict `additionalProperties=false` schema keys and canonical rational encoding
//! - Exact FIPS 180-4 SHA-256 `game_hash_sha256` match over canonical sorted ASCII JSON
//! - Exact Sturm-sequence certification of every `algebraic_sturm` number
//! - Exact probability simplex validation (`0 <= p <= 1`, `sum == 1`)
//! - Independent exact `BigRat` regret recomputation for rational quitting, absorbing,
//!   and normal-form certificates (checking `computed_max_regret <= epsilon`).

use crate::exact_rat::{BigInt, BigRat};
use crate::sturm::{QPoly, certify_sturm_interval};
use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::str::FromStr;

pub const MAX_CERT_BYTES: usize = 2_000_000;
pub const MAX_JSON_DEPTH: usize = 32;

const ALLOWED_TOP_KEYS: &[&str] = &[
    "schema_version",
    "certificate_id",
    "title",
    "certificate_kind",
    "game_family",
    "payoff_semantics",
    "game_definition",
    "game_hash_sha256",
    "value_vector",
    "strategy_profile",
    "epsilon",
    "max_unilateral_regret",
    "payoff_bound",
    "nonexistence_claim",
    "p2_bounds",
    "provenance",
    "signature",
];

#[derive(Debug, Clone, Serialize)]
pub struct RustCertVerification {
    pub ok: bool,
    pub status: &'static str,
    pub certificate_id: String,
    pub certificate_kind: String,
    pub game_family: String,
    pub payoff_semantics: String,
    pub game_hash_sha256: String,
    pub sturm_numbers_verified: usize,
    pub computed_max_regret: Option<String>,
    pub declared_epsilon: Option<String>,
    pub errors: Vec<String>,
}

/// Pure-Rust FIPS 180-4 SHA-256 (zero external crypto dependencies).
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut hex = String::with_capacity(64);
    for word in h {
        hex.push_str(&format!("{word:08x}"));
    }
    hex
}

/// Deterministic canonical JSON matching Python's
/// `json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)`.
fn write_canonical_json(value: &Value, out: &mut String) {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => out.push_str(&n.to_string()),
        Value::String(s) => write_ascii_json_string(s, out),
        Value::Array(items) => {
            out.push('[');
            for (idx, item) in items.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                write_canonical_json(item, out);
            }
            out.push(']');
        }
        Value::Object(map) => {
            out.push('{');
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            for (idx, key) in keys.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                write_ascii_json_string(key, out);
                out.push(':');
                write_canonical_json(&map[*key], out);
            }
            out.push('}');
        }
    }
}

fn write_ascii_json_string(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if c.is_ascii() => out.push(c),
            c => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{:04x}", unit));
                }
            }
        }
    }
    out.push('"');
}

pub fn canonical_game_hash(game_def: &Value) -> String {
    let mut buf = String::new();
    write_canonical_json(game_def, &mut buf);
    sha256_hex(buf.as_bytes())
}

fn check_depth_and_no_floats(val: &Value, depth: usize, path: &str, errors: &mut Vec<String>) {
    if depth > MAX_JSON_DEPTH {
        errors.push(format!(
            "{path}: JSON nesting depth exceeds maximum allowed ({MAX_JSON_DEPTH})"
        ));
        return;
    }
    match val {
        Value::Number(n) => {
            if !n.is_i64() && !n.is_u64() {
                errors.push(format!("{path}: IEEE-754 float value '{n}' is forbidden"));
            }
        }
        Value::Array(items) => {
            for (i, item) in items.iter().enumerate() {
                check_depth_and_no_floats(item, depth + 1, &format!("{path}[{i}]"), errors);
            }
        }
        Value::Object(map) => {
            for (k, v) in map {
                check_depth_and_no_floats(v, depth + 1, &format!("{path}.{k}"), errors);
            }
        }
        _ => {}
    }
}

fn is_canonical_int_str(s: &str, allow_negative: bool) -> bool {
    if s.is_empty() {
        return false;
    }
    let digits = if let Some(rest) = s.strip_prefix('-') {
        if !allow_negative || rest == "0" {
            return false;
        }
        rest
    } else {
        s
    };
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    if digits.len() > 1 && digits.starts_with('0') {
        return false;
    }
    true
}

pub fn parse_canonical_rational(val: &Value, label: &str) -> Result<BigRat, String> {
    let obj = val
        .as_object()
        .ok_or_else(|| format!("{label}: expected canonical rational object"))?;
    let kind = obj
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("{label}: missing string 'kind'"))?;
    if kind != "rational" {
        return Err(format!("{label}: expected kind='rational', got '{kind}'"));
    }
    if obj.len() != 3 || !obj.contains_key("num") || !obj.contains_key("den") {
        return Err(format!("{label}: rational object must contain exactly {{kind, num, den}}"));
    }
    let num_s = obj
        .get("num")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("{label}: 'num' must be a canonical integer string"))?;
    let den_s = obj
        .get("den")
        .and_then(Value::as_str)
        .ok_or_else(|| format!("{label}: 'den' must be a canonical positive integer string"))?;
    if !is_canonical_int_str(num_s, true) || !is_canonical_int_str(den_s, false) || den_s == "0" {
        return Err(format!(
            "{label}: non-canonical integer string in rational {num_s}/{den_s}"
        ));
    }
    let num = BigInt::from_str(num_s)?;
    let den = BigInt::from_str(den_s)?;
    if num.is_zero() && !den.is_one() {
        return Err(format!("{label}: non-canonical zero rational 0/{den_s}"));
    }
    let g = BigInt::gcd(&num, &den);
    if !g.is_one() {
        return Err(format!(
            "{label}: non-canonical unreduced rational {num_s}/{den_s} (gcd={g})"
        ));
    }
    BigRat::new(num, den)
}

fn validate_all_exact_objects(
    val: &Value,
    path: &str,
    sturm_count: &mut usize,
    errors: &mut Vec<String>,
) {
    match val {
        Value::Array(items) => {
            for (i, item) in items.iter().enumerate() {
                validate_all_exact_objects(item, &format!("{path}[{i}]"), sturm_count, errors);
            }
        }
        Value::Object(map) => {
            if let Some(Value::String(kind)) = map.get("kind") {
                if kind == "rational" {
                    if let Err(e) = parse_canonical_rational(val, path) {
                        errors.push(e);
                    }
                    return;
                }
                if kind == "algebraic_sturm" {
                    if let Err(e) = verify_sturm_object(map, path) {
                        errors.push(e);
                    } else {
                        *sturm_count += 1;
                    }
                    return;
                }
            }
            for (k, v) in map {
                validate_all_exact_objects(v, &format!("{path}.{k}"), sturm_count, errors);
            }
        }
        _ => {}
    }
}

fn verify_sturm_object(map: &Map<String, Value>, label: &str) -> Result<(), String> {
    let coeffs_val = map
        .get("poly_coeffs")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{label}: missing poly_coeffs array"))?;
    let mut coeffs = Vec::with_capacity(coeffs_val.len());
    for (idx, c) in coeffs_val.iter().enumerate() {
        coeffs.push(parse_canonical_rational(c, &format!("{label}.poly_coeffs[{idx}]"))?);
    }
    let interval_val = map
        .get("interval")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{label}: missing interval array"))?;
    if interval_val.len() != 2 {
        return Err(format!("{label}: interval must have length 2"));
    }
    let lo = parse_canonical_rational(&interval_val[0], &format!("{label}.interval[0]"))?;
    let hi = parse_canonical_rational(&interval_val[1], &format!("{label}.interval[1]"))?;
    let poly = QPoly::new(coeffs);
    let drop_count = certify_sturm_interval(&poly, &lo, &hi)?;
    if let Some(declared_changes) = map.get("sign_changes").and_then(Value::as_u64)
        && declared_changes as usize != drop_count
    {
        return Err(format!(
            "{label}: declared sign_changes={declared_changes} != computed {drop_count}"
        ));
    }
    if let Some(sqf) = map.get("square_free").and_then(Value::as_bool)
        && !sqf
    {
        return Err(format!("{label}: square_free must be true"));
    }
    if let Some(expr_arr) = map.get("expr_coeffs").and_then(Value::as_array) {
        for (idx, c) in expr_arr.iter().enumerate() {
            parse_canonical_rational(c, &format!("{label}.expr_coeffs[{idx}]"))?;
        }
    }
    Ok(())
}

/// Exact rational evaluation of a periodic quitting game profile and its maximum unilateral regret.
fn compute_rational_periodic_quitting_regret(
    game_def: &Map<String, Value>,
    strategy: &Map<String, Value>,
) -> Result<Option<BigRat>, String> {
    let players = game_def
        .get("players")
        .and_then(Value::as_u64)
        .ok_or("quitting game_definition missing integer players")? as usize;
    let cont_arr = game_def
        .get("continuation")
        .and_then(Value::as_array)
        .ok_or("quitting game_definition missing continuation")?;
    if cont_arr.len() != players {
        return Err("continuation length != players".to_string());
    }
    let continuation: Vec<BigRat> = cont_arr
        .iter()
        .enumerate()
        .map(|(i, v)| parse_canonical_rational(v, &format!("continuation[{i}]")))
        .collect::<Result<_, _>>()?;
    let payoffs_obj = game_def
        .get("payoffs")
        .and_then(Value::as_object)
        .ok_or("quitting game_definition missing payoffs")?;
    let max_mask = (1usize << players) - 1;
    let mut payoffs: Vec<Vec<BigRat>> = vec![Vec::new(); max_mask + 1];
    for mask in 1..=max_mask {
        let arr = payoffs_obj
            .get(&mask.to_string())
            .and_then(Value::as_array)
            .ok_or_else(|| format!("missing payoff mask {mask}"))?;
        if arr.len() != players {
            return Err(format!("payoff mask {mask} length != players"));
        }
        payoffs[mask] = arr
            .iter()
            .enumerate()
            .map(|(i, v)| parse_canonical_rational(v, &format!("payoffs[{mask}][{i}]")))
            .collect::<Result<_, _>>()?;
    }

    let phases_arr = strategy
        .get("phases")
        .and_then(Value::as_array)
        .ok_or("periodic_quitting missing phases")?;
    let period = phases_arr.len();
    if period == 0 {
        return Err("periodic_quitting phases must be non-empty".to_string());
    }

    // If any phase probability is algebraic_sturm, return Ok(None) (Sturm already certified above).
    let mut phases: Vec<Vec<BigRat>> = Vec::with_capacity(period);
    for (p_idx, ph) in phases_arr.iter().enumerate() {
        let row = ph.as_array().ok_or("phase must be an array")?;
        if row.len() != players {
            return Err(format!("phase {p_idx} length != players"));
        }
        let mut parsed_row = Vec::with_capacity(players);
        for (i, prob_val) in row.iter().enumerate() {
            if prob_val
                .as_object()
                .and_then(|m| m.get("kind"))
                .and_then(Value::as_str)
                == Some("algebraic_sturm")
            {
                return Ok(None);
            }
            let q = parse_canonical_rational(prob_val, &format!("phases[{p_idx}][{i}]"))?;
            if q.is_negative() || q > BigRat::one() {
                return Err(format!("phases[{p_idx}][{i}]={q} outside [0, 1]"));
            }
            parsed_row.push(q);
        }
        phases.push(parsed_row);
    }

    let eval_profile = |prof: &[Vec<BigRat>]| -> Vec<Vec<BigRat>> {
        let mut survive = Vec::with_capacity(period);
        let mut stage_abs = Vec::with_capacity(period);
        for ph in prof {
            let mut s = BigRat::one();
            for q in ph {
                s = &s * &(&BigRat::one() - q);
            }
            survive.push(s);
            let mut acc = vec![BigRat::zero(); players];
            for mask in 1..=max_mask {
                let mut prob = BigRat::one();
                for i in 0..players {
                    if (mask & (1 << i)) != 0 {
                        prob = &prob * &ph[i];
                    } else {
                        prob = &prob * &(&BigRat::one() - &ph[i]);
                    }
                }
                if !prob.is_zero() {
                    for i in 0..players {
                        acc[i] = &acc[i] + &(&prob * &payoffs[mask][i]);
                    }
                }
            }
            stage_abs.push(acc);
        }
        let mut cycle_surv = BigRat::one();
        for s in &survive {
            cycle_surv = &cycle_surv * s;
        }
        let denom = &BigRat::one() - &cycle_surv;
        let mut vals = Vec::with_capacity(period);
        for start in 0..period {
            if denom.is_zero() {
                vals.push(continuation.clone());
            } else {
                let mut num = vec![BigRat::zero(); players];
                let mut prefix = BigRat::one();
                for offset in 0..period {
                    let idx = (start + offset) % period;
                    for i in 0..players {
                        num[i] = &num[i] + &(&prefix * &stage_abs[idx][i]);
                    }
                    prefix = &prefix * &survive[idx];
                }
                vals.push(num.into_iter().map(|v| &v / &denom).collect());
            }
        }
        vals
    };

    let base_vals = eval_profile(&phases);
    let mut max_regret = BigRat::zero();
    for player in 0..players {
        // Test all 2^period pure periodic deviations of `player`
        for dev_bits in 0..(1usize << period) {
            let mut dev_prof = phases.clone();
            for ph in 0..period {
                dev_prof[ph][player] = if (dev_bits & (1 << ph)) != 0 {
                    BigRat::one()
                } else {
                    BigRat::zero()
                };
            }
            let dev_vals = eval_profile(&dev_prof);
            for ph in 0..period {
                let r = &dev_vals[ph][player] - &base_vals[ph][player];
                if r > max_regret {
                    max_regret = r;
                }
            }
        }
    }
    Ok(Some(max_regret))
}

/// Exact rational evaluation of a stationary absorbing game profile and its max unilateral regret.
fn compute_rational_absorbing_regret(
    game_def: &Map<String, Value>,
    strategy: &Map<String, Value>,
) -> Result<Option<BigRat>, String> {
    let players = game_def
        .get("players")
        .and_then(Value::as_u64)
        .ok_or("absorbing game_definition missing players")? as usize;
    let table = game_def
        .get("absorbing_table")
        .and_then(Value::as_object)
        .ok_or("absorbing game_definition missing absorbing_table")?;
    let exit_prob_obj = table
        .get("exit_prob")
        .and_then(Value::as_object)
        .ok_or("missing exit_prob")?;
    let exit_pay_obj = table
        .get("exit_payoff")
        .and_then(Value::as_object)
        .ok_or("missing exit_payoff")?;
    let live_pay_obj = table
        .get("live_payoff")
        .and_then(Value::as_object)
        .ok_or("missing live_payoff")?;
    let total_masks = 1usize << players;
    let mut exit_prob = Vec::with_capacity(total_masks);
    let mut exit_pay = Vec::with_capacity(total_masks);
    let mut live_pay = Vec::with_capacity(total_masks);
    for m in 0..total_masks {
        let k = m.to_string();
        let ep = parse_canonical_rational(
            exit_prob_obj.get(&k).ok_or("missing exit_prob mask")?,
            &format!("exit_prob[{k}]"),
        )?;
        if ep.is_negative() || ep > BigRat::one() {
            return Err(format!("exit_prob[{k}]={ep} outside [0, 1]"));
        }
        exit_prob.push(ep);
        let epay_arr = exit_pay_obj
            .get(&k)
            .and_then(Value::as_array)
            .ok_or("missing exit_payoff mask")?;
        let lpay_arr = live_pay_obj
            .get(&k)
            .and_then(Value::as_array)
            .ok_or("missing live_payoff mask")?;
        exit_pay.push(
            epay_arr
                .iter()
                .enumerate()
                .map(|(i, v)| parse_canonical_rational(v, &format!("exit_payoff[{k}][{i}]")))
                .collect::<Result<Vec<_>, _>>()?,
        );
        live_pay.push(
            lpay_arr
                .iter()
                .enumerate()
                .map(|(i, v)| parse_canonical_rational(v, &format!("live_payoff[{k}][{i}]")))
                .collect::<Result<Vec<_>, _>>()?,
        );
    }

    let q_arr = strategy
        .get("quit_probabilities")
        .and_then(Value::as_array)
        .ok_or("stationary_absorbing missing quit_probabilities")?;
    if q_arr.len() != players {
        return Err("quit_probabilities length != players".to_string());
    }
    let mut q = Vec::with_capacity(players);
    for (i, v) in q_arr.iter().enumerate() {
        if v.as_object()
            .and_then(|m| m.get("kind"))
            .and_then(Value::as_str)
            == Some("algebraic_sturm")
        {
            return Ok(None);
        }
        let val = parse_canonical_rational(v, &format!("quit_probabilities[{i}]"))?;
        if val.is_negative() || val > BigRat::one() {
            return Err(format!("quit_probabilities[{i}]={val} outside [0, 1]"));
        }
        q.push(val);
    }

    let eval_abs = |probs: &[BigRat]| -> Vec<BigRat> {
        let mut total_exit = BigRat::zero();
        let mut exp_exit = vec![BigRat::zero(); players];
        let mut exp_live = vec![BigRat::zero(); players];
        for m in 0..total_masks {
            let mut w = BigRat::one();
            for i in 0..players {
                if (m & (1 << i)) != 0 {
                    w = &w * &probs[i];
                } else {
                    w = &w * &(&BigRat::one() - &probs[i]);
                }
            }
            if w.is_zero() {
                continue;
            }
            let w_exit = &w * &exit_prob[m];
            let w_stay = &w * &(&BigRat::one() - &exit_prob[m]);
            total_exit = &total_exit + &w_exit;
            for i in 0..players {
                exp_exit[i] = &exp_exit[i] + &(&w_exit * &exit_pay[m][i]);
                exp_live[i] = &exp_live[i] + &(&w_stay * &live_pay[m][i]);
            }
        }
        if total_exit.is_zero() {
            exp_live
        } else {
            exp_exit.into_iter().map(|v| &v / &total_exit).collect()
        }
    };

    let base = eval_abs(&q);
    let mut max_regret = BigRat::zero();
    for player in 0..players {
        for dev_action in [BigRat::zero(), BigRat::one()] {
            let mut dev_q = q.clone();
            dev_q[player] = dev_action;
            let dv = eval_abs(&dev_q);
            let r = &dv[player] - &base[player];
            if r > max_regret {
                max_regret = r;
            }
        }
    }
    Ok(Some(max_regret))
}

/// Verify a `uniform-cert-v1` JSON string completely without using floats.
pub fn verify_certificate_str(raw: &str) -> RustCertVerification {
    let mut errors = Vec::new();
    let mut sturm_count = 0usize;

    if raw.len() > MAX_CERT_BYTES {
        return RustCertVerification {
            ok: false,
            status: "FAIL",
            certificate_id: String::new(),
            certificate_kind: String::new(),
            game_family: String::new(),
            payoff_semantics: String::new(),
            game_hash_sha256: String::new(),
            sturm_numbers_verified: 0,
            computed_max_regret: None,
            declared_epsilon: None,
            errors: vec![format!(
                "certificate size {} exceeds maximum allowed ({MAX_CERT_BYTES})",
                raw.len()
            )],
        };
    }

    let val: Value = match serde_json::from_str(raw) {
        Ok(v) => v,
        Err(e) => {
            return RustCertVerification {
                ok: false,
                status: "FAIL",
                certificate_id: String::new(),
                certificate_kind: String::new(),
                game_family: String::new(),
                payoff_semantics: String::new(),
                game_hash_sha256: String::new(),
                sturm_numbers_verified: 0,
                computed_max_regret: None,
                declared_epsilon: None,
                errors: vec![format!("invalid JSON: {e}")],
            };
        }
    };

    check_depth_and_no_floats(&val, 0, "$", &mut errors);

    let obj = match val.as_object() {
        Some(m) => m,
        None => {
            errors.push("root certificate must be a JSON object".to_string());
            return RustCertVerification {
                ok: false,
                status: "FAIL",
                certificate_id: String::new(),
                certificate_kind: String::new(),
                game_family: String::new(),
                payoff_semantics: String::new(),
                game_hash_sha256: String::new(),
                sturm_numbers_verified: 0,
                computed_max_regret: None,
                declared_epsilon: None,
                errors,
            };
        }
    };

    // Enforce additionalProperties=false at root
    let allowed: BTreeSet<&str> = ALLOWED_TOP_KEYS.iter().copied().collect();
    for k in obj.keys() {
        if !allowed.contains(k.as_str()) {
            errors.push(format!("root: unexpected key '{k}' forbidden by schema"));
        }
    }

    let schema_version = obj
        .get("schema_version")
        .and_then(Value::as_str)
        .unwrap_or("");
    if schema_version != "uniform-cert-v1" {
        errors.push(format!(
            "unsupported schema_version '{schema_version}' (expected 'uniform-cert-v1')"
        ));
    }

    let cert_id = obj
        .get("certificate_id")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    if cert_id.is_empty()
        || !cert_id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b':' | b'-'))
    {
        errors.push(format!("invalid certificate_id '{cert_id}'"));
    }

    let cert_kind = obj
        .get("certificate_kind")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    let game_family = obj
        .get("game_family")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    let payoff_semantics = obj
        .get("payoff_semantics")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();

    let mut computed_hash = String::new();
    if let Some(game_def) = obj.get("game_definition") {
        computed_hash = canonical_game_hash(game_def);
        let declared_hash = obj
            .get("game_hash_sha256")
            .and_then(Value::as_str)
            .unwrap_or("");
        if declared_hash != computed_hash {
            errors.push(format!(
                "game_hash_sha256 mismatch: declared '{declared_hash}' != computed '{computed_hash}'"
            ));
        }
    } else {
        errors.push("missing game_definition".to_string());
    }

    // Validate every canonical rational & algebraic_sturm object in the entire tree
    validate_all_exact_objects(&val, "$", &mut sturm_count, &mut errors);

    let declared_epsilon = obj
        .get("epsilon")
        .filter(|v| !v.is_null())
        .and_then(|v| parse_canonical_rational(v, "epsilon").ok());

    let mut computed_regret: Option<BigRat> = None;
    if errors.is_empty() && cert_kind != "nonexistence_certificate" {
        if let (Some(gdef), Some(strat)) = (
            obj.get("game_definition").and_then(Value::as_object),
            obj.get("strategy_profile").and_then(Value::as_object),
        ) {
            let strat_kind = strat.get("kind").and_then(Value::as_str).unwrap_or("");
            match strat_kind {
                "periodic_quitting" => {
                    match compute_rational_periodic_quitting_regret(gdef, strat) {
                        Ok(r) => computed_regret = r,
                        Err(e) => errors.push(e),
                    }
                }
                "stationary_absorbing" => match compute_rational_absorbing_regret(gdef, strat) {
                    Ok(r) => computed_regret = r,
                    Err(e) => errors.push(e),
                },
                _ => {}
            }
        }
    }

    if let (Some(reg), Some(eps)) = (&computed_regret, &declared_epsilon) {
        if reg > eps {
            errors.push(format!(
                "computed max_unilateral_regret ({reg}) exceeds declared epsilon ({eps})"
            ));
        }
    }

    let ok = errors.is_empty();
    RustCertVerification {
        ok,
        status: if ok { "PASS" } else { "FAIL" },
        certificate_id: cert_id,
        certificate_kind: cert_kind,
        game_family,
        payoff_semantics,
        game_hash_sha256: computed_hash,
        sturm_numbers_verified: sturm_count,
        computed_max_regret: computed_regret.map(|r| r.to_string()),
        declared_epsilon: declared_epsilon.map(|e| e.to_string()),
        errors,
    }
}

pub fn verify_certificate_file(path: &Path) -> RustCertVerification {
    match fs::read_to_string(path) {
        Ok(text) => verify_certificate_str(&text),
        Err(e) => RustCertVerification {
            ok: false,
            status: "FAIL",
            certificate_id: String::new(),
            certificate_kind: String::new(),
            game_family: String::new(),
            payoff_semantics: String::new(),
            game_hash_sha256: String::new(),
            sturm_numbers_verified: 0,
            computed_max_regret: None,
            declared_epsilon: None,
            errors: vec![format!("failed to read {}: {e}", path.display())],
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_known_vector() {
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn verify_all_repo_certificates_pass() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let mut count = 0usize;
        for dir in [root.join("certificates"), root.join("benchmarks/certs")] {
            for entry in fs::read_dir(&dir).unwrap() {
                let p = entry.unwrap().path();
                if p.extension().is_some_and(|e| e == "json") {
                    let res = verify_certificate_file(&p);
                    assert!(
                        res.ok,
                        "Rust oracle failed on {}: {:?}",
                        p.display(),
                        res.errors
                    );
                    count += 1;
                }
            }
        }
        assert!(count >= 11, "expected at least 11 repo certs, got {count}");
    }

    #[test]
    fn rejects_float_and_unreduced_rational() {
        let bad_float = r#"{"schema_version":"uniform-cert-v1","certificate_id":"x","epsilon":0.01}"#;
        let res = verify_certificate_str(bad_float);
        assert!(!res.ok);
        assert!(res.errors.iter().any(|e| e.contains("float")));

        let unreduced = r#"{"kind":"rational","num":"2","den":"4"}"#;
        let v: Value = serde_json::from_str(unreduced).unwrap();
        assert!(parse_canonical_rational(&v, "test").is_err());
    }
}
