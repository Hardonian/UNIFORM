//! Independent zero-float Rust CLI oracle for `uniform-cert-v1` certificates and Sturm isolation.
//!
//! Usage:
//!   uniform-cert-rs verify <cert1.json> [cert2.json ...] [--json]
//!   uniform-cert-rs sturm --coeffs c0,c1,... --lo a/b --hi c/d [--json]

#![forbid(unsafe_code)]

use serde::Serialize;
use std::env;
use std::path::PathBuf;
use std::process;
use uniform_scan::cert::{RustCertVerification, verify_certificate_file};
use uniform_scan::exact_rat::BigRat;
use uniform_scan::sturm::{QPoly, certify_sturm_interval, is_square_free, sturm_root_count};

#[derive(Serialize)]
struct SturmCliResult {
    ok: bool,
    square_free: bool,
    variation_drop: Option<isize>,
    error: Option<String>,
}

fn run_verify(args: &[String]) -> i32 {
    let mut json_mode = false;
    let mut files: Vec<PathBuf> = Vec::new();
    for a in args {
        if a == "--json" {
            json_mode = true;
        } else if a.starts_with('-') {
            eprintln!("uniform-cert-rs: unknown flag {a}");
            return 2;
        } else {
            files.push(PathBuf::from(a));
        }
    }
    if files.is_empty() {
        eprintln!("usage: uniform-cert-rs verify <cert1.json> [cert2.json ...] [--json]");
        return 2;
    }

    let results: Vec<RustCertVerification> =
        files.iter().map(|p| verify_certificate_file(p)).collect();
    let all_ok = results.iter().all(|r| r.ok);

    if json_mode {
        if results.len() == 1 {
            println!("{}", serde_json::to_string_pretty(&results[0]).unwrap());
        } else {
            println!("{}", serde_json::to_string_pretty(&results).unwrap());
        }
    } else {
        for (p, r) in files.iter().zip(&results) {
            println!(
                "[{}] {} (id={}, sturm={}, regret={})",
                r.status,
                p.display(),
                r.certificate_id,
                r.sturm_numbers_verified,
                r.computed_max_regret.as_deref().unwrap_or("n/a")
            );
            for err in &r.errors {
                eprintln!("  error: {err}");
            }
        }
    }
    if all_ok { 0 } else { 1 }
}

fn run_sturm(args: &[String]) -> i32 {
    let mut coeffs_str: Option<String> = None;
    let mut lo_str: Option<String> = None;
    let mut hi_str: Option<String> = None;
    let mut json_mode = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--coeffs" => {
                i += 1;
                coeffs_str = args.get(i).cloned();
            }
            "--lo" => {
                i += 1;
                lo_str = args.get(i).cloned();
            }
            "--hi" => {
                i += 1;
                hi_str = args.get(i).cloned();
            }
            "--json" => json_mode = true,
            other => {
                eprintln!("uniform-cert-rs sturm: unknown argument {other}");
                return 2;
            }
        }
        i += 1;
    }
    let (Some(cs), Some(ls), Some(hs)) = (coeffs_str, lo_str, hi_str) else {
        eprintln!("usage: uniform-cert-rs sturm --coeffs c0,c1,... --lo a/b --hi c/d [--json]");
        return 2;
    };
    let parsed_coeffs: Result<Vec<BigRat>, String> = cs.split(',').map(BigRat::parse_str).collect();
    let res = (|| -> Result<SturmCliResult, String> {
        let poly = QPoly::new(parsed_coeffs?);
        let lo = BigRat::parse_str(&ls)?;
        let hi = BigRat::parse_str(&hs)?;
        let sqf = is_square_free(&poly)?;
        if !sqf {
            return Ok(SturmCliResult {
                ok: false,
                square_free: false,
                variation_drop: None,
                error: Some("polynomial is not square-free".to_string()),
            });
        }
        let drop_val = sturm_root_count(&poly, &lo, &hi)?;
        match certify_sturm_interval(&poly, &lo, &hi) {
            Ok(_) => Ok(SturmCliResult {
                ok: true,
                square_free: true,
                variation_drop: Some(drop_val),
                error: None,
            }),
            Err(e) => Ok(SturmCliResult {
                ok: false,
                square_free: true,
                variation_drop: Some(drop_val),
                error: Some(e),
            }),
        }
    })();

    let out = match res {
        Ok(r) => r,
        Err(e) => SturmCliResult {
            ok: false,
            square_free: false,
            variation_drop: None,
            error: Some(e),
        },
    };
    if json_mode {
        println!("{}", serde_json::to_string_pretty(&out).unwrap());
    } else if out.ok {
        println!(
            "PASS: unique real root certified (square_free={}, variation_drop={})",
            out.square_free,
            out.variation_drop.unwrap_or(0)
        );
    } else {
        eprintln!(
            "FAIL: {}",
            out.error.as_deref().unwrap_or("sturm check failed")
        );
    }
    if out.ok { 0 } else { 1 }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: uniform-cert-rs <verify|sturm|chain> [options]");
        process::exit(2);
    }
    let code = match args[0].as_str() {
        "chain" if args.len() == 2 => {
            use std::io::Read;
            let mut buf = Vec::new();
            let res = std::fs::File::open(&args[1])
                .and_then(|file| file.take(2_000_001).read_to_end(&mut buf))
                .map_err(|e| e.to_string())
                .and_then(|_| uniform_scan::strict::parse(&buf))
                .and_then(|v| uniform_scan::strict::oracle(&v));
            match res {
                Ok(out) => {
                    println!("{out}");
                    0
                }
                Err(e) => {
                    eprintln!("{e}");
                    1
                }
            }
        }
        "verify" => run_verify(&args[1..]),
        "sturm" => run_sturm(&args[1..]),
        "--help" | "-h" => {
            println!(
                "uniform-cert-rs: zero-float Rust oracle for uniform-cert-v1 and Sturm root isolation"
            );
            println!("  uniform-cert-rs chain <polynomial.json>");
            println!("  uniform-cert-rs verify <cert1.json> [...] [--json]");
            println!("  uniform-cert-rs sturm --coeffs c0,c1,... --lo a/b --hi c/d [--json]");
            0
        }
        other => {
            eprintln!("uniform-cert-rs: unknown subcommand '{other}'");
            2
        }
    };
    process::exit(code);
}
