"""Differential parity tests between the Rust zero-float oracle and Python uniform_cert."""

from __future__ import annotations

import copy
import json
import shutil
import subprocess
from fractions import Fraction
from functools import cache
from pathlib import Path

import pytest

from tools.uniform_cert import (
    QPoly,
    SturmCertificateError,
    certify_sturm_interval,
    encode_rational,
    verify_certificate_file,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
RUST_MANIFEST = REPO_ROOT / "rust-scanner" / "Cargo.toml"


@cache
def _ensure_rust_cert_binary() -> Path:
    if shutil.which("cargo") is None:
        pytest.skip("cargo is not installed")
    proc = subprocess.run(
        [
            "cargo",
            "build",
            "--manifest-path",
            str(RUST_MANIFEST),
            "--bin",
            "uniform_cert_rs",
            "--message-format=json",
        ],
        capture_output=True,
        text=True,
        check=True,
    )
    return next(
        Path(obj["executable"])
        for line in proc.stdout.splitlines()
        if (obj := json.loads(line)).get("executable")
    )


def test_rust_and_python_agree_on_all_repo_certificates() -> None:
    bin_path = _ensure_rust_cert_binary()
    cert_paths = sorted((REPO_ROOT / "certificates").glob("*.cert.json")) + sorted(
        (REPO_ROOT / "benchmarks" / "certs").glob("*.cert.json")
    )
    assert len(cert_paths) >= 11

    proc = subprocess.run(
        [str(bin_path), "verify", *(str(p) for p in cert_paths), "--json"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Rust verifier rejected repo cert:\n{proc.stdout}\n{proc.stderr}"
    rust_results = json.loads(proc.stdout)
    assert len(rust_results) == len(cert_paths)

    for path, rust_res in zip(cert_paths, rust_results, strict=True):
        py_res = verify_certificate_file(path)
        assert py_res.ok, f"Python failed on {path.name}: {py_res.errors}"
        assert rust_res["ok"] is True, f"Rust failed on {path.name}: {rust_res['errors']}"
        assert rust_res["game_hash_sha256"] == py_res.game_hash_sha256
        assert rust_res["certificate_id"] == py_res.certificate_id
        if rust_res["computed_max_regret"] is not None:
            assert rust_res["computed_max_regret"] == py_res.computed_max_regret


def test_rust_and_python_sturm_differential_parity() -> None:
    bin_path = _ensure_rust_cert_binary()
    cases = [
        # Solan-Vieille quartic unique root in [1/4, 27/100]
        (["15", "-96", "179", "-121", "27"], "1/4", "27/100", True),
        # Solan-Vieille quartic ambiguous [0, 1] (2 roots)
        (["15", "-96", "179", "-121", "27"], "0", "1", False),
        # Golden quadratic unique root in [1/2, 2/3]
        (["-1", "1", "1"], "1/2", "2/3", True),
        # Non-square-free (x - 1/2)^2
        (["1/4", "-1", "1"], "0", "1", False),
        # Cubic x^3 - 2 on [1, 2]
        (["-2", "0", "0", "1"], "1", "2", True),
        # Wilkinson-like cubic (x-1)(x-2)(x-3) = -6 + 11x - 6x^2 + x^3 on [1/2, 5/2] (2 roots)
        (["-6", "11", "-6", "1"], "1/2", "5/2", False),
        # Isolated root 2 of (x-1)(x-2)(x-3) on [3/2, 5/2]
        (["-6", "11", "-6", "1"], "3/2", "5/2", True),
    ]
    for coeffs, lo, hi, expected_ok in cases:
        poly = QPoly(tuple(Fraction(c) for c in coeffs))
        try:
            certify_sturm_interval(poly, Fraction(lo), Fraction(hi))
            py_ok = True
        except SturmCertificateError:
            py_ok = False
        assert py_ok is expected_ok

        proc = subprocess.run(
            [
                str(bin_path),
                "sturm",
                "--coeffs",
                ",".join(coeffs),
                "--lo",
                lo,
                "--hi",
                hi,
                "--json",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        rust_out = json.loads(proc.stdout)
        assert rust_out["ok"] is py_ok, f"Mismatch on {coeffs} [{lo}, {hi}]: {rust_out}"
        assert (proc.returncode == 0) is expected_ok


def test_rust_rejects_tampered_float_hash_and_regret(tmp_path: Path) -> None:
    bin_path = _ensure_rust_cert_binary()
    base = json.loads(
        (REPO_ROOT / "certificates" / "solan_vieille_4p_quitting.cert.json").read_text(
            encoding="utf-8"
        )
    )

    # 1. Float tamper
    bad_float = copy.deepcopy(base)
    bad_float["epsilon"] = 0.02
    p1 = tmp_path / "bad_float.json"
    p1.write_text(json.dumps(bad_float), encoding="utf-8")
    r1 = subprocess.run(
        [str(bin_path), "verify", str(p1), "--json"], capture_output=True, text=True, check=False
    )
    assert r1.returncode == 1
    assert not json.loads(r1.stdout)["ok"]

    # 2. Under-claimed epsilon (0 < 128/6475)
    bad_eps = copy.deepcopy(base)
    bad_eps["epsilon"] = encode_rational(0)
    p2 = tmp_path / "bad_eps.json"
    p2.write_text(json.dumps(bad_eps), encoding="utf-8")
    r2 = subprocess.run(
        [str(bin_path), "verify", str(p2), "--json"], capture_output=True, text=True, check=False
    )
    assert r2.returncode == 1
    out2 = json.loads(r2.stdout)
    assert not out2["ok"]
    assert out2["computed_max_regret"] == "128/6475"


@pytest.mark.parametrize(
    "coeffs,lo,hi",
    [
        ([-2, 0, 1], 0, 2),
        ([0, 1], -1, 1),
        ([-1, 0, 1], -2, 2),
        ([1, 0, 1], -1, 1),
        ([1, -2, 1], 0, 3),
        ([0, 1], 0, 1),
        ([0, 1], -1, 0),
        ([1], 0, 2),
        ([0], 0, 1),
        ([0, 1], 2, 1),
        ([-1, 1], 1, 1),
        ([-(2**160 + 7), 2**161 + 17], 0, 1),
        ([Fraction(-1, 3), 0, Fraction(5, 7)], 0, 1),
    ],
)
def test_chain_bytes(tmp_path, coeffs, lo, hi):
    from tools.uniform_cert.sturm import (
        refine_sturm_interval,
        sign_variations,
        sturm_chain,
        sturm_root_count,
    )

    p = QPoly(tuple(map(Fraction, coeffs)))
    lo, hi = Fraction(lo), Fraction(hi)
    raw = {
        "poly_coeffs": list(map(encode_rational, coeffs)),
        "interval": list(map(encode_rational, [lo, hi])),
    }
    expected = None
    try:
        count = sturm_root_count(p, lo, hi)
        seq = sturm_chain(p)
        expected = {
            "chain": [list(map(str, t.coeffs)) for t in seq],
            "count": count,
            "variations": [sign_variations(seq, x) for x in [lo, hi]],
        }
        if count == 1:
            width = Fraction(1, 128)
            raw["max_width"] = encode_rational(width)
            expected["refined"] = list(map(str, refine_sturm_interval(p, lo, hi, max_width=width)))
    except SturmCertificateError:
        assert expected is None
    path = tmp_path / "input.json"
    path.write_text(json.dumps(raw), encoding="utf-8")
    proc = subprocess.run([_ensure_rust_cert_binary(), "chain", path], capture_output=True)
    assert proc.returncode == int(expected is None)
    if expected is not None:
        assert (
            proc.stdout
            == json.dumps(expected, sort_keys=True, separators=(",", ":")).encode() + b"\n"
        )
