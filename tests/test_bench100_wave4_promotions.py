"""Verification tests for the Wave 4 UNIFORM-Bench-100 first-batch promotions (#12..#15)."""

from __future__ import annotations

import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from scripts.run_benchmarks import run_benchmarks
from tools.uniform_cert import verify_certificate_file
from uniform_lab.io import load_quitting_game
from uniform_lab.quitting import normalize_profile, periodic_regret_certificate

REPO_ROOT = Path(__file__).resolve().parent.parent
BENCH_100 = REPO_ROOT / "benchmarks" / "UNIFORM-Bench-100.json"
BENCH_CERTS = REPO_ROOT / "benchmarks" / "certs"


def test_bench100_slots_012_to_015_promoted_honestly() -> None:
    entries = json.loads(BENCH_100.read_text(encoding="utf-8"))
    assert len(entries) == 100

    promoted_slice = entries[11:15]
    assert [e["id"] for e in promoted_slice] == [
        "big_match_1968_discounted",
        "three_player_positive_recursive_block",
        "three_player_mesh_period3_worked",
        "two_player_cycle_mixed_exact",
    ]
    assert [e["tier"] for e in promoted_slice] == [
        "LEAN_VERIFIED",
        "ORACLE_VERIFIED",
        "ORACLE_VERIFIED",
        "ORACLE_VERIFIED",
    ]

    # Proposed slots now start at proposed-016..proposed-100.
    assert entries[15]["id"] == "proposed-016"
    assert entries[15]["tier"] == "PROPOSED"
    assert entries[-1]["id"] == "proposed-100"

    counts = Counter(e["tier"] for e in entries)
    assert counts == {"LEAN_VERIFIED": 12, "ORACLE_VERIFIED": 3, "PROPOSED": 85}


def test_promoted_certificates_verify_with_exact_rational_oracles() -> None:
    expected = {
        "big_match_1968_discounted.cert.json": ("0", "LEAN_VERIFIED"),
        "three_player_positive_recursive_block.cert.json": ("0", "ORACLE_VERIFIED"),
        "three_player_mesh_period3_worked.cert.json": ("89/57", "ORACLE_VERIFIED"),
        "two_player_cycle_mixed_exact.cert.json": ("0", "ORACLE_VERIFIED"),
    }
    for filename, (regret, status) in expected.items():
        path = BENCH_CERTS / filename
        assert path.is_file(), f"missing promoted benchmark cert: {filename}"
        res = verify_certificate_file(path)
        assert res.ok, f"{filename} failed verification: {res.errors}"
        assert res.computed_max_regret == regret
        doc = json.loads(path.read_text(encoding="utf-8"))
        assert doc["provenance"]["verification_status"] == status

    # Cross-check period-3 benchmark certificate directly against uniform_lab quitting oracle.
    mesh_game = load_quitting_game(REPO_ROOT / "examples" / "three_player_mesh.json")
    mesh_prof = normalize_profile(
        mesh_game,
        [["1/3", "0", "0"], ["0", "1/3", "0"], ["0", "0", "1/3"]],
    )
    mesh_cert = periodic_regret_certificate(mesh_game, mesh_prof)
    assert mesh_cert.maximum_regret == Fraction(89, 57)

    # Cross-check 2-player cycle benchmark certificate against uniform_lab quitting oracle.
    cyc_game = load_quitting_game(REPO_ROOT / "examples" / "two_player_cycle.json")
    cyc_prof = normalize_profile(cyc_game, [["2/3", "2/3"]])
    cyc_cert = periodic_regret_certificate(cyc_game, cyc_prof)
    assert cyc_cert.maximum_regret == Fraction(0)

    report = run_benchmarks()
    assert report["ok"] is True
    assert report["total"] == 15
    assert report["passed"] == 15
    assert report["failed"] == 0
