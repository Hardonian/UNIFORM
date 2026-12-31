"""Tests for Phase 12.3 unified cross-platform CLI command bench."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from uniform_lab.cert_ops import (
    diff_certificates,
    doctor_fix_suggestions,
    export_certificate_latex,
    scaffold_project,
    verify_cert_document,
)
from uniform_lab.cli import main
from uniform_lab.io import load_json, load_quitting_game
from uniform_lab.quitting import normalize_profile, periodic_regret_certificate

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_cli_cert_verify_single_and_multi(capsys: pytest.CaptureFixture[str]) -> None:
    sv_raw = REPO_ROOT / "certificates" / "solan_vieille_4p_quitting.cert.json"
    sv_res = REPO_ROOT / "certificates" / "solan_vieille_4p_quitting_rescaled.cert.json"

    rc = main(["cert-verify", str(sv_raw), "--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["ok"] is True
    assert payload["computed_max_regret"] == "128/6475"

    rc2 = main(["cert-verify", str(sv_raw), str(sv_res)])
    assert rc2 == 0
    out2 = capsys.readouterr().out
    assert "[PASS]" in out2
    assert "32/6475" in out2


def test_cli_cert_diff_exact_delta(capsys: pytest.CaptureFixture[str]) -> None:
    sv_raw = REPO_ROOT / "certificates" / "solan_vieille_4p_quitting.cert.json"
    sv_res = REPO_ROOT / "certificates" / "solan_vieille_4p_quitting_rescaled.cert.json"

    diff = diff_certificates(sv_raw, sv_res)
    assert diff["identical"] is False
    assert diff["epsilon"]["left"] == "128/6475"
    assert diff["epsilon"]["right"] == "32/6475"
    assert diff["epsilon"]["delta"] == "-96/6475"

    rc = main(["cert-diff", str(sv_raw), str(sv_res), "--json"])
    assert rc == 0
    parsed = json.loads(capsys.readouterr().out)
    assert parsed["max_unilateral_regret"]["delta"] == "-96/6475"

    rc_text = main(["cert-diff", str(sv_raw), str(sv_res)])
    assert rc_text == 0
    assert "Epsilon delta:" in capsys.readouterr().out


def test_cli_bench_and_export_latex(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    rc_bench = main(["bench", "--markdown"])
    assert rc_bench == 0
    md = capsys.readouterr().out
    assert "11/11 passed" in md
    assert "p5_sturm_3p_irrational" in md

    p5 = REPO_ROOT / "certificates" / "p5_sturm_3p_irrational.cert.json"
    tex_out = tmp_path / "p5.tex"
    rc_tex = main(["export-latex", str(p5), "--output", str(tex_out)])
    assert rc_tex == 0
    latex = tex_out.read_text(encoding="utf-8")
    assert r"\begin{table}" in latex
    assert r"LEAN\_VERIFIED" in latex

    sv_cert = load_json(REPO_ROOT / "certificates" / "solan_vieille_4p_quitting.cert.json")
    assert isinstance(sv_cert, dict)
    sv_tex = export_certificate_latex(sv_cert)
    assert r"\frac{128}{6475}" in sv_tex
    assert verify_cert_document(sv_cert)["ok"] is True


def test_cli_interop_gambit_and_init_scaffold(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    nfg = tmp_path / "mp.nfg"
    nfg.write_text(
        'NFG 1 R "MP" { "R" "C" } { { "H" "T" } { "H" "T" } } 1 -1 -1 1 -1 1 1 -1\n',
        encoding="utf-8",
    )
    rc = main(["interop-gambit", str(nfg)])
    assert rc == 0
    ir = json.loads(capsys.readouterr().out)
    assert ir["players"] == 2
    assert ir["family"] == "stochastic_normal_form"

    proj_dir = tmp_path / "my_study"
    rc_init = main(["init", str(proj_dir), "--name", "AlphaStudy", "--players", "3"])
    assert rc_init == 0
    summary = json.loads(capsys.readouterr().out)
    assert summary["players"] == 3
    assert len(summary["files"]) == 4

    # Verify the scaffolded game and profile actually compute exact 0 regret!
    game = load_quitting_game(proj_dir / "game.json")
    raw_prof = load_json(proj_dir / "profile.json")
    assert isinstance(raw_prof, dict)
    profile = normalize_profile(game, raw_prof["phases"])
    cert = periodic_regret_certificate(game, profile)
    assert cert.maximum_regret == 0

    with pytest.raises(ValueError, match="between 1 and 6"):
        scaffold_project(tmp_path / "bad", name="bad", players=9)


def test_cli_doctor_fix_and_repro_skip(capsys: pytest.CaptureFixture[str]) -> None:
    fixes = doctor_fix_suggestions(
        {"lake": False, "rust_cargo": False, "z3_binding": False, "cvc5_binding": False}
    )
    assert len(fixes) == 4

    rc_doc = main(["doctor", "--fix", "--json"])
    assert rc_doc == 0
    doc_payload = json.loads(capsys.readouterr().out)
    assert doc_payload["diagnostics"]["status"] == "ready"

    rc_repro = main(["repro", "--skip-lean", "--skip-rust", "--skip-pytest", "--json"])
    assert rc_repro == 0
    rep = json.loads(capsys.readouterr().out)
    assert rep["ok"] is True
    names = [s["name"] for s in rep["steps"]]
    assert "benchmarks" in names
    assert "cert_bundle" in names
