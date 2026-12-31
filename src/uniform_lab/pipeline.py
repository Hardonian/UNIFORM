"""Bounded grid proposals. Cached profiles always receive fresh exact replay."""

import hashlib
import json
import re
import subprocess
import tomllib
from pathlib import Path
from typing import Any

from .grid import periodic_grid_search
from .io import atomic_write_text, load_quitting_game
from .lean_exporter import export_lean_certificate
from .quitting import normalize_profile, periodic_regret_certificate
from .workbench import ROOT


def settings(path: Path) -> dict[str, int]:
    grid = tomllib.loads(path.read_text("utf8")).get("grid", {}) if path.exists() else {}
    if not isinstance(grid, dict) or grid.keys() - {"period", "denominator"}:
        raise ValueError("invalid grid settings")
    config = {"period": 1, "denominator": 2, **grid}
    if any(type(v) is not int or not 1 <= v <= 32 for v in config.values()):
        raise ValueError("grid settings require integers in [1,32]")
    return config


def pipeline(path: Path) -> dict[str, Any]:
    game = load_quitting_game(path)
    config = settings(path.with_name("uniform.toml"))
    if (config["denominator"] + 1) ** (game.players * config["period"]) > 100000:
        raise ValueError("grid exceeds pipeline limit")
    key = hashlib.sha256(
        json.dumps(["grid-v1", game.to_dict(), config], sort_keys=True).encode()
    ).hexdigest()
    directory = Path(".uniform-cache").joinpath(key)
    directory.mkdir(parents=True, exist_ok=True)
    proposal = directory / "profile.json"
    hit = proposal.exists()
    if not hit:
        best = periodic_grid_search(game, keep=1, **config).candidates[0]
        atomic_write_text(proposal, json.dumps(best.to_dict()))
    raw = json.loads(proposal.read_text("utf8"))
    profile = normalize_profile(game, raw["profile"])
    cert = periodic_regret_certificate(game, profile)
    if str(cert.maximum_regret) != raw["maximum_regret"] or cert.period != config["period"]:
        raise ValueError("proposal replay mismatch")
    atomic_write_text(directory / "regret.json", json.dumps(cert.to_dict(), sort_keys=True))
    code = export_lean_certificate(game, cert, module_name="Uniform.Generated.Pipeline")
    names = re.findall(r"^theorem (\w+)", code, re.M)
    if re.search(
        r"\b(sorry|sorryAx|admit|native_decide|ofReduceBool|implemented_by|unsafe|axiom)\b", code
    ):
        raise ValueError("proof contract violation")
    code += "\n" + "".join(f"#print axioms Uniform.Generated.Pipeline.{n}\n" for n in names)
    atomic_write_text(directory / "receipt.lean.txt", code)
    proc = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "--stdin"],
        input=code,
        cwd=ROOT / "lean",
        capture_output=True,
        text=True,
        encoding="utf8",
        timeout=300,
    )
    atomic_write_text(directory / "lean.log", proc.stdout + proc.stderr)
    groups = re.findall(r"depends on axioms: \[([^\]]*)\]", proc.stdout)
    clean = all(
        set(re.split(r",\s*", g)) <= {"propext", "Classical.choice", "Quot.sound"} for g in groups
    )
    return {
        "ok": bool(names)
        and proc.returncode == 0
        and clean
        and len(groups) + proc.stdout.count("does not depend on any axioms") == len(names),
        "cache_hit": hit,
        "artifacts": str(directory),
        "maximum_regret": str(cert.maximum_regret),
    }


def autopilot(path: Path) -> dict[str, Any]:
    """Capture evidence without ever promoting a proposed claim."""
    import sys

    if ROOT.joinpath("lean", "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
        raise ValueError("Lean pin mismatch")
    result = pipeline(path)
    result["status"] = "PROPOSED"
    directory = Path(result["artifacts"])
    if not result["ok"]:
        return result
    for label, cmd, cwd in [
        ("build", ["lake", "build", "Uniform", "UniformTest"], ROOT / "lean"),
        ("lock", [sys.executable, "scripts/check_statement_lock.py"], ROOT),
        ("audit", [sys.executable, "scripts/check_lean_axioms.py", "--json"], ROOT),
    ]:
        run = subprocess.run(
            cmd, cwd=cwd, capture_output=True, text=True, encoding="utf8", timeout=1800
        )
        atomic_write_text(directory / f"{label}.log", run.stdout + run.stderr)
        result[label] = run.returncode
        if run.returncode:
            result["ok"] = False
            break
    atomic_write_text(directory / "autopilot.json", json.dumps(result, sort_keys=True))
    return result
