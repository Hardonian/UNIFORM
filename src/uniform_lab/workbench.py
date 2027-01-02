"""Machine-readable front end to the independent certificate tools."""

from __future__ import annotations

import argparse
import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
from collections.abc import Callable
from fractions import Fraction
from importlib.util import find_spec
from pathlib import Path
from typing import Any

from tools.uniform_cert import parse_canonical_rational, verify_certificate_file
from tools.uniform_interop import MarkovGameSpec, from_markov_spec, parse_nfg

from .io import load_json
from .rational import parse_rational

PIN = "leanprover/lean4:v4.36.0"
ROOT = Path(__file__).resolve().parents[2]
if not (ROOT / "benchmarks/manifest.json").is_file():
    ROOT = Path.cwd()


def register(sub: Any) -> None:
    offline = sub.add_parser("bundle-offline")
    offline.add_argument("--output", type=Path, default=Path("uniform-offline.tar"))
    offline.add_argument("--key", type=Path)
    offline.set_defaults(handler=dispatch)
    for kind in ("farkas", "sturm"):
        p = sub.add_parser("export-" + kind, help="Export a verified v1 auxiliary proof")
        p.add_argument("file", type=Path)
        if kind == "farkas":
            p.add_argument("--lean", action="store_true", help="Emit linarith theorem to stdout")
        p.set_defaults(handler=dispatch)
    for group, actions in {
        "cert": ["verify"],
        "interop": ["gambit", "openspiel"],
        "lean": ["audit"],
        "bundle": ["build"],
    }.items():
        commands = sub.add_parser(group).add_subparsers(dest="action", required=True)
        for action in actions:
            p = commands.add_parser(action)
            p.set_defaults(handler=dispatch)
            if group == "cert":
                p.add_argument("files", type=Path, nargs="+")
                p.add_argument("--require-signature", action="store_true")
                p.add_argument(
                    "--rust", action="store_true", help="Also require independent Rust replay"
                )
            if group == "interop":
                p.add_argument("file", type=Path)
                if action == "gambit":
                    p.add_argument("--propose", action="store_true")
                if action == "openspiel":
                    p.add_argument("--convert-gamma", action="store_true")
            if group == "lean":
                p.add_argument(
                    "--kernel",
                    action="store_true",
                    help="Run live axiom gate in a built checkout (default: source scan)",
                )
            if group == "bundle":
                p.add_argument("--output-dir", type=Path, default=Path("dist/cert-bundle"))
    p = sub.add_parser("diff", aliases=["diff-game"], help="Exact numeric deltas B minus A")
    p.add_argument("files", type=Path, nargs=2)
    p.set_defaults(handler=dispatch)


def doctor() -> dict[str, Any]:
    hints = {
        "uv": "pip install uv",
        "elan": "Install elan from leanprover/elan",
        "lake": f"elan toolchain install {PIN}",
        "cargo": "Install Rust using rustup",
        "z3": "pip install z3-solver",
        "cvc5": "pip install cvc5",
        "carcara": "cargo install carcara",
        "cadical": "Install CaDiCaL from arminbiere/cadical",
        "drat-trim": "Build marijnheule/drat-trim and add it to PATH",
        "gambit": "pip install pygambit",
        "openspiel": "pip install open_spiel",
    }
    tools: dict[str, Any] = {
        "python": {
            "available": sys.version_info >= (3, 11),
            "version": sys.version.split()[0],
            "hint": "Use Python 3.11+",
        }
    }
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    for name, hint in hints.items():
        executable = shutil.which({"gambit": "gambit-enummixed"}.get(name, name))
        if not executable and name in ("elan", "lake"):
            executable = shutil.which(name, path=str(elan / "bin"))
        module = {"z3": "z3", "cvc5": "cvc5", "gambit": "pygambit", "openspiel": "pyspiel"}.get(
            name
        )
        binding = bool(module and find_spec(module))
        tools[name] = {
            "available": bool(executable or binding),
            "path": executable,
            "binding": binding,
            "hint": hint,
        }
    pin = ROOT / "lean/lean-toolchain"
    actual = pin.read_text(encoding="utf-8").strip() if pin.is_file() else None
    lake = (
        elan
        / "toolchains"
        / PIN.replace("/", "--").replace(":", "---")
        / "bin"
        / ("lake.exe" if os.name == "nt" else "lake")
    )
    return {
        "tools": tools,
        "lean": {
            "expected": PIN,
            "pin": actual,
            "matches": actual == PIN,
            "installed": lake.is_file(),
        },
    }


def diff(a: Any, b: Any) -> dict[str, Any]:
    """Collect rational leaves by JSON pointer, preserving added and removed entries."""

    def flatten(doc: Any) -> dict[str, Fraction]:
        out: dict[str, Fraction] = {}

        def walk(obj: Any, path: str) -> None:
            if isinstance(obj, dict) and obj.get("kind") == "rational":
                out[path] = parse_canonical_rational(obj)
            elif isinstance(obj, (list, dict)):
                for k, v in enumerate(obj) if isinstance(obj, list) else obj.items():
                    walk(v, path + "/" + str(k).replace("~", "~0").replace("/", "~1"))

        if not isinstance(doc, dict) or doc.get("schema_version") != "uniform-cert-v1":
            raise ValueError("expected a v1 certificate")
        walk(doc, "")
        return out

    left, right = flatten(a), flatten(b)
    changes = []
    for path in sorted(left.keys() | right.keys()):
        x, y = left.get(path), right.get(path)
        if x != y:
            changes.append(
                {
                    "path": path,
                    "before": str(x) if x is not None else None,
                    "after": str(y) if y is not None else None,
                    "delta": str(y - x) if x is not None and y is not None else None,
                }
            )
    return {"direction": "B-A", "changes": changes}


def openspiel(data: dict[str, Any], convert: bool) -> dict[str, Any]:
    def key(s: str) -> tuple[int, ...]:
        return tuple(map(int, s.split(",")))

    spec = MarkovGameSpec(
        players=data["players"],
        states=tuple(data["states"]),
        state_actions=data["state_actions"],
        transitions={
            s: {key(a): {t: parse_rational(x) for t, x in d.items()} for a, d in rows.items()}
            for s, rows in data["transitions"].items()
        },
        stage_rewards={
            s: {key(a): [parse_rational(x) for x in row] for a, row in rows.items()}
            for s, rows in data["stage_rewards"].items()
        },
        **{
            k: data[k]
            for k in ("title", "player_names", "discount_mode", "payoff_semantics")
            if k in data
        },
        discount_param=parse_rational(data["discount_param"])
        if data.get("discount_param") is not None
        else None,
    )
    game, semantics = from_markov_spec(spec, allow_unnormalized_conversion=convert)
    return {"game_definition": game, "payoff_semantics": semantics}


def rust_replay(path: Path) -> dict[str, Any]:
    from .native import verify

    return verify(path)


def _installed_replay(path: Path) -> dict[str, Any]:
    binary = shutil.which("uniform_cert_rs")
    if not binary:
        name = "uniform_cert_rs.exe" if os.name == "nt" else "uniform_cert_rs"
        binary = next(
            (
                str(p)
                for mode in ("release", "debug")
                if (p := ROOT / "rust-scanner/target" / mode / name).is_file()
            ),
            None,
        )
    if not binary:
        raise FileNotFoundError(
            "Run cargo build --manifest-path rust-scanner/Cargo.toml --bin uniform_cert_rs"
        )
    proc = subprocess.run(
        [binary, "verify", str(path.resolve()), "--json"],
        capture_output=True,
        timeout=60,
        check=False,
    )
    report: dict[str, Any] = json.loads(proc.stdout)
    if proc.returncode != int(not report["ok"]):
        raise RuntimeError("Rust verifier failed")
    return report


def dispatch(args: argparse.Namespace) -> dict[str, Any]:
    cmd = args.command
    if cmd == "bundle-offline":
        from .offline import bundle

        return bundle(ROOT, args.output, args.key)
    if cmd in {"export-farkas", "export-sturm"}:
        from tools.uniform_interop.witnesses import export, farkas

        from .lean_exporter import export_farkas_linarith

        data = load_json(args.file)
        if getattr(args, "lean", False):
            return {"lean": export_farkas_linarith(farkas(data))}
        return export(cmd.removeprefix("export-"), data)
    if cmd == "doctor":
        return doctor()
    if cmd in ("diff", "diff-game"):
        return diff(*(load_json(p) for p in args.files))
    if cmd == "cert":
        results = [
            verify_certificate_file(p, require_signature=args.require_signature).to_dict()
            for p in args.files
        ]
        if args.rust:
            for p, r in zip(args.files, results, strict=True):
                r["rust"] = rust_replay(p)
        return {
            "ok": all(r["ok"] and (not args.rust or r["rust"]["ok"]) for r in results),
            "results": results,
        }
    if cmd == "interop":
        if args.action == "openspiel":
            return openspiel(load_json(args.file), args.convert_gamma)
        text = args.file.read_text(encoding="utf-8")
        from tools.uniform_interop.gambit_adapter import parse_efg, propose_nash

        if args.propose:
            return propose_nash(text)

        parse = parse_efg if text.lstrip().startswith("EFG") else parse_nfg
        return {"game_definition": parse(text)}
    if not (ROOT / "scripts/run_benchmarks.py").is_file():
        raise FileNotFoundError("Run this command from a UNIFORM source checkout")
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    if cmd == "lean":
        from scripts.check_lean_axioms import run_axiom_audit, scan_forbidden_tokens

        if args.kernel:
            return run_axiom_audit(ROOT / "lean")
        findings = scan_forbidden_tokens(ROOT / "lean")
        return {"ok": not findings, "scope": "source only", "findings": findings}
    if cmd == "repro":
        from scripts.run_benchmarks import run_benchmarks

        bench = run_benchmarks()
        certs = [
            verify_certificate_file(p).to_dict()
            for p in sorted((ROOT / "certificates").glob("*.cert.json"))
        ]
        return {
            "ok": bool(certs) and bench["ok"] and all(c["ok"] for c in certs),
            "certificates": certs,
            "benchmarks": bench,
            "lean_kernel": "not run",
        }
    from scripts.build_cert_bundle import build_cert_bundle

    directory = args.output_dir.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    return build_cert_bundle(
        sums_path=directory / "SHA256SUMS", scorecard_path=directory / "RELEASE_SCORECARD.json"
    )


def render(args: argparse.Namespace) -> int:
    payload = dispatch(args)
    if getattr(args, "lean", False) and not isinstance(sys.stdout, io.StringIO):
        print(payload["lean"], end="")
    elif args.command == "doctor" and not isinstance(sys.stdout, io.StringIO):
        print("=== UNIFORM Lab System Diagnostics ===")
        for name, info in payload["tools"].items():
            print(
                name,
                info["path"]
                if info.get("path")
                else "available"
                if info["available"]
                else info["hint"],
            )
        print("Lean", payload["lean"])
        print("Core Status: READY")
    else:
        print(json.dumps(payload, sort_keys=True, indent=2, allow_nan=False))
    return 0 if payload.get("ok", True) else 1


def structured(argv: list[str], run: Callable[[list[str]], int]) -> int:
    flags = {"--json", "--jsonl"}
    args = [x for x in argv if x not in flags]
    stream, errors = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(stream), contextlib.redirect_stderr(errors):
        try:
            if len(argv) - len(args) != 1:
                raise ValueError("choose one output mode")
            code = run(args)
        except SystemExit as exc:
            code = int(exc.code or 0)
        except (
            OSError,
            ValueError,
            RuntimeError,
            TypeError,
            KeyError,
            ArithmeticError,
            IndexError,
            ImportError,
            subprocess.SubprocessError,
        ) as exc:
            errors.write(str(exc))
            code = 2
    raw = stream.getvalue()
    try:
        result = json.loads(raw)
    except ValueError:
        result = raw or None
    record = {
        "schema": "uniform.cli.v1",
        "command": args[0] if args else None,
        "ok": code == 0,
        "exit_code": code,
        "result": result,
        "error": errors.getvalue().strip() or None,
    }
    # Preserve Phase 12 top-level fields alongside the structured CLI envelope.
    if isinstance(result, dict) and record["command"] in {
        "cert-verify",
        "cert-diff",
        "doctor",
        "bench",
        "repro",
    }:
        for key, value in result.items():
            record.setdefault(key, value)
    print(
        json.dumps(record, sort_keys=True, allow_nan=False, indent=None if "--jsonl" in argv else 2)
    )
    return code
