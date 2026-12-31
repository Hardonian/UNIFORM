"""Unified certificate operations: verification, exact diffing, LaTeX export, and scaffolding."""

from __future__ import annotations

import json
import platform
import re
import sys
from collections.abc import Mapping, Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any

from .io import atomic_write_text, dump_json
from .rational import rational_text

_SAFE_NAME_RE = re.compile(r"[^A-Za-z0-9_]+")


def find_repo_root(start: Path | None = None) -> Path:
    """Locate the UNIFORM repository root containing ``tools/`` and ``schemas/``."""
    base = (start or Path(__file__).resolve()).resolve()
    for candidate in (base, *base.parents):
        if (candidate / "tools" / "uniform_cert").is_dir():
            return candidate
    return Path.cwd().resolve()


def _ensure_repo_on_path(repo_root: Path | None = None) -> Path:
    root = find_repo_root(repo_root)
    root_str = str(root)
    if root_str not in sys.path:
        sys.path.insert(0, root_str)
    return root


def verify_cert_document(doc: Mapping[str, Any]) -> dict[str, Any]:
    """Verify an in-memory ``uniform-cert-v1`` certificate dict using ``tools.uniform_cert``."""
    _ensure_repo_on_path()
    from tools.uniform_cert import verify_certificate

    return verify_certificate(dict(doc)).to_dict()


def verify_cert_paths(paths: Sequence[str | Path]) -> list[dict[str, Any]]:
    """Verify one or more ``uniform-cert-v1`` files on disk."""
    _ensure_repo_on_path()
    from tools.uniform_cert import verify_certificate_file

    results: list[dict[str, Any]] = []
    for raw_path in paths:
        p = Path(raw_path)
        res = verify_certificate_file(p).to_dict()
        res["path"] = str(p)
        results.append(res)
    return results


def _try_parse_exact_rat(node: Any) -> Fraction | None:
    if (
        isinstance(node, Mapping)
        and node.get("kind") == "rational"
        and isinstance(node.get("num"), str)
        and isinstance(node.get("den"), str)
    ):
        return Fraction(int(node["num"]), int(node["den"]))
    return None


def _collect_sturm_entries(node: Any, prefix: str = "$") -> dict[str, dict[str, Any]]:
    found: dict[str, dict[str, Any]] = {}
    if isinstance(node, Mapping):
        if node.get("kind") == "algebraic_sturm":
            found[prefix] = dict(node)
            return found
        for k, v in node.items():
            found.update(_collect_sturm_entries(v, f"{prefix}.{k}"))
    elif isinstance(node, list):
        for idx, item in enumerate(node):
            found.update(_collect_sturm_entries(item, f"{prefix}[{idx}]"))
    return found


def diff_certificates(path_a: str | Path, path_b: str | Path) -> dict[str, Any]:
    """Compute an exact mathematical and provenance diff between two ``uniform-cert-v1`` files."""
    doc_a = json.loads(Path(path_a).read_text(encoding="utf-8"))
    doc_b = json.loads(Path(path_b).read_text(encoding="utf-8"))
    if not isinstance(doc_a, dict) or not isinstance(doc_b, dict):
        raise ValueError("both certificate files must contain JSON objects")

    eps_a = _try_parse_exact_rat(doc_a.get("epsilon"))
    eps_b = _try_parse_exact_rat(doc_b.get("epsilon"))
    eps_delta = rational_text(eps_b - eps_a) if (eps_a is not None and eps_b is not None) else None

    reg_a = _try_parse_exact_rat(doc_a.get("max_unilateral_regret"))
    reg_b = _try_parse_exact_rat(doc_b.get("max_unilateral_regret"))
    reg_delta = rational_text(reg_b - reg_a) if (reg_a is not None and reg_b is not None) else None

    prov_a = doc_a.get("provenance") or {}
    prov_b = doc_b.get("provenance") or {}
    thms_a = set(prov_a.get("lean_theorems") or [])
    thms_b = set(prov_b.get("lean_theorems") or [])

    sturm_a = _collect_sturm_entries(doc_a)
    sturm_b = _collect_sturm_entries(doc_b)
    sturm_changes = [
        k for k in sorted(set(sturm_a) | set(sturm_b)) if sturm_a.get(k) != sturm_b.get(k)
    ]

    same_game = doc_a.get("game_hash_sha256") == doc_b.get("game_hash_sha256")
    changed_top_keys = sorted(k for k in (set(doc_a) | set(doc_b)) if doc_a.get(k) != doc_b.get(k))
    return {
        "schema": "uniform.cert-diff/v1",
        "left_path": str(path_a),
        "right_path": str(path_b),
        "left_id": doc_a.get("certificate_id"),
        "right_id": doc_b.get("certificate_id"),
        "same_game_hash": same_game,
        "changed_top_keys": changed_top_keys,
        "epsilon": {
            "left": rational_text(eps_a) if eps_a is not None else None,
            "right": rational_text(eps_b) if eps_b is not None else None,
            "delta": eps_delta,
        },
        "max_unilateral_regret": {
            "left": rational_text(reg_a) if reg_a is not None else None,
            "right": rational_text(reg_b) if reg_b is not None else None,
            "delta": reg_delta,
        },
        "provenance": {
            "left_status": prov_a.get("verification_status"),
            "right_status": prov_b.get("verification_status"),
            "theorems_added": sorted(thms_b - thms_a),
            "theorems_removed": sorted(thms_a - thms_b),
        },
        "sturm_paths_changed": sturm_changes,
        "identical": len(changed_top_keys) == 0,
    }


def _escape_latex(text: str) -> str:
    replacements = {
        "\\": r"\textbackslash{}",
        "&": r"\&",
        "%": r"\%",
        "$": r"\$",
        "#": r"\#",
        "_": r"\_",
        "{": r"\{",
        "}": r"\}",
        "~": r"\textasciitilde{}",
        "^": r"\textasciicircum{}",
    }
    return "".join(replacements.get(ch, ch) for ch in text)


def _format_latex_exact(node: Any) -> str:
    rat = _try_parse_exact_rat(node)
    if rat is not None:
        if rat.denominator == 1:
            return str(rat.numerator)
        if rat.numerator < 0:
            return rf"-\frac{{{-rat.numerator}}}{{{rat.denominator}}}"
        return rf"\frac{{{rat.numerator}}}{{{rat.denominator}}}"
    if isinstance(node, Mapping) and node.get("kind") == "algebraic_sturm":
        interval = node.get("interval") or []
        if len(interval) == 2:
            lo_tex = _format_latex_exact(interval[0])
            hi_tex = _format_latex_exact(interval[1])
            return rf"\alpha \in \left[{lo_tex}, {hi_tex}\right]"
        return r"\alpha"
    return _escape_latex(str(node))


def _state_figures(game: Mapping[str, Any]) -> list[str]:
    states = game.get("states")
    if not isinstance(states, list) or not game.get("stage_rewards"):
        return []
    lines = []
    ids = {state: f"q{i}" for i, state in enumerate(states)}
    diagram = [r"\begin{tikzpicture}"]
    edges: dict[tuple[str, str], int] = {}
    transitions = [r"\begin{tabular}{lll}Edge & Joint action & Probability \\"]
    for i, state in enumerate(states):
        label = _escape_latex(str(state))
        node = ids[state]
        diagram.append(rf"\node[draw] ({node}) at ({{360*{i}/{len(states)}}}:3cm) {{{label}}};")
        menus = game["state_actions"][state]
        if len(menus) == 2:
            rows, cols = menus
            lines.extend(
                [
                    r"\par\begin{tabular}{l" + "c" * len(cols) + "}",
                    label + " & " + " & ".join(_escape_latex(str(c)) for c in cols) + r" \\",
                ]
            )
            for a, action in enumerate(rows):
                cells = [_escape_latex(str(action))]
                for b in range(len(cols)):
                    values = game["stage_rewards"][state][f"{a},{b}"]
                    cells.append("$(" + ", ".join(map(_format_latex_exact, values)) + ")$")
                lines.append(" & ".join(cells) + r" \\")
            lines.append(r"\end{tabular}")
        for joint, targets in game["transitions"][state].items():
            for target, value in targets.items():
                if _try_parse_exact_rat(value) == 0:
                    continue
                pair = node, ids[target]
                if pair not in edges:
                    edges[pair] = len(edges) + 1
                    style = "loop above" if state == target else "bend left=20"
                    diagram.append(
                        rf"\path[->] ({node}) edge[{style}] node[auto] "
                        rf"{{{edges[pair]}}} ({ids[target]});"
                    )
                prob = _format_latex_exact(value)
                transitions.append(
                    rf"{edges[pair]} & {_escape_latex(str(joint))} & $" + prob + r"$ \\"
                )
    return [
        *lines,
        r"\par",
        *diagram,
        r"\end{tikzpicture}",
        r"\par",
        *transitions,
        r"\end{tabular}",
    ]


def export_certificate_latex(cert: Mapping[str, Any]) -> str:
    """Export a ``uniform-cert-v1`` certificate as a publication-ready LaTeX table."""
    title = _escape_latex(str(cert.get("title", cert.get("certificate_id", "Certificate"))))
    cert_id = _escape_latex(str(cert.get("certificate_id", "")))
    family = _escape_latex(str(cert.get("game_family", "")))
    semantics = _escape_latex(str(cert.get("payoff_semantics", "")))
    kind = _escape_latex(str(cert.get("certificate_kind", "")))
    game_hash = _escape_latex(str(cert.get("game_hash_sha256", ""))[:16])
    eps = _format_latex_exact(cert.get("epsilon")) if cert.get("epsilon") is not None else "N/A"
    reg = (
        _format_latex_exact(cert.get("max_unilateral_regret"))
        if cert.get("max_unilateral_regret") is not None
        else "N/A"
    )
    prov = cert.get("provenance") or {}
    status = _escape_latex(str(prov.get("verification_status", "UNKNOWN")))
    lean_mod = _escape_latex(str(prov.get("lean_module") or "N/A"))
    lean_theorems = prov.get("lean_theorems") or []

    label_slug = re.sub(r"[^A-Za-z0-9_-]+", "-", str(cert.get("certificate_id", "cert")))
    lines: list[str] = [
        "% Auto-generated by UNIFORM Lab (`uniform export-latex`)",
        r"\begin{table}[htbp]",
        r"\centering",
        rf"\caption{{{title}}}",
        rf"\label{{tab:{label_slug}}}",
        r"\begin{tabular}{ll}",
        r"\hline",
        r"\textbf{Field} & \textbf{Exact Value} \\",
        r"\hline",
        rf"Certificate ID & \texttt{{{cert_id}}} \\",
        rf"Kind / Family & \texttt{{{kind}}} / \texttt{{{family}}} \\",
        rf"Payoff Semantics & \texttt{{{semantics}}} \\",
        rf"Game Hash (SHA-256) & \texttt{{{game_hash}\dots}} \\",
        rf"Declared $\varepsilon$ & ${eps}$ \\",
        rf"Max Unilateral Regret & ${reg}$ \\",
        rf"Verification Status & \texttt{{{status}}} \\",
        rf"Lean 4 Module & \texttt{{{lean_mod}}} \\",
    ]

    val_vec = cert.get("value_vector")
    if isinstance(val_vec, list):
        vec_tex = ", ".join(_format_latex_exact(v) for v in val_vec)
        lines.append(rf"Value Vector & $\left({vec_tex}\right)$ \\")
    elif isinstance(val_vec, Mapping):
        for phase_key, vec in val_vec.items():
            if isinstance(vec, list):
                vec_tex = ", ".join(_format_latex_exact(v) for v in vec)
                lines.append(
                    rf"Value ({_escape_latex(str(phase_key))}) & $\left({vec_tex}\right)$ \\"
                )

    if lean_theorems:
        thms_tex = ", ".join(rf"\texttt{{{_escape_latex(str(t))}}}" for t in lean_theorems[:4])
        lines.append(rf"Lean Theorems & {thms_tex} \\")

    lines.extend(
        [
            r"\hline",
            r"\end{tabular}",
            r"\end{table}",
            "",
        ]
    )
    game = cert.get("game_definition", {})
    absorbing = game.get("absorbing_table", {})
    rows = game.get("payoffs", absorbing.get("exit_payoff", {}))
    if isinstance(rows, Mapping) and rows:
        lines.append(r"\begin{tabular}{ll}Action & Payoff vector \\")
        for action, row in rows.items():
            if isinstance(row, list):
                values = ", ".join(_format_latex_exact(v) for v in row)
                lines.append(rf"{_escape_latex(str(action))} & $({values})$ \\")
        lines.append(r"\end{tabular}")
    lines.extend(_state_figures(game))
    if absorbing:
        lines.extend([r"\begin{tikzpicture}", r"\node[draw] (s) at (0,0) {Active};"])
        for i, (action, p) in enumerate(absorbing["exit_prob"].items()):
            if _try_parse_exact_rat(p):
                label = _escape_latex(str(action))
                lines.append(rf"\node[draw] (t{i}) at (5,{-i}) {{Exit {label}}};")
                lines.append(
                    rf"\draw[->] (s) -- node[above] {{$ {_format_latex_exact(p)} $}} (t{i});"
                )
        lines.append(r"\end{tikzpicture}")
    for theorem in lean_theorems:
        lines.append(r"\fbox{\texttt{" + _escape_latex(str(theorem)) + r"}}")
    return "\n".join(lines)


def run_benchmark_suite(*, generate: bool = False) -> dict[str, Any]:
    """Run the repository benchmark suite programmatically via ``scripts.run_benchmarks``."""
    _ensure_repo_on_path()
    from scripts.run_benchmarks import generate_benchmark_fixtures, run_benchmarks

    if generate:
        generate_benchmark_fixtures()
    return run_benchmarks()


def sturm_isolate_summary(
    poly_coeffs: Sequence[str | int | Fraction],
    lo: str | int | Fraction,
    hi: str | int | Fraction,
) -> dict[str, Any]:
    """Run exact zero-float Sturm root-isolation certification over ``Q[x]``."""
    _ensure_repo_on_path()
    from tools.uniform_cert.sturm import (
        QPoly,
        SturmCertificateError,
        certify_sturm_interval,
        is_square_free,
        sign_variations,
        sturm_chain,
        sturm_root_count,
    )

    from .rational import parse_rational

    if not poly_coeffs:
        raise ValueError("poly_coeffs must be a non-empty list of exact rationals")
    coeffs = tuple(parse_rational(c, field="poly_coeffs") for c in poly_coeffs)
    lo_q = parse_rational(lo, field="lo")
    hi_q = parse_rational(hi, field="hi")
    poly = QPoly(coeffs)
    sq_free = is_square_free(poly)
    chain = sturm_chain(poly) if poly.degree >= 1 else ()
    var_lo = sign_variations(chain, lo_q) if chain else 0
    var_hi = sign_variations(chain, hi_q) if chain else 0
    val_lo = poly.evaluate(lo_q)
    val_hi = poly.evaluate(hi_q)

    root_count: int | None = None
    unique_certified = False
    error: str | None = None
    try:
        root_count = sturm_root_count(poly, lo_q, hi_q)
        certify_sturm_interval(poly, lo_q, hi_q)
        unique_certified = True
    except SturmCertificateError as exc:
        error = str(exc)

    return {
        "schema": "uniform.sturm-isolation/v1",
        "degree": poly.degree,
        "coeffs": [rational_text(c) for c in poly.coeffs],
        "interval": [rational_text(lo_q), rational_text(hi_q)],
        "square_free": sq_free,
        "chain_length": len(chain),
        "variations_lo": var_lo,
        "variations_hi": var_hi,
        "eval_lo": rational_text(val_lo),
        "eval_hi": rational_text(val_hi),
        "root_count": root_count,
        "unique_root_certified": unique_certified,
        "error": error,
    }


def parse_gambit_nfg_file(path: str | Path) -> dict[str, Any]:
    """Parse a Gambit ``.nfg`` file into exact UNIFORM IR without float coercion."""
    _ensure_repo_on_path()
    from tools.uniform_interop import parse_nfg

    return parse_nfg(Path(path).read_text(encoding="utf-8"))


def doctor_fix_suggestions(diagnostics: Mapping[str, Any]) -> list[dict[str, str]]:
    """Produce actionable per-tool remediation commands for missing optional backends."""
    is_win = platform.system().lower().startswith("win")
    fixes: list[dict[str, str]] = []
    if not diagnostics.get("lake"):
        fixes.append(
            {
                "tool": "Lean 4 / Lake (elan)",
                "command": (
                    "winget install elan"
                    if is_win
                    else (
                        "curl https://raw.githubusercontent.com/leanprover/elan/"
                        "master/elan-init.sh -sSf | sh"
                    )
                ),
            }
        )
    if not diagnostics.get("rust_cargo"):
        fixes.append(
            {
                "tool": "Rust / Cargo (rustup)",
                "command": (
                    "winget install Rustlang.Rustup"
                    if is_win
                    else "curl https://sh.rustup.rs -sSf | sh"
                ),
            }
        )
    if not diagnostics.get("z3_binding"):
        fixes.append({"tool": "Z3 Python bindings", "command": "uv pip install z3-solver"})
    if not diagnostics.get("cvc5_binding"):
        fixes.append({"tool": "cvc5 Python bindings", "command": "uv pip install cvc5"})
    return fixes


def scaffold_project(
    target_dir: str | Path,
    *,
    name: str,
    players: int = 3,
) -> dict[str, Any]:
    """Scaffold a starter UNIFORM quitting-game project with game, profile, test, and Lean stub."""
    if players < 1 or players > 6:
        raise ValueError("players must be between 1 and 6 for scaffold_project")
    clean_slug = _SAFE_NAME_RE.sub("_", name.strip()).strip("_") or "uniform_game"
    pascal = "".join(tok.capitalize() for tok in clean_slug.split("_") if tok) or "UniformGame"
    out_dir = Path(target_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    max_mask = (1 << players) - 1
    payoffs: dict[str, list[int]] = {}
    for mask in range(1, max_mask + 1):
        if mask == max_mask:
            payoffs[str(mask)] = [2] * players
        else:
            payoffs[str(mask)] = [1 if ((mask >> i) & 1) else 0 for i in range(players)]

    game_doc = {
        "schema": "uniform.quitting-game/v1",
        "title": name,
        "players": players,
        "continuation": [0] * players,
        "payoffs": payoffs,
    }
    profile_doc = {
        "schema": "uniform.periodic-profile/v1",
        "phases": [["1"] * players],
    }

    game_path = out_dir / "game.json"
    profile_path = out_dir / "profile.json"
    test_path = out_dir.joinpath(f"test_{clean_slug.lower()}.py")
    lean_path = out_dir.joinpath(f"{pascal}Receipt.lean")

    atomic_write_text(out_dir / "uniform.toml", "[grid]\nperiod = 1\ndenominator = 2\n")
    atomic_write_text(game_path, dump_json(game_doc))
    atomic_write_text(profile_path, dump_json(profile_doc))
    atomic_write_text(
        test_path,
        "\n".join(
            [
                '"""Auto-generated UNIFORM exact regret verification test."""',
                "from pathlib import Path",
                "from uniform_lab.io import load_json, load_quitting_game",
                "from uniform_lab.quitting import (",
                "    normalize_profile,",
                "    periodic_regret_certificate,",
                ")",
                "",
                "ROOT = Path(__file__).resolve().parent",
                "",
                f"def test_{clean_slug.lower()}_exact_regret() -> None:",
                '    game = load_quitting_game(ROOT / "game.json")',
                '    raw_profile = load_json(ROOT / "profile.json")',
                '    profile = normalize_profile(game, raw_profile["phases"])',
                "    cert = periodic_regret_certificate(game, profile)",
                "    assert cert.maximum_regret == 0",
                "",
            ]
        ),
    )
    atomic_write_text(
        lean_path,
        "\n".join(
            [
                "/-",
                f"Starter Lean 4 receipt scaffold for {name} ({players} players).",
                "Generate full exact-arithmetic theorems via:",
                (
                    f"  uniform export-lean {game_path.name} {profile_path.name} "
                    f"--output {lean_path.name}"
                ),
                "-/",
                f"namespace Uniform.User.{pascal}",
                f"def numPlayers : Nat := {players}",
                f"end Uniform.User.{pascal}",
                "",
            ]
        ),
    )
    return {
        "schema": "uniform.project-scaffold/v1",
        "name": name,
        "players": players,
        "directory": str(out_dir),
        "files": [str(game_path), str(profile_path), str(test_path), str(lean_path)],
    }
