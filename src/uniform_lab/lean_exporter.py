"""Export verified quitting-game certificates as formal Lean 4 theorem files."""

from __future__ import annotations

import re
from fractions import Fraction

from .proofs import FarkasCertificate
from .quitting import PeriodicRegretCertificate, QuittingGame
from .rational import rational_text

_LEAN_IDENTIFIER = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
_MAX_LINE_LENGTH = 100


def pascal_stem(raw_name: str, fallback: str = "QuittingInstance") -> str:
    tokens = [tok for tok in re.split(r"[^A-Za-z0-9]+", raw_name) if tok]
    if not tokens:
        return fallback
    stem = "".join(tok[0].upper() + tok[1:] for tok in tokens)
    if stem[0].isdigit():
        stem = f"_{stem}"
    if not _LEAN_IDENTIFIER.fullmatch(stem) or stem == "GeneratedInstance":
        return fallback
    return stem


def resolve_namespace(
    module_name: str | None,
    game_name: str,
    players: int,
    period: int,
) -> str:
    if module_name is not None:
        parts = module_name.split(".")
        if not parts or any(not _LEAN_IDENTIFIER.fullmatch(part) for part in parts):
            raise ValueError("module_name must be a dot-separated Lean identifier")
        if any(part == "GeneratedInstance" for part in parts):
            raise ValueError("module_name must not use generic GeneratedInstance")
        return ".".join(parts)

    stem = pascal_stem(game_name)
    if stem == "QuittingInstance":
        stem = f"{stem}P{players}T{period}"
    return f"Uniform.{stem}"


_pascal_stem = pascal_stem
_resolve_namespace = resolve_namespace


def _lean_rat(value: Fraction) -> str:
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator} / {value.denominator}"


def _wrap_comma_items(items: list[str], indent: str, max_len: int = 96) -> list[str]:
    if not items:
        return []
    lines: list[str] = []
    current = indent
    for idx, item in enumerate(items):
        sep = ", " if idx + 1 < len(items) else ""
        token = f"{item}{sep}"
        if current == indent:
            current = f"{indent}{token}"
        elif len(current) + 1 + len(token) <= max_len:
            current = f"{current} {token}"
        else:
            lines.append(current)
            current = f"{indent}{token}"
    if current != indent:
        lines.append(current)
    return lines


def _format_list_def(doc: str, decl_head: str, items: list[str]) -> list[str]:
    one_line = f"{decl_head} := [{', '.join(items)}]"
    lines = [f"/-- {doc} -/"]
    if len(one_line) <= _MAX_LINE_LENGTH:
        lines.append(one_line)
        return lines
    lines.append(f"{decl_head} :=")
    if not items:
        lines.append("  []")
        return lines
    lines.append("  [")
    lines.extend(_wrap_comma_items(items, indent="    ", max_len=96))
    lines.append("  ]")
    return lines


def _format_norm_num(args: list[str]) -> list[str]:
    one_line = f"  norm_num [{', '.join(args)}]"
    if len(one_line) <= _MAX_LINE_LENGTH:
        return [one_line]
    lines = ["  norm_num ["]
    lines.extend(_wrap_comma_items(args, indent="    ", max_len=96))
    lines.append("  ]")
    return lines


def export_lean_certificate(
    game: QuittingGame,
    certificate: PeriodicRegretCertificate,
    module_name: str | None = None,
    game_name: str = "QuittingInstance",
) -> str:
    """Generate a Lean file checking the certificate's concrete rational arithmetic.

    The generated theorem recomputes every reported regret from the supplied value and
    best-deviation arrays and checks the common bound using kernel `norm_num`. It does
    not derive those arrays from the game/profile semantics, so it is an arithmetic
    certificate rather than a formal proof of equilibrium.
    """

    namespace = resolve_namespace(module_name, game_name, game.players, certificate.period)
    safe_game_name = " ".join(game_name.splitlines())

    lines: list[str] = [
        "/-",
        "Copyright (c) 2026 UNIFORM Contributors. All rights reserved.",
        "Released under Apache 2.0 license as described in the file LICENSE.",
        "Authors: UNIFORM Contributors",
        "-/",
        "module",
        "",
        "public import Uniform.Certificate",
        "import Mathlib.Tactic.NormNum",
        "",
        "/-!",
        f"# Exact rational arithmetic certificate for {safe_game_name}",
        "",
        f"Players: {game.players}",
        f"Maximum regret: {rational_text(certificate.maximum_regret)}",
        "",
        "Scope: this file checks the reported regret arithmetic and bound. It does not",
        "derive phase values or deviation values from the game/profile semantics.",
        "-/",
        "",
        "@[expose] public section",
        "",
        f"namespace {namespace}",
        "",
        "open Uniform",
        "",
        "/-- Number of players in the quitting game. -/",
        f"def numPlayers : Nat := {game.players}",
        "",
    ]

    lines.extend(
        _format_list_def(
            "Continuation payoff vector when all players continue.",
            "def continuationPayoff : List ℚ",
            [_lean_rat(x) for x in game.continuation],
        )
    )
    lines.append("")

    lines.append("/-- Absorbing payoff vectors indexed by non-zero quitting masks. -/")
    lines.append("def absorbingPayoffs : List (List ℚ) := [")
    for mask in sorted(game.payoffs):
        row = ", ".join(_lean_rat(x) for x in game.payoffs[mask])
        row_line = f"  [{row}],"
        if len(row_line) <= _MAX_LINE_LENGTH:
            lines.append(row_line)
        else:
            lines.append("  [")
            lines.extend(_wrap_comma_items([_lean_rat(x) for x in game.payoffs[mask]], "    ", 96))
            lines.append("  ],")
    lines.append("]")
    lines.append("")

    lines.append("/-- Maximum unilateral deviation regret across all phases and players. -/")
    lines.append(f"def maximumRegret : ℚ := {_lean_rat(certificate.maximum_regret)}")
    lines.append("")

    for phase_idx, values in enumerate(certificate.values):
        lines.extend(
            _format_list_def(
                f"Phase {phase_idx} expected payoffs per player.",
                f"def phase{phase_idx}Values : List ℚ",
                [_lean_rat(v) for v in values],
            )
        )
    for phase_idx, dev_values in enumerate(certificate.best_deviation_values):
        lines.extend(
            _format_list_def(
                f"Phase {phase_idx} best unilateral deviation payoffs per player.",
                f"def phase{phase_idx}BestDeviations : List ℚ",
                [_lean_rat(d) for d in dev_values],
            )
        )
    for phase_idx, regrets in enumerate(certificate.regrets):
        lines.extend(
            _format_list_def(
                f"Phase {phase_idx} unilateral deviation regrets per player.",
                f"def phase{phase_idx}Regrets : List ℚ",
                [_lean_rat(r) for r in regrets],
            )
        )

    lines.append("")
    for phase_idx in range(certificate.period):
        lines.append(
            f"/-- Phase {phase_idx} regrets equal best-deviation payoffs minus incumbent values. -/"
        )
        lines.append(f"theorem phase{phase_idx}_regrets_recomputed :")
        lines.append(
            f"    phase{phase_idx}Regrets = List.zipWith regret "
            f"phase{phase_idx}Values phase{phase_idx}BestDeviations := by"
        )
        lines.extend(
            _format_norm_num(
                [
                    f"phase{phase_idx}Regrets",
                    f"phase{phase_idx}Values",
                    f"phase{phase_idx}BestDeviations",
                    "regret",
                    "List.zipWith",
                ]
            )
        )
        lines.append("")

    phase_regret_names = [f"phase{phase_idx}Regrets" for phase_idx in range(certificate.period)]
    joined_regrets = " ++ ".join(phase_regret_names)
    lines.append("/-- Concatenated unilateral deviation regrets across all phases. -/")
    all_regrets_line = f"def allRegrets : List ℚ := {joined_regrets}"
    if len(all_regrets_line) <= _MAX_LINE_LENGTH:
        lines.append(all_regrets_line)
    else:
        lines.append("def allRegrets : List ℚ :=")
        for idx, name in enumerate(phase_regret_names):
            prefix = "  " if idx == 0 else "  ++ "
            lines.append(f"{prefix}{name}")
    lines.append("")

    norm_args = ["allRegrets", *phase_regret_names, "maximumRegret"]
    lines.append("/-- Every player regret in every phase is bounded by `maximumRegret`. -/")
    lines.append("theorem certificate_regret_bound :")
    lines.append("    ∀ regretValue ∈ allRegrets, regretValue ≤ maximumRegret := by")
    lines.extend(_format_norm_num(norm_args))
    lines.append("")

    lines.append("/-- The reported `maximumRegret` is attained in `allRegrets`. -/")
    lines.append("theorem maximum_regret_attained : maximumRegret ∈ allRegrets := by")
    lines.extend(_format_norm_num(norm_args))
    lines.append("")

    lines.append(f"end {namespace}")
    lines.append("")

    return "\n".join(lines)


def export_farkas_lean(cert: FarkasCertificate) -> str:
    """Produce a closed Lean theorem over rational variables and the original rows."""
    valid, why = cert.verify()
    if not valid:
        raise ValueError(why)
    columns = len(cert.matrix[0])
    variables = " ".join(f"x{i}" for i in range(columns))
    lines = ["import Mathlib.Tactic.Linarith", "", f"theorem farkas_infeasible ({variables} : ℚ)"]
    used = []
    for i, (row, b, w) in enumerate(zip(cert.matrix, cert.bounds, cert.multipliers, strict=True)):
        terms = " + ".join(f"({_lean_rat(a)}) * x{j}" for j, a in enumerate(row))
        lines.append(f"    (h{i} : {terms} ≤ ({_lean_rat(b)}))")
        if w > 0:
            used.append(f"h{i}")
    lines.extend(["    : False := by", "  linarith only [" + ", ".join(used) + "]"])
    return "\n".join(lines) + "\n"
