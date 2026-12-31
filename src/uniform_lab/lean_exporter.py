"""Export verified quitting-game certificates as formal Lean 4 theorem files."""

from __future__ import annotations

import re
from collections.abc import Sequence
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


def _validate_module_name(module_name: str) -> str:
    parts = module_name.split(".")
    if not parts or any(not _LEAN_IDENTIFIER.fullmatch(part) for part in parts):
        raise ValueError("module_name must be a dot-separated Lean identifier")
    if any(part == "GeneratedInstance" for part in parts):
        raise ValueError("module_name must not use generic GeneratedInstance")
    return ".".join(parts)


def _lean_rat_paren(value: Fraction) -> str:
    if value.denominator == 1:
        return f"({value.numerator} : ℚ)"
    return f"({value.numerator} / {value.denominator} : ℚ)"


def export_farkas_lean(
    certificate: FarkasCertificate,
    *,
    module_name: str = "Uniform.Generated.FarkasCert",
) -> str:
    """Export a semantic Lean 4.36.0 infeasibility proof for a verified Farkas certificate.

    Proves directly in the Lean 4 kernel that no rational vector ``x : Fin cols -> Q``
    satisfies ``A x <= b`` by combining ``lam >= 0``, ``lam^T A = 0``, and ``lam^T b < 0``.
    """
    valid, message = certificate.verify()
    if not valid:
        raise ValueError(f"Cannot export invalid Farkas certificate: {message}")

    namespace = _validate_module_name(module_name)
    rows = len(certificate.matrix)
    cols = len(certificate.matrix[0])

    lines: list[str] = [
        "/-",
        "Copyright (c) 2026 UNIFORM Contributors. All rights reserved.",
        "Released under Apache 2.0 license as described in the file LICENSE.",
        "Authors: UNIFORM Contributors",
        "-/",
        "module",
        "",
        "public import Mathlib.Algebra.BigOperators.Fin",
        "public import Mathlib.Algebra.Order.BigOperators.Group.Finset",
        "public import Mathlib.Data.Fintype.BigOperators",
        "public import Mathlib.Data.Rat.Defs",
        "import Mathlib.Tactic.FinCases",
        "import Mathlib.Tactic.Linarith",
        "import Mathlib.Tactic.NormNum",
        "import Mathlib.Tactic.Ring",
        "",
        "/-!",
        "# Semantic Lean 4 Farkas Infeasibility Certificate",
        "",
        f"System dimensions: {rows} inequalities in {cols} variables (`A x ≤ b`).",
        "Proves `¬ ∃ x : Fin cols → ℚ, ∀ i : Fin rows, (∑ j, A i j * x j) ≤ b i`",
        "directly in the Lean 4 kernel with zero custom axioms.",
        "-/",
        "",
        "@[expose] public section",
        "",
        f"namespace {namespace}",
        "",
        "/-- Number of linear inequality constraints (`rows`). -/",
        f"abbrev rows : Nat := {rows}",
        "",
        "/-- Number of decision variables (`cols`). -/",
        f"abbrev cols : Nat := {cols}",
        "",
        "/-- Exact rational constraint matrix `A`. -/",
        "def A (i : Fin rows) (j : Fin cols) : ℚ :=",
        "  match i.val, j.val with",
    ]
    for r_idx, row in enumerate(certificate.matrix):
        for c_idx, val in enumerate(row):
            lines.append(f"  | {r_idx}, {c_idx} => {_lean_rat_paren(val)}")
    lines.append("  | _, _ => 0")
    lines.append("")

    lines.append("/-- Exact rational right-hand side vector `b`. -/")
    lines.append("def b (i : Fin rows) : ℚ :=")
    lines.append("  match i.val with")
    for r_idx, val in enumerate(certificate.bounds):
        lines.append(f"  | {r_idx} => {_lean_rat_paren(val)}")
    lines.append("  | _ => 0")
    lines.append("")

    lines.append("/-- Exact non-negative Farkas multiplier vector `λ`. -/")
    lines.append("def lam (i : Fin rows) : ℚ :=")
    lines.append("  match i.val with")
    for r_idx, val in enumerate(certificate.multipliers):
        lines.append(f"  | {r_idx} => {_lean_rat_paren(val)}")
    lines.append("  | _ => 0")
    lines.append("")

    lines.extend(
        [
            "/-- Every Farkas multiplier is non-negative (`λ ≥ 0`). -/",
            "theorem lam_nonneg (i : Fin rows) : 0 ≤ lam i := by",
            "  fin_cases i <;> norm_num [lam]",
            "",
            "/-- Every column combination vanishes (`λᵀ A = 0`). -/",
            "theorem lam_transpose_A_eq_zero (j : Fin cols) :",
            "    (∑ i : Fin rows, lam i * A i j) = 0 := by",
            "  fin_cases j <;> norm_num [Fin.sum_univ_succ, lam, A]",
            "",
            "/-- The weighted right-hand side is strictly negative (`λᵀ b < 0`). -/",
            "theorem lam_dot_b_lt_zero :",
            "    (∑ i : Fin rows, lam i * b i) < 0 := by",
            "  norm_num [Fin.sum_univ_succ, lam, b]",
            "",
            "/-- Semantic infeasibility: no rational vector `x` satisfies `A x ≤ b`. -/",
            "theorem infeasible :",
            "    ¬ ∃ x : Fin cols → ℚ, ∀ i : Fin rows, (∑ j : Fin cols, A i j * x j) ≤ b i := by",
            "  rintro ⟨x, hx⟩",
            "  have h1 : (∑ i : Fin rows, lam i * (∑ j : Fin cols, A i j * x j)) ≤",
            "      ∑ i : Fin rows, lam i * b i := by",
            "    refine Finset.sum_le_sum fun i _ => ?_",
            "    exact mul_le_mul_of_nonneg_left (hx i) (lam_nonneg i)",
            "  have h2 : (∑ i : Fin rows, lam i * (∑ j : Fin cols, A i j * x j)) = 0 := by",
            "    simp_rw [Finset.mul_sum]",
            "    rw [Finset.sum_comm]",
            "    refine Finset.sum_eq_zero fun j _ => ?_",
            "    have hmul : (∑ i : Fin rows, lam i * (A i j * x j)) =",
            "        (∑ i : Fin rows, lam i * A i j) * x j := by",
            "      rw [Finset.sum_mul]",
            "      refine Finset.sum_congr rfl fun i _ => by ring",
            "    rw [hmul, lam_transpose_A_eq_zero j, zero_mul]",
            "  have h3 : (∑ i : Fin rows, lam i * b i) < 0 := lam_dot_b_lt_zero",
            "  linarith",
            "",
            f"end {namespace}",
            "",
        ]
    )
    return "\n".join(lines)


def export_sturm_lean(
    coeffs: Sequence[Fraction],
    lo: Fraction,
    hi: Fraction,
    *,
    module_name: str = "Uniform.Generated.SturmRootCert",
    cert_name: str = "rootCert",
) -> str:
    """Export a semantic Lean 4.36.0 unique-real-root theorem backed by ``SturmSoundness``.

    Verifies the Sturm isolating interval with ``tools.uniform_cert.sturm`` before emitting a
    self-contained Lean 4 module whose ``unique_real_root`` theorem proves ``exists! x in (lo, hi)``
    via ``Uniform.Cert.Sturm.SturmCert.unique_real_root``.
    """
    import sys
    from pathlib import Path

    repo_root = Path(__file__).resolve().parents[2]
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))

    from tools.uniform_cert.sturm import QPoly, certify_sturm_interval

    poly = QPoly(tuple(coeffs))
    certify_sturm_interval(poly, lo, hi)
    namespace = _validate_module_name(module_name)
    if not _LEAN_IDENTIFIER.fullmatch(cert_name):
        raise ValueError("cert_name must be a valid Lean identifier")

    coeff_items = [_lean_rat(c) for c in poly.coeffs]
    lines: list[str] = [
        "/-",
        "Copyright (c) 2026 UNIFORM Contributors. All rights reserved.",
        "Released under Apache 2.0 license as described in the file LICENSE.",
        "Authors: UNIFORM Contributors",
        "-/",
        "module",
        "",
        "public import Uniform.Cert.SturmSoundness",
        "",
        "/-!",
        "# Semantic Lean 4 Sturm Unique-Real-Root Certificate",
        "",
        f"Polynomial degree: {poly.degree}",
        f"Isolating interval: ({rational_text(lo)}, {rational_text(hi)})",
        "Backed by general-degree Sturm multiplicity soundness (`Uniform.Cert.SturmSoundness`).",
        "-/",
        "",
        "@[expose] public section",
        "",
        f"namespace {namespace}",
        "",
        "open Uniform.Phase8.SturmCert",
        "open Uniform.Cert.Sturm",
        "",
    ]
    lines.extend(
        _format_list_def(
            "Ascending-degree exact rational polynomial coefficients `[c₀, c₁, ..., c_d]`.",
            "def coeffs : List ℚ",
            coeff_items,
        )
    )
    lines.extend(
        [
            "",
            "/-- Left rational endpoint of the Sturm isolating interval. -/",
            f"def lo : ℚ := {_lean_rat(lo)}",
            "",
            "/-- Right rational endpoint of the Sturm isolating interval. -/",
            f"def hi : ℚ := {_lean_rat(hi)}",
            "",
            "/-- Kernel-decidable Sturm variation drop `= 1` and square-free certification. -/",
            "theorem sturm_verified : verifySturmInterval coeffs lo hi = true := by",
            "  decide +kernel",
            "",
            "/-- Kernel-decidable strict endpoint sign flip `p(lo) * p(hi) < 0`. -/",
            "theorem sign_flip : polyEval coeffs lo * polyEval coeffs hi < 0 := by",
            "  decide +kernel",
            "",
            "/-- Proof-carrying `SturmCert` assembled from kernel-verified checks. -/",
            f"noncomputable def {cert_name} : SturmCert :=",
            "  SturmCert.ofVerified coeffs lo hi sturm_verified sign_flip",
            "",
            "/-- Semantic unique real root theorem in `ℝ` via general-degree Sturm soundness. -/",
            "theorem unique_real_root :",
            "    ∃! x : ℝ, (lo : ℝ) < x ∧ x < (hi : ℝ) ∧",
            "      Polynomial.eval x ((ofCoeffList coeffs).map (algebraMap ℚ ℝ)) = 0 :=",
            f"  {cert_name}.unique_real_root",
            "",
            f"end {namespace}",
            "",
        ]
    )
    return "\n".join(lines)


def export_farkas_linarith(cert: FarkasCertificate) -> str:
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


def export_semantic(cert: object) -> str:
    """Bind a reviewed model and its full witness to the corresponding Lean receipt."""
    import hashlib
    import json

    digest = hashlib.sha256(
        json.dumps(cert, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    if digest == "67124cf63d663f1444ee3a9f458549accf8bf090fa53527b6b7186aa337fe1d9":
        return f"""import Uniform.Phase10.MertensNeyman1981
-- Canonical JSON SHA256 {digest}
open Uniform.MathEconLib991 Uniform.Phase10.MertensNeyman1981
namespace Uniform.Generated.TwoState
theorem delivery :
    p4TwoStateGame.Delivers (fun x => discounted x (1/2))
      (zeroSumPayoffVec fun s => if s = 0 then 1/2 else -(1/2)) 0 p4Profile :=
  p4TwoStateGame_discounted_delivers_zero (l := 1/2) (by norm_num) (by norm_num)
#print axioms delivery
end Uniform.Generated.TwoState
"""
    if digest == "3be8f388bcedd68d0c3d1936bce09bca6970622b07adb386f697fe1cc14b79c9":
        return f"""import Uniform.Phase12.BenchmarkReceipts
import Uniform.Cert.Sturm
-- Canonical JSON SHA256 {digest}
open Uniform.Cert.Sturm Uniform.Phase12.BenchmarkReceipts
namespace Uniform.Generated.Golden
theorem isolated :
    ∃! x : ℝ, (goldenPolyCert.lo : ℝ) < x ∧ x < (goldenPolyCert.hi : ℝ) ∧
      Polynomial.eval x (goldenPolyCert.poly.map (algebraMap ℚ ℝ)) = 0 :=
  goldenPolyCert_unique_real_root
theorem equilibrium :
    p5Golden3pGame.IsUniformEquilibriumPayoff golden3pTargetVal :=
  p5Golden3pGame_isUniformEquilibriumPayoff
#print axioms isolated
#print axioms equilibrium
end Uniform.Generated.Golden
"""
    if digest == "74d993ac7db1356468f555df0b9bc4a516ac7ce925163d5433cae0b367edb172":
        header = """import Uniform.Audit.Interface
open Uniform.MathEconLib991 Uniform.Phase7 Uniform.Audit.Interface
namespace Uniform.Generated.Cyclic
"""
        game = "(tableToStochasticGame cyclicThreePlayerTable)"
        target = (
            "(periodicTargetPayoff cyclicThreePlayerTable "
            "(by decide : 0 < 3) cyclicThreePlayerProfile)"
        )
        profile = "cyclicThreePlayerReceipt.profile"
        size = 2
        proof = "(phase7_cyclic_period3_delivers_explicit hε).1 T hT"
    elif digest == "c34cbf976bc5cd236f3d1d36f1be972e72bc1b21e2075751000549e3e4a93d1c":
        header = """import Uniform.Cert.QuotientField
open Uniform.MathEconLib991 Uniform.Phase7 Uniform.MathEconLib991.SolanVieille2002
open Uniform.Cert.QuotientField Uniform.Cert.Sturm
namespace Uniform.Generated.Algebraic
theorem isolated :
    ∃! z : ℝ, (svQuarticCert.lo : ℝ) < z ∧ z < (svQuarticCert.hi : ℝ) ∧
      Polynomial.eval z (svQuarticCert.poly.map (algebraMap ℚ ℝ)) = 0 :=
  svQuarticCert_unique_real_root
#print axioms isolated
"""
        game, target, profile = "solanVieille2002", "svExactTarget", "svExactProfile"
        size = 8
        proof = "svExact_delivers_average hε hT"
    else:
        raise ValueError("no reviewed semantic mapping for this witness")
    return (
        header
        + f"""-- Canonical JSON SHA256 {digest}
theorem delivery {{ε : ℝ}} (hε : 0 < ε) {{T : ℕ}}
    (hT : cesaroHorizonN {size} 0 ε ≤ T) :
    {game}.Delivers (fun x => average x T)
      {target} ε {profile} :=
  {proof}
theorem equilibrium :
    {game}.IsUniformEquilibriumPayoff
      {target} := by
  rw [← Game.hasUniformPayoffs_iff_joint]
  intro ε hε
  exact ⟨{profile}, cesaroHorizonN {size} 0 ε,
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun _ hn => delivery hε hn⟩
#print axioms delivery
#print axioms equilibrium
end {header.split("namespace ")[1].splitlines()[0]}
"""
    )
