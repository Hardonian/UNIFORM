/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991
public import Uniform.MathEconLib991PeriodTwo
public import Uniform.Frontier.Cardozo.AbsorbingModel
public import Uniform.Frontier.Cardozo.ExitDecomposition
public import Uniform.Frontier.Cardozo.TwoAndThreePlayer
public import Uniform.Frontier.Cardozo.GeneralNPlayer

/-!
# UNPROVED FRONTIER MODULE: Finite n-Player Absorbing Uniform Equilibrium (arXiv:2612.27766v1)

**STATUS: UNPROVED (PARTIALLY FORMALIZED FRONTIER ATTACK — 2 MINIMAL OPEN LEMMAS).**

This module wires the Cardozo (Dec 16, 2026, `arXiv:2612.27766v1`) direct proof of existence of a
uniform equilibrium payoff in every finite `n`-player absorbing stochastic game, phrased directly
in UNIFORM's `Uniform.MathEconLib991.Game` interface.

## Modular Proof Architecture (`Uniform/Frontier/Cardozo/`)

All four supporting modules compile with **ZERO `sorry`** and standard axioms only
(`{propext, Classical.choice, Quot.sound}`):

1. `Uniform.Frontier.Cardozo.AbsorbingModel` — Exact alignment of `IsAbsorbingState`,
   `IsAbsorbingGame`, `quittingGame_isAbsorbingGame`, live/absorbing payoff & hazard calculus,
   solo-deviation scores, and `IsProtectedSafe` / `ProtectsPlayer`.
2. `Uniform.Frontier.Cardozo.ExitDecomposition` — Stage/discounted/average payoff decompositions
   into non-absorbing continuation vs absorbing terminal rewards, Abel/Cesàro transfer bounds, and
   `isUniformEquilibriumPayoff_extend_iff`.
3. `Uniform.Frontier.Cardozo.TwoAndThreePlayer` — Unconditional 0-`sorry` proofs for subsingleton,
   1-player absorbing games, 2-player quitting games, and 3-player matching-quitting benchmarks
   cross-checked against UNIFORM's Solan--Vieille (2002/2003) witnesses.
4. `Uniform.Frontier.Cardozo.GeneralNPlayer` — Complete 0-`sorry` formalization of Cardozo's
   game-theoretic engine:
   * Lemma 1 punishment construction (`hasPunishment_of_hasUpperMinmax`);
   * Lemma 2 two-guarantee / mixed-profile bound (`exists_two_guarantees_of_hasLowerMinmax`);
   * Lemma 4 safe-play monitoring equilibrium (`isUniformEquilibrium_of_safe_play`);
   * Section 3.2 compactness limit (`exists_safe_play_of_safeProductProposition`,
     `exists_uniform_equilibrium_of_safeProductProposition`);
   * Section 2 Hahn--Banach + Cauchy--Schwarz deviator identification
     (`deviator_identification_bound`) and vanishing-tree-error (`μ = 0`) equilibrium
     (`exists_uniform_equilibrium_of_mu_zero`);
   * Section 6 auxiliary one-step operator (`oneStepResp_mono`, `abs_oneStepResp_sub_le`,
     `le_oneStepResp_of_hasLowerMinmax`) and top-level dichotomy assembly
     (`exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy`).

## Minimal Remaining Open Blockers (Confined Strictly to This File)

Only two analytic/topological lemmas remain open (`sorry`) here:

1. `exists_limiting_minmax` — Cardozo Lemma 1 (first paragraph): existence of the limiting
   discounted minmax vector `ℓ` satisfying `HasLimitingMinmax G s₀ ℓ`. Blocked by missing
   real semialgebraic quantifier elimination (Tarski--Seidenberg) and o-minimal 1-variable
   monotonicity in Mathlib v4.36.0.
2. `exists_safeProductProposition_of_not_vanishingTreeError` — Cardozo Sections 3--7 (`μ > 0`
   branch): from `¬ HasVanishingTreeError G s₀ ℓ`, construct a family of protected safe products
   witnessing `SafeProductProposition G s₀ ℓ`. Blocked by missing Brouwer topological degree on
   `ℝ^d`, homotopy invariance, and degree-transport machinery in Mathlib v4.36.0.

## Hard Isolation Gate

* This file is **NOT imported** by `Uniform.lean` or the default `lake build` target (`Uniform`).
* Explicit `sorry` placeholders are permitted **ONLY** in this frontier module and are strictly
  gated by `scripts/check_examples_gates.sh`.
* Nothing in `Uniform/`, `Uniform/Examples/`, or `UniformTest/` may depend on this module.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991
open Uniform.Frontier.Cardozo

namespace Uniform.Frontier.CardozoAbsorbing2026

/-- **UNPROVED OPEN BLOCKER 1 (Cardozo Dec 2026, Lemma 1 — Semialgebraic Minmax Limit):**
Every finite `n`-player absorbing game `(G, s₀)` admits a limiting minmax vector `ℓ : I → ℝ`
bounded by `G.payoffBound` and satisfying both the upper and lower discounted minmax asymptotics
(`HasLimitingMinmax G s₀ ℓ`).

**Exact Blocker (Mathlib v4.36.0):** Proving the existence of `lim_{λ → 0⁺} v_i(λ)` and the
uniform asymptotic bounds `HasUpperMinmax` / `HasLowerMinmax` requires Tarski--Seidenberg real
semialgebraic quantifier elimination (showing the discounted minmax curve `λ ↦ v_i(λ)` is
semialgebraic on `(0, 1]`) together with 1-variable o-minimal monotonicity / Puiseux asymptotics,
neither of which is currently in Mathlib v4.36.0. -/
theorem exists_limiting_minmax
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (_hAbs : IsAbsorbingGame G s₀) :
    ∃ ℓ : I → ℝ, HasLimitingMinmax G s₀ ℓ := by
  sorry

/-- **UNPROVED OPEN BLOCKER 2 (Cardozo Dec 2026, Sections 3--7 — Brouwer Degree `μ > 0` Branch):**
Given a limiting minmax vector `ℓ` (`HasLimitingMinmax G s₀ ℓ`), if the infimum public-tree
non-absorption/incentive error is strictly positive (`¬ HasVanishingTreeError G s₀ ℓ`), then the
Safe Product Proposition (`SafeProductProposition G s₀ ℓ`) holds: for all sufficiently small
`h > 0`, there exists a mixed row `x` that is protected safe at `ℓ - h / 4` and satisfies
`bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)` for every player `i`.

**Exact Blocker (Mathlib v4.36.0):** Cardozo's proof constructs regularized Nash/best-response
maps on the product of action simplices and tracks fixed-point indices via Brouwer topological
degree on `ℝ^d` (homotopy invariance, boundary nonvanishing, mountain-pass / label-count parity,
and degree transport along smooth perturbation curves). Mathlib v4.36.0 currently lacks Brouwer
topological degree on Euclidean spaces / compact manifolds with boundary. -/
theorem exists_safeProductProposition_of_not_vanishingTreeError
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (_hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (_hLim : HasLimitingMinmax G s₀ ℓ)
    (_hPos : ¬ HasVanishingTreeError G s₀ ℓ) :
    SafeProductProposition G s₀ ℓ := by
  sorry

/-- **UNPROVED FRONTIER THEOREM (arXiv:2612.27766v1):**
Every finite `n`-player absorbing stochastic game (with finite players, finite states, finite
nonempty action sets, and unique non-absorbing state `s₀`) admits a uniform equilibrium payoff
vector `v : S → I → ℝ` in UNIFORM's UG1--UG4 sense (`Game.IsUniformEquilibriumPayoff`).

**STATUS: UNPROVED.** Reduced completely (0 extra `sorry`) via
`Uniform.Frontier.Cardozo.exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy` to the two
minimal open blockers `exists_limiting_minmax` and
`exists_safeProductProposition_of_not_vanishingTreeError`. NOT imported by `Uniform.lean`. -/
theorem exists_uniform_equilibrium_absorbing_finite
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  obtain ⟨ℓ, hLim⟩ := exists_limiting_minmax G s₀ hAbs
  exact exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy
    hAbs ℓ hLim (exists_safeProductProposition_of_not_vanishingTreeError G s₀ hAbs ℓ hLim)

/-- **UNPROVED FRONTIER COROLLARY (depends on `exists_uniform_equilibrium_absorbing_finite`):**
Specialization of the arXiv:2612.27766v1 absorbing uniform-equilibrium theorem to finite `n`-player
quitting games (`QuittingGame.toStochasticGame`). -/
theorem exists_uniform_equilibrium_quitting_finite
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v :=
  exists_uniform_equilibrium_absorbing_finite Q.toStochasticGame none
    (quittingGame_isAbsorbingGame Q)

end Uniform.Frontier.CardozoAbsorbing2026
