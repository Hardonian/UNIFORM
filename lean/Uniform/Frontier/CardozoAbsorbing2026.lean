/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991
public import Uniform.MathEconLib991PeriodTwo

/-!
# UNPROVED FRONTIER STUB: Finite n-Player Absorbing Uniform Equilibrium (arXiv:2612.27766v1)

**STATUS: UNPROVED (STATEMENT-ONLY FRONTIER STUB).**

This module records a typechecked Lean 4 statement stub for the open/frontier claim of
existence of a uniform equilibrium payoff in every finite `n`-player absorbing stochastic game
(arXiv:2612.27766v1), phrased directly in UNIFORM's `Uniform.MathEconLib991.Game` interface.

## Hard Isolation Gate

* This file is **NOT imported** by `Uniform.lean` or the default `lake build` target (`Uniform`).
* An explicit `sorry` placeholder is permitted **ONLY** in this frontier stub and is strictly
  gated by `scripts/check_examples_gates.sh`.
* Nothing in `Uniform/`, `Uniform/Examples/`, or `UniformTest/` may depend on this module.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991

namespace Uniform.Frontier.CardozoAbsorbing2026

/-- A state `s` of a stochastic game is absorbing if every joint action loops deterministically
back to `s` with probability `1`. -/
def IsAbsorbingState {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (s : S) : Prop :=
  ∀ a : JointAction A s, G.transition s a = FinDist.pure s

/-- A finite `n`-player stochastic game is an absorbing game (with unique non-absorbing state
`s₀`) if every state `s ≠ s₀` is absorbing and assigns action-independent stage payoffs. -/
structure IsAbsorbingGame {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (s₀ : S) : Prop where
  /-- Every state other than `s₀` self-loops deterministically under every joint action. -/
  absorbing_of_ne : ∀ s, s ≠ s₀ → IsAbsorbingState G s
  /-- Stage payoffs in every absorbing state `s ≠ s₀` are independent of the joint action. -/
  payoff_const_of_ne : ∀ s, s ≠ s₀ → ∀ (i : I) (a b : JointAction A s),
    (G.stageGame s).payoff i a = (G.stageGame s).payoff i b

/-- Every finite `QuittingGame` embedded via `QuittingGame.toStochasticGame` satisfies
`IsAbsorbingGame` with unique non-absorbing state `none`. -/
theorem quittingGame_isAbsorbingGame {I : Type} [Fintype I] [DecidableEq I]
    (Q : QuittingGame I) :
    IsAbsorbingGame Q.toStochasticGame none where
  absorbing_of_ne s hs a := by
    cases s with
    | none => exact absurd rfl hs
    | some b =>
      ext s'
      change (quittingTransition (some b) a).pmf s' = (FinDist.pure (some b)).pmf s'
      classical
      simp [quittingTransition, FinDist.pure]
  payoff_const_of_ne s hs i a b := by
    cases s with
    | none => exact absurd rfl hs
    | some c => rfl

/-- **UNPROVED FRONTIER STUB (arXiv:2612.27766v1):**
Every finite `n`-player absorbing stochastic game (with finite players, finite states, finite
nonempty action sets, and unique non-absorbing state `s₀`) admits a uniform equilibrium payoff
vector `v : S → I → ℝ` in UNIFORM's UG1--UG4 sense (`Game.IsUniformEquilibriumPayoff`).

**STATUS: UNPROVED.** Explicit `sorry` stub only; NOT imported by `Uniform.lean`. -/
theorem exists_uniform_equilibrium_absorbing_finite
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (_hAbs : IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  sorry

/-- **UNPROVED FRONTIER COROLLARY (depends on `exists_uniform_equilibrium_absorbing_finite`):**
Specialization of the arXiv:2612.27766v1 absorbing uniform-equilibrium stub to finite `n`-player
quitting games (`QuittingGame.toStochasticGame`). -/
theorem exists_uniform_equilibrium_quitting_finite
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v :=
  exists_uniform_equilibrium_absorbing_finite Q.toStochasticGame none
    (quittingGame_isAbsorbingGame Q)

end Uniform.Frontier.CardozoAbsorbing2026
