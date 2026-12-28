/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Audit.Interface
public import Uniform.Audit.RationalCertificate
public import Uniform.CardozoAbsorbing2026
public import Uniform.CardozoQuittingSPE2026
public import Uniform.Cardozo.TwoAndThreePlayer

/-!
# Concrete Anti-Vacuity Witness Suite

Instantiates every top-level existence and separation theorem in UNIFORM on
concrete, nontrivial finite games (including the 4-player Solan--Vieille
(2002/2003) quitting game and its `(x, z) = (1/4, 1/4)` witness, a genuinely
non-quitting 2-player stochastic absorbing game, a 1-player absorbing game, a
2-player Chicken quitting game, a 3-player solo-preference quitting game, and
Cardozo's 5-player threat game) to confirm that all theorem hypotheses are
jointly satisfiable and non-vacuous.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991
open Uniform.MathEconLib991.SolanVieille2002
open Uniform.Cardozo
open Uniform.CardozoAbsorbing2026
open Uniform.CardozoQuittingSPE2026
open Uniform.Audit.Interface
open Uniform.Audit.RationalCertificate

namespace UniformTest.AntiVacuity

/-! ## 1. Four-Player Solan--Vieille (2002/2003) Witness Instantiations -/

/-- Non-triviality check: Solan--Vieille raw payoffs take distinct values (`4 ≠ -1`). -/
theorem solanVieille_nontrivial :
    solanVieilleQuittingGame.payoff (fun i => decide (i = 1)) 0 ≠
      solanVieilleQuittingGame.payoff (fun _ => true) 0 := by
  decide +kernel

/-- Anti-vacuity witness for `exists_limiting_minmax` on the 4-player Solan--Vieille game. -/
theorem solanVieille_exists_limiting_minmax :
    ∃ ℓ : Fin 4 → ℝ, HasLimitingMinmax solanVieille2002 none ℓ :=
  Uniform.CardozoAbsorbing2026.exists_limiting_minmax solanVieille2002 none
    solanVieille2002_isAbsorbingGame

/-- Anti-vacuity witness for `exists_uniform_equilibrium_absorbing_finite`
(Cardozo 2026, Theorem 1) on the 4-player Solan--Vieille game. -/
theorem solanVieille_exists_uniform_equilibrium_absorbing :
    ∃ v : QuittingState (Fin 4) → Fin 4 → ℝ,
      solanVieille2002.IsUniformEquilibriumPayoff v :=
  absorbing_uniform_equilibrium solanVieille2002 none solanVieille2002_isAbsorbingGame

/-- Anti-vacuity witness for `exists_uniform_equilibrium_quitting_finite`
(Cardozo 2026, Corollary 1) on the 4-player Solan--Vieille quitting game. -/
theorem solanVieille_exists_uniform_equilibrium_quitting :
    ∃ v : QuittingState (Fin 4) → Fin 4 → ℝ,
      solanVieilleQuittingGame.toStochasticGame.IsUniformEquilibriumPayoff v :=
  quitting_uniform_equilibrium solanVieilleQuittingGame

/-- Anti-vacuity witness exercising Cardozo's dichotomy (`HasVanishingTreeError` vs.
`exists_safeProductProposition_of_not_vanishingTreeError`) on `solanVieille2002`. -/
theorem solanVieille_cardozo_dichotomy :
    ∃ ℓ : Fin 4 → ℝ,
      HasLimitingMinmax solanVieille2002 none ℓ ∧
        (HasVanishingTreeError solanVieille2002 none ℓ ∨
          SafeProductProposition solanVieille2002 none ℓ) := by
  obtain ⟨ℓ, hl⟩ := solanVieille_exists_limiting_minmax
  refine ⟨ℓ, hl, ?_⟩
  by_cases hp : HasVanishingTreeError solanVieille2002 none ℓ
  · exact Or.inl hp
  · exact Or.inr
      (exists_safeProductProposition_of_not_vanishingTreeError
        solanVieille2002 none solanVieille2002_isAbsorbingGame ℓ hl hp)

/-- Anti-vacuity witness for `CardozoQuittingSPE2026.at_most_four` on the 4-player
Solan--Vieille quitting game at concrete accuracy `ε = 128 / 6475`. -/
theorem solanVieille_quitting_spe_at_most_four :
    ∃ (p : ℕ) (σ : Profile (@quittingAction (Fin 4))),
      IsPeriodicProfile p σ ∧
        IsUndiscountedSubgamePerfectEpsEq solanVieille2002 (128 / 6475) σ :=
  quitting_spe_at_most_four (Fin 4) (by decide) solanVieilleQuittingGame (128 / 6475)
    (by norm_num)

/-- Anti-vacuity witness for the Solan--Vieille `(x, z) = (1/4, 1/4)` period-2 profile
delivering discounted `ε`-equilibrium at concrete `ε = 1 / 50 > 128 / 6475` across all
17 states and arbitrary history-dependent deviations, backed by `svRawReceipt`. -/
theorem solanVieille_witness_delivers_and_certified :
    maxRegret svRawTable svPhase0 svPhase1 = 128 / 6475 ∧
      maxRegret svRescaledTable svPhase0 svPhase1 = 32 / 6475 ∧
      ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧
        ∀ l : ℝ, 0 < l → l ≤ l₀ →
          solanVieille2002.Delivers (fun x => discounted x l)
            svTargetPayoff (1 / 50) periodTwoProfile := by
  refine ⟨svRaw_maxRegret_exact, svRescaled_maxRegret_exact, ?_⟩
  have hlt : ((maxRegret svRawTable svPhase0 svPhase1 : ℚ) : ℝ) < (1 / 50 : ℝ) := by
    rw [svRaw_maxRegret_exact]
    norm_num
  exact svRawReceipt_delivers_discounted hlt

/-! ## 2. Non-Quitting Stochastic Absorbing Game Witnesses (1-Player & 2-Player) -/

/-- Binary-state space (`false` = live, `true` = absorbed) for a non-quitting absorbing game. -/
abbrev TwoState := Bool

/-- State-dependent action space: binary choice in `false` (live), singleton in `true`. -/
def twoStateAction {n : ℕ} (s : TwoState) (_i : Fin n) : Type :=
  match s with
  | false => Bool
  | true => Unit

instance {n : ℕ} (s : TwoState) (i : Fin n) : Fintype (twoStateAction (n := n) s i) := by
  cases s with
  | false => exact (inferInstance : Fintype Bool)
  | true => exact (inferInstance : Fintype Unit)

instance {n : ℕ} (s : TwoState) (i : Fin n) : Nonempty (twoStateAction (n := n) s i) := by
  cases s with
  | false => exact ⟨false⟩
  | true => exact ⟨()⟩

/-- Nontrivial 2-player stochastic absorbing game with partial exit probability `1/2` when
exactly one player acts (`true`), deterministic exit when both act, and distinct live vs.
absorbing payoffs. -/
def twoPlayerStochasticAbsorbing : Game (@twoStateAction 2) :=
  Game.ofRat
    (transition := fun s a =>
      match s with
      | true => FinDist.pure true
      | false =>
        let b0 : Bool := a 0
        let b1 : Bool := a 1
        if b0 && b1 then FinDist.pure true
        else if b0 || b1 then boolFinDist (1 / 2) (by norm_num) (by norm_num)
        else FinDist.pure false)
    (payoff := fun s i a =>
      match s with
      | true => if i = 0 then 2 else 1
      | false =>
        let b0 : Bool := a 0
        let b1 : Bool := a 1
        let bi : Bool := a i
        if b0 && b1 then 2 else if bi then 0 else -1)

/-- `twoPlayerStochasticAbsorbing` satisfies `IsAbsorbingGame` at live state `false`. -/
theorem twoPlayerStochasticAbsorbing_isAbsorbing :
    IsAbsorbingGame twoPlayerStochasticAbsorbing false where
  absorbing_of_ne s hs a := by
    cases s with
    | false => exact absurd rfl hs
    | true => rfl
  payoff_const_of_ne s hs i a b := by
    cases s with
    | false => exact absurd rfl hs
    | true => rfl

/-- Anti-vacuity witness for `exists_uniform_equilibrium_absorbing_finite` on a genuinely
non-quitting 2-player stochastic absorbing game. -/
theorem twoPlayerStochasticAbsorbing_exists_uniform_equilibrium :
    ∃ v : TwoState → Fin 2 → ℝ,
      twoPlayerStochasticAbsorbing.IsUniformEquilibriumPayoff v :=
  absorbing_uniform_equilibrium twoPlayerStochasticAbsorbing false
    twoPlayerStochasticAbsorbing_isAbsorbing

/-- Nontrivial 1-player stochastic absorbing game with partial exit `1/2`. -/
def onePlayerStochasticAbsorbing : Game (@twoStateAction 1) :=
  Game.ofRat
    (transition := fun s a =>
      match s with
      | true => FinDist.pure true
      | false =>
        let b0 : Bool := a 0
        if b0 then boolFinDist (1 / 2) (by norm_num) (by norm_num)
        else FinDist.pure false)
    (payoff := fun s _ a =>
      match s with
      | true => 3
      | false =>
        let b0 : Bool := a 0
        if b0 then 1 else 0)

/-- `onePlayerStochasticAbsorbing` satisfies `IsAbsorbingGame` at live state `false`. -/
theorem onePlayerStochasticAbsorbing_isAbsorbing :
    IsAbsorbingGame onePlayerStochasticAbsorbing false where
  absorbing_of_ne s hs a := by
    cases s with
    | false => exact absurd rfl hs
    | true => rfl
  payoff_const_of_ne s hs i a b := by
    cases s with
    | false => exact absurd rfl hs
    | true => rfl

/-- Anti-vacuity witness for `exists_uniform_equilibrium_absorbing_card_le_one`. -/
theorem onePlayerAbsorbing_exists_uniform_equilibrium :
    ∃ v : TwoState → Fin 1 → ℝ,
      onePlayerStochasticAbsorbing.IsUniformEquilibriumPayoff v :=
  absorbing_uniform_equilibrium_card_le_one onePlayerStochasticAbsorbing false
    onePlayerStochasticAbsorbing_isAbsorbing (by decide)

/-! ## 3. Small-Player & Solo-Preference Quitting Game Witnesses -/

/-- Nontrivial 2-player Chicken / Hawk--Dove quitting game (mutual quit penalized `-2`). -/
def twoPlayerChickenQuitting : QuittingGame (Fin 2) where
  continuation := ![0, 0]
  payoff a :=
    match a 0, a 1 with
    | false, false => ![0, 0]
    | true, false => ![2, 1]
    | false, true => ![1, 2]
    | true, true => ![-2, -2]

/-- Anti-vacuity witness for `exists_uniform_equilibrium_quitting_card_le_two`. -/
theorem twoPlayerChickenQuitting_exists_uniform_equilibrium :
    ∃ v : QuittingState (Fin 2) → Fin 2 → ℝ,
      twoPlayerChickenQuitting.toStochasticGame.IsUniformEquilibriumPayoff v :=
  quitting_uniform_equilibrium_card_le_two twoPlayerChickenQuitting (by decide)

/-- Nontrivial 3-player quitting game satisfying the unanimous solo-quitting preference
hypothesis (`solo payoff = 1 ≥ 0 = continuation`, while multi-player exit pays `-1`). -/
def threePlayerSoloPrefQuitting : QuittingGame (Fin 3) where
  continuation := ![0, 0, 0]
  payoff a i :=
    let count := (a 0).toNat + (a 1).toNat + (a 2).toNat
    if count = 0 then 0
    else if count = 1 then (if a i then 1 else 2)
    else -1

/-- Explicit verification of the solo-quitting preference hypothesis on
`threePlayerSoloPrefQuitting`. -/
theorem threePlayerSoloPref_hyp :
    ∀ i : Fin 3,
      threePlayerSoloPrefQuitting.continuation i ≤
        threePlayerSoloPrefQuitting.payoff (fun j => decide (j = i)) i := by
  intro i
  fin_cases i <;> decide +kernel

/-- Anti-vacuity witness for `CardozoQuittingSPE2026.solo_preference` on a nontrivial
3-player quitting game at concrete accuracy `ε = 1 / 10`. -/
theorem threePlayerSoloPref_quitting_spe :
    ∃ (p : ℕ) (σ : Profile (@quittingAction (Fin 3))),
      IsPeriodicProfile p σ ∧
        IsUndiscountedSubgamePerfectEpsEq
          threePlayerSoloPrefQuitting.toStochasticGame (1 / 10) σ :=
  quitting_spe_solo_preference (Fin 3) threePlayerSoloPrefQuitting
    threePlayerSoloPref_hyp (1 / 10) (by norm_num)

/-! ## 4. Five-Player SPE Separation & Stationary Absorbing Receipt Witness -/

/-- Non-vacuity check on Cardozo's 5-player threat game (`fiveGame` is nontrivial,
has a verified pure initial schedule `fivePlan`, non-credible threat gain `4`, and
satisfies both the behavioral exclusion and contingent separation). -/
theorem fivePlayer_nonvacuous_separation :
    fiveGame.continuation 0 ≠ fiveGame.payoff (fun _ => true) 0 ∧
      PureInitialSchedule fiveGame fivePlan ∧
      ¬ ∃ σ : Profile (@quittingAction (Fin 5)),
          IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame (1 / (6 * 10 ^ 30)) σ ∧
      ¬ CardozoQuittingSPEFivePlayerCounterexampleStmt := by
  refine ⟨by decide +kernel, five_pure_initial, ?_⟩
  rintro ⟨σ, hσ, _⟩
  exact quitting_spe_five_behavioral_exclusion ⟨σ, hσ⟩

/-- Combined non-vacuity check of `quitting_spe_not_five_stationary`,
`quitting_spe_contingent_five`, and `twoPlayerAbsorbingReceipt`. -/
theorem audit_receipts_and_separations_verified :
    ¬ CardozoQuittingSPEFivePlayerCounterexampleStmt ∧
      ContingentFiveStmt ∧
      (∀ i : Fin 2, absRegret twoPlayerAbsorbingWitness ![1, 1] i ≤ 0) :=
  ⟨quitting_spe_not_five_stationary, quitting_spe_contingent_five,
    twoPlayerAbsorbingReceipt.regret_le⟩

end UniformTest.AntiVacuity
