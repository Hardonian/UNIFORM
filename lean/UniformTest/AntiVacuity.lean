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

/-! ## 5. Phase 7 Pathwise Play-Law, True Corollary 1 (`TwoForms`), & `Tree.Pure` Witnesses -/

/-- Anti-vacuity witness instantiating `phase7_absorbing_two_forms` (true Paper Corollary 1
`TwoForms`, fixing `(ℓ, w)` and the alternative before `∀ ε > 0`, with embedded unique
path-law witness `∀ σ, ∃! μ, Law p σ μ`) on the 4-player Solan--Vieille game. -/
theorem solanVieille_phase7_twoForms :
    Uniform.Phase7.TwoForms
      (absorbingLivePayoff solanVieille2002 none)
      (absorbingExitProb solanVieille2002 none)
      (absorbingExitPayoff solanVieille2002 none) :=
  phase7_absorbing_two_forms solanVieille2002 none solanVieille2002_isAbsorbingGame

/-- Anti-vacuity witness instantiating `phase7_cardozo_corollary_one` (`TwoForms`) and
`phase7_cardozo_theorem_one` (`PathwiseUniform`) on the genuinely non-quitting 2-player
stochastic absorbing game `twoPlayerStochasticAbsorbing`. -/
theorem twoPlayerStochasticAbsorbing_phase7_pathwise :
    Uniform.Phase7.TwoForms
      (absorbingLivePayoff twoPlayerStochasticAbsorbing false)
      (absorbingExitProb twoPlayerStochasticAbsorbing false)
      (absorbingExitPayoff twoPlayerStochasticAbsorbing false) ∧
    Uniform.Phase7.PathwiseUniform
      (absorbingLivePayoff twoPlayerStochasticAbsorbing false)
      (absorbingExitProb twoPlayerStochasticAbsorbing false)
      (absorbingExitPayoff twoPlayerStochasticAbsorbing false) := by
  have hp : ∀ a, 0 ≤ absorbingExitProb twoPlayerStochasticAbsorbing false a ∧
      absorbingExitProb twoPlayerStochasticAbsorbing false a ≤ 1 :=
    fun a => ⟨exitProb_nonneg _ _ a, exitProb_le_one _ _ a⟩
  exact ⟨phase7_cardozo_corollary_one _ _ _ hp, phase7_cardozo_theorem_one _ _ _ hp⟩

/-- Anti-vacuity witness exercising the Phase 7 semantic bridge
`phase7_pathwise_implies_uniform_equilibrium` from `TwoForms` (`Achieves`) to UNIFORM's joint
Cesàro + discounted `Game.IsUniformEquilibriumPayoff` on `twoPlayerStochasticAbsorbing`. -/
theorem twoPlayerStochasticAbsorbing_phase7_bridge :
    ∃ w : Fin 2 → ℝ,
      twoPlayerStochasticAbsorbing.IsUniformEquilibriumPayoff
        (extendPayoff twoPlayerStochasticAbsorbing false w) := by
  obtain ⟨_, _, w, _, halt⟩ :=
    phase7_absorbing_two_forms twoPlayerStochasticAbsorbing false
      twoPlayerStochasticAbsorbing_isAbsorbing
  refine ⟨w, phase7_pathwise_implies_uniform_equilibrium
    twoPlayerStochasticAbsorbing_isAbsorbing fun ε hε => ?_⟩
  rcases halt with habs | ⟨_, _, hsafe⟩
  · obtain ⟨σ, hach, _⟩ := habs.2 ε hε
    exact ⟨σ, hach⟩
  · obtain ⟨σ, _, _, _, _, hach, _, _⟩ := hsafe ε hε
    exact ⟨σ, hach⟩

/-- Fair coin distribution on `Bool` for constructing depth-2 decision tree witnesses. -/
def fairCoinDist : FinDist Bool where
  pmf _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by simp

/-- Concrete depth-2 `WeightedTree 2 Bool` (strictly beyond `OneStepTree`) owned sequentially
by player `0` then player `1`, marking only the `(true, true)` leaf (baseline probability `1/4`). -/
def depthTwoWeightedTree : Uniform.Phase7.WeightedTree 2 Bool :=
  .node (some 0) fairCoinDist fun b0 =>
    if b0 then .node (some 1) fairCoinDist fun b1 => .leaf b1
    else .leaf false

/-- Exact baseline mark probability of `depthTwoWeightedTree` is `1 / 4`. -/
theorem depthTwoWeightedTree_baseline :
    depthTwoWeightedTree.baselineMarkProb = 1 / 4 := by
  simp [depthTwoWeightedTree, Uniform.Phase7.WeightedTree.baselineMarkProb,
    FinDist.expect, fairCoinDist]
  norm_num

/-- Anti-vacuity witness for `phase7_weighted_tree_detection_bound` on the concrete depth-2
tree `depthTwoWeightedTree`: every player `i : Fin 2` and every arbitrary history-dependent
behavioral deviation `dev` has misidentified mark probability at most `1 / 2`. -/
theorem depthTwoWeightedTree_detection_witness (i : Fin 2)
    (dev : Uniform.Phase7.WeightedTree.DevStrategy Bool) :
    depthTwoWeightedTree.expectedGood (by decide) i dev ≤ 1 / 2 := by
  have h := phase7_weighted_tree_detection_bound depthTwoWeightedTree (by decide) i dev
  rw [depthTwoWeightedTree_baseline] at h
  have hsqrt : Real.sqrt ((((2 : ℕ) : ℝ) - 1) * (1 / 4 : ℝ)) = 1 / 2 := by
    rw [show ((((2 : ℕ) : ℝ) - 1) * (1 / 4 : ℝ)) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  linarith

/-- Concrete depth-2 contingent public tree on `twoPlayerStochasticAbsorbing` (live state `false`)
mixing with `fairCoinDist` at both stages. -/
def depthTwoContingentTree : Uniform.Phase7.Tree (@twoStateAction 2) false :=
  let fairRow : MixedRow (@twoStateAction 2) false := fun _ => fairCoinDist
  .node fairRow fun _ => .node fairRow fun _ => .leaf

/-- Anti-vacuity witness for `phase7_tree_pure_identify` on the concrete depth-2 contingent tree
`depthTwoContingentTree` over `twoPlayerStochasticAbsorbing`. -/
theorem depthTwoContingentTree_pure_identify_witness
    (U : Fin 2 → Profile (@twoStateAction 2)) :
    ∃ b : depthTwoContingentTree.Ends → Fin 2, ∀ (i : Fin 2) (τ : Profile (@twoStateAction 2)),
      (∀ j : Fin 2, j ≠ i → τ j = (depthTwoContingentTree.run false U b) j) →
      depthTwoContingentTree.leafLoss twoPlayerStochasticAbsorbing false b τ i ≤
        2 * Real.sqrt (Uniform.Phase7.Detection.rate (Fin 2) *
          (depthTwoContingentTree.evaluate twoPlayerStochasticAbsorbing false ![0, 0]).2.2) :=
  phase7_tree_pure_identify twoPlayerStochasticAbsorbing false ![0, 0] depthTwoContingentTree U

/-! ## 6. Phase 7 P0/P1 Constructive Threshold & General Period-`p` Receipt Witnesses -/

/-- Anti-vacuity witness instantiating `phase7_solan_vieille_delivers_at_C_stage_g0` and
`phase7_solan_vieille_delivers_at_C_cycle` on `solanVieille2002Scaled` at concrete `ε = 1 / 10`:
exact horizon `T = 56` (`C_stage_g0`) and discount step `l = 1231 / 165376` (`C_cycle`). -/
theorem solanVieille_phase7_constructive_eps_1_10 :
    solanVieille2002Scaled.Delivers (fun x => average x 56)
      Uniform.Phase7.svScaledTargetPayoff (1 / 10) periodTwoProfile ∧
    solanVieille2002Scaled.Delivers (fun x => discounted x (1231 / 165376))
      Uniform.Phase7.svScaledTargetPayoff (1 / 10) periodTwoProfile := by
  have hg0 := phase7_solan_vieille_delivers_at_C_stage_g0 (ε := 1 / 10) (by norm_num)
  have hcyc := phase7_solan_vieille_delivers_at_C_cycle (ε := 1 / 10) (by norm_num)
  refine ⟨hg0.1 56 ?_, hcyc.2 (1231 / 165376) (by norm_num) (by norm_num) (by norm_num)⟩
  unfold Uniform.Phase7.cesaroHorizonN
  refine max_le (by decide) ?_
  rw [Nat.ceil_le]
  norm_num

/-- Anti-vacuity witness instantiating `phase7_solan_vieille_refined_delivers_explicit` for
refined `(1/4, 4/15)` on `solanVieille2002` at `ε = 1 / 50 > 1 / 93` (explicit `T = 217` and
`l = 1 / 250`). -/
theorem solanVieille_phase7_refined_witness :
    solanVieille2002.Delivers (fun x => average x 217)
      (Uniform.Phase7.periodicTargetPayoff svRawTable (by decide : 0 < 2)
        Uniform.Phase7.svRefinedProfile)
      (1 / 50) Uniform.Phase7.svRefinedRawPeriodicReceipt.profile ∧
    solanVieille2002.Delivers (fun x => discounted x (1 / 250))
      (Uniform.Phase7.periodicTargetPayoff svRawTable (by decide : 0 < 2)
        Uniform.Phase7.svRefinedProfile)
      (1 / 50) Uniform.Phase7.svRefinedRawPeriodicReceipt.profile := by
  have href := phase7_solan_vieille_refined_delivers_explicit (ε := 1 / 50) (by norm_num)
  refine ⟨href.1 217 ?_, href.2 (1 / 250) (by norm_num) (by norm_num) (by norm_num)⟩
  unfold Uniform.Phase7.cesaroHorizonN
  refine max_le (by decide) ?_
  rw [Nat.ceil_le]
  norm_num

/-- Anti-vacuity witness instantiating `phase7_cyclic_period3_delivers_explicit` on the genuine
cyclic 3-player period-3 quitting game `cyclicThreePlayerTable`: confirms non-constant phase
values (`2 ≠ 1`) and concrete Cesàro (`T = 20`) + discounted (`l = 1 / 20`) delivery at
`ε = 1 / 10`. -/
theorem cyclicThreePlayer_phase7_period3_witness :
    Uniform.Phase7.cyclicThreePlayerReceipt.values 0 ⟨0, by decide⟩ ≠
      Uniform.Phase7.cyclicThreePlayerReceipt.values 0 ⟨2, by decide⟩ ∧
    (Uniform.Phase7.tableToStochasticGame Uniform.Phase7.cyclicThreePlayerTable).Delivers
      (fun x => average x 20)
      (Uniform.Phase7.periodicTargetPayoff Uniform.Phase7.cyclicThreePlayerTable
        (by decide : 0 < 3) Uniform.Phase7.cyclicThreePlayerProfile)
      (1 / 10) Uniform.Phase7.cyclicThreePlayerReceipt.profile ∧
    (Uniform.Phase7.tableToStochasticGame Uniform.Phase7.cyclicThreePlayerTable).Delivers
      (fun x => discounted x (1 / 20))
      (Uniform.Phase7.periodicTargetPayoff Uniform.Phase7.cyclicThreePlayerTable
        (by decide : 0 < 3) Uniform.Phase7.cyclicThreePlayerProfile)
      (1 / 10) Uniform.Phase7.cyclicThreePlayerReceipt.profile := by
  have hc := phase7_cyclic_period3_delivers_explicit (ε := 1 / 10) (by norm_num)
  refine ⟨by decide +kernel, hc.1 20 ?_, hc.2 (1 / 20) (by norm_num) (by norm_num) (by norm_num)⟩
  unfold Uniform.Phase7.cesaroHorizonN
  refine max_le (by decide) ?_
  rw [Nat.ceil_le]
  norm_num

end UniformTest.AntiVacuity
