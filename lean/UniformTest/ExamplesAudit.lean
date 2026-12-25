/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Examples.FearonPreventiveWar
public import Uniform.Examples.SchellingEscalation
public import Uniform.Examples.Blotto3Front

/-!
# Worked Examples Audit: Signature Pins, Mixed-Row Timing Pin, and `#print axioms`

This test module (NOT imported by `Uniform.lean`) audits all three worked examples in
`Uniform/Examples/`:

1. **Signature pins** locking the public theorem interfaces for:
   * `Uniform.Examples.FearonPreventiveWar`
   * `Uniform.Examples.SchellingEscalation`
   * `Uniform.Examples.Blotto3Front`
2. **Mixed-row timing pins** (completely proved): verifies that mixing with probability `p ∈ [0, 1]`
   on starting/escalating from an inactive state yields:
   * exact probability `p` of transitioning to the active state,
   * exact `0` immediate (stage `0`) expected reward, and
   * exact `p` next-stage (stage `1`) expected reward,
   catching any off-by-one reward-timing bug across both `UG2Pins.machine` and a mixed
   escalation row on `SchellingEscalation`.
3. **`#print axioms` checks** for every public theorem in `Uniform/Examples/`, parsed and enforced
   by `scripts/check_examples_gates.sh` to stay strictly within
   `{propext, Classical.choice, Quot.sound}`.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991

namespace UniformTest.ExamplesAudit

/-! ## 1. Mixed-Row Timing Pin (Off-by-One Reward Timing Guard) -/

/-- Mixed starting distribution on `Fin 2`: probability `p` on starting (`1 : Fin 2`) and
`1 - p` on staying stopped (`0 : Fin 2`). -/
def mixStartDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist (Fin 2) where
  pmf a := if a = (1 : Fin 2) then p else 1 - p
  nonneg a := by
    fin_cases a <;> simp <;> linarith
  sum_one := by
    simp [Fin.sum_univ_two]

/-- Mixed starting behavioral profile on `UG2Pins.machine`: mixes with probability `p` on action
`1` (start) when stopped (`false`), and plays the unique action `0 : Fin 1` when running (`true`). -/
def mixStartProfile (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Profile UG2Pins.MachineActions :=
  fun _ _ s =>
    match s with
    | false => mixStartDist p hp0 hp1
    | true => FinDist.pure (0 : Fin 1)

/-- **Mixed-Row Timing Pin (parametric `p ∈ [0, 1]`):**
Playing probability `p` on starting the stopped machine yields:
1. Next-state active (`true`) transition probability exactly `p`,
2. Stage `0` (current) expected reward exactly `0` (NOT `p`!),
3. Stage `1` (next) expected reward exactly `p`. -/
theorem mixed_row_timing_pin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((jointLaw (mixStartProfile p hp0 hp1) [] false).bind
        (UG2Pins.machine.transition false)).pmf true = p ∧
    UG2Pins.machine.stream false (mixStartProfile p hp0 hp1) () 0 = 0 ∧
    UG2Pins.machine.stream false (mixStartProfile p hp0 hp1) () 1 = p := by
  let e : (∀ _ : Unit, UG2Pins.MachineActions false ()) ≃ Fin 2 :=
    { toFun := fun a => a ()
      invFun := fun k _ => k
      left_inv := fun a => funext fun u => by cases u; rfl
      right_inv := fun _ => rfl }
  have hlaw_expect : ∀ f : JointAction UG2Pins.MachineActions false → ℝ,
      (jointLaw (mixStartProfile p hp0 hp1) [] false).expect f =
        (1 - p) * f (fun _ => (0 : Fin 2)) + p * f (fun _ => (1 : Fin 2)) := by
    intro f
    unfold FinDist.expect jointLaw FinDist.productD
    rw [← Equiv.sum_comp e.symm]
    rw [Fin.sum_univ_two]
    simp [e, mixStartProfile, mixStartDist]
  refine ⟨?_, ?_, ?_⟩
  · change ((jointLaw (mixStartProfile p hp0 hp1) [] false).expect
        (fun a => (UG2Pins.machine.transition false a).pmf true)) = p
    rw [hlaw_expect]
    simp [UG2Pins.machine, FinDist.pure]
  · unfold Game.stream Game.stage
    rw [hlaw_expect]
    simp [UG2Pins.machine]
  · unfold Game.stream
    rw [Game.stage_succ, hlaw_expect]
    have hrun : ∀ h' : History UG2Pins.MachineActions,
        UG2Pins.machine.stage (mixStartProfile p hp0 hp1) () 0 h' true = 1 := by
      intro h'
      unfold Game.stage
      have hconst : ∀ a : JointAction UG2Pins.MachineActions true,
          (UG2Pins.machine.stageGame true).payoff () a = 1 := fun _ => rfl
      rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
    have hstop : ∀ h' : History UG2Pins.MachineActions,
        UG2Pins.machine.stage (mixStartProfile p hp0 hp1) () 0 h' false = 0 := by
      intro h'
      unfold Game.stage
      have hconst : ∀ a : JointAction UG2Pins.MachineActions false,
          (UG2Pins.machine.stageGame false).payoff () a = 0 := fun _ => rfl
      rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
    have htr0 : UG2Pins.machine.transition false (fun _ => (0 : Fin 2)) = FinDist.pure false := rfl
    have htr1 : UG2Pins.machine.transition false (fun _ => (1 : Fin 2)) = FinDist.pure true := rfl
    rw [htr0, htr1, FinDist.expect_pure, FinDist.expect_pure, hstop, hrun]
    ring

/-- Concrete exact rational instantiation (`p = 1/3`) of `mixed_row_timing_pin`. -/
theorem mixed_row_timing_pin_one_third :
    ((jointLaw (mixStartProfile (1 / 3) (by norm_num) (by norm_num)) [] false).bind
        (UG2Pins.machine.transition false)).pmf true = 1 / 3 ∧
    UG2Pins.machine.stream false
      (mixStartProfile (1 / 3) (by norm_num) (by norm_num)) () 0 = 0 ∧
    UG2Pins.machine.stream false
      (mixStartProfile (1 / 3) (by norm_num) (by norm_num)) () 1 = 1 / 3 :=
  mixed_row_timing_pin (1 / 3) (by norm_num) (by norm_num)

/-- **Schelling Escalation Mixed-Row Timing Pin:**
In `schellingWitnessGame (1/6)` when both escalate at stage `0` against `periodTwoTest`, the
transition places probability `1/6` on `disaster` (`-3`) and `5/6` on `crisis` (`1` at odd
phase), so Defender's stage `0` reward is `0` (NOT shifted by stage-1 catastrophe/resolution) and
stage `1` expected reward is `(5/6) * 1 + (1/6) * (-3) = 1/3`. -/
theorem schelling_mixed_row_timing_pin :
    ((Uniform.Examples.SchellingEscalation.schellingWitnessGame
        (1 / 6) (by norm_num) (by norm_num)).transition .crisis
        Uniform.Examples.SchellingEscalation.bothEscalateAct).pmf .disaster = 1 / 6 ∧
    (Uniform.Examples.SchellingEscalation.schellingWitnessGame
        (1 / 6) (by norm_num) (by norm_num)).stream .crisis
        Uniform.Examples.SchellingEscalation.testProfile .defender 0 = 0 ∧
    (Uniform.Examples.SchellingEscalation.schellingWitnessGame
        (1 / 6) (by norm_num) (by norm_num)).stream .crisis
        Uniform.Examples.SchellingEscalation.testProfile .defender 1 = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Uniform.Examples.SchellingEscalation.schellingWitnessGame,
      Uniform.Examples.SchellingEscalation.schellingGame, Game.ofRat,
      Uniform.Examples.SchellingEscalation.schellingTransition,
      Uniform.Examples.SchellingEscalation.bothEscalateAct,
      Uniform.Examples.SchellingEscalation.crisisRiskDist]
  · exact Uniform.Examples.SchellingEscalation.testProfile_stream_crisis
      (1 / 6) 3 (by norm_num) (by norm_num) .defender 0
  · unfold Uniform.Examples.SchellingEscalation.schellingWitnessGame
    rw [Uniform.Examples.SchellingEscalation.testProfile_stream_crisis
      (1 / 6) 3 (by norm_num) (by norm_num) .defender 1]
    norm_num

/-! ## 2. Signature Pins for `Uniform/Examples/` -/

section SignaturePins

/-- Fearon (1995) general impossibility signature pin. -/
example (P : Uniform.Examples.FearonPreventiveWar.Params) {m : ℕ} (offers : Fin m → ℚ)
    (hoffers : ∀ k, 0 ≤ offers k ∧ offers k ≤ 1)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hCommit : l + (1 - l) * ((P.p1 : ℝ) + (P.c1 : ℝ)) < (P.p0 : ℝ) - (P.c0 : ℝ))
    (σ : Profile (Uniform.Examples.FearonPreventiveWar.Action m))
    (hSPE : Uniform.Examples.FearonPreventiveWar.IsSPE
      (Uniform.Examples.FearonPreventiveWar.fearonGame P offers) l σ) :
    ¬ Uniform.Examples.FearonPreventiveWar.IsPeacefulAtZero σ :=
  Uniform.Examples.FearonPreventiveWar.no_peaceful_SPE P offers hoffers hl0 hl1 hCommit σ hSPE

/-- Fearon (1995) exact rational witness (`l = 1/5`, `p0 = 4/5`, `p1 = 1/5`) signature pin. -/
example :
    ∀ σ : Profile (Uniform.Examples.FearonPreventiveWar.Action 3),
      Uniform.Examples.FearonPreventiveWar.IsSPE
        Uniform.Examples.FearonPreventiveWar.witnessGame (1 / 5) σ →
      ¬ Uniform.Examples.FearonPreventiveWar.IsPeacefulAtZero σ :=
  Uniform.Examples.FearonPreventiveWar.witness_fearon_paradox.2.2.2.2

/-- Schelling (1960) exact deterrence threshold (`q ≥ 1/9`) signature pin. -/
example (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Uniform.Examples.SchellingEscalation.IsDiscountedNash
        (Uniform.Examples.SchellingEscalation.schellingWitnessGame q hq0 hq1)
        (1 / 4) .crisis Uniform.Examples.SchellingEscalation.escalationProfile ↔
      (1 / 9 : ℚ) ≤ q :=
  Uniform.Examples.SchellingEscalation.witness_deterrence_threshold_iff q hq0 hq1

/-- Schelling (1960) defender credibility upper threshold (`q ≤ 1/4`) signature pin. -/
example (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ discounted ((Uniform.Examples.SchellingEscalation.schellingWitnessGame q hq0 hq1).stream
        .crisis Uniform.Examples.SchellingEscalation.testProfile .defender) (1 / 4) ↔
      q ≤ (1 / 4 : ℚ) :=
  Uniform.Examples.SchellingEscalation.witness_defender_credible_against_test_iff q hq0 hq1

/-- Blotto 3-front no-pure-Nash signature pin. -/
example (a : Uniform.Examples.Blotto3Front.Player → Uniform.Examples.Blotto3Front.Allocation) :
    ¬ Uniform.Examples.Blotto3Front.blottoPureGame.nashProblem.IsEquilibriumWith
      (fun _ x y => x ≤ y) a :=
  Uniform.Examples.Blotto3Front.no_pure_nash_equilibrium a

/-- Blotto 3-front mixed Nash signature pin. -/
example :
    Uniform.Examples.Blotto3Front.blottoMixedGame.nashProblem.IsEquilibriumWith
      (fun _ x y => x ≤ y) Uniform.Examples.Blotto3Front.blottoEqProfile :=
  Uniform.Examples.Blotto3Front.blottoMixedGame_isNash

/-- Blotto 3-front repeated uniform equilibrium signature pin. -/
example :
    Uniform.Examples.Blotto3Front.blottoRepeatedGame.IsUniformEquilibriumPayoff (fun _ _ => 0) :=
  Uniform.Examples.Blotto3Front.blottoRepeatedGame_isUniformEquilibriumPayoff

end SignaturePins

end UniformTest.ExamplesAudit

/-! ## 3. `#print axioms` Audit for Every Theorem in `Uniform/Examples/` and `ExamplesAudit` -/

-- FearonPreventiveWar theorems
#print axioms Uniform.Examples.FearonPreventiveWar.isSPE_iff_update
#print axioms Uniform.Examples.FearonPreventiveWar.peacefulProfile_phase_invariant
#print axioms Uniform.Examples.FearonPreventiveWar.stage_war0
#print axioms Uniform.Examples.FearonPreventiveWar.stage_war1
#print axioms Uniform.Examples.FearonPreventiveWar.subgamePayoff_sum_le_one
#print axioms Uniform.Examples.FearonPreventiveWar.subgamePayoff_eq_one_step
#print axioms Uniform.Examples.FearonPreventiveWar.subgamePayoff_attackDecliner_peace0
#print axioms Uniform.Examples.FearonPreventiveWar.subgamePayoff_attackRiser_peace1
#print axioms Uniform.Examples.FearonPreventiveWar.decliner_peace1_ceiling_of_SPE
#print axioms Uniform.Examples.FearonPreventiveWar.no_peaceful_SPE
#print axioms Uniform.Examples.FearonPreventiveWar.witness_warPayoff_exact
#print axioms Uniform.Examples.FearonPreventiveWar.witness_peace_pareto_dominates_war
#print axioms Uniform.Examples.FearonPreventiveWar.witness_threshold_iff
#print axioms Uniform.Examples.FearonPreventiveWar.witness_no_peaceful_SPE_of_lt_four_sevenths
#print axioms Uniform.Examples.FearonPreventiveWar.witness_fearon_paradox

-- SchellingEscalation theorems
#print axioms Uniform.Examples.SchellingEscalation.isDiscountedNash_iff_update
#print axioms Uniform.Examples.SchellingEscalation.periodTwoTest_phase_invariant
#print axioms Uniform.Examples.SchellingEscalation.escalationProfile_stream_crisis
#print axioms Uniform.Examples.SchellingEscalation.escalationProfile_discounted_crisis
#print axioms Uniform.Examples.SchellingEscalation.bellmanTable_defender_superharmonic
#print axioms Uniform.Examples.SchellingEscalation.bellmanTable_challenger_superharmonic
#print axioms Uniform.Examples.SchellingEscalation.testProfile_stream_crisis
#print axioms Uniform.Examples.SchellingEscalation.testProfile_discounted_crisis
#print axioms Uniform.Examples.SchellingEscalation.escalation_equilibrium_iff
#print axioms Uniform.Examples.SchellingEscalation.witness_deterrence_threshold_iff
#print axioms Uniform.Examples.SchellingEscalation.witness_defender_credible_against_test_iff
#print axioms Uniform.Examples.SchellingEscalation.witness_schelling_credibility_window

-- Blotto3Front theorems
#print axioms Uniform.Examples.Blotto3Front.blottoPayoff_antisymm
#print axioms Uniform.Examples.Blotto3Front.majorityPayoff_antisymm
#print axioms Uniform.Examples.Blotto3Front.counterAlloc_beats
#print axioms Uniform.Examples.Blotto3Front.no_pure_nash_equilibrium
#print axioms Uniform.Examples.Blotto3Front.expect_blottoEqDist
#print axioms Uniform.Examples.Blotto3Front.blottoPayoff_against_eq_le_zero
#print axioms Uniform.Examples.Blotto3Front.majorityPayoff_against_eq_le_zero
#print axioms Uniform.Examples.Blotto3Front.support_payoff_against_eq_zero
#print axioms Uniform.Examples.Blotto3Front.blottoMixedGame_eq_value
#print axioms Uniform.Examples.Blotto3Front.blottoMixedGame_update_le_zero
#print axioms Uniform.Examples.Blotto3Front.blottoMixedGame_isNash
#print axioms Uniform.Examples.Blotto3Front.blottoRepeatedProfile_phase_invariant
#print axioms Uniform.Examples.Blotto3Front.blottoRepeatedGame_delivers_average
#print axioms Uniform.Examples.Blotto3Front.blottoRepeatedGame_isUniformEquilibriumPayoff

-- Mixed-row timing pin theorems
#print axioms UniformTest.ExamplesAudit.mixed_row_timing_pin
#print axioms UniformTest.ExamplesAudit.mixed_row_timing_pin_one_third
#print axioms UniformTest.ExamplesAudit.schelling_mixed_row_timing_pin
