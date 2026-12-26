/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.CardozoAbsorbing2026
public import Uniform.Examples.AllianceDeterrence
public import Uniform.Examples.Blotto3Front
public import Uniform.Examples.BlottoAsymmetric
public import Uniform.Examples.FearonPreventiveWar
public import Uniform.Examples.RubinsteinSanctions
public import Uniform.Examples.SchellingEscalation
public import Uniform.Examples.TariffWarMonitoring

/-!
# Worked Examples Audit: Signature Pins, Mixed-Row Timing Pins, and `#print axioms`

This test module (NOT imported by `Uniform.lean`) audits all seven worked examples in
`Uniform/Examples/`:

1. **Signature pins** locking the public theorem interfaces for:
   * `Uniform.Examples.FearonPreventiveWar`
   * `Uniform.Examples.SchellingEscalation`
   * `Uniform.Examples.Blotto3Front`
   * `Uniform.Examples.RubinsteinSanctions`
   * `Uniform.Examples.AllianceDeterrence`
   * `Uniform.Examples.TariffWarMonitoring`
   * `Uniform.Examples.BlottoAsymmetric`
2. **Mixed-row timing pins** (completely proved): verifies that mixing with probability
   `p ∈ [0, 1]` on starting/escalating/invading from an inactive state yields:
   * exact probability `p` of transitioning to the active state,
   * exact `0` immediate (stage `0`) expected reward, and
   * exact `p` next-stage (stage `1`) expected reward,
   catching off-by-one reward-timing bugs across:
   * 1-player `UG2Pins.machine` (`mixed_row_timing_pin`),
   * 2-player `SchellingEscalation` (`schelling_mixed_row_timing_pin`), and
   * 3-player `AllianceDeterrence` (`alliance_mixed_row_timing_pin`).
3. **`#print axioms` checks** for the Cardozo results and every public theorem in `Uniform/Examples/`,
   parsed and enforced by `scripts/check_examples_gates.sh` to stay strictly within
   `{propext, Classical.choice, Quot.sound}`.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991

namespace UniformTest.ExamplesAudit

/-! ## 1. Mixed-Row Timing Pins (Off-by-One Reward Timing Guards) -/

/-- Mixed starting distribution on `Fin 2`: probability `p` on starting (`1 : Fin 2`) and
`1 - p` on staying stopped (`0 : Fin 2`). -/
def mixStartDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist (Fin 2) where
  pmf a := if a = (1 : Fin 2) then p else 1 - p
  nonneg a := by
    fin_cases a <;> simp <;> linarith
  sum_one := by
    simp [Fin.sum_univ_two]

/-- Mixed starting behavioral profile on `UG2Pins.machine`: mixes with probability `p` on action
`1` (start) when stopped (`false`), and plays the unique action `0 : Fin 1` when running. -/
def mixStartProfile (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Profile UG2Pins.MachineActions :=
  fun _ _ s =>
    match s with
    | false => mixStartDist p hp0 hp1
    | true => FinDist.pure (0 : Fin 1)

/-- **1-Player Mixed-Row Timing Pin (parametric `p ∈ [0, 1]`):**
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

/-- **2-Player Schelling Escalation Mixed-Row Timing Pin:**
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

/-- 3-player mixed-invasion profile on `AllianceDeterrence`: `challenger` mixes with probability
`p` on invading (`true`) at `peace`, while `target` yields (`false`) and `ally` abandons (`false`)
at `attack`. -/
def mixInvadeProfile (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Profile Uniform.Examples.AllianceDeterrence.Action
  | .challenger => fun _ s =>
      match s with
      | .peace => boolFinDist p hp0 hp1
      | .attack => FinDist.pure ()
      | .defended => FinDist.pure ()
      | .conquered => FinDist.pure ()
  | .target => fun _ s =>
      match s with
      | .peace => FinDist.pure ()
      | .attack => FinDist.pure false
      | .defended => FinDist.pure ()
      | .conquered => FinDist.pure ()
  | .ally => fun _ s =>
      match s with
      | .peace => FinDist.pure ()
      | .attack => FinDist.pure false
      | .defended => FinDist.pure ()
      | .conquered => FinDist.pure ()

/-- **3-Player AllianceDeterrence Mixed-Row Timing Pin (parametric `p ∈ [0, 1]`):**
In the 3-player game `allianceWitnessGame (1/4)` starting at `peace`, mixing with probability `p`
on invading (`true`) against `(Yield, Abandon)` produces:
1. Next-state `attack` transition probability exactly `p`,
2. Challenger's stage `0` (current) expected reward exactly `0` (NOT `p`!),
3. Challenger's stage `1` (next) expected reward exactly `p`. -/
theorem alliance_mixed_row_timing_pin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((jointLaw (mixInvadeProfile p hp0 hp1) [] .peace).bind
        ((Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).transition
          .peace)).pmf .attack = p ∧
    (Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).stream .peace
        (mixInvadeProfile p hp0 hp1) .challenger 0 = 0 ∧
    (Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).stream .peace
        (mixInvadeProfile p hp0 hp1) .challenger 1 = p := by
  let actOf : Bool → JointAction Uniform.Examples.AllianceDeterrence.Action .peace :=
    fun b j => match j with | .challenger => b | .target => () | .ally => ()
  let e : JointAction Uniform.Examples.AllianceDeterrence.Action .peace ≃ Bool :=
    { toFun := fun a => a .challenger
      invFun := actOf
      left_inv := fun a => funext fun j => by cases j <;> rfl
      right_inv := fun _ => rfl }
  have hlaw_expect : ∀ f : JointAction Uniform.Examples.AllianceDeterrence.Action .peace → ℝ,
      (jointLaw (mixInvadeProfile p hp0 hp1) [] .peace).expect f =
        (1 - p) * f (actOf false) + p * f (actOf true) := by
    intro f
    unfold FinDist.expect jointLaw FinDist.productD
    dsimp only
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_bool]
    have he : ∀ b : Bool, e.symm b = actOf b := fun _ => rfl
    have hprod : ∀ b : Bool,
        (∏ j : Uniform.Examples.AllianceDeterrence.Player,
          (mixInvadeProfile p hp0 hp1 j [] .peace).pmf (e.symm b j)) =
        (if b then p else 1 - p) := by
      intro b
      rw [he]
      change (∏ j ∈ ({.challenger, .target, .ally} :
        Finset Uniform.Examples.AllianceDeterrence.Player), _) = _
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      have hC : (mixInvadeProfile p hp0 hp1 .challenger [] .peace).pmf (actOf b .challenger) =
          if b then p else 1 - p := rfl
      have hT : (mixInvadeProfile p hp0 hp1 .target [] .peace).pmf (actOf b .target) = 1 := by
        change (FinDist.pure (actOf b .target)).pmf (actOf b .target) = 1
        unfold FinDist.pure
        dsimp only
        exact ite_eq_left rfl
      have hA : (mixInvadeProfile p hp0 hp1 .ally [] .peace).pmf (actOf b .ally) = 1 := by
        change (FinDist.pure (actOf b .ally)).pmf (actOf b .ally) = 1
        unfold FinDist.pure
        dsimp only
        exact ite_eq_left rfl
      rw [hC, hT, hA, mul_one, mul_one]
    rw [hprod true, hprod false, he true, he false]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change ((jointLaw (mixInvadeProfile p hp0 hp1) [] .peace).expect
        (fun a => ((Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).transition
          .peace a).pmf .attack)) = p
    rw [hlaw_expect]
    simp [Uniform.Examples.AllianceDeterrence.allianceWitnessGame,
      Uniform.Examples.AllianceDeterrence.allianceGame, Game.ofRat,
      Uniform.Examples.AllianceDeterrence.allianceTransition, actOf, FinDist.pure]
  · unfold Game.stream Game.stage
    rw [hlaw_expect]
    simp [Uniform.Examples.AllianceDeterrence.allianceWitnessGame,
      Uniform.Examples.AllianceDeterrence.allianceGame, Game.ofRat,
      Uniform.Examples.AllianceDeterrence.alliancePayoff, actOf]
  · unfold Game.stream
    rw [Game.stage_succ, hlaw_expect]
    have htr0 : (Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).transition
        .peace (actOf false) = FinDist.pure .peace := rfl
    have htr1 : (Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).transition
        .peace (actOf true) = FinDist.pure .attack := rfl
    have hpeace0 : ∀ h' : History Uniform.Examples.AllianceDeterrence.Action,
        (Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).stage
          (mixInvadeProfile p hp0 hp1) .challenger 0 h' .peace = 0 := by
      intro h'
      unfold Game.stage
      have hconst : ∀ a : JointAction Uniform.Examples.AllianceDeterrence.Action .peace,
          ((Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).stageGame
            .peace).payoff .challenger a = 0 := by
        intro a
        change (Uniform.Examples.AllianceDeterrence.alliancePayoff (1 / 2) (1 / 4)
          .peace .challenger a : ℝ) = 0
        unfold Uniform.Examples.AllianceDeterrence.alliancePayoff
        dsimp only
        split <;> simp
      rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
    have hattack0 : ∀ h' : History Uniform.Examples.AllianceDeterrence.Action,
        (Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).stage
          (mixInvadeProfile p hp0 hp1) .challenger 0 h' .attack = 1 := by
      intro h'
      unfold Game.stage
      have hlawA : jointLaw (mixInvadeProfile p hp0 hp1) h' .attack =
          FinDist.pure (fun j : Uniform.Examples.AllianceDeterrence.Player =>
            match j with | .challenger => () | .target => false | .ally => false) := by
        have hprod : jointLaw (mixInvadeProfile p hp0 hp1) h' .attack =
            FinDist.productD (fun j : Uniform.Examples.AllianceDeterrence.Player =>
              FinDist.pure (match j with
                | .challenger => () | .target => false | .ally => false)) := by
          unfold jointLaw
          congr 1
          funext j
          cases j <;> rfl
        rw [hprod, FinDist.productD_pure]
      rw [hlawA, FinDist.expect_pure]
      simp [Uniform.Examples.AllianceDeterrence.allianceWitnessGame,
        Uniform.Examples.AllianceDeterrence.allianceGame, Game.ofRat,
        Uniform.Examples.AllianceDeterrence.alliancePayoff,
        Uniform.Examples.AllianceDeterrence.terminalPayoff]
    rw [htr0, htr1, FinDist.expect_pure, FinDist.expect_pure, hpeace0, hattack0]
    ring

/-- Concrete exact rational instantiation (`p = 1/3`) of `alliance_mixed_row_timing_pin`. -/
theorem alliance_mixed_row_timing_pin_one_third :
    ((jointLaw (mixInvadeProfile (1 / 3) (by norm_num) (by norm_num)) [] .peace).bind
        ((Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).transition
          .peace)).pmf .attack = 1 / 3 ∧
    (Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).stream .peace
        (mixInvadeProfile (1 / 3) (by norm_num) (by norm_num)) .challenger 0 = 0 ∧
    (Uniform.Examples.AllianceDeterrence.allianceWitnessGame (1 / 4)).stream .peace
        (mixInvadeProfile (1 / 3) (by norm_num) (by norm_num)) .challenger 1 = 1 / 3 :=
  alliance_mixed_row_timing_pin (1 / 3) (by norm_num) (by norm_num)

/-! ## 2. Signature Pins for All Seven Modules in `Uniform/Examples/` -/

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

/-- Rubinstein (1982) sanctions outside-option binding threshold (`wB > 2/5`) signature pin. -/
example (wB : ℚ) :
    Uniform.Examples.RubinsteinSanctions.rubinsteinShareA (betaOfLambda (1 / 3 : ℝ)) (wB : ℝ) <
        1 / (1 + betaOfLambda (1 / 3 : ℝ)) ↔
      (2 / 5 : ℚ) < wB :=
  Uniform.Examples.RubinsteinSanctions.witness_binding_threshold_iff wB

/-- Rubinstein (1982) non-binding and binding Nash equilibrium signature pin. -/
example :
    Uniform.Examples.RubinsteinSanctions.IsDiscountedNash
        (Uniform.Examples.RubinsteinSanctions.witnessGame (1 / 3))
        (1 / 3) .turnA Uniform.Examples.RubinsteinSanctions.nonBindingProfile ∧
      Uniform.Examples.RubinsteinSanctions.IsDiscountedNash
        (Uniform.Examples.RubinsteinSanctions.witnessGame (1 / 2))
        (1 / 3) .turnA Uniform.Examples.RubinsteinSanctions.bindingProfile :=
  ⟨Uniform.Examples.RubinsteinSanctions.witness_nonBinding_isNash.2.2,
    Uniform.Examples.RubinsteinSanctions.witness_binding_isNash.2.2⟩

/-- AllianceDeterrence 3-player NATO credibility threshold (`1/2 ≤ R`) signature pin. -/
example (R : ℚ) :
    Uniform.Examples.AllianceDeterrence.IsSPE
        (Uniform.Examples.AllianceDeterrence.allianceWitnessGame R)
        (1 / 4) Uniform.Examples.AllianceDeterrence.natoProfile ↔
      (1 / 2 : ℚ) ≤ R :=
  Uniform.Examples.AllianceDeterrence.witness_nato_threshold_iff R

/-- TariffWarMonitoring patience threshold (`l ≤ 3/5`, `β ≥ 2/5`) signature pin. -/
example {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    Uniform.Examples.TariffWarMonitoring.IsDiscountedNash
        Uniform.Examples.TariffWarMonitoring.witnessTariffGame l .coop
        Uniform.Examples.TariffWarMonitoring.grimTriggerProfile ↔
      l ≤ 3 / 5 :=
  Uniform.Examples.TariffWarMonitoring.witness_patience_threshold_iff hl0 hl1

/-- BlottoAsymmetric (`B₁ = 5` vs `B₂ = 3`) mixed Nash & uniform equilibrium signature pin. -/
example :
    Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame.nashProblem.IsEquilibriumWith
        (fun _ x y => x ≤ y) Uniform.Examples.BlottoAsymmetric.blottoAsymEqProfile ∧
      Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedGame.IsUniformEquilibriumPayoff
        (fun _ i => Uniform.Examples.BlottoAsymmetric.asymValue i) :=
  ⟨Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_isNash,
    Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedGame_isUniformEquilibriumPayoff⟩

end SignaturePins

end UniformTest.ExamplesAudit

/-! ## 3. `#print axioms` audit for the Cardozo results, worked examples and timing pins -/

#print axioms Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite
#print axioms Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite

-- FearonPreventiveWar theorems (15)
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

-- SchellingEscalation theorems (12)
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

-- Blotto3Front theorems (14)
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

-- RubinsteinSanctions theorems (10)
#print axioms Uniform.Examples.RubinsteinSanctions.isDiscountedNash_iff_update
#print axioms Uniform.Examples.RubinsteinSanctions.rubinstein_unique_spe_split
#print axioms Uniform.Examples.RubinsteinSanctions.outside_option_binds_iff
#print axioms Uniform.Examples.RubinsteinSanctions.witness_binding_threshold_iff
#print axioms Uniform.Examples.RubinsteinSanctions.stationaryBargainProfile_phase_invariant
#print axioms Uniform.Examples.RubinsteinSanctions.nonBinding_bellman_superharmonic
#print axioms Uniform.Examples.RubinsteinSanctions.binding_bellman_superharmonic
#print axioms Uniform.Examples.RubinsteinSanctions.witness_nonBinding_isNash
#print axioms Uniform.Examples.RubinsteinSanctions.witness_binding_isNash
#print axioms Uniform.Examples.RubinsteinSanctions.witness_rubinstein_sanctions

-- AllianceDeterrence theorems (11)
#print axioms Uniform.Examples.AllianceDeterrence.isSPE_iff_update
#print axioms Uniform.Examples.AllianceDeterrence.stationaryAllianceProfile_phase_invariant
#print axioms Uniform.Examples.AllianceDeterrence.natoProfile_subgamePayoff
#print axioms Uniform.Examples.AllianceDeterrence.ally_abandon_subgamePayoff
#print axioms Uniform.Examples.AllianceDeterrence.natoValue_bellman_superharmonic
#print axioms Uniform.Examples.AllianceDeterrence.nato_credible_iff
#print axioms Uniform.Examples.AllianceDeterrence.collapseProfile_subgamePayoff
#print axioms Uniform.Examples.AllianceDeterrence.collapseValue_bellman_superharmonic
#print axioms Uniform.Examples.AllianceDeterrence.cheapTalkCollapseProfile_isSPE
#print axioms Uniform.Examples.AllianceDeterrence.witness_nato_threshold_iff
#print axioms Uniform.Examples.AllianceDeterrence.witness_alliance_deterrence

-- TariffWarMonitoring theorems (9)
#print axioms Uniform.Examples.TariffWarMonitoring.isDiscountedNash_iff_update
#print axioms Uniform.Examples.TariffWarMonitoring.grimTriggerProfile_phase_invariant
#print axioms Uniform.Examples.TariffWarMonitoring.grimTrigger_discounted_coop
#print axioms Uniform.Examples.TariffWarMonitoring.oneShotDefect_discounted_coop
#print axioms Uniform.Examples.TariffWarMonitoring.coopBellmanTable_superharmonic
#print axioms Uniform.Examples.TariffWarMonitoring.grimTrigger_equilibrium_iff
#print axioms Uniform.Examples.TariffWarMonitoring.witness_patience_threshold_iff
#print axioms Uniform.Examples.TariffWarMonitoring.witness_beta_threshold_iff
#print axioms Uniform.Examples.TariffWarMonitoring.witness_tariff_monitoring

-- BlottoAsymmetric theorems (11)
#print axioms Uniform.Examples.BlottoAsymmetric.expect_strongEqDist
#print axioms Uniform.Examples.BlottoAsymmetric.expect_weakEqDist
#print axioms Uniform.Examples.BlottoAsymmetric.weak_cap_le_seven_sixths
#print axioms Uniform.Examples.BlottoAsymmetric.strong_guarantee_ge_seven_sixths
#print axioms Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_update_le_value
#print axioms Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_eq_value
#print axioms Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_isNash
#print axioms Uniform.Examples.BlottoAsymmetric.no_pure_nash_equilibrium
#print axioms Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedProfile_phase_invariant
#print axioms Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedGame_delivers_average
#print axioms Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedGame_isUniformEquilibriumPayoff

-- Mixed-row timing pin theorems (5)
#print axioms UniformTest.ExamplesAudit.mixed_row_timing_pin
#print axioms UniformTest.ExamplesAudit.mixed_row_timing_pin_one_third
#print axioms UniformTest.ExamplesAudit.schelling_mixed_row_timing_pin
#print axioms UniformTest.ExamplesAudit.alliance_mixed_row_timing_pin
#print axioms UniformTest.ExamplesAudit.alliance_mixed_row_timing_pin_one_third
