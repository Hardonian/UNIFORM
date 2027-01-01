/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.CardozoAbsorbing2026
public import Uniform.CardozoQuittingSPE2026
public import Uniform.Examples.AllianceDeterrence
public import Uniform.Examples.Blotto3Front
public import Uniform.Examples.BlottoAsymmetric
public import Uniform.Examples.FearonPreventiveWar
public import Uniform.Examples.RubinsteinSanctions
public import Uniform.Examples.SchellingEscalation
public import Uniform.Examples.TariffWarMonitoring
public import Uniform.Phase11.MertensNeymanProof
public import Uniform.Phase11.AutonomousDevice
public import Uniform.Phase12.Tactics
public import Uniform.Phase12.BenchmarkReceipts
public import Uniform.Phase12.Monitor
public import Uniform.Phase12.Punishment
public import Uniform.Phase12.Series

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
3. **`#print axioms` checks** for the Cardozo results, including the subgame-perfect
   quitting-game proofs, and every public theorem in `Uniform/Examples/`,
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

/-! ## Subgame-perfect quitting-game signatures -/

section

open Uniform.CardozoQuittingSPE2026

example (I : Type) [Fintype I] [DecidableEq I] : CardozoQuittingSPESoloQuitPreferenceStmt I :=
  solo_preference

example (I : Type) [Fintype I] [DecidableEq I] : CardozoQuittingSPEAtMostFourStmt I :=
  at_most_four

example : ¬ CardozoQuittingSPEFivePlayerCounterexampleStmt := not_five_player_stationary

example : ¬ ∃ σ,
    IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame (1 / (6 * 10 ^ 30)) σ :=
  five_behavioral

example : ContingentFiveStmt := contingent_five

end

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

-- Subgame-perfect equilibria in finite quitting games (Cardozo, arXiv:2612.27767v1)

-- Accounts
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.unit
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.joint
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.survive
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.paid
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.before
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.waited
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.wait_floor
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.bound_zero
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.covers_of_gap
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.tiny
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.low_degree
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.opponents_wait

-- Balance
#print axioms Uniform.CardozoQuittingSPE2026.Signs.balance
#print axioms Uniform.CardozoQuittingSPE2026.bary_bound
#print axioms Uniform.CardozoQuittingSPE2026.prepend_bound
#print axioms Uniform.CardozoQuittingSPE2026.prepend_gain
#print axioms Uniform.CardozoQuittingSPE2026.bary_gain

-- Barrier
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.reserve_step
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.reserve_bound
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.union_bound
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.payout
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_good
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_back
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_all
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.no_high
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.low_cut
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.zero_rate

-- Blocks
#print axioms Uniform.CardozoQuittingSPE2026.Block.append
#print axioms Uniform.CardozoQuittingSPE2026.Block.repeat_spe
#print axioms Uniform.CardozoQuittingSPE2026.small_block
#print axioms Uniform.CardozoQuittingSPE2026.prepend_twice
#print axioms Uniform.CardozoQuittingSPE2026.admissible_half
#print axioms Uniform.CardozoQuittingSPE2026.solo_block
#print axioms Uniform.CardozoQuittingSPE2026.Triple.periodic

-- Charge
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.fee_cap
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.fee_nn
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.bank_bounds
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.bill_sum
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.bill_base
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.bill_nn
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.bill_cap
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.bill_le
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.rate_cost
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.toll
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.beta
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.upper_two
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.ceiling_two

-- Circuit
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.periodic_lower
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.lower
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.atCut
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.stop
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.wait
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.budget
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.premium

-- Collision
#print axioms Uniform.CardozoQuittingSPE2026.hazard_wait_mass
#print axioms Uniform.CardozoQuittingSPE2026.hazard_forced
#print axioms Uniform.CardozoQuittingSPE2026.hazard_split
#print axioms Uniform.CardozoQuittingSPE2026.rival_le_hazard
#print axioms Uniform.CardozoQuittingSPE2026.mass_solo
#print axioms Uniform.CardozoQuittingSPE2026.expect_gap
#print axioms Uniform.CardozoQuittingSPE2026.solo_bound
#print axioms Uniform.CardozoQuittingSPE2026.forced_gap
#print axioms Uniform.CardozoQuittingSPE2026.waiting_gap
#print axioms Uniform.CardozoQuittingSPE2026.prescribed_gap

-- Columns
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.pure_columns
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.cast_columns
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.affine_wait
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.affine_mass
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.affine_coord
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.combine_columns
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.all_columns

-- Combine
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.marked_potential
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.first_quiet
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.compare_two
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.compare_three
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.compare_four
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.combine

-- Control
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.mass_nonneg
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.mass_floor
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.rival_zero
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.rival_bound
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.prob_wait
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.nonneg_delta
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.quit_wait
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.wait_error
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.predecessor
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.zero_lower
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.ordinary_lower
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.two_lower

-- Corner
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.to_start
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.wrap
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.corner

-- Cycle
#print axioms Uniform.CardozoQuittingSPE2026.cycle_live
#print axioms Uniform.CardozoQuittingSPE2026.Cycle.averages
#print axioms Uniform.CardozoQuittingSPE2026.Cycle.spe

-- Delivery
#print axioms Uniform.CardozoQuittingSPE2026.spe_of_averages
#print axioms Uniform.CardozoQuittingSPE2026.periodic_budget
#print axioms Uniform.CardozoQuittingSPE2026.update_comparison
#print axioms Uniform.CardozoQuittingSPE2026.cumulative_bounds

-- Descent
#print axioms Uniform.CardozoQuittingSPE2026.Descent.region_sub
#print axioms Uniform.CardozoQuittingSPE2026.Descent.component_data
#print axioms Uniform.CardozoQuittingSPE2026.Descent.on_boundary
#print axioms Uniform.CardozoQuittingSPE2026.Descent.root_inside
#print axioms Uniform.CardozoQuittingSPE2026.Descent.component_deg
#print axioms Uniform.CardozoQuittingSPE2026.Descent.edge
#print axioms Uniform.CardozoQuittingSPE2026.Descent.min_idle
#print axioms Uniform.CardozoQuittingSPE2026.Descent.change_region
#print axioms Uniform.CardozoQuittingSPE2026.Descent.lower
#print axioms Uniform.CardozoQuittingSPE2026.Descent.impossible

-- Equations
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.survival
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.affine
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.evaluate
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.evaluate_wait
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.evaluate_quit

-- Exclusion
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.track_wrap
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.initial_bound
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.below
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.inf_step
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.participation
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.impossible
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.no_period
#print axioms Uniform.CardozoQuittingSPE2026.five_finite
#print axioms Uniform.CardozoQuittingSPE2026.five_behavioral
#print axioms Uniform.CardozoQuittingSPE2026.contingent_five

-- Expansion
#print axioms Uniform.CardozoQuittingSPE2026.gain_self
#print axioms Uniform.CardozoQuittingSPE2026.zero_hazard
#print axioms Uniform.CardozoQuittingSPE2026.excess_step
#print axioms Uniform.CardozoQuittingSPE2026.expansion_on
#print axioms Uniform.CardozoQuittingSPE2026.expansion

-- Field
#print axioms Uniform.CardozoQuittingSPE2026.clip_mem
#print axioms Uniform.CardozoQuittingSPE2026.row_rate
#print axioms Uniform.CardozoQuittingSPE2026.row_continuous
#print axioms Uniform.CardozoQuittingSPE2026.project_mem
#print axioms Uniform.CardozoQuittingSPE2026.project_eq
#print axioms Uniform.CardozoQuittingSPE2026.mass_cont
#print axioms Uniform.CardozoQuittingSPE2026.next_cont
#print axioms Uniform.CardozoQuittingSPE2026.response_cont
#print axioms Uniform.CardozoQuittingSPE2026.field_cont
#print axioms Uniform.CardozoQuittingSPE2026.field_degree
#print axioms Uniform.CardozoQuittingSPE2026.field_root
#print axioms Uniform.CardozoQuittingSPE2026.mass_zero
#print axioms Uniform.CardozoQuittingSPE2026.advance_gap
#print axioms Uniform.CardozoQuittingSPE2026.score_gap

-- Five
#print axioms Uniform.CardozoQuittingSPE2026.five_initial_dominance
#print axioms Uniform.CardozoQuittingSPE2026.five_pure_initial
#print axioms Uniform.CardozoQuittingSPE2026.five_threat_gain
#print axioms Uniform.CardozoQuittingSPE2026.contingent_five_of_exclusion

-- FivePath
#print axioms Uniform.CardozoQuittingSPE2026.terminal_exit
#print axioms Uniform.CardozoQuittingSPE2026.terminal_wait
#print axioms Uniform.CardozoQuittingSPE2026.DateEq.pure_switch
#print axioms Uniform.CardozoQuittingSPE2026.five_row_switch
#print axioms Uniform.CardozoQuittingSPE2026.five_mixes_on_every_tail

-- Floors
#print axioms Uniform.CardozoQuittingSPE2026.rate_le_hazard
#print axioms Uniform.CardozoQuittingSPE2026.rate_le_rival
#print axioms Uniform.CardozoQuittingSPE2026.rival_pos
#print axioms Uniform.CardozoQuittingSPE2026.floor_fixed_point
#print axioms Uniform.CardozoQuittingSPE2026.receipt_identity
#print axioms Uniform.CardozoQuittingSPE2026.FloorPoint.regret
#print axioms Uniform.CardozoQuittingSPE2026.stationary_of_receipts
#print axioms Uniform.CardozoQuittingSPE2026.stationary_or_bounded
#print axioms Uniform.CardozoQuittingSPE2026.BoundedFloors.sequence

-- Forecast
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.table_rat
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.table_real
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.change_rate
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.interpolate

-- Group
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.start_group
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.pre_mark
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.group_step
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.track_step
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.track_cap

-- Index
#print axioms Uniform.CardozoQuittingSPE2026.degree_tube
#print axioms Uniform.CardozoQuittingSPE2026.index_constant
#print axioms Uniform.CardozoQuittingSPE2026.index_idle

-- Ledger
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.expense_bounds
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_start
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_zone
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.expense_next
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.room_next
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_first
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_third

-- Limit
#print axioms Uniform.CardozoQuittingSPE2026.stationary_or_weights

-- Link
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.m_le
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.m_nn
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.q_ge
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.joint_m
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.paid_two
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.paid_four
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.zero_step
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.premium_cap
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.link

-- Live
#print axioms Uniform.CardozoQuittingSPE2026.cum_live
#print axioms Uniform.CardozoQuittingSPE2026.rate_pair
#print axioms Uniform.CardozoQuittingSPE2026.rate_mem
#print axioms Uniform.CardozoQuittingSPE2026.split_row
#print axioms Uniform.CardozoQuittingSPE2026.split_advance
#print axioms Uniform.CardozoQuittingSPE2026.liveRow_update

-- Lone
#print axioms Uniform.CardozoQuittingSPE2026.Alone.rows
#print axioms Uniform.CardozoQuittingSPE2026.alone_advance
#print axioms Uniform.CardozoQuittingSPE2026.alone_join
#print axioms Uniform.CardozoQuittingSPE2026.alone_constant
#print axioms Uniform.CardozoQuittingSPE2026.lone_zero
#print axioms Uniform.CardozoQuittingSPE2026.no_single_controller

-- Long
#print axioms Uniform.CardozoQuittingSPE2026.descent_drop
#print axioms Uniform.CardozoQuittingSPE2026.no_price
#print axioms Uniform.CardozoQuittingSPE2026.long_lists
#print axioms Uniform.CardozoQuittingSPE2026.harmful_lists
#print axioms Uniform.CardozoQuittingSPE2026.solo_residual
#print axioms Uniform.CardozoQuittingSPE2026.solo_preference

-- Loss
#print axioms Uniform.CardozoQuittingSPE2026.terminal_congr
#print axioms Uniform.CardozoQuittingSPE2026.DateEq.action
#print axioms Uniform.CardozoQuittingSPE2026.waitLoss_nonneg
#print axioms Uniform.CardozoQuittingSPE2026.deviation_for_loss
#print axioms Uniform.CardozoQuittingSPE2026.DateEq.loss

-- Margin
#print axioms Uniform.CardozoQuittingSPE2026.margin_cont
#print axioms Uniform.CardozoQuittingSPE2026.margin_le
#print axioms Uniform.CardozoQuittingSPE2026.margin_attain
#print axioms Uniform.CardozoQuittingSPE2026.field_idle
#print axioms Uniform.CardozoQuittingSPE2026.field_strict
#print axioms Uniform.CardozoQuittingSPE2026.root_rate
#print axioms Uniform.CardozoQuittingSPE2026.root_positive
#print axioms Uniform.CardozoQuittingSPE2026.root_lower

-- Marks
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.first_upper
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.support
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.marked
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.wait_four_charge
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.marked_rate

-- Mixed
#print axioms Uniform.CardozoQuittingSPE2026.bary_returns
#print axioms Uniform.CardozoQuittingSPE2026.Signs.triple
#print axioms Uniform.CardozoQuittingSPE2026.mixed_residual
#print axioms Uniform.CardozoQuittingSPE2026.at_most_four

-- Mixer
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_exit_cap
#print axioms Uniform.CardozoQuittingSPE2026.exit_wait
#print axioms Uniform.CardozoQuittingSPE2026.exit_quit
#print axioms Uniform.CardozoQuittingSPE2026.small_collision
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_harmless

-- Model
#print axioms Uniform.CardozoQuittingSPE2026.subgameDelivers_iff_update

-- Motion
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.product_bounds
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.lower_move
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.lower_move'
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.upper_move
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.loss_four
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.rise_one
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.change_three
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.change_two

-- Obstruction
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.two_bound
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.cover_three
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.wait_zero
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.participation_impossible

-- Offset
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.offset_upper
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.collision_charge
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.debit_floor
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.debit_bill
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.debit_nn
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.unmarked
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.adjusted_step
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.four_step

-- Peak
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.stop_close
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_forces_three
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_collision
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_four
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_one
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_pressure
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_two
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_fraction
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_input
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_third_bound
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.high_fourth_input
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.peak_bound

-- Period
#print axioms Uniform.CardozoQuittingSPE2026.PeriodTest.cycle
#print axioms Uniform.CardozoQuittingSPE2026.return_charge
#print axioms Uniform.CardozoQuittingSPE2026.period_of_uniform_tail
#print axioms Uniform.CardozoQuittingSPE2026.five_exclusion_iff

-- Premiums
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.cover_two
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.four_bound
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.cover_four
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.one_bound
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.cover_one

-- Price
#print axioms Uniform.CardozoQuittingSPE2026.box_iff
#print axioms Uniform.CardozoQuittingSPE2026.output_mem
#print axioms Uniform.CardozoQuittingSPE2026.advance_lip
#print axioms Uniform.CardozoQuittingSPE2026.output_lip
#print axioms Uniform.CardozoQuittingSPE2026.Passes.nearby
#print axioms Uniform.CardozoQuittingSPE2026.totals_zero
#print axioms Uniform.CardozoQuittingSPE2026.totals_extend
#print axioms Uniform.CardozoQuittingSPE2026.price_of_bound

-- Propagation
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_extra
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_total
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.ledger_step

-- Pure
#print axioms Uniform.CardozoQuittingSPE2026.stage_receipt
#print axioms Uniform.CardozoQuittingSPE2026.exit_receipt
#print axioms Uniform.CardozoQuittingSPE2026.pure_stream
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_pure_row
#print axioms Uniform.CardozoQuittingSPE2026.update_wait
#print axioms Uniform.CardozoQuittingSPE2026.solo_receipt
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_wait
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_solo
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_card_le_one

-- Rates
#print axioms Uniform.CardozoQuittingSPE2026.waiting_rate
#print axioms Uniform.CardozoQuittingSPE2026.stop_gap
#print axioms Uniform.CardozoQuittingSPE2026.received_identity
#print axioms Uniform.CardozoQuittingSPE2026.pass_small
#print axioms Uniform.CardozoQuittingSPE2026.received_gap
#print axioms Uniform.CardozoQuittingSPE2026.lone_hazard
#print axioms Uniform.CardozoQuittingSPE2026.two_rates_row
#print axioms Uniform.CardozoQuittingSPE2026.periodic_two_rates

-- Reductions
#print axioms Uniform.CardozoQuittingSPE2026.periodic_or_residual
#print axioms Uniform.CardozoQuittingSPE2026.solo_iff_residual
#print axioms Uniform.CardozoQuittingSPE2026.four_iff_residual
#print axioms Uniform.CardozoQuittingSPE2026.atMostFour_of_card_le_two

-- Repetition
#print axioms Uniform.CardozoQuittingSPE2026.returning_cuts
#print axioms Uniform.CardozoQuittingSPE2026.advance_bound
#print axioms Uniform.CardozoQuittingSPE2026.cyclic_values
#print axioms Uniform.CardozoQuittingSPE2026.return_error
#print axioms Uniform.CardozoQuittingSPE2026.advance_difference
#print axioms Uniform.CardozoQuittingSPE2026.comparisons_of_lists
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_harmful_lists
#print axioms Uniform.CardozoQuittingSPE2026.solo_of_harmful_lists

-- Returns
#print axioms Uniform.CardozoQuittingSPE2026.available_self
#print axioms Uniform.CardozoQuittingSPE2026.available_bdd
#print axioms Uniform.CardozoQuittingSPE2026.best_bounds
#print axioms Uniform.CardozoQuittingSPE2026.best_step
#print axioms Uniform.CardozoQuittingSPE2026.simultaneous_return

-- Rival
#print axioms Uniform.CardozoQuittingSPE2026.Comparison.gains
#print axioms Uniform.CardozoQuittingSPE2026.Comparison.drift
#print axioms Uniform.CardozoQuittingSPE2026.Comparison.rival_exit
#print axioms Uniform.CardozoQuittingSPE2026.Comparison.cycle
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_comparisons

-- Scaled
#print axioms Uniform.CardozoQuittingSPE2026.payment_error
#print axioms Uniform.CardozoQuittingSPE2026.Sample.error
#print axioms Uniform.CardozoQuittingSPE2026.Sample.rest_eq
#print axioms Uniform.CardozoQuittingSPE2026.Sample.small_regret
#print axioms Uniform.CardozoQuittingSPE2026.samples

-- Segment
#print axioms Uniform.CardozoQuittingSPE2026.segment_row
#print axioms Uniform.CardozoQuittingSPE2026.segment_price
#print axioms Uniform.CardozoQuittingSPE2026.solo_segment

-- Signs
#print axioms Uniform.CardozoQuittingSPE2026.harmless_iff
#print axioms Uniform.CardozoQuittingSPE2026.harms
#print axioms Uniform.CardozoQuittingSPE2026.Weights.compensates
#print axioms Uniform.CardozoQuittingSPE2026.three_signs
#print axioms Uniform.CardozoQuittingSPE2026.Signs.sum

-- Stationary
#print axioms Uniform.CardozoQuittingSPE2026.subgameDelivers_of_period_one
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_pure_initial
#print axioms Uniform.CardozoQuittingSPE2026.not_five_player_stationary
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_live_average

-- Surplus
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.small_of_gap
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.small_rate
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.wait_actual
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.small_two
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.common_wait
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.good_wait
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.good_small

-- Tails
#print axioms Uniform.CardozoQuittingSPE2026.uniformTail_of_spe
#print axioms Uniform.CardozoQuittingSPE2026.UniformTail.date
#print axioms Uniform.CardozoQuittingSPE2026.tailAverage_shift
#print axioms Uniform.CardozoQuittingSPE2026.UniformTail.shift
#print axioms Uniform.CardozoQuittingSPE2026.RowsConverge.avg
#print axioms Uniform.CardozoQuittingSPE2026.RowsConverge.closed
#print axioms Uniform.CardozoQuittingSPE2026.shifted_limit
#print axioms Uniform.CardozoQuittingSPE2026.recurrent_rivals

-- Terminal
#print axioms Uniform.CardozoQuittingSPE2026.live_mean_eq
#print axioms Uniform.CardozoQuittingSPE2026.continuation_bound
#print axioms Uniform.CardozoQuittingSPE2026.truncated_variation
#print axioms Uniform.CardozoQuittingSPE2026.truncated_tendsto
#print axioms Uniform.CardozoQuittingSPE2026.terminal_step
#print axioms Uniform.CardozoQuittingSPE2026.stage_truncated
#print axioms Uniform.CardozoQuittingSPE2026.path_average_tendsto
#print axioms Uniform.CardozoQuittingSPE2026.waitPath_length
#print axioms Uniform.CardozoQuittingSPE2026.dateEq_of_spe
#print axioms Uniform.CardozoQuittingSPE2026.terminal_bound

-- Threat
#print axioms Uniform.CardozoQuittingSPE2026.scheduled_cond
#print axioms Uniform.CardozoQuittingSPE2026.scheduled_exit
#print axioms Uniform.CardozoQuittingSPE2026.scheduled_deviation_le
#print axioms Uniform.CardozoQuittingSPE2026.dominance_of_threat
#print axioms Uniform.CardozoQuittingSPE2026.initial_regret_le
#print axioms Uniform.CardozoQuittingSPE2026.pure_initial_of_tail

-- Two
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_backed_solo
#print axioms Uniform.CardozoQuittingSPE2026.periodic_of_card_le_two

-- Zone
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.zone_rates
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.zone_four
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.zone_zero
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.zone_low
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.zone_one
#print axioms Uniform.CardozoQuittingSPE2026.Counterexample.Circuit.zone_two

-- CardozoQuittingSPE2026
#print axioms Uniform.CardozoQuittingSPE2026.open_harmful_solo
#print axioms Uniform.CardozoQuittingSPE2026.open_mixed_three_four
#print axioms Uniform.CardozoQuittingSPE2026.open_five_exclusion

-- Phase 11 Track A: Mertens--Neyman (1981) General Finite Two-Player Zero-Sum Uniform Value
#print axioms Uniform.Phase11.MatrixMinmax.exists_saddlePoint
#print axioms Uniform.Phase11.MatrixMinmax.exists_unique_shapleyFixedPoint
#print axioms Uniform.Phase11.SemialgCurve.semialg_curve_holder_deriv
#print axioms Uniform.Phase11.SemialgCurve.isSemialg_vLamReal_graph
#print axioms Uniform.Phase11.SemialgCurve.exists_vLam_limit_and_variation
#print axioms Uniform.Phase11.MertensNeymanProof.mertensNeyman1981
#print axioms Uniform.Phase11.MertensNeymanProof.existsUnique_uniformValue_zeroSum
#print axioms Uniform.Phase11.MertensNeymanProof.exists_uniformEquilibrium_zeroSum

-- Phase 11 Track B: Solan--Vieille (2002) Correlated Minmax, Components, Grim-Trigger & Gap
#print axioms Uniform.Phase11.CorrelatedMinmax.exists_uniformCorrelatedEquilibrium_zeroSum
#print axioms Uniform.Phase11.CorrelatedMinmax.exists_uniformEquilibrium_onePlayer
#print axioms Uniform.Phase11.CorrelatedMinmax.exists_uniformCorrelatedEquilibrium_onePlayer
#print axioms Uniform.Phase11.CorrelatedMinmax.existsUnique_correlatedMinmax
#print axioms Uniform.Phase11.CommunicatingComponents.exists_minimalClosedSet
#print axioms Uniform.Phase11.CommunicatingComponents.minimalClosedSet_communicates
#print axioms Uniform.Phase11.CommunicatingComponents.exists_uniformEquilibrium_of_closed_compl
#print axioms
  Uniform.Phase11.CommunicatingComponents.exists_uniformCorrelatedEquilibrium_of_closed_compl
#print axioms Uniform.Phase11.CommunicatingComponents.exists_uniformEquilibrium_of_closed_insert
#print axioms
  Uniform.Phase11.CommunicatingComponents.exists_uniformCorrelatedEquilibrium_of_closed_insert
#print axioms Uniform.Phase11.CommunicatingComponents.exists_uniformEquilibrium_of_acyclicExit
#print axioms
  Uniform.Phase11.CommunicatingComponents.exists_uniformCorrelatedEquilibrium_of_acyclicExit
#print axioms Uniform.Phase11.GrimTriggerCE.grimTrigger_isUniformEquilibriumPayoff
#print axioms Uniform.Phase11.GrimTriggerCE.grimTrigger_isUniformCorrelatedEquilibriumPayoff
#print axioms Uniform.Phase11.GrimTriggerCE.grimTrigger_convex_isUniformCorrelatedEquilibriumPayoff
#print axioms Uniform.Phase11.GrimTriggerCE.canUniformlyPunish_twoPlayer_minmax
#print axioms
  Uniform.Phase11.GrimTriggerCE.exists_uniformCorrelatedEquilibrium_twoPlayer_of_irPurePlan
#print axioms Uniform.Phase11.AutonomousDevice.unnormalizedDiscounted_privateStream
#print axioms Uniform.Phase11.AutonomousDevice.privateCorrelatedDelivers_average_to_discounted
#print axioms Uniform.Phase11.AutonomousDevice.isUniformPrivateCorrelatedEquilibriumPayoff_of_public
#print axioms Uniform.Phase11.AutonomousDevice.stageAutonomous_nPlayer_grimTrigger_folk
#print axioms
  Uniform.Phase11.AutonomousDevice.threePlayerMinmaxGapGame_correlatedCoalition_holds_half
#print axioms Uniform.Phase11.AutonomousDevice.threePlayerMinmaxGapGame_privateDevice_stage0_half
#print axioms Uniform.Phase11.AutonomousDevice.threePlayerMinmaxGapGame_public_allows_three_quarters
#print axioms Uniform.Phase11.AutonomousDevice.public_vs_private_correlated_minmax_strict_gap

-- Phase 12: Tactics, Closed Benchmark Receipts & Blackwell--Ferguson Big Match
#print axioms Uniform.Phase12.Tactics.isUniformEquilibrium_of_stage_bounds
#print axioms Uniform.Phase12.Tactics.isUniformCorrelatedEquilibrium_of_stage_bounds
#print axioms Uniform.Phase12.Tactics.hasUniformValue_of_const_shapleyFixed
#print axioms Uniform.Phase12.BenchmarkReceipts.threePlayerAbsorbingGame_isUniformEquilibriumPayoff
#print axioms
  Uniform.Phase12.BenchmarkReceipts.threePlayerAbsorbingGame_isUniformCorrelatedEquilibriumPayoff
#print axioms Uniform.Phase12.BenchmarkReceipts.p5Golden3pGame_stage_eq_one_any_dev
#print axioms Uniform.Phase12.BenchmarkReceipts.p5Golden3pGame_isUniformEquilibriumPayoff
#print axioms Uniform.Phase12.BenchmarkReceipts.p5Golden3pGame_isUniformCorrelatedEquilibriumPayoff
#print axioms Uniform.Phase12.BenchmarkReceipts.bigMatchGame_isZeroSum
#print axioms Uniform.Phase12.BenchmarkReceipts.bigMatchGame_vLam_eq
#print axioms Uniform.Phase12.BenchmarkReceipts.bigMatchGame_hasUniformValue_half
#print axioms Uniform.Phase12.BenchmarkReceipts.bigMatchGame_no_optimal_stationary
#print axioms Uniform.Phase12.BenchmarkReceipts.bigMatchGame_no_stationary_guarantees_quarter

-- Wave 3 Continuation: Monitor (#1), Punishment (#2), and Series (#4)
#print axioms Uniform.Phase12.monitorBudget
#print axioms Uniform.Phase12.monitorBudgetWithMargin
#print axioms Uniform.Phase12.productD_expect_coord
#print axioms Uniform.Phase12.productD_expect_mul_coords
#print axioms Uniform.Phase12.productEmpiricalMeanVariance
#print axioms Uniform.Phase12.productMeanMonitoringBudget
#print axioms Uniform.Phase12.fiberRegretOfScore
#print axioms Uniform.Phase12.privateDevRegretOfScores
#print axioms Uniform.Phase12.privateUniformOfFiberScores
#print axioms Uniform.Phase12.punishment
#print axioms Uniform.Phase12.superharmonic_of_pure_responses
#print axioms Uniform.Phase12.punishment_of_pure
#print axioms Uniform.Phase12.punishment_average
#print axioms Uniform.Phase12.punishment_discounted
#print axioms Uniform.Phase12.harmonic_stage
#print axioms Uniform.Phase12.equilibrium_of_superharmonic_delivery
#print axioms Uniform.Phase12.equilibrium_of_harmonic_superharmonic
#print axioms Uniform.Phase12.twoPlayer_equilibrium_of_pure_superharmonic
#print axioms Uniform.Phase12.rootSeries
#print axioms Uniform.Phase12.analyticAt_tsum_of_geom_bound
#print axioms Uniform.Phase12.ramifiedBranch_analyticAt_of_geom_bound
#print axioms Uniform.Phase12.analyticAt_evalBiv
#print axioms Uniform.Phase12.hasFDerivAt_evalBiv
#print axioms Uniform.Phase12.analyticBranch_of_simple_root
#print axioms Uniform.Phase12.analyticRamifiedBranch_of_simple_root
