/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Pure

/-! # Approximate stationary receipts and solo switches -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

open Filter

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

/-- Approximate stationary exit certificate. Slack in the receipt cap is spent
once, even for deviations that wait for arbitrarily many stages. -/
theorem periodic_of_exit_cap (x : MixedRow (@quittingAction I) none)
    (w : I → ℝ) {ε : ℝ} (he : 0 < ε)
    (hq : 0 < hazard Q.toStochasticGame none x)
    (hw : ∀ i, expectedExitReward Q.toStochasticGame none x i /
      hazard Q.toStochasticGame none x = w i)
    (hr : ∀ i, bestSoloReceiptLe Q.toStochasticGame none x i (w i + ε / 4))
    (hs : ∀ i a, soloHazard Q.toStochasticGame none x i a = 0 →
      soloLiveMean Q.toStochasticGame none x i a ≤ w i + ε / 4) :
    IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε (stationaryProfile none x) := by
  let G := Q.toStochasticGame
  have hA := quittingGame_isAbsorbingGame Q
  have ev : ∀ᶠ n : ℕ in atTop, LiveDeliversAverage G none w (ε / 2)
      (stationaryProfile none x) n := by
    unfold LiveDeliversAverage
    refine eventually_all.mpr fun i => ?_
    have hd : ∃ C : ℝ, ∀ (τ : Strategy (@quittingAction I) i) (n : ℕ), 1 ≤ n →
        average (G.stream none (Function.update (stationaryProfile none x) i τ) i) n ≤
          w i + ε / 4 + C / (n : ℝ) := by
      by_cases hc : w i + ε / 4 ≤ G.payoffBound
      · have hb : |w i| ≤ G.payoffBound := by
          rw [← hw i, abs_div, abs_of_pos hq, div_le_iff₀ hq, mul_comm]
          exact abs_expectedExitReward_le_hazard_mul_payoffBound G none x i
        obtain ⟨C, _, hC⟩ := exists_slack_of_bestSoloReceiptLe hA x i
          (abs_le.mpr ⟨by linarith [(abs_le.mp hb).1], hc⟩) (hr i) (hs i)
        exact ⟨C, fun τ _ hn => hC τ hn⟩
      · refine ⟨0, fun τ n hn => ?_⟩
        rw [zero_div, add_zero]
        exact (abs_le.mp (G.abs_average_stream_le_payoffBound none _ i hn)).2.trans
          (le_of_not_ge hc)
    obtain ⟨C, hC⟩ := hd
    obtain ⟨N, hN, hlim⟩ := exists_nat_threshold_of_const_div
      (2 * G.payoffBound / hazard G none x) (show 0 < ε / 8 by positivity)
    obtain ⟨M, _, hM⟩ := exists_nat_threshold_of_const_div C (show 0 < ε / 8 by positivity)
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M] with n hn hm
    have ha := abs_average_stationary_sub_receipt_le hA hq i (hN.trans_le hn)
    rw [hw i, ← div_div] at ha
    have hb := ha.trans (hlim n hn)
    exact ⟨hb.trans (by linarith), fun τ => (hC τ n (hN.trans_le hn)).trans
      (by linarith [(abs_le.mp hb).1, hM n hm])⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev.and (eventually_ge_atTop 1))
  exact periodic_of_live_average he ⟨by decide, fun _ _ _ _ _ => rfl⟩
    (hN N le_rfl).2 (fun n hn => (hN n hn).1)

/-- A solo exit is harmless when each rival weakly prefers it to quitting alone. -/
def Harmless (Q : QuittingGame I) (m : I) : Prop :=
  ∀ i, Q.payoff (singleQuitAct i) i ≤ Q.payoff (singleQuitAct m) i

lemma exit_wait (Q : QuittingGame I) :
    exitProb Q.toStochasticGame none (qJoint (fun _ => false)) = 0 := by
  erw [quitting_exitProb_none]
  simp [qJoint]

lemma exit_quit (Q : QuittingGame I) {b : I → Bool} (hb : ∃ j, b j = true) :
    exitProb Q.toStochasticGame none (qJoint b) = 1 := by
  erw [quitting_exitProb_none]
  exact ite_eq_left hb

/-- Make all possible collision gains small with one common positive probability. -/
lemma small_collision (Q : QuittingGame I) (m : I) {δ : ℝ} (hd : 0 < δ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ i,
      p * (receipt Q (Function.update (singleQuitAct i) m true) i -
        receipt Q (singleQuitAct i) i) ≤ δ := by
  let d := fun i => receipt Q (Function.update (singleQuitAct i) m true) i -
    receipt Q (singleQuitAct i) i
  let B := ∑ i, |d i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let p := min 1 (δ / (B + 1))
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p, hp, min_le_left .., fun i => ?_⟩
  have hle : d i ≤ B := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |d j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact (mul_le_mul_of_nonneg_left (show d i ≤ B + 1 by linarith) hp.le).trans
    ((le_div_iff₀ (by linarith : 0 < B + 1)).mp (min_le_right ..))

/-- If the solo quitter accepts their own exit, a sufficiently rare independent
switch away from all-wait deters every rival up to the requested tolerance. -/
theorem periodic_of_harmless (m : I) (hm : Q.continuation m ≤ Q.payoff (singleQuitAct m) m)
    (hh : Harmless Q m) : PeriodicExistence Q := by
  intro ε he
  obtain ⟨p, hp, hp1, hc⟩ := small_collision Q m (show 0 < ε / 4 by positivity)
  have ht : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le, hp1⟩
  let y := pureQuittingRow (fun _ : I => false)
  let x := rareSwitch y m true p ht
  let w := fun i => receipt Q (singleQuitAct m) i
  have hs (i : I) : soloRow y i true = pureQuittingRow (singleQuitAct i) := by
    erw [soloRow_pureQuittingRow, update_wait]
    rfl
  have hq (i : I) : exitProb Q.toStochasticGame none (qJoint (singleQuitAct i)) = 1 :=
    exit_quit Q ⟨i, by simp [singleQuitAct]⟩
  have haz : hazard Q.toStochasticGame none x = p := by
    erw [hazard, expect_rareSwitch, hs, productD_pureQuittingRow, productD_pureQuittingRow,
      FinDist.expect_pure, FinDist.expect_pure, exit_wait, hq]
    ring
  have hw (i : I) : expectedExitReward Q.toStochasticGame none x i /
      hazard Q.toStochasticGame none x = w i := by
    erw [haz, expectedExitReward, expect_rareSwitch, hs, productD_pureQuittingRow,
      productD_pureQuittingRow, FinDist.expect_pure, FinDist.expect_pure,
      exit_receipt, exit_receipt, exit_wait, hq]
    simp [w, hp.ne']
  have own (a : quittingAction none m) : soloRow x m a = soloRow y m a := by
    unfold x rareSwitch soloRow
    erw [Function.update_idem]
  have wait (i : I) (hi : m ≠ i) : soloRow x i false = x := by
    erw [soloRow_rareSwitch y hi, soloRow_pureQuittingRow, update_wait]
    rfl
  have join (i : I) (hi : m ≠ i) :
      soloRow x i true = rareSwitch (pureQuittingRow (singleQuitAct i)) m true p ht := by
    erw [soloRow_rareSwitch y hi, hs]
  have both (i : I) : exitProb Q.toStochasticGame none
      (qJoint (Function.update (singleQuitAct i) m true)) = 1 :=
    exit_quit Q ⟨m, Function.update_self ..⟩
  refine ⟨1, stationaryProfile none x, ⟨by decide, fun _ _ _ _ _ => rfl⟩,
    periodic_of_exit_cap x w he (haz.symm ▸ hp) hw ?_ ?_⟩
  · intro i a _
    unfold soloScore
    change Bool at a
    by_cases hi : m = i
    · subst i
      erw [own]
      cases a
      · erw [soloRow_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
          exit_receipt, update_wait]
        simp [exit_wait]
      · erw [hs, productD_pureQuittingRow, FinDist.expect_pure, exit_receipt, hq]
        unfold w
        linarith
    · cases a
      · erw [wait i hi, expect_rareSwitch, hs, productD_pureQuittingRow, productD_pureQuittingRow,
          FinDist.expect_pure, FinDist.expect_pure, exit_receipt, exit_receipt, exit_wait, hq]
        unfold w
        nlinarith
      · erw [join i hi, expect_rareSwitch, soloRow_pureQuittingRow, productD_pureQuittingRow,
          productD_pureQuittingRow, FinDist.expect_pure, FinDist.expect_pure,
          exit_receipt, exit_receipt, hq, both]
        have hle : receipt Q (singleQuitAct i) i ≤ w i := by
          erw [solo_receipt, show w i = _ from solo_receipt Q m i]
          exact_mod_cast hh i
        linarith [hc i]
  · intro i a ha
    unfold soloHazard at ha
    change Bool at a
    by_cases hi : m = i
    · subst i
      erw [own] at ha
      cases a
      · erw [soloLiveMean, own, liveMean, soloRow_pureQuittingRow, productD_pureQuittingRow,
          FinDist.expect_pure, stage_receipt, update_wait]
        apply le_add_of_le_of_nonneg _ (by positivity)
        erw [show w m = _ from solo_receipt Q m m]
        simpa [receipt] using hm
      · erw [hs, hazard, productD_pureQuittingRow, FinDist.expect_pure, hq] at ha
        norm_num at ha
    · cases a
      · erw [wait i hi, haz] at ha
        exact (hp.ne' ha).elim
      · erw [join i hi, hazard, expect_rareSwitch, soloRow_pureQuittingRow,
          productD_pureQuittingRow,
          productD_pureQuittingRow, FinDist.expect_pure, FinDist.expect_pure, hq, both] at ha
        linarith

end Uniform.Frontier.CardozoQuittingSPE2026
