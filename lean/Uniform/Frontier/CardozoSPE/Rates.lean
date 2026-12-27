/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Expansion

/-! # Stationary receipts and the two-rate construction -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

variable {x : QuitRow I} {i j k : I}

omit [Fintype I] in
lemma waiting_rate (x : QuitRow I) (i k : I) :
    quitRate (soloRow x i false) k = if k = i then 0 else quitRate x k := by
  by_cases h : k = i
  · subst k; simp [quitRate, soloRow, FinDist.pure]
  simp only [quitRate, soloRow, Function.update_of_ne h, ite_eq_right h]

lemma stop_gap (Q : QuittingGame I) (x : QuitRow I) (i : I) :
    |stopPay Q x i - soloValue Q i i| ≤
      2 * Q.toStochasticGame.payoffBound * hazard Q.toStochasticGame none x := by
  have h := forced_gap Q x i i 0
  rw [advance, mul_zero, add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (rival_le_hazard Q x i)
    (mul_nonneg (by norm_num) Q.toStochasticGame.payoffBound_nonneg))

def received (Q : QuittingGame I) (x : QuitRow I) (i : I) :=
  expectedExitReward Q.toStochasticGame none x i / hazard Q.toStochasticGame none x

lemma received_identity (hm : 0 < rivalRate Q x i) :
    received Q x i * hazard Q.toStochasticGame none x =
      quitRate x i * stopPay Q x i +
        (hazard Q.toStochasticGame none x - quitRate x i) * passPay Q x i :=
  (div_mul_cancel₀ _ (hm.trans_le (rival_le_hazard ..)).ne').trans (receipt_identity Q x i hm)

lemma pass_small (hm : 0 < rivalRate Q x i) {u : ℝ}
    (hu : 2 * Q.toStochasticGame.payoffBound * quitRate x i ≤
      u * hazard Q.toStochasticGame none x) :
    passPay Q x i ≤ received Q x i + u := by
  have h := received_identity hm
  have ha : |passPay Q x i| ≤ Q.toStochasticGame.payoffBound := by
    rw [passPay, abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm]
    exact abs_expectedExitReward_le_hazard_mul_payoffBound ..
  have hb := abs_expectedExitReward_le_hazard_mul_payoffBound Q.toStochasticGame
    none (soloRow x i true) i
  rw [hazard_forced, one_mul] at hb
  apply le_of_mul_le_mul_right _ (hm.trans_le (rival_le_hazard ..))
  unfold stopPay at h
  linarith only [h, hu, mul_le_mul_of_nonneg_left (abs_le.mp ha).2 (rate_mem x i).1,
    mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (rate_mem x i).1]

lemma received_gap (hq : 0 < hazard Q.toStochasticGame none x) (j i : I) :
    |received Q x i - soloValue Q j i| * hazard Q.toStochasticGame none x ≤
      2 * Q.toStochasticGame.payoffBound * rivalRate Q x j := by
  have h := prescribed_gap Q x j i (soloValue Q j i) (D := 0) (by simp) le_rfl
  rw [mul_zero, mul_zero, zero_add, advance] at h
  rw [← abs_of_pos hq, ← abs_mul, sub_mul, received, div_mul_cancel₀ _ hq.ne']
  convert h using 2
  ring

lemma lone_hazard (Q : QuittingGame I) (x : QuitRow I) (k : I)
    (h : ∀ i, i ≠ k → quitRate x i = 0) :
    rivalRate Q x k = 0 ∧ hazard Q.toStochasticGame none x = quitRate x k := by
  have hz : rivalRate Q x k = 0 := by
    apply zero_hazard
    intro i
    rw [waiting_rate]
    split
    · rfl
    · exact h i ‹_›
  rw [hazard_split Q x k, hz, mul_zero, zero_add]
  exact ⟨rfl, rfl⟩

lemma two_rates_row (Q : QuittingGame I) (hne : k ≠ j) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ x, quitRate x j = t ∧ rivalRate Q x j = t ^ 2 ∧
      (∀ i, i ≠ j → quitRate x i ≤ t ^ 2) ∧ (∀ i, 0 < rivalRate Q x i) ∧
      passPay Q x j = soloValue Q k j := by
  let p (i : I) := if i = j then t else if i = k then t ^ 2 else 0
  have hp (i) : 0 ≤ p i ∧ p i ≤ 1 := by
    unfold p
    split
    · exact ⟨ht.le, ht'⟩
    split
    · exact ⟨by positivity, pow_le_one₀ ht.le ht'⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let y := quittingMixedRow p hp
  have hj : quitRate y j = t := ite_eq_left rfl
  have hh := lone_hazard Q (soloRow y j false) k (by
    intro i hi
    rw [waiting_rate]
    change (if i = j then 0 else p i) = _
    by_cases he : i = j <;> simp [p, hi, he])
  have hm : rivalRate Q y j = t ^ 2 := hh.2.trans (by
    rw [waiting_rate, ite_eq_right hne]
    change p k = _
    simp [p, hne])
  have hm' : 0 < rivalRate Q y j := by rw [hm]; positivity
  refine ⟨y, hj, hm, ?_, ?_, ?_⟩
  · intro i hi
    change p i ≤ _
    rw [show p i = _ from ite_eq_right hi]
    split <;> simp [sq_nonneg]
  · intro i
    by_cases hi : j = i
    · exact hi ▸ hm'
    exact ht.trans_le (hj.ge.trans (rate_le_rival Q y hi))
  · have h := received_gap (x := soloRow y j false) (Q := Q) hm' k j
    rw [hh.1, mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left h hm'))


theorem periodic_two_rates (h : Harmless Q j) (hne : k ≠ j) (hk : gain Q j k ≤ 0) :
    PeriodicExistence Q := by
  intro ε he
  let B := Q.toStochasticGame.payoffBound
  have hb : 0 ≤ B := Q.toStochasticGame.payoffBound_nonneg
  let t := min 1 (ε / (24 * B + 1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left ..
  have hs : 6 * B * t ≤ ε / 4 := by
    have hu := (le_div_iff₀ (by positivity : 0 < 24 * B + 1)).mp
      (show t ≤ ε / (24 * B + 1) from min_le_right ..)
    linarith
  obtain ⟨x, hj, hm, hr, hp, hw⟩ := two_rates_row Q hne ht ht'
  let q := hazard Q.toStochasticGame none x
  have hq : t ≤ q := hj.ge.trans (rate_le_hazard Q x j)
  have hu : q ≤ 2 * t := by
    unfold q
    rw [hazard_split Q x j, hj, hm]
    nlinarith [mul_nonneg ht.le (sq_nonneg t)]
  refine ⟨1, stationaryProfile none x, ⟨by decide, fun _ _ _ _ _ => rfl⟩,
    stationary_of_receipts Q x he hp (ht.trans_le hq) ?_⟩
  intro i
  have ha : |received Q x i - soloValue Q j i| ≤ 2 * B * t := by
    apply le_of_mul_le_mul_right _ (ht.trans_le hq)
    have hg := received_gap (ht.trans_le hq) j i
    rw [hm] at hg
    exact hg.trans (by change 2 * B * t ^ 2 ≤ _
                       linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ B * t by positivity)])
  change stopPay Q x i ≤ received Q x i + _ ∧ passPay Q x i ≤ received Q x i + _
  have hn := mul_nonneg hb ht.le
  constructor
  · have hg : stopPay Q x i - soloValue Q i i ≤ 2 * B * q :=
      (abs_le.mp (stop_gap Q x i)).2
    have hh : soloValue Q i i ≤ soloValue Q j i := by unfold soloValue; exact_mod_cast h i
    linarith [(abs_le.mp ha).1, mul_le_mul_of_nonneg_left hu hb]
  · by_cases hi : i = j
    · subst i; rw [hw]; unfold gain at hk; linarith [(abs_le.mp ha).1]
    apply pass_small (hp i)
    change 2 * B * _ ≤ ε / 4 * q
    linarith [mul_le_mul_of_nonneg_left (hr i hi) hb, mul_le_mul_of_nonneg_right hs ht.le,
      mul_le_mul_of_nonneg_left hq he.le, mul_nonneg hb (sq_nonneg t)]


end Uniform.Frontier.CardozoQuittingSPE2026
