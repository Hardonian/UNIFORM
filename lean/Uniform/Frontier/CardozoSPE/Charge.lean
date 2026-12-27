/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Peak

/-! # Charging local errors to changes in the five deviation budgets -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

def fee (t) (i) := D.d t i - (1 - D.q t) * D.d (t + 1) i

def bank (t) := D.d t 0 + D.d t 1 + D.d t 2 + D.d t 3 + D.d t 4

def bill (t) := D.bank t - D.bank (t + 1) + 6 * δ * D.q t

lemma fee_cap (ht : t < D.n) (i) :
    D.p t i * (D.u t i - quitPay (D.p t) i) ≤ D.fee t i := by
  unfold fee; linarith only [D.budget ht i]

lemma fee_nn (ht : t < D.n) (i) : 0 ≤ D.fee t i :=
  (mul_nonneg (D.unit t i).1 (sub_nonneg.mpr (D.stop ht i))).trans (D.fee_cap ht i)

lemma bank_bounds (ht : t ≤ D.n) : 0 ≤ D.bank t ∧ D.bank t ≤ 5 * δ := by
  unfold bank
  constructor <;> linarith [D.atCut ht 0, D.atCut ht 1, D.atCut ht 2, D.atCut ht 3, D.atCut ht 4]

lemma bill_sum (ht : t < D.n) :
    D.fee t 0 + D.fee t 1 + D.fee t 2 + D.fee t 3 + D.fee t 4 + δ * D.q t ≤ D.bill t := by
  have h := mul_le_mul_of_nonneg_right (D.bank_bounds ht).2 (show 0 ≤ D.q t from hazard_nonneg ..)
  unfold fee bill bank at *
  linarith only [h]

lemma bill_base (ht : t < D.n) : δ * D.q t ≤ D.bill t := by
  linarith only [D.bill_sum ht, D.fee_nn ht 0, D.fee_nn ht 1, D.fee_nn ht 2,
    D.fee_nn ht 3, D.fee_nn ht 4]

lemma bill_nn (ht : t < D.n) : 0 ≤ D.bill t :=
  (mul_nonneg D.nonneg_delta (show 0 ≤ D.q t from hazard_nonneg ..)).trans (D.bill_base ht)

lemma bill_cap (ht : t < D.n) (i) : D.p t i * (D.u t i - quitPay (D.p t) i) ≤ D.bill t := by
  apply (D.fee_cap ht i).trans
  have ha := mul_nonneg D.nonneg_delta (show 0 ≤ D.q t from hazard_nonneg ..)
  fin_cases i <;> linarith! only [ha, D.bill_sum ht, D.fee_nn ht 0, D.fee_nn ht 1,
    D.fee_nn ht 2, D.fee_nn ht 3, D.fee_nn ht 4]

lemma bill_le (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) : D.bill t ≤ 1 / 10 ^ 28 := by
  unfold bill
  linarith only [(D.bank_bounds ht.le).2, (D.bank_bounds ht).1, he,
    mul_le_mul_of_nonneg_left (show D.q t ≤ 1 from hazard_le_one ..) D.nonneg_delta]

lemma rate_cost (ht : t < D.n) (i) : δ * D.p t i ≤ D.bill t :=
  (mul_le_mul_of_nonneg_left (rate_le_hazard fiveGame (D.row t) i)
    D.nonneg_delta).trans (D.bill_base ht)

lemma toll (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (i) :
    |D.v t i - waitPay (D.p t) i (D.v (t + 1) i)| ≤ 300 * D.bill t := by
  have hv := D.step t ht i
  rw [evaluate] at hv
  change D.v t i = forecast (D.p t) i _ at hv
  unfold forecast at hv
  apply abs_le.mpr
  constructor
  · linarith only [hv, D.bill_cap ht i, D.bill_nn ht,
      mul_le_mul_of_nonneg_left (D.wait ht i) (D.unit t i).1]
  · linarith only [hv, mul_le_mul_of_nonneg_left (D.quit_wait he ht i) (D.unit t i).1,
      D.rate_cost ht i]

lemma beta (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) : -1 / 100000 ≤ D.v t 2 := by
  have h := D.two_lower he ht (H := 1 / 10000) (fun _ hs => (D.peak_bound he hs).le)
    (by norm_num)
  linarith only [h]

lemma upper_two (t) : forecast (D.p t) 2 0 ≤ 101 / 100 * D.q t := by
  have h (i) := sub_nonneg.mpr (D.unit t i).2
  have ha := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (h 2) (h 1)) (h 3))
    (sub_le_self _ (D.unit t 4).1)
  have hb := mul_le_of_le_one_right (mul_nonneg (h 2) (h 1)) (sub_le_self _ (D.unit t 3).1)
  have hc := mul_le_of_le_one_right (h 2) (sub_le_self _ (D.unit t 1).1)
  have hd := ha.trans (hb.trans (hc.trans (sub_le_self _ (D.unit t 2).1)))
  have hh (i) (hi : i ≠ 0) := mul_le_mul_of_nonneg_left (D.rival_bound t i hi) (h 0)
  rw [D.joint_m, m]
  simp only [forecast, waitPay, quitPay]
  linarith only [mul_le_mul_of_nonneg_right hd (D.unit t 0).1, hh 1 (by decide), hh 4 (by decide),
    mul_nonneg (h 0) (D.unit t 3).1, (D.unit t 0).1, mul_nonneg (h 0) (D.unit t 1).1]

lemma ceiling_two (ht : t ≤ D.n) : D.v t 2 ≤ 101 / 100 := by
  have h := D.lower (fun s => 101 / 100 - D.v s 2) (by rw [D.cv]) (by
    intro s hs
    linarith only [D.paid hs 2, D.upper_two s])
  exact sub_nonneg.mp (h t ht)

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
