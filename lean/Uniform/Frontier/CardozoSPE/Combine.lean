/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Offset

/-! # Combining the three comparisons on intervals between marks -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

def potential (s) := D.v s 2 + 86 / 1000 * (D.v s 4 - D.u s 3)

lemma marked_potential (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) (h : D.Mark t) :
    -11 / 100000 ≤ D.potential t ∧ D.potential t ≤ D.adjusted t + 129 / 100000 := by
  have hm := D.marked he ht h
  unfold potential adjusted
  constructor
  · linarith only [hm.2.2, D.beta he ht, D.ordinary_lower ht 4 (.inr (.inr rfl)), he]
  · linarith only [D.corner he ht h, D.before ht 3 (.inr (.inl rfl))]

lemma first_quiet (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (ha : 1 / 100 ≤ D.v t 1) :
    D.p t 1 ≤ 200 * D.bill t := by
  have hg : 1 / 200 ≤ D.u t 1 - quitPay (D.p t) 1 := by
    change _ ≤ _ - D.p t 0
    linarith only [D.peak_bound he ht, ha, D.slack t ht 1]
  linarith only [D.bill_cap ht 1, mul_le_mul_of_nonneg_left hg (D.unit t 1).1]

lemma compare_two (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (ha : 1 / 100 ≤ D.v t 1) :
    999 / 1000 * D.p t 3 ≤ (1 - D.q t) * D.v (t + 1) 2 - D.v t 2 +
      D.p t 4 / 4 + 101 / 100 * D.p t 0 + 50 * D.bill t := by
  have hw := D.paid ht 2
  simp only [forecast, waitPay, quitPay] at hw
  have h (i) := sub_nonneg.mpr (D.unit t i).2
  have l (i) := sub_le_self 1 (D.unit t i).1
  have hb := (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (h 2) (h 1)) (h 3)) (l 4)).trans
    ((mul_le_of_le_one_right (mul_nonneg (h 2) (h 1)) (l 3)).trans
      ((mul_le_of_le_one_right (h 2) (l 1)).trans (l 2)))
  have hh (i) := mul_nonneg (D.unit t 0).1 (D.unit t i).1
  linarith only [D.first_quiet he ht ha, hw, hh 1, hh 4, (D.unit t 0).1, (D.unit t 3).1,
    mul_le_mul_of_nonneg_right hb (D.unit t 0).1,
    mul_le_mul_of_nonneg_right (D.peak_bound he ht).le (D.unit t 3).1]

lemma compare_three (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (ha : 1 / 100 ≤ D.v t 1) :
    399 / 100 * D.p t 4 + 20 * D.p t 0 ≤ D.u t 3 -
      (1 - D.q t) * D.u (t + 1) 3 + D.p t 2 + 200 * D.bill t := by
  have hw := D.waited ht 3 (.inr (.inl rfl))
  simp only [waitPay] at hw
  have hh (i) := mul_nonneg (D.unit t 0).1 (D.unit t i).1
  linarith only [hw, hh 1, hh 2, D.first_quiet he ht ha, (D.unit t 4).1,
    mul_le_mul_of_nonneg_right (D.peak_bound he ht).le (D.unit t 4).1]

lemma compare_four (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (ha : 1 / 100 ≤ D.v t 1) :
    D.p t 2 ≤ (1 - D.q t) * D.v (t + 1) 4 - D.v t 4 +
      D.p t 4 + 4 * D.p t 3 + 3 * D.p t 0 + 400 * D.bill t := by
  have hw := D.paid ht 4
  simp only [forecast, waitPay, quitPay] at hw
  have h (i) := sub_nonneg.mpr (D.unit t i).2
  have hb := (mul_le_of_le_one_right (h 4) (sub_le_self 1 (D.unit t 0).1)).trans
    (sub_le_self _ (D.unit t 4).1)
  have hu (i) := mul_le_mul_of_nonneg_right hb (D.unit t i).1
  linarith only [hw, D.first_quiet he ht ha, hu 1, hu 3, mul_nonneg (D.unit t 0).1 (D.unit t 4).1,
    mul_le_mul_of_nonneg_left (D.unit t 2).2 (D.unit t 0).1,
    mul_le_mul_of_nonneg_left (D.unit t 2).2 (D.unit t 4).1,
    mul_nonneg (mul_nonneg (D.unit t 0).1 (D.unit t 4).1) (D.unit t 2).1]

lemma combine (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (ha : 1 / 100 ≤ D.v t 1) :
    65 / 100 * D.p t 3 ≤ (1 - D.q t) * D.potential (t + 1) - D.potential t +
      D.debit t / 1000 := by
  unfold potential
  linarith only [D.compare_two he ht ha, D.compare_three he ht ha, D.compare_four he ht ha,
    D.debit_bill ht, D.bill_nn ht, (D.unit t 0).1, (D.unit t 3).1, (D.unit t 4).1]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
