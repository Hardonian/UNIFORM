/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Charge

/-! # Coordinate estimates for prepending one date -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

lemma product_bounds (t) (i j k : Player) :
    let O := (1 - D.p t 0) * (1 - D.p t i) * (1 - D.p t j) * (1 - D.p t k)
    0 ≤ O ∧ O ≤ 1 ∧ 1 - O ≤ D.p t 0 + D.p t i + D.p t j + D.p t k := by
  intro O
  have h (r) := sub_nonneg.mpr (D.unit t r).2
  have l (r) := sub_le_self 1 (D.unit t r).1
  have ha := (mul_le_of_le_one_right (h 0) (l i)).trans (l 0)
  have hb := (mul_le_of_le_one_right (mul_nonneg (h 0) (h i)) (l j)).trans ha
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (h _) (h _)) (h _)) (h _),
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (h 0) (h i)) (h j)) (l k)).trans hb,
    by unfold O; linarith only [mul_le_mul_of_nonneg_right (l 0) (D.unit t i).1,
      mul_le_mul_of_nonneg_right ha (D.unit t j).1, mul_le_mul_of_nonneg_right hb (D.unit t k).1]⟩

lemma lower_move (t) (i j k : Player) {x c : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) :
    c - c * (D.p t 0 + D.p t i + D.p t j + D.p t k) ≤
      (1 - D.p t 0) * (1 - D.p t i) * (1 - D.p t j) * (1 - D.p t k) * x := by
  obtain ⟨ha, _, hb⟩ := D.product_bounds t i j k
  linarith only [mul_le_mul_of_nonneg_left hb hc, mul_le_mul_of_nonneg_left hx ha]

lemma lower_move' (t) (i j k : Player) {x c : ℝ} (hc : 0 ≤ c) (hx : x ≤ c) :
    x - c * (D.p t 0 + D.p t i + D.p t j + D.p t k) ≤
      (1 - D.p t 0) * (1 - D.p t i) * (1 - D.p t j) * (1 - D.p t k) * x := by
  obtain ⟨_, ha, hb⟩ := D.product_bounds t i j k
  linarith only [mul_le_mul_of_nonneg_left hb hc,
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha)]

lemma upper_move (t) (i j k : Player) {x c : ℝ} (hc : 0 ≤ c) (hx : -c ≤ x) :
    (1 - D.p t 0) * (1 - D.p t i) * (1 - D.p t j) * (1 - D.p t k) * x ≤
      x + c * (D.p t 0 + D.p t i + D.p t j + D.p t k) := by
  obtain ⟨_, ha, hb⟩ := D.product_bounds t i j k
  linarith only [mul_le_mul_of_nonneg_left hb hc,
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha)]

lemma loss_four (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) :
    min (D.v (t + 1) 4) (15 / 1000) - 102 / 100 * D.p t 2 - 300 * D.bill t ≤ D.v t 4 := by
  have h := (abs_le.mp (D.toll he ht 4)).1
  simp only [waitPay] at h
  have hh := D.peak_bound he ht
  have ha (i) := mul_le_mul_of_nonneg_right hh.le (D.unit t i).1
  have hb : min (D.v (t + 1) 4) (15 / 1000) -
      15 / 1000 * (D.p t 0 + D.p t 1 + D.p t 2 + D.p t 3) ≤
      (1 - D.p t 0) * (1 - D.p t 1) * (1 - D.p t 2) * (1 - D.p t 3) * D.v (t + 1) 4 :=
    (D.lower_move' t 1 2 3 (by norm_num : (0 : ℝ) ≤ 15 / 1000) (min_le_right ..)).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) (D.product_bounds t 1 2 3).1)
  linarith only [h, ha 1, ha 3, hb, (D.unit t 0).1, (D.unit t 1).1, (D.unit t 2).1,
    (D.unit t 3).1, mul_nonneg (D.unit t 0).1 (D.unit t 2).1]

lemma rise_one (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) :
    min (D.v (t + 1) 1) 1 + D.p t 0 - 3 * D.p t 4 - 300 * D.bill t ≤ D.v t 1 := by
  have h := (abs_le.mp (D.toll he ht 1)).1
  simp only [waitPay] at h
  have ha (i) := mul_le_mul_of_nonneg_right (D.peak_bound he ht).le (D.unit t i).1
  have hb := (D.lower_move' t 2 3 4 (by norm_num : (0 : ℝ) ≤ 1)
    (min_le_right (D.v (t + 1) 1) 1)).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) (D.product_bounds t 2 3 4).1)
  linarith only [h, ha 2, ha 3, hb, (D.unit t 2).1, (D.unit t 3).1, (D.unit t 4).1,
    mul_nonneg (D.unit t 0).1 (D.unit t 4).1]

lemma change_three (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (hl : D.v (t + 1) 3 ≤ 2 / 1000) :
    19 * D.p t 0 - 2 * (D.p t 1 + D.p t 2) - 300 * D.bill t ≤
      D.v t 3 - D.v (t + 1) 3 ∧
    D.v t 3 - D.v (t + 1) 3 ≤ 20 * D.p t 0 + 4 * D.p t 4 -
      99 / 100 * (D.p t 1 + D.p t 2) + 304 * D.bill t := by
  have h := abs_le.mp (D.toll he ht 3)
  simp only [waitPay] at h
  have ha (i) := mul_le_mul_of_nonneg_right (D.peak_bound he ht).le (D.unit t i).1
  have hb (i) := mul_nonneg (D.unit t 0).1 (D.unit t i).1
  constructor
  · linarith only [h.1, D.lower_move' t 1 2 4 (by norm_num) hl, hb 1, hb 2, ha 4,
      (D.unit t 0).1, (D.unit t 1).1, (D.unit t 2).1, (D.unit t 4).1]
  · have hu := D.upper_move t 1 2 4 D.nonneg_delta (D.ordinary_lower ht 3 (.inr (.inl rfl)))
    linarith only [h.2, hu, ha 1, ha 2, hb 4, (D.unit t 1).1, (D.unit t 2).1,
      D.rate_cost ht 0, D.rate_cost ht 1, D.rate_cost ht 2, D.rate_cost ht 4]

lemma change_two (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) :
    D.v t 2 - D.v (t + 1) 2 ≤
      3 / 10 * (D.p t 1 + D.p t 4) + 2 * D.p t 0 - 99 / 100 * D.p t 3 + 300 * D.bill t := by
  have h := (abs_le.mp (D.toll he ht 2)).2
  simp only [waitPay] at h
  have hu := D.upper_move t 1 3 4 (by norm_num : (0 : ℝ) ≤ 1 / 100000) (by
    simpa only [neg_div] using D.beta he ht)
  have hn (i) := sub_nonneg.mpr (D.unit t i).2
  have hw (i) := sub_le_self 1 (D.unit t i).1
  have hl := (mul_le_of_le_one_right (mul_nonneg (hn 1) (hn 3)) (hw 4)).trans
    ((mul_le_of_le_one_right (hn 1) (hw 3)).trans (hw 1))
  have hb (i) := mul_nonneg (D.unit t 0).1 (D.unit t i).1
  linarith only [h, hu, mul_le_mul_of_nonneg_right hl (D.unit t 0).1,
    mul_le_mul_of_nonneg_right (D.peak_bound he ht).le (D.unit t 3).1, hb 1, hb 4,
    (D.unit t 0).1, (D.unit t 1).1, (D.unit t 3).1, (D.unit t 4).1]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
