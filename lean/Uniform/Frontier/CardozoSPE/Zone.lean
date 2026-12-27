/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Motion

/-! # Incentives when the third payoff is small and the fourth is large -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

def Zone (s) := D.v s 3 ≤ 2 / 1000 ∧ 7 / 1000 ≤ D.v s 4

lemma zone_rates (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (hz : D.Zone (t + 1)) :
    D.p t 1 + D.p t 2 + 4 * D.p t 4 ≤ 4 / 1000 := by
  have hw := D.quit_wait he ht 3
  simp only [waitPay, quitPay] at hw
  have h := D.product_bounds t 1 2 4
  have hx := (mul_le_mul_of_nonneg_left hz.1 h.1).trans (mul_le_of_le_one_left (by norm_num) h.2.1)
  have ha (i) := mul_le_mul_of_nonneg_right (D.peak_bound he ht).le (D.unit t i).1
  linarith only [hw, hx, ha 1, ha 2, ha 4, D.peak_bound he ht, he]

lemma zone_four (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (hz : D.Zone (t + 1)) :
    D.p t 4 ≤ 1000 * D.bill t ∧ 2 / 1000 ≤ D.v t 4 := by
  have hy : 2 / 1000 ≤ D.v t 4 := by
    have hh := le_min hz.2 (by norm_num : (7 : ℝ) / 1000 ≤ 15 / 1000)
    linarith only [hh, D.loss_four he ht, D.zone_rates he ht hz, D.bill_le he ht,
      (D.unit t 1).1, (D.unit t 4).1]
  have ha : 1 / 1000 ≤ D.u t 4 - quitPay (D.p t) 4 := by
    change _ ≤ _ - D.p t 0
    linarith only [hy, (D.slack t ht 4).1, D.peak_bound he ht]
  exact ⟨by linarith only [D.bill_cap ht 4, mul_le_mul_of_nonneg_left ha (D.unit t 4).1], hy⟩

lemma zone_zero (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (hz : D.Zone (t + 1))
    (hx : D.v (t + 1) 2 ≤ 18 / 10000) : D.p t 0 ≤ 10000 * D.bill t := by
  have hl := D.link he (H := 1 / 10000) (fun _ hs => (D.peak_bound he hs).le) (by norm_num)
    (t + 1) ht
  have h₀ : 3 / 10000 ≤ D.u (t + 1) 0 := by linarith only [hl, hx, hz.2]
  have hm : D.m t ≤ 8 / 1000 := by
    have hu := D.union_bound t
    change D.m t ≤ D.p t 1 + D.p t 2 + D.p t 3 + D.p t 4 at hu
    linarith only [hu, D.change_two he ht, D.beta he ht.le, D.zone_rates he ht hz,
      D.peak_bound he ht, D.bill_le he ht, hx, (D.unit t 2).1, (D.unit t 4).1]
  have hw := D.wait_actual ht 0
  have hg : 1 / 10000 ≤ D.u t 0 - quitPay (D.p t) 0 := by
    simp only [waitPay, quitPay] at hw ⊢
    unfold m at hm
    linarith only [hw, hm, mul_le_mul_of_nonneg_left h₀ (D.mass_nonneg t)]
  linarith only [D.bill_cap ht 0, mul_le_mul_of_nonneg_left hg (D.unit t 0).1]

lemma zone_low (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (hz : D.Zone (t + 1))
    (hy : 1 / 1000 < D.v t 3) :
    D.v t 1 < 3 / 100000 ∨ D.p t 0 ≤ 10000 * D.bill t := by
  by_cases hx : D.v (t + 1) 2 ≤ 18 / 10000
  · exact .inr (D.zone_zero he ht hz hx)
  have hp : D.p t 3 ≤ 1 / 10000 := by
    by_contra! h
    have hc := D.stop_close he ht 3 (by linarith only [h])
    simp only [quitPay] at hc
    linarith only [hc, (D.slack t ht 3).1, hy, D.peak_bound he ht, (D.zone_four he ht hz).1,
      D.bill_le he ht, mul_nonneg (D.unit t 0).1 (D.unit t 4).1]
  have hu : 3 / 100000 ≤ D.u t 2 := by
    have hw := D.wait ht 2
    simp only [waitPay] at hw
    have hn (i) := sub_nonneg.mpr (D.unit t i).2
    have ha (i) := mul_nonneg (hn 0) (D.unit t i).1
    have hb := mul_nonneg (mul_nonneg (mul_nonneg (hn 1) (hn 3)) (hn 4)) (D.unit t 0).1
    linarith only [hw, D.lower_move t 1 3 4 (by norm_num) (le_of_not_ge hx), hb, ha 1, ha 4,
      D.zone_rates he ht hz, (D.unit t 2).1, (D.unit t 4).1, hp, (D.unit t 0).1,
      mul_nonneg (D.unit t 0).1 (D.unit t 3).1]
  left
  obtain ⟨i, hi, hl⟩ := D.low_cut he ht.le
  fin_cases i
  · exact (hi rfl).elim
  · exact lt_of_le_of_lt (D.slack t ht 1).1 hl
  · exact (hl.not_ge hu).elim
  · linarith! only [hl, hy, (D.slack t ht 3).1]
  · linarith! only [hl, (D.zone_four he ht hz).2, (D.slack t ht 4).1]

lemma zone_one (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (hy : 11 / 100000 < D.v t 1) :
    D.p t 1 ≤ 100000 * D.bill t := by
  have ha : 1 / 100000 ≤ D.u t 1 - quitPay (D.p t) 1 := by
    change _ ≤ _ - D.p t 0
    linarith only [hy, (D.slack t ht 1).1, D.peak_bound he ht]
  linarith only [D.bill_cap ht 1, mul_le_mul_of_nonneg_left ha (D.unit t 1).1]

lemma zone_two (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hx : 8 / 10000 ≤ D.v (t + 1) 2) : D.p t 2 ≤ 1000000 * D.bill t := by
  have ha := D.opponents_wait ht (by linarith only [he])
  have hb : 7 / 10000 ≤ (1 - D.p t 0) * D.v (t + 1) 2 + D.p t 0 / 200 := by
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (D.unit t 0).2), (D.unit t 0).1]
  have hw := D.wait ht 2
  have hg : 1 / 1000000 ≤ D.u t 2 - quitPay (D.p t) 2 := by
    simp only [waitPay, quitPay] at hw ⊢
    linarith only [hw, mul_le_mul ha hb (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 300).trans ha)]
  linarith only [D.bill_cap ht 2, mul_le_mul_of_nonneg_left hg (D.unit t 2).1]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
