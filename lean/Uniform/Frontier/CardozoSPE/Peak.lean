/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Link

/-! # Consequences of a large quit probability for player zero -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

lemma stop_close (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (i)
    (h : 1 / 10 ^ 6 ≤ D.p t i) : D.u t i ≤ quitPay (D.p t) i + 1 / 10 ^ 20 := by
  by_contra! hn
  linarith only [D.premium_cap ht i, he, h, mul_le_mul_of_nonneg_left
    (show 1 / 10 ^ 20 ≤ D.u t i - quitPay (D.p t) i by linarith) (D.unit t i).1]

lemma high_forces_three (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) :
    D.p t 0 / 2 + (D.p t 1 + D.p t 4) / 4 ≤ D.p t 3 := by
  have hu : D.u t 2 < 3 / 100000 := by
    obtain ⟨i, hi, h⟩ := D.low_cut he ht.le
    have hs := D.stop ht i
    fin_cases i
    · exact (hi rfl).elim
    · change D.p t 0 ≤ _ at hs; linarith only [hs, h, hh]
    · exact h
    · change D.p t 0 + 8 * (1 - D.p t 0) * D.p t 4 ≤ _ at hs
      linarith only [hs, hh, h, mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) (D.unit t 4).1]
    · change D.p t 0 ≤ _ at hs; linarith only [hs, h, hh]
  have hs := D.stop ht 2
  simp only [quitPay] at hs
  by_contra! hn
  have hg := mul_le_mul_of_nonneg_left hn.le (sub_nonneg.mpr (D.unit t 0).2)
  linarith only [hg, hs, hu, hh, sq_nonneg (D.p t 0)]

lemma high_collision (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) :
    1000000 * D.p t 3 * D.p t 4 ≤ 101 / 100 * D.m t + 1 / 10 ^ 18 := by
  have hw := D.stop_close he ht 0 (by linarith only [hh])
  simp only [quitPay] at hw
  unfold m
  linarith only [hw, (D.slack t ht 0).1, D.zero_lower he ht.le]

lemma high_four (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) : D.p t 4 ≤ 21 / 1000 * D.m t := by
  have h := D.high_forces_three he ht hh
  have hp : 1 / 20000 ≤ D.p t 3 := by linarith only [h, hh, (D.unit t 1).1, (D.unit t 4).1]
  have hm : D.p t 3 ≤ D.m t := D.rival_bound t 3 (by decide)
  linarith only [D.high_collision he ht hh, hm, hp, mul_le_mul_of_nonneg_right hp (D.unit t 4).1]

lemma high_one (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) : D.p t 1 ≤ 1 / 10 ^ 10 := by
  have hs := D.high_forces_three he ht hh
  have hm := D.union_bound t
  change D.m t ≤ D.p t 1 + D.p t 2 + D.p t 3 + D.p t 4 at hm
  have ha : 0 ≤ 4 * D.p t 2 + 2 * D.p t 3 - D.p t 4 := by
    linarith only [hs, hm, D.high_four he ht hh, (D.unit t 2).1,
      (D.unit t 1).1, (D.unit t 4).1, hh]
  have hw := D.wait_floor ht 1 (.inl rfl)
  simp only [waitPay, mul_zero, zero_add] at hw
  have hg : 1 / 10000 ≤ D.u t 1 - D.p t 0 := by
    linarith only [hw, hh, mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) ha]
  have h := D.premium_cap ht 1
  change D.p t 1 * (D.u t 1 - D.p t 0) ≤ δ at h
  linarith only [h, he, mul_le_mul_of_nonneg_left hg (D.unit t 1).1]

lemma high_pressure (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) :
    18 * D.p t 0 ≤ D.p t 2 + 4 * D.p t 4 := by
  have h₃ := D.high_forces_three he ht hh
  have hw := D.wait_floor ht 3 (.inr (.inl rfl))
  have hc := D.stop_close he ht 3 (by
    linarith only [h₃, hh, (D.unit t 1).1, (D.unit t 4).1])
  simp only [waitPay, quitPay] at hw hc
  have h (i) := mul_nonneg (D.unit t 0).1 (D.unit t i).1
  linarith only [hw, hc, h 1, h 2, h 4, D.high_one he ht hh, hh]

lemma high_two (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) : D.p t 0 ≤ D.p t 2 := by
  by_contra! hn
  have ha := D.high_pressure he ht hh
  have hb := D.high_forces_three he ht hh
  have hm := D.union_bound t
  change D.m t ≤ D.p t 1 + D.p t 2 + D.p t 3 + D.p t 4 at hm
  have hp : 4 / 10000 ≤ D.p t 4 := by linarith only [ha, hn, hh]
  linarith only [hp, hm, ha, hb, hn, hh, (D.unit t 1).1, D.high_collision he ht hh,
    mul_le_mul_of_nonneg_left hp (D.unit t 3).1]

lemma high_fraction (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) : D.p t 0 ≤ 61 / 1000 * D.m t := by
  have ha : D.p t 2 ≤ D.m t := D.rival_bound t 2 (by decide)
  linarith only [ha, D.high_pressure he ht hh, D.high_four he ht hh, D.m_nn t]

lemma high_input (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) : D.v (t + 1) 2 ≤ 0 := by
  have hc := D.stop_close he ht 2 (by linarith only [D.high_two he ht hh, hh])
  have hw := D.wait ht 2
  simp only [quitPay, waitPay] at hc hw
  have ha := D.opponents_wait ht (by linarith only [he])
  by_contra! hn
  have hb : 1 / 10 ^ 7 ≤ (1 - D.p t 0) * D.v (t + 1) 2 + D.p t 0 / 200 := by
    linarith only [hh, mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) hn.le]
  linarith only [hw, hc, mul_le_mul ha hb (by norm_num)
    ((by norm_num : (0 : ℝ) ≤ 1 / 300).trans ha)]

lemma high_third_bound (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) (hm : ∀ s < D.n, D.p s 0 ≤ D.p t 0) :
    D.p t 3 ≤ 8 / 100 * D.m t := by
  have hc := D.stop_close he ht 2 (by linarith only [D.high_two he ht hh, hh])
  simp only [quitPay] at hc
  have h₀ := D.high_fraction he ht hh
  have h₁ := D.high_one he ht hh
  have h₄ := D.high_four he ht hh
  have h₃ := mul_le_mul_of_nonneg_right
    (show D.p t 0 ≤ 61 / 1000 by linarith only [h₀, D.m_le t]) (D.unit t 3).1
  have h (i) := mul_nonneg (D.unit t 0).1 (D.unit t i).1
  linarith only [hc, D.two_lower he ht.le hm (D.zero_rate he ht), (D.slack t ht 2).1,
    h₀, h₁, h₃, h₄, h 1, h 4, hh]

lemma high_fourth_input (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n)
    (hh : 1 / 10000 ≤ D.p t 0) (hm : ∀ s < D.n, D.p s 0 ≤ D.p t 0) :
    3 / 10 * D.m t ≤ waitAll (D.p t) * D.v (t + 1) 4 := by
  let O := (1 - D.p t 1) * (1 - D.p t 2) * (1 - D.p t 3)
  have hu := D.union_bound t
  change D.m t ≤ D.p t 1 + D.p t 2 + D.p t 3 + D.p t 4 at hu
  have h₀ := D.high_fraction he ht hh
  have h₄ := D.high_four he ht hh
  have h₅ : 2 / 5 * D.m t ≤ O * D.v (t + 1) 4 := by
    have hw := D.quit_wait he ht 4
    simp only [waitPay, quitPay] at hw
    by_contra! hn
    have ha : O * D.v (t + 1) 4 + (2 * D.p t 1 + 4 * D.p t 3 - D.p t 2) ≤
        -(D.m t / 10) := by
      linarith only [hn, hu, h₀, hh, D.high_one he ht hh, D.high_third_bound he ht hh hm, h₄]
    have hb : 9 / 10 ≤ 1 - D.p t 0 := by linarith only [h₀, D.m_le t]
    have hl := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (D.unit t 0).2)
    unfold O at hl
    linarith only [he, hw, hl, mul_le_mul_of_nonneg_right hb (D.m_nn t), h₀, hh]
  have hb : 9 / 10 ≤ 1 - D.p t 4 := by linarith only [h₄, D.m_le t]
  have ha := mul_le_mul h₅ hb (by norm_num)
    ((mul_nonneg (by norm_num) (D.m_nn t)).trans h₅)
  change _ ≤ O * (1 - D.p t 4) * _
  linarith only [ha, D.m_nn t]

theorem peak_bound (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) : D.p t 0 < 1 / 10000 := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range D.n) (fun k => D.p k 0)
    ⟨t, Finset.mem_range.mpr ht⟩
  have hmax (s) (hs : s < D.n) : D.p s 0 ≤ D.p k 0 := hm s (Finset.mem_range.mpr hs)
  replace hk := Finset.mem_range.mp hk
  apply lt_of_le_of_lt (hmax t ht)
  by_contra! hh
  have h₀ := D.high_fraction he hk hh
  have h₄ := D.high_fourth_input he hk hh hmax
  have hu := D.stop_close he hk 0 (by linarith only [hh])
  have hw := D.wait_actual hk 0
  simp only [quitPay, waitPay] at hu hw
  have hz : waitAll (D.p k) * D.u (k + 1) 0 ≤ D.m k / 100 + 1 / 10 ^ 20 := by
    unfold m; linarith only [hu, hw]
  have hb := D.link he hmax (D.zero_rate he hk) (k + 1) hk
  have ha := mul_le_mul_of_nonneg_left
    (show D.v (k + 1) 4 ≤ 10 * D.u (k + 1) 0 + (11 / 10 * D.p k 0 + 1 / 10 ^ 15) by
      linarith only [hb, D.high_input he hk hh]) (D.mass_nonneg k)
  have hl : waitAll (D.p k) ≤ 1 := sub_nonneg.mp (D.m_nn k)
  linarith only [ha, hz, h₀, h₄, hh, mul_le_of_le_one_left
    (show 0 ≤ 11 / 10 * D.p k 0 + 1 / 10 ^ 15 by linarith only [hh]) hl]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
