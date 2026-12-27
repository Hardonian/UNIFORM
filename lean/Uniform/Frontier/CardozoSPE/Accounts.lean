/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Columns

/-! # Payoff and deviation differences across adjacent cuts -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

lemma unit (t : ℕ) (i) : D.p t i ∈ Set.Icc (0 : ℝ) 1 := rate_mem _ _

lemma joint (t) : D.q t = exitMass (D.p t) := by
  unfold q exitMass p
  rw [← survival, sub_sub_cancel]

lemma survive (t) : 0 ≤ 1 - D.q t := sub_nonneg.mpr (hazard_le_one ..)

lemma paid (ht : t < D.n) (i) :
    D.v t i = forecast (D.p t) i 0 + (1 - D.q t) * D.v (t + 1) i := by
  rw [D.step t ht, p, ← evaluate, advance, advance, mul_zero, add_zero]
  rfl

lemma before (ht : t ≤ D.n) (i) (h : i = 1 ∨ i = 3 ∨ i = 4) : 0 ≤ D.u t i := by
  suffices ∀ s < D.n, 0 ≤ D.u s i by
    rcases ht.eq_or_lt with he | hl
    · rw [he, D.cu]; exact this _ D.length
    · exact this _ hl
  intro s hs
  apply le_trans _ (D.stop hs i)
  rcases h with rfl | rfl | rfl
  · exact (D.unit s 0).1
  · exact add_nonneg (D.unit s 0).1 (mul_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (D.unit s 0).2)) (D.unit s 4).1)
  · exact (D.unit s 0).1

lemma waited (ht : t < D.n) (i) (hi : i = 1 ∨ i = 3 ∨ i = 4) :
    waitPay (D.p t) i 0 + (1 - D.q t) * D.u (t + 1) i ≤ D.u t i := by
  rw [p, ← evaluate_wait, advance, mul_zero, add_zero]
  refine le_trans ?_ (D.cap t ht i false)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (rival_le_hazard fiveGame (D.row t) i) _) (D.before ht i hi))

lemma wait_floor (ht : t < D.n) (i) (hi : i = 1 ∨ i = 3 ∨ i = 4) :
    waitPay (D.p t) i 0 ≤ D.u t i :=
  (le_add_of_nonneg_right (mul_nonneg (D.survive _) (D.before ht i hi))).trans (D.waited ht i hi)

lemma bound_zero : ∀ t ≤ D.n, D.v t 0 ≤ 101 / 100 := by
  have h := D.lower (fun t => 101 / 100 - D.v t 0) (by rw [D.cv]) (by
    intro t ht
    have hh := (all_columns _ (D.unit t)).2.2.2.2.2
    change 100 * forecast _ _ _ ≤ 101 * exitMass _ at hh
    rw [← D.joint] at hh
    linarith only [D.paid ht 0, hh])
  exact fun t ht => sub_nonneg.mp (h t ht)

def Covers (i : Player) : Prop :=
  ∀ t < D.n, D.p t i + (1 - D.q t) * (100000 * D.d (t + 1) i) ≤ 100000 * D.d t i

lemma covers_of_gap (i) (h : ∀ t < D.n, 1 / 100000 ≤ D.u t i - quitPay (D.p t) i) :
    D.Covers i := by
  intro t ht
  linarith only [D.budget ht i, mul_le_mul_of_nonneg_left (h t ht) (D.unit t i).1]

lemma tiny {i} (h : D.Covers i) (ht : t < D.n) : D.p t i ≤ 100000 * δ := by
  have hz := mul_nonneg (D.survive t) (D.atCut ht i).1
  linarith only [h t ht, hz, (D.atCut ht.le i).2]

lemma low_degree (ht : t < D.n) (h : 99 / 100 ≤ D.p t 0)
    (he : δ ≤ 1 / 10 ^ 15) : 1 / 300 ≤ (1 - D.p t 1) * (1 - D.p t 3) * (1 - D.p t 4) := by
  have h₀ := sub_nonneg.mpr (D.unit t 0).2
  have h₁ := D.wait_floor ht 1 (.inl rfl)
  have h₃ := D.wait_floor ht 3 (.inr (.inl rfl))
  have h₄ := D.wait_floor ht 4 (.inr (.inr rfl))
  change (1 - D.p t 0) * (_ * 0 + (4 * _ + 2 * _ - _)) + _ ≤ _ at h₁
  change (1 - D.p t 0) * (_ * 0 + (4 * _ - _ - _)) + _ ≤ _ at h₃
  change (1 - D.p t 0) * (_ * 0 + (2 * _ + 4 * _ - _)) + _ ≤ _ at h₄
  have a (i) := mul_nonneg h₀ (D.unit t i).1
  have b (i) := mul_le_mul_of_nonneg_left (D.unit t i).2 h₀
  have small (i) (hi : 1 / 2 ≤ D.u t i - quitPay (D.p t) i) : 9 / 10 ≤ 1 - D.p t i := by
    have hz := mul_nonneg (D.survive t) (D.atCut ht i).1
    linarith only [D.budget ht i, hz, (D.atCut ht.le i).2, he,
      mul_le_mul_of_nonneg_left hi (D.unit t i).1]
  have s₁ := small 1 (by change _ ≤ _ - D.p t 0; linarith only [h₁, h, a 2, a 3, b 4])
  have s₃ := small 3 (by
    change _ ≤ _ - (D.p t 0 + 8 * (1 - D.p t 0) * D.p t 4)
    linarith only [h₃, h, b 4, b 1, b 2])
  have s₄ := small 4 (by change _ ≤ _ - D.p t 0; linarith only [h₄, h, a 1, a 3, b 2])
  calc
    _ ≤ (9 / 10 : ℝ) * (9 / 10) * (9 / 10) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul s₁ s₃ (by norm_num) (sub_nonneg.mpr (D.unit t 1).2))
      s₄ (by norm_num) (mul_nonneg (sub_nonneg.mpr (D.unit t 1).2)
        (sub_nonneg.mpr (D.unit t 3).2))

lemma opponents_wait (ht : t < D.n) (he : δ ≤ 1 / 10 ^ 15) :
    1 / 300 ≤ (1 - D.p t 1) * (1 - D.p t 3) * (1 - D.p t 4) := by
  by_contra! hn
  have a (i) := sub_nonneg.mpr (D.unit t i).2
  have ha : 0 ≤ waitAll (D.p t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (a _) (a _)) (a _)) (a _)
  have hb : waitAll (D.p t) < 1 / 300 := by
    unfold waitAll
    linarith only [hn, mul_nonneg (mul_nonneg (mul_nonneg (a 1) (a 3)) (a 4)) (D.unit t 2).1]
  have hg : 1 / 200 ≤ quitPay (D.p t) 0 - waitPay (D.p t) 0 (D.v (t + 1) 0) := by
    simp only [quitPay, waitPay]
    linarith only [hb, mul_le_mul_of_nonneg_left (D.bound_zero _ ht) ha]
  have hv := D.step t ht 0
  rw [evaluate] at hv
  change D.v t 0 = forecast (D.p t) 0 _ at hv
  unfold forecast at hv
  have hs := D.stop ht 0
  apply hn.not_ge
  apply D.low_degree ht _ he
  linarith only [hs, hv, (D.slack t ht 0).2, he, mul_le_mul_of_nonneg_left hg (a 0)]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
