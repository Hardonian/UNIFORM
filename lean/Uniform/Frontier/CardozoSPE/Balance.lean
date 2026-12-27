/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Signs
public import Uniform.Frontier.CardozoSPE.Blocks

/-! # Positive weights for the three backward moves -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

variable {j k l : I} {v : I → ℝ}

structure Balance (Q : QuittingGame I) (j k l : I) (a b c : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  first : b * gain Q j k + c * gain Q j l = 0
  third : a * gain Q l j + b * gain Q l k = 0
  second : 0 < a * gain Q k j + c * gain Q k l

theorem Signs.balance (S : Signs Q j k l) (H : Weights Q v) :
    ∃ a b c, Balance Q j k l a b c := by
  let a := v j
  let b := (a * gain Q l j) / (-gain Q l k)
  let c := (b * gain Q j k) / (-gain Q j l)
  have ha : 0 < a := H.pos j S.first
  have hb : 0 < b := div_pos (mul_pos ha S.b) (neg_pos.mpr S.c)
  have hc : 0 < c := div_pos (mul_pos hb S.d) (neg_pos.mpr S.e)
  have h₁ : b * gain Q j k + c * gain Q j l = 0 := by
    have h : c * (-gain Q j l) = b * gain Q j k :=
      div_mul_cancel₀ _ (neg_pos.mpr S.e).ne'
    linarith
  have h₂ : a * gain Q l j + b * gain Q l k = 0 := by
    have h : b * (-gain Q l k) = a * gain Q l j :=
      div_mul_cancel₀ _ (neg_pos.mpr S.c).ne'
    linarith
  refine ⟨a, b, c, ha, hb, hc, h₁, h₂, ?_⟩
  have hj := H.nonneg j S.first
  have hk := H.nonneg k S.second
  have hl := H.nonneg l S.third
  rw [S.sum H, gain_self, mul_zero] at hj hk hl
  change 0 ≤ a * _ + _ + _ at hl hk
  have hkb : v k ≤ b := by
    apply le_of_mul_le_mul_right _ (neg_pos.mpr S.c)
    linarith only [hl, h₂]
  have hlc : v l ≤ c := by
    apply le_of_mul_le_mul_right _ (neg_pos.mpr S.e)
    linarith only [hj, h₁, mul_le_mul_of_nonneg_right hkb S.d.le]
  by_contra! hn
  have el : v l = c := hlc.eq_of_not_lt fun h => by
    linarith only [hk, hn, mul_lt_mul_of_pos_right h S.f]
  have ek : v k = b := hkb.eq_of_not_lt fun h => by
    rw [el] at hj
    linarith only [hj, h₁, mul_lt_mul_of_pos_right h S.d]
  obtain ⟨i, hi, h⟩ := H.strict
  rw [S.sum H, ek, el] at h
  change 0 < a * _ + _ + _ at h
  by_cases hij : i = j
  · subst i; rw [gain_self] at h; linarith only [h, h₁]
  by_cases hik : i = k
  · subst i; rw [gain_self] at h; linarith only [h, hn]
  by_cases hil : i = l
  · subst i; rw [gain_self] at h; linarith only [h, h₂]
  exact S.outside i hij hik hil hi

variable {a b c z : ℝ}

def bary (Q : QuittingGame I) (j k l : I) (a b c : ℝ) (i : I) :=
  (a * soloValue Q j i + b * soloValue Q k i + c * soloValue Q l i) / (a + b + c)

lemma bary_bound (Q : QuittingGame I) (j k l : I) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (i : I) : |bary Q j k l a b c i| ≤ Q.toStochasticGame.payoffBound := by
  rw [bary, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have h (r : I) (u : ℝ) (hu : 0 < u) :=
    abs_le.mp (show |u * soloValue Q r i| ≤ u * Q.toStochasticGame.payoffBound by
      rw [abs_mul, abs_of_pos hu]; exact mul_le_mul_of_nonneg_left (solo_bound Q r i) hu.le)
  constructor <;> linarith [h j a ha, h k b hb, h l c hc]

lemma prepend_bound (j : I) (ha : 0 < a) (hz : 0 < z) (i : I)
    (h : |v i| ≤ Q.toStochasticGame.payoffBound) :
    |prepend Q j a z v i| ≤ Q.toStochasticGame.payoffBound := by
  rw [prepend, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  obtain ⟨h₃, h₄⟩ := abs_le.mp (solo_bound Q j i)
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ hz.le, mul_le_mul_of_nonneg_left h₂ hz.le,
    mul_le_mul_of_nonneg_left h₃ ha.le, mul_le_mul_of_nonneg_left h₄ ha.le]

lemma prepend_gain (Q : QuittingGame I) (v : I → ℝ) (j : I) (ha : 0 < a) (hz : 0 < z) (i : I) :
    (z + a) * (prepend Q j a z v i - soloValue Q i i) =
      z * (v i - soloValue Q i i) + a * gain Q i j := by
  rw [mul_sub, prepend, mul_div_cancel₀ _ (by positivity), gain]
  ring

lemma bary_gain (Q : QuittingGame I) (j k l : I) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (i : I) :
    (a + b + c) * (bary Q j k l a b c i - soloValue Q i i) =
      a * gain Q i j + b * gain Q i k + c * gain Q i l := by
  rw [mul_sub, bary, mul_div_cancel₀ _ (by positivity)]
  unfold gain
  ring


end Uniform.Frontier.CardozoQuittingSPE2026
