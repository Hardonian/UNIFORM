/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Limit

/-! # The three remaining columns form a directed cycle -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Finset

variable {v : I → ℝ} {i j k l : I}

lemma harmless_iff (Q : QuittingGame I) (j : I) :
    Harmless Q j ↔ ∀ i, 0 ≤ gain Q i j := by
  simp only [Harmless, gain, sub_nonneg, soloValue, Rat.cast_le]

lemma harms (h : ¬Harmless Q j) : ∃ i ∈ hurt Q, i ≠ j ∧ gain Q i j < 0 := by
  rw [harmless_iff] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, ⟨j, hi⟩, by rintro rfl; rw [gain_self] at hi; exact lt_irrefl _ hi, hi⟩

lemma Weights.compensates (H : Weights Q v) (hi : i ∈ hurt Q)
    (hj : j ∈ hurt Q) (h : gain Q i j < 0) : ∃ k ∈ hurt Q, 0 < gain Q i k := by
  by_contra! hn
  apply (H.nonneg i hi).not_gt
  apply sum_neg'
  · intro k _
    by_cases hk : k ∈ hurt Q
    · exact mul_nonpos_of_nonneg_of_nonpos (H.pos k hk).le (hn k hk)
    rw [H.zero k hk, zero_mul]
  · exact ⟨j, mem_univ _, mul_neg_of_pos_of_neg (H.pos j hj) h⟩

structure Signs (Q : QuittingGame I) (j k l : I) : Prop where
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l
  first : j ∈ hurt Q
  second : k ∈ hurt Q
  third : l ∈ hurt Q
  outside : ∀ i, i ≠ j → i ≠ k → i ≠ l → i ∉ hurt Q
  a : gain Q k j < 0
  b : 0 < gain Q l j
  c : gain Q l k < 0
  d : 0 < gain Q j k
  e : gain Q j l < 0
  f : 0 < gain Q k l

lemma three_signs (hc : Fintype.card I ≤ 4) (hh : ∃ i, Harmless Q i)
    (ha : ∀ i ∈ hurt Q, ¬ Harmless Q i) (H : Weights Q v) : ∃ j k l, Signs Q j k l := by
  obtain ⟨j, hj, _⟩ := H.strict
  obtain ⟨k, hk, hkj, h₁⟩ := harms (ha j hj)
  obtain ⟨l, hl, h₂⟩ := H.compensates hk hj h₁
  have hlj : l ≠ j := by rintro rfl; exact h₁.not_ge h₂.le
  have hlk : l ≠ k := by rintro rfl; rw [gain_self] at h₂; exact lt_irrefl _ h₂
  obtain ⟨m, hm⟩ := hh
  have hZ (i) (hi : i ∈ hurt Q) (hne : i ≠ j) (hne' : i ≠ k) (hne'' : i ≠ l) : False := by
    have hd (a) (h : a ∈ hurt Q) : a ≠ m := by rintro rfl; exact ha _ h hm
    have he : ({i, l, k, j, m} : Finset I).card = 5 := by
      simp [hne, hne', hne'', hlj, hlk, hkj, hd i hi, hd j hj, hd k hk, hd l hl]
    have := card_le_univ ({i, l, k, j, m} : Finset I)
    omega
  have h₃ : gain Q j l < 0 := by
    obtain ⟨i, hi, hil, hh⟩ := harms (ha l hl)
    by_cases hij : i = j
    · exact hij ▸ hh
    by_cases hik : i = k
    · subst i; exact (hh.not_ge h₂.le).elim
    exact (hZ i hi hij hik hil).elim
  have h₄ : 0 < gain Q j k := by
    obtain ⟨i, hi, hh⟩ := H.compensates hj hl h₃
    by_cases hik : i = k
    · exact hik ▸ hh
    by_cases hij : i = j
    · subst i; rw [gain_self] at hh; exact (lt_irrefl _ hh).elim
    by_cases hil : i = l
    · subst i; exact (h₃.not_ge hh.le).elim
    exact (hZ i hi hij hik hil).elim
  have h₅ : gain Q l k < 0 := by
    obtain ⟨i, hi, hik, hh⟩ := harms (ha k hk)
    by_cases hil : i = l
    · exact hil ▸ hh
    by_cases hij : i = j
    · subst i; exact (hh.not_ge h₄.le).elim
    exact (hZ i hi hij hik hil).elim
  have h₆ : 0 < gain Q l j := by
    obtain ⟨i, hi, hh⟩ := H.compensates hl hk h₅
    by_cases hij : i = j
    · exact hij ▸ hh
    by_cases hil : i = l
    · subst i; rw [gain_self] at hh; exact (lt_irrefl _ hh).elim
    by_cases hik : i = k
    · subst i; exact (h₅.not_ge hh.le).elim
    exact (hZ i hi hij hik hil).elim
  exact ⟨j, k, l, hkj.symm, hlj.symm, hlk.symm, hj, hk, hl, fun i h h' h'' hi =>
    hZ i hi h h' h'', h₁, h₆, h₅, h₄, h₃, h₂⟩

lemma Signs.sum (S : Signs Q j k l) (H : Weights Q v) (i : I) :
    linearGain Q v i = v j * gain Q i j + v k * gain Q i k + v l * gain Q i l := by
  have h : linearGain Q v i = ∑ r ∈ ({j, k, l} : Finset I), v r * gain Q i r := by
    symm
    apply sum_subset (subset_univ _)
    intro r _ hr
    simp only [mem_insert, mem_singleton, not_or] at hr
    rw [H.zero r (S.outside r hr.1 hr.2.1 hr.2.2), zero_mul]
  simp [h, S.jk, S.jl, S.kl, add_assoc]


end Uniform.Frontier.CardozoQuittingSPE2026
