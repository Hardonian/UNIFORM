/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Balance

/-! # Closing the periodic construction for at most four players -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

variable {j k l : I} {a b c : ℝ}

lemma bary_returns (Q : QuittingGame I) (j k l : I) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) {z : ℝ} (hz : 0 < z) :
    let v := bary Q j k l a b c
    prepend Q l c (z + a + b) (prepend Q k b (z + a) (prepend Q j a z v)) = v := by
  intro v
  funext i
  have he : (a + b + c) * v i =
      a * soloValue Q j i + b * soloValue Q k i + c * soloValue Q l i :=
    mul_div_cancel₀ _ (by positivity)
  rw [prepend, div_eq_iff (by positivity), prepend, mul_div_cancel₀ _ (by positivity),
    prepend, mul_div_cancel₀ _ (by positivity)]
  linarith only [he]

theorem Signs.triple (S : Signs Q j k l) (H : Balance Q j k l a b c) : Triple Q := by
  have ha := H.pa
  have hb := H.pb
  have hc := H.pc
  let v := bary Q j k l a b c
  have he (i) : (a + b + c) * (v i - soloValue Q i i) =
      a * gain Q i j + b * gain Q i k + c * gain Q i l := bary_gain Q j k l ha hb hc i
  have vj : v j = soloValue Q j j := by
    have h := he j
    rw [gain_self, mul_zero, zero_add, H.first] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have vl : v l = soloValue Q l l := by
    have h := he l
    rw [gain_self, mul_zero, add_zero, H.third] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have vk : 0 < v k - soloValue Q k k := by
    have h := he k
    rw [gain_self, mul_zero, add_zero] at h
    exact pos_of_mul_pos_right (h.trans_gt H.second) (by positivity)
  let z := -(a * gain Q k j) / (v k - soloValue Q k k)
  have hz : 0 < z := div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg ha S.a)) vk
  let w := prepend Q j a z v
  let r := prepend Q k b (z + a) w
  have hw (i) : (z + a) * (w i - soloValue Q i i) =
      z * (v i - soloValue Q i i) + a * gain Q i j := prepend_gain Q v j ha hz i
  have hr (i) : (z + a + b) * (r i - soloValue Q i i) =
      (z + a) * (w i - soloValue Q i i) + b * gain Q i k :=
    prepend_gain Q w k hb (by positivity) i
  have wk : w k = soloValue Q k k := by
    have h := hw k
    rw [show z * (v k - soloValue Q k k) = -(a * gain Q k j) from
      div_mul_cancel₀ _ vk.ne', neg_add_cancel] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have rl : r l = soloValue Q l l := by
    have h := hr l
    rw [hw, vl, sub_self, mul_zero, zero_add, H.third] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have safe (i) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (m : I) : 0 ≤ gain Q i m :=
    le_of_not_gt fun h => S.outside i hij hik hil ⟨m, h⟩
  have hv : Admissible Q v := by
    intro i
    refine ⟨?_, bary_bound Q j k l ha hb hc i⟩
    by_cases hij : i = j
    · subst i; exact vj.ge
    by_cases hik : i = k
    · subst i; exact (sub_pos.mp vk).le
    by_cases hil : i = l
    · subst i; exact vl.ge
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < a + b + c)
    rw [he]
    have hn := safe i hij hik hil
    exact add_nonneg (add_nonneg (mul_nonneg ha.le (hn _)) (mul_nonneg hb.le (hn _)))
      (mul_nonneg hc.le (hn _))
  have hw' : Admissible Q w := by
    intro i
    refine ⟨?_, prepend_bound j ha hz i (hv i).2⟩
    by_cases hik : i = k
    · subst i; exact wk.ge
    have hn : 0 ≤ gain Q i j := by
      by_cases hij : i = j
      · subst i; exact (gain_self ..).ge
      by_cases hil : i = l
      · subst i; exact S.b.le
      exact safe i hij hik hil _
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < z + a)
    rw [hw]
    exact add_nonneg (mul_nonneg hz.le (sub_nonneg.mpr (hv i).1)) (mul_nonneg ha.le hn)
  refine ⟨j, k, l, a, b, c, z, v, S.jk, ha, hb, hc, hz, hv, vj, hw', wk, ?_, rl,
    bary_returns Q j k l ha hb hc hz⟩
  intro i
  refine ⟨?_, prepend_bound k hb (by positivity : 0 < z + a) i (hw' i).2⟩
  by_cases hil : i = l
  · subst i; exact rl.ge
  have hn : 0 ≤ gain Q i k := by
    by_cases hik : i = k
    · subst i; exact (gain_self ..).ge
    by_cases hij : i = j
    · subst i; exact S.d.le
    exact safe i hij hik hil _
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < z + a + b)
  rw [hr]
  exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hw' i).1)) (mul_nonneg hb.le hn)

theorem mixed_residual : MixedResidual I := by
  intro hc Q hr _
  have h3 := hr.three
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hh : ∃ j, Harmless Q j
  · by_cases ht : ∃ j, Harmless Q j ∧ ∃ k, k ≠ j ∧ gain Q j k ≤ 0
    · obtain ⟨j, hj, k, hk, h⟩ := ht
      exact periodic_two_rates hj hk h
    have ha (i) (hi : i ∈ hurt Q) : ¬Harmless Q i := by
      obtain ⟨j, hj⟩ := hi
      have hne : j ≠ i := by rintro rfl; rw [gain_self] at hj; exact lt_irrefl _ hj
      exact fun h => ht ⟨i, h, j, hne, hj.le⟩
    have hn (i : I) : ∃ j ∈ hurt Q, j ≠ i := by
      by_cases hi : i ∈ hurt Q
      · obtain ⟨j, hj, hji, _⟩ := harms (ha i hi)
        exact ⟨j, hj, hji⟩
      obtain ⟨j, hj⟩ := hr.wantsExit
      obtain ⟨k, hk⟩ := hr.hurts j hj.le
      have h : k ∈ hurt Q := ⟨j, sub_neg.mpr (by unfold soloValue; exact_mod_cast hk)⟩
      exact ⟨k, h, by rintro rfl; exact hi h⟩
    rcases stationary_or_weights Q hn with he | ⟨v, hv⟩
    · exact he
    obtain ⟨j, k, l, S⟩ := three_signs hc hh ha hv
    obtain ⟨a, b, c, H⟩ := S.balance hv
    exact (S.triple H).periodic
  exact periodic_of_harmful_lists harmful_lists hr (not_exists.mp hh)

theorem at_most_four : CardozoQuittingSPEAtMostFourStmt I := by
  intro hc
  exact (four_iff_residual hc).mpr ⟨solo_residual, mixed_residual⟩ hc


end Uniform.Frontier.CardozoQuittingSPE2026
