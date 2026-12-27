/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Field

/-! # All-wait roots and small positive hazards -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Set Filter Topology

variable [Nonempty I] {θ : ℝ} {x z : Space I}

def margin (Q : QuittingGame I) (x : Space I) :=
  Finset.univ.inf' Finset.univ_nonempty fun i => x i - soloValue Q i i

lemma margin_cont (Q : QuittingGame I) : Continuous (margin Q) :=
  Continuous.finset_inf'_apply (f := fun i (x : Space I) => x i - soloValue Q i i)
    Finset.univ_nonempty fun i _ => (continuous_apply i).sub continuous_const

lemma margin_le (Q : QuittingGame I) (x : Space I) (i : I) :
    margin Q x ≤ x i - soloValue Q i i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma margin_attain (Q : QuittingGame I) (x : Space I) :
    ∃ i, margin Q x = x i - soloValue Q i i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => x i - soloValue Q i i)
  exact ⟨i, hi⟩

lemma field_idle (hx : x ∈ box Q) (ht : 0 < θ) (ht' : θ ≤ 1) :
    nextValue Q (x, 0) = x ∧ (fieldMap Q θ (x, 0) = 0 → 0 ≤ margin Q x) := by
  have hz : hazard Q.toStochasticGame none (rowOf 0) = 0 := mass_zero Q
  constructor
  · change output Q _ (project Q x) = x
    rw [project_eq hx]
    funext i
    have h := advance_gap Q (rowOf 0) i (box_iff.mp hx i)
    rw [hz, mul_zero, abs_nonpos_iff] at h
    exact sub_eq_zero.mp h
  · intro hf
    obtain ⟨i, hi⟩ := margin_attain Q x
    have h := score_gap hx ht ht' (rowOf 0) i
    rw [hz, mul_zero, abs_nonpos_iff] at h
    have h0 : quitRate (rowOf (0 : Space I)) i < 1 := by simp [row_rate, clipRate]
    linarith [((field_root hf).2 i).2 h0]

lemma field_strict (hx : x ∈ box Q) (ht : 0 < θ) (ht' : θ ≤ 1) (hm : 0 < margin Q x) :
    ∀ᶠ z in 𝓝 (0 : Space I), fieldMap Q θ (x, z) = z := by
  have he : ∀ᶠ z in 𝓝 (0 : Space I), ∀ i, response Q θ (x, z) i < 0 := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous fun z => response Q θ (x, z) i :=
      (response_cont Q θ i).comp (continuous_const.prodMk continuous_id)
    apply (isOpen_lt hc continuous_const).mem_nhds
    have h := score_gap hx ht ht' (rowOf 0) i
    rw [show hazard Q.toStochasticGame none (rowOf 0) = 0 from mass_zero Q,
      mul_zero, abs_nonpos_iff] at h
    change (0 : ℝ) + score Q θ x (rowOf 0) i < 0
    linarith [margin_le Q x i]
  filter_upwards [he] with z hz
  funext i
  change z i - max 0 (min 1 (response Q θ (x, z) i)) = z i
  rw [max_eq_left ((min_le_right ..).trans (hz i).le), sub_zero]

omit [Nonempty I] in
lemma root_rate (hf : fieldMap Q θ (x, z) = 0) (hz : z ≠ 0) :
    ∃ i, 0 < quitRate (rowOf z) i := by
  by_contra! h
  exact hz (funext fun i => ((field_root hf).1 i).trans
    (le_antisymm (h i) (rate_mem (rowOf z) i).1))

omit [Nonempty I] in
lemma root_positive (hf : fieldMap Q θ (x, z) = 0) (hz : z ≠ 0) : 0 < mass Q z := by
  obtain ⟨i, hi⟩ := root_rate hf hz
  exact hi.trans_le (rate_le_hazard Q _ i)

lemma root_lower (hx : x ∈ box Q) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hf : fieldMap Q θ (x, z) = 0) (hz : z ≠ 0) :
    margin Q x ≤ (4 * Q.toStochasticGame.payoffBound + 1) * mass Q z := by
  obtain ⟨i, hi⟩ := root_rate hf hz
  unfold mass
  linarith [margin_le Q x i, ((field_root hf).2 i).1 hi,
    (abs_le.mp (score_gap hx ht ht' (rowOf z) i)).2]


end Uniform.Frontier.CardozoQuittingSPE2026
