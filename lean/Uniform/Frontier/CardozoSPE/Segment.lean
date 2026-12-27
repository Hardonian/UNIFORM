/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Margin

/-! # A connected family of admissible singleton moves -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Set

variable {θ η d : ℝ} {x : Space I}

def segmentValue (Q : QuittingGame I) (x : Space I) (j : I) (t : ℝ) (i : I) :=
  (1 - t) * x i + t * soloValue Q j i

lemma segment_row (Q : QuittingGame I) (x : Space I) (j : I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ p, hazard Q.toStochasticGame none p = t ∧ output Q p x = segmentValue Q x j t ∧
      ∀ i, 0 < quitRate p i → i = j := by
  let y := pureQuittingRow (fun _ : I => false)
  let p := rareSwitch y j true t ht
  have hq : hazard Q.toStochasticGame none p = t := by
    erw [hazard, expect_rareSwitch, soloRow_pureQuittingRow, update_wait,
      productD_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
      FinDist.expect_pure, exit_wait, exit_quit Q ⟨j, by simp [singleQuitAct]⟩]
    ring
  refine ⟨p, hq, ?_, ?_⟩
  · funext i
    erw [output, advance, hq, expectedExitReward, expect_rareSwitch, soloRow_pureQuittingRow,
      update_wait, productD_pureQuittingRow, productD_pureQuittingRow, FinDist.expect_pure,
      FinDist.expect_pure, exit_receipt, exit_receipt, exit_wait,
      exit_quit Q ⟨j, by simp [singleQuitAct]⟩, solo_receipt]
    unfold segmentValue soloValue
    ring
  · intro i hi
    by_contra hn
    have h : p i = y i := Function.update_of_ne hn _ _
    rw [quitRate, h] at hi
    exact lt_irrefl (0 : ℝ) hi

def Drops (Q : QuittingGame I) (θ η : ℝ) (L : Space I → ℝ) : Prop :=
  ∀ x ∈ box Q, ∀ p, Passes Q θ (η / 2) x p →
    L (output Q p x) + hazard Q.toStochasticGame none p ≤ L x

variable [Nonempty I] {L : Space I → ℝ}

lemma segment_price (hx : x ∈ box Q) (ht : 0 < θ) (ht' : θ ≤ 1) (he : 0 < η)
    (hp : Drops Q θ η L) (hm : 0 ≤ margin Q x) (hm' : margin Q x ≤ η / 4)
    {j : I} (hj : margin Q x = x j - soloValue Q j j) {t : ℝ} (hu : t ∈ Icc (0 : ℝ) 1)
    (hs : (4 * Q.toStochasticGame.payoffBound + 1) * t < η / 4 / 4) :
    segmentValue Q x j t ∈ box Q ∧ L (segmentValue Q x j t) ≤ L x - t ∧
    margin Q x - η / 4 / 4 ≤ margin Q (segmentValue Q x j t) := by
  obtain ⟨p, hq, hy, hr⟩ := segment_row Q x j hu
  rw [← hy]
  refine ⟨output_mem p hx, ?_, ?_⟩
  · have h : Passes Q θ (η / 2) x p := by
      intro i
      have ha := score_gap hx ht ht' p i
      rw [hq] at ha
      constructor
      · intro hi
        subst_vars
        have hi' := hr i hi
        rw [← hi'] at hj
        linarith [(abs_le.mp ha).1]
      · intro _
        linarith [margin_le Q x i, (abs_le.mp ha).2]
    rw [le_sub_iff_add_le, ← hq]
    exact hp x hx p h
  · obtain ⟨i, hi⟩ := margin_attain Q (output Q p x)
    rw [hi, output]
    have ha := advance_gap Q p i (box_iff.mp hx i)
    rw [hq] at ha
    linarith [margin_le Q x i, (abs_le.mp ha).1, hu.1,
      mul_nonneg Q.toStochasticGame.payoffBound_nonneg hu.1]

lemma solo_segment (hx : x ∈ box Q) (ht : 0 < θ) (ht' : θ ≤ 1) (he : 0 < η)
    (hp : Drops Q θ η L) (hm : 0 ≤ margin Q x) (hm' : margin Q x ≤ η / 4)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hs : (4 * Q.toStochasticGame.payoffBound + 1) * d < η / 4 / 4) :
    ∃ W : Set (Space I), IsPreconnected W ∧ x ∈ W ∧
      (∀ y ∈ W, y ∈ box Q ∧ L y ≤ L x ∧ margin Q x - η / 4 / 4 ≤ margin Q y) ∧
      ∃ w ∈ W, L w ≤ L x - d ∧ margin Q w ≤ η / 4 := by
  obtain ⟨j, hj⟩ := margin_attain Q x
  let g := segmentValue Q x j
  have hc : Continuous g := continuous_pi fun i => by unfold g segmentValue; fun_prop
  have h (t) (hu : t ∈ Icc 0 d) :=
    segment_price hx ht ht' he hp hm hm' hj (t := t) ⟨hu.1, hu.2.trans hd'⟩
      ((mul_le_mul_of_nonneg_left hu.2 (by
        have := Q.toStochasticGame.payoffBound_nonneg
        positivity)).trans_lt hs)
  refine ⟨g '' Icc 0 d, isPreconnected_Icc.image _ hc.continuousOn,
    ⟨0, ⟨le_rfl, hd.le⟩, ?_⟩, ?_, g d, ⟨d, ⟨hd.le, le_rfl⟩, rfl⟩,
    (h d ⟨hd.le, le_rfl⟩).2.1, ?_⟩
  · funext i; simp [g, segmentValue]
  · rintro _ ⟨t, hu, rfl⟩
    exact ⟨(h t hu).1, (h t hu).2.1.trans (sub_le_self _ hu.1), (h t hu).2.2⟩
  · apply (margin_le Q (g d) j).trans
    unfold g segmentValue
    rw [hj] at hm hm'
    linarith [mul_nonneg hd.le hm]


end Uniform.Frontier.CardozoQuittingSPE2026
