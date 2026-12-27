/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Segment

/-! # Arbitrarily long finite lists and the solo preference theorem -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Set

variable {θ η d : ℝ} {x z : Space I} {L : Space I → ℝ}

lemma descent_drop [Nonempty I] (hx : x ∈ box Q) (ht : 0 < θ) (ht' : θ ≤ 1)
    (he : 0 < η) (hp : Drops Q θ η L)
    (hs : (4 * Q.toStochasticGame.payoffBound + 1) * d < η / 4 / 4)
    (hf : fieldMap Q θ (x, z) = 0) (hz : z ≠ 0) :
    L (nextValue Q (x, z)) < L x ∧ (η / 4 / 4 ≤ margin Q x →
      d < mass Q z ∧ L (nextValue Q (x, z)) ≤ L x - d) := by
  have h : Passes Q θ (η / 2) x (rowOf z) := by
    intro i
    obtain ⟨h₁, h₂⟩ := (field_root hf).2 i
    constructor
    · intro hi; linarith [h₁ hi]
    · intro hi; linarith [h₂ hi]
  have hL : L (nextValue Q (x, z)) + mass Q z ≤ L x := by
    change L (output Q _ (project Q x)) + _ ≤ _
    rw [project_eq hx]
    exact hp x hx _ h
  refine ⟨by linarith [root_positive hf hz], fun hm => ?_⟩
  have hb := Q.toStochasticGame.payoffBound_nonneg
  have hd := lt_of_mul_lt_mul_left (hs.trans_le (hm.trans (root_lower hx ht ht' hf hz)))
    (by positivity)
  exact ⟨hd, by linarith⟩

lemma no_price [Nonempty I] (ht : 0 < θ) (ht' : θ ≤ 1) (he : 0 < η)
    (hc : Continuous L) (hn : ∀ x ∈ box Q, 0 ≤ L x) (hp : Drops Q θ η L) : False := by
  let C := 4 * Q.toStochasticGame.payoffBound + 1
  have hb := Q.toStochasticGame.payoffBound_nonneg
  have hC : 0 < C := by unfold C; positivity
  let d := min 1 (η / 32 / C)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := min_le_left ..
  have hs : C * d < η / 4 / 4 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (η / 32 / C)) hC.le
    rw [mul_div_cancel₀ _ hC.ne'] at h
    exact h.trans_lt (by linarith)
  apply Descent.impossible (I := I)
  exact {
    P := box Q
    compact := isCompact_Icc
    convex := convex_Icc _ _
    L := L
    cont := hc
    nn := hn
    m := margin Q
    cm := margin_cont Q
    F := fieldMap Q θ
    cf := field_cont Q θ
    total := field_degree Q θ
    inside := fun _ _ h => mem_finiteBigOpenBox_of_Icc fun i => by
      rw [(field_root h).1 i]
      exact rate_mem _ _
    G := nextValue Q
    cg := next_cont Q
    maps := fun _ => output_mem _ (project_mem Q _)
    q := mass Q
    cq := mass_cont Q
    q0 := mass_zero Q
    positive := fun _ hf hz => root_positive hf hz
    a := η / 4
    d := d
    pa := by positivity
    pd := hd
    seed := by
      let v := fun i => soloValue Q i i
      obtain ⟨i, hi⟩ := margin_attain Q v
      exact ⟨v, box_iff.mpr fun j => solo_bound Q j j, by rw [hi]; unfold v; linarith⟩
    drop := fun _ hx _ => descent_drop hx ht ht' he hp hs
    idle := fun _ hx => field_idle hx ht ht'
    strict := fun _ hx => field_strict hx ht ht'
    solo := fun _ hx hm hm' => solo_segment hx ht ht' he hp hm hm' hd hd' hs
  }

/-- Cardozo's finite-list lemma, for arbitrary finite nonempty player sets. -/
theorem long_lists [Nonempty I] (Q : QuittingGame I) : LongLists Q := by
  intro θ ht ht' η he _ M hm
  by_contra hn
  have h : ∀ x ∈ box Q, ∀ m ∈ totals Q θ η x, m ≤ M := by
    rintro x _ _ ⟨n, p, v, rfl, _, hb, hs⟩
    by_contra! hgt
    apply hn
    refine ⟨n, p, v, hgt.le, fun t hu => box_iff.mp (hb t hu), fun t hu i => ?_⟩
    obtain ⟨h₁, h₂⟩ := (hs t hu).2 i
    unfold score at h₁ h₂
    refine ⟨congrFun (hs t hu).1 i, ?_, ?_⟩
    · intro hi; linarith [h₁ hi]
    · intro hi; linarith [h₂ hi]
  obtain ⟨L, hc, hL, hp⟩ := price_of_bound he hm h
  exact no_price ht ht' he hc hL hp

theorem harmful_lists : HarmfulLists I := by
  intro Q hr _
  obtain ⟨i, _⟩ := hr.wantsExit
  let : Nonempty I := ⟨i⟩
  exact long_lists Q

theorem solo_residual : SoloResidual I := solo_of_harmful_lists harmful_lists

theorem solo_preference : CardozoQuittingSPESoloQuitPreferenceStmt I :=
  solo_iff_residual.mpr solo_residual


end Uniform.Frontier.CardozoQuittingSPE2026
