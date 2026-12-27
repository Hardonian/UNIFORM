/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Cardozo.FirstLoss
public import Uniform.Frontier.CardozoSPE.Floors

/-! # Transport of the degree of a group of one-date roots -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I]

open Set Filter Topology

abbrev Space (I : Type) := I → ℝ

def fiber (U : Set (Space I × Space I)) (x : Space I) :=
  (fun z => (x, z)) ⁻¹' U

def index (F : Space I × Space I → Space I) (U : Set (Space I × Space I))
    (hb : ∀ x, Bornology.IsBounded (fiber U x)) (x : Space I) : ℤ :=
  finiteOpenDeg (fiber U x) (hb x) (fun z => F (x, z))

/-- Uniformly near x, roots of the moving field have the same classification
in the fixed and moving domains. -/
lemma degree_tube {F : Space I × Space I → Space I} (hf : Continuous F)
    {U : Set (Space I × Space I)} (ho : IsOpen U)
    (hb : ∀ x, fiber U x ⊆ finiteBigOpenBox I)
    {x : Space I} (hx : ∀ z, F (x, z) = 0 → (x, z) ∈ closure U → (x, z) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Metric.ball x r, ∀ z, F (a,z) = 0 →
      ((z ∈ closure (fiber U x) ∨ z ∈ closure (fiber U a)) →
        z ∈ fiber U x ∧ z ∈ fiber U a) := by
  let f : Space I × Space I → Space I × Space I := fun p => (x,p.2)
  have hc : Continuous f := continuous_const.prodMk continuous_snd
  let V := F ⁻¹' {0}ᶜ ∪ ((f ⁻¹' U ∩ U) ∪ (f ⁻¹' (closure U)ᶜ ∩ (closure U)ᶜ))
  have hv : IsOpen V := (isClosed_singleton.isOpen_compl.preimage hf).union
    (((ho.preimage hc).inter ho).union
      ((isClosed_closure.isOpen_compl.preimage hc).inter isClosed_closure.isOpen_compl))
  let K := closure (finiteBigOpenBox I)
  have hk : IsCompact K := (isBounded_finiteBigOpenBox I).isCompact_closure
  have ht : {x} ×ˢ K ⊆ V := by
    rintro ⟨a,z⟩ ⟨ha,_⟩
    change a = x at ha
    subst a
    by_cases he : F (x, z) = 0
    · by_cases hz : (x, z) ∈ closure U
      · exact Or.inr (Or.inl ⟨hx z he hz, hx z he hz⟩)
      · exact Or.inr (Or.inr ⟨hz,hz⟩)
    · exact Or.inl he
  obtain ⟨A,B,hA,_,ha,hb',h⟩ := generalized_tube_lemma isCompact_singleton hk hv ht
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hA x (ha rfl)
  refine ⟨r,hr,fun a har z he hz => ?_⟩
  have hK : z ∈ K := hz.elim (fun e => closure_mono (hb x) e)
    (fun e => closure_mono (hb a) e)
  rcases h (show (a,z) ∈ A ×ˢ B from ⟨hsub har, hb' hK⟩) with h0 | h1 | h2
  · exact (h0 he).elim
  · exact h1
  · have aux (w : Space I) : closure (fiber U w) ⊆ (fun u => (w,u)) ⁻¹' closure U :=
      (continuous_const.prodMk continuous_id).closure_preimage_subset _
    exact (hz.elim (fun h' => h2.1 (aux x h')) (fun h' => h2.2 (aux a h'))).elim

theorem index_constant {F : Space I × Space I → Space I} (hf : Continuous F)
    {U : Set (Space I × Space I)} (ho : IsOpen U)
    (hb : ∀ x, fiber U x ⊆ finiteBigOpenBox I)
    {P : Set (Space I)} (hc : IsPreconnected P)
    (hs : ∀ x ∈ P, ∀ z, F (x, z) = 0 → (x, z) ∈ closure U → (x, z) ∈ U)
    {x y : Space I} (hx : x ∈ P) (hy : y ∈ P) :
    index F U (fun a => (isBounded_finiteBigOpenBox I).subset (hb a)) x =
      index F U (fun a => (isBounded_finiteBigOpenBox I).subset (hb a)) y := by
  refine hc.constant ?_ hx hy
  intro a ha
  apply ContinuousAt.continuousWithinAt
  refine (show ContinuousAt (fun _ : Space I => index F U
    (fun u => (isBounded_finiteBigOpenBox I).subset (hb u)) a) a from continuousAt_const).congr ?_
  obtain ⟨r,hr,h⟩ := degree_tube hf ho hb (hs a ha)
  have op (u : Space I) : IsOpen (fiber U u) :=
    ho.preimage (continuous_const.prodMk continuous_id)
  have bd (u : Space I) := (isBounded_finiteBigOpenBox I).subset (hb u)
  filter_upwards [Metric.ball_mem_nhds a hr] with b hbr
  let W := fiber U a ∩ fiber U b
  have hw : IsOpen W := (op a).inter (op b)
  have bw : Bornology.IsBounded W := (bd a).subset inter_subset_left
  have hf' : Continuous (fun z => F (b,z)) := hf.comp (continuous_const.prodMk continuous_id)
  have ea := finiteOpenDeg_excision hw (op a) bw (bd a) inter_subset_left hf'
    (fun z hz he => hz.2 (h b hbr z he (.inl hz.1)))
  have eb := finiteOpenDeg_excision hw (op b) bw (bd b) inter_subset_right hf'
    (fun z hz he => hz.2 (h b hbr z he (.inr hz.1)))
  let g (t : ℝ) := (1 - t) • a + t • b
  have hg : Continuous g := by unfold g; fun_prop
  have ht := finiteOpenDeg_homotopy (op a) (bd a)
    (hf.comp ((hg.comp continuous_fst).prodMk continuous_snd)) (by
      intro t ht z hz he
      have hm : g t ∈ Metric.ball a r :=
        convex_ball a r (Metric.mem_ball_self hr) hbr (sub_nonneg.mpr ht.2) ht.1 (by ring)
      rw [frontier, (op a).interior_eq] at hz
      exact hz.2 (h (g t) hm z he (.inl hz.1)).1)
  simp only [Function.comp_def, g, sub_self, zero_smul, one_smul, sub_zero, zero_add,
    add_zero] at ht
  exact ht.symm.trans (ea.trans eb.symm)

/-- At a strict idle point, the displacement is the identity near the only
selected root. Excision reduces its degree to that of a small ball. -/
theorem index_idle {F : Space I × Space I → Space I} (hf : Continuous F)
    {U : Set (Space I × Space I)} (ho : IsOpen U)
    (hb : ∀ x, Bornology.IsBounded (fiber U x)) {x : Space I}
    (h0 : (0 : Space I) ∈ fiber U x)
    (hu : ∀ z ∈ closure (fiber U x), F (x, z) = 0 → z = 0)
    (he : ∀ᶠ z in 𝓝 (0 : Space I), F (x, z) = z) :
    index F U hb x = 1 := by
  have hop : IsOpen (fiber U x) := ho.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (show {z | z ∈ fiber U x ∧ F (x, z) = z} ∈ 𝓝 (0 : Space I) from
      (hop.eventually_mem h0).and he)
  let D := Metric.ball (0 : Space I) (r / 2)
  have hd : ∀ z ∈ closure D, z ∈ fiber U x ∧ F (x, z) = z := by
    intro z hz
    have hd' := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz)
    exact h (Metric.mem_ball.mpr (hd'.trans_lt (half_lt_self hr)))
  have hd0 : (0 : Space I) ∈ D := Metric.mem_ball_self (half_pos hr)
  have hc : Continuous (fun z => F (x, z)) := hf.comp (continuous_const.prodMk continuous_id)
  have hb' : Bornology.IsBounded D := Metric.isBounded_ball
  have ho' : IsOpen D := Metric.isOpen_ball
  unfold index
  rw [finiteOpenDeg_excision ho' hop hb' (hb x) (fun z hz => (hd z (subset_closure hz)).1)
    hc (fun z hz hh => hz.2 ((hu z hz.1 hh).symm ▸ hd0))]
  let g (p : ℝ × Space I) := p.2 - p.1 • (p.2 - F (x, p.2))
  have hg : Continuous g := by unfold g; fun_prop
  have eq := finiteOpenDeg_homotopy ho' hb' hg (by
    intro t _ z hz
    rw [frontier, ho'.interior_eq] at hz
    simp only [g, (hd z hz.1).2, sub_self, smul_zero, sub_zero]
    exact fun heq => hz.2 (heq.symm ▸ hd0))
  have one := finiteOpenDeg_sub_const ho' hb' hd0 (fun j => ⟨le_rfl, zero_le_one⟩)
  simp only [g, one_smul, sub_sub_cancel, zero_smul, sub_zero] at eq one
  exact eq.trans one

end Uniform.Frontier.CardozoQuittingSPE2026
