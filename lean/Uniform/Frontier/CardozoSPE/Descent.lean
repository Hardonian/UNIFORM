/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Index

/-! # Two adjacent sublevels in the finite-list argument -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I]

open Set Filter Topology

/-- Abstract data for the descent argument of Appendix A. The margin is the
smallest excess over an own singleton payoff. -/
structure Descent (I : Type) [Fintype I] where
  P : Set (Space I)
  compact : IsCompact P
  convex : Convex ℝ P
  L : Space I → ℝ
  cont : Continuous L
  nn : ∀ x ∈ P, 0 ≤ L x
  m : Space I → ℝ
  cm : Continuous m
  F : Space I × Space I → Space I
  cf : Continuous F
  total : ∀ x, finiteOpenDeg (finiteBigOpenBox I) (isBounded_finiteBigOpenBox I)
    (fun z => F (x, z)) = 1
  inside : ∀ x z, F (x, z) = 0 → z ∈ finiteBigOpenBox I
  G : Space I × Space I → Space I
  cg : Continuous G
  maps : ∀ y, G y ∈ P
  q : Space I → ℝ
  cq : Continuous q
  q0 : q 0 = 0
  positive : ∀ {x} z, F (x, z) = 0 → z ≠ 0 → 0 < q z
  a : ℝ
  d : ℝ
  pa : 0 < a
  pd : 0 < d
  seed : ∃ x ∈ P, m x ≤ a
  drop : ∀ x ∈ P, ∀ z, F (x, z) = 0 → z ≠ 0 →
    L (G (x, z)) < L x ∧ (a / 4 ≤ m x → d < q z ∧ L (G (x, z)) ≤ L x - d)
  idle : ∀ x ∈ P, G (x, 0) = x ∧ (F (x, 0) = 0 → 0 ≤ m x)
  strict : ∀ x ∈ P, 0 < m x → ∀ᶠ z in 𝓝 (0 : Space I), F (x, z) = z
  solo : ∀ x ∈ P, 0 ≤ m x → m x ≤ a →
    ∃ W : Set (Space I), IsPreconnected W ∧ x ∈ W ∧
      (∀ y ∈ W, y ∈ P ∧ L y ≤ L x ∧ m x - a / 4 ≤ m y) ∧
      ∃ w ∈ W, L w ≤ L x - d ∧ m w ≤ a

namespace Descent

variable (D : Descent I)

def level (c : ℝ) := {x ∈ D.P | D.L x < c}

def region (V : Set (Space I)) (r : ℝ) :=
  Prod.snd ⁻¹' finiteBigOpenBox I ∩ (D.G ⁻¹' V ∪ (D.q ∘ Prod.snd) ⁻¹' Iio r)

lemma region_sub (V : Set (Space I)) (r : ℝ) (x) :
    fiber (D.region V r) x ⊆ finiteBigOpenBox I := fun _ h => h.1

def deg (V : Set (Space I)) (r : ℝ) (x) :=
  index D.F (D.region V r) (fun a =>
    (isBounded_finiteBigOpenBox I).subset (D.region_sub V r a)) x

variable {D} {c : ℝ} {x : Space I}

lemma component_data (hx : x ∈ D.level c) :
    let V := connectedComponentIn (D.level c) x
    (closure V ∩ D.level c = V) ∧ (∀ r, IsOpen (D.region V r)) ∧
    ∃ v ∈ V, ∀ y ∈ V, D.L v ≤ D.L y := by
  intro V
  classical
  obtain ⟨hcl, ⟨U, ho, hu⟩, v, hv, hm⟩ :=
    sublevelComponent_clopen_open_and_min D.compact D.convex D.cont hx
  refine ⟨hcl, fun r => ?_, v, hv, hm.2.2.1⟩
  have he : D.G ⁻¹' V = D.G ⁻¹' U := by
    change D.P ∩ U = V at hu
    rw [← hu, preimage_inter,
      show D.G ⁻¹' D.P = univ from eq_univ_of_forall D.maps, univ_inter]
  unfold region
  rw [he]
  exact ((isOpen_finiteBigOpenBox I).preimage continuous_snd).inter
    ((ho.preimage D.cg).union (isOpen_Iio.preimage (D.cq.comp continuous_snd)))

lemma on_boundary {V : Set (Space I)} {r : ℝ} {z : Space I}
    (hz : (x, z) ∈ closure (D.region V r)) :
    D.G (x, z) ∈ closure V ∨ D.q z ≤ r := by
  have h := closure_mono (inter_subset_right (s := Prod.snd ⁻¹' finiteBigOpenBox I)
    (t := D.G ⁻¹' V ∪ (D.q ∘ Prod.snd) ⁻¹' Iio r)) hz
  rw [closure_union] at h
  rcases h with h | h
  · exact Or.inl (D.cg.closure_preimage_subset _ h)
  · have hh := (D.cq.comp continuous_snd).closure_preimage_subset _ h
    rw [closure_Iio] at hh
    exact Or.inr hh

lemma root_inside (hx : x ∈ D.level c) {y : Space I}
    (hy : y ∈ connectedComponentIn (D.level c) x) (z : Space I) (he : D.F (y, z) = 0)
    (hz : (y, z) ∈ closure (D.region (connectedComponentIn (D.level c) x) 0)) :
    D.G (y, z) ∈ connectedComponentIn (D.level c) x := by
  have h : y ∈ D.level c := connectedComponentIn_subset _ _ hy
  by_cases h0 : z = 0
  · subst z; rwa [(D.idle y h.1).1]
  have hd := D.drop y h.1 z he h0
  rcases on_boundary hz with hu | hu
  · rw [← (component_data hx).1]
    exact ⟨hu, D.maps _, hd.1.trans h.2⟩
  · exact False.elim ((not_lt.mpr hu) (D.positive z he h0))

lemma component_deg (hx : x ∈ D.level c) :
    let V := connectedComponentIn (D.level c) x
    ∀ y ∈ V, D.deg V 0 x = D.deg V 0 y := by
  intro V y hy
  refine index_constant D.cf ((component_data hx).2.1 0) (D.region_sub _ _)
    isPreconnected_connectedComponentIn ?_ (mem_connectedComponentIn hx) hy
  exact fun a ha z he hz => ⟨D.inside a z he, Or.inl (root_inside hx ha z he hz)⟩

lemma edge (hx : x ∈ D.level c) (hm : D.a < D.m x)
    (hE : ∃ z ∈ connectedComponentIn (D.level c) x, D.m z ≤ D.a) :
    ∃ W : Set (Space I), IsPreconnected W ∧ x ∈ W ∧
      (∀ y ∈ W, y ∈ connectedComponentIn (D.level c) x ∧ D.a / 2 < D.m y) ∧
      ∃ w ∈ W, D.m w ≤ D.a := by
  classical
  let V := connectedComponentIn (D.level c) x
  let L := fun y => max (D.L y - c) (D.a / 2 - D.m y)
  have hL : Continuous L := (D.cont.sub continuous_const).max (continuous_const.sub D.cm)
  let A := {y ∈ D.P | L y < 0}
  have heq (y) : y ∈ A ↔ y ∈ D.level c ∧ D.a / 2 < D.m y := by
    simp only [A, mem_ofPred_eq, L, max_lt_iff, sub_neg, level, and_assoc]
  have hxA := (heq x).mpr ⟨hx, by linarith [D.pa]⟩
  let W := connectedComponentIn A x
  have hsub : W ⊆ V := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hxA) (fun y hy => ((heq y).mp
      (connectedComponentIn_subset _ _ hy)).1)
  refine ⟨W, isPreconnected_connectedComponentIn, mem_connectedComponentIn hxA,
    fun y hy => ⟨hsub hy, ((heq y).mp (connectedComponentIn_subset _ _ hy)).2⟩, ?_⟩
  by_contra! hn
  obtain ⟨hcl, ⟨U, ho, hu⟩, -⟩ := sublevelComponent_clopen_open_and_min D.compact D.convex hL hxA
  change D.P ∩ U = W at hu
  change closure W ∩ A = W at hcl
  have hvp : V ⊆ D.P := fun _ h => (show _ ∈ D.level c from connectedComponentIn_subset _ _ h).1
  have hwu (y) (hy : y ∈ V) (hh : y ∈ closure W) : y ∈ U := by
    have hm' : D.a ≤ D.m y := closure_minimal
      (show W ⊆ D.m ⁻¹' Ici D.a from fun _ h => (hn _ h).le)
      (isClosed_Ici.preimage D.cm) hh
    have ha := (heq y).mpr ⟨connectedComponentIn_subset _ _ hy, by linarith [D.pa]⟩
    have hw : y ∈ W := hcl ▸ (show y ∈ closure W ∩ A from ⟨hh, ha⟩)
    exact (show y ∈ D.P ∩ U from hu.symm ▸ hw).2
  have hleft : V ⊆ U := by
    intro z hz
    by_contra hnz
    have hv : IsPreconnected V := isPreconnected_connectedComponentIn
    obtain ⟨y, hy, hyU, hyc⟩ := hv U (closure W)ᶜ ho isClosed_closure.isOpen_compl
      (fun y hy => or_iff_not_imp_left.mpr (fun h => fun e => h (hwu _ hy e)))
      ⟨x, mem_connectedComponentIn hx,
        (show x ∈ D.P ∩ U from hu.symm ▸ mem_connectedComponentIn hxA).2⟩
      ⟨z, hz, fun e => hnz (hwu _ hz e)⟩
    exact hyc (subset_closure (show y ∈ W from hu ▸ ⟨hvp hy, hyU⟩))
  obtain ⟨z, hz, hz'⟩ := hE
  exact hz'.not_gt (hn z (hu ▸ ⟨hvp hz, hleft hz⟩))

lemma min_idle (hx : x ∈ D.level c)
    (hd : D.deg (connectedComponentIn (D.level c) x) 0 x = 1)
    (hmin : ∀ z ∈ connectedComponentIn (D.level c) x, D.L x ≤ D.L z) :
    D.a < D.m x := by
  let V := connectedComponentIn (D.level c) x
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hzero : D.F (x, 0) = 0 := by
    by_contra hn
    have hh := finiteOpenDeg_eq_zero_of_no_zero
      (show IsOpen (fiber (D.region V 0) x) from
        ((component_data hx).2.1 0).preimage (continuous_const.prodMk continuous_id))
      ((isBounded_finiteBigOpenBox I).subset (D.region_sub V 0 x))
      (show Continuous (fun z => D.F (x, z)) from D.cf.comp (continuous_const.prodMk continuous_id))
      (by
        intro z hz he
        have hne : z ≠ 0 := fun e => hn (e ▸ he)
        have hg := root_inside hx hxV z he
          ((continuous_const.prodMk continuous_id).closure_preimage_subset _ hz)
        exact (D.drop x hx.1 z he hne).1.not_ge (hmin _ hg))
    exact zero_ne_one (hh.symm.trans hd)
  by_contra! hma
  obtain ⟨W, hc, hw, hall, w, hw', hl, -⟩ := D.solo x hx.1 ((D.idle _ hx.1).2 hzero) hma
  have hv : W ⊆ V := hc.subset_connectedComponentIn hw fun z hz =>
    ⟨(hall z hz).1, (hall z hz).2.1.trans_lt hx.2⟩
  linarith [hmin w (hv hw'), D.pd]

def Good (D : Descent I) (c : ℝ) : Prop :=
  ∃ x ∈ D.level c, D.m x ≤ D.a ∧ D.deg (connectedComponentIn (D.level c) x) 0 x = 1

set_option maxHeartbeats 450000 in
-- Excision compares two nested preimages of the degree domains.
lemma change_region {V : Set (Space I)} {a : Space I} (ho : ∀ r, IsOpen (D.region V r))
    (he : ∀ z ∈ closure (fiber (D.region V D.d) a), D.F (a, z) = 0 → D.G (a, z) ∈ V) :
    D.deg V D.d a = D.deg V 0 a := by
  have op (r) : IsOpen (fiber (D.region V r) a) :=
    (ho r).preimage (continuous_const.prodMk continuous_id)
  have hb (r) := (isBounded_finiteBigOpenBox I).subset (D.region_sub V r a)
  have hc : Continuous (fun z => D.F (a, z)) := D.cf.comp (continuous_const.prodMk continuous_id)
  unfold deg index
  refine finiteOpenDeg_excision (op 0) (op D.d) (hb 0) (hb D.d) ?_ hc ?_
  · intro u hu
    change u ∈ finiteBigOpenBox I ∧ (D.G (a, u) ∈ V ∨ D.q u < 0) at hu
    change u ∈ finiteBigOpenBox I ∧ (D.G (a, u) ∈ V ∨ D.q u < D.d)
    exact ⟨hu.1, hu.2.imp_right (fun e => e.trans D.pd)⟩
  · exact fun z hz h => hz.2 ⟨D.inside _ _ h, .inl (he z hz.1 h)⟩

set_option maxHeartbeats 400000 in
-- The two component degrees involve nested preimages and closure coercions.
/-- Descend a whole level. Along the high-margin component we include the
idle root throughout, even when its output is outside the lower component. -/
theorem lower (h : D.Good c) : D.Good (c - D.d) := by
  obtain ⟨z, hz, hmz, hd⟩ := h
  let V := connectedComponentIn (D.level c) z
  obtain ⟨v, hv, hmin⟩ := (component_data hz).2.2
  have hv' : v ∈ D.level c := connectedComponentIn_subset _ _ hv
  have eqv : V = connectedComponentIn (D.level c) v := connectedComponentIn_eq hv
  have hdv : D.deg V 0 v = 1 := (component_deg hz v hv).symm.trans hd
  have hm := min_idle hv' (eqv ▸ hdv) (eqv ▸ (show ∀ u ∈ V, D.L v ≤ D.L u from hmin))
  obtain ⟨W, hc, hvW, hw, x, hx, hmx⟩ := edge hv' hm
    ⟨z, eqv ▸ (show z ∈ V from mem_connectedComponentIn hz), hmz⟩
  have hw' (y) (hy : y ∈ W) : y ∈ V := eqv.symm ▸ (hw y hy).1
  have vx (y) (hy : y ∈ V) : y ∈ D.level c := connectedComponentIn_subset _ _ hy
  have hx' := vx _ (hw' x hx)
  obtain ⟨T, ht, hxt, hall, w, hwt, hl, hmw⟩ :=
    D.solo x hx'.1 (by linarith [(hw x hx).2, D.pa]) hmx
  have htV : T ⊆ V := by
    have he : V = connectedComponentIn (D.level c) x := connectedComponentIn_eq (hw' x hx)
    rw [he]
    exact ht.subset_connectedComponentIn hxt fun y hy =>
      ⟨(hall y hy).1, (hall y hy).2.1.trans_lt hx'.2⟩
  have hwc : w ∈ D.level (c - D.d) := ⟨(hall w hwt).1, hl.trans_lt (by linarith [hx'.2])⟩
  let C := connectedComponentIn (D.level (c - D.d)) w
  have hC : C ⊆ V := by
    rw [show V = connectedComponentIn (D.level c) w from connectedComponentIn_eq (htV hwt)]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hwc) fun y hy => by
        have hh : y ∈ D.level (c - D.d) := connectedComponentIn_subset _ _ hy
        exact ⟨hh.1, hh.2.trans (sub_lt_self _ D.pd)⟩
  have hhigh (y) (hy : y ∈ W ∪ T) : y ∈ D.level c ∧ D.a / 4 ≤ D.m y := by
    rcases hy with hy | hy
    · exact ⟨vx _ (hw' _ hy), by linarith [(hw y hy).2, D.pa]⟩
    · exact ⟨vx _ (htV hy), by linarith [(hall y hy).2.2, (hw x hx).2]⟩
  have hactive (y) (hy : y ∈ W ∪ T) (u) (he : D.F (y, u) = 0)
      (hb : (y, u) ∈ closure (D.region C D.d)) (hne : u ≠ 0) : D.G (y, u) ∈ C := by
    obtain ⟨⟨hP, hyc⟩, hm'⟩ := hhigh y hy
    obtain ⟨hq, hg⟩ := (D.drop y hP u he hne).2 hm'
    have hcl := (on_boundary hb).resolve_right hq.not_ge
    rw [show C = closure C ∩ D.level (c - D.d) from (component_data hwc).1.symm]
    exact ⟨hcl, D.maps _, hg.trans_lt (by linarith)⟩
  have hop : IsOpen (D.region C D.d) := (component_data hwc).2.1 _
  have hmove : D.deg C D.d v = D.deg C D.d w := by
    refine index_constant D.cf hop (D.region_sub C D.d) (hc.union x hx hxt ht)
      ?_ (.inl hvW) (.inr hwt)
    intro y hy u he hb
    refine ⟨D.inside _ _ he, ?_⟩
    by_cases hn : u = 0
    · subst u; exact .inr (D.q0.trans_lt D.pd)
    · exact .inl (hactive _ hy _ he hb hn)
  have hone : D.deg C D.d v = 1 := by
    refine index_idle (x := v) D.cf hop (fun a =>
      (isBounded_finiteBigOpenBox I).subset (D.region_sub C D.d a))
      ⟨mem_finiteBigOpenBox_of_Icc (fun j => ⟨le_rfl, zero_le_one⟩), .inr (D.q0.trans_lt D.pd)⟩
      ?_ (D.strict _ hv'.1 (D.pa.trans hm))
    intro u hu he
    by_contra hn
    have hg := hactive v (.inl hvW) u he
      ((continuous_const.prodMk continuous_id).closure_preimage_subset _ hu) hn
    exact (D.drop v hv'.1 u he hn).1.not_ge (hmin _ (hC hg))
  refine ⟨w, hwc, hmw, ?_⟩
  change D.deg C 0 w = 1
  rw [← hone, hmove]
  symm
  apply change_region (D := D) (V := C) (a := w) (component_data hwc).2.1
  intro u hu he
  by_cases hn : u = 0
  · subst u; rw [(D.idle w hwc.1).1]; exact mem_connectedComponentIn hwc
  · exact hactive w (.inr hwt) u he
      ((continuous_const.prodMk continuous_id).closure_preimage_subset _ hu) hn

theorem impossible (D : Descent I) : False := by
  obtain ⟨x, hx, hm⟩ := D.seed
  obtain ⟨y, _, hmax⟩ := D.compact.exists_isMaxOn ⟨x, hx⟩ D.cont.continuousOn
  let c := D.L y + 1
  have ht : D.level c = D.P := by
    refine Subset.antisymm (fun _ h => h.1) fun z hz => ⟨hz, ?_⟩
    exact (isMaxOn_iff.mp hmax _ hz).trans_lt (lt_add_one _)
  have htop : D.Good c := by
    refine ⟨x, ht.symm ▸ hx, hm, ?_⟩
    rw [ht, D.convex.isPreconnected.connectedComponentIn hx]
    have eq : fiber (D.region D.P 0) x = finiteBigOpenBox I :=
      Subset.antisymm (D.region_sub _ _ _) (fun z hz => ⟨hz, .inl (D.maps _)⟩)
    have hb := (isBounded_finiteBigOpenBox I).subset (D.region_sub D.P 0 x)
    exact (finiteOpenDeg_congr_set (hbdd₁ := hb) (hbdd₂ := isBounded_finiteBigOpenBox I)
      eq (fun z => D.F (x, z))).trans (D.total x)
  have hlow (n : ℕ) : D.Good (c - n * D.d) := by
    induction n with
    | zero => simpa using htop
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact lower ih
  obtain ⟨n, hn⟩ := exists_nat_gt (c / D.d)
  obtain ⟨w, ⟨hw, hw'⟩, -⟩ := hlow n
  linarith [D.nn w hw, (div_lt_iff₀ D.pd).mp hn]

end Descent

end Uniform.Frontier.CardozoQuittingSPE2026
