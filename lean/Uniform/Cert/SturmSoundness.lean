/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Connected.Basic
public import Uniform.Cert.Sturm

/-!
# General-Degree Sturm Multiplicity Soundness (`Uniform.Cert.SturmSoundness`)

Closes the Phase 9 open P5 subgoal by proving Sturm's real-root counting theorem for
arbitrary-degree square-free rational polynomials:

1. **List Sign-Change Invariance (`countChanges_filter_eq_of_signPerturb`)**:
   Replacing any interior zero entry between opposite nonzero signs (`a ≠ c`, `a, c ≠ 0`) by any
   sign in `{-1, 0, 1}` leaves the filtered sign-variation count invariant.
2. **Abstract Real Sturm Sequence Theorem (`realSignVariations_drop_eq_card_roots`)**:
   For any real Sturm sequence `L` starting at `(p, p')` with nonzero tail and opposite-sign
   adjacent zero property, `realSignVariations L a - realSignVariations L b` equals the exact
   cardinality of `{x ∈ (a, b) | p.eval x = 0}`.
3. **Computable `List ℚ` → `Polynomial ℚ` Soundness**:
   Proves exact Euclidean division, GCD common-root, and Sturm-chain invariants for
   `trimPoly`, `polyDeriv`, `polySub`, `polyNeg`, `polyShift`, `polyScale`, `polyRem`,
   `polyGcd`, `isSquareFree`, and `sturmChain` in `Uniform.Phase8.SturmCert`.
4. **Main Theorems**:
   - `sturmVariationDrop_eq_card_roots`: exact root count equality for arbitrary square-free
     `coeffs : List ℚ` and rational endpoints `lo < hi` with `polyEval coeffs lo ≠ 0`,
     `polyEval coeffs hi ≠ 0`.
   - `SturmCert.unique_real_root`: every `SturmCert` of arbitrary degree `d` certifies a
     unique real root `∃! x ∈ (lo, hi)` of `c.poly.map (algebraMap ℚ ℝ)`.
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Finset
open Uniform.Phase8.SturmCert
open Uniform.Cert.Sturm

namespace Uniform.Cert.Sturm

/-! ## Section 1: Pure `List Int` Sign-Variation Invariance -/

/-- Exact real sign in `{-1, 0, 1}`. -/
def realSign (r : ℝ) : Int :=
  if 0 < r then 1 else if r < 0 then -1 else 0

lemma realSign_rat (q : ℚ) : realSign (q : ℝ) = ratSign q := by
  unfold realSign ratSign
  rcases lt_trichotomy q 0 with hlt | rfl | hgt
  · have hr : (q : ℝ) < 0 := by exact_mod_cast hlt
    have hnot : ¬ (0 : ℝ) < (q : ℝ) := not_lt.mpr hr.le
    have hnotq : ¬ (q > 0) := not_lt.mpr hlt.le
    simp [hr, hnot, hlt, hnotq]
  · simp
  · have hr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hgt
    have hgt' : q > 0 := hgt
    simp [hr, hgt']

lemma realSign_mem (r : ℝ) : realSign r = 1 ∨ realSign r = -1 ∨ realSign r = 0 := by
  unfold realSign
  split_ifs <;> simp

lemma realSign_eq_zero_iff (r : ℝ) : realSign r = 0 ↔ r = 0 := by
  unfold realSign
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hnot : ¬ (0 < r) := not_lt.mpr hlt.le
    simp [hlt, hnot, ne_of_lt hlt]
  · simp
  · simp [hgt, ne_of_gt hgt]

lemma realSign_mul_neg_iff {a b : ℝ} :
    a * b < 0 ↔ realSign a ≠ 0 ∧ realSign b ≠ 0 ∧ realSign a ≠ realSign b := by
  unfold realSign
  constructor
  · intro h
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha, hb, not_lt.mpr hb.le]
    · simp [ha, hb, not_lt.mpr ha.le]
  · rintro ⟨ha, hb, hne⟩
    split_ifs at ha hb hne <;> try contradiction
    · exact mul_neg_of_pos_of_neg ‹0 < a› ‹b < 0›
    · exact mul_neg_of_neg_of_pos ‹a < 0› ‹0 < b›

lemma realSign_eq_of_mul_pos {a b : ℝ} (h : 0 < a * b) : realSign a = realSign b := by
  unfold realSign
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp [ha, hb]
  · simp [ha, hb, not_lt.mpr ha.le, not_lt.mpr hb.le]

private lemma mul_pos_of_realSign_eq {a b : ℝ} (hb : b ≠ 0) (heq : realSign a = realSign b) :
    0 < a * b := by
  rcases lt_trichotomy b 0 with hlt | rfl | hgt
  · have hsb : realSign b = -1 := by simp [realSign, hlt, not_lt.mpr hlt.le]
    rw [hsb] at heq
    have ha : a < 0 := by
      unfold realSign at heq
      split_ifs at heq with h1 h2
      · exact h2
    exact mul_pos_of_neg_of_neg ha hlt
  · exact absurd rfl hb
  · have hsb : realSign b = 1 := by simp [realSign, hgt]
    rw [hsb] at heq
    have ha : 0 < a := by
      unfold realSign at heq
      split_ifs at heq with h1 h2
      · exact h1
      · omega
    exact mul_pos ha hgt

/-- Sign variations of a list of real polynomials at `x : ℝ`. -/
def realSignVariations (L : List (Polynomial ℝ)) (x : ℝ) : ℕ :=
  countChanges ((L.map fun p => realSign (p.eval x)).filter fun s => decide (s ≠ 0))

/-- Sign list invariant for perturbing interior zeros between opposite nonzero signs. -/
private def SignPerturb : List Int → List Int → Prop
  | [], [] => True
  | [a], [b] => a ≠ 0 ∧ b = a
  | a :: b :: us, a' :: b' :: vs =>
    a ≠ 0 ∧ a' = a ∧
    (if b = 0 then
      match us, vs with
      | c :: us', c' :: vs' =>
        c ≠ 0 ∧ a ≠ c ∧ c' = c ∧ (b' = 0 ∨ b' = a ∨ b' = c) ∧ SignPerturb (c :: us') (c' :: vs')
      | _, _ => False
    else
      b' = b ∧ SignPerturb (b :: us) (b' :: vs))
  | _, _ => False

private lemma countChanges_filter_eq_of_signPerturb :
    ∀ (u v : List Int), SignPerturb u v →
      countChanges (v.filter fun s => decide (s ≠ 0)) =
        countChanges (u.filter fun s => decide (s ≠ 0))
  | [], [], _ => rfl
  | [a], [b], h => by
    unfold SignPerturb at h
    obtain ⟨_, rfl⟩ := h
    rfl
  | a :: b :: us, a' :: b' :: vs, h => by
    unfold SignPerturb at h
    obtain ⟨ha, rfl, hrest⟩ := h
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte] at hrest
      cases us with
      | nil => exact False.elim hrest
      | cons c us' =>
        cases vs with
        | nil => exact False.elim hrest
        | cons c' vs' =>
          obtain ⟨hc, hac, rfl, hb', hsub⟩ := hrest
          have ih := countChanges_filter_eq_of_signPerturb (c' :: us') (c' :: vs') hsub
          have ha_dec : decide (a' ≠ 0) = true := decide_eq_true ha
          have hc_dec : decide (c' ≠ 0) = true := decide_eq_true hc
          have h0_dec : decide ((0 : Int) ≠ 0) = false := by decide
          simp only [List.filter_cons, ha_dec, hc_dec, h0_dec, Bool.false_eq_true,
            ↓reduceIte] at ih ⊢
          rcases hb' with rfl | rfl | rfl
          · simp only [h0_dec, Bool.false_eq_true, ↓reduceIte, countChanges, ih]
          · simp only [ha_dec, ↓reduceIte, countChanges, ne_self_iff_false, zero_add, ih]
          · simp only [hc_dec, ↓reduceIte, countChanges, ne_self_iff_false, ih]
            omega
    · simp only [hb, ↓reduceIte] at hrest
      obtain ⟨rfl, hsub⟩ := hrest
      have ih := countChanges_filter_eq_of_signPerturb (b' :: us) (b' :: vs) hsub
      have ha_dec : decide (a' ≠ 0) = true := decide_eq_true ha
      have hb_dec : decide (b' ≠ 0) = true := decide_eq_true hb
      simp only [List.filter_cons, ha_dec, hb_dec, ↓reduceIte, countChanges] at ih ⊢
      omega
  | [], _ :: _, h => by simp [SignPerturb] at h
  | _ :: _, [], h => by simp [SignPerturb] at h
  | [_], _ :: _ :: _, h => by simp [SignPerturb] at h
  | _ :: _ :: _, [_], h => by simp [SignPerturb] at h

/-- Core Sturm adjacent-sign property for a real polynomial list:
- nonempty,
- last element has no real roots,
- whenever an interior element vanishes at `x`, its two neighbors have strictly opposite signs. -/
def IsSturmTail (L : List (Polynomial ℝ)) : Prop :=
  L ≠ [] ∧
  (∀ hne : L ≠ [], ∀ x : ℝ, (L.getLast hne).eval x ≠ 0) ∧
  (∀ (i : ℕ) (hi : i + 2 < L.length) (x : ℝ),
    L[i + 1].eval x = 0 → L[i].eval x * L[i + 2].eval x < 0)

private lemma isSturmTail_cons_tail {p q : Polynomial ℝ} {rest : List (Polynomial ℝ)}
    (h : IsSturmTail (p :: q :: rest)) : IsSturmTail (q :: rest) := by
  refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
  · intro _ x
    have hlast : (p :: q :: rest).getLast (List.cons_ne_nil _ _) =
        (q :: rest).getLast (List.cons_ne_nil _ _) := rfl
    rw [← hlast]
    exact h.2.1 (List.cons_ne_nil _ _) x
  · intro i hi x hx
    exact h.2.2 (i + 1) (by simpa using Nat.succ_lt_succ hi) x hx

private lemma signPerturb_of_isSturmTail :
    ∀ (L : List (Polynomial ℝ)), IsSturmTail L →
      ∀ (x₀ x : ℝ),
        (∀ p ∈ L, p.eval x₀ ≠ 0 → realSign (p.eval x) = realSign (p.eval x₀)) →
        (∀ hne : L ≠ [], (L.head hne).eval x₀ ≠ 0) →
        SignPerturb (L.map fun p => realSign (p.eval x₀)) (L.map fun p => realSign (p.eval x))
  | [], hL, _, _, _, _ => absurd rfl hL.1
  | [p], _, x₀, x, hpres, hhead => by
    have hp0 : p.eval x₀ ≠ 0 := hhead (List.cons_ne_nil _ _)
    unfold SignPerturb
    exact ⟨(realSign_eq_zero_iff _).not.mpr hp0, hpres p (by simp) hp0⟩
  | p :: q :: rest, hL, x₀, x, hpres, hhead => by
    have hp0 : p.eval x₀ ≠ 0 := hhead (List.cons_ne_nil _ _)
    have hp_sgn : realSign (p.eval x₀) ≠ 0 := (realSign_eq_zero_iff _).not.mpr hp0
    have hp_eq : realSign (p.eval x) = realSign (p.eval x₀) := hpres p (by simp) hp0
    simp only [List.map_cons]
    unfold SignPerturb
    refine ⟨hp_sgn, hp_eq, ?_⟩
    by_cases hq0 : q.eval x₀ = 0
    · have hq_sgn : realSign (q.eval x₀) = 0 := (realSign_eq_zero_iff _).mpr hq0
      simp only [hq_sgn, ↓reduceIte]
      cases rest with
      | nil =>
        have hlast := hL.2.1 (List.cons_ne_nil _ _) x₀
        simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast
        exact absurd hq0 hlast
      | cons r rest' =>
        have hopp : p.eval x₀ * r.eval x₀ < 0 := hL.2.2 0 (by simp) x₀ hq0
        obtain ⟨_, hr_sgn, hpr_ne⟩ := realSign_mul_neg_iff.mp hopp
        have hr0 : r.eval x₀ ≠ 0 := (realSign_eq_zero_iff _).not.mp hr_sgn
        have hr_eq : realSign (r.eval x) = realSign (r.eval x₀) := hpres r (by simp) hr0
        have hq_mem : realSign (q.eval x) = 0 ∨ realSign (q.eval x) = realSign (p.eval x₀) ∨
            realSign (q.eval x) = realSign (r.eval x₀) := by
          rcases realSign_mem (q.eval x) with h1 | hm1 | h0
          · rcases realSign_mem (p.eval x₀) with hp1 | hpm1 | hp0'
            · exact Or.inr (Or.inl (h1.trans hp1.symm))
            · rcases realSign_mem (r.eval x₀) with hr1 | hrm1 | hr0'
              · exact Or.inr (Or.inr (h1.trans hr1.symm))
              · exact absurd (hpm1.trans hrm1.symm) hpr_ne
              · exact absurd hr0' hr_sgn
            · exact absurd hp0' hp_sgn
          · rcases realSign_mem (p.eval x₀) with hp1 | hpm1 | hp0'
            · rcases realSign_mem (r.eval x₀) with hr1 | hrm1 | hr0'
              · exact absurd (hp1.trans hr1.symm) hpr_ne
              · exact Or.inr (Or.inr (hm1.trans hrm1.symm))
              · exact absurd hr0' hr_sgn
            · exact Or.inr (Or.inl (hm1.trans hpm1.symm))
            · exact absurd hp0' hp_sgn
          · exact Or.inl h0
        have htail2 : IsSturmTail (r :: rest') :=
          isSturmTail_cons_tail (isSturmTail_cons_tail hL)
        have hsub := signPerturb_of_isSturmTail (r :: rest') htail2 x₀ x
          (fun t ht => hpres t (by simp [ht])) (fun _ => hr0)
        simpa only [List.map_cons] using ⟨hr_sgn, hpr_ne, hr_eq, hq_mem, hsub⟩
    · have hq_sgn : realSign (q.eval x₀) ≠ 0 := (realSign_eq_zero_iff _).not.mpr hq0
      simp only [hq_sgn, ↓reduceIte]
      have hq_eq : realSign (q.eval x) = realSign (q.eval x₀) := hpres q (by simp) hq0
      have htail1 : IsSturmTail (q :: rest) := isSturmTail_cons_tail hL
      have hsub := signPerturb_of_isSturmTail (q :: rest) htail1 x₀ x
        (fun t ht => hpres t (by simp [ht])) (fun _ => hq0)
      simpa only [List.map_cons] using ⟨hq_eq, hsub⟩

/-! ## Section 2: Local Invariance, Root-Crossing Drop, and Global Real Sturm Theorem -/

/-- For any finite list of real polynomials and point `x₀`, there is a ball `(x₀ - δ, x₀ + δ)`
where every polynomial nonzero at `x₀` preserves its exact sign. -/
private lemma exists_sign_preserving_ball (L : List (Polynomial ℝ)) (x₀ : ℝ) :
    ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ →
      ∀ p ∈ L, p.eval x₀ ≠ 0 → realSign (p.eval x) = realSign (p.eval x₀) := by
  induction L with
  | nil =>
    exact ⟨1, one_pos, fun _ _ _ hp => (List.not_mem_nil hp).elim⟩
  | cons p ps ih =>
    obtain ⟨δ₁, hδ₁, hps⟩ := ih
    by_cases hp0 : p.eval x₀ = 0
    · refine ⟨δ₁, hδ₁, fun x hx q hq hq0 => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd hp0 hq0
      · exact hps x hx q hq' hq0
    · have hcont : ContinuousAt (fun x : ℝ => p.eval x) x₀ :=
        (Polynomial.continuous p).continuousAt
      have hev : ∀ᶠ x in 𝓝 x₀, 0 < p.eval x * p.eval x₀ := by
        have hpos : 0 < p.eval x₀ * p.eval x₀ := mul_self_pos.mpr hp0
        exact (hcont.mul continuousAt_const).eventually (lt_mem_nhds hpos)
      obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx q hq hq0 => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · have hdist : dist x x₀ < δ₂ := by
          rw [Real.dist_eq]
          exact lt_of_lt_of_le hx (min_le_right _ _)
        exact realSign_eq_of_mul_pos (hball hdist)
      · exact hps x (lt_of_lt_of_le hx (min_le_left _ _)) q hq' hq0

/-- Local invariance of `realSignVariations` around any non-root of the leading polynomial. -/
theorem realSignVariations_locally_constant_at_nonroot
    {L : List (Polynomial ℝ)} (hL : IsSturmTail L) (x₀ : ℝ)
    (hhead : (L.head hL.1).eval x₀ ≠ 0) :
    ∃ δ > 0, ∀ x : ℝ, |x - x₀| < δ → realSignVariations L x = realSignVariations L x₀ := by
  obtain ⟨δ, hδ, hpres⟩ := exists_sign_preserving_ball L x₀
  refine ⟨δ, hδ, fun x hx => ?_⟩
  unfold realSignVariations
  exact countChanges_filter_eq_of_signPerturb _ _
    (signPerturb_of_isSturmTail L hL x₀ x (hpres x hx) fun _ => hhead)

/-- A full real Sturm sequence for `p : Polynomial ℝ` starts with `p :: p.derivative :: rest`
and satisfies `IsSturmTail`. -/
def IsRealSturmSeq (p : Polynomial ℝ) (L : List (Polynomial ℝ)) : Prop :=
  ∃ rest : List (Polynomial ℝ),
    L = p :: p.derivative :: rest ∧
    IsSturmTail L ∧
    (∀ x : ℝ, p.eval x = 0 → p.derivative.eval x ≠ 0)

/-- Across any root `r` of `p`, the Sturm sign variation count drops by **exactly 1**. -/
theorem realSignVariations_drop_one_at_root
    {p : Polynomial ℝ} {L : List (Polynomial ℝ)} (hS : IsRealSturmSeq p L)
    {r : ℝ} (hr : p.eval r = 0) :
    ∃ δ > 0, ∀ x₁ x₂ : ℝ, r - δ < x₁ → x₁ < r → r < x₂ → x₂ < r + δ →
      realSignVariations L x₁ = realSignVariations L x₂ + 1 := by
  obtain ⟨rest, rfl, hTail, hSimple⟩ := hS
  have hd_ne : p.derivative.eval r ≠ 0 := hSimple r hr
  have hTail' : IsSturmTail (p.derivative :: rest) := isSturmTail_cons_tail hTail
  -- 1. Tail variation invariance around `r`
  obtain ⟨δ₁, hδ₁, htail_inv⟩ :=
    realSignVariations_locally_constant_at_nonroot hTail' r hd_ne
  -- 2. Factor `p = (X - C r) * q` so `p.eval x = (x - r) * q.eval x` and `q.eval r = p'(r)`
  have hdvd : (X - C r) ∣ p := Polynomial.dvd_iff_isRoot.mpr hr
  obtain ⟨q, hq⟩ := hdvd
  have hqr : q.eval r = p.derivative.eval r := by
    have hdp := congrArg Polynomial.derivative hq
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul] at hdp
    have hev := congrArg (Polynomial.eval r) hdp
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
    exact hev.symm
  -- 3. Preserve signs of both `p.derivative` and `q` around `r`
  obtain ⟨δ₂, hδ₂, hpres⟩ := exists_sign_preserving_ball [p.derivative, q] r
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x₁ x₂ hx₁lo hx₁hi hx₂lo hx₂hi => ?_⟩
  have hdist1 : |x₁ - r| < min δ₁ δ₂ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdist2 : |x₂ - r| < min δ₁ δ₂ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdist1_2 : |x₁ - r| < δ₂ := lt_of_lt_of_le hdist1 (min_le_right _ _)
  have hdist2_2 : |x₂ - r| < δ₂ := lt_of_lt_of_le hdist2 (min_le_right _ _)
  have hqr_ne : q.eval r ≠ 0 := by rw [hqr]; exact hd_ne
  have hd_nz : realSign (p.derivative.eval r) ≠ 0 := (realSign_eq_zero_iff _).not.mpr hd_ne
  have hq1_sgn : realSign (q.eval x₁) = realSign (p.derivative.eval r) := by
    rw [← hqr]; exact hpres x₁ hdist1_2 q (by simp) hqr_ne
  have hq2_sgn : realSign (q.eval x₂) = realSign (p.derivative.eval r) := by
    rw [← hqr]; exact hpres x₂ hdist2_2 q (by simp) hqr_ne
  have hd1_eq : realSign (p.derivative.eval x₁) = realSign (p.derivative.eval r) :=
    hpres x₁ hdist1_2 p.derivative (by simp) hd_ne
  have hd2_eq : realSign (p.derivative.eval x₂) = realSign (p.derivative.eval r) :=
    hpres x₂ hdist2_2 p.derivative (by simp) hd_ne
  have hp1_eq : p.eval x₁ = (x₁ - r) * q.eval x₁ := by
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hp2_eq : p.eval x₂ = (x₂ - r) * q.eval x₂ := by
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hp1_neg : p.eval x₁ * p.derivative.eval r < 0 := by
    rw [hp1_eq, mul_assoc]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hx₁hi) (mul_pos_of_realSign_eq hd_ne hq1_sgn)
  have hp2_pos : 0 < p.eval x₂ * p.derivative.eval r := by
    rw [hp2_eq, mul_assoc]
    exact mul_pos (sub_pos.mpr hx₂lo) (mul_pos_of_realSign_eq hd_ne hq2_sgn)
  obtain ⟨hp1_nz, _, hp1_ne_hd⟩ := realSign_mul_neg_iff.mp hp1_neg
  have hp2_eq_hd : realSign (p.eval x₂) = realSign (p.derivative.eval r) :=
    realSign_eq_of_mul_pos hp2_pos
  have hp2_nz : realSign (p.eval x₂) ≠ 0 := by rw [hp2_eq_hd]; exact hd_nz
  have hvar1 : realSignVariations (p :: p.derivative :: rest) x₁ =
      1 + realSignVariations (p.derivative :: rest) x₁ := by
    unfold realSignVariations
    simp only [List.map_cons, List.filter_cons, decide_eq_true hp1_nz,
      decide_eq_true (hd1_eq ▸ hd_nz), ↓reduceIte, countChanges]
    rw [hd1_eq]
    simp [hp1_ne_hd]
  have hvar2 : realSignVariations (p :: p.derivative :: rest) x₂ =
      realSignVariations (p.derivative :: rest) x₂ := by
    unfold realSignVariations
    simp only [List.map_cons, List.filter_cons, decide_eq_true hp2_nz,
      decide_eq_true (hd2_eq ▸ hd_nz), ↓reduceIte, countChanges]
    rw [hd2_eq, hp2_eq_hd]
    simp
  have htail_eq1 : realSignVariations (p.derivative :: rest) x₁ =
      realSignVariations (p.derivative :: rest) r :=
    htail_inv x₁ (lt_of_lt_of_le hdist1 (min_le_left _ _))
  have htail_eq2 : realSignVariations (p.derivative :: rest) x₂ =
      realSignVariations (p.derivative :: rest) r :=
    htail_inv x₂ (lt_of_lt_of_le hdist2 (min_le_left _ _))
  omega

/-- A locally constant function `f : ℝ → ℕ` on `[u, v]` is constant on `[u, v]`. -/
private lemma eq_of_locally_constant_on_Icc {f : ℝ → ℕ} {u v : ℝ} (huv : u ≤ v)
    (hloc : ∀ x ∈ Set.Icc u v, ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → f y = f x) :
    f u = f v := by
  let U : Set ℝ := {y | ∃ x ∈ Set.Icc u v, f x = f u ∧ ∃ δ > 0,
    (∀ z, |z - x| < δ → f z = f x) ∧ |y - x| < δ}
  let V : Set ℝ := {y | ∃ x ∈ Set.Icc u v, f x ≠ f u ∧ ∃ δ > 0,
    (∀ z, |z - x| < δ → f z = f x) ∧ |y - x| < δ}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hx, hfx, δ, hδ, hconst, hyx⟩
    refine ⟨Metric.ball x δ, ?_, Metric.isOpen_ball,
      by simpa [Metric.mem_ball, Real.dist_eq] using hyx⟩
    intro z hz
    exact ⟨x, hx, hfx, δ, hδ, hconst, by simpa [Metric.mem_ball, Real.dist_eq] using hz⟩
  have hV_open : IsOpen V := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hx, hfx, δ, hδ, hconst, hyx⟩
    refine ⟨Metric.ball x δ, ?_, Metric.isOpen_ball,
      by simpa [Metric.mem_ball, Real.dist_eq] using hyx⟩
    intro z hz
    exact ⟨x, hx, hfx, δ, hδ, hconst, by simpa [Metric.mem_ball, Real.dist_eq] using hz⟩
  have hcover : Set.Icc u v ⊆ U ∪ V := by
    intro x hx
    obtain ⟨δ, hδ, hconst⟩ := hloc x hx
    by_cases hfx : f x = f u
    · exact Or.inl ⟨x, hx, hfx, δ, hδ, hconst, by simpa using hδ⟩
    · exact Or.inr ⟨x, hx, hfx, δ, hδ, hconst, by simpa using hδ⟩
  have hdisj : (Set.Icc u v ∩ (U ∩ V)) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hyU hyV
    rcases hyU with ⟨x₁, _, hfx₁, δ₁, _, hc₁, hy₁⟩
    rcases hyV with ⟨x₂, _, hfx₂, δ₂, _, hc₂, hy₂⟩
    have h1 : f y = f x₁ := hc₁ y hy₁
    have h2 : f y = f x₂ := hc₂ y hy₂
    exact hfx₂ (h2.symm.trans (h1.trans hfx₁))
  have huU : u ∈ Set.Icc u v ∩ U := by
    obtain ⟨δ, hδ, hconst⟩ := hloc u ⟨le_rfl, huv⟩
    exact ⟨⟨le_rfl, huv⟩, u, ⟨le_rfl, huv⟩, rfl, δ, hδ, hconst, by simpa using hδ⟩
  by_contra hne
  have hvV : v ∈ Set.Icc u v ∩ V := by
    obtain ⟨δ, hδ, hconst⟩ := hloc v ⟨huv, le_rfl⟩
    exact ⟨⟨huv, le_rfl⟩, v, ⟨huv, le_rfl⟩, Ne.symm hne, δ, hδ, hconst, by simpa using hδ⟩
  have hnonempty :=
    isPreconnected_Icc (a := u) (b := v) U V hU_open hV_open hcover ⟨u, huU⟩ ⟨v, hvV⟩
  rw [hdisj] at hnonempty
  exact Set.not_nonempty_empty hnonempty

/-- On any interval `[u, v]` containing no roots of `p`, `realSignVariations` is unchanged. -/
theorem realSignVariations_eq_of_no_roots
    {p : Polynomial ℝ} {L : List (Polynomial ℝ)} (hS : IsRealSturmSeq p L)
    {u v : ℝ} (huv : u ≤ v) (hno : ∀ x ∈ Set.Icc u v, p.eval x ≠ 0) :
    realSignVariations L u = realSignVariations L v := by
  obtain ⟨rest, rfl, hTail, _⟩ := hS
  exact eq_of_locally_constant_on_Icc huv fun x hx =>
    realSignVariations_locally_constant_at_nonroot hTail x (hno x hx)

/-- **General-Degree Real Sturm's Theorem (`realSignVariations_drop_eq_card_roots`):**
For any real Sturm sequence `L` of `p : Polynomial ℝ` and interval `(a, b)` (`a < b`) with
`p.eval a ≠ 0` and `p.eval b ≠ 0`, the sign-variation drop `V(a) - V(b)` equals the exact
number of distinct real roots of `p` in `(a, b)`. -/
theorem realSignVariations_drop_eq_card_roots
    {p : Polynomial ℝ} {L : List (Polynomial ℝ)} (hS : IsRealSturmSeq p L)
    (hp0 : p ≠ 0) :
    ∀ (k : ℕ) (a b : ℝ), a < b → p.eval a ≠ 0 → p.eval b ≠ 0 →
      (p.roots.toFinset.filter fun x : ℝ => a < x ∧ x < b).card = k →
      (realSignVariations L a : Int) - (realSignVariations L b : Int) = (k : Int) := by
  intro k
  induction k with
  | zero =>
    intro a b hab ha hb hcard
    have hno : ∀ x ∈ Set.Icc a b, p.eval x ≠ 0 := by
      intro x hx hpx
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · exact ha hpx
      rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact hb hpx
      have hmem : x ∈ p.roots.toFinset.filter (fun y : ℝ => a < y ∧ y < b) := by
        simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
        exact ⟨hpx, hax, hxb⟩
      have hempty := Finset.card_eq_zero.mp hcard
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    have heq := realSignVariations_eq_of_no_roots hS hab.le hno
    omega
  | succ k ih =>
    intro a b hab ha hb hcard
    let R := p.roots.toFinset.filter (fun x : ℝ => a < x ∧ x < b)
    have hRcard : R.card = k + 1 := hcard
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    let r : ℝ := R.min' hRne
    have hr_mem : r ∈ R := Finset.min'_mem R hRne
    have hr_spec : p.eval r = 0 ∧ a < r ∧ r < b := by
      have hm := hr_mem
      simp only [R, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp0] at hm
      exact hm
    have hr_min : ∀ y ∈ R, r ≤ y := fun y hy => Finset.min'_le R y hy
    obtain ⟨δ₀, hδ₀, hdrop⟩ := realSignVariations_drop_one_at_root hS hr_spec.1
    let R' := R.erase r
    have hgap_other : ∃ δ₁ > 0, ∀ y ∈ R', r + δ₁ < y := by
      by_cases hR' : R'.Nonempty
      · let r₂ := R'.min' hR'
        have hr₂_mem : r₂ ∈ R' := Finset.min'_mem R' hR'
        have hr₂_ne : r₂ ≠ r := Finset.ne_of_mem_erase hr₂_mem
        have hr₂_in : r₂ ∈ R := Finset.mem_of_mem_erase hr₂_mem
        have hr_lt_r₂ : r < r₂ := lt_of_le_of_ne (hr_min r₂ hr₂_in) hr₂_ne.symm
        refine ⟨(r₂ - r) / 2, by linarith, fun y hy => ?_⟩
        have hle : r₂ ≤ y := Finset.min'_le R' y hy
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hR'
        exact ⟨1, one_pos, fun y hy => by rw [hR'] at hy; exact (Finset.notMem_empty y hy).elim⟩
    obtain ⟨δ₁, hδ₁, hother⟩ := hgap_other
    let δ : ℝ := min (δ₀ / 2) (min ((r - a) / 2) (min ((b - r) / 2) δ₁))
    have hδ_pos : 0 < δ := by
      have h1 : 0 < δ₀ / 2 := half_pos hδ₀
      have h2 : 0 < (r - a) / 2 := half_pos (sub_pos.mpr hr_spec.2.1)
      have h3 : 0 < (b - r) / 2 := half_pos (sub_pos.mpr hr_spec.2.2)
      exact lt_min h1 (lt_min h2 (lt_min h3 hδ₁))
    have hδ_lt0 : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
    have hδ_lt_ra : δ < r - a :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
        (half_lt_self (sub_pos.mpr hr_spec.2.1))
    have hδ_lt_br : δ < b - r :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        (half_lt_self (sub_pos.mpr hr_spec.2.2))
    have hδ_le_1 : δ ≤ δ₁ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    let x₁ : ℝ := r - δ
    let x₂ : ℝ := r + δ
    have hdrop_r : realSignVariations L x₁ = realSignVariations L x₂ + 1 :=
      hdrop x₁ x₂ (by linarith) (by linarith) (by linarith) (by linarith)
    have hno_left : ∀ x ∈ Set.Icc a x₁, p.eval x ≠ 0 := by
      intro x hx hpx
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · exact ha hpx
      have hmem : x ∈ R := by
        simp only [R, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
        exact ⟨hpx, hax, by linarith [hx.2, hr_spec.2.2]⟩
      have hle := hr_min x hmem
      linarith [hx.2]
    have hleft_eq : realSignVariations L a = realSignVariations L x₁ :=
      realSignVariations_eq_of_no_roots hS (by linarith) hno_left
    have hx₂_ne : p.eval x₂ ≠ 0 := by
      intro hpx₂
      have hmem : x₂ ∈ R := by
        simp only [R, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
        exact ⟨hpx₂, by linarith, by linarith⟩
      have hmem' : x₂ ∈ R' := Finset.mem_erase.mpr ⟨by linarith, hmem⟩
      have hgt := hother x₂ hmem'
      linarith
    have hR'_eq : p.roots.toFinset.filter (fun x : ℝ => x₂ < x ∧ x < b) = R' := by
      ext y
      simp only [R', R, Finset.mem_erase, Finset.mem_filter, Multiset.mem_toFinset,
        Polynomial.mem_roots hp0]
      constructor
      · rintro ⟨hy0, hyx₂, hyb⟩
        exact ⟨by linarith, hy0, by linarith, hyb⟩
      · rintro ⟨hyne, hy0, hya, hyb⟩
        have hmem' : y ∈ R' := by
          simp only [R', R, Finset.mem_erase, Finset.mem_filter, Multiset.mem_toFinset,
            Polynomial.mem_roots hp0]
          exact ⟨hyne, hy0, hya, hyb⟩
        have hgt := hother y hmem'
        exact ⟨hy0, by linarith, hyb⟩
    have hR'_card : (p.roots.toFinset.filter fun x : ℝ => x₂ < x ∧ x < b).card = k := by
      rw [hR'_eq, Finset.card_erase_of_mem hr_mem]
      omega
    have hih := ih x₂ b (by linarith) hx₂_ne hb hR'_card
    omega

/-! ## Section 3: Exact Soundness of `Uniform.Phase8.SturmCert` Computable Operations -/

private lemma length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.dropWhile_cons, List.length_cons]
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · exact le_rfl

private lemma getD_eq_getElem_local {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ, List.getElem_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

private lemma getD_eq_default_local {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  induction l generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.getD_cons_succ]
      exact ih i (Nat.le_of_succ_le_succ hi)

private lemma ofCoeffList_append (a b : List ℚ) :
    ofCoeffList (a ++ b) = ofCoeffList a + X ^ a.length * ofCoeffList b := by
  induction a with
  | nil => simp [ofCoeffList]
  | cons c cs ih =>
    simp only [List.cons_append, ofCoeffList, List.length_cons, ih, pow_succ']
    ring

private lemma ofCoeffList_replicate_zero (k : ℕ) :
    ofCoeffList (List.replicate k (0 : ℚ)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ofCoeffList, ih]

private lemma dropWhile_zero_ofCoeffList (l : List ℚ) :
    ofCoeffList (l.dropWhile (fun c => decide (c = 0))).reverse = ofCoeffList l.reverse := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c = 0
    · subst hc
      simp only [List.dropWhile_cons, decide_true, ↓reduceIte, List.reverse_cons]
      rw [ih, ofCoeffList_append]
      simp [ofCoeffList]
    · simp [hc]

/-- Trimming trailing zeros does not change the represented `Polynomial ℚ`. -/
theorem ofCoeffList_trimPoly (p : List ℚ) :
    ofCoeffList (trimPoly p) = ofCoeffList p := by
  unfold trimPoly
  simpa [List.reverse_reverse] using dropWhile_zero_ofCoeffList p.reverse

private lemma trimPoly_length_le (p : List ℚ) : (trimPoly p).length ≤ p.length := by
  unfold trimPoly
  rw [List.length_reverse]
  exact (length_dropWhile_le _ _).trans (by simp)

private lemma trimPoly_idem (p : List ℚ) : trimPoly (trimPoly p) = trimPoly p := by
  unfold trimPoly
  rw [List.reverse_reverse]
  congr 1
  generalize p.reverse = l
  induction l with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c = 0
    · subst hc
      simpa [List.dropWhile_cons] using ih
    · simp [hc]

private lemma trimPoly_last_ne_zero {p : List ℚ} (hne : trimPoly p ≠ []) :
    (trimPoly p).getLast hne ≠ 0 := by
  have hrev_ne : (p.reverse.dropWhile (fun c => decide (c = 0))) ≠ [] := by
    intro h
    apply hne
    unfold trimPoly
    rw [h]
    rfl
  have hhead_ne : (p.reverse.dropWhile (fun c => decide (c = 0))).head hrev_ne ≠ 0 := by
    generalize p.reverse = l at hrev_ne ⊢
    induction l with
    | nil => exact absurd rfl hrev_ne
    | cons c cs ih =>
      by_cases hc : c = 0
      · subst hc
        simp only [List.dropWhile_cons, decide_true, ↓reduceIte] at hrev_ne ⊢
        exact ih hrev_ne
      · simp [hc]
  have hget : (trimPoly p).getLast hne =
      (p.reverse.dropWhile (fun c => decide (c = 0))).head hrev_ne := by
    unfold trimPoly
    exact List.getLast_reverse _
  rw [hget]
  exact hhead_ne

private lemma polyLead_eq_getLast {p : List ℚ} (hne : trimPoly p ≠ []) :
    polyLead p = (trimPoly p).getLast hne := by
  unfold polyLead
  have hrev : (trimPoly p).reverse ≠ [] := by simp [hne]
  cases h : (trimPoly p).reverse with
  | nil => exact absurd h hrev
  | cons c cs =>
    have h1 : (trimPoly p).reverse.head hrev = c := by simp [h]
    have h2 : (trimPoly p).reverse.head hrev = (trimPoly p).getLast hne :=
      List.head_reverse hrev
    exact h1.symm.trans h2

private lemma polyLead_ne_zero {p : List ℚ} (hne : trimPoly p ≠ []) :
    polyLead p ≠ 0 := by
  rw [polyLead_eq_getLast hne]
  exact trimPoly_last_ne_zero hne

private lemma coeff_ofCoeffList (p : List ℚ) (k : ℕ) :
    (ofCoeffList p).coeff k = p.getD k 0 := by
  induction p generalizing k with
  | nil => simp [ofCoeffList]
  | cons c cs ih =>
    cases k with
    | zero => simp [ofCoeffList]
    | succ k => simp [ofCoeffList, ih]

private lemma ofCoeffList_eq_zero_iff (p : List ℚ) :
    ofCoeffList p = 0 ↔ trimPoly p = [] := by
  rw [← ofCoeffList_trimPoly p]
  constructor
  · intro h
    by_contra hne
    have hlast := trimPoly_last_ne_zero hne
    have hlen : 0 < (trimPoly p).length := List.length_pos_of_ne_nil hne
    have hc : (ofCoeffList (trimPoly p)).coeff ((trimPoly p).length - 1) = 0 := by rw [h]; simp
    rw [coeff_ofCoeffList] at hc
    have hget : (trimPoly p).getD ((trimPoly p).length - 1) 0 = (trimPoly p).getLast hne := by
      rw [getD_eq_getElem_local _ _ _ (by omega), List.getLast_eq_getElem]
    rw [hget] at hc
    exact hlast hc
  · intro h
    rw [h]
    rfl

private lemma ofCoeffList_polyScale (s : ℚ) (p : List ℚ) :
    ofCoeffList (polyScale s p) = C s * ofCoeffList p := by
  unfold polyScale
  rw [ofCoeffList_trimPoly]
  induction p with
  | nil => simp [ofCoeffList]
  | cons c cs ih =>
    simp only [List.map_cons, ofCoeffList, ih, map_mul]
    ring

private lemma ofCoeffList_polyNeg (p : List ℚ) :
    ofCoeffList (polyNeg p) = -ofCoeffList p := by
  unfold polyNeg
  rw [ofCoeffList_trimPoly]
  induction p with
  | nil => simp [ofCoeffList]
  | cons c cs ih =>
    simp only [List.map_cons, ofCoeffList, ih, map_neg]
    ring

private lemma ofCoeffList_polySubAux (p q : List ℚ) :
    ofCoeffList (polySubAux p q) = ofCoeffList p - ofCoeffList q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [polySubAux, ofCoeffList]
    | cons b bs ihq =>
      simp only [polySubAux, ofCoeffList, ihq, map_neg, zero_sub] at ihq ⊢
      ring
  | cons a as ihp =>
    cases q with
    | nil => simp [polySubAux, ofCoeffList]
    | cons b bs =>
      simp only [polySubAux, ofCoeffList, ihp bs, map_sub]
      ring

private lemma ofCoeffList_polySub (p q : List ℚ) :
    ofCoeffList (polySub p q) = ofCoeffList p - ofCoeffList q := by
  unfold polySub
  rw [ofCoeffList_trimPoly, ofCoeffList_polySubAux]

private lemma ofCoeffList_polyShift (k : ℕ) (p : List ℚ) :
    ofCoeffList (polyShift k p) = X ^ k * ofCoeffList p := by
  unfold polyShift
  rw [ofCoeffList_trimPoly, ofCoeffList_append, ofCoeffList_replicate_zero, List.length_replicate,
    zero_add]

private lemma ofCoeffList_polyDerivAux (idx : ℕ) (p : List ℚ) :
    ofCoeffList (polyDerivAux idx p) =
      C (idx : ℚ) * ofCoeffList p + X * Polynomial.derivative (ofCoeffList p) := by
  induction p generalizing idx with
  | nil => simp [polyDerivAux, ofCoeffList]
  | cons c cs ih =>
    simp only [polyDerivAux, ofCoeffList, ih (idx + 1), Polynomial.derivative_C, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, map_mul, Nat.cast_add,
      Nat.cast_one, map_add, map_one]
    ring

/-- Formal derivative `polyDeriv` matches `Polynomial.derivative` exactly. -/
theorem ofCoeffList_polyDeriv (p : List ℚ) :
    ofCoeffList (polyDeriv p) = Polynomial.derivative (ofCoeffList p) := by
  cases p with
  | nil => simp [polyDeriv, ofCoeffList]
  | cons c cs =>
    unfold polyDeriv
    rw [ofCoeffList_trimPoly, ofCoeffList_polyDerivAux]
    simp [ofCoeffList]

private lemma polyDerivAux_length (idx : ℕ) (p : List ℚ) :
    (polyDerivAux idx p).length = p.length := by
  induction p generalizing idx with
  | nil => rfl
  | cons _ cs ih => simp [polyDerivAux, ih]

private lemma polyDeriv_length_lt {p : List ℚ} (hp : p ≠ []) :
    (polyDeriv p).length < p.length := by
  cases p with
  | nil => exact absurd rfl hp
  | cons c cs =>
    unfold polyDeriv
    calc (trimPoly (polyDerivAux 1 cs)).length
        ≤ (polyDerivAux 1 cs).length := trimPoly_length_le _
      _ = cs.length := polyDerivAux_length 1 cs
      _ < (c :: cs).length := by simp

private lemma polySubAux_length_le (a b : List ℚ) :
    (polySubAux a b).length ≤ max a.length b.length := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => simp [polySubAux]
    | cons _ bs ihb =>
      simp only [polySubAux, List.length_nil, List.length_cons, max_eq_right (Nat.zero_le _)]
      have h := ihb
      simp only [List.length_nil, max_eq_right (Nat.zero_le _)] at h
      omega
  | cons _ as iha =>
    cases b with
    | nil => simp [polySubAux]
    | cons _ bs =>
      simp only [polySubAux, List.length_cons]
      have := iha bs
      omega

private lemma trimPoly_length_lt_of_coeff_zero {l : List ℚ} {n : ℕ}
    (hzero : ∀ k ≥ n, (ofCoeffList l).coeff k = 0) :
    (trimPoly l).length ≤ n := by
  by_contra hgt
  have hgt' : n < (trimPoly l).length := Nat.lt_of_not_le hgt
  have hne : trimPoly l ≠ [] := by
    intro he; rw [he] at hgt'; simp at hgt'
  have hlast := trimPoly_last_ne_zero hne
  have hidx : (trimPoly l).length - 1 ≥ n := by omega
  have hc := hzero ((trimPoly l).length - 1) hidx
  rw [← ofCoeffList_trimPoly l, coeff_ofCoeffList,
    getD_eq_getElem_local _ _ _ (by omega), ← List.getLast_eq_getElem hne] at hc
  exact hlast hc

private lemma coeff_ofCoeffList_eq_zero_of_ge (l : List ℚ) {k : ℕ} (hk : l.length ≤ k) :
    (ofCoeffList l).coeff k = 0 := by
  rw [coeff_ofCoeffList, getD_eq_default_local _ _ _ hk]

/-- One Euclidean reduction step strictly decreases the trimmed length. -/
private lemma polyRem_step_length_lt {rt dt : List ℚ}
    (hrt : trimPoly rt = rt) (hdt : trimPoly dt = dt)
    (hdt_ne : dt ≠ []) (hle : dt.length ≤ rt.length) :
    let shift := rt.length - dt.length
    let factor := polyLead rt / polyLead dt
    let subtrahend := polyShift shift (polyScale factor dt)
    (polySub rt subtrahend).length < rt.length := by
  intro shift factor subtrahend
  have hrt_ne : rt ≠ [] := by
    intro h; rw [h] at hle; cases dt <;> simp_all
  have hrt_pos : 0 < rt.length := List.length_pos_of_ne_nil hrt_ne
  have hdt_pos : 0 < dt.length := List.length_pos_of_ne_nil hdt_ne
  have hdlead_ne : polyLead dt ≠ 0 := by
    apply polyLead_ne_zero; rwa [hdt]
  have hcoeff_zero : ∀ k ≥ rt.length - 1, (ofCoeffList (polySubAux rt subtrahend)).coeff k = 0 := by
    intro k hk
    rw [ofCoeffList_polySubAux, Polynomial.coeff_sub, ofCoeffList_polyShift, ofCoeffList_polyScale]
    rw [show X ^ shift * (C factor * ofCoeffList dt) =
      C factor * (X ^ shift * ofCoeffList dt) by ring]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases hkeq : k = rt.length - 1
    · subst hkeq
      have hsh : shift ≤ rt.length - 1 := by omega
      simp only [hsh, ↓reduceIte]
      have hidx_dt : rt.length - 1 - shift = dt.length - 1 := by omega
      rw [hidx_dt, coeff_ofCoeffList, coeff_ofCoeffList]
      rw [getD_eq_getElem_local _ _ _ (by omega), getD_eq_getElem_local _ _ _ (by omega)]
      rw [← List.getLast_eq_getElem hrt_ne, ← List.getLast_eq_getElem hdt_ne]
      have hlr : polyLead rt = rt.getLast hrt_ne := by
        simpa [hrt] using polyLead_eq_getLast (p := rt) (by rwa [hrt])
      have hld : polyLead dt = dt.getLast hdt_ne := by
        simpa [hdt] using polyLead_eq_getLast (p := dt) (by rwa [hdt])
      rw [← hlr, ← hld]
      dsimp only [factor]
      field_simp [hdlead_ne]
      ring
    · have hkgt : rt.length ≤ k := by omega
      rw [coeff_ofCoeffList_eq_zero_of_ge rt hkgt]
      split_ifs with hsh
      · have hdt_gt : dt.length ≤ k - shift := by omega
        rw [coeff_ofCoeffList_eq_zero_of_ge dt hdt_gt, mul_zero, sub_zero]
      · simp
  unfold polySub
  have hlt := trimPoly_length_lt_of_coeff_zero (n := rt.length - 1) hcoeff_zero
  omega

/-- Exact Euclidean division specification for `polyRemFuel`. -/
private lemma polyRemFuel_spec :
    ∀ (fuel : ℕ) (r d : List ℚ),
      trimPoly d ≠ [] → (trimPoly r).length ≤ fuel →
      (∃ Q : Polynomial ℚ, ofCoeffList r = Q * ofCoeffList d + ofCoeffList (polyRemFuel fuel r d)) ∧
      trimPoly (polyRemFuel fuel r d) = polyRemFuel fuel r d ∧
      (polyRemFuel fuel r d).length < (trimPoly d).length
  | 0, r, d, hd_ne, hfuel => by
    have hr0 : trimPoly r = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    refine ⟨⟨0, ?_⟩, ?_, ?_⟩
    · simp [polyRemFuel, ofCoeffList_trimPoly]
    · simp [polyRemFuel, trimPoly_idem]
    · simp only [polyRemFuel, hr0, List.length_nil]
      exact List.length_pos_of_ne_nil hd_ne
  | fuel + 1, r, d, hd_ne, hfuel => by
    unfold polyRemFuel
    dsimp only
    have hdt_empty : (trimPoly d).isEmpty = false := List.isEmpty_eq_false_iff.mpr hd_ne
    rw [hdt_empty, Bool.false_or]
    by_cases hlt : (trimPoly r).length < (trimPoly d).length
    · simp only [decide_eq_true hlt, ↓reduceIte]
      exact ⟨⟨0, by simp [ofCoeffList_trimPoly]⟩, trimPoly_idem r, hlt⟩
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      set rt := trimPoly r
      set dt := trimPoly d
      set shift := rt.length - dt.length
      set factor := polyLead rt / polyLead dt
      set subtrahend := polyShift shift (polyScale factor dt)
      set r' := polySub rt subtrahend
      have hr'_trim : trimPoly r' = r' := trimPoly_idem _
      have hr'_lt : r'.length < rt.length :=
        polyRem_step_length_lt (trimPoly_idem r) (trimPoly_idem d) hd_ne (not_lt.mp hlt)
      have hr'_fuel : (trimPoly r').length ≤ fuel := by rw [hr'_trim]; omega
      obtain ⟨⟨Q', hQ'⟩, htr', hlen'⟩ := polyRemFuel_spec fuel r' dt
        (by rw [trimPoly_idem]; exact hd_ne) hr'_fuel
      refine ⟨⟨C factor * X ^ shift + Q', ?_⟩, htr', ?_⟩
      · have hdt_eq : ofCoeffList dt = ofCoeffList d := ofCoeffList_trimPoly d
        have hrt_eq : ofCoeffList rt = ofCoeffList r := ofCoeffList_trimPoly r
        have hr'_eq : ofCoeffList r' = ofCoeffList r - C factor * X ^ shift * ofCoeffList d := by
          dsimp only [r', subtrahend]
          rw [ofCoeffList_polySub, ofCoeffList_polyShift, ofCoeffList_polyScale, hrt_eq, hdt_eq]
          ring
        rw [hdt_eq, hr'_eq] at hQ'
        calc ofCoeffList r
            = (ofCoeffList r - C factor * X ^ shift * ofCoeffList d) +
                C factor * X ^ shift * ofCoeffList d := by ring
          _ = (Q' * ofCoeffList d + ofCoeffList (polyRemFuel fuel r' dt)) +
                C factor * X ^ shift * ofCoeffList d := by rw [hQ']
          _ = (C factor * X ^ shift + Q') * ofCoeffList d +
                ofCoeffList (polyRemFuel fuel r' dt) := by ring
      · rw [trimPoly_idem] at hlen'
        exact hlen'

/-- Exact Euclidean division specification for `polyRem`:
whenever `trimPoly d ≠ []`, `polyRem r d` is trimmed, strictly shorter than `trimPoly d`,
and satisfies `ofCoeffList r = Q * ofCoeffList d + ofCoeffList (polyRem r d)`. -/
theorem polyRem_spec (r d : List ℚ) (hd : trimPoly d ≠ []) :
    (∃ Q : Polynomial ℚ, ofCoeffList r = Q * ofCoeffList d + ofCoeffList (polyRem r d)) ∧
    trimPoly (polyRem r d) = polyRem r d ∧
    (polyRem r d).length < (trimPoly d).length :=
  polyRemFuel_spec (r.length + 1) r d hd ((trimPoly_length_le r).trans (Nat.le_succ _))

private lemma polyGcdFuel_common_root_ordered :
    ∀ (fuel : ℕ) (a b : List ℚ) (x : ℝ),
      (trimPoly b).length < (trimPoly a).length →
      (trimPoly a).length ≤ fuel →
      Polynomial.eval x ((ofCoeffList a).map (algebraMap ℚ ℝ)) = 0 →
      Polynomial.eval x ((ofCoeffList b).map (algebraMap ℚ ℝ)) = 0 →
      Polynomial.eval x ((ofCoeffList (polyGcdFuel fuel a b)).map (algebraMap ℚ ℝ)) = 0
  | 0, _, _, _, hlt, hfuel, _, _ => by omega
  | fuel + 1, a, b, x, hlt, hfuel, ha, hb => by
    unfold polyGcdFuel
    dsimp only
    by_cases hbt : (trimPoly b).isEmpty = true
    · simp only [hbt, ↓reduceIte]
      by_cases hat : (trimPoly a).isEmpty = true
      · simp [hat, ofCoeffList]
      · have hat' : (trimPoly a).isEmpty = false := Bool.eq_false_iff.mpr hat
        simp only [hat', Bool.false_eq_true, ↓reduceIte]
        rw [ofCoeffList_polyScale, Polynomial.map_mul, Polynomial.eval_mul,
          ofCoeffList_trimPoly, ha, mul_zero]
    · have hbt' : (trimPoly b).isEmpty = false := Bool.eq_false_iff.mpr hbt
      simp only [hbt', Bool.false_eq_true, ↓reduceIte]
      have hbt_ne : trimPoly b ≠ [] := List.isEmpty_eq_false_iff.mp hbt'
      obtain ⟨⟨Q, hQ⟩, htr_rem, hlt_rem⟩ := polyRem_spec (trimPoly a) (trimPoly b)
        (by rw [trimPoly_idem]; exact hbt_ne)
      rw [ofCoeffList_trimPoly, ofCoeffList_trimPoly] at hQ
      rw [trimPoly_idem] at hlt_rem
      have hrem_zero :
          Polynomial.eval x
            ((ofCoeffList (polyRem (trimPoly a) (trimPoly b))).map (algebraMap ℚ ℝ)) = 0 := by
        have hmap := congrArg (fun p => Polynomial.eval x (p.map (algebraMap ℚ ℝ))) hQ
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul, ha, hb, mul_zero, zero_add] at hmap
        exact hmap.symm
      exact polyGcdFuel_common_root_ordered fuel (trimPoly b) (polyRem (trimPoly a) (trimPoly b)) x
        (by rw [trimPoly_idem, htr_rem]; exact hlt_rem)
        (by rw [trimPoly_idem]; omega)
        (by rwa [ofCoeffList_trimPoly]) hrem_zero

/-- Any common real root of `a` and `b` is a root of `polyGcdFuel` whenever fuel is adequate. -/
private lemma polyGcdFuel_common_root_general :
    ∀ (fuel : ℕ) (a b : List ℚ) (x : ℝ),
      (trimPoly a).length + (trimPoly b).length + 1 < fuel →
      Polynomial.eval x ((ofCoeffList a).map (algebraMap ℚ ℝ)) = 0 →
      Polynomial.eval x ((ofCoeffList b).map (algebraMap ℚ ℝ)) = 0 →
      Polynomial.eval x ((ofCoeffList (polyGcdFuel fuel a b)).map (algebraMap ℚ ℝ)) = 0
  | 0, _, _, _, hfuel, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, a, b, x, hfuel, ha, hb => by
    unfold polyGcdFuel
    dsimp only
    by_cases hbt : (trimPoly b).isEmpty = true
    · simp only [hbt, ↓reduceIte]
      by_cases hat : (trimPoly a).isEmpty = true
      · simp [hat, ofCoeffList]
      · have hat' : (trimPoly a).isEmpty = false := Bool.eq_false_iff.mpr hat
        simp only [hat', Bool.false_eq_true, ↓reduceIte]
        rw [ofCoeffList_polyScale, Polynomial.map_mul, Polynomial.eval_mul,
          ofCoeffList_trimPoly, ha, mul_zero]
    · have hbt' : (trimPoly b).isEmpty = false := Bool.eq_false_iff.mpr hbt
      simp only [hbt', Bool.false_eq_true, ↓reduceIte]
      have hbt_ne : trimPoly b ≠ [] := List.isEmpty_eq_false_iff.mp hbt'
      obtain ⟨⟨Q, hQ⟩, htr_rem, hlt_rem⟩ := polyRem_spec (trimPoly a) (trimPoly b)
        (by rw [trimPoly_idem]; exact hbt_ne)
      rw [ofCoeffList_trimPoly, ofCoeffList_trimPoly] at hQ
      rw [trimPoly_idem] at hlt_rem
      have hrem_zero :
          Polynomial.eval x
            ((ofCoeffList (polyRem (trimPoly a) (trimPoly b))).map (algebraMap ℚ ℝ)) = 0 := by
        have hmap := congrArg (fun p => Polynomial.eval x (p.map (algebraMap ℚ ℝ))) hQ
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul, ha, hb, mul_zero, zero_add] at hmap
        exact hmap.symm
      exact polyGcdFuel_common_root_ordered fuel (trimPoly b) (polyRem (trimPoly a) (trimPoly b)) x
        (by rw [trimPoly_idem, htr_rem]; exact hlt_rem)
        (by rw [trimPoly_idem]; omega)
        (by rwa [ofCoeffList_trimPoly]) hrem_zero

/-- `polyGcdFuel` always returns a trimmed list. -/
private lemma polyGcdFuel_trimmed :
    ∀ (fuel : ℕ) (a b : List ℚ), trimPoly (polyGcdFuel fuel a b) = polyGcdFuel fuel a b
  | 0, a, _ => trimPoly_idem a
  | fuel + 1, a, b => by
    unfold polyGcdFuel
    dsimp only
    split_ifs
    · rfl
    · exact trimPoly_idem _
    · exact polyGcdFuel_trimmed fuel _ _

/-- `isSquareFree coeffs = true` guarantees that `ofCoeffList coeffs` is nonzero and has no
common real root with its derivative. -/
theorem isSquareFree_spec {coeffs : List ℚ} (hsqf : isSquareFree coeffs = true) :
    ((ofCoeffList coeffs).map (algebraMap ℚ ℝ)) ≠ 0 ∧
    (∀ x : ℝ,
      Polynomial.eval x ((ofCoeffList coeffs).map (algebraMap ℚ ℝ)) = 0 →
      Polynomial.eval x (((ofCoeffList coeffs).map (algebraMap ℚ ℝ)).derivative) ≠ 0) := by
  unfold isSquareFree at hsqf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsqf
  obtain ⟨hlen, hgcd_len⟩ := hsqf
  set pt := trimPoly coeffs
  have hpt_ne : pt ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hp_ne : ofCoeffList coeffs ≠ 0 := by
    intro h
    exact hpt_ne ((ofCoeffList_eq_zero_iff coeffs).mp h)
  have hmap_ne : (ofCoeffList coeffs).map (algebraMap ℚ ℝ) ≠ 0 := by
    rwa [Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective]
  refine ⟨hmap_ne, fun x hx hdx => ?_⟩
  have hpt_x : Polynomial.eval x ((ofCoeffList pt).map (algebraMap ℚ ℝ)) = 0 := by
    rwa [ofCoeffList_trimPoly]
  have hderiv_x :
      Polynomial.eval x ((ofCoeffList (polyDeriv pt)).map (algebraMap ℚ ℝ)) = 0 := by
    rw [ofCoeffList_polyDeriv, ofCoeffList_trimPoly, ← Polynomial.derivative_map]
    exact hdx
  have hfuel : (trimPoly pt).length + (trimPoly (polyDeriv pt)).length + 1 <
      pt.length + (polyDeriv pt).length + 2 := by
    have h1 := trimPoly_length_le pt
    have h2 := trimPoly_length_le (polyDeriv pt)
    omega
  have hgcd_x :
      Polynomial.eval x
        ((ofCoeffList (polyGcd pt (polyDeriv pt))).map (algebraMap ℚ ℝ)) = 0 :=
    polyGcdFuel_common_root_general (pt.length + (polyDeriv pt).length + 2)
      pt (polyDeriv pt) x hfuel hpt_x hderiv_x
  have hgcd_trim : trimPoly (polyGcd pt (polyDeriv pt)) = polyGcd pt (polyDeriv pt) :=
    polyGcdFuel_trimmed _ _ _
  cases hg : polyGcd pt (polyDeriv pt) with
  | nil => rw [hg] at hgcd_len; simp at hgcd_len
  | cons c cs =>
    cases cs with
    | nil =>
      have hc_ne : c ≠ 0 := by
        have htrim_c : trimPoly [c] = [c] := by rw [← hg, hgcd_trim]
        have hne_c : trimPoly [c] ≠ [] := by rw [htrim_c]; simp
        have hlast := trimPoly_last_ne_zero hne_c
        have hlast_eq : (trimPoly [c]).getLast hne_c = c := by
          simp [htrim_c]
        rwa [hlast_eq] at hlast
      rw [hg] at hgcd_x
      simp only [ofCoeffList, mul_zero, add_zero, Polynomial.map_C, Polynomial.eval_C] at hgcd_x
      have hc0 : c = 0 := (algebraMap ℚ ℝ).injective (by simpa using hgcd_x)
      exact hc_ne hc0
    | cons _ _ =>
      rw [hg] at hgcd_len; simp at hgcd_len

/-- Structural properties of `sturmChainFuel` when fuel suffices and `a, b` share no real roots. -/
private lemma sturmChainFuel_isSturmTail :
    ∀ (fuel : ℕ) (a b : List ℚ),
      trimPoly a = a →
      trimPoly b = b →
      b ≠ [] →
      b.length < a.length →
      a.length ≤ fuel →
      (∀ x : ℝ, Polynomial.eval x ((ofCoeffList a).map (algebraMap ℚ ℝ)) = 0 →
        Polynomial.eval x ((ofCoeffList b).map (algebraMap ℚ ℝ)) ≠ 0) →
      ∃ rest : List (List ℚ),
        sturmChainFuel fuel a b = a :: b :: rest ∧
        IsSturmTail ((a :: b :: rest).map fun cs => (ofCoeffList cs).map (algebraMap ℚ ℝ))
  | 0, _, _, _, _, _, hlt, hfuel, _ => by omega
  | fuel + 1, a, b, ha_trim, hb_trim, hb_ne, hlt, hfuel, hcoprime => by
    unfold sturmChainFuel
    dsimp only
    rw [hb_trim]
    have hb_emp : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr hb_ne
    rw [hb_emp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨Q, hQ⟩, hrem_trim, hrem_lt⟩ := polyRem_spec a b (by rwa [hb_trim])
    rw [hb_trim] at hrem_lt
    set rem := polyRem a b
    by_cases hrem_emp : rem.isEmpty = true
    · simp only [hrem_emp, ↓reduceIte]
      have hrem_nil : rem = [] := List.isEmpty_iff.mp hrem_emp
      rw [hrem_nil, ofCoeffList, add_zero] at hQ
      refine ⟨[], rfl, List.cons_ne_nil _ _, ?_, ?_⟩
      · intro _ x hbx
        simp only [List.map_cons, List.map_nil, List.getLast_cons_cons,
          List.getLast_singleton] at hbx
        have hax : Polynomial.eval x ((ofCoeffList a).map (algebraMap ℚ ℝ)) = 0 := by
          rw [hQ, Polynomial.map_mul, Polynomial.eval_mul, hbx, mul_zero]
        exact hcoprime x hax hbx
      · intro i hi
        simp at hi
    · have hrem_emp' : rem.isEmpty = false := Bool.eq_false_iff.mpr hrem_emp
      simp only [hrem_emp', Bool.false_eq_true, ↓reduceIte]
      have hrem_ne : rem ≠ [] := List.isEmpty_eq_false_iff.mp hrem_emp'
      set c := polyNeg rem
      have hc_trim : trimPoly c = c := trimPoly_idem _
      have hc_eq : ofCoeffList c = -ofCoeffList rem := ofCoeffList_polyNeg rem
      have hc_ne : c ≠ [] := by
        intro hc0
        have hrem0 : ofCoeffList rem = 0 := by
          have h0 : (0 : Polynomial ℚ) = -ofCoeffList rem := by simpa [hc0, ofCoeffList] using hc_eq
          exact neg_eq_zero.mp h0.symm
        have htr0 : trimPoly rem = [] := (ofCoeffList_eq_zero_iff rem).mp hrem0
        rw [hrem_trim] at htr0
        exact hrem_ne htr0
      have hc_len_lt : c.length < b.length := by
        have hle : c.length ≤ rem.length := (trimPoly_length_le _).trans (by simp)
        omega
      have hbc_coprime : ∀ x : ℝ,
          Polynomial.eval x ((ofCoeffList b).map (algebraMap ℚ ℝ)) = 0 →
          Polynomial.eval x ((ofCoeffList c).map (algebraMap ℚ ℝ)) ≠ 0 := by
        intro x hbx hcx
        rw [hc_eq, Polynomial.map_neg, Polynomial.eval_neg, neg_eq_zero] at hcx
        have hax : Polynomial.eval x ((ofCoeffList a).map (algebraMap ℚ ℝ)) = 0 := by
          rw [hQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
            Polynomial.eval_mul, hbx, hcx]
          ring
        exact hcoprime x hax hbx
      obtain ⟨rest', hrec, htail'⟩ := sturmChainFuel_isSturmTail fuel b c
        hb_trim hc_trim hc_ne hc_len_lt (by omega) hbc_coprime
      rw [hrec]
      refine ⟨c :: rest', rfl, List.cons_ne_nil _ _, ?_, ?_⟩
      · intro _ x
        have hlast :
            ((a :: b :: c :: rest').map fun cs => (ofCoeffList cs).map (algebraMap ℚ ℝ)).getLast
              (List.cons_ne_nil _ _) =
            ((b :: c :: rest').map fun cs => (ofCoeffList cs).map (algebraMap ℚ ℝ)).getLast
              (List.cons_ne_nil _ _) := rfl
        rw [hlast]
        exact htail'.2.1 (List.cons_ne_nil _ _) x
      · intro i hi x hx
        cases i with
        | zero =>
          simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hx ⊢
          have hax_eq : Polynomial.eval x ((ofCoeffList a).map (algebraMap ℚ ℝ)) =
              -Polynomial.eval x ((ofCoeffList c).map (algebraMap ℚ ℝ)) := by
            rw [hQ, hc_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, hx]
            ring
          have hcx_ne : Polynomial.eval x ((ofCoeffList c).map (algebraMap ℚ ℝ)) ≠ 0 :=
            hbc_coprime x hx
          rw [hax_eq, neg_mul]
          exact neg_lt_zero.mpr (mul_self_pos.mpr hcx_ne)
        | succ j =>
          exact htail'.2.2 j (by simpa using Nat.lt_of_succ_lt_succ hi) x hx

/-- For any square-free `coeffs : List ℚ`, mapping `sturmChain coeffs` to `Polynomial ℝ`
produces a valid `IsRealSturmSeq` for `(ofCoeffList coeffs).map (algebraMap ℚ ℝ)`. -/
theorem sturmChain_isRealSturmSeq {coeffs : List ℚ} (hsqf : isSquareFree coeffs = true) :
    IsRealSturmSeq ((ofCoeffList coeffs).map (algebraMap ℚ ℝ))
      ((sturmChain coeffs).map fun cs => (ofCoeffList cs).map (algebraMap ℚ ℝ)) := by
  obtain ⟨hmap_ne, hcoprime⟩ := isSquareFree_spec hsqf
  unfold isSquareFree at hsqf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsqf
  obtain ⟨hlen, _⟩ := hsqf
  set pt := trimPoly coeffs
  have hpt_trim : trimPoly pt = pt := trimPoly_idem coeffs
  have hpt_ne : pt ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hderiv_trim : trimPoly (polyDeriv pt) = polyDeriv pt := by
    cases hpt : pt with
    | nil => exact absurd hpt hpt_ne
    | cons _ _ => exact trimPoly_idem _
  have hderiv_ne : polyDeriv pt ≠ [] := by
    intro hd0
    have hdp0 : Polynomial.derivative (ofCoeffList pt) = 0 := by
      rw [← ofCoeffList_polyDeriv, hd0]; rfl
    have hdeg : (ofCoeffList pt).natDegree ≥ 1 := by
      have hlast : pt.getLast hpt_ne ≠ 0 := by
        simpa [pt] using trimPoly_last_ne_zero (p := coeffs) hpt_ne
      have hc : (ofCoeffList pt).coeff (pt.length - 1) ≠ 0 := by
        rw [coeff_ofCoeffList, getD_eq_getElem_local _ _ _ (by omega),
          ← List.getLast_eq_getElem hpt_ne]
        exact hlast
      have hle : pt.length - 1 ≤ (ofCoeffList pt).natDegree :=
        Polynomial.le_natDegree_of_ne_zero hc
      omega
    have hpt_poly_ne : ofCoeffList pt ≠ 0 := by
      intro h0
      have htr := (ofCoeffList_eq_zero_iff pt).mp h0
      rw [hpt_trim] at htr
      exact hpt_ne htr
    have hc_deriv :
        (Polynomial.derivative (ofCoeffList pt)).coeff ((ofCoeffList pt).natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative]
      have hidx : (ofCoeffList pt).natDegree - 1 + 1 = (ofCoeffList pt).natDegree := by omega
      rw [hidx]
      have hnat_ne : ((((ofCoeffList pt).natDegree - 1 : ℕ) : ℚ) + 1) ≠ 0 := by
        have : ((((ofCoeffList pt).natDegree - 1 : ℕ) : ℚ) + 1) =
            ((ofCoeffList pt).natDegree : ℚ) := by
          have : ((ofCoeffList pt).natDegree - 1 + 1 : ℕ) = (ofCoeffList pt).natDegree := hidx
          exact_mod_cast this
        rw [this]
        exact_mod_cast (show (ofCoeffList pt).natDegree ≠ 0 by omega)
      have hlc_ne : (ofCoeffList pt).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hpt_poly_ne
      exact mul_ne_zero hlc_ne hnat_ne
    rw [hdp0, Polynomial.coeff_zero] at hc_deriv
    exact hc_deriv rfl
  have hderiv_lt : (polyDeriv pt).length < pt.length := polyDeriv_length_lt hpt_ne
  have hcop : ∀ x : ℝ, Polynomial.eval x ((ofCoeffList pt).map (algebraMap ℚ ℝ)) = 0 →
      Polynomial.eval x ((ofCoeffList (polyDeriv pt)).map (algebraMap ℚ ℝ)) ≠ 0 := by
    intro x hpx
    rw [ofCoeffList_trimPoly] at hpx
    rw [ofCoeffList_polyDeriv, ofCoeffList_trimPoly, ← Polynomial.derivative_map]
    exact hcoprime x hpx
  obtain ⟨rest, hchain, htail⟩ := sturmChainFuel_isSturmTail (pt.length + 2) pt (polyDeriv pt)
    hpt_trim hderiv_trim hderiv_ne hderiv_lt (by omega) hcop
  refine ⟨rest.map fun cs => (ofCoeffList cs).map (algebraMap ℚ ℝ), ?_, ?_, hcoprime⟩
  · unfold sturmChain
    dsimp only [pt] at hchain ⊢
    rw [hchain]
    simp only [List.map_cons, ofCoeffList_trimPoly, ofCoeffList_polyDeriv,
      ← Polynomial.derivative_map]
  · unfold sturmChain
    dsimp only [pt] at hchain ⊢
    rw [hchain]
    exact htail

/-- Rational `signVariations` agrees identically with `realSignVariations` on the cast chain. -/
theorem signVariations_eq_realSignVariations (chain : List (List ℚ)) (q : ℚ) :
    signVariations chain q =
      realSignVariations
        (chain.map fun cs => (ofCoeffList cs).map (algebraMap ℚ ℝ)) (q : ℝ) := by
  unfold signVariations realSignVariations
  dsimp only
  congr 2
  rw [List.map_map]
  refine List.map_congr_left fun cs _ => ?_
  simp only [Function.comp_apply, eval_map_ofCoeffList_rat, realSign_rat]

/-! ## Section 4: Top-Level General-Degree Sturm Soundness & `SturmCert.unique_real_root` -/

/-- **General-Degree Sturm Multiplicity Soundness (`sturmVariationDrop_eq_card_roots`):**
For any arbitrary-degree square-free rational polynomial `coeffs : List ℚ` and rational interval
`lo < hi` with nonzero endpoints (`polyEval coeffs lo ≠ 0`, `polyEval coeffs hi ≠ 0`), the
computable Sturm variation drop `sturmVariationDrop coeffs lo hi` equals the exact cardinality
of distinct real roots of `(ofCoeffList coeffs).map (algebraMap ℚ ℝ)` in `(lo, hi)`. -/
theorem sturmVariationDrop_eq_card_roots
    (coeffs : List ℚ) (lo hi : ℚ)
    (hlo : lo < hi)
    (hsqf : isSquareFree coeffs = true)
    (hne_lo : polyEval coeffs lo ≠ 0)
    (hne_hi : polyEval coeffs hi ≠ 0) :
    sturmVariationDrop coeffs lo hi =
      ((((ofCoeffList coeffs).map (algebraMap ℚ ℝ)).roots.toFinset.filter
        (fun x : ℝ => (lo : ℝ) < x ∧ x < (hi : ℝ))).card : Int) := by
  have hS := sturmChain_isRealSturmSeq hsqf
  have hp0 := (isSquareFree_spec hsqf).1
  have hlo_r : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlo
  have hne_lo_r : Polynomial.eval (lo : ℝ) ((ofCoeffList coeffs).map (algebraMap ℚ ℝ)) ≠ 0 := by
    rw [eval_map_ofCoeffList_rat]; exact_mod_cast hne_lo
  have hne_hi_r : Polynomial.eval (hi : ℝ) ((ofCoeffList coeffs).map (algebraMap ℚ ℝ)) ≠ 0 := by
    rw [eval_map_ofCoeffList_rat]; exact_mod_cast hne_hi
  unfold sturmVariationDrop
  dsimp only
  rw [signVariations_eq_realSignVariations, signVariations_eq_realSignVariations]
  exact realSignVariations_drop_eq_card_roots hS hp0 _ (lo : ℝ) (hi : ℝ)
    hlo_r hne_lo_r hne_hi_r rfl

/-- **General-Degree `SturmCert` Unique Real Root (`SturmCert.unique_real_root`):**
Every proof-carrying `SturmCert` of arbitrary degree `d` automatically certifies a **unique**
real root `∃! x ∈ (lo, hi)` of `c.poly.map (algebraMap ℚ ℝ)` via general Sturm soundness. -/
theorem SturmCert.unique_real_root (c : SturmCert) :
    ∃! x : ℝ, (c.lo : ℝ) < x ∧ x < (c.hi : ℝ) ∧
      Polynomial.eval x (c.poly.map (algebraMap ℚ ℝ)) = 0 := by
  have hflip : polyEval c.coeffs c.lo * polyEval c.coeffs c.hi < 0 := by
    have h := c.sign_flip
    rw [c.poly_eq, eval_ofCoeffList, eval_ofCoeffList] at h
    exact h
  have hne_lo : polyEval c.coeffs c.lo ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hflip; exact lt_irrefl 0 hflip
  have hne_hi : polyEval c.coeffs c.hi ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hflip; exact lt_irrefl 0 hflip
  have hdrop :=
    sturmVariationDrop_eq_card_roots c.coeffs c.lo c.hi c.lo_lt_hi c.square_free hne_lo hne_hi
  rw [c.sturm_drop_one] at hdrop
  have hcard1 : (((ofCoeffList c.coeffs).map (algebraMap ℚ ℝ)).roots.toFinset.filter
      (fun x : ℝ => (c.lo : ℝ) < x ∧ x < (c.hi : ℝ))).card = 1 := by
    exact_mod_cast hdrop.symm
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
  have hp0 : (ofCoeffList c.coeffs).map (algebraMap ℚ ℝ) ≠ 0 := (isSquareFree_spec c.square_free).1
  have hmem_iff : ∀ x : ℝ, x ∈ ({r} : Finset ℝ) ↔
      (c.lo : ℝ) < x ∧ x < (c.hi : ℝ) ∧
        Polynomial.eval x (c.poly.map (algebraMap ℚ ℝ)) = 0 := by
    intro x
    rw [← hr_eq, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp0, c.poly_eq]
    tauto
  refine ⟨r, (hmem_iff r).mp (Finset.mem_singleton_self r), fun y hy => ?_⟩
  exact Finset.mem_singleton.mp ((hmem_iff y).mpr hy)

end Uniform.Cert.Sturm
