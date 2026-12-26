/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.AbsorbingModel
public import Uniform.Frontier.Cardozo.GeneralNPlayer
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Track A: Real Quantifier Elimination (Cohen--Hörmander) & Limiting Minmax Existence

Closes Cardozo (Dec 2026, `arXiv:2612.27766v1`) Lemma 1 (first paragraph) completely with ZERO
unproved placeholders:

1. **Polynomial Pseudo-Division & Truncation** over any commutative ring `R`.
2. **Real Semialgebraic Sets (`IsSemialg`) & Cohen--Hörmander Quantifier Elimination**:
   Proves the Tarski--Seidenberg projection theorem (`isSemialg_proj`) by induction on the
   maximum `X`-degree of a finite polynomial family `F : Finset (Polynomial (MvPolynomial (Fin n)
   ℝ))`
   using the determinacy of `signTable` under derivatives, truncations, `S`-polynomials, and
   pseudo-remainders.
3. **1-Variable Eventual Constancy (`isSemialg_one_eventually_const`)**:
   Every 1-variable semialgebraic set is eventually constant on `(0, u₀]` as `u → 0⁺`.
4. **Limiting Discounted Minmax (`exists_limiting_minmax`)**:
   Shows that for every finite `n`-player absorbing game `(G, s₀)` and player `i`, the
   discounted minmax curve `u ↦ v_i(u)` converges as `u → 0⁺` to `ℓ i ∈ [-G.payoffBound,
     G.payoffBound]`
   satisfying both `HasUpperMinmax` and `HasLowerMinmax`.
-/

@[expose] public noncomputable section

open Polynomial Finset Uniform.MathEconLib991 Uniform.Frontier.CardozoAbsorbing2026

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## 1. Polynomial Truncation and Pseudo-Division -/

section PseudoDiv

variable {R : Type*} [CommRing R]

/-- Truncation of a polynomial `P` keeping only terms of degree `< k`. -/
def polyTrunc (P : Polynomial R) (k : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range k, C (P.coeff j) * X ^ j

lemma coeff_polyTrunc (P : Polynomial R) (k j : ℕ) :
    (polyTrunc P k).coeff j = if j < k then P.coeff j else 0 := by
  unfold polyTrunc
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hjk
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro hnot; exact absurd (Finset.mem_range.mpr hjk) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hne : j ≠ b := by
      intro heq; subst heq; exact hjk (Finset.mem_range.mp hb)
    simp [hne]

lemma natDegree_polyTrunc_le (P : Polynomial R) (k : ℕ) :
    (polyTrunc P k).natDegree ≤ k - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [coeff_polyTrunc]
  split_ifs with hjk
  · omega
  · rfl

lemma map_polyTrunc {S : Type*} [CommRing S] (φ : R →+* S) (P : Polynomial R) (k : ℕ) :
    (polyTrunc P k).map φ = polyTrunc (P.map φ) k := by
  ext j
  simp only [coeff_map, coeff_polyTrunc]
  split_ifs <;> simp

lemma polyTrunc_eq_self_of_natDegree_lt (P : Polynomial R) {k : ℕ}
    (hk : P.natDegree < k) : polyTrunc P k = P := by
  ext j
  rw [coeff_polyTrunc]
  split_ifs with hjk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- One step of pseudo-division reducing a polynomial of degree `≤ d` by a divisor `H` of degree
`m ≥ 1` with leading coefficient `c = H.coeff m`. -/
def pseudoRemAux (H : Polynomial R) (m : ℕ) : ℕ → Polynomial R → Polynomial R
  | 0, P => P
  | d + 1, P =>
    if d + 1 < m then P
    else
      let P' := C (H.coeff m) * P - C (P.coeff (d + 1)) * X ^ (d + 1 - m) * H
      pseudoRemAux H m d P'

/-- Pseudo-remainder of `P` modulo `H` with explicit divisor degree `m = H.natDegree`. -/
def pseudoRem (P H : Polynomial R) : Polynomial R :=
  pseudoRemAux H H.natDegree P.natDegree P

lemma pseudoRemAux_coeff_zero_above (H : Polynomial R) {m : ℕ} (hm : 1 ≤ m)
    (hHdeg : H.natDegree ≤ m) :
    ∀ (d : ℕ) (P : Polynomial R), (∀ j > d, P.coeff j = 0) →
      ∀ j ≥ m, (pseudoRemAux H m d P).coeff j = 0
  | 0, P, hP, j, hj => hP j (by omega)
  | d + 1, P, hP, j, hj => by
    unfold pseudoRemAux
    split_ifs with hlt
    · exact hP j (by omega)
    · refine pseudoRemAux_coeff_zero_above H hm hHdeg d _ (fun k hk => ?_) j hj
      have hsub : d + 1 - m + m = d + 1 := by omega
      simp only [coeff_sub, coeff_C_mul, mul_assoc, coeff_X_pow_mul']
      split_ifs with hkm
      · by_cases hkd : k = d + 1
        · subst hkd
          have hksub : d + 1 - (d + 1 - m) = m := by omega
          rw [hksub]; ring
        · have h1 : P.coeff k = 0 := hP k (by omega)
          have h2 : H.coeff (k - (d + 1 - m)) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [h1, h2]; ring
      · have h1 : P.coeff k = 0 := hP k (by omega)
        rw [h1]; ring

lemma natDegree_pseudoRem_lt (P H : Polynomial R) (hm : 1 ≤ H.natDegree) :
    (pseudoRem P H).natDegree < H.natDegree := by
  have hzero : ∀ j ≥ H.natDegree, (pseudoRem P H).coeff j = 0 :=
    pseudoRemAux_coeff_zero_above H hm le_rfl P.natDegree P
      (fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt hj)
  have hle : (pseudoRem P H).natDegree ≤ H.natDegree - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hzero j (by omega)
  omega

/-- Algebraic remainder identity for `pseudoRemAux`: there exist `k : ℕ` and `q : Polynomial R`
with `C (H.coeff m ^ k) * P = q * H + pseudoRemAux H m d P`. -/
lemma pseudoRemAux_spec (H : Polynomial R) (m : ℕ) :
    ∀ (d : ℕ) (P : Polynomial R),
      ∃ (k : ℕ) (q : Polynomial R),
        C (H.coeff m ^ k) * P = q * H + pseudoRemAux H m d P
  | 0, P => ⟨0, 0, by simp [pseudoRemAux]⟩
  | d + 1, P => by
    unfold pseudoRemAux
    split_ifs with hlt
    · exact ⟨0, 0, by simp⟩
    · obtain ⟨k, q, hspec⟩ := pseudoRemAux_spec H m d
        (C (H.coeff m) * P - C (P.coeff (d + 1)) * X ^ (d + 1 - m) * H)
      refine ⟨k + 1, q + C (H.coeff m ^ k) * (C (P.coeff (d + 1)) * X ^ (d + 1 - m)), ?_⟩
      rw [pow_succ, map_mul]
      linear_combination hspec

lemma pseudoRem_spec (P H : Polynomial R) :
    ∃ (k : ℕ) (q : Polynomial R),
      C (H.coeff H.natDegree ^ k) * P = q * H + pseudoRem P H :=
  pseudoRemAux_spec H H.natDegree P.natDegree P

end PseudoDiv

/-! ## 2. Univariate Real Polynomial Sign & Monotonicity Helpers -/

section UnivariateSigns

/-- Three-valued sign of a real number (`lt` = negative, `eq` = zero, `gt` = positive). -/
def signOf (x : ℝ) : Ordering :=
  if x < 0 then Ordering.lt else if x = 0 then Ordering.eq else Ordering.gt

lemma signOf_eq_lt {x : ℝ} : signOf x = Ordering.lt ↔ x < 0 := by
  unfold signOf; split_ifs <;> simp_all

lemma signOf_eq_eq {x : ℝ} : signOf x = Ordering.eq ↔ x = 0 := by
  unfold signOf; split_ifs with h1 h2
  · simp [ne_of_lt h1]
  · simp [h2]
  · simp [h2]

lemma signOf_eq_gt {x : ℝ} : signOf x = Ordering.gt ↔ 0 < x := by
  unfold signOf; split_ifs with h1 h2
  · simp [not_lt.mpr (le_of_lt h1)]
  · simp [h2]
  · simp [lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)]

lemma signOf_mul_eq {a b a' b' : ℝ} (ha : signOf a = signOf a') (hb : signOf b = signOf b') :
    signOf (a * b) = signOf (a' * b') := by
  rcases lt_trichotomy a 0 with ha1 | rfl | ha1
  · have ha1' : a' < 0 := signOf_eq_lt.mp (ha.symm.trans (signOf_eq_lt.mpr ha1))
    rcases lt_trichotomy b 0 with hb1 | rfl | hb1
    · have hb1' : b' < 0 := signOf_eq_lt.mp (hb.symm.trans (signOf_eq_lt.mpr hb1))
      rw [signOf_eq_gt.mpr (mul_pos_of_neg_of_neg ha1 hb1),
          signOf_eq_gt.mpr (mul_pos_of_neg_of_neg ha1' hb1')]
    · have hb1' : b' = 0 := signOf_eq_eq.mp (hb.symm.trans (signOf_eq_eq.mpr rfl))
      simp [hb1']
    · have hb1' : 0 < b' := signOf_eq_gt.mp (hb.symm.trans (signOf_eq_gt.mpr hb1))
      rw [signOf_eq_lt.mpr (mul_neg_of_neg_of_pos ha1 hb1),
          signOf_eq_lt.mpr (mul_neg_of_neg_of_pos ha1' hb1')]
  · have ha1' : a' = 0 := signOf_eq_eq.mp (ha.symm.trans (signOf_eq_eq.mpr rfl))
    simp [ha1']
  · have ha1' : 0 < a' := signOf_eq_gt.mp (ha.symm.trans (signOf_eq_gt.mpr ha1))
    rcases lt_trichotomy b 0 with hb1 | rfl | hb1
    · have hb1' : b' < 0 := signOf_eq_lt.mp (hb.symm.trans (signOf_eq_lt.mpr hb1))
      rw [signOf_eq_lt.mpr (mul_neg_of_pos_of_neg ha1 hb1),
          signOf_eq_lt.mpr (mul_neg_of_pos_of_neg ha1' hb1')]
    · have hb1' : b' = 0 := signOf_eq_eq.mp (hb.symm.trans (signOf_eq_eq.mpr rfl))
      simp [hb1']
    · have hb1' : 0 < b' := signOf_eq_gt.mp (hb.symm.trans (signOf_eq_gt.mpr hb1))
      rw [signOf_eq_gt.mpr (mul_pos ha1 hb1), signOf_eq_gt.mpr (mul_pos ha1' hb1')]

lemma signOf_pow_eq {a a' : ℝ} (ha : signOf a = signOf a') :
    ∀ k : ℕ, signOf (a ^ k) = signOf (a' ^ k)
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact signOf_mul_eq (signOf_pow_eq ha k) ha

lemma signOf_eq_of_mul_eq {c b c' b' : ℝ} (hc : c ≠ 0) (hcs : signOf c = signOf c')
    (hmul : signOf (c * b) = signOf (c' * b')) : signOf b = signOf b' := by
  have hc' : c' ≠ 0 := fun h0 => hc (signOf_eq_eq.mp (hcs.trans (signOf_eq_eq.mpr h0)))
  have hinv : signOf c⁻¹ = signOf c'⁻¹ := by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · have hlt' : c' < 0 := signOf_eq_lt.mp (hcs.symm.trans (signOf_eq_lt.mpr hlt))
      rw [signOf_eq_lt.mpr (inv_lt_zero.mpr hlt), signOf_eq_lt.mpr (inv_lt_zero.mpr hlt')]
    · have hgt' : 0 < c' := signOf_eq_gt.mp (hcs.symm.trans (signOf_eq_gt.mpr hgt))
      rw [signOf_eq_gt.mpr (inv_pos.mpr hgt), signOf_eq_gt.mpr (inv_pos.mpr hgt')]
  have h := signOf_mul_eq hinv hmul
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc'] at h

lemma signOf_neg_eq {a a' : ℝ} (ha : signOf a = signOf a') : signOf (-a) = signOf (-a') := by
  simpa only [neg_one_mul] using signOf_mul_eq (a := -1) (a' := -1) rfl ha

/-- A continuous real function with no zero on a closed interval `[a, b]` has constant sign. -/
lemma signOf_const_of_no_zero_Icc {f : ℝ → ℝ} (hcont : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ t ∈ Set.Icc a b, f t ≠ 0) : signOf (f a) = signOf (f b) := by
  rcases lt_or_gt_of_ne (hno a ⟨le_rfl, hab⟩) with ha | ha
  · rcases lt_or_gt_of_ne (hno b ⟨hab, le_rfl⟩) with hb | hb
    · rw [signOf_eq_lt.mpr ha, signOf_eq_lt.mpr hb]
    · have h0 : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab hcont.continuousOn h0
      exact absurd hfc (hno c hc)
  · rcases lt_or_gt_of_ne (hno b ⟨hab, le_rfl⟩) with hb | hb
    · have h0 : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hb, le_of_lt ha⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hab hcont.continuousOn h0
      exact absurd hfc (hno c hc)
    · rw [signOf_eq_gt.mpr ha, signOf_eq_gt.mpr hb]

/-- Strict monotonicity of a real polynomial on `[a, b]` when its derivative is positive on `(a,
b)`. -/
lemma poly_strictMono_of_deriv_pos (p : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (hpos : ∀ t ∈ Set.Ioo a b, 0 < (Polynomial.derivative p).eval t) :
    p.eval a < p.eval b := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x => p.eval x) hab
    p.continuous.continuousOn (fun x _ => (p.hasDerivAt x).differentiableAt.differentiableWithinAt)
  have hderiv : deriv (fun x => p.eval x) c = (Polynomial.derivative p).eval c :=
    (p.hasDerivAt c).deriv
  rw [hderiv] at hslope
  have hcp := hpos c hc
  have hdiv : 0 < (p.eval b - p.eval a) / (b - a) := hslope ▸ hcp
  have hsub := (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hdiv
  linarith

/-- Strict antitonicity of a real polynomial on `[a, b]` when its derivative is negative on `(a,
b)`. -/
lemma poly_strictAnti_of_deriv_neg (p : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (hneg : ∀ t ∈ Set.Ioo a b, (Polynomial.derivative p).eval t < 0) :
    p.eval b < p.eval a := by
  have hpos : ∀ t ∈ Set.Ioo a b, 0 < (Polynomial.derivative (-p)).eval t := fun t ht => by
    simp only [map_neg, eval_neg]; linarith [hneg t ht]
  have := poly_strictMono_of_deriv_pos (-p) hab hpos
  simp only [eval_neg] at this
  linarith

/-- Sign of a nonzero real polynomial of degree `d` for sufficiently large `t`. -/
lemma poly_eventually_sign_atTop (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∃ M : ℝ, ∀ t ≥ M, signOf (p.eval t) = signOf p.leadingCoeff := by
  by_cases hdeg : p.natDegree = 0
  · refine ⟨0, fun t _ => ?_⟩
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    rw [hC, Polynomial.eval_C, Polynomial.leadingCoeff_C]
  · have hpos_deg : 0 < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp]
      exact_mod_cast Nat.pos_of_ne_zero hdeg
    have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    rcases lt_or_gt_of_ne hlc_ne with hlt | hgt
    · have hnp : 0 < (-p).leadingCoeff := by simp [hlt]
      have hdeg' : 0 < (-p).degree := by rwa [Polynomial.degree_neg]
      have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg' (le_of_lt hnp)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop 0))
      refine ⟨M, fun t ht => ?_⟩
      have h1 : 0 < (-p).eval t := hM t ht
      simp only [eval_neg] at h1
      rw [signOf_eq_lt.mpr (by linarith), signOf_eq_lt.mpr hlt]
    · have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hpos_deg (le_of_lt hgt)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop 0))
      refine ⟨M, fun t ht => ?_⟩
      rw [signOf_eq_gt.mpr (hM t ht), signOf_eq_gt.mpr hgt]

/-- Sign of a nonzero real polynomial of degree `d` for sufficiently negative `t`. -/
lemma poly_eventually_sign_atBot (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∃ M : ℝ, ∀ t ≤ M, signOf (p.eval t) = signOf ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff) := by
  let q : Polynomial ℝ := p.comp (-X)
  have hq_eval : ∀ t : ℝ, q.eval t = p.eval (-t) := fun t => by simp [q]
  have hq_deg : q.natDegree = p.natDegree := by
    simp [q, Polynomial.natDegree_comp]
  have hq_lc : q.leadingCoeff = (-1 : ℝ) ^ p.natDegree * p.leadingCoeff := by
    have h1 : (-X : Polynomial ℝ).leadingCoeff = -1 := by
      rw [show (-X : Polynomial ℝ) = C (-1 : ℝ) * X by simp, Polynomial.leadingCoeff_C_mul_X]
    rw [show q = p.comp (-X) from rfl, Polynomial.leadingCoeff_comp (by simp)]
    rw [h1]; ring
  have hq_ne : q ≠ 0 := by
    intro h0
    have hlc0 : q.leadingCoeff = 0 := by simp [h0]
    rw [hq_lc] at hlc0
    have hne1 : (-1 : ℝ) ^ p.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
    exact Polynomial.leadingCoeff_ne_zero.mpr hp ((mul_eq_zero.mp hlc0).resolve_left hne1)
  obtain ⟨M, hM⟩ := poly_eventually_sign_atTop q hq_ne
  refine ⟨-M, fun t ht => ?_⟩
  have h1 := hM (-t) (by linarith)
  rw [hq_eval, neg_neg, hq_lc] at h1
  exact h1

end UnivariateSigns

/-! ## 3. Real Semialgebraic Sets & Cohen--Hörmander Quantifier Elimination -/

section RealQE

/-- Semialgebraic subsets of `ℝ^n`: the Boolean algebra generated by strict polynomial
inequalities `{x | 0 < MvPolynomial.eval x p}`. -/
inductive IsSemialg : {n : ℕ} → Set (Fin n → ℝ) → Prop
  | polyPos {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
      IsSemialg {x : Fin n → ℝ | 0 < MvPolynomial.eval x p}
  | compl {n : ℕ} {A : Set (Fin n → ℝ)} : IsSemialg A → IsSemialg Aᶜ
  | inter {n : ℕ} {A B : Set (Fin n → ℝ)} : IsSemialg A → IsSemialg B → IsSemialg (A ∩ B)

lemma isSemialg_univ (n : ℕ) : IsSemialg (Set.univ : Set (Fin n → ℝ)) := by
  have heq : (Set.univ : Set (Fin n → ℝ)) = {x : Fin n → ℝ | 0 < MvPolynomial.eval x 1} := by
    ext x; simp
  rw [heq]; exact IsSemialg.polyPos 1

lemma isSemialg_empty (n : ℕ) : IsSemialg (∅ : Set (Fin n → ℝ)) := by
  simpa using (isSemialg_univ n).compl

lemma isSemialg_union {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : IsSemialg A) (hB : IsSemialg B) :
    IsSemialg (A ∪ B) := by
  have heq : A ∪ B = (Aᶜ ∩ Bᶜ)ᶜ := by ext x; simp
  rw [heq]; exact (hA.compl.inter hB.compl).compl

lemma isSemialg_biInter {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Set (Fin n → ℝ)) (hf : ∀ i ∈ s, IsSemialg (f i)) :
    IsSemialg (⋂ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isSemialg_univ n
  | insert a s ha ih =>
    have heq : (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by
      ext x; simp
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isSemialg_biUnion {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Set (Fin n → ℝ)) (hf : ∀ i ∈ s, IsSemialg (f i)) :
    IsSemialg (⋃ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isSemialg_empty n
  | insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [heq]
    exact isSemialg_union (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isSemialg_polyNeg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialg {x : Fin n → ℝ | MvPolynomial.eval x p < 0} := by
  have heq : {x : Fin n → ℝ | MvPolynomial.eval x p < 0} =
      {x : Fin n → ℝ | 0 < MvPolynomial.eval x (-p)} := by
    ext x; simp
  rw [heq]; exact IsSemialg.polyPos (-p)

lemma isSemialg_polyZero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialg {x : Fin n → ℝ | MvPolynomial.eval x p = 0} := by
  have heq : {x : Fin n → ℝ | MvPolynomial.eval x p = 0} =
      {x : Fin n → ℝ | 0 < MvPolynomial.eval x p}ᶜ ∩
        {x : Fin n → ℝ | MvPolynomial.eval x p < 0}ᶜ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt]
    exact ⟨fun h => ⟨le_of_eq h, le_of_eq h.symm⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
  rw [heq]; exact (IsSemialg.polyPos p).compl.inter (isSemialg_polyNeg p).compl

lemma isSemialg_polyLe {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialg {x : Fin n → ℝ | MvPolynomial.eval x p ≤ 0} := by
  have heq : {x : Fin n → ℝ | MvPolynomial.eval x p ≤ 0} =
      {x : Fin n → ℝ | 0 < MvPolynomial.eval x p}ᶜ := by
    ext x; simp
  rw [heq]; exact (IsSemialg.polyPos p).compl

lemma isSemialg_polyGe {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialg {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x p} := by
  have heq : {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x p} =
      {x : Fin n → ℝ | MvPolynomial.eval x p < 0}ᶜ := by
    ext x; simp
  rw [heq]; exact (isSemialg_polyNeg p).compl

lemma isSemialg_polySign {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (o : Ordering) :
    IsSemialg {x : Fin n → ℝ | signOf (MvPolynomial.eval x p) = o} := by
  cases o with
  | lt => simpa only [signOf_eq_lt] using isSemialg_polyNeg p
  | eq => simpa only [signOf_eq_eq] using isSemialg_polyZero p
  | gt => simpa only [signOf_eq_gt] using IsSemialg.polyPos p

/-- Specialize a family polynomial `P : Polynomial (MvPolynomial (Fin n) ℝ)` at parameter
`x : Fin n → ℝ` to obtain a univariate real polynomial `Polynomial ℝ`. -/
def evalParam {n : ℕ} (x : Fin n → ℝ) (P : Polynomial (MvPolynomial (Fin n) ℝ)) : Polynomial ℝ :=
  P.map (MvPolynomial.eval x)

lemma evalParam_coeff {n : ℕ} (x : Fin n → ℝ) (P : Polynomial (MvPolynomial (Fin n) ℝ)) (k : ℕ) :
    (evalParam x P).coeff k = MvPolynomial.eval x (P.coeff k) :=
  Polynomial.coeff_map _ _

lemma evalParam_natDegree_le {n : ℕ} (x : Fin n → ℝ)
    (P : Polynomial (MvPolynomial (Fin n) ℝ)) :
    (evalParam x P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_map_le

lemma evalParam_derivative {n : ℕ} (x : Fin n → ℝ) (P : Polynomial (MvPolynomial (Fin n) ℝ)) :
    evalParam x (Polynomial.derivative P) = Polynomial.derivative (evalParam x P) := by
  unfold evalParam
  exact (Polynomial.derivative_map P (MvPolynomial.eval x)).symm

/-- Finite set of all real roots of nonzero polynomials in `F` specialized at `x`. -/
def paramRootSet {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (x : Fin n → ℝ) :
    Finset ℝ := by
  classical
  exact F.biUnion fun P => if evalParam x P = 0 then ∅ else (evalParam x P).roots.toFinset

lemma mem_paramRootSet_iff {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) (r : ℝ) :
    r ∈ paramRootSet F x ↔ ∃ P ∈ F, evalParam x P ≠ 0 ∧ (evalParam x P).eval r = 0 := by
  classical
  unfold paramRootSet
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨P, hP, hr⟩
    split_ifs at hr with h0
    · exact absurd hr (Finset.notMem_empty _)
    · exact ⟨P, hP, h0, (Polynomial.mem_roots h0).mp (Multiset.mem_toFinset.mp hr)⟩
  · rintro ⟨P, hP, h0, heval⟩
    refine ⟨P, hP, ?_⟩
    simp only [h0, ↓reduceIte, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots h0).mpr heval

/-- Strictly increasing sorted list of all real roots of nonzero polynomials in `F` at `x`. -/
def sortedRoots {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (x : Fin n → ℝ) :
    List ℝ :=
  (paramRootSet F x).sort (· ≤ ·)

lemma sortedRoots_pairwise {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) : (sortedRoots F x).Pairwise (· < ·) :=
  (Finset.sortedLT_sort (paramRootSet F x)).pairwise

lemma pairwise_lt_getElem_iff {l : List ℝ} (h : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    l[i]'hi < l[j]'hj ↔ i < j := by
  have h1 := List.pairwise_iff_getElem.mp h
  constructor
  · intro hlt
    by_contra hnot
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hji | rfl
    · exact lt_asymm hlt (h1 j i hj hi hji)
    · exact lt_irrefl _ hlt
  · exact h1 i j hi hj

lemma mem_sortedRoots_iff {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) (r : ℝ) : r ∈ sortedRoots F x ↔ r ∈ paramRootSet F x :=
  Finset.mem_sort (· ≤ ·)

/-- Construct `2k + 1` interleaved sample points for a strictly increasing list of `k` roots:
for `[]`, `[0]`; for `[r₀, ..., r_{k-1}]`,
`[r₀ - 1, r₀, (r₀ + r₁)/2, r₁, ..., r_{k-1}, r_{k-1} + 1]`. -/
def samplePtsAux : ℝ → List ℝ → List ℝ
  | r, [] => [r, r + 1]
  | r, r' :: rest => r :: (r + r') / 2 :: samplePtsAux r' rest

def samplePts : List ℝ → List ℝ
  | [] => [0]
  | r :: rest => (r - 1) :: samplePtsAux r rest

lemma samplePtsAux_length (r : ℝ) : ∀ l : List ℝ, (samplePtsAux r l).length = 2 * l.length + 2
  | [] => rfl
  | r' :: rest => by simp [samplePtsAux, samplePtsAux_length r' rest]; omega

lemma samplePts_length : ∀ l : List ℝ, (samplePts l).length = 2 * l.length + 1
  | [] => rfl
  | r :: rest => by simp [samplePts, samplePtsAux_length r rest]; omega

lemma samplePtsAux_ge_head :
    ∀ (a : ℝ) (ls : List ℝ), (a :: ls).Pairwise (· < ·) →
      ∀ u ∈ samplePtsAux a ls, a ≤ u
  | a, [], _, u, hu => by
    simp only [samplePtsAux, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> linarith
  | a, b :: ts, hs, u, hu => by
    have hab : a < b := (List.pairwise_cons.mp hs).1 b (List.mem_cons_self ..)
    have hts : (b :: ts).Pairwise (· < ·) := (List.pairwise_cons.mp hs).2
    simp only [samplePtsAux, List.mem_cons] at hu
    rcases hu with rfl | rfl | hu'
    · exact le_rfl
    · linarith
    · linarith [samplePtsAux_ge_head b ts hts u hu']

lemma samplePtsAux_pairwise :
    ∀ (r : ℝ) (l : List ℝ), (r :: l).Pairwise (· < ·) → (samplePtsAux r l).Pairwise (· < ·)
  | r, [], _ => by simp [samplePtsAux]
  | r, r' :: rest, h => by
    have hlt : r < r' := (List.pairwise_cons.mp h).1 r' (List.mem_cons_self ..)
    have hrest : (r' :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp h).2
    have ih := samplePtsAux_pairwise r' rest hrest
    have hge := samplePtsAux_ge_head r' rest hrest
    simp only [samplePtsAux, List.pairwise_cons, List.mem_cons]
    refine ⟨fun u hu => ?_, fun u hu => ?_, ih⟩
    · rcases hu with rfl | hu'
      · linarith
      · linarith [hge u hu']
    · linarith [hge u hu]

lemma samplePts_pairwise : ∀ l : List ℝ, l.Pairwise (· < ·) → (samplePts l).Pairwise (· < ·)
  | [], _ => by simp [samplePts]
  | r :: rest, h => by
    have haux := samplePtsAux_pairwise r rest h
    have hge := samplePtsAux_ge_head r rest h
    simp only [samplePts, List.pairwise_cons]
    exact ⟨fun u hu => by linarith [hge u hu], haux⟩

lemma samplePtsAux_getElem_even (r : ℝ) :
    ∀ (l : List ℝ) (j : ℕ) (hj : j ≤ l.length),
      (samplePtsAux r l)[2 * j]'(by rw [samplePtsAux_length]; omega) =
        (r :: l)[j]'(by simp; omega)
  | [], 0, _ => rfl
  | r' :: rest, 0, _ => rfl
  | r' :: rest, j + 1, hj => by
    have h1 := samplePtsAux_getElem_even r' rest j (by simp at hj; omega)
    simpa only [samplePtsAux, Nat.mul_add, Nat.mul_one, List.getElem_cons_succ] using h1

lemma samplePts_getElem_odd :
    ∀ (l : List ℝ) (j : ℕ) (hj : j < l.length),
      (samplePts l)[2 * j + 1]'(by rw [samplePts_length]; omega) = l[j]
  | [], j, hj => absurd hj (Nat.not_lt_zero j)
  | r :: rest, j, hj => by
    have h1 := samplePtsAux_getElem_even r rest j (by simp at hj; omega)
    simpa only [samplePts, List.getElem_cons_succ] using h1

lemma mem_samplePts_of_mem {l : List ℝ} {r : ℝ} (hr : r ∈ l) : r ∈ samplePts l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  rw [← samplePts_getElem_odd l j hj]
  exact List.getElem_mem _

/-- Sign table of a finite family `F` at parameter `x`: the list of sign vectors along the
`2k + 1` interleaved sample points of `sortedRoots F x`. -/
def signTable {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (x : Fin n → ℝ) :
    List ({P // P ∈ F} → Ordering) :=
  (samplePts (sortedRoots F x)).map fun t P => signOf ((evalParam x P.1).eval t)

/-- If two real points `a, b` have no root of `F` in `[min a b, max a b]`, then every `P ∈ F`
has the same sign at `a` and `b`. -/
lemma signVec_eq_of_no_root_Icc {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) {a b : ℝ} (hno : ∀ r ∈ sortedRoots F x, r ∉ Set.Icc (min a b) (max a b)) :
    (fun P : {P // P ∈ F} => signOf ((evalParam x P.1).eval a)) =
    (fun P : {P // P ∈ F} => signOf ((evalParam x P.1).eval b)) := by
  funext ⟨P, hP⟩
  by_cases h0 : evalParam x P = 0
  · simp [h0]
  · have hnoP : ∀ u ∈ Set.Icc (min a b) (max a b), (evalParam x P).eval u ≠ 0 := by
      intro u hu hev
      have hmem : u ∈ sortedRoots F x :=
        (mem_sortedRoots_iff F x u).mpr ((mem_paramRootSet_iff F x u).mpr ⟨P, hP, h0, hev⟩)
      exact hno u hmem hu
    have hconst := signOf_const_of_no_zero_Icc (evalParam x P).continuous
      (min_le_max (a := a) (b := b)) hnoP
    rcases le_total a b with hab | hba
    · simpa [min_eq_left hab, max_eq_right hab] using hconst
    · simpa [min_eq_right hba, max_eq_left hba] using hconst.symm

/-- For any strictly increasing list `rs` and any `t ∉ rs`, there is a sample point
`s ∈ samplePts rs` with no element of `rs` in `[min s t, max s t]`. -/
lemma exists_samplePt_same_cell (rs : List ℝ) (hp : rs.Pairwise (· < ·)) {t : ℝ} (ht : t ∉ rs) :
    ∃ s ∈ samplePts rs, ∀ r ∈ rs, r ∉ Set.Icc (min s t) (max s t) := by
  cases rs with
  | nil =>
    exact ⟨0, by simp [samplePts], fun r hr => absurd hr List.not_mem_nil⟩
  | cons r₀ rest =>
    by_cases ht0 : t < r₀
    · refine ⟨r₀ - 1, by simp [samplePts], fun r hr hmem => ?_⟩
      have hge : r₀ ≤ r := by
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hp).1 r hrest)
      have hmax : max (r₀ - 1) t < r₀ := max_lt (by linarith) ht0
      linarith [hmem.2]
    · have hgt0 : r₀ < t :=
        lt_of_le_of_ne (not_lt.mp ht0) (fun heq => ht (heq ▸ List.mem_cons_self ..))
      have haux : ∀ (a : ℝ) (l : List ℝ), (a :: l).Pairwise (· < ·) → a < t → t ∉ l →
          ∃ s ∈ samplePtsAux a l, ∀ r ∈ a :: l, r ∉ Set.Icc (min s t) (max s t) := by
        intro a l
        induction l generalizing a with
        | nil =>
          intro _ hat _
          refine ⟨a + 1, by simp [samplePtsAux], fun r hr hmem => ?_⟩
          have hra : r = a := List.mem_singleton.mp hr
          subst hra
          have hmin : r < min (r + 1) t := lt_min (by linarith) hat
          linarith [hmem.1]
        | cons b ts ih =>
          intro hpw hat hnt
          have hab : a < b := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
          have hpw' : (b :: ts).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
          by_cases htb : t < b
          · refine ⟨(a + b) / 2, by simp [samplePtsAux], fun r hr hmem => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · have hmin : r < min ((r + b) / 2) t := lt_min (by linarith) hat
              linarith [hmem.1]
            · have hgb : b ≤ r := by
                rcases List.mem_cons.mp hr' with rfl | hts
                · exact le_rfl
                · exact le_of_lt ((List.pairwise_cons.mp hpw').1 r hts)
              have hmax : max ((a + b) / 2) t < b := max_lt (by linarith) htb
              linarith [hmem.2]
          · have hbt : b < t :=
              lt_of_le_of_ne (not_lt.mp htb) (fun heq => hnt (heq ▸ List.mem_cons_self ..))
            have hnt' : t ∉ ts := fun hm => hnt (List.mem_cons_of_mem b hm)
            obtain ⟨s, hs, hno⟩ := ih b hpw' hbt hnt'
            refine ⟨s, List.mem_cons_of_mem a (List.mem_cons_of_mem ((a + b) / 2) hs),
              fun r hr hmem => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · have hbs : b ≤ s := samplePtsAux_ge_head b ts hpw' s hs
              have hmin : r < min s t := lt_min (by linarith) hat
              linarith [hmem.1]
            · exact hno r hr' hmem
      obtain ⟨s, hs, hno⟩ := haux r₀ rest hp hgt0 (fun hm => ht (List.mem_cons_of_mem r₀ hm))
      exact ⟨s, List.mem_cons_of_mem (r₀ - 1) hs, hno⟩

/-- Any real number `t` attains a sign vector that appears in `signTable F x`. -/
lemma signVec_mem_signTable {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) (t : ℝ) :
    (fun P : {P // P ∈ F} => signOf ((evalParam x P.1).eval t)) ∈ signTable F x := by
  by_cases ht : t ∈ sortedRoots F x
  · exact List.mem_map.mpr ⟨t, mem_samplePts_of_mem ht, rfl⟩
  · obtain ⟨s, hs, hno⟩ :=
      exists_samplePt_same_cell (sortedRoots F x) (sortedRoots_pairwise F x) ht
    rw [signVec_eq_of_no_root_Icc F x (by simpa [min_comm, max_comm] using hno)]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- Every entry of `signTable F x` is attained at some real number `t`. -/
lemma exists_real_of_mem_signTable {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) {σ : {P // P ∈ F} → Ordering} (hσ : σ ∈ signTable F x) :
    ∃ t : ℝ, σ = fun P : {P // P ∈ F} => signOf ((evalParam x P.1).eval t) := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hσ
  exact ⟨t, rfl⟩

/-- Open interval `I_j` between consecutive elements of a strictly increasing list `rs` of length
`k`:
`j = 0` is `(-∞, rs[0])` (or `ℝ` if `k = 0`), `0 < j < k` is `(rs[j-1], rs[j])`, and `j = k`
(for `k > 0`) is `(rs[k-1], +∞)`. -/
def openCell (rs : List ℝ) (j : Fin (rs.length + 1)) : Set ℝ :=
  {t : ℝ | (∀ (hj : 0 < j.1), rs[j.1 - 1]'(by omega) < t) ∧
           (∀ (hj : j.1 < rs.length), t < rs[j.1]'hj)}

lemma samplePts_even_mem_openCell (rs : List ℝ) (hsorted : rs.Pairwise (· < ·))
    (j : Fin (rs.length + 1)) :
    (samplePts rs)[2 * j.1]'(by rw [samplePts_length]; omega) ∈ openCell rs j := by
  have hsp : (samplePts rs).Pairwise (· < ·) := samplePts_pairwise rs hsorted
  constructor
  · intro hjpos
    have hodd := samplePts_getElem_odd rs (j.1 - 1) (by omega)
    have hidx : 2 * (j.1 - 1) + 1 < 2 * j.1 := by omega
    rw [← hodd]
    exact (pairwise_lt_getElem_iff hsp _ _).mpr hidx
  · intro hjlt
    have hodd := samplePts_getElem_odd rs j.1 hjlt
    have hidx : 2 * j.1 < 2 * j.1 + 1 := by omega
    rw [← hodd]
    exact (pairwise_lt_getElem_iff hsp _ _).mpr hidx

lemma openCell_no_root (rs : List ℝ) (hsorted : rs.Pairwise (· < ·))
    (j : Fin (rs.length + 1)) {a b : ℝ} (ha : a ∈ openCell rs j) (hb : b ∈ openCell rs j) :
    ∀ r ∈ rs, r ∉ Set.Icc (min a b) (max a b) := by
  intro r hr hmem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  by_cases hkj : k < j.1
  · have hle : rs[k]'hk ≤ rs[j.1 - 1]'(by omega) := by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hkj) with hlt | heq
      · exact le_of_lt ((pairwise_lt_getElem_iff hsorted _ _).mpr hlt)
      · simp [heq]
    have hlt_min : rs[j.1 - 1]'(by omega) < min a b :=
      lt_min (ha.1 (by omega)) (hb.1 (by omega))
    linarith [hmem.1]
  · have hge : rs[j.1]'(by omega) ≤ rs[k]'hk := by
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hkj) with hlt | heq
      · exact le_of_lt ((pairwise_lt_getElem_iff hsorted _ _).mpr hlt)
      · simp [heq]
    have hgt_max : max a b < rs[j.1]'(by omega) :=
      max_lt (ha.2 (by omega)) (hb.2 (by omega))
    linarith [hmem.2]

lemma mem_openCell_or_mem_roots (rs : List ℝ) (hsorted : rs.Pairwise (· < ·)) (t : ℝ) :
    t ∈ rs ∨ ∃ j : Fin (rs.length + 1), t ∈ openCell rs j := by
  by_cases ht : t ∈ rs
  · exact Or.inl ht
  · right
    let ltIdx : Finset (Fin rs.length) := Finset.univ.filter fun k => rs[k.1]'k.2 < t
    let j : ℕ := ltIdx.card
    have hj_le : j ≤ rs.length := by
      simpa [j] using Finset.card_le_univ ltIdx
    refine ⟨⟨j, Nat.lt_succ_of_le hj_le⟩, ?_, ?_⟩
    · intro hjpos
      dsimp only at hjpos ⊢
      have hcard_lt : ∀ k : Fin rs.length, k.1 < j → rs[k.1]'k.2 < t := by
        intro k hk
        by_contra hnot
        have hsub : ltIdx ⊆ Finset.univ.filter fun m : Fin rs.length => m.1 < k.1 := by
          intro m hm
          have hmt : rs[m.1]'m.2 < t := (Finset.mem_filter.mp hm).2
          have hltm : rs[m.1]'m.2 < rs[k.1]'k.2 := lt_of_lt_of_le hmt (not_lt.mp hnot)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ m,
            (pairwise_lt_getElem_iff hsorted _ _).mp hltm⟩
        have hle1 := Finset.card_le_card hsub
        have hcard_k : (Finset.univ.filter fun m : Fin rs.length => m.1 < k.1).card ≤ k.1 := by
          have hmap : (Finset.univ.filter fun m : Fin rs.length => m.1 < k.1).image (fun m => m.1) ⊆
              Finset.range k.1 := by
            intro x hx
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
          calc _ = ((Finset.univ.filter fun m : Fin rs.length => m.1 < k.1).image
                  (fun m => m.1)).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.range k.1).card := Finset.card_le_card hmap
            _ = k.1 := Finset.card_range k.1
        omega
      exact hcard_lt ⟨j - 1, by omega⟩ (by dsimp only; omega)
    · intro hjlt
      dsimp only at hjlt ⊢
      by_contra hnot
      have hlt_j : rs[j]'hjlt < t :=
        lt_of_le_of_ne (not_lt.mp hnot) (fun heq => ht (heq ▸ List.getElem_mem hjlt))
      have hsup : (Finset.univ.filter fun m : Fin rs.length => m.1 ≤ j) ⊆ ltIdx := by
        intro m hm
        have hmj : m.1 ≤ j := (Finset.mem_filter.mp hm).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
        rcases lt_or_eq_of_le hmj with hlt | heq
        · exact lt_trans ((pairwise_lt_getElem_iff hsorted _ _).mpr hlt) hlt_j
        · simpa [heq] using hlt_j
      have hcard_ge : j + 1 ≤ (Finset.univ.filter fun m : Fin rs.length => m.1 ≤ j).card := by
        let f : Fin (j + 1) → Fin rs.length := fun a => ⟨a.1, by omega⟩
        have hinj : Function.Injective f :=
          fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
        have hsub : (Finset.univ.image f) ⊆ Finset.univ.filter fun m : Fin rs.length =>
          m.1 ≤ j := by
          intro m hm
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp a.2⟩
        calc j + 1 = (Finset.univ : Finset (Fin (j + 1))).card := by simp
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hle2 := Finset.card_le_card hsup
      omega

/-- Two strictly increasing lists `rs₁, rs₂` with a strictly order-preserving bijection
between their elements have identical lengths and the bijection matches their `j`-th elements! -/
lemma pairwise_lt_eq_map_of_order_bij {rs₁ rs₂ : List ℝ}
    (h₁ : rs₁.Pairwise (· < ·)) (h₂ : rs₂.Pairwise (· < ·))
    (φ : ℝ → ℝ)
    (hmem : ∀ r ∈ rs₁, φ r ∈ rs₂)
    (hsurj : ∀ s ∈ rs₂, ∃ r ∈ rs₁, φ r = s)
    (hmono : ∀ r₁ ∈ rs₁, ∀ r₂ ∈ rs₁, r₁ < r₂ → φ r₁ < φ r₂) :
    rs₁.map φ = rs₂ := by
  have hmap_sorted : (rs₁.map φ).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact h₁.imp_of_mem fun {a b} ha hb hab => hmono a ha b hb hab
  have hsame_mem : ∀ x, x ∈ rs₁.map φ ↔ x ∈ rs₂ := by
    intro x
    simp only [List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hmem r hr
    · intro hx; exact hsurj x hx
  have huniq : ∀ (l₁ l₂ : List ℝ),
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hm
      cases l₂ with
      | nil => rfl
      | cons b t => exact absurd ((hm b).mpr (List.mem_cons_self ..)) List.not_mem_nil
    | cons a t₁ ih =>
      intro l₂ hs₁ hs₂ hm
      cases l₂ with
      | nil => exact absurd ((hm a).mp (List.mem_cons_self ..)) List.not_mem_nil
      | cons b t₂ =>
        have ha_in : a ∈ b :: t₂ := (hm a).mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: t₁ := (hm b).mpr (List.mem_cons_self ..)
        have hab : a = b := by
          rcases List.mem_cons.mp ha_in with h1 | h1
          · exact h1
          · rcases List.mem_cons.mp hb_in with h2 | h2
            · exact h2.symm
            · have hlt1 : b < a := (List.pairwise_cons.mp hs₂).1 a h1
              have hlt2 : a < b := (List.pairwise_cons.mp hs₁).1 b h2
              linarith
        subst hab
        congr 1
        refine ih t₂ (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2 fun x => ?_
        have hxa : x ∈ t₁ → x ≠ a := fun hx h =>
          lt_irrefl a (h ▸ (List.pairwise_cons.mp hs₁).1 x hx)
        have hxb : x ∈ t₂ → x ≠ a := fun hx h =>
          lt_irrefl a (h ▸ (List.pairwise_cons.mp hs₂).1 x hx)
        constructor
        · intro hx
          rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx)) with rfl | hx2
          · exact absurd rfl (hxa hx)
          · exact hx2
        · intro hx
          rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx1
          · exact absurd rfl (hxb hx)
          · exact hx1
  exact huniq (rs₁.map φ) rs₂ hmap_sorted h₂ hsame_mem

/-- Exact equivalence of `signTable F x = signTable F y` from a strictly order-preserving
bijection `φ` on roots that preserves all polynomial signs at roots and on all open cells. -/
lemma signTable_eq_of_root_bij {n : ℕ}
    (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (x y : Fin n → ℝ)
    (φ : ℝ → ℝ)
    (hmem : ∀ r ∈ sortedRoots F x, φ r ∈ sortedRoots F y)
    (hsurj : ∀ s ∈ sortedRoots F y, ∃ r ∈ sortedRoots F x, φ r = s)
    (hmono : ∀ r₁ ∈ sortedRoots F x, ∀ r₂ ∈ sortedRoots F x, r₁ < r₂ → φ r₁ < φ r₂)
    (hroot_sign : ∀ r ∈ sortedRoots F x, ∀ P ∈ F,
      signOf ((evalParam x P).eval r) = signOf ((evalParam y P).eval (φ r)))
    (hcell_sign : ∀ (j : Fin ((sortedRoots F x).length + 1)) (P :
      Polynomial (MvPolynomial (Fin n) ℝ)),
      P ∈ F →
      ∀ (tx ty : ℝ),
        tx ∈ openCell (sortedRoots F x) j →
        ty ∈ openCell (sortedRoots F y)
          ⟨j.1, by
            have hmap := pairwise_lt_eq_map_of_order_bij
              (sortedRoots_pairwise F x) (sortedRoots_pairwise F y) φ hmem hsurj hmono
            have hlen : (sortedRoots F x).length = (sortedRoots F y).length := by
              rw [← hmap, List.length_map]
            omega⟩ →
        signOf ((evalParam x P).eval tx) = signOf ((evalParam y P).eval ty)) :
    signTable F x = signTable F y := by
  have hmap := pairwise_lt_eq_map_of_order_bij
    (sortedRoots_pairwise F x) (sortedRoots_pairwise F y) φ hmem hsurj hmono
  have hlen : (sortedRoots F x).length = (sortedRoots F y).length := by
    rw [← hmap, List.length_map]
  unfold signTable
  refine List.ext_getElem (by simp [samplePts_length, hlen]) fun idx h1 h2 => ?_
  simp only [List.getElem_map]
  funext ⟨P, hP⟩
  rcases Nat.even_or_odd' idx with ⟨j, rfl | rfl⟩
  · have hjx : j < (sortedRoots F x).length + 1 := by
      simp only [List.length_map, samplePts_length] at h1; omega
    have hjy : j < (sortedRoots F y).length + 1 := by omega
    exact hcell_sign ⟨j, hjx⟩ P hP _ _
      (samplePts_even_mem_openCell (sortedRoots F x) (sortedRoots_pairwise F x) ⟨j, hjx⟩)
      (samplePts_even_mem_openCell (sortedRoots F y) (sortedRoots_pairwise F y) ⟨j, hjy⟩)
  · have hjx : j < (sortedRoots F x).length := by
      simp only [List.length_map, samplePts_length] at h1; omega
    have hjy : j < (sortedRoots F y).length := by omega
    rw [samplePts_getElem_odd (sortedRoots F x) j hjx,
        samplePts_getElem_odd (sortedRoots F y) j hjy]
    have hφj : (sortedRoots F y)[j]'hjy = φ ((sortedRoots F x)[j]'hjx) := by
      have hget : ((sortedRoots F x).map φ)[j]'(by rw [List.length_map]; exact hjx) =
          (sortedRoots F y)[j]'hjy := by congr 1
      rw [← hget, List.getElem_map]
    rw [hφj]
    exact hroot_sign _ (List.getElem_mem hjx) P hP

/-- Left-boundary sign of a nonzero real polynomial `p` on `openCell rs j` (using `-∞` limit at
`j = 0` and exact evaluation at `rs[j-1]` for `j > 0`). -/
def leftSign (p : Polynomial ℝ) (rs : List ℝ) (j : Fin (rs.length + 1)) : Ordering :=
  if hj : 0 < j.1 then signOf (p.eval (rs[j.1 - 1]'(by omega)))
  else signOf ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff)

/-- Right-boundary sign of a nonzero real polynomial `p` on `openCell rs j` (using `+∞` limit at
`j = rs.length` and exact evaluation at `rs[j]` for `j < rs.length`). -/
def rightSign (p : Polynomial ℝ) (rs : List ℝ) (j : Fin (rs.length + 1)) : Ordering :=
  if hj : j.1 < rs.length then signOf (p.eval (rs[j.1]'hj))
  else signOf p.leadingCoeff

/-- Strict monotonicity of `p` on `openCell rs j` when `p'` has constant sign `gt`:
characterizes existence, uniqueness, and sign of `p` on `openCell rs j` purely from
`leftSign p rs j` and `rightSign p rs j`. -/
lemma poly_openCell_of_deriv_pos (p : Polynomial ℝ) (hp : p ≠ 0)
    (rs : List ℝ) (hsorted : rs.Pairwise (· < ·)) (j : Fin (rs.length + 1))
    (hderiv : ∀ t ∈ openCell rs j, 0 < (Polynomial.derivative p).eval t) :
    (∀ a ∈ openCell rs j, ∀ b ∈ openCell rs j, a < b → p.eval a < p.eval b) ∧
    ((∃ t ∈ openCell rs j, p.eval t = 0) ↔
      leftSign p rs j = Ordering.lt ∧ rightSign p rs j = Ordering.gt) ∧
    ((∀ t ∈ openCell rs j, p.eval t ≠ 0) → ∀ t ∈ openCell rs j,
      signOf (p.eval t) = if leftSign p rs j = Ordering.lt then Ordering.lt else Ordering.gt) := by
  have hmono : ∀ a ∈ openCell rs j, ∀ b ∈ openCell rs j, a < b → p.eval a < p.eval b := by
    intro a ha b hb hab
    refine poly_strictMono_of_deriv_pos p hab fun t ht => hderiv t ?_
    exact ⟨fun hj => lt_trans (ha.1 hj) ht.1, fun hj => lt_trans ht.2 (hb.2 hj)⟩
  have hleft_lt : leftSign p rs j = Ordering.lt → ∃ a ∈ openCell rs j, p.eval a < 0 := by
    intro hl
    unfold leftSign at hl
    split_ifs at hl with hj
    · have hev : p.eval (rs[j.1 - 1]'(by omega)) < 0 := signOf_eq_lt.mp hl
      have htend : Filter.Tendsto (fun t => p.eval t) (nhds (rs[j.1 - 1]'(by omega)))
          (nhds (p.eval (rs[j.1 - 1]'(by omega)))) := p.continuous.continuousAt.tendsto
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend
        (-(p.eval (rs[j.1 - 1]'(by omega)))) (by linarith)
      let t₀ := (samplePts rs)[2 * j.1]'(by rw [samplePts_length]; omega)
      have ht₀ : t₀ ∈ openCell rs j := samplePts_even_mem_openCell rs hsorted j
      have hgt : rs[j.1 - 1]'(by omega) < t₀ := ht₀.1 hj
      let a := min (rs[j.1 - 1]'(by omega) + δ / 2) t₀
      have ha_mem : a ∈ openCell rs j := by
        refine ⟨fun hj' => ?_, fun hj' => lt_of_le_of_lt (min_le_right _ _) (ht₀.2 hj')⟩
        exact lt_min (by linarith) hgt
      have hdist : dist a (rs[j.1 - 1]'(by omega)) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (ha_mem.1 hj))]
        have h1 : a ≤ rs[j.1 - 1]'(by omega) + δ / 2 := min_le_left _ _
        linarith
      have hclose := hball hdist
      rw [Real.dist_eq, abs_lt] at hclose
      exact ⟨a, ha_mem, by linarith⟩
    · obtain ⟨M, hM⟩ := poly_eventually_sign_atBot p hp
      let t₀ := (samplePts rs)[2 * j.1]'(by rw [samplePts_length]; omega)
      have ht₀ : t₀ ∈ openCell rs j := samplePts_even_mem_openCell rs hsorted j
      let a := min M t₀
      have ha_mem : a ∈ openCell rs j :=
        ⟨fun hj' => absurd hj' hj, fun hj' => lt_of_le_of_lt (min_le_right _ _) (ht₀.2 hj')⟩
      have hsign : signOf (p.eval a) = Ordering.lt := (hM a (min_le_left _ _)).trans hl
      exact ⟨a, ha_mem, signOf_eq_lt.mp hsign⟩
  have hright_gt : rightSign p rs j = Ordering.gt → ∃ b ∈ openCell rs j, 0 < p.eval b := by
    intro hr
    unfold rightSign at hr
    split_ifs at hr with hj
    · have hev : 0 < p.eval (rs[j.1]'hj) := signOf_eq_gt.mp hr
      have htend : Filter.Tendsto (fun t => p.eval t) (nhds (rs[j.1]'hj))
          (nhds (p.eval (rs[j.1]'hj))) := p.continuous.continuousAt.tendsto
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend (p.eval (rs[j.1]'hj)) hev
      let t₀ := (samplePts rs)[2 * j.1]'(by rw [samplePts_length]; omega)
      have ht₀ : t₀ ∈ openCell rs j := samplePts_even_mem_openCell rs hsorted j
      have hlt : t₀ < rs[j.1]'hj := ht₀.2 hj
      let b := max (rs[j.1]'hj - δ / 2) t₀
      have hb_mem : b ∈ openCell rs j :=
        ⟨fun hj' => lt_of_lt_of_le (ht₀.1 hj') (le_max_right _ _),
         fun hj' => max_lt (by linarith) hlt⟩
      have hdist : dist b (rs[j.1]'hj) < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hb_mem.2 hj))]
        have h1 : rs[j.1]'hj - δ / 2 ≤ b := le_max_left _ _
        linarith
      have hclose := hball hdist
      rw [Real.dist_eq, abs_lt] at hclose
      exact ⟨b, hb_mem, by linarith⟩
    · obtain ⟨M, hM⟩ := poly_eventually_sign_atTop p hp
      let t₀ := (samplePts rs)[2 * j.1]'(by rw [samplePts_length]; omega)
      have ht₀ : t₀ ∈ openCell rs j := samplePts_even_mem_openCell rs hsorted j
      let b := max M t₀
      have hb_mem : b ∈ openCell rs j :=
        ⟨fun hj' => lt_of_lt_of_le (ht₀.1 hj') (le_max_right _ _), fun hj' => absurd hj' hj⟩
      have hsign : signOf (p.eval b) = Ordering.gt := (hM b (le_max_left _ _)).trans hr
      exact ⟨b, hb_mem, signOf_eq_gt.mp hsign⟩
  have hleft_bound : ∀ t ∈ openCell rs j, leftSign p rs j ≠ Ordering.lt → 0 < p.eval t := by
    intro t ht hnl
    unfold leftSign at hnl
    split_ifs at hnl with hj
    · have hge : 0 ≤ p.eval (rs[j.1 - 1]'(by omega)) := not_lt.mp (fun h =>
      hnl (signOf_eq_lt.mpr h))
      have hinc : p.eval (rs[j.1 - 1]'(by omega)) < p.eval t :=
        poly_strictMono_of_deriv_pos p (ht.1 hj) fun u hu =>
          hderiv u ⟨fun _ => hu.1, fun hj' => lt_trans hu.2 (ht.2 hj')⟩
      linarith
    · have hlc_ne : (-1 : ℝ) ^ p.natDegree * p.leadingCoeff ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (Polynomial.leadingCoeff_ne_zero.mpr hp)
      have hpos : 0 < (-1 : ℝ) ^ p.natDegree * p.leadingCoeff :=
        lt_of_le_of_ne (not_lt.mp (fun h => hnl (signOf_eq_lt.mpr h))) (Ne.symm hlc_ne)
      obtain ⟨M, hM⟩ := poly_eventually_sign_atBot p hp
      let a := min M (t - 1)
      have ha_mem : a ∈ openCell rs j :=
        ⟨fun hj' => absurd hj' hj, fun hj' =>
          lt_trans (lt_of_le_of_lt (min_le_right _ _) (by linarith)) (ht.2 hj')⟩
      have ha_pos : 0 < p.eval a :=
        signOf_eq_gt.mp ((hM a (min_le_left _ _)).trans (signOf_eq_gt.mpr hpos))
      have hinc : p.eval a < p.eval t :=
        hmono a ha_mem t ht (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      linarith
  have hright_bound : ∀ t ∈ openCell rs j, rightSign p rs j ≠ Ordering.gt → p.eval t < 0 := by
    intro t ht hnr
    unfold rightSign at hnr
    split_ifs at hnr with hj
    · have hle : p.eval (rs[j.1]'hj) ≤ 0 := not_lt.mp (fun h => hnr (signOf_eq_gt.mpr h))
      have hinc : p.eval t < p.eval (rs[j.1]'hj) :=
        poly_strictMono_of_deriv_pos p (ht.2 hj) fun u hu =>
          hderiv u ⟨fun hj' => lt_trans (ht.1 hj') hu.1, fun _ => hu.2⟩
      linarith
    · have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hneg : p.leadingCoeff < 0 :=
        lt_of_le_of_ne (not_lt.mp (fun h => hnr (signOf_eq_gt.mpr h))) hlc_ne
      obtain ⟨M, hM⟩ := poly_eventually_sign_atTop p hp
      let b := max M (t + 1)
      have hb_mem : b ∈ openCell rs j :=
        ⟨fun hj' => lt_trans (ht.1 hj') (lt_of_lt_of_le (by linarith) (le_max_right _ _)),
         fun hj' => absurd hj' hj⟩
      have hb_neg : p.eval b < 0 :=
        signOf_eq_lt.mp ((hM b (le_max_left _ _)).trans (signOf_eq_lt.mpr hneg))
      have hinc : p.eval t < p.eval b :=
        hmono t ht b hb_mem (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      linarith
  refine ⟨hmono, ?_, ?_⟩
  · constructor
    · rintro ⟨t, ht, hzero⟩
      constructor
      · by_contra hnl; linarith [hleft_bound t ht hnl]
      · by_contra hnr; linarith [hright_bound t ht hnr]
    · rintro ⟨hl, hr⟩
      obtain ⟨a, ha, ha_neg⟩ := hleft_lt hl
      obtain ⟨b, hb, hb_pos⟩ := hright_gt hr
      have hab : a < b := by
        by_contra hnot
        rcases lt_or_eq_of_le (not_lt.mp hnot) with hba | rfl
        · linarith [hmono b hb a ha hba]
        · linarith
      obtain ⟨t, ht_icc, ht_zero⟩ := intermediate_value_Icc (le_of_lt hab) p.continuous.continuousOn
        ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
      refine ⟨t, ⟨fun hj => lt_of_lt_of_le (ha.1 hj) ht_icc.1,
        fun hj => lt_of_le_of_lt ht_icc.2 (hb.2 hj)⟩, ht_zero⟩
  · intro hno t ht
    split_ifs with hl
    · have hnr : rightSign p rs j ≠ Ordering.gt := by
        intro hr
        obtain ⟨a, ha, ha_neg⟩ := hleft_lt hl
        obtain ⟨b, hb, hb_pos⟩ := hright_gt hr
        have hab : a < b := by
          by_contra hnot
          rcases lt_or_eq_of_le (not_lt.mp hnot) with hba | rfl
          · linarith [hmono b hb a ha hba]
          · linarith
        obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc (le_of_lt hab) p.continuous.continuousOn
          ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
        exact hno c ⟨fun hj => lt_of_lt_of_le (ha.1 hj) hc.1,
          fun hj => lt_of_le_of_lt hc.2 (hb.2 hj)⟩ hcz
      exact signOf_eq_lt.mpr (hright_bound t ht hnr)
    · exact signOf_eq_gt.mpr (hleft_bound t ht hl)

/-- Antitone dual of `poly_openCell_of_deriv_pos` when `p'` has constant sign `lt`. -/
lemma poly_openCell_of_deriv_neg (p : Polynomial ℝ) (hp : p ≠ 0)
    (rs : List ℝ) (hsorted : rs.Pairwise (· < ·)) (j : Fin (rs.length + 1))
    (hderiv : ∀ t ∈ openCell rs j, (Polynomial.derivative p).eval t < 0) :
    (∀ a ∈ openCell rs j, ∀ b ∈ openCell rs j, a < b → p.eval b < p.eval a) ∧
    ((∃ t ∈ openCell rs j, p.eval t = 0) ↔
      leftSign p rs j = Ordering.gt ∧ rightSign p rs j = Ordering.lt) ∧
    ((∀ t ∈ openCell rs j, p.eval t ≠ 0) → ∀ t ∈ openCell rs j,
      signOf (p.eval t) = if leftSign p rs j = Ordering.gt then Ordering.gt else Ordering.lt) := by
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  have hnd : ∀ t ∈ openCell rs j, 0 < (Polynomial.derivative (-p)).eval t := fun t ht => by
    simp only [map_neg, eval_neg]; linarith [hderiv t ht]
  obtain ⟨hmono, hex, hconst⟩ := poly_openCell_of_deriv_pos (-p) hnp rs hsorted j hnd
  have hls : leftSign (-p) rs j = Ordering.lt ↔ leftSign p rs j = Ordering.gt := by
    unfold leftSign
    split_ifs with hj
    · simp only [eval_neg, signOf_eq_lt, signOf_eq_gt, neg_lt_zero]
    · simp only [Polynomial.natDegree_neg, Polynomial.leadingCoeff_neg, mul_neg,
        signOf_eq_lt, signOf_eq_gt, neg_lt_zero]
  have hrs : rightSign (-p) rs j = Ordering.gt ↔ rightSign p rs j = Ordering.lt := by
    unfold rightSign
    split_ifs with hj
    · simp only [eval_neg, signOf_eq_gt, signOf_eq_lt, neg_pos]
    · simp only [Polynomial.leadingCoeff_neg, signOf_eq_gt, signOf_eq_lt, neg_pos]
  refine ⟨fun a ha b hb hab => by
    have := hmono a ha b hb hab
    simp only [eval_neg] at this
    linarith,
    ?_, ?_⟩
  · constructor
    · rintro ⟨t, ht, h0⟩
      have h1 := hex.mp ⟨t, ht, by simp [h0]⟩
      exact ⟨hls.mp h1.1, hrs.mp h1.2⟩
    · rintro ⟨hl, hr⟩
      obtain ⟨t, ht, h0⟩ := hex.mpr ⟨hls.mpr hl, hrs.mpr hr⟩
      exact ⟨t, ht, by simp only [eval_neg, neg_eq_zero] at h0; exact h0⟩
  · intro hno t ht
    have h1 := hconst (fun u hu => by simp only [eval_neg, neg_ne_zero]; exact hno u hu) t ht
    simp only [eval_neg] at h1
    split_ifs with hl
    · have hl' : leftSign (-p) rs j = Ordering.lt := hls.mpr hl
      simp only [hl', ↓reduceIte] at h1
      exact signOf_eq_gt.mpr (by linarith [signOf_eq_lt.mp h1])
    · have hl' : leftSign (-p) rs j ≠ Ordering.lt := fun h => hl (hls.mp h)
      simp only [hl', ↓reduceIte] at h1
      exact signOf_eq_lt.mpr (by linarith [signOf_eq_gt.mp h1])

/-- Monotonicity of `signTable` equality under subsetting: if `F ⊆ H` and `signTable H x =
signTable H y`,
then `signTable F x = signTable F y`. -/
lemma signTable_eq_of_subset {n : ℕ}
    {F H : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} (hsub : F ⊆ H)
    {x y : Fin n → ℝ} (hTab : signTable H x = signTable H y) :
    signTable F x = signTable F y := by
  classical
  have hH_zero_iff : ∀ P (hP : P ∈ H), evalParam x P = 0 ↔ evalParam y P = 0 := by
    intro P hP
    have hiff : ∀ z : Fin n → ℝ,
        evalParam z P = 0 ↔ ∀ σ ∈ signTable H z, σ ⟨P, hP⟩ = Ordering.eq := by
      intro z
      constructor
      · intro h0 σ hσ
        obtain ⟨t, rfl⟩ := exists_real_of_mem_signTable H z hσ
        simp [h0, signOf]
      · intro hall
        by_contra hne
        obtain ⟨M, hM⟩ := poly_eventually_sign_atTop (evalParam z P) hne
        have hlc : (evalParam z P).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
        have h1 := hall _ (signVec_mem_signTable H z M)
        have h2 := hM M le_rfl
        rw [h1] at h2
        exact hlc (signOf_eq_eq.mp h2.symm)
    rw [hiff x, hiff y, hTab]
  have hlenH : (sortedRoots H x).length = (sortedRoots H y).length := by
    have h := congrArg List.length hTab
    simp only [signTable, List.length_map, samplePts_length] at h
    omega
  have hH_root_sign : ∀ (idx : ℕ) (h1 : idx < (sortedRoots H x).length)
      (P : Polynomial (MvPolynomial (Fin n) ℝ)) (hP : P ∈ H),
      signOf ((evalParam x P).eval ((sortedRoots H x)[idx]'h1)) =
      signOf ((evalParam y P).eval ((sortedRoots H y)[idx]'(by omega))) := by
    intro idx h1 P hP
    have hget := List.ext_getElem_iff.mp hTab |>.2 (2 * idx + 1)
      (by simp [signTable, samplePts_length]; omega)
      (by simp [signTable, samplePts_length]; omega)
    simp only [signTable, List.getElem_map] at hget
    have hget' := congrFun hget ⟨P, hP⟩
    rwa [samplePts_getElem_odd (sortedRoots H x) idx h1,
         samplePts_getElem_odd (sortedRoots H y) idx (by omega)] at hget'
  have hH_cell_sign : ∀ (idx : ℕ) (h1 : idx < (sortedRoots H x).length + 1)
      (P : Polynomial (MvPolynomial (Fin n) ℝ)) (hP : P ∈ H),
      signOf ((evalParam x P).eval
        ((samplePts (sortedRoots H x))[2 * idx]'(by rw [samplePts_length]; omega))) =
      signOf ((evalParam y P).eval
        ((samplePts (sortedRoots H y))[2 * idx]'(by rw [samplePts_length]; omega))) := by
    intro idx h1 P hP
    have hget := List.ext_getElem_iff.mp hTab |>.2 (2 * idx)
      (by simp [signTable, samplePts_length]; omega)
      (by simp [signTable, samplePts_length]; omega)
    simp only [signTable, List.getElem_map] at hget
    exact congrFun hget ⟨P, hP⟩
  let ψ : ℝ → ℝ := fun r =>
    if h : r ∈ sortedRoots H x then
      let idx := (sortedRoots H x).idxOf r
      (sortedRoots H y)[idx]'(by
        have hlt : idx < (sortedRoots H x).length := List.idxOf_lt_length_of_mem h
        omega)
    else 0
  have hψ_idx : ∀ (idx : ℕ) (h1 : idx < (sortedRoots H x).length),
      ψ ((sortedRoots H x)[idx]'h1) = (sortedRoots H y)[idx]'(by omega) := by
    intro idx h1
    have hmem : (sortedRoots H x)[idx]'h1 ∈ sortedRoots H x := List.getElem_mem h1
    have hnodup : (sortedRoots H x).Nodup := Finset.sort_nodup _ _
    have hidx : (sortedRoots H x).idxOf ((sortedRoots H x)[idx]'h1) = idx :=
      List.Nodup.idxOf_getElem hnodup idx h1
    simp only [ψ, hmem, ↓reduceDIte, hidx]
  have hF_sub_H : ∀ z : Fin n → ℝ, ∀ r ∈ sortedRoots F z, r ∈ sortedRoots H z := by
    intro z r hr
    rw [mem_sortedRoots_iff, mem_paramRootSet_iff] at hr ⊢
    obtain ⟨P, hP, hne, hev⟩ := hr
    exact ⟨P, hsub hP, hne, hev⟩
  have hψ_F_iff : ∀ r ∈ sortedRoots H x,
      r ∈ sortedRoots F x ↔ ψ r ∈ sortedRoots F y := by
    intro r hr
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
    rw [hψ_idx idx hidx, mem_sortedRoots_iff, mem_sortedRoots_iff,
      mem_paramRootSet_iff, mem_paramRootSet_iff]
    constructor <;> rintro ⟨P, hP, hne, hev⟩
    · refine ⟨P, hP, (hH_zero_iff P (hsub hP)).not.mp hne, ?_⟩
      exact signOf_eq_eq.mp ((hH_root_sign idx hidx P (hsub hP)).symm.trans (signOf_eq_eq.mpr hev))
    · refine ⟨P, hP, (hH_zero_iff P (hsub hP)).not.mpr hne, ?_⟩
      exact signOf_eq_eq.mp ((hH_root_sign idx hidx P (hsub hP)).trans (signOf_eq_eq.mpr hev))
  have hmemF : ∀ r ∈ sortedRoots F x, ψ r ∈ sortedRoots F y :=
    fun r hr => (hψ_F_iff r (hF_sub_H x r hr)).mp hr
  have hsurjF : ∀ s ∈ sortedRoots F y, ∃ r ∈ sortedRoots F x, ψ r = s := by
    intro s hs
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hF_sub_H y s hs)
    have hidx_x : idx < (sortedRoots H x).length := by omega
    refine ⟨(sortedRoots H x)[idx]'hidx_x, ?_, hψ_idx idx hidx_x⟩
    exact (hψ_F_iff _ (List.getElem_mem hidx_x)).mpr (by rwa [hψ_idx idx hidx_x])
  have hmonoF : ∀ r₁ ∈ sortedRoots F x, ∀ r₂ ∈ sortedRoots F x, r₁ < r₂ → ψ r₁ < ψ r₂ := by
    intro r₁ hr₁ r₂ hr₂ hlt
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem (hF_sub_H x r₁ hr₁)
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem (hF_sub_H x r₂ hr₂)
    rw [hψ_idx i₁ hi₁, hψ_idx i₂ hi₂]
    have hilt : i₁ < i₂ := (pairwise_lt_getElem_iff (sortedRoots_pairwise H x) hi₁ hi₂).mp hlt
    exact (pairwise_lt_getElem_iff (sortedRoots_pairwise H y) (by omega) (by omega)).mpr hilt
  have hmapF : (sortedRoots F x).map ψ = sortedRoots F y :=
    pairwise_lt_eq_map_of_order_bij (sortedRoots_pairwise F x) (sortedRoots_pairwise F y)
      ψ hmemF hsurjF hmonoF
  have hlenF : (sortedRoots F x).length = (sortedRoots F y).length := by
    rw [← hmapF, List.length_map]
  refine signTable_eq_of_root_bij F x y ψ hmemF hsurjF hmonoF ?_ ?_
  · intro r hr P hP
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hF_sub_H x r hr)
    rw [hψ_idx idx hidx]
    exact hH_root_sign idx hidx P (hsub hP)
  · intro j P hP tx ty htx hty
    have hex_idx : ∃ idx : ℕ, ∃ hidx : idx < (sortedRoots H x).length + 1,
        (samplePts (sortedRoots H x))[2 * idx]'(by rw [samplePts_length]; omega) ∈
          openCell (sortedRoots F x) j ∧
        (samplePts (sortedRoots H y))[2 * idx]'(by rw [samplePts_length]; omega) ∈
          openCell (sortedRoots F y) ⟨j.1, by omega⟩ := by
      by_cases hj0 : j.1 = 0
      · refine ⟨0, Nat.zero_lt_succ _, ?_, ?_⟩
        · constructor
          · intro h; omega
          · intro hjlt
            obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (hF_sub_H x _ (List.getElem_mem hjlt))
            have h0 := samplePts_even_mem_openCell (sortedRoots H x) (sortedRoots_pairwise H x)
              ⟨0, Nat.zero_lt_succ _⟩
            have h0lt : 0 < (sortedRoots H x).length := Nat.zero_lt_of_lt hk
            have hle : (sortedRoots H x)[0]'h0lt ≤ (sortedRoots H x)[k]'hk := by
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · exact le_rfl
              · exact le_of_lt ((pairwise_lt_getElem_iff (sortedRoots_pairwise H x) _ _).mpr hkpos)
            rw [← hkeq]
            exact lt_of_lt_of_le (h0.2 h0lt) hle
        · constructor
          · intro h; dsimp only at h; omega
          · intro hjlt
            dsimp only at hjlt
            obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (hF_sub_H y _ (List.getElem_mem hjlt))
            have h0 := samplePts_even_mem_openCell (sortedRoots H y) (sortedRoots_pairwise H y)
              ⟨0, Nat.zero_lt_succ _⟩
            have h0lt : 0 < (sortedRoots H y).length := Nat.zero_lt_of_lt hk
            have hle : (sortedRoots H y)[0]'h0lt ≤ (sortedRoots H y)[k]'hk := by
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · exact le_rfl
              · exact le_of_lt ((pairwise_lt_getElem_iff (sortedRoots_pairwise H y) _ _).mpr hkpos)
            rw [← hkeq]
            exact lt_of_lt_of_le (h0.2 h0lt) hle
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        have hj1 : j.1 - 1 < (sortedRoots F x).length := by omega
        obtain ⟨k, hk, hkeq⟩ :=
          List.getElem_of_mem (hF_sub_H x _ (List.getElem_mem hj1))
        have hkeq_y : (sortedRoots H y)[k]'(by omega) = (sortedRoots F y)[j.1 - 1]'(by omega) := by
          have h1 : ((sortedRoots F x).map ψ)[j.1 - 1]'(by rw [List.length_map]; omega) =
              (sortedRoots F y)[j.1 - 1]'(by omega) := by congr 1
          rw [← h1, List.getElem_map, ← hkeq, hψ_idx k hk]
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · have hsp := samplePts_even_mem_openCell (sortedRoots H x) (sortedRoots_pairwise H x)
            ⟨k + 1, by omega⟩
          constructor
          · intro _; rw [← hkeq]; exact hsp.1 (by dsimp only; omega)
          · intro hjlt
            obtain ⟨k', hk', hk'eq⟩ := List.getElem_of_mem (hF_sub_H x _ (List.getElem_mem hjlt))
            have hlt_f : (sortedRoots F x)[j.1 - 1]'(by omega) < (sortedRoots F x)[j.1]'hjlt :=
              (pairwise_lt_getElem_iff (sortedRoots_pairwise F x) _ _).mpr (by omega)
            rw [← hkeq, ← hk'eq] at hlt_f
            have hkk' : k < k' :=
              (pairwise_lt_getElem_iff (sortedRoots_pairwise H x) hk hk').mp hlt_f
            have hle : (sortedRoots H x)[k + 1]'(by omega) ≤ (sortedRoots H x)[k']'hk' := by
              rcases lt_or_eq_of_le (Nat.succ_le_of_lt hkk') with hlt | heq
              · exact le_of_lt ((pairwise_lt_getElem_iff (sortedRoots_pairwise H x) _ _).mpr hlt)
              · subst heq; exact le_rfl
            rw [← hk'eq]
            exact lt_of_lt_of_le (hsp.2 (by dsimp only; omega)) hle
        · have hsp := samplePts_even_mem_openCell (sortedRoots H y) (sortedRoots_pairwise H y)
            ⟨k + 1, by omega⟩
          constructor
          · intro _; dsimp only; rw [← hkeq_y]; exact hsp.1 (by dsimp only; omega)
          · intro hjlt
            dsimp only at hjlt
            obtain ⟨k', hk', hk'eq⟩ := List.getElem_of_mem (hF_sub_H y _ (List.getElem_mem hjlt))
            have hlt_f : (sortedRoots F y)[j.1 - 1]'(by omega) < (sortedRoots F y)[j.1]'hjlt :=
              (pairwise_lt_getElem_iff (sortedRoots_pairwise F y) _ _).mpr (by omega)
            rw [← hkeq_y, ← hk'eq] at hlt_f
            have hkk' : k < k' :=
              (pairwise_lt_getElem_iff (sortedRoots_pairwise H y) (by omega) hk').mp hlt_f
            have hle : (sortedRoots H y)[k + 1]'(by omega) ≤ (sortedRoots H y)[k']'hk' := by
              rcases lt_or_eq_of_le (Nat.succ_le_of_lt hkk') with hlt | heq
              · exact le_of_lt ((pairwise_lt_getElem_iff (sortedRoots_pairwise H y) _ _).mpr hlt)
              · subst heq; exact le_rfl
            rw [← hk'eq]
            exact lt_of_lt_of_le (hsp.2 (by dsimp only; omega)) hle
    obtain ⟨idx, hidx, hsx, hsy⟩ := hex_idx
    have h1 := congrFun (signVec_eq_of_no_root_Icc F x
      (openCell_no_root (sortedRoots F x) (sortedRoots_pairwise F x) j htx hsx)) ⟨P, hP⟩
    have h2 := congrFun (signVec_eq_of_no_root_Icc F y
      (openCell_no_root (sortedRoots F y) (sortedRoots_pairwise F y) ⟨j.1, by omega⟩ hty hsy))
      ⟨P, hP⟩
    exact h1.trans ((hH_cell_sign idx hidx P (hsub hP)).trans h2.symm)

/-- **Cohen--Hörmander Determinacy Step:**
Given a degree bound `D + 1` and family `F` with `∀ P ∈ F, P.natDegree ≤ D + 1`, let `G₂ ⊆ G₃`
be a lower-degree closure with `∀ H ∈ G₂, H.natDegree ≤ D`. If two parameters `x, y : Fin n → ℝ`
share the same `signTable G₃` and the same signs on all coefficients of `F ∪ G₃` up to degree
`D + 1`, then `signTable F x = signTable F y`. -/
lemma signTable_eq_of_lower_closure {n : ℕ} (D : ℕ)
    (F G₂ G₃ : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (hFdeg : ∀ P ∈ F, P.natDegree ≤ D + 1)
    (hG₂deg : ∀ H ∈ G₂, H.natDegree ≤ D)
    (hG₂sub : G₂ ⊆ G₃)
    (_hF_lo : ∀ P ∈ F, P.natDegree ≤ D → P ∈ G₂)
    (hF_trunc : ∀ P ∈ F, polyTrunc P (D + 1) ∈ G₂)
    (hF_deriv : ∀ P ∈ F, Polynomial.derivative P ∈ G₂)
    (hF_spoly : ∀ P ∈ F, ∀ Q ∈ F,
      C (Q.coeff (D + 1)) * P - C (P.coeff (D + 1)) * Q ∈ G₂)
    (hG₂_trunc : ∀ H ∈ G₂, ∀ k ≤ D + 1, polyTrunc H k ∈ G₂)
    (hG₃_prem : ∀ P ∈ F, ∀ H ∈ G₂, 1 ≤ H.natDegree → pseudoRem P H ∈ G₃)
    {x y : Fin n → ℝ}
    (hTab : signTable G₃ x = signTable G₃ y)
    (hCoeff : ∀ H ∈ F ∪ G₃, ∀ k ≤ D + 1,
      signOf (MvPolynomial.eval x (H.coeff k)) = signOf (MvPolynomial.eval y (H.coeff k))) :
    signTable F x = signTable F y := by
  classical
  -- Step 1: Zero/nonzero equivalence and degree/leading-coeff agreement on `F` and `G₃`.
  have hG₃_zero_iff : ∀ H (hH : H ∈ G₃), evalParam x H = 0 ↔ evalParam y H = 0 := by
    intro H hH
    have hiff : ∀ z : Fin n → ℝ,
        evalParam z H = 0 ↔ ∀ σ ∈ signTable G₃ z, σ ⟨H, hH⟩ = Ordering.eq := by
      intro z
      constructor
      · intro h0 σ hσ
        obtain ⟨t, rfl⟩ := exists_real_of_mem_signTable G₃ z hσ
        simp [h0, signOf]
      · intro hall
        by_contra hne
        obtain ⟨M, hM⟩ := poly_eventually_sign_atTop (evalParam z H) hne
        have hlc : (evalParam z H).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
        have h1 := hall _ (signVec_mem_signTable G₃ z M)
        have h2 := hM M le_rfl
        rw [h1] at h2
        exact hlc (signOf_eq_eq.mp h2.symm)
    rw [hiff x, hiff y, hTab]
  have hF_zero_iff : ∀ P ∈ F, evalParam x P = 0 ↔ evalParam y P = 0 := by
    intro P hP
    have hdeg := hFdeg P hP
    constructor <;> intro h0 <;> ext k
    · by_cases hk : k ≤ D + 1
      · have hx : MvPolynomial.eval x (P.coeff k) = 0 := by
          rw [← evalParam_coeff, h0, coeff_zero]
        rw [evalParam_coeff, coeff_zero]
        exact signOf_eq_eq.mp ((hCoeff P (Finset.mem_union_left _ hP) k hk).symm.trans
          (signOf_eq_eq.mpr hx))
      · rw [evalParam_coeff, coeff_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          map_zero]
    · by_cases hk : k ≤ D + 1
      · have hy : MvPolynomial.eval y (P.coeff k) = 0 := by
          rw [← evalParam_coeff, h0, coeff_zero]
        rw [evalParam_coeff, coeff_zero]
        exact signOf_eq_eq.mp ((hCoeff P (Finset.mem_union_left _ hP) k hk).trans
          (signOf_eq_eq.mpr hy))
      · rw [evalParam_coeff, coeff_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          map_zero]
  -- Step 2: Order-preserving root bijection `ψ₃` on `G₃` restricting to `G₂`, plus `signTable
  -- G₂` eq.
  have hTab2 : signTable G₂ x = signTable G₂ y := signTable_eq_of_subset hG₂sub hTab
  have hlen3 : (sortedRoots G₃ x).length = (sortedRoots G₃ y).length := by
    have h := congrArg List.length hTab
    simp only [signTable, List.length_map, samplePts_length] at h
    omega
  have hlen2 : (sortedRoots G₂ x).length = (sortedRoots G₂ y).length := by
    have h := congrArg List.length hTab2
    simp only [signTable, List.length_map, samplePts_length] at h
    omega
  have hG₃_root_sign : ∀ (idx : ℕ) (h1 : idx < (sortedRoots G₃ x).length)
      (H : Polynomial (MvPolynomial (Fin n) ℝ)) (hH : H ∈ G₃),
      signOf ((evalParam x H).eval ((sortedRoots G₃ x)[idx]'h1)) =
      signOf ((evalParam y H).eval ((sortedRoots G₃ y)[idx]'(by omega))) := by
    intro idx h1 H hH
    have hget := List.ext_getElem_iff.mp hTab |>.2 (2 * idx + 1)
      (by simp [signTable, samplePts_length]; omega)
      (by simp [signTable, samplePts_length]; omega)
    simp only [signTable, List.getElem_map] at hget
    have hget' := congrFun hget ⟨H, hH⟩
    rwa [samplePts_getElem_odd (sortedRoots G₃ x) idx h1,
         samplePts_getElem_odd (sortedRoots G₃ y) idx (by omega)] at hget'
  let ψ₃ : ℝ → ℝ := fun r =>
    if h : r ∈ sortedRoots G₃ x then
      let idx := (sortedRoots G₃ x).idxOf r
      (sortedRoots G₃ y)[idx]'(by
        have hlt : idx < (sortedRoots G₃ x).length := List.idxOf_lt_length_of_mem h
        omega)
    else 0
  have hψ₃_idx : ∀ (idx : ℕ) (h1 : idx < (sortedRoots G₃ x).length),
      ψ₃ ((sortedRoots G₃ x)[idx]'h1) = (sortedRoots G₃ y)[idx]'(by omega) := by
    intro idx h1
    have hmem : (sortedRoots G₃ x)[idx]'h1 ∈ sortedRoots G₃ x := List.getElem_mem h1
    have hnodup : (sortedRoots G₃ x).Nodup := Finset.sort_nodup _ _
    have hidx : (sortedRoots G₃ x).idxOf ((sortedRoots G₃ x)[idx]'h1) = idx :=
      List.Nodup.idxOf_getElem hnodup idx h1
    simp only [ψ₃, hmem, ↓reduceDIte, hidx]
  have hG₂_sub_G₃_roots : ∀ z : Fin n → ℝ, ∀ r ∈ sortedRoots G₂ z, r ∈ sortedRoots G₃ z := by
    intro z r hr
    rw [mem_sortedRoots_iff, mem_paramRootSet_iff] at hr ⊢
    obtain ⟨H, hH, hne, hev⟩ := hr
    exact ⟨H, hG₂sub hH, hne, hev⟩
  have hψ₃_G₂_iff : ∀ r ∈ sortedRoots G₃ x, r ∈ sortedRoots G₂ x ↔ ψ₃ r ∈ sortedRoots G₂ y := by
    intro r hr
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
    rw [hψ₃_idx idx hidx, mem_sortedRoots_iff, mem_sortedRoots_iff,
      mem_paramRootSet_iff, mem_paramRootSet_iff]
    constructor <;> rintro ⟨H, hH, hne, hev⟩
    · refine ⟨H, hH, (hG₃_zero_iff H (hG₂sub hH)).not.mp hne, ?_⟩
      exact signOf_eq_eq.mp ((hG₃_root_sign idx hidx H (hG₂sub hH)).symm.trans
        (signOf_eq_eq.mpr hev))
    · refine ⟨H, hH, (hG₃_zero_iff H (hG₂sub hH)).not.mpr hne, ?_⟩
      exact signOf_eq_eq.mp ((hG₃_root_sign idx hidx H (hG₂sub hH)).trans (signOf_eq_eq.mpr hev))
  have hψ₃_G₂_map : (sortedRoots G₂ x).map ψ₃ = sortedRoots G₂ y := by
    refine pairwise_lt_eq_map_of_order_bij (sortedRoots_pairwise G₂ x) (sortedRoots_pairwise G₂ y)
      ψ₃ (fun r hr => (hψ₃_G₂_iff r (hG₂_sub_G₃_roots x r hr)).mp hr) ?_ ?_
    · intro s hs
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hG₂_sub_G₃_roots y s hs)
      have hidx_x : idx < (sortedRoots G₃ x).length := by omega
      refine ⟨(sortedRoots G₃ x)[idx]'hidx_x, ?_, hψ₃_idx idx hidx_x⟩
      exact (hψ₃_G₂_iff _ (List.getElem_mem hidx_x)).mpr (by rwa [hψ₃_idx idx hidx_x])
    · intro r₁ hr₁ r₂ hr₂ hlt
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem (hG₂_sub_G₃_roots x r₁ hr₁)
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem (hG₂_sub_G₃_roots x r₂ hr₂)
      rw [hψ₃_idx i₁ hi₁, hψ₃_idx i₂ hi₂]
      have hilt : i₁ < i₂ := (pairwise_lt_getElem_iff (sortedRoots_pairwise G₃ x) hi₁ hi₂).mp hlt
      exact (pairwise_lt_getElem_iff (sortedRoots_pairwise G₃ y) (by omega) (by omega)).mpr hilt
  have hψ₃_G₂_idx : ∀ (j : ℕ) (hj : j < (sortedRoots G₂ x).length),
      ψ₃ ((sortedRoots G₂ x)[j]'hj) = (sortedRoots G₂ y)[j]'(by omega) := by
    intro j hj
    have h1 : ((sortedRoots G₂ x).map ψ₃)[j]'(by rw [List.length_map]; exact hj) =
        (sortedRoots G₂ y)[j]'(by omega) := by congr 1
    rwa [List.getElem_map] at h1
  have hG₂_root_sign : ∀ (j : ℕ) (hj : j < (sortedRoots G₂ x).length)
      (H : Polynomial (MvPolynomial (Fin n) ℝ)), H ∈ G₃ →
      signOf ((evalParam x H).eval ((sortedRoots G₂ x)[j]'hj)) =
      signOf ((evalParam y H).eval ((sortedRoots G₂ y)[j]'(by omega))) := by
    intro j hj H hH
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (hG₂_sub_G₃_roots x _ (List.getElem_mem hj))
    have hy_eq : (sortedRoots G₂ y)[j]'(by omega) = (sortedRoots G₃ y)[idx]'(by omega) := by
      rw [← hψ₃_G₂_idx j hj, ← heq, hψ₃_idx idx hidx]
    rw [← heq, hy_eq]
    exact hG₃_root_sign idx hidx H hH
  have hG₂_cell_sign : ∀ (j : Fin ((sortedRoots G₂ x).length + 1))
      (H : Polynomial (MvPolynomial (Fin n) ℝ)), H ∈ G₂ →
      ∀ (tx ty : ℝ),
        tx ∈ openCell (sortedRoots G₂ x) j →
        ty ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩ →
        signOf ((evalParam x H).eval tx) = signOf ((evalParam y H).eval ty) := by
    intro j H hH tx ty htx hty
    have hget := List.ext_getElem_iff.mp hTab2 |>.2 (2 * j.1)
      (by simp [signTable, samplePts_length]; omega)
      (by simp [signTable, samplePts_length]; omega)
    simp only [signTable, List.getElem_map] at hget
    have hsp := congrFun hget ⟨H, hH⟩
    have h1 := congrFun (signVec_eq_of_no_root_Icc G₂ x
      (openCell_no_root (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x) j htx
        (samplePts_even_mem_openCell (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x) j))) ⟨H, hH⟩
    have h2 := congrFun (signVec_eq_of_no_root_Icc G₂ y
      (openCell_no_root (sortedRoots G₂ y) (sortedRoots_pairwise G₂ y) ⟨j.1, by omega⟩ hty
        (samplePts_even_mem_openCell (sortedRoots G₂ y) (sortedRoots_pairwise G₂ y) ⟨j.1,
          by omega⟩)))
      ⟨H, hH⟩
    exact h1.trans (hsp.trans h2.symm)
  -- Step 3: Active vs passive classification of `P ∈ F` and sign agreement at all `G₂`-roots.
  let IsActive : Polynomial (MvPolynomial (Fin n) ℝ) → Prop :=
    fun P => MvPolynomial.eval x (P.coeff (D + 1)) ≠ 0
  have hActive_iff : ∀ P ∈ F,
      IsActive P ↔ MvPolynomial.eval y (P.coeff (D + 1)) ≠ 0 := by
    intro P hP
    have hc := hCoeff P (Finset.mem_union_left _ hP) (D + 1) le_rfl
    constructor <;> intro h h0
    · exact h (signOf_eq_eq.mp (hc.trans (signOf_eq_eq.mpr h0)))
    · exact h (signOf_eq_eq.mp (hc.symm.trans (signOf_eq_eq.mpr h0)))
  have hPassive_in_G₂ : ∀ P ∈ F, ¬ IsActive P →
      ∃ Q ∈ G₂, evalParam x P = evalParam x Q ∧ evalParam y P = evalParam y Q := by
    intro P hP hnot
    have hx0 : MvPolynomial.eval x (P.coeff (D + 1)) = 0 := not_not.mp hnot
    have hy0 : MvPolynomial.eval y (P.coeff (D + 1)) = 0 :=
      not_ne_iff.mp ((hActive_iff P hP).not.mp hnot)
    refine ⟨polyTrunc P (D + 1), hF_trunc P hP, ?_, ?_⟩
    · ext k
      rw [evalParam_coeff, evalParam_coeff, coeff_polyTrunc]
      split_ifs with hk
      · rfl
      · rcases eq_or_lt_of_le (not_lt.mp hk) with rfl | hgt
        · rw [hx0, map_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hFdeg P hP) hgt), map_zero]
    · ext k
      rw [evalParam_coeff, evalParam_coeff, coeff_polyTrunc]
      split_ifs with hk
      · rfl
      · rcases eq_or_lt_of_le (not_lt.mp hk) with rfl | hgt
        · rw [hy0, map_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hFdeg P hP) hgt), map_zero]
  have hF_G₂_root_sign : ∀ (j : ℕ) (hj : j < (sortedRoots G₂ x).length)
      (P : Polynomial (MvPolynomial (Fin n) ℝ)), P ∈ F →
      signOf ((evalParam x P).eval ((sortedRoots G₂ x)[j]'hj)) =
      signOf ((evalParam y P).eval ((sortedRoots G₂ y)[j]'(by omega))) := by
    intro j hj P hP
    have hr := (mem_paramRootSet_iff G₂ x _).mp ((mem_sortedRoots_iff G₂ x _).mp
      (List.getElem_mem hj))
    obtain ⟨H, hH, hHx_ne, hHx_root⟩ := hr
    have hHy_ne : evalParam y H ≠ 0 := (hG₃_zero_iff H (hG₂sub hH)).not.mp hHx_ne
    have hHy_root : (evalParam y H).eval ((sortedRoots G₂ y)[j]'(by omega)) = 0 :=
      signOf_eq_eq.mp ((hG₂_root_sign j hj H (hG₂sub hH)).symm.trans (signOf_eq_eq.mpr hHx_root))
    set m := (evalParam x H).natDegree with hm_def
    have hm_le : m ≤ D := le_trans Polynomial.natDegree_map_le (hG₂deg H hH)
    set H' := polyTrunc H (m + 1) with hH'_def
    have hH'_mem : H' ∈ G₂ := hG₂_trunc H hH (m + 1) (by omega)
    have hH'_x : evalParam x H' = evalParam x H := by
      ext k
      rw [evalParam_coeff, evalParam_coeff, coeff_polyTrunc]
      split_ifs with hk
      · rfl
      · rw [map_zero, ← evalParam_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hH'_y : evalParam y H' = evalParam y H := by
      ext k
      rw [evalParam_coeff, evalParam_coeff, coeff_polyTrunc]
      split_ifs with hk
      · rfl
      · rw [map_zero]
        by_cases hkD : k ≤ D + 1
        · have hx0 : MvPolynomial.eval x (H.coeff k) = 0 := by
            rw [← evalParam_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact (signOf_eq_eq.mp ((hCoeff H (Finset.mem_union_right _ (hG₂sub hH)) k hkD).symm.trans
            (signOf_eq_eq.mpr hx0))).symm
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hG₂deg H hH; omega), map_zero]
    have hH'_ne : H' ≠ 0 := fun h0 => hHx_ne (by rw [← hH'_x, h0, evalParam, Polynomial.map_zero])
    have hH'_lc_x_ne : MvPolynomial.eval x (H'.coeff m) ≠ 0 := by
      rw [← evalParam_coeff, hH'_x]
      exact Polynomial.leadingCoeff_ne_zero.mpr hHx_ne
    have hH'_deg : H'.natDegree = m := by
      apply le_antisymm (by simpa [hH'_def] using natDegree_polyTrunc_le H (m + 1))
      exact Polynomial.le_natDegree_of_ne_zero (fun h0 => hH'_lc_x_ne (by simp [h0]))
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hm_eq
      rw [hC, Polynomial.eval_C] at hHx_root
      exact hHx_ne (by rw [hC, hHx_root, map_zero])
    have hH'_lc_eq : H'.leadingCoeff = H.coeff m := by
      rw [Polynomial.leadingCoeff, hH'_deg, hH'_def, coeff_polyTrunc]
      simp
    have hax_ne : MvPolynomial.eval x H'.leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff, hH'_deg]; exact hH'_lc_x_ne
    have hax_sign : signOf (MvPolynomial.eval x H'.leadingCoeff) =
        signOf (MvPolynomial.eval y H'.leadingCoeff) := by
      rw [hH'_lc_eq]
      exact hCoeff H (Finset.mem_union_right _ (hG₂sub hH)) m (by omega)
    obtain ⟨e, Q, hspec⟩ := pseudoRem_spec P H'
    have hR_mem : pseudoRem P H' ∈ G₃ := hG₃_prem P hP H' hH'_mem (by omega)
    have heval_x : (MvPolynomial.eval x H'.leadingCoeff) ^ e *
        (evalParam x P).eval ((sortedRoots G₂ x)[j]'hj) =
        (evalParam x (pseudoRem P H')).eval ((sortedRoots G₂ x)[j]'hj) := by
      have hev := congrArg (fun q => (evalParam x q).eval ((sortedRoots G₂ x)[j]'hj)) hspec
      simp only [evalParam, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, map_pow,
        Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_C] at hev
      change (MvPolynomial.eval x H'.leadingCoeff) ^ e *
          (evalParam x P).eval ((sortedRoots G₂ x)[j]'hj) =
          (evalParam x Q).eval ((sortedRoots G₂ x)[j]'hj) *
          (evalParam x H').eval ((sortedRoots G₂ x)[j]'hj) +
          (evalParam x (pseudoRem P H')).eval ((sortedRoots G₂ x)[j]'hj) at hev
      rw [hH'_x, hHx_root, mul_zero, zero_add] at hev
      exact hev
    have heval_y : (MvPolynomial.eval y H'.leadingCoeff) ^ e *
        (evalParam y P).eval ((sortedRoots G₂ y)[j]'(by omega)) =
        (evalParam y (pseudoRem P H')).eval ((sortedRoots G₂ y)[j]'(by omega)) := by
      have hev := congrArg (fun q => (evalParam y q).eval ((sortedRoots G₂ y)[j]'(by omega))) hspec
      simp only [evalParam, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, map_pow,
        Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_C] at hev
      change (MvPolynomial.eval y H'.leadingCoeff) ^ e *
          (evalParam y P).eval ((sortedRoots G₂ y)[j]'(by omega)) =
          (evalParam y Q).eval ((sortedRoots G₂ y)[j]'(by omega)) *
          (evalParam y H').eval ((sortedRoots G₂ y)[j]'(by omega)) +
          (evalParam y (pseudoRem P H')).eval ((sortedRoots G₂ y)[j]'(by omega)) at hev
      rw [hH'_y, hHy_root, mul_zero, zero_add] at hev
      exact hev
    refine signOf_eq_of_mul_eq (pow_ne_zero e hax_ne) (signOf_pow_eq hax_sign e) ?_
    rw [heval_x, heval_y]
    exact hG₂_root_sign j hj (pseudoRem P H') hR_mem
  -- Step 4: Active polynomial properties on every open cell `j` of `G₂`.
  have hActive_deg_lc : ∀ P ∈ F, IsActive P →
      (evalParam x P).natDegree = D + 1 ∧ (evalParam y P).natDegree = D + 1 ∧
      evalParam x P ≠ 0 ∧ evalParam y P ≠ 0 ∧
      (evalParam x P).leadingCoeff = MvPolynomial.eval x (P.coeff (D + 1)) ∧
      (evalParam y P).leadingCoeff = MvPolynomial.eval y (P.coeff (D + 1)) := by
    intro P hP hact
    have hy_ne : MvPolynomial.eval y (P.coeff (D + 1)) ≠ 0 := (hActive_iff P hP).mp hact
    have hdx : (evalParam x P).natDegree = D + 1 := by
      apply le_antisymm (le_trans Polynomial.natDegree_map_le (hFdeg P hP))
      exact Polynomial.le_natDegree_of_ne_zero (by
        change (evalParam x P).coeff (D + 1) ≠ 0
        rwa [evalParam_coeff])
    have hdy : (evalParam y P).natDegree = D + 1 := by
      apply le_antisymm (le_trans Polynomial.natDegree_map_le (hFdeg P hP))
      exact Polynomial.le_natDegree_of_ne_zero (by
        change (evalParam y P).coeff (D + 1) ≠ 0
        rwa [evalParam_coeff])
    refine ⟨hdx, hdy, ?_, ?_, ?_, ?_⟩
    · intro h0; exact hact (by rw [← evalParam_coeff, h0, coeff_zero])
    · intro h0; exact hy_ne (by rw [← evalParam_coeff, h0, coeff_zero])
    · rw [Polynomial.leadingCoeff, hdx, evalParam_coeff]
    · rw [Polynomial.leadingCoeff, hdy, evalParam_coeff]
  have hActive_deriv_ne : ∀ P ∈ F, IsActive P →
      evalParam x (Polynomial.derivative P) ≠ 0 ∧ evalParam y (Polynomial.derivative P) ≠ 0 := by
    intro P hP hact
    obtain ⟨hdx, hdy, _, _, _, _⟩ := hActive_deg_lc P hP hact
    have hderiv_map : ∀ z : Fin n → ℝ,
        evalParam z (Polynomial.derivative P) = Polynomial.derivative (evalParam z P) := fun z => by
      simp [evalParam, Polynomial.derivative_map]
    rw [hderiv_map x, hderiv_map y]
    constructor <;> intro h0
    · have hc := congrArg (fun q : Polynomial ℝ => q.coeff D) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, evalParam_coeff] at hc
      have hpos : ((D : ℝ) + 1) ≠ 0 := by positivity
      exact hact (by
        have : MvPolynomial.eval x (P.coeff (D + 1)) * ((D : ℝ) + 1) = 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using hc
        exact (mul_eq_zero.mp this).resolve_right hpos)
    · have hc := congrArg (fun q : Polynomial ℝ => q.coeff D) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, evalParam_coeff] at hc
      have hpos : ((D : ℝ) + 1) ≠ 0 := by positivity
      exact ((hActive_iff P hP).mp hact) (by
        have : MvPolynomial.eval y (P.coeff (D + 1)) * ((D : ℝ) + 1) = 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using hc
        exact (mul_eq_zero.mp this).resolve_right hpos)
  have hActive_lr : ∀ P ∈ F, IsActive P → ∀ j : Fin ((sortedRoots G₂ x).length + 1),
      leftSign (evalParam x P) (sortedRoots G₂ x) j =
        leftSign (evalParam y P) (sortedRoots G₂ y) ⟨j.1, by omega⟩ ∧
      rightSign (evalParam x P) (sortedRoots G₂ x) j =
        rightSign (evalParam y P) (sortedRoots G₂ y) ⟨j.1, by omega⟩ := by
    intro P hP hact j
    obtain ⟨hdx, hdy, _, _, hlcx, hlcy⟩ := hActive_deg_lc P hP hact
    have hlc_sign : signOf (evalParam x P).leadingCoeff = signOf (evalParam y P).leadingCoeff := by
      rw [hlcx, hlcy]
      exact hCoeff P (Finset.mem_union_left _ hP) (D + 1) le_rfl
    constructor
    · unfold leftSign
      by_cases h1 : 0 < j.1
      · simp only [h1, ↓reduceDIte]
        exact hF_G₂_root_sign (j.1 - 1) (by omega) P hP
      · simp only [h1, ↓reduceDIte]
        rw [hdx, hdy]
        exact signOf_mul_eq rfl hlc_sign
    · unfold rightSign
      by_cases h1 : j.1 < (sortedRoots G₂ x).length
      · have h2 : j.1 < (sortedRoots G₂ y).length := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact hF_G₂_root_sign j.1 h1 P hP
      · have h2 : ¬ j.1 < (sortedRoots G₂ y).length := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact hlc_sign
  -- Derivative sign of active `P` is constant and nonzero (`pos` or `neg`) on `openCell G₂ j`
  -- and matches between `x` and `y`.
  have hActive_deriv_sign : ∀ P ∈ F, IsActive P → ∀ j : Fin ((sortedRoots G₂ x).length + 1),
      (∀ t ∈ openCell (sortedRoots G₂ x) j, 0 < (Polynomial.derivative (evalParam x P)).eval t) ∧
      (∀ t ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩,
        0 < (Polynomial.derivative (evalParam y P)).eval t) ∨
      (∀ t ∈ openCell (sortedRoots G₂ x) j, (Polynomial.derivative (evalParam x P)).eval t < 0) ∧
      (∀ t ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩,
        (Polynomial.derivative (evalParam y P)).eval t < 0) := by
    intro P hP hact j
    have hder_mem : Polynomial.derivative P ∈ G₂ := hF_deriv P hP
    obtain ⟨hdne_x, hdne_y⟩ := hActive_deriv_ne P hP hact
    have hder_eq : ∀ z : Fin n → ℝ,
        Polynomial.derivative (evalParam z P) = evalParam z (Polynomial.derivative P) := fun z => by
      simp [evalParam, Polynomial.derivative_map]
    let tx₀ := (samplePts (sortedRoots G₂ x))[2 * j.1]'(by rw [samplePts_length]; omega)
    have htx₀ : tx₀ ∈ openCell (sortedRoots G₂ x) j :=
      samplePts_even_mem_openCell (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x) j
    have hne0 : (evalParam x (Polynomial.derivative P)).eval tx₀ ≠ 0 := by
      intro h0
      have hroot : tx₀ ∈ sortedRoots G₂ x :=
        (mem_sortedRoots_iff G₂ x tx₀).mpr ((mem_paramRootSet_iff G₂ x tx₀).mpr
          ⟨Polynomial.derivative P, hder_mem, hdne_x, h0⟩)
      exact openCell_no_root (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x) j htx₀ htx₀
        tx₀ hroot (by simp)
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · right
      constructor
      · intro t ht
        rw [hder_eq x]
        have h1 := congrFun (signVec_eq_of_no_root_Icc G₂ x
          (openCell_no_root (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x) j ht htx₀))
          ⟨Polynomial.derivative P, hder_mem⟩
        exact signOf_eq_lt.mp (h1.trans (signOf_eq_lt.mpr hneg))
      · intro t ht
        rw [hder_eq y]
        have h1 := hG₂_cell_sign j (Polynomial.derivative P) hder_mem tx₀ t htx₀ ht
        exact signOf_eq_lt.mp (h1.symm.trans (signOf_eq_lt.mpr hneg))
    · left
      constructor
      · intro t ht
        rw [hder_eq x]
        have h1 := congrFun (signVec_eq_of_no_root_Icc G₂ x
          (openCell_no_root (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x) j ht htx₀))
          ⟨Polynomial.derivative P, hder_mem⟩
        exact signOf_eq_gt.mp (h1.trans (signOf_eq_gt.mpr hpos))
      · intro t ht
        rw [hder_eq y]
        have h1 := hG₂_cell_sign j (Polynomial.derivative P) hder_mem tx₀ t htx₀ ht
        exact signOf_eq_gt.mp (h1.symm.trans (signOf_eq_gt.mpr hpos))
  -- Active root existence & uniqueness equivalence on `openCell G₂ j`, and no-root sign equality.
  have hActive_cell : ∀ P ∈ F, IsActive P → ∀ j : Fin ((sortedRoots G₂ x).length + 1),
      ((∃ t ∈ openCell (sortedRoots G₂ x) j, (evalParam x P).eval t = 0) ↔
       (∃ t ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩, (evalParam y P).eval t = 0)) ∧
      (∀ t₁ ∈ openCell (sortedRoots G₂ x) j, ∀ t₂ ∈ openCell (sortedRoots G₂ x) j,
        (evalParam x P).eval t₁ = 0 → (evalParam x P).eval t₂ = 0 → t₁ = t₂) ∧
      (∀ t₁ ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩,
        ∀ t₂ ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩,
        (evalParam y P).eval t₁ = 0 → (evalParam y P).eval t₂ = 0 → t₁ = t₂) ∧
      ((∀ t ∈ openCell (sortedRoots G₂ x) j, (evalParam x P).eval t ≠ 0) →
        ∀ tx ∈ openCell (sortedRoots G₂ x) j,
        ∀ ty ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩,
        signOf ((evalParam x P).eval tx) = signOf ((evalParam y P).eval ty)) := by
    intro P hP hact j
    obtain ⟨_, _, hne_x, hne_y, _, _⟩ := hActive_deg_lc P hP hact
    obtain ⟨hl, hr⟩ := hActive_lr P hP hact j
    rcases hActive_deriv_sign P hP hact j with ⟨hpx, hpy⟩ | ⟨hnx, hny⟩
    · obtain ⟨hmx, hexx, hcx⟩ :=
        poly_openCell_of_deriv_pos (evalParam x P) hne_x (sortedRoots G₂ x)
          (sortedRoots_pairwise G₂ x) j hpx
      obtain ⟨hmy, hexy, hcy⟩ :=
        poly_openCell_of_deriv_pos (evalParam y P) hne_y (sortedRoots G₂ y)
          (sortedRoots_pairwise G₂ y) ⟨j.1, by omega⟩ hpy
      refine ⟨by rw [hexx, hexy, hl, hr], ?_, ?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂ h1 h2
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · linarith [hmx t₁ ht₁ t₂ ht₂ hlt]
        · rfl
        · linarith [hmx t₂ ht₂ t₁ ht₁ hgt]
      · intro t₁ ht₁ t₂ ht₂ h1 h2
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · linarith [hmy t₁ ht₁ t₂ ht₂ hlt]
        · rfl
        · linarith [hmy t₂ ht₂ t₁ ht₁ hgt]
      · intro hno tx htx ty hty
        have hiff : (∃ t ∈ openCell (sortedRoots G₂ x) j, (evalParam x P).eval t = 0) ↔
            (∃ t ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩, (evalParam y P).eval t = 0) := by
          rw [hexx, hexy, hl, hr]
        have hnoy : ∀ t ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩,
          (evalParam y P).eval t ≠ 0 := by
          intro t ht h0
          obtain ⟨u, hu, hu0⟩ := hiff.mpr ⟨t, ht, h0⟩
          exact hno u hu hu0
        rw [hcx hno tx htx, hcy hnoy ty hty, hl]
    · obtain ⟨hmx, hexx, hcx⟩ :=
        poly_openCell_of_deriv_neg (evalParam x P) hne_x (sortedRoots G₂ x)
          (sortedRoots_pairwise G₂ x) j hnx
      obtain ⟨hmy, hexy, hcy⟩ :=
        poly_openCell_of_deriv_neg (evalParam y P) hne_y (sortedRoots G₂ y)
          (sortedRoots_pairwise G₂ y) ⟨j.1, by omega⟩ hny
      refine ⟨by rw [hexx, hexy, hl, hr], ?_, ?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂ h1 h2
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · linarith [hmx t₁ ht₁ t₂ ht₂ hlt]
        · rfl
        · linarith [hmx t₂ ht₂ t₁ ht₁ hgt]
      · intro t₁ ht₁ t₂ ht₂ h1 h2
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · linarith [hmy t₁ ht₁ t₂ ht₂ hlt]
        · rfl
        · linarith [hmy t₂ ht₂ t₁ ht₁ hgt]
      · intro hno tx htx ty hty
        have hiff : (∃ t ∈ openCell (sortedRoots G₂ x) j, (evalParam x P).eval t = 0) ↔
            (∃ t ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩, (evalParam y P).eval t = 0) := by
          rw [hexx, hexy, hl, hr]
        have hnoy : ∀ t ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩,
          (evalParam y P).eval t ≠ 0 := by
          intro t ht h0
          obtain ⟨u, hu, hu0⟩ := hiff.mpr ⟨t, ht, h0⟩
          exact hno u hu hu0
        rw [hcx hno tx htx, hcy hnoy ty hty, hl]
  -- Cross-sign between two active polynomials `P, Q ∈ F` at a root of `P` inside `openCell G₂ j`
  -- via the `S`-polynomial `C (Q.coeff (D+1)) * P - C (P.coeff (D+1)) * Q ∈ G₂`!
  have hActive_cross_sign : ∀ P ∈ F, IsActive P → ∀ Q ∈ F, IsActive Q →
      ∀ (j : Fin ((sortedRoots G₂ x).length + 1)) (rx ry : ℝ),
        rx ∈ openCell (sortedRoots G₂ x) j →
        ry ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩ →
        (evalParam x P).eval rx = 0 →
        (evalParam y P).eval ry = 0 →
        signOf ((evalParam x Q).eval rx) = signOf ((evalParam y Q).eval ry) := by
    intro P hP hactP Q hQ _ j rx ry hrx hry hPx hPy
    set S := C (Q.coeff (D + 1)) * P - C (P.coeff (D + 1)) * Q
    have hS_mem : S ∈ G₂ := hF_spoly P hP Q hQ
    have hSx : (evalParam x S).eval rx =
        (-(MvPolynomial.eval x (P.coeff (D + 1)))) * (evalParam x Q).eval rx := by
      unfold evalParam at hPx ⊢
      simp only [S, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hPx]
      ring
    have hSy : (evalParam y S).eval ry =
        (-(MvPolynomial.eval y (P.coeff (D + 1)))) * (evalParam y Q).eval ry := by
      unfold evalParam at hPy ⊢
      simp only [S, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hPy]
      ring
    have hax_ne : -(MvPolynomial.eval x (P.coeff (D + 1))) ≠ 0 := neg_ne_zero.mpr hactP
    have hsign_a : signOf (-(MvPolynomial.eval x (P.coeff (D + 1)))) =
        signOf (-(MvPolynomial.eval y (P.coeff (D + 1)))) :=
      signOf_neg_eq (hCoeff P (Finset.mem_union_left _ hP) (D + 1) le_rfl)
    refine signOf_eq_of_mul_eq hax_ne hsign_a ?_
    rw [← hSx, ← hSy]
    exact hG₂_cell_sign j S hS_mem rx ry hrx hry
  -- Order equivalence between roots of active `P, Q ∈ F` inside the same `openCell G₂ j`.
  have hActive_root_ord : ∀ P ∈ F, IsActive P → ∀ Q ∈ F, IsActive Q →
      ∀ (j : Fin ((sortedRoots G₂ x).length + 1)) (rxP ryP rxQ ryQ : ℝ),
        rxP ∈ openCell (sortedRoots G₂ x) j → ryP ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩ →
        rxQ ∈ openCell (sortedRoots G₂ x) j → ryQ ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩ →
        (evalParam x P).eval rxP = 0 → (evalParam y P).eval ryP = 0 →
        (evalParam x Q).eval rxQ = 0 → (evalParam y Q).eval ryQ = 0 →
        (rxP < rxQ ↔ ryP < ryQ) ∧ (rxP = rxQ ↔ ryP = ryQ) := by
    intro P hP hactP Q hQ hactQ j rxP ryP rxQ ryQ hrxP hryP hrxQ hryQ hPx hPy hQx hQy
    have hcs := hActive_cross_sign P hP hactP Q hQ hactQ j rxP ryP hrxP hryP hPx hPy
    obtain ⟨_, _, hneQx, hneQy, _, _⟩ := hActive_deg_lc Q hQ hactQ
    have heq_iff : rxP = rxQ ↔ ryP = ryQ := by
      have huniq := hActive_cell Q hQ hactQ j
      constructor
      · rintro rfl
        have hQryP : (evalParam y Q).eval ryP = 0 :=
          signOf_eq_eq.mp (hcs.symm.trans (signOf_eq_eq.mpr hQx))
        exact huniq.2.2.1 ryP hryP ryQ hryQ hQryP hQy
      · rintro rfl
        have hQrxP : (evalParam x Q).eval rxP = 0 :=
          signOf_eq_eq.mp (hcs.trans (signOf_eq_eq.mpr hQy))
        exact huniq.2.1 rxP hrxP rxQ hrxQ hQrxP hQx
    refine ⟨?_, heq_iff⟩
    rcases hActive_deriv_sign Q hQ hactQ j with ⟨hpx, hpy⟩ | ⟨hnx, hny⟩
    · have hmx := (poly_openCell_of_deriv_pos (evalParam x Q) hneQx (sortedRoots G₂ x)
        (sortedRoots_pairwise G₂ x) j hpx).1
      have hmy := (poly_openCell_of_deriv_pos (evalParam y Q) hneQy (sortedRoots G₂ y)
        (sortedRoots_pairwise G₂ y) ⟨j.1, by omega⟩ hpy).1
      have hlt_x : rxP < rxQ ↔ (evalParam x Q).eval rxP < 0 := by
        constructor
        · intro hlt; linarith [hmx rxP hrxP rxQ hrxQ hlt]
        · intro hneg
          rcases lt_trichotomy rxP rxQ with hlt | rfl | hgt
          · exact hlt
          · linarith
          · linarith [hmx rxQ hrxQ rxP hrxP hgt]
      have hlt_y : ryP < ryQ ↔ (evalParam y Q).eval ryP < 0 := by
        constructor
        · intro hlt; linarith [hmy ryP hryP ryQ hryQ hlt]
        · intro hneg
          rcases lt_trichotomy ryP ryQ with hlt | rfl | hgt
          · exact hlt
          · linarith
          · linarith [hmy ryQ hryQ ryP hryP hgt]
      rw [hlt_x, hlt_y, ← signOf_eq_lt, ← signOf_eq_lt, hcs]
    · have hmx := (poly_openCell_of_deriv_neg (evalParam x Q) hneQx (sortedRoots G₂ x)
        (sortedRoots_pairwise G₂ x) j hnx).1
      have hmy := (poly_openCell_of_deriv_neg (evalParam y Q) hneQy (sortedRoots G₂ y)
        (sortedRoots_pairwise G₂ y) ⟨j.1, by omega⟩ hny).1
      have hlt_x : rxP < rxQ ↔ 0 < (evalParam x Q).eval rxP := by
        constructor
        · intro hlt; linarith [hmx rxP hrxP rxQ hrxQ hlt]
        · intro hpos
          rcases lt_trichotomy rxP rxQ with hlt | rfl | hgt
          · exact hlt
          · linarith
          · linarith [hmx rxQ hrxQ rxP hrxP hgt]
      have hlt_y : ryP < ryQ ↔ 0 < (evalParam y Q).eval ryP := by
        constructor
        · intro hlt; linarith [hmy ryP hryP ryQ hryQ hlt]
        · intro hpos
          rcases lt_trichotomy ryP ryQ with hlt | rfl | hgt
          · exact hlt
          · linarith
          · linarith [hmy ryQ hryQ ryP hryP hgt]
      rw [hlt_x, hlt_y, ← signOf_eq_gt, ← signOf_eq_gt, hcs]
  -- Step 5: Prove `signTable (F ∪ G₂) x = signTable (F ∪ G₂) y` via `signTable_eq_of_root_bij`,
  -- then restrict to `F ⊆ F ∪ G₂` via `signTable_eq_of_subset`!
  suffices hFG₂ : signTable (F ∪ G₂) x = signTable (F ∪ G₂) y from
    signTable_eq_of_subset Finset.subset_union_left hFG₂
  -- Helper: any root `r ∈ sortedRoots (F ∪ G₂) x` not in `sortedRoots G₂ x` lies in some
  -- `openCell (sortedRoots G₂ x) j` and is a root of some active `P ∈ F`.
  have hNonG₂_root_x : ∀ r ∈ sortedRoots (F ∪ G₂) x, r ∉ sortedRoots G₂ x →
      ∃ (j : Fin ((sortedRoots G₂ x).length + 1)) (P : Polynomial (MvPolynomial (Fin n) ℝ)),
        P ∈ F ∧ IsActive P ∧ r ∈ openCell (sortedRoots G₂ x) j ∧ (evalParam x P).eval r = 0 := by
    intro r hr hnot
    obtain ⟨j, hj⟩ := (mem_openCell_or_mem_roots (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x)
      r).resolve_left hnot
    obtain ⟨P, hP, hne, hev⟩ :=
      (mem_paramRootSet_iff (F ∪ G₂) x r).mp ((mem_sortedRoots_iff (F ∪ G₂) x r).mp hr)
    rcases Finset.mem_union.mp hP with hPF | hPG₂
    · by_cases hact : IsActive P
      · exact ⟨j, P, hPF, hact, hj, hev⟩
      · obtain ⟨Q, hQ, hxQ, _⟩ := hPassive_in_G₂ P hPF hact
        exact absurd ((mem_sortedRoots_iff G₂ x r).mpr ((mem_paramRootSet_iff G₂ x r).mpr
          ⟨Q, hQ, hxQ ▸ hne, hxQ ▸ hev⟩)) hnot
    · exact absurd ((mem_sortedRoots_iff G₂ x r).mpr ((mem_paramRootSet_iff G₂ x r).mpr
        ⟨P, hPG₂, hne, hev⟩)) hnot
  have hNonG₂_root_y : ∀ s ∈ sortedRoots (F ∪ G₂) y, s ∉ sortedRoots G₂ y →
      ∃ (j : Fin ((sortedRoots G₂ x).length + 1)) (P : Polynomial (MvPolynomial (Fin n) ℝ)),
        P ∈ F ∧ IsActive P ∧ s ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩ ∧
        (evalParam y P).eval s = 0 := by
    intro s hs hnot
    obtain ⟨j', hj'⟩ := (mem_openCell_or_mem_roots (sortedRoots G₂ y) (sortedRoots_pairwise G₂ y)
      s).resolve_left hnot
    let j : Fin ((sortedRoots G₂ x).length + 1) := ⟨j'.1, by omega⟩
    have hj : s ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩ := hj'
    obtain ⟨P, hP, hne, hev⟩ :=
      (mem_paramRootSet_iff (F ∪ G₂) y s).mp ((mem_sortedRoots_iff (F ∪ G₂) y s).mp hs)
    rcases Finset.mem_union.mp hP with hPF | hPG₂
    · by_cases hact : IsActive P
      · exact ⟨j, P, hPF, hact, hj, hev⟩
      · obtain ⟨Q, hQ, _, hyQ⟩ := hPassive_in_G₂ P hPF hact
        exact absurd ((mem_sortedRoots_iff G₂ y s).mpr ((mem_paramRootSet_iff G₂ y s).mpr
          ⟨Q, hQ, hyQ ▸ hne, hyQ ▸ hev⟩)) hnot
    · exact absurd ((mem_sortedRoots_iff G₂ y s).mpr ((mem_paramRootSet_iff G₂ y s).mpr
        ⟨P, hPG₂, hne, hev⟩)) hnot
  -- Define the bijection `φ : ℝ → ℝ` on `sortedRoots (F ∪ G₂) x → sortedRoots (F ∪ G₂) y`.
  let φ : ℝ → ℝ := fun r =>
    if hG : r ∈ sortedRoots G₂ x then ψ₃ r
    else if h : r ∈ sortedRoots (F ∪ G₂) x then
      let hEx := hNonG₂_root_x r h hG
      let j := Classical.choose hEx
      let P := Classical.choose (Classical.choose_spec hEx)
      let hSpec := Classical.choose_spec (Classical.choose_spec hEx)
      Classical.choose ((hActive_cell P hSpec.1 hSpec.2.1 j).1.mp ⟨r, hSpec.2.2.1, hSpec.2.2.2⟩)
    else 0
  have hφ_of_G₂ : ∀ r ∈ sortedRoots G₂ x, φ r = ψ₃ r := fun r hr => by simp [φ, hr]
  have hφ_of_active : ∀ (r : ℝ) (j : Fin ((sortedRoots G₂ x).length + 1))
      (P : Polynomial (MvPolynomial (Fin n) ℝ)),
      P ∈ F → IsActive P → r ∈ openCell (sortedRoots G₂ x) j → (evalParam x P).eval r = 0 →
      φ r ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩ ∧ (evalParam y P).eval (φ r) = 0 := by
    intro r j P hP hact hrj hPr
    have hnotG₂ : r ∉ sortedRoots G₂ x := fun hmem =>
      openCell_no_root (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x) j hrj hrj r hmem (by simp)
    have hmemFG₂ : r ∈ sortedRoots (F ∪ G₂) x :=
      (mem_sortedRoots_iff (F ∪ G₂) x r).mpr ((mem_paramRootSet_iff (F ∪ G₂) x r).mpr
        ⟨P, Finset.mem_union_left _ hP, (hActive_deg_lc P hP hact).2.2.1, hPr⟩)
    have hφeq : φ r =
        let hEx := hNonG₂_root_x r hmemFG₂ hnotG₂
        let j' := Classical.choose hEx
        let P' := Classical.choose (Classical.choose_spec hEx)
        let hSpec := Classical.choose_spec (Classical.choose_spec hEx)
        Classical.choose ((hActive_cell P' hSpec.1 hSpec.2.1 j').1.mp ⟨r, hSpec.2.2.1,
          hSpec.2.2.2⟩) := by
      simp only [φ, hnotG₂, ↓reduceDIte, hmemFG₂]
    set hEx := hNonG₂_root_x r hmemFG₂ hnotG₂
    set j' := Classical.choose hEx
    set P' := Classical.choose (Classical.choose_spec hEx)
    have hSpec := Classical.choose_spec (Classical.choose_spec hEx)
    have hjeq : j' = j := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hr1 := hSpec.2.2.1.2 (by omega : j'.1 < (sortedRoots G₂ x).length)
        have hr2 := hrj.1 (by omega : 0 < j.1)
        have hle : (sortedRoots G₂ x)[j'.1]'(by omega) ≤
          (sortedRoots G₂ x)[j.1 - 1]'(by omega) := by
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hlt) with h1 | h2
          · exact le_of_lt ((pairwise_lt_getElem_iff (sortedRoots_pairwise G₂ x) _ _).mpr h1)
          · simp [h2]
        linarith
      · have hr1 := hrj.2 (by omega : j.1 < (sortedRoots G₂ x).length)
        have hr2 := hSpec.2.2.1.1 (by omega : 0 < j'.1)
        have hle : (sortedRoots G₂ x)[j.1]'(by omega) ≤
          (sortedRoots G₂ x)[j'.1 - 1]'(by omega) := by
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hgt) with h1 | h2
          · exact le_of_lt ((pairwise_lt_getElem_iff (sortedRoots_pairwise G₂ x) _ _).mpr h1)
          · simp [h2]
        linarith
    have hcy := Classical.choose_spec
      ((hActive_cell P' hSpec.1 hSpec.2.1 j').1.mp ⟨r, hSpec.2.2.1, hSpec.2.2.2⟩)
    rw [hφeq]
    have hmem_y : Classical.choose ((hActive_cell P' hSpec.1 hSpec.2.1 j').1.mp ⟨r, hSpec.2.2.1,
      hSpec.2.2.2⟩) ∈
        openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩ := by
      simpa [hjeq] using hcy.1
    have hcs := hActive_cross_sign P' hSpec.1 hSpec.2.1 P hP hact j r
      (Classical.choose ((hActive_cell P' hSpec.1 hSpec.2.1 j').1.mp ⟨r, hSpec.2.2.1, hSpec.2.2.2⟩))
      hrj hmem_y hSpec.2.2.2 hcy.2
    exact ⟨hmem_y, signOf_eq_eq.mp (hcs.symm.trans (signOf_eq_eq.mpr hPr))⟩
  -- Helper for comparing slots of two points relative to `sortedRoots G₂`.
  have hOpen_lt_root : ∀ (rs : List ℝ) (hs : rs.Pairwise (· < ·))
      (j : Fin (rs.length + 1)) (k : ℕ) (hk : k < rs.length) (t : ℝ),
      t ∈ openCell rs j → (j.1 ≤ k → t < rs[k]'hk) ∧ (k < j.1 → rs[k]'hk < t) := by
    intro rs hs j k hk t ht
    constructor
    · intro hle
      have h1 : t < rs[j.1]'(by omega) := ht.2 (by omega)
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact lt_trans h1 ((pairwise_lt_getElem_iff hs _ _).mpr hlt)
      · exact h1
    · intro hlt
      have h1 : rs[j.1 - 1]'(by omega) < t := ht.1 (by omega)
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hlt) with hlt' | heq
      · exact lt_trans ((pairwise_lt_getElem_iff hs _ _).mpr hlt') h1
      · subst heq; exact h1
  have hOpen_lt_open : ∀ (rs : List ℝ) (hs : rs.Pairwise (· < ·))
      (j₁ j₂ : Fin (rs.length + 1)) (t₁ t₂ : ℝ),
      t₁ ∈ openCell rs j₁ → t₂ ∈ openCell rs j₂ → j₁.1 < j₂.1 → t₁ < t₂ := by
    intro rs hs j₁ j₂ t₁ t₂ ht₁ ht₂ hlt
    have hk : j₁.1 < rs.length := by omega
    have h1 := (hOpen_lt_root rs hs j₁ j₁.1 hk t₁ ht₁).1 le_rfl
    have h2 := (hOpen_lt_root rs hs j₂ j₁.1 hk t₂ ht₂).2 hlt
    exact lt_trans h1 h2
  have hmem_FG₂ : ∀ r ∈ sortedRoots (F ∪ G₂) x, φ r ∈ sortedRoots (F ∪ G₂) y := by
    intro r hr
    by_cases hG : r ∈ sortedRoots G₂ x
    · rw [hφ_of_G₂ r hG]
      have hGy : ψ₃ r ∈ sortedRoots G₂ y := (hψ₃_G₂_iff r (hG₂_sub_G₃_roots x r hG)).mp hG
      rw [mem_sortedRoots_iff, mem_paramRootSet_iff] at hGy ⊢
      obtain ⟨H, hH, hne, hev⟩ := hGy
      exact ⟨H, Finset.mem_union_right _ hH, hne, hev⟩
    · obtain ⟨j, P, hP, hact, hrj, hPr⟩ := hNonG₂_root_x r hr hG
      obtain ⟨_, hPy⟩ := hφ_of_active r j P hP hact hrj hPr
      exact (mem_sortedRoots_iff (F ∪ G₂) y _).mpr ((mem_paramRootSet_iff (F ∪ G₂) y _).mpr
        ⟨P, Finset.mem_union_left _ hP, (hActive_deg_lc P hP hact).2.2.2.1, hPy⟩)
  have hsurj_FG₂ : ∀ s ∈ sortedRoots (F ∪ G₂) y, ∃ r ∈ sortedRoots (F ∪ G₂) x, φ r = s := by
    intro s hs
    by_cases hG : s ∈ sortedRoots G₂ y
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hG
      have hjx : j < (sortedRoots G₂ x).length := by omega
      refine ⟨(sortedRoots G₂ x)[j]'hjx, ?_, ?_⟩
      · have hmem := List.getElem_mem hjx
        rw [mem_sortedRoots_iff, mem_paramRootSet_iff] at hmem ⊢
        obtain ⟨H, hH, hne, hev⟩ := hmem
        exact ⟨H, Finset.mem_union_right _ hH, hne, hev⟩
      · rw [hφ_of_G₂ _ (List.getElem_mem hjx), hψ₃_G₂_idx j hjx]
    · obtain ⟨j, P, hP, hact, hsj, hPs⟩ := hNonG₂_root_y s hs hG
      obtain ⟨r, hrj, hPr⟩ := (hActive_cell P hP hact j).1.mpr ⟨s, hsj, hPs⟩
      obtain ⟨hφj, hPφ⟩ := hφ_of_active r j P hP hact hrj hPr
      refine ⟨r, (mem_sortedRoots_iff (F ∪ G₂) x r).mpr ((mem_paramRootSet_iff (F ∪ G₂) x r).mpr
        ⟨P, Finset.mem_union_left _ hP, (hActive_deg_lc P hP hact).2.2.1, hPr⟩), ?_⟩
      exact (hActive_cell P hP hact j).2.2.1 (φ r) hφj s hsj hPφ hPs
  have hmono_FG₂ : ∀ r₁ ∈ sortedRoots (F ∪ G₂) x, ∀ r₂ ∈ sortedRoots (F ∪ G₂) x,
      r₁ < r₂ → φ r₁ < φ r₂ := by
    intro r₁ hr₁ r₂ hr₂ hlt
    by_cases h1 : r₁ ∈ sortedRoots G₂ x <;> by_cases h2 : r₂ ∈ sortedRoots G₂ x
    · obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h1
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h2
      rw [hφ_of_G₂ _ (List.getElem_mem hi₁), hφ_of_G₂ _ (List.getElem_mem hi₂),
          hψ₃_G₂_idx i₁ hi₁, hψ₃_G₂_idx i₂ hi₂]
      have hilt := (pairwise_lt_getElem_iff (sortedRoots_pairwise G₂ x) hi₁ hi₂).mp hlt
      exact (pairwise_lt_getElem_iff (sortedRoots_pairwise G₂ y) (by omega) (by omega)).mpr hilt
    · obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h1
      obtain ⟨j₂, P₂, hP₂, hact₂, hr₂j, hP₂r⟩ := hNonG₂_root_x r₂ hr₂ h2
      obtain ⟨hφ₂j, _⟩ := hφ_of_active r₂ j₂ P₂ hP₂ hact₂ hr₂j hP₂r
      rw [hφ_of_G₂ _ (List.getElem_mem hi₁), hψ₃_G₂_idx i₁ hi₁]
      have hi1_lt : i₁ < j₂.1 := by
        by_contra hnot
        have hbad := (hOpen_lt_root (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x)
          j₂ i₁ hi₁ r₂ hr₂j).1 (not_lt.mp hnot)
        linarith
      exact (hOpen_lt_root (sortedRoots G₂ y) (sortedRoots_pairwise G₂ y)
        ⟨j₂.1, by omega⟩ i₁ (by omega) (φ r₂) hφ₂j).2 hi1_lt
    · obtain ⟨j₁, P₁, hP₁, hact₁, hr₁j, hP₁r⟩ := hNonG₂_root_x r₁ hr₁ h1
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h2
      obtain ⟨hφ₁j, _⟩ := hφ_of_active r₁ j₁ P₁ hP₁ hact₁ hr₁j hP₁r
      rw [hφ_of_G₂ _ (List.getElem_mem hi₂), hψ₃_G₂_idx i₂ hi₂]
      have hj1_le : j₁.1 ≤ i₂ := by
        by_contra hnot
        have hbad := (hOpen_lt_root (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x)
          j₁ i₂ hi₂ r₁ hr₁j).2 (not_le.mp hnot)
        linarith
      exact (hOpen_lt_root (sortedRoots G₂ y) (sortedRoots_pairwise G₂ y)
        ⟨j₁.1, by omega⟩ i₂ (by omega) (φ r₁) hφ₁j).1 hj1_le
    · obtain ⟨j₁, P₁, hP₁, hact₁, hr₁j, hP₁r⟩ := hNonG₂_root_x r₁ hr₁ h1
      obtain ⟨j₂, P₂, hP₂, hact₂, hr₂j, hP₂r⟩ := hNonG₂_root_x r₂ hr₂ h2
      obtain ⟨hφ₁j, hP₁φ⟩ := hφ_of_active r₁ j₁ P₁ hP₁ hact₁ hr₁j hP₁r
      obtain ⟨hφ₂j, hP₂φ⟩ := hφ_of_active r₂ j₂ P₂ hP₂ hact₂ hr₂j hP₂r
      rcases lt_trichotomy j₁.1 j₂.1 with hjlt | hjeq | hjgt
      · exact hOpen_lt_open (sortedRoots G₂ y) (sortedRoots_pairwise G₂ y)
          ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩ (φ r₁) (φ r₂) hφ₁j hφ₂j hjlt
      · have hjfin : j₁ = j₂ := Fin.ext hjeq
        subst hjfin
        exact (hActive_root_ord P₁ hP₁ hact₁ P₂ hP₂ hact₂ j₁ r₁ (φ r₁) r₂ (φ r₂)
          hr₁j hφ₁j hr₂j hφ₂j hP₁r hP₁φ hP₂r hP₂φ).1.mp hlt
      · have hbad := hOpen_lt_open (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x)
          j₂ j₁ r₂ r₁ hr₂j hr₁j hjgt
        linarith
  have hmap_FG₂ := pairwise_lt_eq_map_of_order_bij
    (sortedRoots_pairwise (F ∪ G₂) x) (sortedRoots_pairwise (F ∪ G₂) y) φ
    hmem_FG₂ hsurj_FG₂ hmono_FG₂
  have hlen_FG₂ : (sortedRoots (F ∪ G₂) x).length = (sortedRoots (F ∪ G₂) y).length := by
    rw [← hmap_FG₂, List.length_map]
  have hφ_FG₂_idx : ∀ (m : ℕ) (hm : m < (sortedRoots (F ∪ G₂) x).length),
      φ ((sortedRoots (F ∪ G₂) x)[m]'hm) = (sortedRoots (F ∪ G₂) y)[m]'(by omega) := by
    intro m hm
    have h1 : ((sortedRoots (F ∪ G₂) x).map φ)[m]'(by rw [List.length_map]; exact hm) =
        (sortedRoots (F ∪ G₂) y)[m]'(by omega) := by congr 1
    rwa [List.getElem_map] at h1
  refine signTable_eq_of_root_bij (F ∪ G₂) x y φ hmem_FG₂ hsurj_FG₂ hmono_FG₂ ?_ ?_
  · -- Sign agreement at every root `r ∈ sortedRoots (F ∪ G₂) x` and every `Q ∈ F ∪ G₂`.
    intro r hr Q hQ
    by_cases hG : r ∈ sortedRoots G₂ x
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hG
      rw [hφ_of_G₂ _ (List.getElem_mem hj), hψ₃_G₂_idx j hj]
      rcases Finset.mem_union.mp hQ with hQF | hQG₂
      · exact hF_G₂_root_sign j hj Q hQF
      · exact hG₂_root_sign j hj Q (hG₂sub hQG₂)
    · obtain ⟨j, P, hP, hactP, hrj, hPr⟩ := hNonG₂_root_x r hr hG
      obtain ⟨hφj, hPφ⟩ := hφ_of_active r j P hP hactP hrj hPr
      rcases Finset.mem_union.mp hQ with hQF | hQG₂
      · by_cases hactQ : IsActive Q
        · exact hActive_cross_sign P hP hactP Q hQF hactQ j r (φ r) hrj hφj hPr hPφ
        · obtain ⟨Q', hQ', hxQ, hyQ⟩ := hPassive_in_G₂ Q hQF hactQ
          rw [hxQ, hyQ]
          exact hG₂_cell_sign j Q' hQ' r (φ r) hrj hφj
      · exact hG₂_cell_sign j Q hQG₂ r (φ r) hrj hφj
  · -- Sign agreement on every open cell `k` of `F ∪ G₂`.
    intro k Q hQ tx ty htx hty
    -- Every open cell `k` of `F ∪ G₂` sits inside a unique open cell `j` of `G₂`,
    -- and the SAME index `j` contains `ty`!
    have htx_notG₂ : tx ∉ sortedRoots G₂ x := fun hmem => by
      have hmem' : tx ∈ sortedRoots (F ∪ G₂) x := by
        rw [mem_sortedRoots_iff, mem_paramRootSet_iff] at hmem ⊢
        obtain ⟨H, hH, hne, hev⟩ := hmem
        exact ⟨H, Finset.mem_union_right _ hH, hne, hev⟩
      exact openCell_no_root (sortedRoots (F ∪ G₂) x) (sortedRoots_pairwise (F ∪ G₂) x)
        k htx htx tx hmem' (by simp)
    obtain ⟨j, htx_j⟩ :=
      (mem_openCell_or_mem_roots (sortedRoots G₂ x) (sortedRoots_pairwise G₂ x) tx).resolve_left
        htx_notG₂
    have hty_j : ty ∈ openCell (sortedRoots G₂ y) ⟨j.1, by omega⟩ := by
      constructor
      · intro hjpos
        have hj1 : j.1 - 1 < (sortedRoots G₂ x).length := by omega
        have hmem_g : (sortedRoots G₂ x)[j.1 - 1]'hj1 ∈ sortedRoots (F ∪ G₂) x := by
          have hm := List.getElem_mem hj1
          rw [mem_sortedRoots_iff, mem_paramRootSet_iff] at hm ⊢
          obtain ⟨H, hH, hne, hev⟩ := hm
          exact ⟨H, Finset.mem_union_right _ hH, hne, hev⟩
        obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hmem_g
        have hmy : (sortedRoots G₂ y)[j.1 - 1]'(by omega) =
          (sortedRoots (F ∪ G₂) y)[m]'(by omega) := by
          rw [← hψ₃_G₂_idx (j.1 - 1) (by omega), ← hφ_of_G₂ _ (List.getElem_mem (by omega)),
              ← hmeq, hφ_FG₂_idx m hm]
        have hlt_x : (sortedRoots (F ∪ G₂) x)[m]'hm < tx := by rw [hmeq]; exact htx_j.1 hjpos
        have hm_lt_k : m < k.1 := by
          by_contra hnot
          have hbad := (hOpen_lt_root (sortedRoots (F ∪ G₂) x) (sortedRoots_pairwise (F ∪ G₂) x)
            k m hm tx htx).1 (not_lt.mp hnot)
          linarith
        rw [hmy]
        exact (hOpen_lt_root (sortedRoots (F ∪ G₂) y) (sortedRoots_pairwise (F ∪ G₂) y)
          ⟨k.1, by omega⟩ m (by omega) ty hty).2 hm_lt_k
      · intro hjlt
        dsimp only at hjlt
        have hjlt_x : j.1 < (sortedRoots G₂ x).length := by omega
        have hmem_g : (sortedRoots G₂ x)[j.1]'hjlt_x ∈ sortedRoots (F ∪ G₂) x := by
          have hm := List.getElem_mem hjlt_x
          rw [mem_sortedRoots_iff, mem_paramRootSet_iff] at hm ⊢
          obtain ⟨H, hH, hne, hev⟩ := hm
          exact ⟨H, Finset.mem_union_right _ hH, hne, hev⟩
        obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hmem_g
        have hmy : (sortedRoots G₂ y)[j.1]'hjlt = (sortedRoots (F ∪ G₂) y)[m]'(by omega) := by
          rw [← hψ₃_G₂_idx j.1 hjlt_x, ← hφ_of_G₂ _ (List.getElem_mem hjlt_x),
              ← hmeq, hφ_FG₂_idx m hm]
        have hlt_x : tx < (sortedRoots (F ∪ G₂) x)[m]'hm := by rw [hmeq]; exact htx_j.2 hjlt_x
        have hk_le_m : k.1 ≤ m := by
          by_contra hnot
          have hbad := (hOpen_lt_root (sortedRoots (F ∪ G₂) x) (sortedRoots_pairwise (F ∪ G₂) x)
            k m hm tx htx).2 (not_le.mp hnot)
          linarith
        rw [hmy]
        exact (hOpen_lt_root (sortedRoots (F ∪ G₂) y) (sortedRoots_pairwise (F ∪ G₂) y)
          ⟨k.1, by omega⟩ m (by omega) ty hty).1 hk_le_m
    rcases Finset.mem_union.mp hQ with hQF | hQG₂
    · by_cases hactQ : IsActive Q
      · by_cases hhas : ∃ t ∈ openCell (sortedRoots G₂ x) j, (evalParam x Q).eval t = 0
        · obtain ⟨rxQ, hrxQ_j, hQx0⟩ := hhas
          obtain ⟨hφQ_j, hQy0⟩ := hφ_of_active rxQ j Q hQF hactQ hrxQ_j hQx0
          have hmemQ : rxQ ∈ sortedRoots (F ∪ G₂) x :=
            (mem_sortedRoots_iff (F ∪ G₂) x rxQ).mpr ((mem_paramRootSet_iff (F ∪ G₂) x rxQ).mpr
              ⟨Q, Finset.mem_union_left _ hQF, (hActive_deg_lc Q hQF hactQ).2.2.1, hQx0⟩)
          obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hmemQ
          have hmy : φ rxQ = (sortedRoots (F ∪ G₂) y)[m]'(by omega) := by
            rw [← hmeq, hφ_FG₂_idx m hm]
          obtain ⟨_, _, hneQx, hneQy, _, _⟩ := hActive_deg_lc Q hQF hactQ
          by_cases hkm : k.1 ≤ m
          · have htx_lt : tx < rxQ := by
              rw [← hmeq]
              exact (hOpen_lt_root (sortedRoots (F ∪ G₂) x) (sortedRoots_pairwise (F ∪ G₂) x)
                k m hm tx htx).1 hkm
            have hty_lt : ty < φ rxQ := by
              rw [hmy]
              exact (hOpen_lt_root (sortedRoots (F ∪ G₂) y) (sortedRoots_pairwise (F ∪ G₂) y)
                ⟨k.1, by omega⟩ m (by omega) ty hty).1 hkm
            rcases hActive_deriv_sign Q hQF hactQ j with ⟨hpx, hpy⟩ | ⟨hnx, hny⟩
            · have h1 := (poly_openCell_of_deriv_pos (evalParam x Q) hneQx (sortedRoots G₂ x)
                (sortedRoots_pairwise G₂ x) j hpx).1 tx htx_j rxQ hrxQ_j htx_lt
              have h2 := (poly_openCell_of_deriv_pos (evalParam y Q) hneQy (sortedRoots G₂ y)
                (sortedRoots_pairwise G₂ y) ⟨j.1, by omega⟩ hpy).1 ty hty_j (φ rxQ) hφQ_j hty_lt
              rw [signOf_eq_lt.mpr (by linarith), signOf_eq_lt.mpr (by linarith)]
            · have h1 := (poly_openCell_of_deriv_neg (evalParam x Q) hneQx (sortedRoots G₂ x)
                (sortedRoots_pairwise G₂ x) j hnx).1 tx htx_j rxQ hrxQ_j htx_lt
              have h2 := (poly_openCell_of_deriv_neg (evalParam y Q) hneQy (sortedRoots G₂ y)
                (sortedRoots_pairwise G₂ y) ⟨j.1, by omega⟩ hny).1 ty hty_j (φ rxQ) hφQ_j hty_lt
              rw [signOf_eq_gt.mpr (by linarith), signOf_eq_gt.mpr (by linarith)]
          · have hmk : m < k.1 := not_le.mp hkm
            have htx_gt : rxQ < tx := by
              rw [← hmeq]
              exact (hOpen_lt_root (sortedRoots (F ∪ G₂) x) (sortedRoots_pairwise (F ∪ G₂) x)
                k m hm tx htx).2 hmk
            have hty_gt : φ rxQ < ty := by
              rw [hmy]
              exact (hOpen_lt_root (sortedRoots (F ∪ G₂) y) (sortedRoots_pairwise (F ∪ G₂) y)
                ⟨k.1, by omega⟩ m (by omega) ty hty).2 hmk
            rcases hActive_deriv_sign Q hQF hactQ j with ⟨hpx, hpy⟩ | ⟨hnx, hny⟩
            · have h1 := (poly_openCell_of_deriv_pos (evalParam x Q) hneQx (sortedRoots G₂ x)
                (sortedRoots_pairwise G₂ x) j hpx).1 rxQ hrxQ_j tx htx_j htx_gt
              have h2 := (poly_openCell_of_deriv_pos (evalParam y Q) hneQy (sortedRoots G₂ y)
                (sortedRoots_pairwise G₂ y) ⟨j.1, by omega⟩ hpy).1 (φ rxQ) hφQ_j ty hty_j hty_gt
              rw [signOf_eq_gt.mpr (by linarith), signOf_eq_gt.mpr (by linarith)]
            · have h1 := (poly_openCell_of_deriv_neg (evalParam x Q) hneQx (sortedRoots G₂ x)
                (sortedRoots_pairwise G₂ x) j hnx).1 rxQ hrxQ_j tx htx_j htx_gt
              have h2 := (poly_openCell_of_deriv_neg (evalParam y Q) hneQy (sortedRoots G₂ y)
                (sortedRoots_pairwise G₂ y) ⟨j.1, by omega⟩ hny).1 (φ rxQ) hφQ_j ty hty_j hty_gt
              rw [signOf_eq_lt.mpr (by linarith), signOf_eq_lt.mpr (by linarith)]
        · push Not at hhas
          exact (hActive_cell Q hQF hactQ j).2.2.2 hhas tx htx_j ty hty_j
      · obtain ⟨Q', hQ', hxQ, hyQ⟩ := hPassive_in_G₂ Q hQF hactQ
        rw [hxQ, hyQ]
        exact hG₂_cell_sign j Q' hQ' tx ty htx_j hty_j
    · exact hG₂_cell_sign j Q hQG₂ tx ty htx_j hty_j

/-- **Cohen--Hörmander Finite Semialgebraic Partition Theorem:**
For every finite polynomial family `F` over `MvPolynomial (Fin n) ℝ` of `X`-degree at most `D`,
there is a finite cover of `ℝ^n` by `IsSemialg` sets on each of which `signTable F` is constant. -/
theorem exists_semialg_partition_signTable {n : ℕ} : ∀ (D : ℕ)
    (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))),
    (∀ P ∈ F, P.natDegree ≤ D) →
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → Set (Fin n → ℝ)),
      (∀ i, IsSemialg (C i)) ∧
      (∀ x : Fin n → ℝ, ∃ i, x ∈ C i) ∧
      (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, signTable F x = signTable F y) := by
  classical
  intro D
  induction D with
  | zero =>
    intro F hFdeg
    refine ⟨F → Ordering, inferInstance,
      fun σ => ⋂ P : F, {x : Fin n → ℝ | signOf (MvPolynomial.eval x (P.1.coeff 0)) = σ P},
      ?_, ?_, ?_⟩
    · intro σ
      dsimp only
      have heq : (⋂ P : F, {x : Fin n → ℝ | signOf (MvPolynomial.eval x (P.1.coeff 0)) = σ P}) =
          ⋂ P ∈ (Finset.univ : Finset F),
            {x : Fin n → ℝ | signOf (MvPolynomial.eval x (P.1.coeff 0)) = σ P} := by
        ext x; simp
      rw [heq]
      exact isSemialg_biInter _ _ fun P _ => isSemialg_polySign _ _
    · intro x
      refine ⟨fun P => signOf (MvPolynomial.eval x (P.1.coeff 0)), ?_⟩
      simp
    · intro σ x hx y hy
      have hroot_empty : ∀ z : Fin n → ℝ, sortedRoots F z = [] := by
        intro z
        rw [List.eq_nil_iff_forall_not_mem]
        intro r hr
        obtain ⟨P, hP, hne, hev⟩ :=
          (mem_paramRootSet_iff F z r).mp ((mem_sortedRoots_iff F z r).mp hr)
        have hd0 : (evalParam z P).natDegree = 0 :=
          Nat.eq_zero_of_le_zero (le_trans Polynomial.natDegree_map_le (hFdeg P hP))
        have hC : evalParam z P = C ((evalParam z P).coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hd0
        rw [hC, Polynomial.eval_C] at hev
        exact hne (by rw [hC, hev, map_zero])
      unfold signTable
      rw [hroot_empty x, hroot_empty y]
      simp only [samplePts, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      funext ⟨P, hP⟩
      have hd0 : ∀ z, (evalParam z P).natDegree = 0 := fun z =>
        Nat.eq_zero_of_le_zero (le_trans Polynomial.natDegree_map_le (hFdeg P hP))
      have hval : ∀ z, (evalParam z P).eval 0 = MvPolynomial.eval z (P.coeff 0) := fun z => by
        rw [Polynomial.eq_C_of_natDegree_eq_zero (hd0 z), Polynomial.eval_C, evalParam_coeff]
      rw [hval x, hval y]
      have hx' := Set.mem_iInter.mp hx ⟨P, hP⟩
      have hy' := Set.mem_iInter.mp hy ⟨P, hP⟩
      exact hx'.trans hy'.symm
  | succ D ih =>
    intro F hFdeg
    let G₁ : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) :=
      (F.filter (fun P => P.natDegree ≤ D)) ∪
      (F.image (fun P => polyTrunc P (D + 1))) ∪
      (F.image Polynomial.derivative) ∪
      ((F ×ˢ F).image (fun PQ =>
        C (PQ.2.coeff (D + 1)) * PQ.1 - C (PQ.1.coeff (D + 1)) * PQ.2))
    have hG₁deg : ∀ H ∈ G₁, H.natDegree ≤ D := by
      intro H hH
      simp only [G₁, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product] at hH
      rcases hH with (((⟨_, hle⟩ | ⟨P, _, rfl⟩) | ⟨P, hP, rfl⟩) | ⟨⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩)
      · exact hle
      · simpa using natDegree_polyTrunc_le P (D + 1)
      · exact le_trans (Polynomial.natDegree_derivative_le P) (Nat.sub_le_of_le_add (hFdeg P hP))
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
        · ring
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hFdeg P hP) hgt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hFdeg Q hQ) hgt)]
          ring
    let G₂ : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) :=
      G₁.biUnion (fun H => (Finset.range (D + 2)).image (fun k => polyTrunc H k))
    have hG₁_sub_G₂ : G₁ ⊆ G₂ := by
      intro H hH
      refine Finset.mem_biUnion.mpr ⟨H, hH, Finset.mem_image.mpr ⟨D + 1, ?_, ?_⟩⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact polyTrunc_eq_self_of_natDegree_lt H (by have := hG₁deg H hH; omega)
    have hG₂deg : ∀ H ∈ G₂, H.natDegree ≤ D := by
      intro H hH
      obtain ⟨H₀, hH₀, hmem⟩ := Finset.mem_biUnion.mp hH
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      rw [coeff_polyTrunc]
      split_ifs
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG₁deg H₀ hH₀) hm)
      · rfl
    have hG₂_trunc : ∀ H ∈ G₂, ∀ k ≤ D + 1, polyTrunc H k ∈ G₂ := by
      intro H hH k hk
      obtain ⟨H₀, hH₀, hmem⟩ := Finset.mem_biUnion.mp hH
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
      refine Finset.mem_biUnion.mpr ⟨H₀, hH₀, Finset.mem_image.mpr ⟨min j k, ?_, ?_⟩⟩
      · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · ext m
        simp only [coeff_polyTrunc, lt_min_iff]
        split_ifs <;> simp_all
    let G₃ : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) :=
      G₂ ∪ ((F ×ˢ (G₂.filter fun H => 1 ≤ H.natDegree)).image (fun PH => pseudoRem PH.1 PH.2))
    have hG₃deg : ∀ H ∈ G₃, H.natDegree ≤ D := by
      intro H hH
      rcases Finset.mem_union.mp hH with hG₂ | hrem
      · exact hG₂deg H hG₂
      · obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := Finset.mem_image.mp hrem
        have hQf := Finset.mem_filter.mp (Finset.mem_product.mp hPQ).2
        exact Nat.le_of_lt_succ (lt_of_lt_of_le (natDegree_pseudoRem_lt P Q hQf.2)
          (Nat.le_succ_of_le (hG₂deg Q hQf.1)))
    obtain ⟨ι₀, hfin₀, C₀, hC₀_sa, hC₀_cov, hC₀_tab⟩ := ih G₃ hG₃deg
    let K : Finset (MvPolynomial (Fin n) ℝ) :=
      (F ∪ G₃).biUnion (fun H => (Finset.range (D + 2)).image (fun k => H.coeff k))
    refine ⟨ι₀ × (K → Ordering), inferInstance,
      fun p => C₀ p.1 ∩ ⋂ q : K, {x : Fin n → ℝ | signOf (MvPolynomial.eval x q.1) = p.2 q},
      ?_, ?_, ?_⟩
    · intro ⟨i, σ⟩
      dsimp only
      refine IsSemialg.inter (hC₀_sa i) ?_
      have heq : (⋂ q : K, {x : Fin n → ℝ | signOf (MvPolynomial.eval x q.1) = σ q}) =
          ⋂ q ∈ (Finset.univ : Finset K), {x : Fin n → ℝ | signOf (MvPolynomial.eval x q.1) =
            σ q} := by
        ext x; simp
      rw [heq]
      exact isSemialg_biInter _ _ fun q _ => isSemialg_polySign _ _
    · intro x
      obtain ⟨i, hi⟩ := hC₀_cov x
      refine ⟨(i, fun q => signOf (MvPolynomial.eval x q.1)), hi, ?_⟩
      simp
    · intro ⟨i, σ⟩ x hx y hy
      refine signTable_eq_of_lower_closure D F G₂ G₃ hFdeg hG₂deg Finset.subset_union_left
        (fun P hP hle => hG₁_sub_G₂ (by simp [G₁, hP, hle]))
        (fun P hP => hG₁_sub_G₂ (by
          simp only [G₁, Finset.mem_union, Finset.mem_image]
          left; left; right; exact ⟨P, hP, rfl⟩))
        (fun P hP => hG₁_sub_G₂ (by
          simp only [G₁, Finset.mem_union, Finset.mem_image]
          left; right; exact ⟨P, hP, rfl⟩))
        (fun P hP Q hQ => hG₁_sub_G₂ (by
          simp only [G₁, Finset.mem_union, Finset.mem_image, Finset.mem_product]
          right; exact ⟨(P, Q), ⟨hP, hQ⟩, rfl⟩))
        hG₂_trunc
        (fun P hP H hH hHd => Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(P, H), Finset.mem_product.mpr ⟨hP, Finset.mem_filter.mpr ⟨hH,
            hHd⟩⟩, rfl⟩))
        (hC₀_tab i x hx.1 y hy.1) ?_
      intro H hH k hk
      have hq : H.coeff k ∈ K :=
        Finset.mem_biUnion.mpr ⟨H, hH, Finset.mem_image.mpr ⟨k,
          Finset.mem_range.mpr (by omega), rfl⟩⟩
      have hx' := Set.mem_iInter.mp hx.2 ⟨H.coeff k, hq⟩
      have hy' := Set.mem_iInter.mp hy.2 ⟨H.coeff k, hq⟩
      exact hx'.trans hy'.symm

/-- Bridge between `MvPolynomial.eval (Fin.cons t x)` and `evalParam x (finSuccEquiv ℝ n p)`. -/
lemma eval_evalParam_finSuccEquiv {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (t : ℝ) (x : Fin n → ℝ) :
    (evalParam x (MvPolynomial.finSuccEquiv ℝ n p)).eval t =
      MvPolynomial.eval (Fin.cons t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := by
      simpa using (MvPolynomial.finSuccEquiv ℝ n).commutes a
    rw [hC]
    simp [evalParam]
  | add p q ihp ihq =>
    simp only [map_add, evalParam, Polynomial.map_add, Polynomial.eval_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, evalParam, Polynomial.map_mul, Polynomial.eval_mul] at ih ⊢
    rw [ih]
    cases i using Fin.cases with
    | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
    | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]

/-- Every `IsSemialg` set is defined by membership of a finite polynomial sign-vector in a finite
set of sign patterns. -/
lemma isSemialg_eq_signSet {m : ℕ} {A : Set (Fin m → ℝ)} (hA : IsSemialg A) :
    ∃ (S : Finset (MvPolynomial (Fin m) ℝ)) (T : Finset (S → Ordering)),
      A = {z : Fin m → ℝ | (fun p : S => signOf (MvPolynomial.eval z p.1)) ∈ T} := by
  classical
  induction hA with
  | polyPos p =>
    refine ⟨{p}, {fun _ => Ordering.gt}, ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, funext_iff, Subtype.forall,
      Finset.mem_singleton, forall_eq, signOf_eq_gt]
  | inter _ _ ihA ihB =>
    obtain ⟨S₁, T₁, rfl⟩ := ihA
    obtain ⟨S₂, T₂, rfl⟩ := ihB
    refine ⟨S₁ ∪ S₂, Finset.univ.filter fun τ : (S₁ ∪ S₂ : Finset _) → Ordering =>
      (fun p : S₁ => τ ⟨p.1, Finset.mem_union_left _ p.2⟩) ∈ T₁ ∧
      (fun p : S₂ => τ ⟨p.1, Finset.mem_union_right _ p.2⟩) ∈ T₂, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  | compl _ ih =>
    obtain ⟨S, T, rfl⟩ := ih
    refine ⟨S, Tᶜ, ?_⟩
    ext z
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_compl]

/-- Existential projection of a single basic sign-pattern cell is `IsSemialg`. -/
lemma isSemialg_exists_finset_sign {n : ℕ}
    (S : Finset (MvPolynomial (Fin (n + 1)) ℝ)) (σ : S → Ordering) :
    IsSemialg {x : Fin n → ℝ | ∃ t : ℝ, ∀ p : S,
      signOf (MvPolynomial.eval (Fin.cons t x) p.1) = σ p} := by
  classical
  let F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)) :=
    S.image (MvPolynomial.finSuccEquiv ℝ n)
  let D : ℕ := F.sup Polynomial.natDegree
  have hFdeg : ∀ P ∈ F, P.natDegree ≤ D := fun P hP => Finset.le_sup (f := Polynomial.natDegree) hP
  obtain ⟨ι, hfin, C, hC_sa, hC_cov, hC_tab⟩ := exists_semialg_partition_signTable D F hFdeg
  let good : Finset ι := Finset.univ.filter fun i =>
    ∃ x ∈ C i, ∃ t : ℝ, ∀ p : S, signOf (MvPolynomial.eval (Fin.cons t x) p.1) = σ p
  have heq : {x : Fin n → ℝ | ∃ t : ℝ, ∀ p : S,
      signOf (MvPolynomial.eval (Fin.cons t x) p.1) = σ p} = ⋃ i ∈ good, C i := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, good, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := hC_cov x
      exact ⟨i, ⟨x, hi, h⟩, hi⟩
    · rintro ⟨i, ⟨x₀, hx₀, t₀, ht₀⟩, hx⟩
      have htab : signTable F x₀ = signTable F x := hC_tab i x₀ hx₀ x hx
      have hmem : (fun P : F => signOf ((evalParam x₀ P.1).eval t₀)) ∈ signTable F x := by
        rw [← htab]; exact signVec_mem_signTable F x₀ t₀
      obtain ⟨t, ht⟩ := exists_real_of_mem_signTable F x hmem
      refine ⟨t, fun p => ?_⟩
      have hpF : MvPolynomial.finSuccEquiv ℝ n p.1 ∈ F := Finset.mem_image_of_mem _ p.2
      have h1 := congrFun ht ⟨MvPolynomial.finSuccEquiv ℝ n p.1, hpF⟩
      dsimp only at h1
      rw [← eval_evalParam_finSuccEquiv p.1 t x, ← h1, eval_evalParam_finSuccEquiv p.1 t₀ x₀]
      exact ht₀ p
  rw [heq]
  exact isSemialg_biUnion good _ fun i _ => hC_sa i

/-- **Tarski--Seidenberg Real Quantifier Elimination (1-variable existential projection):**
If `A ⊆ ℝ^{n+1}` is semialgebraic, then `{x : Fin n → ℝ | ∃ t, Fin.cons t x ∈ A}` is
semialgebraic. -/
theorem isSemialg_proj {n : ℕ} {A : Set (Fin (n + 1) → ℝ)} (hA : IsSemialg A) :
    IsSemialg {x : Fin n → ℝ | ∃ t : ℝ, Fin.cons t x ∈ A} := by
  classical
  obtain ⟨S, T, rfl⟩ := isSemialg_eq_signSet hA
  have heq : {x : Fin n → ℝ | ∃ t : ℝ,
      (fun p : S => signOf (MvPolynomial.eval (Fin.cons t x) p.1)) ∈ T} =
      ⋃ σ ∈ T, {x : Fin n → ℝ | ∃ t : ℝ, ∀ p : S,
        signOf (MvPolynomial.eval (Fin.cons t x) p.1) = σ p} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨fun p => signOf (MvPolynomial.eval (Fin.cons t x) p.1), ht, t, fun _ => rfl⟩
    · rintro ⟨σ, hσ, t, ht⟩
      refine ⟨t, ?_⟩
      have hfn : (fun p : S => signOf (MvPolynomial.eval (Fin.cons t x) p.1)) = σ := funext ht
      rwa [hfn]
  simp only [Set.mem_ofPred_eq]
  rw [heq]
  exact isSemialg_biUnion T _ fun σ _ => isSemialg_exists_finset_sign S σ

/-- Iterated `k`-variable existential projection of a semialgebraic set on `Fin (k + m) → ℝ`
onto the last `m` coordinates is `IsSemialg`. -/
theorem isSemialg_proj_iter : ∀ (k m : ℕ) {A : Set (Fin (k + m) → ℝ)},
    IsSemialg A →
    IsSemialg {y : Fin m → ℝ | ∃ w : Fin k → ℝ, Fin.append w y ∈ A} := by
  intro k
  induction k with
  | zero =>
    intro m A hA
    have heq : {y : Fin m → ℝ | ∃ w : Fin 0 → ℝ, Fin.append w y ∈ A} =
        {y : Fin m → ℝ | (fun i : Fin (0 + m) => y (Fin.cast (Nat.zero_add m) i)) ∈ A} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw⟩
        convert hw using 1
        funext i
        simp [Fin.append, Fin.addCases]
      · intro hy
        refine ⟨Fin.elim0, ?_⟩
        convert hy using 1
        funext i
        simp [Fin.append, Fin.addCases]
    rw [heq]
    -- Re-index `Fin (0 + m) ≃ Fin m` preserves `IsSemialg` via `MvPolynomial.rename`.
    have hren : ∀ {a b : ℕ} (e : Fin a ≃ Fin b) {B : Set (Fin a → ℝ)}, IsSemialg B →
        IsSemialg {y : Fin b → ℝ | (fun i => y (e i)) ∈ B} := by
      intro a b e B hB
      induction hB with
      | polyPos p =>
        convert IsSemialg.polyPos (MvPolynomial.rename e p) using 1
        ext y
        simp [MvPolynomial.eval_rename, Function.comp_def]
      | inter _ _ ih1 ih2 => exact IsSemialg.inter ih1 ih2
      | compl _ ih => exact IsSemialg.compl ih
    exact hren (finCongr (Nat.zero_add m)) hA
  | succ k ih =>
    intro m A hA
    let ec : Fin ((k + 1) + m) ≃ Fin ((k + m) + 1) := finCongr (Nat.succ_add k m)
    have hren : ∀ {a b : ℕ} (f : Fin a ≃ Fin b) {B : Set (Fin a → ℝ)}, IsSemialg B →
        IsSemialg {z : Fin b → ℝ | (fun i => z (f i)) ∈ B} := by
      intro a b f B hB
      induction hB with
      | polyPos p =>
        convert IsSemialg.polyPos (MvPolynomial.rename f p) using 1
        ext z
        simp [MvPolynomial.eval_rename, Function.comp_def]
      | inter _ _ ih1 ih2 => exact IsSemialg.inter ih1 ih2
      | compl _ ih => exact IsSemialg.compl ih
    have hA' : IsSemialg {z : Fin ((k + m) + 1) → ℝ | (fun i => z (ec i)) ∈ A} := hren ec hA
    have hproj : IsSemialg {u : Fin (k + m) → ℝ |
        ∃ t : ℝ, (fun i => (Fin.cons (α := fun _ => ℝ) t u) (ec i)) ∈ A} :=
      isSemialg_proj hA'
    have hih := ih m hproj
    convert hih using 1
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Fin.tail w, w 0, ?_⟩
      convert hw using 1
      funext i
      by_cases hi : i.1 = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        simp [ec, Fin.append, Fin.addCases]
        rfl
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi
        have heci : ec i = Fin.succ ⟨i.1 - 1, by omega⟩ := by
          apply Fin.ext; simp [ec]; omega
        rw [heci, Fin.cons_succ]
        by_cases hik : i.1 < k + 1
        · have h1 : i.1 - 1 < k := by omega
          simp only [Fin.append, Fin.addCases, h1, ↓reduceDIte, Fin.tail, Fin.castLT_mk,
            Fin.succ_mk, hik]
          congr 1; apply Fin.ext; simp; omega
        · have h1 : ¬ (i.1 - 1 < k) := by omega
          simp only [Fin.append, Fin.addCases, h1, ↓reduceDIte, Fin.cast_mk, Fin.subNat_mk,
            Fin.natAdd_mk, eq_rec_constant, hik]
          congr 1; apply Fin.ext; simp; omega
    · rintro ⟨w', t, hwt⟩
      refine ⟨Fin.cons t w', ?_⟩
      convert hwt using 1
      funext i
      by_cases hi : i.1 = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        simp [ec, Fin.append, Fin.addCases]
        rfl
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi
        have heci : ec i = Fin.succ ⟨i.1 - 1, by omega⟩ := by
          apply Fin.ext; simp [ec]; omega
        rw [heci, Fin.cons_succ]
        by_cases hik : i.1 < k + 1
        · have h1 : i.1 - 1 < k := by omega
          simp only [Fin.append, Fin.addCases, hik, ↓reduceDIte, h1, Fin.castLT_mk]
          have hcast : i.castLT hik = Fin.succ ⟨i.1 - 1, h1⟩ := by
            apply Fin.ext; simp; omega
          rw [hcast, Fin.cons_succ]
        · have h1 : ¬ (i.1 - 1 < k) := by omega
          simp only [Fin.append, Fin.addCases, hik, ↓reduceDIte, eq_rec_constant, h1, Fin.cast_mk,
            Fin.subNat_mk, Fin.natAdd_mk]
          congr 1; apply Fin.ext; simp; omega

/-- **1-Variable Eventual Constancy (`u → 0⁺`):**
Every semialgebraic subset `A ⊆ ℝ¹` is eventually either constantly true or constantly false
on `(0, u₀]` for some `u₀ > 0`. -/
theorem isSemialg_one_eventually_const {A : Set (Fin 1 → ℝ)} (hA : IsSemialg A) :
    ∃ u₀ : ℝ, 0 < u₀ ∧
      ((∀ u : ℝ, 0 < u → u ≤ u₀ → (fun _ : Fin 1 => u) ∈ A) ∨
       (∀ u : ℝ, 0 < u → u ≤ u₀ → (fun _ : Fin 1 => u) ∉ A)) := by
  classical
  obtain ⟨S, T, rfl⟩ := isSemialg_eq_signSet hA
  let toPoly : MvPolynomial (Fin 1) ℝ → Polynomial ℝ :=
    fun p => evalParam Fin.elim0 (MvPolynomial.finSuccEquiv ℝ 0 p)
  have htoPoly : ∀ (p : MvPolynomial (Fin 1) ℝ) (u : ℝ),
      (toPoly p).eval u = MvPolynomial.eval (fun _ : Fin 1 => u) p := by
    intro p u
    have h := eval_evalParam_finSuccEquiv p u Fin.elim0
    rw [show toPoly p = evalParam Fin.elim0 (MvPolynomial.finSuccEquiv ℝ 0 p) from rfl, h]
    have hfun : (Fin.cons (α := fun _ => ℝ) u Fin.elim0) = fun _ : Fin 1 => u := by
      funext i; fin_cases i; simp
    rw [hfun]
  let posRoots : Finset ℝ := S.biUnion fun p => (toPoly p).roots.toFinset.filter (0 < ·)
  let u₀ : ℝ := if h : posRoots.Nonempty then posRoots.min' h / 2 else 1
  have hu₀_pos : 0 < u₀ := by
    dsimp only [u₀]
    split_ifs with h
    · have hm := posRoots.min'_mem h
      obtain ⟨p, _, hpm⟩ := Finset.mem_biUnion.mp hm
      have hpos : 0 < posRoots.min' h := (Finset.mem_filter.mp hpm).2
      linarith
    · norm_num
  have hno_root : ∀ p ∈ S, toPoly p ≠ 0 → ∀ t ∈ Set.Icc (0 : ℝ) u₀, 0 < t →
    (toPoly p).eval t ≠ 0 := by
    intro p hp hne t ht htpos h0
    have hmem : t ∈ posRoots := by
      refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨?_, htpos⟩⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0)
    have hne_pr : posRoots.Nonempty := ⟨t, hmem⟩
    have hle_min : posRoots.min' hne_pr ≤ t := Finset.min'_le posRoots t hmem
    have hu₀_eq : u₀ = posRoots.min' hne_pr / 2 := by simp [u₀, hne_pr]
    have hmin_pos : 0 < posRoots.min' hne_pr := by
      obtain ⟨q, _, hqm⟩ := Finset.mem_biUnion.mp (posRoots.min'_mem hne_pr)
      exact (Finset.mem_filter.mp hqm).2
    linarith [ht.2]
  have hconst_sign : ∀ u : ℝ, 0 < u → u ≤ u₀ →
      (fun p : S => signOf (MvPolynomial.eval (fun _ : Fin 1 => u) p.1)) =
      (fun p : S => signOf (MvPolynomial.eval (fun _ : Fin 1 => u₀) p.1)) := by
    intro u hu huu₀
    funext ⟨p, hp⟩
    rw [← htoPoly p u, ← htoPoly p u₀]
    by_cases h0 : toPoly p = 0
    · simp [h0]
    · exact signOf_const_of_no_zero_Icc (toPoly p).continuous huu₀ fun t ht =>
        hno_root p hp h0 t ⟨le_of_lt (lt_of_lt_of_le hu ht.1), ht.2⟩ (lt_of_lt_of_le hu ht.1)
  refine ⟨u₀, hu₀_pos, ?_⟩
  by_cases hmem : (fun p : S => signOf (MvPolynomial.eval (fun _ : Fin 1 => u₀) p.1)) ∈ T
  · left
    intro u hu huu₀
    change (fun p : S => signOf (MvPolynomial.eval (fun _ : Fin 1 => u) p.1)) ∈ T
    rwa [hconst_sign u hu huu₀]
  · right
    intro u hu huu₀
    change (fun p : S => signOf (MvPolynomial.eval (fun _ : Fin 1 => u) p.1)) ∉ T
    rwa [hconst_sign u hu huu₀]

end RealQE

/-! ## 5. Existence of the Limiting Discounted Minmax Vector (Cardozo Lemma 1) -/

section LimitingMinmaxProof

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Exact linear-in-`α` expansion of Cardozo's discounted solo payoff inequality:
`soloScore(α) + u * (soloLiveMean - α) = soloExitReward + u * soloLiveMean - α * (soloHazard +
u)`. -/
lemma soloScore_add_u_eq (G : Game A) (s₀ : S) (x : MixedRow A s₀) (i : I) (a : A s₀ i)
    (u α : ℝ) :
    soloScore G s₀ x i a α + u * (soloLiveMean G s₀ x i a - α) =
      soloExitReward G s₀ x i a + u * soloLiveMean G s₀ x i a -
        α * (soloHazard G s₀ x i a + u) := by
  have hs : soloScore G s₀ x i a α =
      soloExitReward G s₀ x i a - soloHazard G s₀ x i a * α := by
    unfold soloScore soloExitReward soloHazard expectedExitReward hazard FinDist.expect
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hs]
  ring

/-- The set of discount weights `u : Fin 1 → ℝ` for which some `MixedRow` holds every reply `a`
of player `i` to `soloScore(α) + u * (soloLiveMean - α) ≤ 0` is `IsSemialg`. -/
lemma isSemialg_upper_minmax_set (G : Game A) (s₀ : S) (i : I) (α : ℝ) :
    IsSemialg {u : Fin 1 → ℝ | ∃ x : MixedRow A s₀, ∀ a : A s₀ i,
      soloScore G s₀ x i a α + u 0 * (soloLiveMean G s₀ x i a - α) ≤ 0} := by
  classical
  let Idx := Σ j : I, A s₀ j
  let N := Fintype.card Idx
  let e : Idx ≃ Fin N := Fintype.equivFin Idx
  -- Variable indices in `Fin (N + 1)`: first `N` coordinates are `w : Fin N → ℝ` (probabilities),
  -- last coordinate `Fin.natAdd N 0` is `u 0`.
  let varW : Idx → MvPolynomial (Fin (N + 1)) ℝ :=
    fun idx => MvPolynomial.X (Fin.castAdd 1 (e idx))
  let varU : MvPolynomial (Fin (N + 1)) ℝ := MvPolynomial.X (Fin.natAdd N 0)
  -- Polynomial encoding `(FinDist.productD (soloRow x i a)).pmf b` for each joint action `b`.
  let soloProbPoly (a : A s₀ i) (b : JointAction A s₀) : MvPolynomial (Fin (N + 1)) ℝ :=
    ∏ j : I, if hji : j = i then
      if hba : b j = hji ▸ a then 1 else 0
    else varW ⟨j, b j⟩
  let soloScorePoly (a : A s₀ i) : MvPolynomial (Fin (N + 1)) ℝ :=
    ∑ b : JointAction A s₀, soloProbPoly a b *
      (MvPolynomial.C (exitReward G s₀ i b - exitProb G s₀ b * α) +
        varU * MvPolynomial.C ((G.stageGame s₀).payoff i b - α))
  -- Semialgebraic set `B ⊆ ℝ^{N + 1}` of valid `(w, u)` pairs satisfying all reply inequalities.
  let B : Set (Fin (N + 1) → ℝ) :=
    (⋂ k ∈ (Finset.univ : Finset (Fin N)),
      {z | 0 ≤ MvPolynomial.eval z (MvPolynomial.X (Fin.castAdd 1 k))}) ∩
    (⋂ j ∈ (Finset.univ : Finset I),
      {z | MvPolynomial.eval z
        ((∑ c : A s₀ j, varW ⟨j, c⟩) - 1) = 0}) ∩
    (⋂ a ∈ (Finset.univ : Finset (A s₀ i)),
      {z | MvPolynomial.eval z (soloScorePoly a) ≤ 0})
  have hB : IsSemialg B :=
    IsSemialg.inter
      (IsSemialg.inter
        (isSemialg_biInter _ _ fun _ _ => isSemialg_polyGe _)
        (isSemialg_biInter _ _ fun _ _ => isSemialg_polyZero _))
      (isSemialg_biInter _ _ fun _ _ => isSemialg_polyLe _)
  have hproj := isSemialg_proj_iter N 1 hB
  -- Helper: evaluate `soloProbPoly a b` on `Fin.append w u` when `w` encodes `x : MixedRow A s₀`.
  have hsym_eval : ∀ (x : MixedRow A s₀) (j : I) (c : A s₀ j),
      (x (e.symm (e ⟨j, c⟩)).1).pmf (e.symm (e ⟨j, c⟩)).2 = (x j).pmf c := by
    intro x j c
    have h := e.symm_apply_apply ⟨j, c⟩
    exact congrArg (fun p : Idx => (x p.1).pmf p.2) h
  have heval_prob : ∀ (x : MixedRow A s₀) (u : Fin 1 → ℝ) (a : A s₀ i) (b : JointAction A s₀),
      MvPolynomial.eval (Fin.append (fun k => (x (e.symm k).1).pmf (e.symm k).2) u)
        (soloProbPoly a b) =
        (FinDist.productD (soloRow x i a)).pmf b := by
    intro x u a b
    simp only [soloProbPoly, map_prod, FinDist.productD]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceDIte, soloRow, Function.update_self, FinDist.pure]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    · simp only [hji, ↓reduceDIte, varW, MvPolynomial.eval_X, Fin.append_left,
        soloRow, Function.update_of_ne hji]
      exact hsym_eval x j (b j)
  have heval_score : ∀ (x : MixedRow A s₀) (u : Fin 1 → ℝ) (a : A s₀ i),
      MvPolynomial.eval (Fin.append (fun k => (x (e.symm k).1).pmf (e.symm k).2) u)
        (soloScorePoly a) =
        soloScore G s₀ x i a α + u 0 * (soloLiveMean G s₀ x i a - α) := by
    intro x u a
    simp only [soloScorePoly, map_sum, map_mul, map_add, MvPolynomial.eval_C, varU,
      MvPolynomial.eval_X, Fin.append_right]
    have h1 : (∑ b : JointAction A s₀,
        (FinDist.productD (soloRow x i a)).pmf b *
          (exitReward G s₀ i b - exitProb G s₀ b * α +
            u 0 * ((G.stageGame s₀).payoff i b - α))) =
        soloScore G s₀ x i a α + u 0 * (soloLiveMean G s₀ x i a - α) := by
      unfold soloScore soloLiveMean liveMean FinDist.expect
      have hsub : (∑ b : JointAction A s₀,
          (FinDist.productD (soloRow x i a)).pmf b * ((G.stageGame s₀).payoff i b - α)) =
          (∑ b : JointAction A s₀,
            (FinDist.productD (soloRow x i a)).pmf b * (G.stageGame s₀).payoff i b) - α := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          (FinDist.productD (soloRow x i a)).sum_one, one_mul]
      rw [← hsub, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [heval_prob x u a b]
  convert hproj using 1
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun k => (x (e.symm k).1).pmf (e.symm k).2, ?_⟩
    simp only [B, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k
      simp only [MvPolynomial.eval_X, Fin.append_left]
      exact (x (e.symm k).1).nonneg _
    · intro j
      simp only [map_sub, map_sum, map_one, varW, MvPolynomial.eval_X, Fin.append_left,
        sub_eq_zero]
      simp_rw [hsym_eval x j]
      exact (x j).sum_one
    · intro a
      rw [heval_score x u a]
      exact hx a
  · rintro ⟨w, hw⟩
    simp only [B, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Set.mem_ofPred_eq] at hw
    rcases hw with ⟨⟨hnn, hsum⟩, hsc⟩
    let x : MixedRow A s₀ := fun j =>
      { pmf := fun c => w (e ⟨j, c⟩)
        nonneg := fun c => by simpa [MvPolynomial.eval_X, Fin.append_left] using hnn (e ⟨j, c⟩)
        sum_one := by
          have hj := hsum j
          simp only [map_sub, map_sum, map_one, varW, MvPolynomial.eval_X, Fin.append_left,
            sub_eq_zero] at hj
          exact hj }
    have hw_eq : w = fun k => (x (e.symm k).1).pmf (e.symm k).2 := by
      funext k
      simp [x, Equiv.apply_symm_apply]
    refine ⟨x, fun a => ?_⟩
    have ha := hsc a
    rw [hw_eq, heval_score x u a] at ha
    exact ha

/-- **TRACK A CLOSED (complete proof, standard axioms only):**
Every finite `n`-player absorbing game `(G, s₀)` admits a limiting discounted minmax vector
`ℓ : I → ℝ` satisfying `HasLimitingMinmax G s₀ ℓ` (Cardozo Dec 2026, Lemma 1, first paragraph). -/
theorem exists_limiting_minmax
    (G : Game A) (s₀ : S) (_hAbs : IsAbsorbingGame G s₀) :
    ∃ ℓ : I → ℝ, HasLimitingMinmax G s₀ ℓ := by
  classical
  -- Construct `ℓ i` independently for each player `i : I`.
  suffices hplayer : ∀ i : I,
      ∃ ℓi : ℝ, |ℓi| ≤ G.payoffBound ∧ HasUpperMinmax G s₀ i ℓi ∧ HasLowerMinmax G s₀ i ℓi by
    exact ⟨fun i => Classical.choose (hplayer i), fun i => Classical.choose_spec (hplayer i)⟩
  intro i
  let M : ℝ := G.payoffBound
  have hM_nn : 0 ≤ M := G.payoffBound_nonneg
  let P : ℝ → ℝ → Prop := fun u α =>
    ∃ x : MixedRow A s₀, ∀ a : A s₀ i,
      soloScore G s₀ x i a α + u * (soloLiveMean G s₀ x i a - α) ≤ 0
  -- Any valid mixed row exists since every `A s₀ j` is nonempty.
  let x₀ : MixedRow A s₀ := fun j => FinDist.pure (Classical.arbitrary (A s₀ j))
  have hPM : ∀ u : ℝ, 0 < u → P u M := by
    intro u hu
    refine ⟨x₀, fun a => ?_⟩
    rw [soloScore_add_u_eq]
    have h1 := (abs_le.mp (abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (soloRow x₀
      i a) i)).2
    have h2 := (abs_le.mp (abs_liveMean_le_payoffBound G s₀ (soloRow x₀ i a) i)).2
    change soloExitReward G s₀ x₀ i a + u * soloLiveMean G s₀ x₀ i a -
      M * (soloHazard G s₀ x₀ i a + u) ≤ 0
    change soloExitReward G s₀ x₀ i a ≤ soloHazard G s₀ x₀ i a * M at h1
    change soloLiveMean G s₀ x₀ i a ≤ M at h2
    nlinarith
  have hnotP_lt : ∀ u α : ℝ, 0 < u → α < -M → ¬ P u α := by
    intro u α hu hα ⟨x, hx⟩
    let a₀ : A s₀ i := Classical.arbitrary (A s₀ i)
    have hxa := hx a₀
    rw [soloScore_add_u_eq] at hxa
    have h1 := (abs_le.mp (abs_expectedExitReward_le_hazard_mul_payoffBound G s₀ (soloRow x i
      a₀) i)).1
    have h2 := (abs_le.mp (abs_liveMean_le_payoffBound G s₀ (soloRow x i a₀) i)).1
    have hh_nn : 0 ≤ soloHazard G s₀ x i a₀ := hazard_nonneg G s₀ (soloRow x i a₀)
    change -(soloHazard G s₀ x i a₀ * M) ≤ soloExitReward G s₀ x i a₀ at h1
    change -M ≤ soloLiveMean G s₀ x i a₀ at h2
    nlinarith
  let E : Set ℝ := {α : ℝ | ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → P u α}
  have hE_ne : E.Nonempty := ⟨M, 1, zero_lt_one, fun u hu _ => hPM u hu⟩
  have hE_bdd : BddBelow E := by
    refine ⟨-M, fun α hα => ?_⟩
    by_contra hlt
    obtain ⟨u₀, hu₀, hall⟩ := hα
    exact hnotP_lt u₀ α hu₀ (not_le.mp hlt) (hall u₀ hu₀ le_rfl)
  let ℓi : ℝ := sInf E
  have hℓ_abs : |ℓi| ≤ M := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact le_csInf hE_ne fun α hα => by
        by_contra hlt
        obtain ⟨u₀, hu₀, hall⟩ := hα
        exact hnotP_lt u₀ α hu₀ (not_le.mp hlt) (hall u₀ hu₀ le_rfl)
    · exact csInf_le hE_bdd ⟨1, zero_lt_one, fun u hu _ => hPM u hu⟩
  refine ⟨ℓi, hℓ_abs, ?_, ?_⟩
  · -- `HasUpperMinmax G s₀ i ℓi`
    intro η hη
    have hlt : ℓi < ℓi + η / 4 := by linarith
    obtain ⟨α', hα'_mem, hα'_lt⟩ := (csInf_lt_iff hE_bdd hE_ne).mp hlt
    obtain ⟨u₀, hu₀, hall⟩ := hα'_mem
    refine ⟨u₀, hu₀, fun u hu huu₀ => ?_⟩
    obtain ⟨x, hx⟩ := hall u hu huu₀
    refine ⟨x, fun a => ?_⟩
    have hxa := hx a
    rw [soloScore_add_u_eq] at hxa ⊢
    have hh_nn : 0 ≤ soloHazard G s₀ x i a := hazard_nonneg G s₀ (soloRow x i a)
    have hgap : η / 4 < (ℓi + η / 2) - α' := by linarith
    nlinarith
  · -- `HasLowerMinmax G s₀ i ℓi`
    intro z hz
    let z' : ℝ := (z + ℓi) / 2
    have hzz' : z < z' := by dsimp only [z']; linarith
    have hz'ℓ : z' < ℓi := by dsimp only [z']; linarith
    have hz'_notE : z' ∉ E := fun hmem =>
      not_le.mpr hz'ℓ (csInf_le hE_bdd hmem)
    obtain ⟨u₀, hu₀, hconst⟩ :=
      isSemialg_one_eventually_const (isSemialg_upper_minmax_set G s₀ i z')
    have hneg : ∀ u : ℝ, 0 < u → u ≤ u₀ → ¬ P u z' := by
      rcases hconst with hpos | hneg
      · exact absurd ⟨u₀, hu₀, fun u hu huu₀ => hpos u hu huu₀⟩ hz'_notE
      · exact fun u hu huu₀ => hneg u hu huu₀
    refine ⟨u₀, hu₀, fun u hu huu₀ x => ?_⟩
    rcases eq_or_lt_of_le hu with rfl | hupos
    · -- `u = 0`: pick `a_max` maximizing `soloScore G s₀ x i a z` over finite nonempty `A s₀ i`.
      obtain ⟨a_max, _, ha_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (A s₀ i))
          (fun a => soloScore G s₀ x i a z) Finset.univ_nonempty
      refine ⟨a_max, ?_⟩
      simp only [zero_mul, add_zero]
      by_contra hlt_zero
      have hneg_max : soloScore G s₀ x i a_max z < 0 := not_le.mp hlt_zero
      let C : ℝ := M + |z| + 1
      have hC_pos : 0 < C := by positivity
      let u₁ : ℝ := min u₀ ((-soloScore G s₀ x i a_max z) / (2 * C))
      have hu₁_pos : 0 < u₁ := lt_min hu₀ (div_pos (by linarith) (by positivity))
      have hu₁_le : u₁ ≤ u₀ := min_le_left _ _
      have hnotP := hneg u₁ hu₁_pos hu₁_le
      have hex : ∃ a : A s₀ i, 0 < soloScore G s₀ x i a z' + u₁ *
        (soloLiveMean G s₀ x i a - z') := by
        by_contra hall
        push Not at hall
        exact hnotP ⟨x, hall⟩
      obtain ⟨a, ha⟩ := hex
      have hle_z : soloScore G s₀ x i a z' + u₁ * (soloLiveMean G s₀ x i a - z') ≤
          soloScore G s₀ x i a z + u₁ * (soloLiveMean G s₀ x i a - z) := by
        rw [soloScore_add_u_eq, soloScore_add_u_eq]
        have hh_nn : 0 ≤ soloHazard G s₀ x i a := hazard_nonneg G s₀ (soloRow x i a)
        nlinarith
      have hsc_le : soloScore G s₀ x i a z ≤ soloScore G s₀ x i a_max z :=
        ha_max a (Finset.mem_univ a)
      have hlm_le : soloLiveMean G s₀ x i a - z ≤ C := by
        have h1 := (abs_le.mp (abs_liveMean_le_payoffBound G s₀ (soloRow x i a) i)).2
        have h2 := neg_abs_le z
        change soloLiveMean G s₀ x i a ≤ M at h1
        dsimp only [C]
        linarith
      have hu₁_bound : u₁ * C ≤ (-soloScore G s₀ x i a_max z) / 2 := by
        have h1 : u₁ ≤ (-soloScore G s₀ x i a_max z) / (2 * C) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hC_pos)
        have h3 : (-soloScore G s₀ x i a_max z) / (2 * C) * C =
            (-soloScore G s₀ x i a_max z) / 2 := by
          field_simp [ne_of_gt hC_pos]
        linarith
      nlinarith
    · -- `0 < u ≤ u₀`: directly from `¬ P u z'` and `z < z'`.
      have hnotP := hneg u hupos huu₀
      have hex : ∃ a : A s₀ i, 0 < soloScore G s₀ x i a z' + u *
        (soloLiveMean G s₀ x i a - z') := by
        by_contra hall
        push Not at hall
        exact hnotP ⟨x, hall⟩
      obtain ⟨a, ha⟩ := hex
      refine ⟨a, ?_⟩
      have hle_z : soloScore G s₀ x i a z' + u * (soloLiveMean G s₀ x i a - z') ≤
          soloScore G s₀ x i a z + u * (soloLiveMean G s₀ x i a - z) := by
        rw [soloScore_add_u_eq, soloScore_add_u_eq]
        have hh_nn : 0 ≤ soloHazard G s₀ x i a := hazard_nonneg G s₀ (soloRow x i a)
        nlinarith
      linarith

end LimitingMinmaxProof

end Uniform.Frontier.Cardozo
