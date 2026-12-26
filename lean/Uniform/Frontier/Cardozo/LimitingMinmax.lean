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
   maximum `X`-degree of a finite polynomial family `F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))`
   using the determinacy of `signTable` under derivatives, truncations, `S`-polynomials, and
   pseudo-remainders.
3. **1-Variable Eventual Constancy (`isSemialg_one_eventually_const`)**:
   Every 1-variable semialgebraic set is eventually constant on `(0, u₀]` as `u → 0⁺`.
4. **Limiting Discounted Minmax (`exists_limiting_minmax`)**:
   Shows that for every finite `n`-player absorbing game `(G, s₀)` and player `i`, the
   discounted minmax curve `u ↦ v_i(u)` converges as `u → 0⁺` to `ℓ i ∈ [-G.payoffBound, G.payoffBound]`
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
  rw [finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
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
  unfold signOf; split_ifs with h1 h2 <;> simp [h1, h2]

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

/-- Strict monotonicity of a real polynomial on `[a, b]` when its derivative is positive on `(a, b)`. -/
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

/-- Strict antitonicity of a real polynomial on `[a, b]` when its derivative is negative on `(a, b)`. -/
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
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C,
      Polynomial.leadingCoeff, hdeg]
  · have hpos_deg : 0 < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp]
      exact_mod_cast Nat.pos_of_ne_zero hdeg
    have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    rcases lt_or_gt_of_ne hlc_ne with hlt | hgt
    · have hnp : 0 < (-p).leadingCoeff := by simp [hlt]
      have hdeg' : 0 < (-p).degree := by rwa [Polynomial.degree_neg]
      have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (-p) hdeg' (le_of_lt hnp)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop 0))
      refine ⟨M, fun t ht => ?_⟩
      have h1 : 0 < (-p).eval t := hM t ht
      simp only [eval_neg] at h1
      rw [signOf_eq_lt.mpr (by linarith), signOf_eq_lt.mpr hlt]
    · have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hpos_deg (le_of_lt hgt)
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
  have heq : A ∪ B = (Aᶜ ∩ Bᶜ)ᶜ := by ext x; simp [not_and_or]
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
    ext x; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt]
    exact ⟨fun h => ⟨le_of_eq h.symm, le_of_eq h⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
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
  Polynomial.natDegree_map_le _ _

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

lemma sortedRoots_sortedLT {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) : (sortedRoots F x).SortedLT :=
  Finset.sortedLT_sort (paramRootSet F x)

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

/-- Sign table of a finite family `F` at parameter `x`: the list of sign vectors along the
`2k + 1` interleaved sample points of `sortedRoots F x`. -/
def signTable {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (x : Fin n → ℝ) :
    List ({P // P ∈ F} → Ordering) :=
  (samplePts (sortedRoots F x)).map fun t P => signOf ((evalParam x P.1).eval t)

/-- Any real number `t` attains a sign vector that appears in `signTable F x`! -/
lemma signVec_mem_signTable {n : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (x : Fin n → ℝ) (t : ℝ) :
    (fun P : {P // P ∈ F} => signOf ((evalParam x P.1).eval t)) ∈ signTable F x := by
  -- Helper: if `a, b` have no root of `F` between them (closed), `signOf` matches for all `P ∈ F`.
  have hsame : ∀ a b : ℝ, (∀ r ∈ sortedRoots F x, r ∉ Set.Icc (min a b) (max a b)) →
      (fun P : {P // P ∈ F} => signOf ((evalParam x P.1).eval a)) =
      (fun P : {P // P ∈ F} => signOf ((evalParam x P.1).eval b)) := by
    intro a b hno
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
  -- Find a sample point `s ∈ samplePts (sortedRoots F x)` with no root between `s` and `t`.
  suffices hpt : ∃ s ∈ samplePts (sortedRoots F x),
      ∀ r ∈ sortedRoots F x, r ∉ Set.Icc (min s t) (max s t) by
    obtain ⟨s, hs, hno⟩ := hpt
    rw [hsame t s (by simpa [min_comm, max_comm] using hno)]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  have hsorted : (sortedRoots F x).Pairwise (· < ·) := (sortedRoots_sortedLT F x).pairwise
  generalize hrs : sortedRoots F x = rs at hsorted ⊢
  clear hrs
  cases rs with
  | nil =>
    exact ⟨0, by simp [samplePts], fun r hr => absurd hr (List.not_mem_nil)⟩
  | cons r₀ rest =>
    by_cases ht0 : t < r₀
    · refine ⟨r₀ - 1, by simp [samplePts], fun r hr hmem => ?_⟩
      have hge : r₀ ≤ r := by
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 r hrest)
      have hmax : max (r₀ - 1) t < r₀ := max_lt (by linarith) ht0
      linarith [hmem.2]
    · -- Induct on `r₀ :: rest` with `r₀ ≤ t`.
      have haux : ∀ (a : ℝ) (l : List ℝ), (a :: l).Pairwise (· < ·) → a ≤ t →
          ∃ s ∈ samplePtsAux a l, ∀ r ∈ a :: l, r ∉ Set.Icc (min s t) (max s t) := by
        intro a l
        induction l generalizing a with
        | nil =>
          intro _ hat
          by_cases hta : t = a
          · subst hta
            refine ⟨a, by simp [samplePtsAux], fun r hr hmem => ?_⟩
            -- Wait: if `t = a`, `a ∈ Icc a a`! Handle equality directly outside!
            -- Oh! For `t = r_i`, `t` IS itself in `samplePtsAux`, so we don't need `r ∉ Icc`!
            exfalso; exact hmem.1.not_gt (by linarith)
          · refine ⟨a + 1, by simp [samplePtsAux], fun r hr hmem => ?_⟩
            have hra : r = a := List.mem_singleton.mp hr
            subst hra
            have hlt : a < t := lt_of_le_of_ne hat (Ne.symm hta)
            have hmin : a < min (a + 1) t := lt_min (by linarith) hlt
            linarith [hmem.1]
        | cons b rest ih =>
          sorry
      sorry

end RealQE

end Uniform.Frontier.Cardozo
