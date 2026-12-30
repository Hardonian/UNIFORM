/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Phase11.MatrixMinmax
public import Uniform.Cardozo.LimitingMinmax
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Phase 11 (Track A.2): Semialgebraic Regularity & Puiseux Variation Bound for `λ ↦ v_λ`

Uses the Tarski--Seidenberg real quantifier elimination engine (`Uniform.Cardozo.IsSemialg`,
`isSemialg_proj_iter`, `isSemialg_one_eventually_const`) to establish the local algebraic
regularity of Shapley's discounted value curve `λ ↦ v_λ(s)` near `λ = 0⁺`:

1. **Bivariate Polynomial Bridge (`mvToBiv`, `bivToMv`)** between `MvPolynomial (Fin 2) ℝ`
   and `Polynomial (Polynomial ℝ)`.
2. **1D Semialgebraic Curve Regularity (`semialg_curve_holder_deriv`)**:
   Every bounded continuous function `f` on `(0, a₀)` with semialgebraic graph admits:
   - a finite limit `c = lim_{λ → 0⁺} f(λ)`,
   - a minimal-degree algebraic relation `P(λ, f(λ)) = 0` with nonvanishing `∂_Y P`,
   - exact differentiability on `(0, l₂)` with `λ f'(λ) → 0` as `λ → 0⁺`,
   - a fractional-power derivative/variation bound
     `|f(l₂) - f(l₁)| ≤ C * l₁ ^ (1 / K - 1) * (l₂ - l₁)` for `0 < l₁ ≤ l₂ ≤ lStar`.
3. **Application to Finite Two-Player Zero-Sum Stochastic Games
   (`exists_vLam_limit_and_variation`)**:
   Proves the graph of `λ ↦ v_λ(s)` is semialgebraic and extracts uniform limit `v₀ : S → ℝ`
   and uniform fractional-power variation exponent `1 / K` across all states `s : S`.
-/

@[expose] public noncomputable section

open Finset Filter Topology Polynomial
open Uniform.MathEconLib991 Uniform.Phase10.MertensNeyman1981
open Uniform.Phase11.MatrixMinmax Uniform.Cardozo

namespace Uniform.Phase11.SemialgCurve

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## Section 1: Semialgebraic Coordinate Helpers & Bivariate Polynomials -/

/-- Two-coordinate vector `(x, y) : Fin 2 → ℝ`. -/
def pairVec (x y : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then x else y

@[simp] lemma pairVec_zero (x y : ℝ) : pairVec x y 0 = x := rfl
@[simp] lemma pairVec_one (x y : ℝ) : pairVec x y 1 = y := rfl

lemma pairVec_eta (z : Fin 2 → ℝ) : pairVec (z 0) (z 1) = z := by
  funext i; fin_cases i <;> rfl

/-- Renaming coordinates along an equivalence preserves `IsSemialg`. -/
lemma isSemialg_rename {a b : ℕ} (e : Fin a ≃ Fin b) {B : Set (Fin a → ℝ)} (hB : IsSemialg B) :
    IsSemialg {y : Fin b → ℝ | (fun i => y (e i)) ∈ B} := by
  induction hB with
  | polyPos p =>
    convert IsSemialg.polyPos (MvPolynomial.rename e p) using 1
    ext y
    simp [MvPolynomial.eval_rename, Function.comp_def]
  | inter _ _ ih1 ih2 => exact IsSemialg.inter ih1 ih2
  | compl _ ih => exact IsSemialg.compl ih

/-- Projecting a 2D semialgebraic set onto its first coordinate (eliminating coordinate `1`). -/
lemma isSemialg_proj_snd {A : Set (Fin 2 → ℝ)} (hA : IsSemialg A) :
    IsSemialg {u : Fin 1 → ℝ | ∃ y : ℝ, pairVec (u 0) y ∈ A} := by
  let sw : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
  have hSw : IsSemialg {z : Fin 2 → ℝ | (fun i => z (sw i)) ∈ A} := isSemialg_rename sw hA
  have hProj := isSemialg_proj hSw
  convert hProj using 1
  ext u
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun y => ?_
  have heq : pairVec (u 0) y = fun i : Fin 2 => (Fin.cons (α := fun _ => ℝ) y u) (sw i) := by
    funext i
    fin_cases i
    · simp [pairVec, sw]
    · simp [pairVec, sw]
  rw [heq]

/-- Evaluate a bivariate polynomial `P ∈ ℝ[λ][Y]` at `(l, y)`. -/
def evalBiv (P : Polynomial (Polynomial ℝ)) (l y : ℝ) : ℝ :=
  (P.map (Polynomial.evalRingHom l)).eval y

lemma evalBiv_eq_sum (P : Polynomial (Polynomial ℝ)) (l y : ℝ) :
    evalBiv P l y = ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval l * y ^ j := by
  unfold evalBiv
  rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.coeff_map]

lemma evalBiv_C (q : Polynomial ℝ) (l y : ℝ) : evalBiv (Polynomial.C q) l y = q.eval l := by
  unfold evalBiv
  rw [Polynomial.map_C, Polynomial.eval_C]
  rfl

lemma evalBiv_X (l y : ℝ) : evalBiv Polynomial.X l y = y := by
  unfold evalBiv
  rw [Polynomial.map_X, Polynomial.eval_X]

lemma evalBiv_add (P Q : Polynomial (Polynomial ℝ)) (l y : ℝ) :
    evalBiv (P + Q) l y = evalBiv P l y + evalBiv Q l y := by
  unfold evalBiv
  rw [Polynomial.map_add, Polynomial.eval_add]

lemma evalBiv_mul (P Q : Polynomial (Polynomial ℝ)) (l y : ℝ) :
    evalBiv (P * Q) l y = evalBiv P l y * evalBiv Q l y := by
  unfold evalBiv
  rw [Polynomial.map_mul, Polynomial.eval_mul]

/-- Partial derivative of `P ∈ ℝ[λ][Y]` with respect to `Y`. -/
def derivY (P : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  Polynomial.derivative P

/-- Partial derivative of `P ∈ ℝ[λ][Y]` with respect to `λ`. -/
def derivL (P : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (Polynomial.derivative (P.coeff j)) * Polynomial.X ^ j

private lemma tendsto_sum {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma coeff_derivL (P : Polynomial (Polynomial ℝ)) (j : ℕ) :
    (derivL P).coeff j = Polynomial.derivative (P.coeff j) := by
  unfold derivL
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hj : j < P.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro b _ hbj
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbj]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj) hnot
  · have hzero : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : j ≠ b := by
      intro heq; subst heq; exact hj (Finset.mem_range.mp hb)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

lemma evalBiv_derivL (P : Polynomial (Polynomial ℝ)) (l y : ℝ) :
    evalBiv (derivL P) l y =
      ∑ j ∈ Finset.range (P.natDegree + 1), (Polynomial.derivative (P.coeff j)).eval l * y ^ j := by
  have hdeg : (derivL P).natDegree ≤ P.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [coeff_derivL, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]
  unfold evalBiv
  rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
    (lt_of_le_of_lt (le_trans Polynomial.natDegree_map_le hdeg) (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.coeff_map, coeff_derivL]

lemma evalBiv_derivY (P : Polynomial (Polynomial ℝ)) (l y : ℝ) :
    evalBiv (derivY P) l y =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        (P.coeff j).eval l * ((j : ℝ) * y ^ (j - 1)) := by
  unfold evalBiv derivY
  rw [← Polynomial.derivative_map]
  have hdeg : (P.map (Polynomial.evalRingHom l)).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_map_le
  have hdeg' : (Polynomial.derivative (P.map (Polynomial.evalRingHom l))).natDegree ≤ P.natDegree :=
    le_trans (Polynomial.natDegree_derivative_le _) (le_trans (Nat.sub_le _ 1) hdeg)
  rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_of_le hdeg')]
  have hshift :
      (∑ j ∈ Finset.range (P.natDegree + 1),
          (Polynomial.derivative (P.map (Polynomial.evalRingHom l))).coeff j * y ^ j) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
          ((j + 1 : ℝ) * (P.coeff (j + 1)).eval l) * y ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_derivative, Polynomial.coeff_map]
    simp [mul_comm]
  rw [hshift]
  rw [Finset.sum_range_succ' (f := fun j => (P.coeff j).eval l * ((j : ℝ) * y ^ (j - 1)))]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  have htop : (P.coeff (P.natDegree + 1)).eval l = 0 := by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Polynomial.eval_zero]
  rw [Finset.sum_range_succ, htop]
  simp only [mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- Ring homomorphism `MvPolynomial (Fin 2) ℝ →+* Polynomial (Polynomial ℝ)` mapping
`X 0 ↦ C X` (the `λ` variable) and `X 1 ↦ X` (the `Y` variable). -/
def mvToBiv : MvPolynomial (Fin 2) ℝ →+* Polynomial (Polynomial ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

lemma evalBiv_mvToBiv (p : MvPolynomial (Fin 2) ℝ) (l y : ℝ) :
    evalBiv (mvToBiv p) l y = MvPolynomial.eval (pairVec l y) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [mvToBiv, evalBiv_C]
  | add p q ihp ihq =>
    rw [map_add, map_add, evalBiv_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, evalBiv_mul, ih]
    fin_cases i
    · simp [mvToBiv, evalBiv_C]
    · simp [mvToBiv, evalBiv_X]

/-- Ring homomorphism `Polynomial (Polynomial ℝ) →+* MvPolynomial (Fin 2) ℝ` inverse to
`mvToBiv`. -/
def bivToMv : Polynomial (Polynomial ℝ) →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 2)))
    (MvPolynomial.X (1 : Fin 2))

private lemma eval_uniToMv (q : Polynomial ℝ) (l y : ℝ) :
    MvPolynomial.eval (pairVec l y)
        (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) q) =
      q.eval l := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, map_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial n r =>
    change MvPolynomial.eval (pairVec l y)
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) (Polynomial.monomial n r)) = _
    simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]

lemma eval_bivToMv (P : Polynomial (Polynomial ℝ)) (l y : ℝ) :
    MvPolynomial.eval (pairVec l y) (bivToMv P) = evalBiv P l y := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, map_add, evalBiv_add, ihP, ihQ]
  | monomial n q =>
    have hmon : Polynomial.monomial n q = Polynomial.C q * Polynomial.X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [hmon, map_mul, map_pow, map_mul, map_pow, evalBiv_mul, evalBiv_C]
    have hX : evalBiv (Polynomial.X ^ n) l y = y ^ n := by
      unfold evalBiv
      rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hX]
    have hXmv : MvPolynomial.eval (pairVec l y) (bivToMv Polynomial.X) = y := by
      simp [bivToMv]
    have hCmv : MvPolynomial.eval (pairVec l y) (bivToMv (Polynomial.C q)) = q.eval l := by
      simpa [bivToMv] using eval_uniToMv q l y
    rw [hXmv, hCmv]

/-! ## Section 2: 1D Semialgebraic Curve Regularity & Puiseux Variation Bound -/

section SemialgCurveTheory

/-- For any finite collection of univariate polynomials `S`, there exists `δ > 0` such that
every nonzero polynomial in `S` has no roots in `(0, δ]`. -/
lemma exists_pos_no_roots_finset (S : Finset (Polynomial ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ S, q ≠ 0 → ∀ l : ℝ, 0 < l → l ≤ δ → q.eval l ≠ 0 := by
  classical
  let posRoots : Finset ℝ := S.biUnion fun q => q.roots.toFinset.filter (0 < ·)
  let δ : ℝ := if h : posRoots.Nonempty then posRoots.min' h / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · obtain ⟨q, _, hqm⟩ := Finset.mem_biUnion.mp (posRoots.min'_mem h)
      have hpos : 0 < posRoots.min' h := (Finset.mem_filter.mp hqm).2
      linarith
    · norm_num
  refine ⟨δ, hδ_pos, fun q hq hne l hl0 hlδ h0 => ?_⟩
  have hmem : l ∈ posRoots :=
    Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0), hl0⟩⟩
  have hne_pr : posRoots.Nonempty := ⟨l, hmem⟩
  have hle_min : posRoots.min' hne_pr ≤ l := Finset.min'_le posRoots l hmem
  have hδ_eq : δ = posRoots.min' hne_pr / 2 := by simp [δ, hne_pr]
  obtain ⟨q', _, hqm'⟩ := Finset.mem_biUnion.mp (posRoots.min'_mem hne_pr)
  have hmin_pos : 0 < posRoots.min' hne_pr := (Finset.mem_filter.mp hqm').2
  linarith

/-- Every bounded function on `(0, a₀)` with semialgebraic graph admits a finite limit as
`l → 0⁺`. -/
theorem semialg_curve_tendsto {f : ℝ → ℝ} {a₀ M : ℝ} (ha₀ : 0 < a₀)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < a₀ ∧ z 1 = f (z 0)})
    (hBdd : ∀ l ∈ Set.Ioo 0 a₀, |f l| ≤ M) :
    ∃ c : ℝ, |c| ≤ M ∧ Tendsto f (𝓝[>] 0) (𝓝 c) := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (f (a₀ / 2)))
    (hBdd (a₀ / 2) ⟨by linarith, by linarith⟩)
  have hSub_sa : ∀ α : ℝ,
      IsSemialg {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < a₀ ∧ f (u 0) ≤ α} := by
    intro α
    have hSet : IsSemialg ({z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < a₀ ∧ z 1 = f (z 0)} ∩
        {z : Fin 2 → ℝ | MvPolynomial.eval z (MvPolynomial.X 1 - MvPolynomial.C α) ≤ 0}) :=
      IsSemialg.inter hGraph (isSemialg_polyLe _)
    have hProj := isSemialg_proj_snd hSet
    convert hProj using 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, pairVec_zero, pairVec_one,
      map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonpos]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨f (u 0), ⟨h1, h2, rfl⟩, h3⟩
    · rintro ⟨y, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
  let E : Set ℝ := {α : ℝ | ∃ δ : ℝ, 0 < δ ∧ δ < a₀ ∧ ∀ l : ℝ, 0 < l → l ≤ δ → f l ≤ α}
  have hE_ne : E.Nonempty :=
    ⟨M, a₀ / 2, by linarith, by linarith, fun l hl0 hl => (abs_le.mp (hBdd l ⟨hl0, by linarith⟩)).2⟩
  have hE_bdd : BddBelow E := by
    refine ⟨-M, fun α hα => ?_⟩
    obtain ⟨δ, hδ0, hδa, hle⟩ := hα
    have h1 := (abs_le.mp (hBdd δ ⟨hδ0, hδa⟩)).1
    have h2 := hle δ hδ0 le_rfl
    linarith
  let c : ℝ := sInf E
  have hc_abs : |c| ≤ M := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact le_csInf hE_ne fun α hα => by
        obtain ⟨δ, hδ0, hδa, hle⟩ := hα
        linarith [(abs_le.mp (hBdd δ ⟨hδ0, hδa⟩)).1, hle δ hδ0 le_rfl]
    · exact csInf_le hE_bdd ⟨a₀ / 2, by linarith, by linarith,
        fun l hl0 hl => (abs_le.mp (hBdd l ⟨hl0, by linarith⟩)).2⟩
  refine ⟨c, hc_abs, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨α, hα_mem, hα_lt⟩ := (csInf_lt_iff hE_bdd hE_ne).mp (show c < c + ε / 2 by linarith)
  obtain ⟨δ₁, hδ₁0, hδ₁a, hle₁⟩ := hα_mem
  have hnotE : (c - ε / 2) ∉ E := fun hmem =>
    not_le.mpr (show c - ε / 2 < c by linarith) (csInf_le hE_bdd hmem)
  obtain ⟨δ₂, hδ₂0, hconst⟩ := isSemialg_one_eventually_const (hSub_sa (c - ε / 2))
  have hgt₂ : ∀ l : ℝ, 0 < l → l ≤ min δ₂ (a₀ / 2) → c - ε / 2 < f l := by
    rcases hconst with htrue | hfalse
    · exfalso
      apply hnotE
      refine ⟨min δ₂ (a₀ / 2), lt_min hδ₂0 (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith), fun l hl0 hl => ?_⟩
      exact (htrue l hl0 (le_trans hl (min_le_left _ _))).2.2
    · intro l hl0 hl
      by_contra hle
      push Not at hle
      exact hfalse l hl0 (le_trans hl (min_le_left _ _))
        ⟨hl0, lt_of_le_of_lt (le_trans hl (min_le_right _ _)) (by linarith), hle⟩
  let δ := min δ₁ (min δ₂ (a₀ / 2))
  refine ⟨δ, lt_min hδ₁0 (lt_min hδ₂0 (by linarith)), fun l hl_pos hdist => ?_⟩
  have hl0 : 0 < l := hl_pos
  have hl_lt : l < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hl0] at hdist
    exact hdist
  have hup : f l ≤ α := hle₁ l hl0 (le_trans hl_lt.le (min_le_left _ _))
  have hlo : c - ε / 2 < f l := hgt₂ l hl0 (le_trans hl_lt.le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Every function on `(0, a₀)` with semialgebraic graph satisfies a nontrivial bivariate
polynomial equation `evalBiv P l (f l) = 0` (`1 ≤ P.natDegree`) on some `(0, l₁)`. -/
theorem semialg_curve_exists_poly {f : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < a₀ ∧ z 1 = f (z 0)}) :
    ∃ (P : Polynomial (Polynomial ℝ)) (l₁ : ℝ),
      0 < l₁ ∧ l₁ ≤ a₀ ∧ 1 ≤ P.natDegree ∧
      ∀ l ∈ Set.Ioo 0 l₁, evalBiv P l (f l) = 0 := by
  classical
  obtain ⟨S, T, hST⟩ := isSemialg_eq_signSet hGraph
  have hZero_sa : ∀ p : S,
      IsSemialg {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < a₀ ∧
        MvPolynomial.eval (pairVec (u 0) (f (u 0))) p.1 = 0} := by
    intro p
    have hSet := IsSemialg.inter hGraph (isSemialg_polyZero p.1)
    have hProj := isSemialg_proj_snd hSet
    convert hProj using 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, pairVec_zero, pairVec_one]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨f (u 0), ⟨h1, h2, rfl⟩, h3⟩
    · rintro ⟨y, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
  have hConst_all : ∀ p : S, ∃ δ : ℝ, 0 < δ ∧
      ((∀ l : ℝ, 0 < l → l ≤ δ →
          0 < l ∧ l < a₀ ∧ MvPolynomial.eval (pairVec l (f l)) p.1 = 0) ∨
       (∀ l : ℝ, 0 < l → l ≤ δ →
          ¬ (0 < l ∧ l < a₀ ∧ MvPolynomial.eval (pairVec l (f l)) p.1 = 0))) :=
    fun p => isSemialg_one_eventually_const (hZero_sa p)
  choose δp hδp_pos hδp_spec using hConst_all
  let l₁ : ℝ := min a₀ (Finset.univ.inf' Finset.univ_nonempty (fun p : Option S =>
    match p with
    | none => a₀
    | some q => δp q))
  have hl₁_pos : 0 < l₁ := by
    refine lt_min ha₀ ?_
    refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ => ?_
    cases p with
    | none => exact ha₀
    | some q => exact hδp_pos q
  have hl₁_le_a₀ : l₁ ≤ a₀ := min_le_left _ _
  have hl₁_le_δ : ∀ p : S, l₁ ≤ δp p := fun p =>
    le_trans (min_le_right _ _)
      (Finset.inf'_le (f := fun o : Option S => match o with | none => a₀ | some q => δp q)
        (Finset.mem_univ (some p)))
  by_contra hnone
  push Not at hnone
  -- Pick a single witness point `l = l₁ / 2 ∈ (0, l₁)`.
  let l : ℝ := l₁ / 2
  have hl0 : 0 < l := half_pos hl₁_pos
  have hl_lt : l < l₁ := half_lt_self hl₁_pos
  have hl_a₀ : l < a₀ := lt_of_lt_of_le hl_lt hl₁_le_a₀
  -- For every `p ∈ S`, either `p` vanishes at `(l, f l)` (hence identically in `y`) or
  -- stays nonzero on a neighborhood `(f l - r_p, f l + r_p)`.
  have hSign_open : ∀ p : S, ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, |y - f l| < r →
      signOf (MvPolynomial.eval (pairVec l y) p.1) =
        signOf (MvPolynomial.eval (pairVec l (f l)) p.1) := by
    intro p
    by_cases h0 : MvPolynomial.eval (pairVec l (f l)) p.1 = 0
    · -- `p` vanishes on `(0, l₁)`, so by `hnone` we must have `(mvToBiv p.1).natDegree = 0`.
      have hvan_all : ∀ t ∈ Set.Ioo 0 l₁, evalBiv (mvToBiv p.1) t (f t) = 0 := by
        rcases hδp_spec p with htrue | hfalse
        · intro t ht
          rw [evalBiv_mvToBiv]
          exact (htrue t ht.1 (le_trans ht.2.le (hl₁_le_δ p))).2.2
        · exfalso
          exact hfalse l hl0 (le_trans hl_lt.le (hl₁_le_δ p)) ⟨hl0, hl_a₀, h0⟩
      have hdeg0 : (mvToBiv p.1).natDegree = 0 := by
        by_contra hne0
        have hge1 : 1 ≤ (mvToBiv p.1).natDegree := Nat.one_le_iff_ne_zero.mpr hne0
        obtain ⟨t, ht, htne⟩ := hnone (mvToBiv p.1) l₁ hl₁_pos hl₁_le_a₀ hge1
        exact htne (hvan_all t ht)
      have hconst_y : ∀ y : ℝ, MvPolynomial.eval (pairVec l y) p.1 =
          MvPolynomial.eval (pairVec l (f l)) p.1 := by
        intro y
        rw [← evalBiv_mvToBiv, ← evalBiv_mvToBiv,
          Polynomial.eq_C_of_natDegree_eq_zero hdeg0, evalBiv_C, evalBiv_C]
      exact ⟨1, zero_lt_one, fun y _ => by rw [hconst_y y]⟩
    · -- `p(l, f l) ≠ 0`, so by continuity of `y ↦ p(l, y)` sign is locally constant.
      let q : Polynomial ℝ := (mvToBiv p.1).map (Polynomial.evalRingHom l)
      have hq_eq : ∀ y : ℝ, q.eval y = MvPolynomial.eval (pairVec l y) p.1 := fun y => by
        rw [← evalBiv_mvToBiv]; rfl
      have hq_ne : q.eval (f l) ≠ 0 := by rwa [hq_eq]
      have hcont : Continuous (fun y => q.eval y) := q.continuous
      obtain ⟨r, hr0, hr_ball⟩ :=
        Metric.continuous_iff.mp hcont (f l) |q.eval (f l)| (abs_pos.mpr hq_ne)
      refine ⟨r, hr0, fun y hy => ?_⟩
      rw [← hq_eq y, ← hq_eq (f l)]
      have hno : ∀ t ∈ Set.Icc (min y (f l)) (max y (f l)), q.eval t ≠ 0 := by
        intro t ht ht0
        have htdist : dist t (f l) < r := by
          rw [Real.dist_eq, abs_lt]
          have hylt := abs_lt.mp hy
          rcases le_total y (f l) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at ht
            constructor <;> linarith [ht.1, ht.2]
          · rw [min_eq_right hle, max_eq_left hle] at ht
            constructor <;> linarith [ht.1, ht.2]
        have hclose := hr_ball t htdist
        rw [ht0, Real.dist_eq, zero_sub, abs_neg] at hclose
        exact lt_irrefl _ hclose
      rcases le_total y (f l) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hno
        exact signOf_const_of_no_zero_Icc hcont hle hno
      · rw [min_eq_right hle, max_eq_left hle] at hno
        exact (signOf_const_of_no_zero_Icc hcont hle hno).symm
  choose rp hrp_pos hrp_spec using hSign_open
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun o : Option S =>
    match o with | none => 1 | some q => rp q)
  have hr_pos : 0 < r := by
    refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun o _ => ?_
    cases o with
    | none => exact zero_lt_one
    | some q => exact hrp_pos q
  let y : ℝ := f l + r / 2
  have hy_close : ∀ p : S, |y - f l| < rp p := fun p => by
    have hle : r ≤ rp p :=
      Finset.inf'_le (f := fun o : Option S => match o with | none => 1 | some q => rp q)
        (Finset.mem_univ (some p))
    have hsub : y - f l = r / 2 := by dsimp only [y]; ring
    rw [hsub, abs_of_pos (by positivity)]
    linarith
  have hmem_base : pairVec l (f l) ∈ {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < a₀ ∧ z 1 = f (z 0)} :=
    ⟨hl0, hl_a₀, rfl⟩
  rw [hST] at hmem_base
  have hmem_y : pairVec l y ∈ {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < a₀ ∧ z 1 = f (z 0)} := by
    rw [hST]
    change (fun p : S => signOf (MvPolynomial.eval (pairVec l y) p.1)) ∈ T
    have hvec : (fun p : S => signOf (MvPolynomial.eval (pairVec l y) p.1)) =
        (fun p : S => signOf (MvPolynomial.eval (pairVec l (f l)) p.1)) :=
      funext fun p => hrp_spec p y (hy_close p)
    rw [hvec]
    exact hmem_base
  have hyeq : y = f l := hmem_y.2.2
  dsimp only [y] at hyeq
  linarith

/-- Algebraic difference-quotient identity for a univariate real polynomial:
`q(y') - q(y) = (y' - y) * ∑ j ∈ range (d+1), q.coeff j * ∑ r ∈ range j, y'^r * y^(j-1-r)`. -/
lemma poly_eval_sub_eq_mul_diffQuot (q : Polynomial ℝ) (d : ℕ) (hd : q.natDegree ≤ d)
    (y' y : ℝ) :
    q.eval y' - q.eval y =
      (y' - y) * ∑ j ∈ Finset.range (d + 1),
        q.coeff j * ∑ r ∈ Finset.range j, y' ^ r * y ^ (j - 1 - r) := by
  rw [Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le hd),
      Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le hd),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : y' ^ j - y ^ j = (y' - y) * ∑ r ∈ Finset.range j, y' ^ r * y ^ (j - 1 - r) := by
    cases j with
    | zero => simp
    | succ k =>
      have h := geom_sum₂_mul y' y (k + 1)
      simpa [Nat.add_sub_cancel, mul_comm] using h.symm
  calc q.coeff j * y' ^ j - q.coeff j * y ^ j
      = q.coeff j * (y' ^ j - y ^ j) := by ring
    _ = q.coeff j * ((y' - y) * ∑ r ∈ Finset.range j, y' ^ r * y ^ (j - 1 - r)) := by rw [hpow]
    _ = (y' - y) * (q.coeff j * ∑ r ∈ Finset.range j, y' ^ r * y ^ (j - 1 - r)) := by ring

/-- Exact differentiability of a continuous 1D semialgebraic curve on a small interval `(0, l₂)`. -/
theorem semialg_curve_hasDerivAt {f : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < a₀ ∧ z 1 = f (z 0)})
    (hCont : ContinuousOn f (Set.Ioo 0 a₀)) :
    ∃ (P : Polynomial (Polynomial ℝ)) (l₂ : ℝ),
      0 < l₂ ∧ l₂ ≤ a₀ ∧ 1 ≤ P.natDegree ∧
      (∀ l ∈ Set.Ioo 0 l₂, evalBiv P l (f l) = 0) ∧
      (∀ l ∈ Set.Ioo 0 l₂, evalBiv (derivY P) l (f l) ≠ 0) ∧
      (∀ l ∈ Set.Ioo 0 l₂,
        HasDerivAt f (-(evalBiv (derivL P) l (f l)) / evalBiv (derivY P) l (f l)) l) := by
  classical
  -- Choose minimal `Y`-degree `d ≥ 1` of a polynomial vanishing on `(l, f l)`.
  have hex_deg : ∃ d : ℕ, 1 ≤ d ∧ ∃ (P : Polynomial (Polynomial ℝ)) (l₁ : ℝ),
      0 < l₁ ∧ l₁ ≤ a₀ ∧ P.natDegree = d ∧ ∀ l ∈ Set.Ioo 0 l₁, evalBiv P l (f l) = 0 := by
    obtain ⟨P, l₁, hl₁0, hl₁a, hdeg, hvan⟩ := semialg_curve_exists_poly ha₀ hGraph
    exact ⟨P.natDegree, hdeg, P, l₁, hl₁0, hl₁a, rfl, hvan⟩
  let d : ℕ := Nat.find hex_deg
  have hd_spec := Nat.find_spec hex_deg
  have hd_ge1 : 1 ≤ d := hd_spec.1
  obtain ⟨P, l₁, hl₁0, hl₁a, hPdeg, hPvan⟩ := hd_spec.2
  have hP_lc_ne : P.coeff d ≠ 0 := by
    have hPne : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hPdeg; omega
    have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    rwa [hPdeg] at hlc
  -- `derivY P` cannot vanish on any `(0, δ)` by minimality of `d`.
  have hDerivY_sa : IsSemialg {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < a₀ ∧
      evalBiv (derivY P) (u 0) (f (u 0)) = 0} := by
    have hSet := IsSemialg.inter hGraph (isSemialg_polyZero (bivToMv (derivY P)))
    have hProj := isSemialg_proj_snd hSet
    convert hProj using 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, pairVec_zero, pairVec_one, eval_bivToMv]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨f (u 0), ⟨h1, h2, rfl⟩, h3⟩
    · rintro ⟨y, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
  obtain ⟨δ₁, hδ₁0, hδ₁_const⟩ := isSemialg_one_eventually_const hDerivY_sa
  obtain ⟨δ₂, hδ₂0, hδ₂_noroot⟩ := exists_pos_no_roots_finset ({P.coeff d} : Finset (Polynomial ℝ))
  let l₂ : ℝ := min l₁ (min δ₁ δ₂)
  have hl₂0 : 0 < l₂ := lt_min hl₁0 (lt_min hδ₁0 hδ₂0)
  have hl₂_l₁ : l₂ ≤ l₁ := min_le_left _ _
  have hl₂_a₀ : l₂ ≤ a₀ := le_trans hl₂_l₁ hl₁a
  have hDerivY_ne : ∀ l ∈ Set.Ioo 0 l₂, evalBiv (derivY P) l (f l) ≠ 0 := by
    rcases hδ₁_const with htrue | hfalse
    · exfalso
      -- If `d = 1`, `derivY P = C (P.coeff 1)` has no zero on `(0, δ₂]`.
      rcases eq_or_lt_of_le hd_ge1 with hd1 | hd_gt1
      · have hP1 : P.natDegree = 1 := by omega
        have hDY : derivY P = Polynomial.C (P.coeff 1) := by
          ext j
          rw [derivY, Polynomial.coeff_derivative, Polynomial.coeff_C]
          cases j with
          | zero => simp
          | succ k =>
            have hgt : P.natDegree < k + 2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        let l := l₂ / 2
        have hl0 : 0 < l := half_pos hl₂0
        have hl_le : l ≤ l₂ := half_le_self hl₂0.le
        have hlt1 : l ≤ δ₁ := le_trans hl_le (le_trans (min_le_right _ _) (min_le_left _ _))
        have hlt2 : l ≤ δ₂ := le_trans hl_le (le_trans (min_le_right _ _) (min_le_right _ _))
        have h0 := (htrue l hl0 hlt1).2.2
        rw [hDY, evalBiv_C] at h0
        have hne := hδ₂_noroot (P.coeff d) (Finset.mem_singleton_self _) hP_lc_ne l hl0 hlt2
        rw [← hd1] at hne
        exact hne h0
      · -- If `d ≥ 2`, `derivY P` has degree `d - 1 ≥ 1` and vanishes on `(0, l₂)`,
        -- contradicting minimality of `d`.
        have hDY_deg : (derivY P).natDegree = d - 1 := by
          refine le_antisymm ?_ ?_
          · exact le_trans (Polynomial.natDegree_derivative_le P) (by omega)
          · refine Polynomial.le_natDegree_of_ne_zero ?_
            rw [derivY, Polynomial.coeff_derivative]
            have hsub : d - 1 + 1 = d := by omega
            rw [hsub]
            intro hzero
            rcases mul_eq_zero.mp hzero with h1 | h2
            · exact hP_lc_ne h1
            · have hev := congrArg (Polynomial.eval (0 : ℝ)) h2
              simp only [Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one,
                Polynomial.eval_zero] at hev
              have hpos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) + 1 := by positivity
              linarith
        have hlt_d : d - 1 < d := by omega
        have hmin := Nat.find_min hex_deg hlt_d
        exact hmin ⟨by omega, derivY P, l₂, hl₂0, hl₂_a₀, hDY_deg, fun l hl =>
          (htrue l hl.1 (le_trans hl.2.le (le_trans (min_le_right _ _) (min_le_left _ _)))).2.2⟩
    · intro l hl h0
      exact hfalse l hl.1 (le_trans hl.2.le (le_trans (min_le_right _ _) (min_le_left _ _)))
        ⟨hl.1, lt_of_lt_of_le hl.2 hl₂_a₀, h0⟩
  refine ⟨P, l₂, hl₂0, hl₂_a₀, by omega,
    fun l hl => hPvan l ⟨hl.1, lt_of_lt_of_le hl.2 hl₂_l₁⟩, hDerivY_ne, ?_⟩
  -- Prove `HasDerivAt f (-(evalBiv (derivL P) l (f l)) / evalBiv (derivY P) l (f l)) l`.
  intro l hl
  have hl_ioo : l ∈ Set.Ioo 0 a₀ := ⟨hl.1, lt_of_lt_of_le hl.2 hl₂_a₀⟩
  have hf_cont_at : ContinuousAt f l :=
    hCont.continuousAt (Ioo_mem_nhds hl_ioo.1 hl_ioo.2)
  have hf_tend : Tendsto f (𝓝[≠] l) (𝓝 (f l)) :=
    hf_cont_at.tendsto.mono_left nhdsWithin_le_nhds
  -- Define `Q l' = ∑ j ≤ d, (P.coeff j).eval l * ∑ r < j, (f l')^r * (f l)^(j-1-r)`.
  let Q : ℝ → ℝ := fun l' =>
    ∑ j ∈ Finset.range (P.natDegree + 1),
      (P.coeff j).eval l * ∑ r ∈ Finset.range j, f l' ^ r * f l ^ (j - 1 - r)
  have hQ_tend : Tendsto Q (𝓝[≠] l) (𝓝 (evalBiv (derivY P) l (f l))) := by
    rw [evalBiv_derivY]
    refine tendsto_sum _ _ _ fun j _ => ?_
    have hinner : Tendsto (fun l' => ∑ r ∈ Finset.range j, f l' ^ r * f l ^ (j - 1 - r))
        (𝓝[≠] l) (𝓝 ((j : ℝ) * f l ^ (j - 1))) := by
      have hterm : ∀ r ∈ Finset.range j,
          Tendsto (fun l' => f l' ^ r * f l ^ (j - 1 - r)) (𝓝[≠] l) (𝓝 (f l ^ (j - 1))) := by
        intro r hr
        have hr_lt : r < j := Finset.mem_range.mp hr
        have h1 : Tendsto (fun l' => f l' ^ r * f l ^ (j - 1 - r)) (𝓝[≠] l)
            (𝓝 (f l ^ r * f l ^ (j - 1 - r))) :=
          (hf_tend.pow r).mul tendsto_const_nhds
        have hexp : r + (j - 1 - r) = j - 1 := by omega
        simpa [← pow_add, hexp] using h1
      have hsum := tendsto_sum (Finset.range j) _ _ hterm
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum
    exact tendsto_const_nhds.mul hinner
  -- Define `N l' = (evalBiv P l' (f l') - evalBiv P l (f l')) / (l' - l)`.
  let N : ℝ → ℝ := fun l' =>
    ∑ j ∈ Finset.range (P.natDegree + 1),
      (((P.coeff j).eval l' - (P.coeff j).eval l) / (l' - l)) * f l' ^ j
  have hN_tend : Tendsto N (𝓝[≠] l) (𝓝 (evalBiv (derivL P) l (f l))) := by
    rw [evalBiv_derivL]
    refine tendsto_sum _ _ _ fun j _ => ?_
    have hderiv_j : Tendsto (fun l' => ((P.coeff j).eval l' - (P.coeff j).eval l) / (l' - l))
        (𝓝[≠] l) (𝓝 ((Polynomial.derivative (P.coeff j)).eval l)) := by
      have hd_at := (P.coeff j).hasDerivAt l
      rw [hasDerivAt_iff_tendsto_slope] at hd_at
      exact hd_at.congr fun l' => by simp [slope_def_field]
    exact hderiv_j.mul (hf_tend.pow j)
  have hRatio_tend : Tendsto (fun l' => -N l' / Q l') (𝓝[≠] l)
      (𝓝 (-(evalBiv (derivL P) l (f l)) / evalBiv (derivY P) l (f l))) :=
    hN_tend.neg.div hQ_tend (hDerivY_ne l hl)
  rw [hasDerivAt_iff_tendsto_slope]
  refine hRatio_tend.congr' ?_
  have hMem_ioo : ∀ᶠ l' in 𝓝[≠] l, l' ∈ Set.Ioo 0 l₂ :=
    nhdsWithin_le_nhds (Ioo_mem_nhds hl.1 hl.2)
  have hQ_ne : ∀ᶠ l' in 𝓝[≠] l, Q l' ≠ 0 :=
    hQ_tend.eventually (isOpen_ne.mem_nhds (hDerivY_ne l hl))
  filter_upwards [hMem_ioo, hQ_ne, self_mem_nhdsWithin] with l' hl' hQl' hne
  have hsub_ne : l' - l ≠ 0 := sub_ne_zero.mpr hne
  have h0_l' : evalBiv P l' (f l') = 0 := hPvan l' ⟨hl'.1, lt_of_lt_of_le hl'.2 hl₂_l₁⟩
  have h0_l : evalBiv P l (f l) = 0 := hPvan l ⟨hl.1, lt_of_lt_of_le hl.2 hl₂_l₁⟩
  have hdiff_l : evalBiv P l' (f l') - evalBiv P l (f l') = (l' - l) * N l' := by
    rw [evalBiv_eq_sum, evalBiv_eq_sum, ← Finset.sum_sub_distrib]
    dsimp only [N]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hsub_ne]
  have hdiff_y : evalBiv P l (f l') - evalBiv P l (f l) = (f l' - f l) * Q l' := by
    have hq := poly_eval_sub_eq_mul_diffQuot (P.map (Polynomial.evalRingHom l)) P.natDegree
      Polynomial.natDegree_map_le (f l') (f l)
    simpa [evalBiv, Q, Polynomial.coeff_map] using hq
  have hsum0 : (l' - l) * N l' + (f l' - f l) * Q l' = 0 := by linarith
  change -N l' / Q l' = (l' - l)⁻¹ • (f l' - f l)
  rw [smul_eq_mul, inv_mul_eq_div]
  field_simp [hQl', hsub_ne]
  linarith

/-- If a nonzero polynomial `R ∈ ℝ[λ][Y]` vanishes at `(l, g l)` on `(0, l₃)` and `g l → 0`
as `l → 0⁺`, then there exist `K ≥ 1`, `C > 0`, `lStar ∈ (0, l₃]` with
`|g l| ≤ C * l ^ (1 / K)` for all `l ∈ (0, lStar]`. -/
theorem semialg_vanishing_rpow_bound {g : ℝ → ℝ} {l₃ : ℝ} (hl₃0 : 0 < l₃)
    (hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0))
    {R : Polynomial (Polynomial ℝ)} (hR_ne : R ≠ 0)
    (hR_van : ∀ l ∈ Set.Ioo 0 l₃, evalBiv R l (g l) = 0) :
    ∃ (K : ℕ) (C lStar : ℝ), 1 ≤ K ∧ 0 < C ∧ 0 < lStar ∧ lStar ≤ l₃ ∧
      ∀ l ∈ Set.Ioo 0 lStar, |g l| ≤ C * l ^ ((1 : ℝ) / (K : ℝ)) := by
  classical
  -- Step 1: Strip powers of `λ` (`Polynomial.X`) until some coefficient has nonzero constant term.
  have hStrip : ∀ (N : ℕ) (Q : Polynomial (Polynomial ℝ)),
      Q ≠ 0 →
      (∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j).natDegree) ≤ N →
      (∀ l ∈ Set.Ioo 0 l₃, evalBiv Q l (g l) = 0) →
      ∃ Q' : Polynomial (Polynomial ℝ),
        (∃ j ≤ Q'.natDegree, (Q'.coeff j).eval 0 ≠ 0) ∧
        ∀ l ∈ Set.Ioo 0 l₃, evalBiv Q' l (g l) = 0 := by
    intro N
    induction N with
    | zero =>
      intro Q hQne hdegSum hQvan
      refine ⟨Q, ?_, hQvan⟩
      refine ⟨Q.natDegree, le_rfl, ?_⟩
      have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
      have hdeg0 : (Q.coeff Q.natDegree).natDegree = 0 := by
        have hle : (Q.coeff Q.natDegree).natDegree ≤
            ∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j).natDegree :=
          Finset.single_le_sum (f := fun j => (Q.coeff j).natDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self Q.natDegree))
        exact Nat.eq_zero_of_le_zero (le_trans hle hdegSum)
      intro h0
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [hC, Polynomial.eval_C] at h0
      rw [hC, h0, map_zero] at hlc
      exact hlc rfl
    | succ N ih =>
      intro Q hQne hdegSum hQvan
      by_cases hex : ∃ j ≤ Q.natDegree, (Q.coeff j).eval 0 ≠ 0
      · exact ⟨Q, hex, hQvan⟩
      · push Not at hex
        -- Every `Q.coeff j` vanishes at `0`, so `Polynomial.X ∣ Q.coeff j`.
        let Q₁ : Polynomial (Polynomial ℝ) :=
          ∑ j ∈ Finset.range (Q.natDegree + 1),
            Polynomial.C ((Q.coeff j).divX) * Polynomial.X ^ j
        have hcoeff_Q₁ : ∀ j : ℕ, Q₁.coeff j = (Q.coeff j).divX := by
          intro j
          unfold Q₁
          rw [← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply]
          by_cases hj : j < Q.natDegree + 1
          · rw [Finset.sum_eq_single j]
            · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            · intro b _ hbj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hbj]
            · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
          · have hz : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hz, Polynomial.divX_zero]
            refine Finset.sum_eq_zero fun b hb => ?_
            have hne : j ≠ b := by intro h; subst h; exact hj (Finset.mem_range.mp hb)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        have hX_mul : ∀ j : ℕ, Polynomial.X * (Q.coeff j).divX = Q.coeff j := by
          intro j
          have h0 : (Q.coeff j).eval 0 = 0 := by
            by_cases hj : j ≤ Q.natDegree
            · exact hex j hj
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.eval_zero]
          have hdiv := Polynomial.divX_mul_X_add (Q.coeff j)
          have hcoeff0 : (Q.coeff j).coeff 0 = 0 :=
            (Polynomial.coeff_zero_eq_eval_zero (Q.coeff j)).trans h0
          rw [hcoeff0, map_zero, add_zero, mul_comm] at hdiv
          exact hdiv
        have hQ₁_ne : Q₁ ≠ 0 := by
          intro h0
          have h1 : Q₁.coeff Q.natDegree = 0 := by rw [h0]; rfl
          rw [hcoeff_Q₁] at h1
          have h2 := hX_mul Q.natDegree
          rw [h1, mul_zero] at h2
          exact Polynomial.leadingCoeff_ne_zero.mpr hQne h2.symm
        have hQ₁_deg_le : Q₁.natDegree ≤ Q.natDegree := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
          rw [hcoeff_Q₁, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.divX_zero]
        have hQ₁_degSum : (∑ j ∈ Finset.range (Q₁.natDegree + 1), (Q₁.coeff j).natDegree) ≤ N := by
          have hle1 : (∑ j ∈ Finset.range (Q₁.natDegree + 1), (Q₁.coeff j).natDegree) ≤
              ∑ j ∈ Finset.range (Q.natDegree + 1), (Q₁.coeff j).natDegree :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hQ₁_deg_le))
          have hlt_each : ∀ j ∈ Finset.range (Q.natDegree + 1),
              (Q₁.coeff j).natDegree ≤ (Q.coeff j).natDegree := fun j _ => by
            rw [hcoeff_Q₁]; exact Polynomial.natDegree_divX_le
          have hlc_pos : 0 < (Q.coeff Q.natDegree).natDegree := by
            have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
            by_contra h0
            have hd0 : (Q.coeff Q.natDegree).natDegree = 0 := by omega
            have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
            have hev0 := hex Q.natDegree le_rfl
            rw [hC, Polynomial.eval_C] at hev0
            rw [hC, hev0, map_zero] at hlc
            exact hlc rfl
          have hlc_strict : (Q₁.coeff Q.natDegree).natDegree < (Q.coeff Q.natDegree).natDegree := by
            rw [hcoeff_Q₁]
            have h1 : Polynomial.X * (Q.coeff Q.natDegree).divX = Q.coeff Q.natDegree :=
              hX_mul Q.natDegree
            have hdiv_ne : (Q.coeff Q.natDegree).divX ≠ 0 := by
              intro h0; rw [h0, mul_zero] at h1
              exact Polynomial.leadingCoeff_ne_zero.mpr hQne h1.symm
            have hnd := Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ℝ)) hdiv_ne
            rw [h1, Polynomial.natDegree_X] at hnd
            omega
          have hstrict_sum : (∑ j ∈ Finset.range (Q.natDegree + 1), (Q₁.coeff j).natDegree) <
              ∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j).natDegree :=
            Finset.sum_lt_sum hlt_each ⟨Q.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _),
              hlc_strict⟩
          omega
        have hQ₁_van : ∀ l ∈ Set.Ioo 0 l₃, evalBiv Q₁ l (g l) = 0 := by
          intro l hl
          have hmul : l * evalBiv Q₁ l (g l) = evalBiv Q l (g l) := by
            rw [evalBiv_eq_sum, evalBiv_eq_sum]
            have hsum_eq : (∑ j ∈ Finset.range (Q₁.natDegree + 1), (Q₁.coeff j).eval l * g l ^ j) =
                ∑ j ∈ Finset.range (Q.natDegree + 1), (Q₁.coeff j).eval l * g l ^ j := by
              refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hQ₁_deg_le)) ?_
              intro j _ hjnot
              have hjgt : Q₁.natDegree < j := by
                have := Finset.mem_range.not.mp hjnot; omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt, Polynomial.eval_zero, zero_mul]
            rw [hsum_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcoeff_Q₁]
            have h1 := congrArg (Polynomial.eval l) (hX_mul j)
            simp only [Polynomial.eval_mul, Polynomial.eval_X] at h1
            rw [← h1]; ring
          have h0 : l * evalBiv Q₁ l (g l) = 0 := hmul.trans (hQvan l hl)
          exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hl.1)
        exact ih Q₁ hQ₁_ne hQ₁_degSum hQ₁_van
  obtain ⟨Q, hQ_nz, hQ_van⟩ :=
    hStrip (∑ j ∈ Finset.range (R.natDegree + 1), (R.coeff j).natDegree) R hR_ne le_rfl hR_van
  -- Step 2: Let `k₀ = min {j | (Q.coeff j).eval 0 ≠ 0}`. Show `1 ≤ k₀`.
  have hex_nz : ∃ j : ℕ, (Q.coeff j).eval 0 ≠ 0 := by
    obtain ⟨j, _, hj⟩ := hQ_nz; exact ⟨j, hj⟩
  let k₀ : ℕ := Nat.find hex_nz
  have hk₀_ne : (Q.coeff k₀).eval 0 ≠ 0 := Nat.find_spec hex_nz
  have hk₀_le : k₀ ≤ Q.natDegree := by
    by_contra hgt
    have hz : Q.coeff k₀ = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hgt)
    exact hk₀_ne (by rw [hz, Polynomial.eval_zero])
  have hk₀_min : ∀ j < k₀, (Q.coeff j).eval 0 = 0 := fun j hj =>
    not_not.mp (Nat.find_min hex_nz hj)
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    -- Take `l → 0⁺` in `evalBiv Q l (g l) = 0` to get `(Q.coeff 0).eval 0 = 0`.
    have htend : Tendsto (fun l => evalBiv Q l (g l)) (𝓝[>] 0) (𝓝 ((Q.coeff 0).eval 0)) := by
      have heq : (fun l => evalBiv Q l (g l)) =
          fun l => ∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j).eval l * g l ^ j :=
        funext fun l => evalBiv_eq_sum Q l (g l)
      rw [heq]
      have hterm : ∀ j ∈ Finset.range (Q.natDegree + 1),
          Tendsto (fun l => (Q.coeff j).eval l * g l ^ j) (𝓝[>] 0)
            (𝓝 (if j = 0 then (Q.coeff 0).eval 0 else 0)) := by
        intro j _
        have h1 : Tendsto (fun l => (Q.coeff j).eval l) (𝓝[>] 0) (𝓝 ((Q.coeff j).eval 0)) :=
          ((Q.coeff j).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
        cases j with
        | zero => simpa using h1
        | succ m =>
          have h2 : Tendsto (fun l => g l ^ (m + 1)) (𝓝[>] 0) (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero m)] using hg_tend.pow (m + 1)
          simpa using h1.mul h2
      have hsum := tendsto_sum (Finset.range (Q.natDegree + 1)) _ _ hterm
      have hsum_val : (∑ j ∈ Finset.range (Q.natDegree + 1),
          if j = 0 then (Q.coeff 0).eval 0 else 0) = (Q.coeff 0).eval 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
      rwa [hsum_val] at hsum
    have hzero_tend : Tendsto (fun l => evalBiv Q l (g l)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hl₃0] with l hl
        exact (hQ_van l hl).symm)
    have h0eq : (Q.coeff 0).eval 0 = 0 := tendsto_nhds_unique htend hzero_tend
    exact hk₀_ne (hk0.symm ▸ h0eq)
  -- Step 3: Bound the tail `j ≥ k₀` from below and head `j < k₀` by `O(l)`.
  let tailFactor : ℝ → ℝ := fun l =>
    ∑ j ∈ Finset.Ico k₀ (Q.natDegree + 1), (Q.coeff j).eval l * g l ^ (j - k₀)
  have htail_tend : Tendsto tailFactor (𝓝[>] 0) (𝓝 ((Q.coeff k₀).eval 0)) := by
    have hterm : ∀ j ∈ Finset.Ico k₀ (Q.natDegree + 1),
        Tendsto (fun l => (Q.coeff j).eval l * g l ^ (j - k₀)) (𝓝[>] 0)
          (𝓝 (if j = k₀ then (Q.coeff k₀).eval 0 else 0)) := by
      intro j hj
      have hjge : k₀ ≤ j := (Finset.mem_Ico.mp hj).1
      have h1 : Tendsto (fun l => (Q.coeff j).eval l) (𝓝[>] 0) (𝓝 ((Q.coeff j).eval 0)) :=
        ((Q.coeff j).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
      by_cases hjk : j = k₀
      · subst hjk; simpa using h1
      · have hpos : j - k₀ ≠ 0 := by omega
        have h2 : Tendsto (fun l => g l ^ (j - k₀)) (𝓝[>] 0) (𝓝 0) := by
          simpa [zero_pow hpos] using hg_tend.pow (j - k₀)
        simpa [hjk] using h1.mul h2
    have hsum := tendsto_sum (Finset.Ico k₀ (Q.natDegree + 1)) _ _ hterm
    have hsum_val : (∑ j ∈ Finset.Ico k₀ (Q.natDegree + 1),
        if j = k₀ then (Q.coeff k₀).eval 0 else 0) = (Q.coeff k₀).eval 0 := by
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hk₀_le⟩) hnot
    rwa [hsum_val] at hsum
  let c₀ : ℝ := |(Q.coeff k₀).eval 0| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hk₀_ne)
  obtain ⟨δ₁, hδ₁0, hδ₁_spec⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htail_tend) c₀ hc₀_pos
  obtain ⟨δ₂, hδ₂0, hδ₂_spec⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hg_tend) 1 zero_lt_one
  let δ : ℝ := min δ₁ δ₂
  have hδ0 : 0 < δ := lt_min hδ₁0 hδ₂0
  have hδ_spec : ∀ {l : ℝ}, dist l 0 < δ → 0 < l → c₀ ≤ |tailFactor l| ∧ |g l| ≤ 1 := by
    intro l hdist hl0
    have h1 : dist (tailFactor l) ((Q.coeff k₀).eval 0) < c₀ :=
      hδ₁_spec hl0 (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 : dist (g l) 0 < 1 :=
      hδ₂_spec hl0 (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq] at h1
    rw [Real.dist_eq, sub_zero] at h2
    have htri := abs_sub_abs_le_abs_sub ((Q.coeff k₀).eval 0) (tailFactor l)
    rw [abs_sub_comm] at htri
    exact ⟨by dsimp only [c₀] at h1 ⊢; linarith, h2.le⟩
  let lStar : ℝ := min (min l₃ 1) δ
  have hlStar0 : 0 < lStar := lt_min (lt_min hl₃0 zero_lt_one) hδ0
  have hlStar_l₃ : lStar ≤ l₃ := le_trans (min_le_left _ _) (min_le_left _ _)
  -- Bound each `j < k₀` polynomial `|(Q.coeff j).eval l| ≤ B_j * l` on `(0, 1]`.
  let B_head : ℝ := ∑ j ∈ Finset.range k₀,
    ∑ m ∈ Finset.range ((Q.coeff j).divX.natDegree + 1), |((Q.coeff j).divX).coeff m|
  have hB_head_nn : 0 ≤ B_head :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hHead_bound : ∀ l ∈ Set.Ioo 0 lStar,
      |∑ j ∈ Finset.range k₀, (Q.coeff j).eval l * g l ^ j| ≤ B_head * l := by
    intro l hl
    have hl1 : l ≤ 1 := le_trans hl.2.le (le_trans (min_le_left _ _) (min_le_right _ _))
    have hgl1 : |g l| ≤ 1 := by
      have hdist : dist l 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hl.1]
        exact lt_of_lt_of_le hl.2 (min_le_right _ _)
      exact (hδ_spec hdist hl.1).2
    calc |∑ j ∈ Finset.range k₀, (Q.coeff j).eval l * g l ^ j|
        ≤ ∑ j ∈ Finset.range k₀, |(Q.coeff j).eval l * g l ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k₀,
            (∑ m ∈ Finset.range ((Q.coeff j).divX.natDegree + 1),
              |((Q.coeff j).divX).coeff m|) * l := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j < k₀ := Finset.mem_range.mp hj
          have hdiv := Polynomial.divX_mul_X_add (Q.coeff j)
          have hc0 : (Q.coeff j).coeff 0 = 0 :=
            (Polynomial.coeff_zero_eq_eval_zero (Q.coeff j)).trans (hk₀_min j hjk)
          rw [hc0, map_zero, add_zero] at hdiv
          have hev : (Q.coeff j).eval l = ((Q.coeff j).divX).eval l * l := by
            have := congrArg (Polynomial.eval l) hdiv
            simpa [Polynomial.eval_mul, Polynomial.eval_X] using this.symm
          have hdiv_le : |((Q.coeff j).divX).eval l| ≤
              ∑ m ∈ Finset.range ((Q.coeff j).divX.natDegree + 1),
                |((Q.coeff j).divX).coeff m| := by
            rw [Polynomial.eval_eq_sum_range]
            calc |∑ m ∈ Finset.range ((Q.coeff j).divX.natDegree + 1),
                    ((Q.coeff j).divX).coeff m * l ^ m|
                ≤ ∑ m ∈ Finset.range ((Q.coeff j).divX.natDegree + 1),
                    |((Q.coeff j).divX).coeff m * l ^ m| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ m ∈ Finset.range ((Q.coeff j).divX.natDegree + 1),
                    |((Q.coeff j).divX).coeff m| := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  rw [abs_mul, abs_pow, abs_of_pos hl.1]
                  have hlp : l ^ m ≤ 1 := pow_le_one₀ hl.1.le hl1
                  nlinarith [abs_nonneg (((Q.coeff j).divX).coeff m)]
          have hgp : |g l| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hgl1
          rw [hev, abs_mul, abs_mul, abs_pow, abs_of_pos hl.1]
          have hmul1 : |((Q.coeff j).divX).eval l| * l * |g l| ^ j ≤
              |((Q.coeff j).divX).eval l| * l := by
            have hnn : 0 ≤ |((Q.coeff j).divX).eval l| * l := mul_nonneg (abs_nonneg _) hl.1.le
            nlinarith
          exact le_trans hmul1 (mul_le_mul_of_nonneg_right hdiv_le hl.1.le)
      _ = B_head * l := by rw [← Finset.sum_mul]
  let C₀ : ℝ := B_head / c₀ + 1
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ B_head / c₀ := div_nonneg hB_head_nn hc₀_pos.le
    linarith
  let C : ℝ := C₀ ^ ((1 : ℝ) / (k₀ : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hC₀_pos _
  refine ⟨k₀, C, lStar, hk₀_pos, hC_pos, hlStar0, hlStar_l₃, fun l hl => ?_⟩
  have hl_l₃ : l ∈ Set.Ioo 0 l₃ := ⟨hl.1, lt_of_lt_of_le hl.2 hlStar_l₃⟩
  have hsplit : (∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j).eval l * g l ^ j) =
      (∑ j ∈ Finset.range k₀, (Q.coeff j).eval l * g l ^ j) +
      g l ^ k₀ * tailFactor l := by
    have h1 := (Finset.sum_range_add_sum_Ico
      (f := fun j => (Q.coeff j).eval l * g l ^ j)
      (Nat.le_succ_of_le hk₀_le)).symm
    rw [h1]
    congr 1
    dsimp only [tailFactor]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjge : k₀ ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow : g l ^ k₀ * g l ^ (j - k₀) = g l ^ j := by
      rw [← pow_add, Nat.add_sub_of_le hjge]
    calc (Q.coeff j).eval l * g l ^ j
        = (Q.coeff j).eval l * (g l ^ k₀ * g l ^ (j - k₀)) := by rw [hpow]
      _ = g l ^ k₀ * ((Q.coeff j).eval l * g l ^ (j - k₀)) := by ring
  have h0 := hQ_van l hl_l₃
  rw [evalBiv_eq_sum, hsplit] at h0
  have htail_ge : c₀ ≤ |tailFactor l| := by
    have hdist : dist l 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hl.1]
      exact lt_of_lt_of_le hl.2 (min_le_right _ _)
    exact (hδ_spec hdist hl.1).1
  have habs_eq : |g l| ^ k₀ * |tailFactor l| =
      |∑ j ∈ Finset.range k₀, (Q.coeff j).eval l * g l ^ j| := by
    have hneg : g l ^ k₀ * tailFactor l =
        -(∑ j ∈ Finset.range k₀, (Q.coeff j).eval l * g l ^ j) := by linarith
    calc |g l| ^ k₀ * |tailFactor l|
        = |g l ^ k₀ * tailFactor l| := by rw [abs_mul, abs_pow]
      _ = |-(∑ j ∈ Finset.range k₀, (Q.coeff j).eval l * g l ^ j)| := by rw [hneg]
      _ = |∑ j ∈ Finset.range k₀, (Q.coeff j).eval l * g l ^ j| := abs_neg _
  have hpow_le : |g l| ^ k₀ ≤ C₀ * l := by
    have h1 : c₀ * |g l| ^ k₀ ≤ B_head * l := by
      calc c₀ * |g l| ^ k₀ ≤ |tailFactor l| * |g l| ^ k₀ :=
            mul_le_mul_of_nonneg_right htail_ge (pow_nonneg (abs_nonneg _) _)
        _ = |g l| ^ k₀ * |tailFactor l| := mul_comm _ _
        _ = |∑ j ∈ Finset.range k₀, (Q.coeff j).eval l * g l ^ j| := habs_eq
        _ ≤ B_head * l := hHead_bound l hl
    have h2 : |g l| ^ k₀ ≤ (B_head / c₀) * l := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
      linarith
    have h3 : (B_head / c₀) * l ≤ C₀ * l := by
      refine mul_le_mul_of_nonneg_right ?_ hl.1.le
      dsimp only [C₀]; linarith
    exact le_trans h2 h3
  have hk₀_real : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hrpow_le := Real.rpow_le_rpow (pow_nonneg (abs_nonneg (g l)) k₀) hpow_le
    (div_nonneg zero_le_one hk₀_real.le)
  have hlhs_simp : (|g l| ^ k₀) ^ ((1 : ℝ) / (k₀ : ℝ)) = |g l| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    have h1 : (k₀ : ℝ) * (1 / (k₀ : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hk₀_real)
    rw [h1, Real.rpow_one]
  rw [hlhs_simp, Real.mul_rpow hC₀_pos.le hl.1.le] at hrpow_le
  exact hrpow_le

/-- **1D Bounded Continuous Semialgebraic Curve Theorem:**
Every bounded continuous function `f` on `(0, a₀)` with semialgebraic graph admits a finite
limit `c = lim_{l → 0⁺} f(l)` and a fractional-power variation bound
`|f(l₂) - f(l₁)| ≤ C * l₁ ^ (1 / K - 1) * (l₂ - l₁)` for all `0 < l₁ ≤ l₂ ≤ lStar`. -/
theorem semialg_curve_holder_deriv {f : ℝ → ℝ} {a₀ M : ℝ} (ha₀ : 0 < a₀)
    (hGraph : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < a₀ ∧ z 1 = f (z 0)})
    (hBdd : ∀ l ∈ Set.Ioo 0 a₀, |f l| ≤ M)
    (hCont : ContinuousOn f (Set.Ioo 0 a₀)) :
    ∃ (c : ℝ) (K : ℕ) (C lStar : ℝ),
      |c| ≤ M ∧ 1 ≤ K ∧ 0 < C ∧ 0 < lStar ∧ lStar < a₀ ∧
      Tendsto f (𝓝[>] 0) (𝓝 c) ∧
      ∀ l₁ l₂ : ℝ, 0 < l₁ → l₁ ≤ l₂ → l₂ ≤ lStar →
        |f l₂ - f l₁| ≤ C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) * (l₂ - l₁) := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (f (a₀ / 2)))
    (hBdd (a₀ / 2) ⟨by linarith, by linarith⟩)
  obtain ⟨c, hc_abs, hc_tend⟩ := semialg_curve_tendsto ha₀ hGraph hBdd
  obtain ⟨P, l₂, hl₂0, hl₂a, hPdeg, hPvan, hDY_ne, hDeriv⟩ :=
    semialg_curve_hasDerivAt ha₀ hGraph hCont
  -- Define `g l = l * f'(l)` using the explicit rational formula from `P`.
  let g : ℝ → ℝ := fun l =>
    l * (-(evalBiv (derivL P) l (f l)) / evalBiv (derivY P) l (f l))
  -- Show the graph of `g` on `(0, l₂)` is semialgebraic.
  have hGraph_g : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < l₂ ∧ z 1 = g (z 0)} := by
    let p_num : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.X 1 * MvPolynomial.rename (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2)
          (bivToMv (derivY P)) +
        MvPolynomial.X 0 * MvPolynomial.rename (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2)
          (bivToMv (derivL P))
    let e02 : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 2
    have hGraph_lift : IsSemialg {w : Fin 3 → ℝ |
        0 < w 0 ∧ w 0 < a₀ ∧ w 2 = f (w 0)} := by
      -- Pull back `hGraph` along the coordinate projection `w ↦ (w 0, w 2)`.
      have hLift : ∀ {B : Set (Fin 2 → ℝ)}, IsSemialg B →
          IsSemialg {w : Fin 3 → ℝ | (fun i : Fin 2 => w (e02 i)) ∈ B} := by
        intro B hB
        induction hB with
        | polyPos p =>
          convert IsSemialg.polyPos (MvPolynomial.rename e02 p) using 1
          ext w
          simp [MvPolynomial.eval_rename, Function.comp_def]
        | inter _ _ ih1 ih2 => exact IsSemialg.inter ih1 ih2
        | compl _ ih => exact IsSemialg.compl ih
      convert hLift hGraph using 1
      ext w
      simp [e02]
    let A₃ : Set (Fin 3 → ℝ) :=
      {w : Fin 3 → ℝ | 0 < w 0 ∧ w 0 < a₀ ∧ w 2 = f (w 0)} ∩
      {w : Fin 3 → ℝ | 0 < MvPolynomial.eval w (MvPolynomial.C l₂ - MvPolynomial.X 0)} ∩
      {w : Fin 3 → ℝ | MvPolynomial.eval w p_num = 0}
    have hA₃ : IsSemialg A₃ :=
      IsSemialg.inter (IsSemialg.inter hGraph_lift (IsSemialg.polyPos _)) (isSemialg_polyZero _)
    -- Move coordinate `2` to position `0` and project it out with `isSemialg_proj`.
    let rot : Fin 3 ≃ Fin 3 :=
      { toFun := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
        invFun := fun i => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    have hProj := isSemialg_proj (isSemialg_rename rot hA₃)
    convert hProj using 1
    ext z
    simp only [Set.mem_ofPred_eq]
    have hrot0 : ∀ y : ℝ, (Fin.cons (α := fun _ => ℝ) y z) (rot 0) = z 0 := fun _ => rfl
    have hrot1 : ∀ y : ℝ, (Fin.cons (α := fun _ => ℝ) y z) (rot 1) = z 1 := fun _ => rfl
    have hrot2 : ∀ y : ℝ, (Fin.cons (α := fun _ => ℝ) y z) (rot 2) = y := fun _ => rfl
    have hrot_eval : ∀ (y : ℝ) (p : MvPolynomial (Fin 2) ℝ),
        MvPolynomial.eval (fun i => (Fin.cons (α := fun _ => ℝ) y z) (rot i))
          (MvPolynomial.rename e02 p) =
          MvPolynomial.eval (pairVec (z 0) y) p := by
      intro y p
      rw [MvPolynomial.eval_rename]
      have harg : (fun i => (Fin.cons (α := fun _ => ℝ) y z) (rot i)) ∘ e02 = pairVec (z 0) y := by
        funext i
        fin_cases i
        · exact hrot0 y
        · exact hrot2 y
      rw [harg]
    constructor
    · rintro ⟨hz0, hzl2, hzg⟩
      refine ⟨f (z 0), ?_⟩
      simp only [A₃, Set.mem_inter_iff, Set.mem_ofPred_eq, hrot0, hrot2]
      refine ⟨⟨⟨hz0, lt_of_lt_of_le hzl2 hl₂a, trivial⟩, ?_⟩, ?_⟩
      · simp [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, hrot0, sub_pos, hzl2]
      · dsimp only [p_num]
        simp only [map_add, map_mul, MvPolynomial.eval_X, hrot0, hrot1]
        rw [hrot_eval (f (z 0)) (bivToMv (derivY P)),
          hrot_eval (f (z 0)) (bivToMv (derivL P)), eval_bivToMv, eval_bivToMv, hzg]
        dsimp only [g]
        have hne := hDY_ne (z 0) ⟨hz0, hzl2⟩
        field_simp [hne]
        ring
    · rintro ⟨y, hy⟩
      simp only [A₃, Set.mem_inter_iff, Set.mem_ofPred_eq, hrot0, hrot2] at hy
      rcases hy with ⟨⟨⟨hz0, _, hyf⟩, hzl2_raw⟩, hnum⟩
      have hzl2 : z 0 < l₂ := by
        simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, hrot0, sub_pos] at hzl2_raw
        exact hzl2_raw
      refine ⟨hz0, hzl2, ?_⟩
      dsimp only [p_num] at hnum
      simp only [map_add, map_mul, MvPolynomial.eval_X, hrot0, hrot1] at hnum
      rw [hrot_eval y (bivToMv (derivY P)),
        hrot_eval y (bivToMv (derivL P)), eval_bivToMv, eval_bivToMv, hyf] at hnum
      have hne := hDY_ne (z 0) ⟨hz0, hzl2⟩
      dsimp only [g]
      field_simp [hne]
      linarith
  -- Show `g l → 0` as `l → 0⁺` via MVT + log growth contradiction.
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hPos_sa : IsSemialg {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < l₂ ∧ ε / 2 < g (u 0)} := by
      have hSet := IsSemialg.inter hGraph_g
        (IsSemialg.polyPos (MvPolynomial.X 1 - MvPolynomial.C (ε / 2)))
      have hProj := isSemialg_proj_snd hSet
      convert hProj using 1
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, pairVec_zero, pairVec_one,
        map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_pos]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨g (u 0), ⟨h1, h2, rfl⟩, h3⟩
      · rintro ⟨y, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
    have hNeg_sa : IsSemialg {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < l₂ ∧ g (u 0) < -(ε / 2)} := by
      have hSet := IsSemialg.inter hGraph_g
        (IsSemialg.polyPos (MvPolynomial.C (-(ε / 2)) - MvPolynomial.X 1))
      have hProj := isSemialg_proj_snd hSet
      convert hProj using 1
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, pairVec_zero, pairVec_one,
        map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_pos]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨g (u 0), ⟨h1, h2, rfl⟩, h3⟩
      · rintro ⟨y, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
    obtain ⟨δ₁, hδ₁0, hδ₁c⟩ := isSemialg_one_eventually_const hPos_sa
    obtain ⟨δ₂, hδ₂0, hδ₂c⟩ := isSemialg_one_eventually_const hNeg_sa
    have hnot_pos : ∀ l : ℝ, 0 < l → l ≤ min δ₁ (l₂ / 2) → g l ≤ ε / 2 := by
      rcases hδ₁c with htrue | hfalse
      · exfalso
        let b : ℝ := min δ₁ (l₂ / 2)
        have hb0 : 0 < b := lt_min hδ₁0 (by positivity)
        have hb_l₂ : b < l₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        let a : ℝ := b * Real.exp (-((2 * M + 1) / (ε / 2)))
        have ha0 : 0 < a := mul_pos hb0 (Real.exp_pos _)
        have hab : a < b := by
          have hexp : Real.exp (-((2 * M + 1) / (ε / 2))) < 1 :=
            Real.exp_lt_one_iff.mpr (by
              have : 0 < (2 * M + 1) / (ε / 2) := by positivity
              linarith)
          dsimp only [a]
          nlinarith
        let hfn : ℝ → ℝ := f - fun t => (ε / 2) * Real.log t
        have hcont_h : ContinuousOn hfn (Set.Icc a b) := by
          refine (hCont.mono ?_).sub (continuousOn_const.mul ?_)
          · intro t ht
            exact ⟨lt_of_lt_of_le ha0 ht.1,
              lt_of_le_of_lt ht.2 (lt_of_lt_of_le hb_l₂ hl₂a)⟩
          · exact Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le ha0 ht.1)
        have hdiff_h : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ hfn t := fun t ht => by
          have ht_l₂ : t ∈ Set.Ioo 0 l₂ := ⟨lt_trans ha0 ht.1, lt_trans ht.2 hb_l₂⟩
          exact (hDeriv t ht_l₂).differentiableAt.sub
            ((Real.hasDerivAt_log (ne_of_gt ht_l₂.1)).const_mul (ε / 2)).differentiableAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope hfn hab hcont_h
          (fun t ht => (hdiff_h t ht).differentiableWithinAt)
        have hξ_l₂ : ξ ∈ Set.Ioo 0 l₂ := ⟨lt_trans ha0 hξ.1, lt_trans hξ.2 hb_l₂⟩
        have hderiv_ξ : deriv hfn ξ =
            (-(evalBiv (derivL P) ξ (f ξ)) / evalBiv (derivY P) ξ (f ξ)) - (ε / 2) / ξ := by
          have hd1 := hDeriv ξ hξ_l₂
          have hd2 := (Real.hasDerivAt_log (ne_of_gt hξ_l₂.1)).const_mul (ε / 2)
          have hsub := hd1.sub hd2
          simpa [hfn, div_eq_mul_inv] using hsub.deriv
        have hg_gt : ε / 2 < g ξ :=
          (htrue ξ hξ_l₂.1 (le_trans hξ.2.le (min_le_left _ _))).2.2
        have hderiv_pos : 0 < deriv hfn ξ := by
          rw [hderiv_ξ]
          dsimp only [g] at hg_gt
          have hdiv_gt : (ε / 2) / ξ <
              -(evalBiv (derivL P) ξ (f ξ)) / evalBiv (derivY P) ξ (f ξ) := by
            rw [div_lt_iff₀ hξ_l₂.1]; linarith
          linarith
        have hhb_gt : hfn a < hfn b := by
          have hpos : 0 < (hfn b - hfn a) / (b - a) := hslope ▸ hderiv_pos
          have := (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hpos
          linarith
        have hlog : Real.log b - Real.log a = (2 * M + 1) / (ε / 2) := by
          dsimp only [a]
          rw [Real.log_mul (ne_of_gt hb0) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
          ring
        have hfb_fa : f b - f a > 2 * M + 1 := by
          simp only [hfn, Pi.sub_apply] at hhb_gt
          have hmul : (ε / 2) * (Real.log b - Real.log a) = 2 * M + 1 := by
            rw [hlog]; field_simp [ne_of_gt hε]
          linarith
        have hfb := abs_le.mp (hBdd b ⟨hb0, lt_of_lt_of_le hb_l₂ hl₂a⟩)
        have hfa := abs_le.mp (hBdd a ⟨ha0, lt_trans hab (lt_of_lt_of_le hb_l₂ hl₂a)⟩)
        linarith
      · intro l hl0 hl
        by_contra hgt
        push Not at hgt
        exact hfalse l hl0 (le_trans hl (min_le_left _ _))
          ⟨hl0, lt_of_le_of_lt (le_trans hl (min_le_right _ _)) (by linarith), hgt⟩
    have hnot_neg : ∀ l : ℝ, 0 < l → l ≤ min δ₂ (l₂ / 2) → -(ε / 2) ≤ g l := by
      rcases hδ₂c with htrue | hfalse
      · exfalso
        let b : ℝ := min δ₂ (l₂ / 2)
        have hb0 : 0 < b := lt_min hδ₂0 (by positivity)
        have hb_l₂ : b < l₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        let a : ℝ := b * Real.exp (-((2 * M + 1) / (ε / 2)))
        have ha0 : 0 < a := mul_pos hb0 (Real.exp_pos _)
        have hab : a < b := by
          have hexp : Real.exp (-((2 * M + 1) / (ε / 2))) < 1 :=
            Real.exp_lt_one_iff.mpr (by
              have : 0 < (2 * M + 1) / (ε / 2) := by positivity
              linarith)
          dsimp only [a]
          nlinarith
        let hfn : ℝ → ℝ := f + fun t => (ε / 2) * Real.log t
        have hcont_h : ContinuousOn hfn (Set.Icc a b) := by
          refine (hCont.mono ?_).add (continuousOn_const.mul ?_)
          · intro t ht
            exact ⟨lt_of_lt_of_le ha0 ht.1,
              lt_of_le_of_lt ht.2 (lt_of_lt_of_le hb_l₂ hl₂a)⟩
          · exact Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le ha0 ht.1)
        have hdiff_h : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ hfn t := fun t ht => by
          have ht_l₂ : t ∈ Set.Ioo 0 l₂ := ⟨lt_trans ha0 ht.1, lt_trans ht.2 hb_l₂⟩
          exact (hDeriv t ht_l₂).differentiableAt.add
            ((Real.hasDerivAt_log (ne_of_gt ht_l₂.1)).const_mul (ε / 2)).differentiableAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope hfn hab hcont_h
          (fun t ht => (hdiff_h t ht).differentiableWithinAt)
        have hξ_l₂ : ξ ∈ Set.Ioo 0 l₂ := ⟨lt_trans ha0 hξ.1, lt_trans hξ.2 hb_l₂⟩
        have hderiv_ξ : deriv hfn ξ =
            (-(evalBiv (derivL P) ξ (f ξ)) / evalBiv (derivY P) ξ (f ξ)) + (ε / 2) / ξ := by
          have hd1 := hDeriv ξ hξ_l₂
          have hd2 := (Real.hasDerivAt_log (ne_of_gt hξ_l₂.1)).const_mul (ε / 2)
          have hadd := hd1.add hd2
          simpa [hfn, div_eq_mul_inv] using hadd.deriv
        have hg_lt : g ξ < -(ε / 2) :=
          (htrue ξ hξ_l₂.1 (le_trans hξ.2.le (min_le_left _ _))).2.2
        have hderiv_neg : deriv hfn ξ < 0 := by
          rw [hderiv_ξ]
          dsimp only [g] at hg_lt
          have hdiv_lt : -(evalBiv (derivL P) ξ (f ξ)) / evalBiv (derivY P) ξ (f ξ) <
              -((ε / 2) / ξ) := by
            rw [← neg_div, lt_div_iff₀ hξ_l₂.1]; linarith
          linarith
        have hhb_lt : hfn b < hfn a := by
          have hneg : (hfn b - hfn a) / (b - a) < 0 := hslope ▸ hderiv_neg
          have := (div_neg_iff.mp hneg)
          rcases this with ⟨_, hba⟩ | ⟨hnum, _⟩
          · linarith
          · linarith
        have hlog : Real.log b - Real.log a = (2 * M + 1) / (ε / 2) := by
          dsimp only [a]
          rw [Real.log_mul (ne_of_gt hb0) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
          ring
        have hfa_fb : f a - f b > 2 * M + 1 := by
          simp only [hfn, Pi.add_apply] at hhb_lt
          have hmul : (ε / 2) * (Real.log b - Real.log a) = 2 * M + 1 := by
            rw [hlog]; field_simp [ne_of_gt hε]
          linarith
        have hfb := abs_le.mp (hBdd b ⟨hb0, lt_of_lt_of_le hb_l₂ hl₂a⟩)
        have hfa := abs_le.mp (hBdd a ⟨ha0, lt_trans hab (lt_of_lt_of_le hb_l₂ hl₂a)⟩)
        linarith
      · intro l hl0 hl
        by_contra hlt
        push Not at hlt
        exact hfalse l hl0 (le_trans hl (min_le_left _ _))
          ⟨hl0, lt_of_le_of_lt (le_trans hl (min_le_right _ _)) (by linarith), hlt⟩
    let δ := min (min δ₁ δ₂) (l₂ / 2)
    refine ⟨δ, lt_min (lt_min hδ₁0 hδ₂0) (by positivity), fun l hl_pos hdist => ?_⟩
    have hl0 : 0 < l := hl_pos
    have hl_lt : l < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hl0] at hdist
      exact hdist
    have h1 := hnot_pos l hl0
      (le_min (le_trans hl_lt.le (le_trans (min_le_left _ _) (min_le_left _ _)))
        (le_trans hl_lt.le (min_le_right _ _)))
    have h2 := hnot_neg l hl0
      (le_min (le_trans hl_lt.le (le_trans (min_le_left _ _) (min_le_right _ _)))
        (le_trans hl_lt.le (min_le_right _ _)))
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  -- Apply `semialg_curve_exists_poly` and `semialg_vanishing_rpow_bound` to `g`!
  obtain ⟨R, l₃, hl₃0, hl₃_l₂, hRdeg, hRvan⟩ := semialg_curve_exists_poly hl₂0 hGraph_g
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hRdeg; omega
  obtain ⟨K, C, l_raw, hK1, hC0, hl_raw0, hl_raw_le, hg_bound⟩ :=
    semialg_vanishing_rpow_bound hl₃0 hg_tend hR_ne hRvan
  let lStar : ℝ := l_raw / 2
  have hlStar0 : 0 < lStar := half_pos hl_raw0
  have hlStar_lt : lStar < l_raw := half_lt_self hl_raw0
  have hlStar_l₂ : lStar < l₂ := lt_of_lt_of_le hlStar_lt (le_trans hl_raw_le hl₃_l₂)
  have hlStar_a₀ : lStar < a₀ := lt_of_lt_of_le hlStar_l₂ hl₂a
  refine ⟨c, K, C, lStar, hc_abs, hK1, hC0, hlStar0, hlStar_a₀, hc_tend,
    fun l₁ l₂' hl₁0 hle hl₂'_le => ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcont_Icc : ContinuousOn f (Set.Icc l₁ l₂') :=
      hCont.mono fun t ht => ⟨lt_of_lt_of_le hl₁0 ht.1,
        lt_of_le_of_lt ht.2 (lt_of_le_of_lt hl₂'_le hlStar_a₀)⟩
    have hdiff_Ioo : ∀ t ∈ Set.Ioo l₁ l₂',
        DifferentiableWithinAt ℝ f (Set.Ioo l₁ l₂') t := fun t ht =>
      (hDeriv t ⟨lt_trans hl₁0 ht.1,
        lt_of_lt_of_le ht.2
          (le_trans hl₂'_le hlStar_l₂.le)⟩).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hlt hcont_Icc hdiff_Ioo
    have hξ_raw : ξ ∈ Set.Ioo 0 l_raw :=
      ⟨lt_trans hl₁0 hξ.1, lt_of_lt_of_le hξ.2 (le_trans hl₂'_le hlStar_lt.le)⟩
    have hξ_l₂ : ξ ∈ Set.Ioo 0 l₂ :=
      ⟨hξ_raw.1, lt_of_lt_of_le hξ_raw.2 (le_trans hl_raw_le hl₃_l₂)⟩
    have hderiv_ξ : deriv f ξ = g ξ / ξ := by
      rw [(hDeriv ξ hξ_l₂).deriv]
      dsimp only [g]
      field_simp [ne_of_gt hξ_raw.1]
    have hderiv_abs : |deriv f ξ| ≤ C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) := by
      rw [hderiv_ξ, abs_div, abs_of_pos hξ_raw.1]
      have hgb := hg_bound ξ hξ_raw
      have h1 : |g ξ| / ξ ≤ (C * ξ ^ ((1 : ℝ) / (K : ℝ))) / ξ :=
        div_le_div_of_nonneg_right hgb hξ_raw.1.le
      have h2 : (C * ξ ^ ((1 : ℝ) / (K : ℝ))) / ξ = C * ξ ^ ((1 : ℝ) / (K : ℝ) - 1) := by
        rw [Real.rpow_sub hξ_raw.1, Real.rpow_one]
        ring
      have hexp_le : (1 : ℝ) / (K : ℝ) - 1 ≤ 0 := by
        have hKge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have hdiv : (1 : ℝ) / (K : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hKge
        linarith
      have hmono : ξ ^ ((1 : ℝ) / (K : ℝ) - 1) ≤ l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos hl₁0 hξ.1.le hexp_le
      calc |g ξ| / ξ ≤ C * ξ ^ ((1 : ℝ) / (K : ℝ) - 1) := h2 ▸ h1
        _ ≤ C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) := mul_le_mul_of_nonneg_left hmono hC0.le
    have hdiff_eq : f l₂' - f l₁ = deriv f ξ * (l₂' - l₁) := by
      have hsub_ne : l₂' - l₁ ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      have := (eq_div_iff hsub_ne).mp hslope
      exact this.symm
    rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right hderiv_abs (sub_pos.mpr hlt).le

end SemialgCurveTheory

/-! ## Section 3: Application to Shapley's Discounted Value `vLam G` -/

section DiscountedValueCurve

variable {S : Type} [Fintype S] [DecidableEq S]
variable {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Semialgebraicity of the graph `{(l, v_l(s₀)) | 0 < l < 1}` for any finite two-player
zero-sum stochastic game `G` and state `s₀ : S`. -/
theorem isSemialg_vLamReal_graph (G : Game (I := Fin 2) (S := S) A) (s₀ : S) :
    IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < 1 ∧ z 1 = vLamReal G (z 0) s₀} := by
  classical
  -- Enumerate all auxiliary variables `w = (v, x, y)`:
  -- `v : S → ℝ`, `x : (Σ s, A s 0) → ℝ`, `y : (Σ s, A s 1) → ℝ`.
  let VarType := S ⊕ (Σ s : S, A s 0) ⊕ (Σ s : S, A s 1)
  let N := Fintype.card VarType
  let e : VarType ≃ Fin N := Fintype.equivFin VarType
  let varV (s : S) : MvPolynomial (Fin (N + 2)) ℝ :=
    MvPolynomial.X (Fin.castAdd 2 (e (Sum.inl s)))
  let varX (s : S) (a₀ : A s 0) : MvPolynomial (Fin (N + 2)) ℝ :=
    MvPolynomial.X (Fin.castAdd 2 (e (Sum.inr (Sum.inl ⟨s, a₀⟩))))
  let varY (s : S) (a₁ : A s 1) : MvPolynomial (Fin (N + 2)) ℝ :=
    MvPolynomial.X (Fin.castAdd 2 (e (Sum.inr (Sum.inr ⟨s, a₁⟩))))
  let varL : MvPolynomial (Fin (N + 2)) ℝ := MvPolynomial.X (Fin.natAdd N 0)
  let varZ : MvPolynomial (Fin (N + 2)) ℝ := MvPolynomial.X (Fin.natAdd N 1)
  let matPoly (s : S) (a₀ : A s 0) (a₁ : A s 1) : MvPolynomial (Fin (N + 2)) ℝ :=
    varL * MvPolynomial.C ((G.stageGame s).payoff 0 (twoAct a₀ a₁)) +
      (1 - varL) * ∑ s' : S,
        MvPolynomial.C ((G.transition s (twoAct a₀ a₁)).pmf s') * varV s'
  let rowExpPoly (s : S) (a₁ : A s 1) : MvPolynomial (Fin (N + 2)) ℝ :=
    ∑ a₀ : A s 0, varX s a₀ * matPoly s a₀ a₁
  let colExpPoly (s : S) (a₀ : A s 0) : MvPolynomial (Fin (N + 2)) ℝ :=
    ∑ a₁ : A s 1, varY s a₁ * matPoly s a₀ a₁
  let B : Set (Fin (N + 2) → ℝ) :=
    {u | 0 < MvPolynomial.eval u varL} ∩
    {u | 0 < MvPolynomial.eval u (1 - varL)} ∩
    {u | MvPolynomial.eval u (varZ - varV s₀) = 0} ∩
    (⋂ s ∈ (Finset.univ : Finset S), ⋂ a₀ ∈ (Finset.univ : Finset (A s 0)),
      {u | 0 ≤ MvPolynomial.eval u (varX s a₀)}) ∩
    (⋂ s ∈ (Finset.univ : Finset S),
      {u | MvPolynomial.eval u ((∑ a₀ : A s 0, varX s a₀) - 1) = 0}) ∩
    (⋂ s ∈ (Finset.univ : Finset S), ⋂ a₁ ∈ (Finset.univ : Finset (A s 1)),
      {u | 0 ≤ MvPolynomial.eval u (varY s a₁)}) ∩
    (⋂ s ∈ (Finset.univ : Finset S),
      {u | MvPolynomial.eval u ((∑ a₁ : A s 1, varY s a₁) - 1) = 0}) ∩
    (⋂ s ∈ (Finset.univ : Finset S), ⋂ a₁ ∈ (Finset.univ : Finset (A s 1)),
      {u | 0 ≤ MvPolynomial.eval u (rowExpPoly s a₁ - varV s)}) ∩
    (⋂ s ∈ (Finset.univ : Finset S), ⋂ a₀ ∈ (Finset.univ : Finset (A s 0)),
      {u | MvPolynomial.eval u (colExpPoly s a₀ - varV s) ≤ 0})
  have hB : IsSemialg B :=
    IsSemialg.inter
      (IsSemialg.inter
        (IsSemialg.inter
          (IsSemialg.inter
            (IsSemialg.inter
              (IsSemialg.inter
                (IsSemialg.inter
                  (IsSemialg.inter (IsSemialg.polyPos _) (IsSemialg.polyPos _))
                  (isSemialg_polyZero _))
                (isSemialg_biInter _ _ fun _ _ =>
                  isSemialg_biInter _ _ fun _ _ => isSemialg_polyGe _))
              (isSemialg_biInter _ _ fun _ _ => isSemialg_polyZero _))
            (isSemialg_biInter _ _ fun _ _ =>
              isSemialg_biInter _ _ fun _ _ => isSemialg_polyGe _))
          (isSemialg_biInter _ _ fun _ _ => isSemialg_polyZero _))
        (isSemialg_biInter _ _ fun _ _ =>
          isSemialg_biInter _ _ fun _ _ => isSemialg_polyGe _))
      (isSemialg_biInter _ _ fun _ _ =>
        isSemialg_biInter _ _ fun _ _ => isSemialg_polyLe _)
  have hProj := isSemialg_proj_iter N 2 hB
  convert hProj using 1
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz0, hz1, hzv⟩
    let v := vLam G hz0 hz1
    let x := optMix0 G hz0 hz1
    let y := optMix1 G hz0 hz1
    let w : Fin N → ℝ := fun k =>
      match e.symm k with
      | Sum.inl s => v s
      | Sum.inr (Sum.inl ⟨s, a₀⟩) => (x s).pmf a₀
      | Sum.inr (Sum.inr ⟨s, a₁⟩) => (y s).pmf a₁
    have hwV : ∀ s, MvPolynomial.eval (Fin.append w z) (varV s) = v s := fun s => by
      simp [varV, w, Fin.append_left]
    have hwX : ∀ s a₀, MvPolynomial.eval (Fin.append w z) (varX s a₀) = (x s).pmf a₀ :=
      fun s a₀ => by simp [varX, w, Fin.append_left]
    have hwY : ∀ s a₁, MvPolynomial.eval (Fin.append w z) (varY s a₁) = (y s).pmf a₁ :=
      fun s a₁ => by simp [varY, w, Fin.append_left]
    have hwL : MvPolynomial.eval (Fin.append w z) varL = z 0 := by
      simp [varL, Fin.append_right]
    have hwZ : MvPolynomial.eval (Fin.append w z) varZ = z 1 := by
      simp [varZ, Fin.append_right]
    have hwMat : ∀ s a₀ a₁,
        MvPolynomial.eval (Fin.append w z) (matPoly s a₀ a₁) =
          shapleyMatrix G (z 0) v s a₀ a₁ := fun s a₀ a₁ => by
      simp only [matPoly, map_add, map_mul, map_sub, map_one, map_sum, MvPolynomial.eval_C,
        hwL, hwV, shapleyMatrix, FinDist.expect]
    refine ⟨w, ?_⟩
    simp only [B, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, map_sub, map_one, map_sum, hwL, hwZ, hwV, hwX, hwY]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hz0, by linarith⟩, ?_⟩, fun s a₀ => (x s).nonneg a₀⟩,
      fun s => by rw [(x s).sum_one, sub_self]⟩,
      fun s a₁ => (y s).nonneg a₁⟩,
      fun s => by rw [(y s).sum_one, sub_self]⟩,
      fun s a₁ => ?_⟩, fun s a₀ => ?_⟩
    · rw [hzv, vLamReal_eq G hz0 hz1 s₀, sub_self]
    · simp only [rowExpPoly, map_sum, map_mul, hwX, hwMat, sub_nonneg]
      exact optMix0_ge G hz0 hz1 s a₁
    · simp only [colExpPoly, map_sum, map_mul, hwY, hwMat, sub_nonpos]
      exact optMix1_le G hz0 hz1 s a₀
  · rintro ⟨w, hw⟩
    simp only [B, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Set.mem_ofPred_eq] at hw
    rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1_raw⟩, hzv_raw⟩, hxnn⟩, hxsum⟩, hynn⟩, hysum⟩, hrow⟩, hcol⟩
    have hwL : MvPolynomial.eval (Fin.append w z) varL = z 0 := by simp [varL, Fin.append_right]
    have hwZ : MvPolynomial.eval (Fin.append w z) varZ = z 1 := by simp [varZ, Fin.append_right]
    rw [hwL] at hl0
    simp only [map_sub, map_one, hwL, sub_pos] at hl1_raw
    let v : S → ℝ := fun s => MvPolynomial.eval (Fin.append w z) (varV s)
    let x : ∀ s, FinDist (A s 0) := fun s =>
      { pmf := fun a₀ => MvPolynomial.eval (Fin.append w z) (varX s a₀)
        nonneg := fun a₀ => hxnn s a₀
        sum_one := by
          have h := hxsum s
          simp only [map_sub, map_sum, map_one, sub_eq_zero] at h
          exact h }
    let y : ∀ s, FinDist (A s 1) := fun s =>
      { pmf := fun a₁ => MvPolynomial.eval (Fin.append w z) (varY s a₁)
        nonneg := fun a₁ => hynn s a₁
        sum_one := by
          have h := hysum s
          simp only [map_sub, map_sum, map_one, sub_eq_zero] at h
          exact h }
    have hwMat : ∀ s a₀ a₁,
        MvPolynomial.eval (Fin.append w z) (matPoly s a₀ a₁) =
          shapleyMatrix G (z 0) v s a₀ a₁ := fun s a₀ a₁ => by
      simp only [matPoly, map_add, map_mul, map_sub, map_one, map_sum, MvPolynomial.eval_C,
        hwL, shapleyMatrix, FinDist.expect, v]
    have hfix : shapleyOp G (z 0) v = v := by
      funext s
      refine matrixVal_eq_of_isSaddlePoint (x := x s) (y := y s) ⟨fun a₁ => ?_, fun a₀ => ?_⟩
      · have h := hrow s a₁
        simp only [rowExpPoly, map_sub, map_sum, map_mul, hwMat, sub_nonneg] at h
        exact h
      · have h := hcol s a₀
        simp only [colExpPoly, map_sub, map_sum, map_mul, hwMat, sub_nonpos] at h
        exact h
    have hv_eq : v = vLam G hl0 hl1_raw := vLam_eq_of_fixed G hl0 hl1_raw hfix
    refine ⟨hl0, hl1_raw, ?_⟩
    simp only [map_sub, hwZ, sub_eq_zero] at hzv_raw
    rw [vLamReal_eq G hl0 hl1_raw s₀, ← hv_eq]
    exact hzv_raw

/-- **Uniform Discounted-Value Limit & Fractional-Power Variation Bound:**
For every finite two-player zero-sum stochastic game `G`, there exist a limiting value vector
`v₀ : S → ℝ`, an integer `K ≥ 1`, constants `C > 0` and `lStar ∈ (0, 1)` such that:
1. `|v₀ s| ≤ G.payoffBound` for all `s : S`,
2. `v_λ(s) → v₀(s)` as `λ → 0⁺` for all `s : S`,
3. `|v_{l₂}(s) - v_{l₁}(s)| ≤ C * l₁ ^ (1 / K - 1) * (l₂ - l₁)` for all `s : S` and
   all `0 < l₁ ≤ l₂ ≤ lStar`. -/
theorem exists_vLam_limit_and_variation (G : Game (I := Fin 2) (S := S) A) :
    ∃ (v₀ : S → ℝ) (K : ℕ) (C lStar : ℝ),
      1 ≤ K ∧ 0 < C ∧ 0 < lStar ∧ lStar < 1 ∧
      (∀ s, |v₀ s| ≤ G.payoffBound) ∧
      (∀ s, Tendsto (fun l => vLamReal G l s) (𝓝[>] 0) (𝓝 (v₀ s))) ∧
      (∀ s : S, ∀ l₁ l₂ : ℝ, 0 < l₁ → l₁ ≤ l₂ → l₂ ≤ lStar →
        |vLamReal G l₂ s - vLamReal G l₁ s| ≤ C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) * (l₂ - l₁)) := by
  classical
  have hper : ∀ s : S,
      ∃ (c : ℝ) (K : ℕ) (C lStar : ℝ),
        |c| ≤ G.payoffBound ∧ 1 ≤ K ∧ 0 < C ∧ 0 < lStar ∧ lStar < 1 ∧
        Tendsto (fun l => vLamReal G l s) (𝓝[>] 0) (𝓝 c) ∧
        ∀ l₁ l₂ : ℝ, 0 < l₁ → l₁ ≤ l₂ → l₂ ≤ lStar →
          |vLamReal G l₂ s - vLamReal G l₁ s| ≤ C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) * (l₂ - l₁) := by
    intro s
    exact semialg_curve_holder_deriv zero_lt_one (isSemialg_vLamReal_graph G s)
      (fun l hl => by rw [vLamReal_eq G hl.1 hl.2 s]; exact abs_vLam_le G hl.1 hl.2 s)
      (continuousOn_vLamReal G s)
  choose v₀ Ks Cs ls hBdd hK1 hC0 hl0 hl1 hTend hVar using hper
  by_cases hSne : Nonempty S
  · let K : ℕ := Finset.univ.sup' Finset.univ_nonempty Ks
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty Cs
    let lStar : ℝ := Finset.univ.inf' Finset.univ_nonempty ls
    let s₀ : S := Classical.arbitrary S
    have hK_ge1 : 1 ≤ K := le_trans (hK1 s₀) (Finset.le_sup' Ks (Finset.mem_univ s₀))
    have hC_pos : 0 < C := lt_of_lt_of_le (hC0 s₀) (Finset.le_sup' Cs (Finset.mem_univ s₀))
    have hlStar0 : 0 < lStar := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ => hl0 s
    have hlStar1 : lStar < 1 := lt_of_le_of_lt (Finset.inf'_le ls (Finset.mem_univ s₀)) (hl1 s₀)
    refine ⟨v₀, K, C, lStar, hK_ge1, hC_pos, hlStar0, hlStar1, hBdd, hTend,
      fun s l₁ l₂ hl₁0 hle hl₂_le => ?_⟩
    have hl₂_ls : l₂ ≤ ls s := le_trans hl₂_le (Finset.inf'_le ls (Finset.mem_univ s))
    have hbound := hVar s l₁ l₂ hl₁0 hle hl₂_ls
    have hKs_le : (Ks s : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (Finset.le_sup' Ks (Finset.mem_univ s))
    have hKs_pos : (0 : ℝ) < (Ks s : ℝ) := by exact_mod_cast (by have := hK1 s; omega : 0 < Ks s)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hexp_le : (1 : ℝ) / (K : ℝ) - 1 ≤ (1 : ℝ) / (Ks s : ℝ) - 1 := by
      have h1 : (1 : ℝ) / (K : ℝ) ≤ (1 : ℝ) / (Ks s : ℝ) :=
        one_div_le_one_div_of_le hKs_pos hKs_le
      linarith
    have hl₁_lt1 : l₁ < 1 := lt_of_le_of_lt (le_trans hle hl₂_le) hlStar1
    have hrpow_le : l₁ ^ ((1 : ℝ) / (Ks s : ℝ) - 1) ≤ l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hl₁0 hl₁_lt1.le hexp_le
    have hCs_le : Cs s ≤ C := Finset.le_sup' Cs (Finset.mem_univ s)
    have hCmul : Cs s * l₁ ^ ((1 : ℝ) / (Ks s : ℝ) - 1) ≤ C * l₁ ^ ((1 : ℝ) / (K : ℝ) - 1) :=
      mul_le_mul hCs_le hrpow_le (Real.rpow_nonneg hl₁0.le _) hC_pos.le
    exact le_trans hbound (mul_le_mul_of_nonneg_right hCmul (sub_nonneg.mpr hle))
  · refine ⟨v₀, 1, 1, 1 / 2, le_rfl, zero_lt_one, by norm_num, by norm_num,
      fun s => (hSne ⟨s⟩).elim, fun s => (hSne ⟨s⟩).elim, fun s => (hSne ⟨s⟩).elim⟩

end DiscountedValueCurve

end Uniform.Phase11.SemialgCurve
