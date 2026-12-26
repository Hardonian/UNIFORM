/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Self-Contained Simplicial Brouwer Degree on `ℝ^d`

Constructs the integer-valued Brouwer topological degree `brouwerDeg f Ω : ℤ` for bounded open
sets `Ω ⊆ (Fin d → ℝ)` and continuous maps `f : (Fin d → ℝ) → (Fin d → ℝ)` nonvanishing on
`frontier Ω`, using the Freudenthal--Kuhn simplicial triangulation and exact algebraic perturbation
`p(ε) = (ε, ε^2, ..., ε^d)`.

No measure theory, Sard's theorem, or singular homology is required: every step reduces to
finite linear algebra (`Matrix.det`, Cramer's rule) and exact face-pairing cancellation on the
`(d + 1)`-dimensional Kuhn prism.

## Main Theorems

* `brouwerDeg_empty` : `brouwerDeg f ∅ = 0`.
* `brouwerDeg_sub_const` : `x* ∈ Ω → brouwerDeg (fun u => u - x*) Ω = 1`.
* `exists_zero_of_brouwerDeg_ne_zero` : `brouwerDeg f Ω ≠ 0 → ∃ x ∈ Ω, f x = 0`.
* `brouwerDeg_homotopy_invariant` : invariance under continuous boundary-nonvanishing homotopies
  on `[0, 1] × closure Ω`.
* `brouwerDeg_add_excision` : finite additivity and excision across disjoint open subsets
  `Ω₁, Ω₂ ⊆ Ω` containing all zeros of `f` in `closure Ω`.
-/

@[expose] public noncomputable section

open Finset Matrix Polynomial

namespace Uniform.Frontier.Cardozo

/-! ## 1. Algebraic Perturbation & Generic Position -/

section AlgebraicPerturbation

/-- The algebraic perturbation curve `p(ε) = (ε, ε^2, ..., ε^d)` in `ℝ^d`. -/
def perturbVec (d : ℕ) (ε : ℝ) : Fin d → ℝ :=
  fun i => ε ^ (i.1 + 1)

/-- For a univariate real polynomial `q`, `polyPosZeroPlus q` holds iff `q` is strictly positive
on `(0, ε₀)` for some `ε₀ > 0`. -/
def polyPosZeroPlus (q : Polynomial ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → 0 < q.eval ε

/-- Any nonzero real polynomial has a constant strict sign on `(0, ε₀)` for some `ε₀ > 0`. -/
lemma poly_ne_zero_eventually_ne_zero_zeroPlus (q : Polynomial ℝ) (hq : q ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → q.eval ε ≠ 0 := by
  classical
  let posRoots : Finset ℝ := q.roots.toFinset.filter (0 < ·)
  by_cases hne : posRoots.Nonempty
  · refine ⟨posRoots.min' hne, ?_, fun ε hε hlt h0 => ?_⟩
    · exact (Finset.mem_filter.mp (posRoots.min'_mem hne)).2
    · have hmem : ε ∈ posRoots :=
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0), hε⟩
      exact absurd hlt (not_lt.mpr (Finset.min'_le posRoots ε hmem))
  · refine ⟨1, zero_lt_one, fun ε hε _ h0 => ?_⟩
    have hmem : ε ∈ posRoots :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0), hε⟩
    exact hne ⟨ε, hmem⟩

/-- For a nonzero polynomial `q`, either `q > 0` on some `(0, ε₀)` or `q < 0` on some `(0, ε₀)`. -/
lemma poly_sign_const_zeroPlus (q : Polynomial ℝ) (hq : q ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ((∀ ε : ℝ, 0 < ε → ε < ε₀ → 0 < q.eval ε) ∨
       (∀ ε : ℝ, 0 < ε → ε < ε₀ → q.eval ε < 0)) := by
  obtain ⟨ε₀, hε₀, hno⟩ := poly_ne_zero_eventually_ne_zero_zeroPlus q hq
  refine ⟨ε₀, hε₀, ?_⟩
  have hmid_pos : 0 < ε₀ / 2 := by linarith
  have hmid_lt : ε₀ / 2 < ε₀ := by linarith
  rcases lt_or_gt_of_ne (hno (ε₀ / 2) hmid_pos hmid_lt) with hneg | hpos
  · right
    intro ε hε hlt
    by_contra hge
    have hge' : 0 ≤ q.eval ε := not_lt.mp hge
    have hpos' : 0 < q.eval ε := lt_of_le_of_ne hge' (Ne.symm (hno ε hε hlt))
    rcases le_total ε (ε₀ / 2) with hle | hle
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle q.continuous.continuousOn
        ⟨le_of_lt hneg, le_of_lt hpos'⟩
      exact hno c (lt_of_lt_of_le hε hc.1) (lt_of_le_of_lt hc.2 hmid_lt) hc0
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle q.continuous.continuousOn
        ⟨le_of_lt hneg, le_of_lt hpos'⟩
      exact hno c (lt_of_lt_of_le hmid_pos hc.1) (lt_of_le_of_lt hc.2 hlt) hc0
  · left
    intro ε hε hlt
    by_contra hle
    have hneg' : q.eval ε < 0 := lt_of_le_of_ne (not_lt.mp hle) (hno ε hε hlt)
    rcases le_total ε (ε₀ / 2) with hle | hle
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle q.continuous.continuousOn
        ⟨le_of_lt hneg', le_of_lt hpos⟩
      exact hno c (lt_of_lt_of_le hε hc.1) (lt_of_le_of_lt hc.2 hmid_lt) hc0
    · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle q.continuous.continuousOn
        ⟨le_of_lt hneg', le_of_lt hpos⟩
      exact hno c (lt_of_lt_of_le hmid_pos hc.1) (lt_of_le_of_lt hc.2 hlt) hc0

/-- Any nontrivial linear combination of `1, ε, ε^2, ..., ε^d` is a nonzero polynomial. -/
lemma perturb_linear_poly_ne_zero {d : ℕ} (c : ℝ) (α : Fin d → ℝ) (hα : α ≠ 0) :
    (Polynomial.C c + ∑ i : Fin d, Polynomial.C (α i) * Polynomial.X ^ (i.1 + 1)) ≠ 0 := by
  intro h0
  apply hα
  funext i
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff (i.1 + 1)) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add] at hc
  rw [← Polynomial.lcoeff_apply, map_sum] at hc
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hji
    have hne : i.1 ≠ j.1 := fun heq => hji (Fin.ext heq).symm
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Evaluate the perturbation polynomial `C c + ∑ α_i X^(i+1)` at `ε`. -/
lemma eval_perturb_linear_poly {d : ℕ} (c : ℝ) (α : Fin d → ℝ) (ε : ℝ) :
    (Polynomial.C c + ∑ i : Fin d, Polynomial.C (α i) * Polynomial.X ^ (i.1 + 1)).eval ε =
      c + ∑ i : Fin d, α i * perturbVec d ε i := by
  have hsum : (∑ i : Fin d, Polynomial.C (α i) * Polynomial.X ^ (i.1 + 1)).eval ε =
      ∑ i : Fin d, α i * perturbVec d ε i := by
    have h1 := map_sum (Polynomial.evalRingHom ε) (fun i : Fin d => Polynomial.C (α i) * Polynomial.X ^ (i.1 + 1)) Finset.univ
    simpa [Polynomial.coe_evalRingHom, perturbVec] using h1
  rw [Polynomial.eval_add, Polynomial.eval_C, hsum]

/-- The `(d + 1) × (d + 1)` homogeneous simplex matrix of `d + 1` points `w : Fin (d + 1) → Fin d → ℝ`:
row `0` is all ones, and rows `1 .. d` hold the coordinates of `w j`. -/
def homMat {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j => Fin.cases (1 : ℝ) (fun r => w j r) i

/-- Determinant of the homogeneous simplex matrix equals the edge-difference determinant
`det [w (k+1) - w 0]_{k : Fin d}`. -/
def edgeMat {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun r k => w k.succ r - w 0 r

lemma det_homMat_eq_det_edgeMat {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) :
    (homMat w).det = (edgeMat w).det := by
  -- Subtract column `0` from every column `j ≠ 0`: this preserves `det` and turns row `0`
  -- into `(1, 0, ..., 0)` and the bottom-right `d × d` block into `edgeMat w`!
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun i j => if j = 0 then homMat w i 0 else homMat w i j - homMat w i 0
  have hdet_eq : (homMat w).det = M.det := by
    -- Build `M` from `homMat w` by multiplying on the right by the unit upper-triangular matrix
    -- `U` with `U 0 j = -1` for `j ≠ 0`, `U j j = 1`, `0` otherwise.
    let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun a b => if a = b then 1 else if a = 0 then -1 else 0
    have hMU : homMat w * U = M := by
      ext i j
      rw [Matrix.mul_apply]
      dsimp only [M, U]
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceIte]
        have hsum : ∑ k : Fin (d + 1), homMat w i k *
            (if k = j then (1 : ℝ) else if k = 0 then -1 else 0) =
            homMat w i j * 1 + homMat w i 0 * (-1) := by
          have hpair : ({j, (0 : Fin (d + 1))} : Finset (Fin (d + 1))) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hpair]
          · rw [Finset.sum_pair hj]
            simp [Ne.symm hj]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [hk.1, hk.2]
        rw [hsum]; ring
    have hU_tri : Matrix.BlockTriangular U id := by
      intro a b hab
      have hne : a ≠ b := ne_of_gt hab
      have ha0 : a ≠ 0 := by intro h0; subst h0; exact not_lt_of_ge (Fin.zero_le b) hab
      simp [U, hne, ha0]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      refine Finset.prod_eq_one fun a _ => ?_
      simp [U]
    rw [← hMU, Matrix.det_mul, hU_det, mul_one]
  rw [hdet_eq, Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, M, ↓reduceIte, homMat, Fin.cases_zero]
    congr 1
    ext r k
    simp [Matrix.submatrix, Fin.succAbove_zero, homMat, edgeMat, Fin.succ_ne_zero]
  · intro j _ hj
    simp [M, hj, homMat]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For `w : Fin (d + 1) → Fin d → ℝ` and target `v : Fin d → ℝ`, the homogeneous column vector
`(1, v_0, ..., v_{d-1})`. -/
def homVec {d : ℕ} (v : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cases (1 : ℝ) v

/-- `homMat w *ᵥ λ = homVec v` iff `∑ λ_j = 1` and `∑ λ_j w_j = v`. -/
lemma homMat_mulVec_eq_iff {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ)
    (lam : Fin (d + 1) → ℝ) (v : Fin d → ℝ) :
    (homMat w).mulVec lam = homVec v ↔
      (∑ j : Fin (d + 1), lam j = 1) ∧ ∀ r : Fin d, ∑ j : Fin (d + 1), w j r * lam j = v r := by
  constructor
  · intro h
    constructor
    · have h0 := congrFun h 0
      simpa [Matrix.mulVec, dotProduct, homMat, homVec] using h0
    · intro r
      have hr := congrFun h r.succ
      simpa [Matrix.mulVec, dotProduct, homMat, homVec] using hr
  · rintro ⟨h1, h2⟩
    funext i
    cases i using Fin.cases with
    | zero => simpa [Matrix.mulVec, dotProduct, homMat, homVec] using h1
    | succ r => simpa [Matrix.mulVec, dotProduct, homMat, homVec] using h2 r

/-- The barycentric coordinate polynomial `q_k(ε) = ((homMat w)⁻¹ *ᵥ homVec (perturbVec d ε)) k`
when `(homMat w).det ≠ 0`. -/
def baryPoly {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) (k : Fin (d + 1)) : Polynomial ℝ :=
  let M_inv := (homMat w)⁻¹
  Polynomial.C (M_inv k 0) +
    ∑ r : Fin d, Polynomial.C (M_inv k r.succ) * Polynomial.X ^ (r.1 + 1)

lemma eval_baryPoly {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) (k : Fin (d + 1)) (ε : ℝ) :
    (baryPoly w k).eval ε = ((homMat w)⁻¹.mulVec (homVec (perturbVec d ε))) k := by
  unfold baryPoly
  rw [eval_perturb_linear_poly]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, homVec, Fin.cases_zero, Fin.cases_succ,
    mul_one]

/-- Key algebraic nondegeneracy lemma: whenever `(homMat w).det ≠ 0` and `d ≥ 1`, every
barycentric polynomial `baryPoly w k` is nonzero! (For `d = 0`, `baryPoly w 0 = 1 ≠ 0` too!) -/
lemma baryPoly_ne_zero {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) (hdet : (homMat w).det ≠ 0)
    (k : Fin (d + 1)) : baryPoly w k ≠ 0 := by
  have hunit : IsUnit (homMat w).det := isUnit_iff_ne_zero.mpr hdet
  have hinv_mul : (homMat w)⁻¹ * homMat w = 1 := Matrix.nonsing_inv_mul _ hunit
  by_cases hd : d = 0
  · subst hd
    intro h0
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff 0) h0
    simp only [baryPoly, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero] at hc
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    have h1 := congrFun (congrFun hinv_mul 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single (0 : Fin 1)] at h1
    · simp [homMat, hc] at h1
    · intro j _ hj; exact absurd (Fin.ext (by omega) : j = 0) hj
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- For `d ≥ 1`, the row `(M_inv k r.succ)_{r : Fin d}` cannot be identically zero,
    -- because otherwise `(M_inv * homMat w) k j = M_inv k 0 * 1` would be independent of `j`,
    -- impossible since `Fin (d + 1)` has at least two elements (`0 ≠ 1`) while `I_k` has a `1` and a `0`!
    apply perturb_linear_poly_ne_zero
    intro hrow
    have hzero : ∀ r : Fin d, (homMat w)⁻¹ k r.succ = 0 := fun r => congrFun hrow r
    have hconst : ∀ j : Fin (d + 1), ((homMat w)⁻¹ * homMat w) k j = (homMat w)⁻¹ k 0 := by
      intro j
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, homMat, Fin.cases_zero, Fin.cases_succ,
        mul_one, hzero, zero_mul, Finset.sum_const_zero, add_zero]
    have h1 := hconst k
    rw [hinv_mul, Matrix.one_apply_eq] at h1
    have hother : ∃ j : Fin (d + 1), j ≠ k := by
      by_cases hk0 : k = 0
      · exact ⟨⟨1, by omega⟩, by subst hk0; intro h; have := congrArg Fin.val h; simp at this⟩
      · exact ⟨0, Ne.symm hk0⟩
    obtain ⟨j, hjk⟩ := hother
    have h2 := hconst j
    rw [hinv_mul, Matrix.one_apply_ne (Ne.symm hjk)] at h2
    linarith

/-- If `(homMat w).det = 0`, then for all sufficiently small `ε > 0`, `perturbVec d ε` is NOT
in the affine hull of `{w 0, ..., w d}`. -/
lemma perturbVec_not_in_affineHull_of_det_zero {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ)
    (hdet : (homMat w).det = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ¬ ∃ lam : Fin (d + 1) → ℝ, (homMat w).mulVec lam = homVec (perturbVec d ε) := by
  -- Since `det (homMat w) = 0`, its transpose has a nontrivial kernel vector `u : Fin (d + 1) → ℝ`:
  -- `u ⬝ᵥ col_j = 0` for all `j`, i.e., `u 0 + ∑ r, u r.succ * w j r = 0`.
  have hdetT : (homMat w)ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  -- Note `α := fun r => u r.succ` must be nonzero! (Otherwise `u 0 * 1 = 0`, so `u = 0`!)
  let α : Fin d → ℝ := fun r => u r.succ
  have hα_ne : α ≠ 0 := by
    intro hα0
    apply hu_ne
    funext i
    cases i using Fin.cases with
    | zero =>
      have h0 := congrFun hu_ker 0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ, homMat,
        Fin.cases_zero, Fin.cases_succ, one_mul, Pi.zero_apply] at h0
      have hsum0 : ∑ r : Fin d, w 0 r * u r.succ = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have hr : u r.succ = 0 := congrFun hα0 r
          rw [hr, mul_zero]
      change u 0 = 0
      linarith
    | succ r => exact congrFun hα0 r
  let q : Polynomial ℝ :=
    Polynomial.C (u 0) + ∑ r : Fin d, Polynomial.C (α r) * Polynomial.X ^ (r.1 + 1)
  have hq_ne : q ≠ 0 := perturb_linear_poly_ne_zero (u 0) α hα_ne
  obtain ⟨ε₀, hε₀, hq_nz⟩ := poly_ne_zero_eventually_ne_zero_zeroPlus q hq_ne
  refine ⟨ε₀, hε₀, fun ε hε hlt ⟨lam, hlam⟩ => ?_⟩
  have hdot : u ⬝ᵥ homVec (perturbVec d ε) = 0 := by
    rw [← hlam, dotProduct_mulVec, ← Matrix.mulVec_transpose, hu_ker, zero_dotProduct]
  have hev : q.eval ε = u ⬝ᵥ homVec (perturbVec d ε) := by
    rw [eval_perturb_linear_poly]
    simp only [dotProduct, Fin.sum_univ_succ, homVec, Fin.cases_zero, Fin.cases_succ, mul_one, α]
  exact hq_nz ε hε hlt (hev.trans hdot)

/-- Signed integer orientation of a real number (`-1`, `0`, or `+1`). -/
def sgnZ (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

lemma sgnZ_neg (x : ℝ) : sgnZ (-x) = -sgnZ x := by
  unfold sgnZ
  split_ifs <;> linarith

lemma sgnZ_mul (x y : ℝ) : sgnZ (x * y) = sgnZ x * sgnZ y := by
  unfold sgnZ
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [mul_pos_of_neg_of_neg hx hy, not_lt.mpr (le_of_lt hx), not_lt.mpr (le_of_lt hy), hx, hy]
  · simp
  · simp [mul_neg_of_neg_of_pos hx hy, not_lt.mpr (le_of_lt hx), hx, hy,
      not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hx hy))]
  · simp
  · simp
  · simp
  · simp [mul_neg_of_pos_of_neg hx hy, not_lt.mpr (le_of_lt hy), hx, hy,
      not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hx hy))]
  · simp
  · simp [mul_pos hx hy, hx, hy]

/-- Local simplex degree of an ordered `(d + 1)`-tuple of target values `w : Fin (d + 1) → Fin d → ℝ`
at the algebraic perturbation `p(0⁺)`: equals `sgnZ (det (homMat w))` if `det ≠ 0` and all
barycentric polynomials are positive on `(0, ε₀)`, and `0` otherwise. -/
def simplexValDeg {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) : ℤ := by
  classical
  exact if (homMat w).det ≠ 0 ∧ ∀ k : Fin (d + 1), polyPosZeroPlus (baryPoly w k) then
    sgnZ (homMat w).det
  else 0

/-- For any `w : Fin (d + 1) → Fin d → ℝ`, there exists `ε₀ > 0` such that for EVERY `0 < ε < ε₀`,
`simplexValDeg w` equals `sgnZ (det (homMat w))` if `perturbVec d ε` is a strict convex combination
of `w`, and `0` otherwise (and `perturbVec d ε` NEVER lies on a degenerate or boundary face!). -/
lemma simplexValDeg_eq_eventually {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ lam : Fin (d + 1) → ℝ, (homMat w).mulVec lam = homVec (perturbVec d ε) →
        ∀ k : Fin (d + 1), lam k ≠ 0) ∧
      simplexValDeg w =
        (by classical exact if ∃ lam : Fin (d + 1) → ℝ,
            (homMat w).mulVec lam = homVec (perturbVec d ε) ∧ ∀ k, 0 < lam k then
          sgnZ (homMat w).det
        else 0) := by
  classical
  by_cases hdet : (homMat w).det = 0
  · obtain ⟨ε₀, hε₀, hno⟩ := perturbVec_not_in_affineHull_of_det_zero w hdet
    refine ⟨ε₀, hε₀, fun ε hε hlt => ⟨fun lam hlam => absurd ⟨lam, hlam⟩ (hno ε hε hlt), ?_⟩⟩
    have hnot : ¬ ∃ lam : Fin (d + 1) → ℝ,
        (homMat w).mulVec lam = homVec (perturbVec d ε) ∧ ∀ k, 0 < lam k :=
      fun ⟨lam, hlam, _⟩ => hno ε hε hlt ⟨lam, hlam⟩
    simp [simplexValDeg, hdet, hnot]
  · have hunit : IsUnit (homMat w).det := isUnit_iff_ne_zero.mpr hdet
    have hsign : ∀ k : Fin (d + 1), ∃ εk : ℝ, 0 < εk ∧
        ((∀ ε, 0 < ε → ε < εk → 0 < (baryPoly w k).eval ε) ∨
         (∀ ε, 0 < ε → ε < εk → (baryPoly w k).eval ε < 0)) :=
      fun k => poly_sign_const_zeroPlus (baryPoly w k) (baryPoly_ne_zero w hdet k)
    choose εf hεf_pos hεf_sign using hsign
    let ε₀ : ℝ := (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty εf
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun k _ => hεf_pos k
    have hε₀_le : ∀ k : Fin (d + 1), ε₀ ≤ εf k := fun k => Finset.inf'_le εf (Finset.mem_univ k)
    refine ⟨ε₀, hε₀_pos, fun ε hε hlt => ?_⟩
    have huniq : ∀ lam : Fin (d + 1) → ℝ, (homMat w).mulVec lam = homVec (perturbVec d ε) →
        lam = (homMat w)⁻¹.mulVec (homVec (perturbVec d ε)) := by
      intro lam hlam
      have := congrArg (homMat w)⁻¹.mulVec hlam
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at this
    have hsol : (homMat w).mulVec ((homMat w)⁻¹.mulVec (homVec (perturbVec d ε))) =
        homVec (perturbVec d ε) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    constructor
    · intro lam hlam k
      rw [huniq lam hlam, ← eval_baryPoly]
      rcases hεf_sign k with hpos | hneg
      · exact ne_of_gt (hpos ε hε (lt_of_lt_of_le hlt (hε₀_le k)))
      · exact ne_of_lt (hneg ε hε (lt_of_lt_of_le hlt (hε₀_le k)))
    · have hiff : (∀ k : Fin (d + 1), polyPosZeroPlus (baryPoly w k)) ↔
          (∃ lam : Fin (d + 1) → ℝ,
            (homMat w).mulVec lam = homVec (perturbVec d ε) ∧ ∀ k, 0 < lam k) := by
        constructor
        · intro hall
          refine ⟨(homMat w)⁻¹.mulVec (homVec (perturbVec d ε)), hsol, fun k => ?_⟩
          rw [← eval_baryPoly]
          rcases hεf_sign k with hpos | hneg
          · exact hpos ε hε (lt_of_lt_of_le hlt (hε₀_le k))
          · obtain ⟨δ, hδ, hpos⟩ := hall k
            let t := min δ (εf k) / 2
            have ht_pos : 0 < t := div_pos (lt_min hδ (hεf_pos k)) zero_lt_two
            have ht1 : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ (hεf_pos k))) (min_le_left _ _)
            have ht2 : t < εf k := lt_of_lt_of_le (half_lt_self (lt_min hδ (hεf_pos k))) (min_le_right _ _)
            linarith [hpos t ht_pos ht1, hneg t ht_pos ht2]
        · rintro ⟨lam, hlam, hpos⟩ k
          rw [huniq lam hlam] at hpos
          have hkpos : 0 < (baryPoly w k).eval ε := by rw [eval_baryPoly]; exact hpos k
          rcases hεf_sign k with hpos' | hneg'
          · exact ⟨εf k, hεf_pos k, hpos'⟩
          · linarith [hneg' ε hε (lt_of_lt_of_le hlt (hε₀_le k))]
      unfold simplexValDeg
      simp only [hdet, ne_eq, not_false_eq_true, true_and, hiff]

end AlgebraicPerturbation

/-! ## 2. Fundamental Boundary-Zero Lemma (Cramer's Rule on a `(d + 1)`-Simplex) -/

section BoundaryZero

/-- Given `W : Fin (d + 2) → Fin d → ℝ` and a face index `r : Fin (d + 2)`, delete vertex `r`
while preserving order. -/
def faceVals {d : ℕ} (W : Fin (d + 2) → Fin d → ℝ) (r : Fin (d + 2)) : Fin (d + 1) → Fin d → ℝ :=
  fun j => W (r.succAbove j)

/-- The `(d + 1) × (d + 2)` homogeneous matrix of `W : Fin (d + 2) → Fin d → ℝ` relative to `v`:
row `0` is all `1`s, rows `1 .. d` are `W j - v`. -/
def fullHomMat {d : ℕ} (W : Fin (d + 2) → Fin d → ℝ) (v : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 2)) ℝ :=
  fun i j => Fin.cases (1 : ℝ) (fun r => W j r - v r) i

/-- Deleting column `r` from `fullHomMat W v` has the SAME determinant as `homMat (faceVals W r)`! -/
lemma det_submatrix_fullHomMat {d : ℕ} (W : Fin (d + 2) → Fin d → ℝ) (v : Fin d → ℝ)
    (r : Fin (d + 2)) :
    ((fullHomMat W v).submatrix id r.succAbove).det = (homMat (faceVals W r)).det := by
  -- Subtract `v k` times row `0` from row `k.succ`: left-multiply by unit lower-triangular `L'`!
  let L' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun a b => if a = b then 1 else Fin.cases 0 (fun k => if b = 0 then -v k else 0) a
  have hLM : L' * homMat (faceVals W r) = (fullHomMat W v).submatrix id r.succAbove := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id_eq, fullHomMat, homMat, faceVals]
    cases i using Fin.cases with
    | zero =>
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp [L']
      · intro k _ hk; simp [L', Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k =>
      have hne : k.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero k
      have hpair : ({k.succ, (0 : Fin (d + 1))} : Finset (Fin (d + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hne]
        simp only [L', ↓reduceIte, Fin.cases_succ, Fin.cases_zero, hne, one_mul, mul_one]
        ring
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [L', Ne.symm hm.1, hm.2]
  have hL'_det : L'.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L' (fun i j hij => by
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := by intro h0; subst h0; exact not_lt_of_ge (Fin.zero_le i) hij
      cases i using Fin.cases with
      | zero => simp [L', hne]
      | succ k => simp [L', hne, hj0])]
    refine Finset.prod_eq_one fun a _ => ?_
    simp [L']
  rw [← hLM, Matrix.det_mul, hL'_det, one_mul]

/-- The Cramer kernel vector `ξ r = (-1)^r * det (homMat (faceVals W r))` lies in the kernel
of `fullHomMat W v` (for EVERY `v`)! -/
lemma fullHomMat_mulVec_cramer {d : ℕ} (W : Fin (d + 2) → Fin d → ℝ) (v : Fin d → ℝ) :
    (fullHomMat W v).mulVec (fun r : Fin (d + 2) => (-1 : ℝ) ^ r.1 * (homMat (faceVals W r)).det) = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  -- Append row `i` of `fullHomMat W v` as row `0` of a `(d + 2) × (d + 2)` matrix `B`:
  -- row `0` equals row `i.succ`, so `B.det = 0`, while Laplace expansion along row `0` gives the sum!
  let B : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
    fun a b => Fin.cases (fullHomMat W v i b) (fun k => fullHomMat W v k b) a
  have hB_det : B.det = 0 :=
    Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm (by funext b; simp [B])
  rw [Matrix.det_succ_row_zero] at hB_det
  rw [← hB_det]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsub : B.submatrix Fin.succ r.succAbove = (fullHomMat W v).submatrix id r.succAbove := by
    ext a b; rfl
  rw [hsub, det_submatrix_fullHomMat]
  simp only [B, Fin.cases_zero]
  ring

/-- **Fundamental Boundary-Zero Lemma:**
For ANY `(d + 2)` points `W : Fin (d + 2) → Fin d → ℝ`, the alternating sum of the local
simplex degrees of its `d + 2` codimension-1 faces is identically zero! -/
theorem sum_faceValDeg_eq_zero {d : ℕ} (W : Fin (d + 2) → Fin d → ℝ) :
    ∑ r : Fin (d + 2), (-1 : ℤ) ^ r.1 * simplexValDeg (faceVals W r) = 0 := by
  classical
  -- Pick a single tiny `ε > 0` working simultaneously for all `d + 2` faces.
  have hfaces : ∀ r : Fin (d + 2), ∃ εr : ℝ, 0 < εr ∧ ∀ ε : ℝ, 0 < ε → ε < εr →
      (∀ lam : Fin (d + 1) → ℝ, (homMat (faceVals W r)).mulVec lam = homVec (perturbVec d ε) →
        ∀ k : Fin (d + 1), lam k ≠ 0) ∧
      simplexValDeg (faceVals W r) =
        if ∃ lam : Fin (d + 1) → ℝ,
            (homMat (faceVals W r)).mulVec lam = homVec (perturbVec d ε) ∧ ∀ k, 0 < lam k then
          sgnZ (homMat (faceVals W r)).det
        else 0 :=
    fun r => simplexValDeg_eq_eventually (faceVals W r)
  choose εf hεf_pos hεf_spec using hfaces
  let ε₀ : ℝ := (Finset.univ : Finset (Fin (d + 2))).inf' Finset.univ_nonempty εf
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun r _ => hεf_pos r
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ∀ r : Fin (d + 2), ε < εf r := fun r =>
    lt_of_lt_of_le (half_lt_self hε₀_pos) (Finset.inf'_le εf (Finset.mem_univ r))
  let v : Fin d → ℝ := perturbVec d ε
  let A := fullHomMat W v
  let ξ : Fin (d + 2) → ℝ := fun r => (-1 : ℝ) ^ r.1 * (homMat (faceVals W r)).det
  have hAξ : A.mulVec ξ = 0 := fullHomMat_mulVec_cramer W v
  -- Helper: relate `(homMat (faceVals W r)).mulVec lam = homVec v` to `A.mulVec (embed lam) = e₀`.
  let e₀ : Fin (d + 1) → ℝ := Fin.cases (1 : ℝ) (fun _ => 0)
  have hmul_iff : ∀ (w : Fin (d + 2) → ℝ),
      A.mulVec w = e₀ ↔ (∑ j : Fin (d + 2), w j = 1) ∧ ∀ k : Fin d, ∑ j : Fin (d + 2), W j k * w j = v k := by
    intro w
    constructor
    · intro h
      have h1 : ∑ j : Fin (d + 2), w j = 1 := by
        have h0 := congrFun h 0
        simpa [A, fullHomMat, Matrix.mulVec, dotProduct, e₀] using h0
      refine ⟨h1, fun k => ?_⟩
      have hk := congrFun h k.succ
      simp only [A, fullHomMat, Matrix.mulVec, dotProduct, e₀, Fin.cases_succ] at hk
      have hsub : ∑ j : Fin (d + 2), (W j k - v k) * w j =
          (∑ j : Fin (d + 2), W j k * w j) - v k * (∑ j : Fin (d + 2), w j) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hsub, h1, mul_one] at hk
      linarith
    · rintro ⟨h1, h2⟩
      funext i
      cases i using Fin.cases with
      | zero => simpa [A, fullHomMat, Matrix.mulVec, dotProduct, e₀] using h1
      | succ k =>
        simp only [A, fullHomMat, Matrix.mulVec, dotProduct, e₀, Fin.cases_succ]
        have hsub : ∑ j : Fin (d + 2), (W j k - v k) * w j =
            (∑ j : Fin (d + 2), W j k * w j) - v k * (∑ j : Fin (d + 2), w j) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [hsub, h1, h2 k]; ring
  -- Embedding a face solution `lam : Fin (d + 1) → ℝ` at face `r` into `Fin (d + 2) → ℝ` with `0` at `r`.
  have hface_iff : ∀ (r : Fin (d + 2)),
      (∃ lam : Fin (d + 1) → ℝ, (homMat (faceVals W r)).mulVec lam = homVec v ∧ ∀ k, 0 < lam k) ↔
      (∃ w : Fin (d + 2) → ℝ, A.mulVec w = e₀ ∧ w r = 0 ∧ ∀ j, j ≠ r → 0 < w j) := by
    intro r
    constructor
    · rintro ⟨lam, hlam, hpos⟩
      refine ⟨Fin.insertNth (α := fun _ => ℝ) r 0 lam, ?_,
        Fin.insertNth_apply_same (α := fun _ => ℝ) r 0 lam, fun j hj => ?_⟩
      · rw [hmul_iff]
        rw [homMat_mulVec_eq_iff] at hlam
        refine ⟨?_, fun k => ?_⟩
        · rw [Fin.sum_univ_succAbove _ r]
          simp [hlam.1]
        · rw [Fin.sum_univ_succAbove _ r]
          simp [faceVals] at hlam
          simp [hlam.2 k]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Fin.insertNth_apply_succAbove]
        exact hpos k
    · rintro ⟨w, hw, hwr, hpos⟩
      refine ⟨fun k => w (r.succAbove k), ?_, fun k => hpos (r.succAbove k) (Fin.succAbove_ne r k)⟩
      rw [homMat_mulVec_eq_iff]
      rw [hmul_iff] at hw
      refine ⟨?_, fun k => ?_⟩
      · have hsum := hw.1
        rw [Fin.sum_univ_succAbove _ r, hwr, zero_add] at hsum
        exact hsum
      · have hsum := hw.2 k
        rw [Fin.sum_univ_succAbove _ r, hwr, mul_zero, zero_add] at hsum
        exact hsum
  -- No solution `A.mulVec w = e₀` can vanish at TWO distinct coordinates!
  have hno_two_zeros : ∀ (w : Fin (d + 2) → ℝ), A.mulVec w = e₀ →
      ∀ r₁ r₂ : Fin (d + 2), r₁ ≠ r₂ → w r₁ = 0 → w r₂ ≠ 0 := by
    intro w hw r₁ r₂ hne hr₁ hr₂
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne.symm
    have hlam : (homMat (faceVals W r₁)).mulVec (fun j => w (r₁.succAbove j)) = homVec v := by
      rw [homMat_mulVec_eq_iff]
      rw [hmul_iff] at hw
      refine ⟨?_, fun m => ?_⟩
      · have h1 := hw.1; rw [Fin.sum_univ_succAbove _ r₁, hr₁, zero_add] at h1; exact h1
      · have h2 := hw.2 m; rw [Fin.sum_univ_succAbove _ r₁, hr₁, mul_zero, zero_add] at h2; exact h2
    exact (hεf_spec r₁ ε hε_pos (hε_lt r₁)).1 _ hlam k hr₂
  -- Active faces: `S = {r | ∃ w, A w = e₀ ∧ w r = 0 ∧ ∀ j ≠ r, 0 < w j}`.
  let active : Fin (d + 2) → Prop := fun r =>
    ∃ w : Fin (d + 2) → ℝ, A.mulVec w = e₀ ∧ w r = 0 ∧ ∀ j, j ≠ r → 0 < w j
  have hterm : ∀ r : Fin (d + 2),
      (-1 : ℤ) ^ r.1 * simplexValDeg (faceVals W r) = if active r then sgnZ (ξ r) else 0 := by
    intro r
    rw [(hεf_spec r ε hε_pos (hε_lt r)).2, hface_iff r]
    split_ifs with ha
    · have hsgn : ((-1 : ℤ) ^ r.1 : ℤ) = sgnZ ((-1 : ℝ) ^ r.1) := by
        rcases Nat.even_or_odd r.1 with ⟨m, hm⟩ | ⟨m, hm⟩
        · have h1 : (-1 : ℤ) ^ r.1 = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
          have h2 : (-1 : ℝ) ^ r.1 = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
          rw [h1, h2]; unfold sgnZ; norm_num
        · have h1 : (-1 : ℤ) ^ r.1 = -1 := by rw [hm, pow_succ, pow_mul]; norm_num
          have h2 : (-1 : ℝ) ^ r.1 = -1 := by rw [hm, pow_succ, pow_mul]; norm_num
          rw [h1, h2]; unfold sgnZ; norm_num
      rw [hsgn, ← sgnZ_mul]
    · simp
  simp_rw [hterm]
  by_cases hnone : ∀ r : Fin (d + 2), ¬ active r
  · exact Finset.sum_eq_zero fun r _ => by simp [hnone r]
  · push Not at hnone
    obtain ⟨r₁, w₁, hw₁, hw₁_r₁, hw₁_pos⟩ := hnone
    -- Since `r₁` is active, `det (homMat (faceVals W r₁)) ≠ 0` (otherwise `perturbVec` wouldn't be in affine hull).
    have hξ₁_ne : ξ r₁ ≠ 0 := by
      intro h0
      have hdet0 : (homMat (faceVals W r₁)).det = 0 := by
        have hpow : (-1 : ℝ) ^ r₁.1 ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp h0).resolve_left hpow
      have hlam : (homMat (faceVals W r₁)).mulVec (fun j => w₁ (r₁.succAbove j)) = homVec v := by
        rw [homMat_mulVec_eq_iff]
        rw [hmul_iff] at hw₁
        refine ⟨?_, fun m => ?_⟩
        · have h1 := hw₁.1; rw [Fin.sum_univ_succAbove _ r₁, hw₁_r₁, zero_add] at h1; exact h1
        · have h2 := hw₁.2 m; rw [Fin.sum_univ_succAbove _ r₁, hw₁_r₁, mul_zero, zero_add] at h2; exact h2
      -- Contradicts `det = 0`!Wait: `simplexValDeg` was checked at `ε`, let's check directly:
      -- If `det = 0`, `det (A.submatrix id r₁.succAbove) = 0`, wait: `hεf_spec` says `lam k ≠ 0`,
      -- not `det ≠ 0` directly! Let's prove `det ≠ 0` from `simplexValDeg`: no, if `det = 0`,
      -- `A.mulVec u = 0` has a solution? No: if `det (homMat (faceVals W r₁)) = 0`, then
      -- `(homMat (faceVals W r₁))` has a nonzero kernel vector `z`, so `lam + t z` solves `homVec v`,
      -- and choosing `t = -lam k / z k` makes coordinate `k` zero, contradicting `hεf_spec`!
      obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hk_ex : ∃ k : Fin (d + 1), z k ≠ 0 := by
        by_contra hall; push Not at hall; exact hz_ne (funext hall)
      obtain ⟨k, hzk⟩ := hk_ex
      let lam : Fin (d + 1) → ℝ := fun j => w₁ (r₁.succAbove j)
      let t : ℝ := -lam k / z k
      have hlam' : (homMat (faceVals W r₁)).mulVec (lam + t • z) = homVec v := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz_ker, smul_zero, add_zero]
        exact hlam
      have h0k : (lam + t • z) k = 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
        field_simp [hzk]
        ring
      exact (hεf_spec r₁ ε hε_pos (hε_lt r₁)).1 _ hlam' k h0k
    -- Kernel uniqueness: any `u` with `A.mulVec u = 0` is `(u r₁ / ξ r₁) • ξ`!
    have hker_uniq : ∀ u : Fin (d + 2) → ℝ, A.mulVec u = 0 → u = (u r₁ / ξ r₁) • ξ := by
      intro u hu
      let diff : Fin (d + 2) → ℝ := u - (u r₁ / ξ r₁) • ξ
      have hdiff_r₁ : diff r₁ = 0 := by
        simp only [diff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hξ₁_ne]
        ring
      have hdiff_A : A.mulVec diff = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hAξ, smul_zero, sub_zero]
      have hdet1 : (homMat (faceVals W r₁)).det ≠ 0 := by
        intro h0; exact hξ₁_ne (by simp [ξ, h0])
      have hsub_ker : (A.submatrix id r₁.succAbove).mulVec (fun j => diff (r₁.succAbove j)) = 0 := by
        funext i
        have hi := congrFun hdiff_A i
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hi ⊢
        rw [Fin.sum_univ_succAbove _ r₁, hdiff_r₁, mul_zero, zero_add] at hi
        exact hi
      have hsub_unit : IsUnit (A.submatrix id r₁.succAbove).det := by
        rw [det_submatrix_fullHomMat]; exact isUnit_iff_ne_zero.mpr hdet1
      have hzero_sub : (fun j => diff (r₁.succAbove j)) = 0 := by
        have := congrArg (A.submatrix id r₁.succAbove)⁻¹.mulVec hsub_ker
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hsub_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      have hdiff_zero : diff = 0 := by
        funext j
        by_cases hj : j = r₁
        · rw [hj, hdiff_r₁]; rfl
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          exact congrFun hzero_sub k
      exact sub_eq_zero.mp hdiff_zero
    -- Orient `η = (sgnZ (ξ r₁) : ℝ) • ξ` so that `η r₁ > 0` and `A.mulVec η = 0`.
    let s₁ : ℝ := if 0 < ξ r₁ then 1 else -1
    have hs₁_ne : s₁ ≠ 0 := by dsimp only [s₁]; split_ifs <;> norm_num
    let η : Fin (d + 2) → ℝ := s₁ • ξ
    have hη_r₁ : 0 < η r₁ := by
      simp only [η, Pi.smul_apply, smul_eq_mul, s₁]
      split_ifs with hpos
      · linarith
      · have hneg : ξ r₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hξ₁_ne
        linarith
    have hAη : A.mulVec η = 0 := by rw [Matrix.mulVec_smul, hAξ, smul_zero]
    -- Since `∑ j, η j = 0` and `η r₁ > 0`, the set `negSet = {j | η j < 0}` is nonempty!
    have hsum_η : ∑ j : Fin (d + 2), η j = 0 := by
      have h0 := congrFun hAη 0
      simpa [A, fullHomMat, Matrix.mulVec, dotProduct] using h0
    let negSet : Finset (Fin (d + 2)) := Finset.univ.filter fun j => η j < 0
    have hneg_ne : negSet.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall_nn : ∀ j : Fin (d + 2), 0 ≤ η j := fun j => by
        by_contra hlt
        have hmem : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩
        rw [hempty] at hmem; exact Finset.notMem_empty j hmem
      have hpos_sum : 0 < ∑ j : Fin (d + 2), η j :=
        Finset.sum_pos' (fun j _ => hall_nn j) ⟨r₁, Finset.mem_univ r₁, hη_r₁⟩
      linarith
    -- Choose `r₂ ∈ negSet` minimizing `-w₁ j / η j > 0`.
    obtain ⟨r₂, hr₂_mem, hr₂_min⟩ :=
      Finset.exists_min_image negSet (fun j => -w₁ j / η j) hneg_ne
    have hη_r₂ : η r₂ < 0 := (Finset.mem_filter.mp hr₂_mem).2
    have hr₂_ne : r₂ ≠ r₁ := fun h => by subst h; linarith
    let tStar : ℝ := -w₁ r₂ / η r₂
    have htStar_pos : 0 < tStar :=
      div_pos_of_neg_of_neg (neg_lt_zero.mpr (hw₁_pos r₂ hr₂_ne)) hη_r₂
    let w₂ : Fin (d + 2) → ℝ := w₁ + tStar • η
    have hw₂_A : A.mulVec w₂ = e₀ := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw₁, hAη, smul_zero, add_zero]
    have hw₂_r₂ : w₂ r₂ = 0 := by
      simp only [w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tStar]
      have hne : η r₂ ≠ 0 := ne_of_lt hη_r₂
      field_simp [hne]
      ring
    have hw₂_nn : ∀ j : Fin (d + 2), 0 ≤ w₂ j := by
      intro j
      simp only [w₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : η j < 0
      · have hle : tStar ≤ -w₁ j / η j := hr₂_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        have hmul := mul_le_mul_of_nonpos_right hle (le_of_lt hj)
        have hne : η j ≠ 0 := ne_of_lt hj
        have hrhs : -w₁ j / η j * η j = -w₁ j := by field_simp [hne]
        linarith
      · have hnn_η : 0 ≤ η j := not_lt.mp hj
        have hnn_w : 0 ≤ w₁ j := by
          by_cases hj1 : j = r₁
          · rw [hj1, hw₁_r₁]
          · exact le_of_lt (hw₁_pos j hj1)
        nlinarith
    have hw₂_pos : ∀ j : Fin (d + 2), j ≠ r₂ → 0 < w₂ j := fun j hj =>
      lt_of_le_of_ne (hw₂_nn j) (Ne.symm (hno_two_zeros w₂ hw₂_A r₂ j hj.symm hw₂_r₂))
    -- Thus `r₂` is active! AND NO OTHER `r ∉ {r₁, r₂}` is active!
    have hr₂_act : active r₂ := ⟨w₂, hw₂_A, hw₂_r₂, hw₂_pos⟩
    have hr₁_act : active r₁ := ⟨w₁, hw₁, hw₁_r₁, hw₁_pos⟩
    have honly : ∀ r : Fin (d + 2), active r → r = r₁ ∨ r = r₂ := by
      rintro r ⟨w, hw, hwr, hwpos⟩
      by_contra hnot
      push Not at hnot
      have hker : A.mulVec (w - w₁) = 0 := by rw [Matrix.mulVec_sub, hw, hw₁, sub_self]
      have hdiff := hker_uniq (w - w₁) hker
      let t : ℝ := ((w - w₁) r₁ / ξ r₁) / s₁
      have hw_eq : w = w₁ + t • η := by
        funext j
        have hj := congrFun hdiff j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, η, t] at hj ⊢
        have : (w r₁ - w₁ r₁) / ξ r₁ / s₁ * (s₁ * ξ j) = (w r₁ - w₁ r₁) / ξ r₁ * ξ j := by
          field_simp [hs₁_ne]
        linarith
      have ht_pos : 0 < t := by
        have h1 : 0 < w r₁ := hwpos r₁ hnot.1.symm
        have h2 : w r₁ = t * η r₁ := by
          have := congrFun hw_eq r₁
          simpa [hw₁_r₁] using this
        nlinarith
      have ht_lt : t < tStar := by
        have h1 : 0 < w r₂ := hwpos r₂ hnot.2.symm
        have h2 : w r₂ = w₁ r₂ + t * η r₂ := congrFun hw_eq r₂
        have h3 : w₁ r₂ + tStar * η r₂ = 0 := hw₂_r₂
        nlinarith
      -- Now `w r = w₁ r + t * η r > 0` because it is a strict convex combination of `w₁ r > 0`
      -- and `w₂ r > 0`!
      have hconv : w r = (1 - t / tStar) * w₁ r + (t / tStar) * w₂ r := by
        have h1 : w r = w₁ r + t * η r := congrFun hw_eq r
        have h2 : w₂ r = w₁ r + tStar * η r := rfl
        have hne : tStar ≠ 0 := ne_of_gt htStar_pos
        rw [h1, h2]
        field_simp [hne]
        ring
      have hratio_pos : 0 < t / tStar := div_pos ht_pos htStar_pos
      have hratio_lt : t / tStar < 1 := (div_lt_one htStar_pos).mpr ht_lt
      have hw1r : 0 < w₁ r := hw₁_pos r hnot.1
      have hw2r : 0 < w₂ r := hw₂_pos r hnot.2
      nlinarith
    -- Therefore the sum reduces to `{r₁, r₂}` and equals `sgnZ (ξ r₁) + sgnZ (ξ r₂) = 0`!
    have hpair_sub : ({r₁, r₂} : Finset (Fin (d + 2))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair_sub]
    · rw [Finset.sum_pair hr₂_ne.symm]
      simp only [hr₁_act, hr₂_act, ↓reduceIte]
      have hsgn_opp : sgnZ (ξ r₁) + sgnZ (ξ r₂) = 0 := by
        have h1 : sgnZ (η r₁) = 1 := by unfold sgnZ; simp [hη_r₁]
        have h2 : sgnZ (η r₂) = -1 := by
          unfold sgnZ; simp [not_lt.mpr (le_of_lt hη_r₂), hη_r₂]
        have hm1 : sgnZ (η r₁) = sgnZ s₁ * sgnZ (ξ r₁) := sgnZ_mul s₁ (ξ r₁)
        have hm2 : sgnZ (η r₂) = sgnZ s₁ * sgnZ (ξ r₂) := sgnZ_mul s₁ (ξ r₂)
        have hs1_sq : sgnZ s₁ = 1 ∨ sgnZ s₁ = -1 := by
          dsimp only [s₁]; split_ifs <;> simp [sgnZ]
        rcases hs1_sq with hs | hs
        · rw [hs, one_mul] at hm1 hm2; omega
        · rw [hs, neg_one_mul] at hm1 hm2; omega
      exact hsgn_opp
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hnot : ¬ active r := fun hact => (honly r hact).elim hr.1 hr.2
      simp [hnot]

end BoundaryZero

/-! ## 3. Freudenthal--Kuhn Triangulation & Exact Face-Pairing Involution -/

section KuhnTriangulation

/-- A Freudenthal--Kuhn simplex in `ℤ^m` is specified by a base lattice point `z : Fin m → ℤ`
and a permutation `π : Equiv.Perm (Fin m)`. -/
abbrev KuhnSimplex (m : ℕ) := (Fin m → ℤ) × Equiv.Perm (Fin m)

/-- The `k`-th lattice vertex (`k : Fin (m + 1)`) of the Kuhn simplex `(z, π)`. -/
def kuhnVertex {m : ℕ} (σ : KuhnSimplex m) (k : Fin (m + 1)) : Fin m → ℤ :=
  fun i => σ.1 i + if (σ.2.symm i).1 < k.1 then 1 else 0

/-- Scaled real coordinates `h * v_k` of vertex `k` at mesh resolution `N > 0`. -/
def kuhnPt {m : ℕ} (N : ℕ) (σ : KuhnSimplex m) (k : Fin (m + 1)) : Fin m → ℝ :=
  fun i => (kuhnVertex σ k i : ℝ) / (N : ℝ)

/-- Orientation sign of a Kuhn simplex: `Equiv.Perm.sign π ∈ {-1, +1}` as `ℤ`. -/
def kuhnSign {m : ℕ} (σ : KuhnSimplex m) : ℤ :=
  (Equiv.Perm.sign σ.2 : ℤ)

/-- Cyclic left shift permutation on `Fin (m + 1)`: `0 ↦ 1, ..., m-1 ↦ m, m ↦ 0`?
More precisely, we want `(π * cycLeft) k = π (k + 1)` for `k < m` and `π 0` for `k = m`,
so `cycLeft k = ⟨(k.1 + 1) % (m + 1), ...⟩` (or `finRotate (m + 1)`!). -/
def kuhnNeighbor {m : ℕ} (σ : KuhnSimplex (m + 1)) (r : Fin (m + 2)) :
    KuhnSimplex (m + 1) × Fin (m + 2) :=
  if h0 : r.1 = 0 then
    ((fun i => σ.1 i + if i = σ.2 0 then 1 else 0, σ.2 * finRotate (m + 1)), Fin.last (m + 1))
  else if hlast : r.1 = m + 1 then
    ((fun i => σ.1 i - if i = σ.2 (Fin.last m) then 1 else 0, σ.2 * (finRotate (m + 1)).symm), 0)
  else
    let a : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
    let b : Fin (m + 1) := ⟨r.1, by omega⟩
    ((σ.1, σ.2 * Equiv.swap a b), r)

lemma finRotate_apply_last (m : ℕ) : finRotate (m + 1) (Fin.last m) = 0 :=
  finRotate_last

lemma finRotate_apply_castSucc {m : ℕ} (k : Fin m) :
    finRotate (m + 1) k.castSucc = k.succ := by
  exact finRotate_of_lt k.2

lemma finRotate_symm_apply_zero (m : ℕ) : (finRotate (m + 1)).symm 0 = Fin.last m := by
  rw [Equiv.symm_apply_eq]
  exact (finRotate_apply_last m).symm

lemma finRotate_symm_apply_succ {m : ℕ} (k : Fin m) :
    (finRotate (m + 1)).symm k.succ = k.castSucc := by
  rw [Equiv.symm_apply_eq]
  exact (finRotate_apply_castSucc k).symm

/-- `kuhnNeighbor` is an exact involution on `KuhnSimplex (m + 1) × Fin (m + 2)`! -/
lemma kuhnNeighbor_involutive {m : ℕ} (σ : KuhnSimplex (m + 1)) (r : Fin (m + 2)) :
    kuhnNeighbor (kuhnNeighbor σ r).1 (kuhnNeighbor σ r).2 = (σ, r) := by
  by_cases h0 : r.1 = 0
  · have h1 : kuhnNeighbor σ r =
        ((fun i => σ.1 i + if i = σ.2 0 then 1 else 0, σ.2 * finRotate (m + 1)), Fin.last (m + 1)) := by
      simp [kuhnNeighbor, h0]
    rw [h1]
    have h0' : (Fin.last (m + 1)).1 ≠ 0 := by simp
    have hlast' : (Fin.last (m + 1)).1 = m + 1 := rfl
    dsimp only
    rw [kuhnNeighbor, dif_neg h0', dif_pos hlast']
    refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext (by simp [h0]))
    · funext i
      simp only [Equiv.Perm.mul_apply, finRotate_apply_last]
      split_ifs <;> ring
    · change σ.2 * finRotate (m + 1) * (finRotate (m + 1))⁻¹ = σ.2
      rw [mul_assoc, mul_inv_cancel, mul_one]
  · by_cases hlast : r.1 = m + 1
    · have h1 : kuhnNeighbor σ r =
          ((fun i => σ.1 i - if i = σ.2 (Fin.last m) then 1 else 0, σ.2 * (finRotate (m + 1)).symm), 0) := by
        simp [kuhnNeighbor, h0, hlast]
      rw [h1]
      dsimp only
      rw [kuhnNeighbor, dif_pos rfl]
      refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext (by simp [hlast]))
      · funext i
        simp only [Equiv.Perm.mul_apply, finRotate_symm_apply_zero]
        split_ifs <;> ring
      · change σ.2 * (finRotate (m + 1))⁻¹ * finRotate (m + 1) = σ.2
        rw [mul_assoc, inv_mul_cancel, mul_one]
    · let a : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
      let b : Fin (m + 1) := ⟨r.1, by omega⟩
      have h1 : kuhnNeighbor σ r = ((σ.1, σ.2 * Equiv.swap a b), r) := by
        simp [kuhnNeighbor, h0, hlast, a, b]
      rw [h1]
      dsimp only
      rw [kuhnNeighbor, dif_neg h0, dif_neg hlast]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change σ.2 * Equiv.swap a b * Equiv.swap a b = σ.2
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- `kuhnNeighbor` preserves the EXACT ordered sequence of the `m + 1` vertices of the deleted face! -/
lemma kuhnNeighbor_face_vertices {m : ℕ} (σ : KuhnSimplex (m + 1)) (r : Fin (m + 2))
    (j : Fin (m + 1)) :
    kuhnVertex (kuhnNeighbor σ r).1 ((kuhnNeighbor σ r).2.succAbove j) =
      kuhnVertex σ (r.succAbove j) := by
  have hperm_symm : ∀ (p q : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1)),
      (p * q).symm x = q.symm (p.symm x) := fun p q x => rfl
  unfold kuhnNeighbor
  split_ifs with h0 hlast
  · -- `r = 0`, `r' = last (m + 1)`: `r.succAbove j = j.succ`, `r'.succAbove j = j.castSucc`.
    have hr : r = 0 := Fin.ext h0
    subst hr
    simp only [Fin.succAbove_zero, Fin.succAbove_last]
    funext i
    simp only [kuhnVertex, hperm_symm]
    by_cases hi : i = σ.2 0
    · subst hi
      simp only [Equiv.symm_apply_apply, finRotate_symm_apply_zero, Fin.val_last, Fin.val_castSucc,
        Fin.val_succ, ↓reduceIte]
      have h1 : ¬ m < j.1 := not_lt.mpr (Nat.le_of_lt_succ j.2)
      simp [h1]
    · have hne0 : σ.2.symm i ≠ 0 := fun h => hi ((Equiv.symm_apply_eq _).mp h)
      obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hne0
      rw [hk, finRotate_symm_apply_succ]
      simp only [hi, ↓reduceIte, add_zero, Fin.val_castSucc, Fin.val_succ]
      have hiff : k.1 < j.1 ↔ k.1 + 1 < j.1 + 1 := by omega
      simp [hiff]
  · -- `r = m + 1`, `r' = 0`: symmetric!
    have hr : r = Fin.last (m + 1) := Fin.ext hlast
    subst hr
    simp only [Fin.succAbove_zero, Fin.succAbove_last]
    funext i
    simp only [kuhnVertex, hperm_symm, Equiv.symm_symm]
    by_cases hi : i = σ.2 (Fin.last m)
    · subst hi
      simp only [Equiv.symm_apply_apply, finRotate_apply_last, Fin.val_zero, Fin.val_succ,
        Fin.val_castSucc, Fin.val_last, ↓reduceIte]
      have h2 : ¬ m < j.1 := not_lt.mpr (Nat.le_of_lt_succ j.2)
      simp [h2]
    · have hnel : σ.2.symm i ≠ Fin.last m := fun h => hi ((Equiv.symm_apply_eq _).mp h)
      obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hnel
      rw [← hk, finRotate_apply_castSucc]
      simp only [hi, ↓reduceIte, sub_zero, Fin.val_succ, Fin.val_castSucc]
      have hiff : k.1 + 1 < j.1 + 1 ↔ k.1 < j.1 := by omega
      simp [hiff]
  · -- `0 < r < m + 1`: `r.succAbove j` avoids `r`, so `k < r.succAbove j` is unchanged by swapping `r-1` and `r`!
    funext i
    simp only [kuhnVertex, hperm_symm]
    congr 1
    let a : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
    let b : Fin (m + 1) := ⟨r.1, by omega⟩
    change (if ((Equiv.swap a b).symm (σ.2.symm i)).1 < (r.succAbove j).1 then (1 : ℤ) else 0) =
        if (σ.2.symm i).1 < (r.succAbove j).1 then 1 else 0
    rw [Equiv.symm_swap]
    have hiff : (Equiv.swap a b (σ.2.symm i)).1 < (r.succAbove j).1 ↔
        (σ.2.symm i).1 < (r.succAbove j).1 := by
      have hne_r : (r.succAbove j).1 ≠ r.1 := fun h => Fin.succAbove_ne r j (Fin.ext h)
      by_cases hia : σ.2.symm i = a
      · rw [hia, Equiv.swap_apply_left]; dsimp only [a, b]; omega
      · by_cases hib : σ.2.symm i = b
        · rw [hib, Equiv.swap_apply_right]; dsimp only [a, b]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
    simp [hiff]

/-- `kuhnNeighbor` reverses the total face orientation `(-1)^r * kuhnSign σ`! -/
lemma kuhnNeighbor_sign {m : ℕ} (σ : KuhnSimplex (m + 1)) (r : Fin (m + 2)) :
    (-1 : ℤ) ^ (kuhnNeighbor σ r).2.1 * kuhnSign (kuhnNeighbor σ r).1 =
      -((-1 : ℤ) ^ r.1 * kuhnSign σ) := by
  have hrot_sign : (Equiv.Perm.sign (finRotate (m + 1)) : ℤ) = (-1 : ℤ) ^ m := by
    rw [sign_finRotate]
    simp
  unfold kuhnNeighbor kuhnSign
  split_ifs with h0 hlast
  · simp only [h0, pow_zero, one_mul, Fin.val_last, map_mul, Units.val_mul, hrot_sign]
    have hpow : (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ m = -1 := by
      rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul]
      norm_num
    linear_combination (Equiv.Perm.sign σ.2 : ℤ) * hpow
  · simp only [hlast, Fin.val_zero, pow_zero, one_mul, map_mul, Units.val_mul]
    have hinv_sign : (Equiv.Perm.sign (finRotate (m + 1)).symm : ℤ) = (-1 : ℤ) ^ m := by
      change (Equiv.Perm.sign (finRotate (m + 1))⁻¹ : ℤ) = (-1 : ℤ) ^ m
      rw [map_inv]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate (m + 1))) with hu | hu <;>
        simp [hu] at hrot_sign ⊢ <;> exact hrot_sign
    rw [hinv_sign]
    have hpow : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
    rw [hpow]
    ring
  · let a : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
    let b : Fin (m + 1) := ⟨r.1, by omega⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [a, b] at this; omega
    change (-1 : ℤ) ^ r.1 * (Equiv.Perm.sign (σ.2 * Equiv.swap a b) : ℤ) =
        -((-1 : ℤ) ^ r.1 * (Equiv.Perm.sign σ.2 : ℤ))
    rw [map_mul, Equiv.Perm.sign_swap hab, Units.val_mul]
    simp

end KuhnTriangulation

end Uniform.Frontier.Cardozo
