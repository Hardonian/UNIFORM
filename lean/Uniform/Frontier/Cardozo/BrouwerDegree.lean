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
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.coe_evalRingHom, perturbVec]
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
  · have hsub : M.submatrix Fin.succ (Fin.succAbove 0) = edgeMat w := by
      ext r k
      rw [Matrix.submatrix_apply]
      simp [M, homMat, edgeMat]
    rw [hsub]
    simp [M, homMat]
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

open scoped Classical in
/-- For any `w : Fin (d + 1) → Fin d → ℝ`, there exists `ε₀ > 0` such that for EVERY `0 < ε < ε₀`,
`simplexValDeg w` equals `sgnZ (det (homMat w))` if `perturbVec d ε` is a strict convex combination
of `w`, and `0` otherwise (and `perturbVec d ε` NEVER lies on a degenerate or boundary face!). -/
lemma simplexValDeg_eq_eventually {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ lam : Fin (d + 1) → ℝ, (homMat w).mulVec lam = homVec (perturbVec d ε) →
        ∀ k : Fin (d + 1), lam k ≠ 0) ∧
      simplexValDeg w =
        if ∃ lam : Fin (d + 1) → ℝ,
            (homMat w).mulVec lam = homVec (perturbVec d ε) ∧ ∀ k, 0 < lam k then
          sgnZ (homMat w).det
        else 0 := by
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
    dsimp only
    simp only [kuhnNeighbor, Fin.val_last, Nat.add_one_ne_zero, ↓reduceDIte]
    refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext (by simp [h0]))
    · funext i
      simp only [Equiv.Perm.mul_apply, finRotate_apply_last]
      split_ifs <;> ring
    · change σ.2 * finRotate (m + 1) * (finRotate (m + 1))⁻¹ = σ.2
      rw [mul_assoc, mul_inv_cancel, mul_one]
  · by_cases hlast : r.1 = m + 1
    · have h1 : kuhnNeighbor σ r =
          ((fun i => σ.1 i - if i = σ.2 (Fin.last m) then 1 else 0, σ.2 * (finRotate (m + 1)).symm), 0) := by
        simp [kuhnNeighbor, hlast]
      rw [h1]
      dsimp only
      simp only [kuhnNeighbor, Fin.val_zero, ↓reduceDIte]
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
      simp only [kuhnNeighbor, h0, ↓reduceDIte, hlast]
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
      simp only [hiff]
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
      simp only [hiff]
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

/-! ## 4. Cell-Set Simplicial Degree & Fixed-Mesh Homotopy Invariance -/

section FixedMeshHomotopy

/-- Norm bound `‖perturbVec d ε‖ ≤ ε` for `0 < ε ≤ 1`. -/
lemma norm_perturbVec_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖perturbVec d ε‖ ≤ ε := by
  rw [pi_norm_le_iff_of_nonneg (le_of_lt hε)]
  intro i
  rw [perturbVec, Real.norm_eq_abs, abs_of_pos (pow_pos hε _)]
  calc ε ^ (i.1 + 1) = ε ^ i.1 * ε := pow_succ ε i.1
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (pow_le_one₀ (le_of_lt hε) hε1) (le_of_lt hε)
    _ = ε := one_mul ε

/-- If all `d + 1` vertex values `w k` stay within `c / 2` of some `v₀` with `c ≤ ‖v₀‖` (`c > 0`),
then `simplexValDeg w = 0`. -/
lemma simplexValDeg_eq_zero_of_ball {d : ℕ} (w : Fin (d + 1) → Fin d → ℝ)
    {v₀ : Fin d → ℝ} {c : ℝ} (hc : 0 < c) (hv₀ : c ≤ ‖v₀‖)
    (hball : ∀ k : Fin (d + 1), ‖w k - v₀‖ ≤ c / 2) :
    simplexValDeg w = 0 := by
  obtain ⟨ε₀, hε₀, hspec⟩ := simplexValDeg_eq_eventually w
  let ε : ℝ := min (min ε₀ 1) (c / 4) / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < ε₀ :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hε₀ zero_lt_one) (by positivity)))
      (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε1 : ε ≤ 1 :=
    le_trans (le_of_lt (half_lt_self (lt_min (lt_min hε₀ zero_lt_one) (by positivity))))
      (le_trans (min_le_left _ _) (min_le_right _ _))
  have hεc : ε < c / 4 :=
    lt_of_lt_of_le (half_lt_self (lt_min (lt_min hε₀ zero_lt_one) (by positivity)))
      (min_le_right _ _)
  rw [(hspec ε hε_pos hε_lt).2]
  have hnot : ¬ ∃ lam : Fin (d + 1) → ℝ,
      (homMat w).mulVec lam = homVec (perturbVec d ε) ∧ ∀ k, 0 < lam k := by
    rintro ⟨lam, hlam, hpos⟩
    rw [homMat_mulVec_eq_iff] at hlam
    have hdiff : perturbVec d ε - v₀ = ∑ k : Fin (d + 1), lam k • (w k - v₀) := by
      funext r
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hlam.1, one_mul, ← hlam.2 r]
      congr 1
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hnorm_diff : ‖perturbVec d ε - v₀‖ ≤ c / 2 := by
      rw [hdiff]
      calc ‖∑ k : Fin (d + 1), lam k • (w k - v₀)‖
          ≤ ∑ k : Fin (d + 1), ‖lam k • (w k - v₀)‖ := norm_sum_le _ _
        _ = ∑ k : Fin (d + 1), lam k * ‖w k - v₀‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos k)]
        _ ≤ ∑ k : Fin (d + 1), lam k * (c / 2) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hball k) (le_of_lt (hpos k))
        _ = (∑ k : Fin (d + 1), lam k) * (c / 2) := (Finset.sum_mul _ _ _).symm
        _ = c / 2 := by rw [hlam.1, one_mul]
    have hnorm_p : ‖perturbVec d ε‖ ≤ ε := norm_perturbVec_le hε_pos hε1
    have htri : ‖v₀‖ ≤ ‖perturbVec d ε‖ + ‖perturbVec d ε - v₀‖ := by
      have h1 : v₀ = perturbVec d ε - (perturbVec d ε - v₀) := by abel
      calc ‖v₀‖ = ‖perturbVec d ε - (perturbVec d ε - v₀)‖ := by rw [← h1]
        _ ≤ ‖perturbVec d ε‖ + ‖perturbVec d ε - v₀‖ := norm_sub_le _ _
    linarith
  simp [hnot]

/-- Sum of signed simplicial degrees over all Kuhn simplices rooted in a finite set of lattice
cubes `Z : Finset (Fin d → ℤ)` at mesh resolution `N`. -/
def cellDeg {d : ℕ} (N : ℕ) (Z : Finset (Fin d → ℤ)) (f : (Fin d → ℝ) → (Fin d → ℝ)) : ℤ :=
  ∑ z ∈ Z, ∑ π : Equiv.Perm (Fin d),
    kuhnSign (z, π) * simplexValDeg (fun k => f (kuhnPt N (z, π) k))

/-- Extend a permutation `π` of `Fin d` to `Fin (d + 1)` by fixing `0`. -/
def permExtendZero {d : ℕ} (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun i := Fin.cases 0 (fun j => (π j).succ) i
  invFun i := Fin.cases 0 (fun j => (π.symm j).succ) i
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

lemma permExtendZero_zero {d : ℕ} (π : Equiv.Perm (Fin d)) : permExtendZero π 0 = 0 := rfl

lemma permExtendZero_succ {d : ℕ} (π : Equiv.Perm (Fin d)) (j : Fin d) :
    permExtendZero π j.succ = (π j).succ := rfl

lemma permExtendZero_symm_zero {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (permExtendZero π).symm 0 = 0 := rfl

lemma permExtendZero_symm_succ {d : ℕ} (π : Equiv.Perm (Fin d)) (j : Fin d) :
    (permExtendZero π).symm j.succ = (π.symm j).succ := rfl

lemma permExtendZero_mul {d : ℕ} (π₁ π₂ : Equiv.Perm (Fin d)) :
    permExtendZero (π₁ * π₂) = permExtendZero π₁ * permExtendZero π₂ := by
  ext i
  cases i using Fin.cases <;> simp [permExtendZero]

lemma permExtendZero_one {d : ℕ} : permExtendZero (1 : Equiv.Perm (Fin d)) = 1 := by
  ext i
  cases i using Fin.cases <;> simp [permExtendZero]

lemma permExtendZero_swap {d : ℕ} (a b : Fin d) :
    permExtendZero (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext i
  cases i using Fin.cases with
  | zero =>
    simp [permExtendZero, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm
      (Fin.succ_ne_zero b).symm]
  | succ j =>
    by_cases hja : j = a
    · subst hja; simp [permExtendZero]
    · by_cases hjb : j = b
      · subst hjb; simp [permExtendZero]
      · simp [permExtendZero, Equiv.swap_apply_of_ne_of_ne hja hjb,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hja)
            (Fin.succ_injective _ |>.ne hjb)]

lemma sign_permExtendZero {d : ℕ} (π : Equiv.Perm (Fin d)) :
    Equiv.Perm.sign (permExtendZero π) = Equiv.Perm.sign π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => rw [permExtendZero_one, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [permExtendZero_mul, map_mul, map_mul, permExtendZero_swap,
      Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hxy), ih]

/-- Extend `π : Equiv.Perm (Fin d)` to `Fin (d + 1)` by sending `Fin.last d ↦ 0` and
`k.castSucc ↦ (π k).succ`. -/
def permExtendLast {d : ℕ} (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) :=
  permExtendZero π * finRotate (d + 1)

lemma permExtendLast_last {d : ℕ} (π : Equiv.Perm (Fin d)) :
    permExtendLast π (Fin.last d) = 0 := by
  simp [permExtendLast, permExtendZero_zero]

lemma permExtendLast_castSucc {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d) :
    permExtendLast π k.castSucc = (π k).succ := by
  simp [permExtendLast, permExtendZero_succ]

lemma sign_permExtendLast {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (Equiv.Perm.sign (permExtendLast π) : ℤ) = (-1 : ℤ) ^ d * (Equiv.Perm.sign π : ℤ) := by
  rw [permExtendLast, map_mul, Units.val_mul, sign_permExtendZero, sign_finRotate]
  simp [mul_comm]

/-- Fixed-point-free involution sum cancellation: if `ι` is an involution on a `Finset s`
that negates `g`, then `∑ x ∈ s, g x = 0`. -/
lemma sum_eq_zero_of_neg_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (ι : α → α) (g : α → ℤ)
    (hmem : ∀ x ∈ s, ι x ∈ s)
    (hinv : ∀ x ∈ s, ι (ι x) = x)
    (hneg : ∀ x ∈ s, g (ι x) = -g x) :
    ∑ x ∈ s, g x = 0 := by
  have h1 : ∑ x ∈ s, g (ι x) = ∑ x ∈ s, g x := by
    refine Finset.sum_bij (fun x _ => ι x) hmem ?_ ?_ (fun _ _ => rfl)
    · intro x hx y hy hxy
      have := congrArg ι hxy
      rwa [hinv x hx, hinv y hy] at this
    · intro y hy
      exact ⟨ι y, hmem y hy, hinv y hy⟩
  have h2 : ∑ x ∈ s, g (ι x) = -(∑ x ∈ s, g x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hneg
  omega

/-- **Fixed-Mesh Homotopy Invariance Theorem:**
On a finite cube set `Z : Finset (Fin d → ℤ)` at spatial mesh `N ≥ 1` and time mesh `M ≥ 1`,
if a homotopy `H : ℝ → (Fin d → ℝ) → (Fin d → ℝ)` has vanishing `simplexValDeg` on every lateral
boundary face of the `(d + 1)`-dimensional Kuhn prism `[0, 1] × Z`, then
`cellDeg N Z (H 1) = cellDeg N Z (H 0)`. -/
theorem cellDeg_homotopy_eq {d : ℕ} (N M : ℕ) (hM : 1 ≤ M)
    (Z : Finset (Fin d → ℤ)) (H : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hlat : ∀ (t : Fin M) (z : Fin d → ℤ), z ∈ Z → ∀ (π : Equiv.Perm (Fin (d + 1))) (r : Fin (d + 2)),
      let σ : KuhnSimplex (d + 1) := (Fin.cons (t.1 : ℤ) z, π)
      (fun i : Fin d => (kuhnNeighbor σ r).1.1 i.succ) ∉ Z →
      simplexValDeg (faceVals (fun k =>
        H ((kuhnVertex σ k 0 : ℝ) / (M : ℝ))
          (fun i => (kuhnVertex σ k i.succ : ℝ) / (N : ℝ))) r) = 0) :
    cellDeg N Z (H 1) = cellDeg N Z (H 0) := by
  classical
  -- Prism index set: `Prism = Fin M × Z × Perm (Fin (d + 1))`.
  let toSimplex : Fin M × (Fin d → ℤ) × Equiv.Perm (Fin (d + 1)) → KuhnSimplex (d + 1) :=
    fun p => (Fin.cons (p.1.1 : ℤ) p.2.1, p.2.2)
  let evalW : KuhnSimplex (d + 1) → Fin (d + 2) → Fin d → ℝ := fun σ k =>
    H ((kuhnVertex σ k 0 : ℝ) / (M : ℝ)) (fun i => (kuhnVertex σ k i.succ : ℝ) / (N : ℝ))
  let prismSet : Finset (KuhnSimplex (d + 1)) :=
    ((Finset.univ : Finset (Fin M)) ×ˢ (Z ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (d + 1)))))).image
      toSimplex
  have hmem_prism : ∀ σ : KuhnSimplex (d + 1), σ ∈ prismSet ↔
      (0 ≤ σ.1 0 ∧ σ.1 0 < (M : ℤ) ∧ (fun i : Fin d => σ.1 i.succ) ∈ Z) := by
    intro σ
    simp only [prismSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, toSimplex]
    constructor
    · rintro ⟨⟨t, z, π⟩, hz, hσ⟩
      rw [← hσ]
      exact ⟨Int.natCast_nonneg t.1, Int.ofNat_lt.mpr t.2, by simpa using hz⟩
    · rintro ⟨h0, hlt, hz⟩
      let t : Fin M := ⟨(σ.1 0).toNat, by omega⟩
      refine ⟨(t, fun i => σ.1 i.succ, σ.2), ⟨hz, trivial⟩, ?_⟩
      refine Prod.ext ?_ rfl
      funext i
      cases i using Fin.cases with
      | zero => simp [t]; omega
      | succ j => simp
  -- Total sum over all `(σ, r) ∈ prismSet ×ˢ univ` is `0` by `sum_faceValDeg_eq_zero`!
  let term : KuhnSimplex (d + 1) × Fin (d + 2) → ℤ := fun p =>
    (-1 : ℤ) ^ p.2.1 * kuhnSign p.1 * simplexValDeg (faceVals (evalW p.1) p.2)
  let allFaces : Finset (KuhnSimplex (d + 1) × Fin (d + 2)) := prismSet ×ˢ Finset.univ
  have htot : ∑ p ∈ allFaces, term p = 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hfactor : ∑ r : Fin (d + 2), term (σ, r) =
        kuhnSign σ * ∑ r : Fin (d + 2), (-1 : ℤ) ^ r.1 * simplexValDeg (faceVals (evalW σ) r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [term]
      ring
    rw [hfactor, sum_faceValDeg_eq_zero, mul_zero]
  -- Partition `allFaces` into interior (`(kuhnNeighbor p.1 p.2).1 ∈ prismSet`) and boundary (`∉ prismSet`).
  let intFaces := allFaces.filter fun p => (kuhnNeighbor p.1 p.2).1 ∈ prismSet
  let bdyFaces := allFaces.filter fun p => (kuhnNeighbor p.1 p.2).1 ∉ prismSet
  have hsplit1 : ∑ p ∈ allFaces, term p = (∑ p ∈ intFaces, term p) + ∑ p ∈ bdyFaces, term p :=
    (Finset.sum_filter_add_sum_filter_not allFaces (fun p => (kuhnNeighbor p.1 p.2).1 ∈ prismSet) term).symm
  -- Interior sum is `0` by `kuhnNeighbor` involution!
  have hint_zero : ∑ p ∈ intFaces, term p = 0 := by
    refine sum_eq_zero_of_neg_involution intFaces (fun p => kuhnNeighbor p.1 p.2) term ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp'.2, Finset.mem_univ _⟩, ?_⟩
      rw [kuhnNeighbor_involutive]
      exact (Finset.mem_product.mp hp'.1).1
    · intro p _; exact kuhnNeighbor_involutive p.1 p.2
    · intro p _
      dsimp only [term]
      have hfv : faceVals (evalW (kuhnNeighbor p.1 p.2).1) (kuhnNeighbor p.1 p.2).2 =
          faceVals (evalW p.1) p.2 := by
        funext j
        simp only [faceVals, evalW, kuhnNeighbor_face_vertices]
      rw [hfv, kuhnNeighbor_sign]
      ring
  -- Boundary faces split into: spatial-lateral (`∉ Z`), top (`t' = M`), bottom (`t' = -1`).
  let topFaces := bdyFaces.filter fun p => (kuhnNeighbor p.1 p.2).1.1 0 = (M : ℤ)
  let botFaces := bdyFaces.filter fun p => (kuhnNeighbor p.1 p.2).1.1 0 = -1
  let latFaces := bdyFaces.filter fun p =>
    (kuhnNeighbor p.1 p.2).1.1 0 ≠ (M : ℤ) ∧ (kuhnNeighbor p.1 p.2).1.1 0 ≠ -1
  -- Observe: for any `p ∈ bdyFaces`, `kuhnNeighbor` changes coordinate `0` by at most `±1`,
  -- so `0 ≤ z' 0 < M` fails ONLY when `z' 0 = M` or `z' 0 = -1`.
  have hcoord0_step : ∀ (σ : KuhnSimplex (d + 1)) (r : Fin (d + 2)),
      (kuhnNeighbor σ r).1.1 0 = σ.1 0 ∨
      (r = 0 ∧ σ.2 0 = 0 ∧ (kuhnNeighbor σ r).1.1 0 = σ.1 0 + 1 ∧
        ∀ i : Fin d, (kuhnNeighbor σ r).1.1 i.succ = σ.1 i.succ) ∨
      (r = Fin.last (d + 1) ∧ σ.2 (Fin.last d) = 0 ∧ (kuhnNeighbor σ r).1.1 0 = σ.1 0 - 1 ∧
        ∀ i : Fin d, (kuhnNeighbor σ r).1.1 i.succ = σ.1 i.succ) := by
    intro σ r
    unfold kuhnNeighbor
    split_ifs with h0 hlast
    · by_cases hs : σ.2 0 = 0
      · right; left
        refine ⟨Fin.ext h0, hs, by simp [hs], fun i => ?_⟩
        have hne : i.succ ≠ σ.2 0 := by rw [hs]; exact Fin.succ_ne_zero i
        simp [hne]
      · left; simp [Ne.symm hs]
    · by_cases hs : σ.2 (Fin.last d) = 0
      · right; right
        refine ⟨Fin.ext hlast, hs, by simp [hs], fun i => ?_⟩
        have hne : i.succ ≠ σ.2 (Fin.last d) := by rw [hs]; exact Fin.succ_ne_zero i
        simp [hne]
      · left; simp [Ne.symm hs]
    · left; rfl
  have hbdy_disj : Disjoint topFaces botFaces := by
    rw [Finset.disjoint_left]
    intro p ht hb
    have h1 := (Finset.mem_filter.mp ht).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hbdy_split : ∑ p ∈ bdyFaces, term p =
      (∑ p ∈ topFaces, term p) + (∑ p ∈ botFaces, term p) + ∑ p ∈ latFaces, term p := by
    have h1 := (Finset.sum_filter_add_sum_filter_not bdyFaces
      (fun p => (kuhnNeighbor p.1 p.2).1.1 0 = (M : ℤ) ∨ (kuhnNeighbor p.1 p.2).1.1 0 = -1) term).symm
    have htb : bdyFaces.filter (fun p => (kuhnNeighbor p.1 p.2).1.1 0 = (M : ℤ) ∨
        (kuhnNeighbor p.1 p.2).1.1 0 = -1) = topFaces ∪ botFaces := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, topFaces, botFaces]; tauto
    have hlat_eq : bdyFaces.filter (fun p => ¬((kuhnNeighbor p.1 p.2).1.1 0 = (M : ℤ) ∨
        (kuhnNeighbor p.1 p.2).1.1 0 = -1)) = latFaces := by
      ext p; simp only [Finset.mem_filter, latFaces, not_or]
    rw [h1, htb, hlat_eq, Finset.sum_union hbdy_disj]
  -- Every lateral face contributes `0`!
  have hlat_zero : ∑ p ∈ latFaces, term p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp1 := Finset.mem_filter.mp hp
    have hpb := Finset.mem_filter.mp hp1.1
    have hp_prism := (hmem_prism p.1).mp (Finset.mem_product.mp hpb.1).1
    have hnot_prism := (hmem_prism (kuhnNeighbor p.1 p.2).1).not.mp hpb.2
    have h0_in : 0 ≤ (kuhnNeighbor p.1 p.2).1.1 0 ∧ (kuhnNeighbor p.1 p.2).1.1 0 < (M : ℤ) := by
      rcases hcoord0_step p.1 p.2 with heq | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩
      · rw [heq]; exact ⟨hp_prism.1, hp_prism.2.1⟩
      · have := hp1.2.1; omega
      · have := hp1.2.2; omega
    have hnotZ : (fun i : Fin d => (kuhnNeighbor p.1 p.2).1.1 i.succ) ∉ Z := fun hz =>
      hnot_prism ⟨h0_in.1, h0_in.2, hz⟩
    let t : Fin M := ⟨(p.1.1 0).toNat, by omega⟩
    let z : Fin d → ℤ := fun i => p.1.1 i.succ
    have hp_eq : p.1 = (Fin.cons (t.1 : ℤ) z, p.1.2) := by
      refine Prod.ext ?_ rfl
      funext i
      cases i using Fin.cases with
      | zero => simp [t]; omega
      | succ j => simp [z]
    dsimp only [term]
    have hv := hlat t z hp_prism.2.2 p.1.2 p.2 (by rwa [← hp_eq])
    rw [← hp_eq] at hv
    simp [evalW, hv]
  -- Top faces sum to `+ cellDeg N Z (H 1)`!
  have htop_eq : ∑ p ∈ topFaces, term p = cellDeg N Z (H 1) := by
    unfold cellDeg
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij
      (fun (q : (Fin d → ℤ) × Equiv.Perm (Fin d)) _ =>
        ((Fin.cons ((M - 1 : ℕ) : ℤ) q.1, permExtendZero q.2), (0 : Fin (d + 2))))
      ?_ ?_ ?_ ?_
    · rintro ⟨z, π⟩ hq
      have hz : z ∈ Z := (Finset.mem_product.mp hq).1
      have hM1 : (0 : ℤ) ≤ ((M - 1 : ℕ) : ℤ) ∧ ((M - 1 : ℕ) : ℤ) < (M : ℤ) := by omega
      have hnb0 : (kuhnNeighbor (Fin.cons ((M - 1 : ℕ) : ℤ) z, permExtendZero π) 0).1.1 0 = (M : ℤ) := by
        simp [kuhnNeighbor, permExtendZero_zero]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(hmem_prism _).mpr ⟨hM1.1, hM1.2, by simpa using hz⟩, Finset.mem_univ _⟩,
         fun hmem => by
           have hlt := ((hmem_prism _).mp hmem).2.1
           dsimp only at hlt
           omega⟩, hnb0⟩
    · rintro ⟨z₁, π₁⟩ _ ⟨z₂, π₂⟩ _ heq
      have h1 := congrArg (fun p => p.1.1) heq
      have h2 := congrArg (fun p => p.1.2) heq
      refine Prod.ext ?_ ?_
      · funext i; simpa using congrFun h1 i.succ
      · ext i
        have := congrArg (fun p : Equiv.Perm (Fin (d + 1)) => p i.succ) h2
        exact congrArg Fin.val (Fin.succ_injective _ (by simpa [permExtendZero_succ] using this))
    · rintro ⟨σ, r⟩ hp
      have hp1 := Finset.mem_filter.mp hp
      have hpb := Finset.mem_filter.mp hp1.1
      have hp_prism := (hmem_prism σ).mp (Finset.mem_product.mp hpb.1).1
      have hnbM : (kuhnNeighbor σ r).1.1 0 = (M : ℤ) := hp1.2
      have hstep := hcoord0_step σ r
      have hcase : r = 0 ∧ σ.2 0 = 0 ∧ σ.1 0 = ((M - 1 : ℕ) : ℤ) := by
        rcases hstep with heq | ⟨hr0, hs0, heq, _⟩ | ⟨_, _, heq, _⟩
        · omega
        · exact ⟨hr0, hs0, by omega⟩
        · omega
      -- Since `σ.2 0 = 0`, `σ.2 = permExtendZero π` for a unique `π : Equiv.Perm (Fin d)`.
      have hsucc : ∀ j : Fin d, σ.2 j.succ ≠ 0 := fun j h =>
        Fin.succ_ne_zero j (σ.2.injective (h.trans hcase.2.1.symm))
      have hsucc_inv : ∀ j : Fin d, σ.2.symm j.succ ≠ 0 := fun j h =>
        Fin.succ_ne_zero j (by
          have := congrArg σ.2 h
          rw [Equiv.apply_symm_apply, hcase.2.1] at this
          exact this)
      let π : Equiv.Perm (Fin d) :=
        { toFun := fun j => (σ.2 j.succ).pred (hsucc j)
          invFun := fun j => (σ.2.symm j.succ).pred (hsucc_inv j)
          left_inv := fun j => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
          right_inv := fun j => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply] }
      have hπ : permExtendZero π = σ.2 := by
        ext i
        cases i using Fin.cases with
        | zero => simp [permExtendZero_zero, hcase.2.1]
        | succ j => simp [permExtendZero_succ, π, Fin.succ_pred]
      refine ⟨(fun i => σ.1 i.succ, π),
        Finset.mem_product.mpr ⟨hp_prism.2.2, Finset.mem_univ _⟩, ?_⟩
      refine Prod.ext (Prod.ext ?_ hπ) hcase.1.symm
      funext i
      cases i using Fin.cases with
      | zero => simp [hcase.2.2]
      | succ j => simp
    · rintro ⟨z, π⟩ _
      dsimp only [term, kuhnSign]
      rw [Fin.val_zero, pow_zero, one_mul, sign_permExtendZero]
      congr 1
      have hfv : faceVals (evalW (Fin.cons ((M - 1 : ℕ) : ℤ) z, permExtendZero π)) 0 =
          fun k => H 1 (kuhnPt N (z, π) k) := by
        funext k
        simp only [faceVals, evalW, Fin.succAbove_zero]
        have ht : ((kuhnVertex (Fin.cons ((M - 1 : ℕ) : ℤ) z, permExtendZero π) k.succ 0 : ℤ) : ℝ) /
            (M : ℝ) = 1 := by
          have hv0 : kuhnVertex (Fin.cons ((M - 1 : ℕ) : ℤ) z, permExtendZero π) k.succ 0 = (M : ℤ) := by
            simp only [kuhnVertex, Fin.cons_zero, permExtendZero_symm_zero, Fin.val_zero,
              Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
            omega
          rw [hv0]
          have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact div_self hMne
        have hx : (fun i : Fin d =>
            (kuhnVertex (Fin.cons ((M - 1 : ℕ) : ℤ) z, permExtendZero π) k.succ i.succ : ℝ) / (N : ℝ)) =
            kuhnPt N (z, π) k := by
          funext i
          simp only [kuhnPt, kuhnVertex, Fin.cons_succ, permExtendZero_symm_succ, Fin.val_succ]
          have hiff : (π.symm i).1 + 1 < k.1 + 1 ↔ (π.symm i).1 < k.1 := by omega
          simp only [hiff]
        rw [ht, hx]
      rw [hfv]
  -- Bottom faces sum to `- cellDeg N Z (H 0)`!
  have hbot_eq : ∑ p ∈ botFaces, term p = -cellDeg N Z (H 0) := by
    unfold cellDeg
    rw [← Finset.sum_product', ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij
      (fun (q : (Fin d → ℤ) × Equiv.Perm (Fin d)) _ =>
        ((Fin.cons (0 : ℤ) q.1, permExtendLast q.2), Fin.last (d + 1)))
      ?_ ?_ ?_ ?_
    · rintro ⟨z, π⟩ hq
      have hz : z ∈ Z := (Finset.mem_product.mp hq).1
      have hnb0 : (kuhnNeighbor (Fin.cons (0 : ℤ) z, permExtendLast π) (Fin.last (d + 1))).1.1 0 = -1 := by
        simp [kuhnNeighbor, permExtendLast_last]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(hmem_prism _).mpr ⟨le_rfl, by simp; omega, by simpa using hz⟩, Finset.mem_univ _⟩,
         fun hmem => by
           have h0 := ((hmem_prism _).mp hmem).1
           dsimp only at h0
           omega⟩, hnb0⟩
    · rintro ⟨z₁, π₁⟩ _ ⟨z₂, π₂⟩ _ heq
      have h1 := congrArg (fun p => p.1.1) heq
      have h2 := congrArg (fun p => p.1.2) heq
      refine Prod.ext ?_ ?_
      · funext i; simpa using congrFun h1 i.succ
      · ext i
        have := congrArg (fun p : Equiv.Perm (Fin (d + 1)) => p i.castSucc) h2
        exact congrArg Fin.val (Fin.succ_injective _ (by simpa [permExtendLast_castSucc] using this))
    · rintro ⟨σ, r⟩ hp
      have hp1 := Finset.mem_filter.mp hp
      have hpb := Finset.mem_filter.mp hp1.1
      have hp_prism := (hmem_prism σ).mp (Finset.mem_product.mp hpb.1).1
      have hnbM : (kuhnNeighbor σ r).1.1 0 = -1 := hp1.2
      have hstep := hcoord0_step σ r
      have hcase : r = Fin.last (d + 1) ∧ σ.2 (Fin.last d) = 0 ∧ σ.1 0 = 0 := by
        rcases hstep with heq | ⟨_, _, heq, _⟩ | ⟨hrl, hsl, heq, _⟩
        · omega
        · omega
        · exact ⟨hrl, hsl, by omega⟩
      -- Let `τ := σ.2 * (finRotate (d + 1)).symm`; then `τ 0 = σ.2 (Fin.last d) = 0`!
      let τ : Equiv.Perm (Fin (d + 1)) := σ.2 * (finRotate (d + 1)).symm
      have hτ0 : τ 0 = 0 := by
        change σ.2 ((finRotate (d + 1)).symm 0) = 0
        rw [finRotate_symm_apply_zero, hcase.2.1]
      have hsucc : ∀ j : Fin d, τ j.succ ≠ 0 := fun j h =>
        Fin.succ_ne_zero j (τ.injective (h.trans hτ0.symm))
      have hsucc_inv : ∀ j : Fin d, τ.symm j.succ ≠ 0 := fun j h =>
        Fin.succ_ne_zero j (by
          have := congrArg τ h
          rw [Equiv.apply_symm_apply, hτ0] at this
          exact this)
      let π : Equiv.Perm (Fin d) :=
        { toFun := fun j => (τ j.succ).pred (hsucc j)
          invFun := fun j => (τ.symm j.succ).pred (hsucc_inv j)
          left_inv := fun j => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
          right_inv := fun j => by
            apply Fin.succ_injective
            rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply] }
      have hπ : permExtendLast π = σ.2 := by
        have hz : permExtendZero π = τ := by
          ext i
          cases i using Fin.cases with
          | zero => simp [permExtendZero_zero, hτ0]
          | succ j => simp [permExtendZero_succ, π, Fin.succ_pred]
        rw [permExtendLast, hz]
        change σ.2 * (finRotate (d + 1))⁻¹ * finRotate (d + 1) = σ.2
        rw [mul_assoc, inv_mul_cancel, mul_one]
      refine ⟨(fun i => σ.1 i.succ, π),
        Finset.mem_product.mpr ⟨hp_prism.2.2, Finset.mem_univ _⟩, ?_⟩
      refine Prod.ext (Prod.ext ?_ hπ) hcase.1.symm
      funext i
      cases i using Fin.cases with
      | zero => simp [hcase.2.2]
      | succ j => simp
    · rintro ⟨z, π⟩ _
      dsimp only [term, kuhnSign]
      rw [Fin.val_last, sign_permExtendLast]
      have hpow : (-1 : ℤ) ^ (d + 1) * ((-1 : ℤ) ^ d * (Equiv.Perm.sign π : ℤ)) =
          -(Equiv.Perm.sign π : ℤ) := by
        have h1 : (-1 : ℤ) ^ (d + 1) * (-1 : ℤ) ^ d = -1 := by
          rw [← pow_add, show d + 1 + d = 2 * d + 1 by omega, pow_succ, pow_mul]
          norm_num
        linear_combination (Equiv.Perm.sign π : ℤ) * h1
      rw [hpow, neg_mul]
      congr 1
      have hfv : faceVals (evalW (Fin.cons (0 : ℤ) z, permExtendLast π)) (Fin.last (d + 1)) =
          fun k => H 0 (kuhnPt N (z, π) k) := by
        funext k
        simp only [faceVals, evalW, Fin.succAbove_last]
        have hsymm0 : (permExtendLast π).symm 0 = Fin.last d := by
          rw [Equiv.symm_apply_eq]; exact (permExtendLast_last π).symm
        have hsymm_succ : ∀ i : Fin d, (permExtendLast π).symm i.succ = (π.symm i).castSucc := fun i => by
          rw [Equiv.symm_apply_eq, permExtendLast_castSucc, Equiv.apply_symm_apply]
        have ht : ((kuhnVertex (Fin.cons (0 : ℤ) z, permExtendLast π) k.castSucc 0 : ℤ) : ℝ) /
            (M : ℝ) = 0 := by
          have hv0 : kuhnVertex (Fin.cons (0 : ℤ) z, permExtendLast π) k.castSucc 0 = 0 := by
            simp only [kuhnVertex, Fin.cons_zero, hsymm0, Fin.val_last, Fin.val_castSucc]
            have hnot : ¬ d < k.1 := not_lt.mpr (Nat.le_of_lt_succ k.2)
            simp [hnot]
          simp [hv0]
        have hx : (fun i : Fin d =>
            (kuhnVertex (Fin.cons (0 : ℤ) z, permExtendLast π) k.castSucc i.succ : ℝ) / (N : ℝ)) =
            kuhnPt N (z, π) k := by
          funext i
          simp only [kuhnPt, kuhnVertex, Fin.cons_succ, hsymm_succ, Fin.val_castSucc]
        rw [ht, hx]
      rw [hfv]
  omega

end FixedMeshHomotopy

/-! ## 5. Kuhn Barycentric Coordinates, Choquet PL Interpolation & Subdivision Invariance -/

section SubdivisionInvariance

/-- Fractional coordinate `N * u_i - z_i` inside cube `z` at mesh `N`. -/
def kuhnFrac {d : ℕ} (N : ℕ) (z : Fin d → ℤ) (u : Fin d → ℝ) (i : Fin d) : ℝ :=
  (N : ℝ) * u i - (z i : ℝ)

/-- Decreasing tail threshold `T_m` for Kuhn barycentric coordinates (`T_0 = 1`, `T_{d+1} = 0`). -/
def kuhnTail {d : ℕ} (N : ℕ) (σ : KuhnSimplex d) (u : Fin d → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 1
  else if hm : m - 1 < d then kuhnFrac N σ.1 u (σ.2 ⟨m - 1, hm⟩)
  else 0

/-- Explicit closed-form barycentric coordinates of `u : Fin d → ℝ` with respect to the
Kuhn simplex `σ` at scale `N`. -/
def kuhnBary {d : ℕ} (N : ℕ) (σ : KuhnSimplex d) (u : Fin d → ℝ) (k : Fin (d + 1)) : ℝ :=
  kuhnTail N σ u k.1 - kuhnTail N σ u (k.1 + 1)

lemma sum_kuhnBary {d : ℕ} (N : ℕ) (σ : KuhnSimplex d) (u : Fin d → ℝ) :
    ∑ k : Fin (d + 1), kuhnBary N σ u k = 1 := by
  unfold kuhnBary
  rw [Fin.sum_univ_eq_sum_range (fun m => kuhnTail N σ u m - kuhnTail N σ u (m + 1))]
  rw [Finset.sum_range_sub']
  have h0 : kuhnTail N σ u 0 = 1 := by simp [kuhnTail]
  have hd : kuhnTail N σ u (d + 1) = 0 := by simp [kuhnTail]
  rw [h0, hd, sub_zero]

lemma sum_kuhnBary_gt {d : ℕ} (N : ℕ) (σ : KuhnSimplex d) (u : Fin d → ℝ) (r : Fin d) :
    ∑ k : Fin (d + 1), (if r.1 < k.1 then (1 : ℝ) else 0) * kuhnBary N σ u k =
      kuhnFrac N σ.1 u (σ.2 r) := by
  -- Rewrite as a telescoping sum over `k ∈ [r + 1, d]`.
  have haux : ∀ m : ℕ, m ≤ d + 1 →
      ∑ j ∈ Finset.range m, (if r.1 < j then (1 : ℝ) else 0) * (kuhnTail N σ u j - kuhnTail N σ u (j + 1)) =
        if r.1 + 1 ≤ m then kuhnTail N σ u (r.1 + 1) - kuhnTail N σ u m else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      by_cases hrm : r.1 < m
      · have h1 : r.1 + 1 ≤ m := by omega
        have h2 : r.1 + 1 ≤ m + 1 := by omega
        simp only [hrm, h1, h2, ↓reduceIte, one_mul]
        ring
      · by_cases hre : r.1 = m
        · have h1 : ¬ r.1 + 1 ≤ m := by omega
          have h2 : r.1 + 1 ≤ m + 1 := by omega
          simp only [hrm, h1, h2, ↓reduceIte, zero_mul, add_zero, hre, sub_self]
        · have h1 : ¬ r.1 + 1 ≤ m := by omega
          have h2 : ¬ r.1 + 1 ≤ m + 1 := by omega
          simp [hrm, h1, h2]
  rw [Fin.sum_univ_eq_sum_range (fun j => (if r.1 < j then (1 : ℝ) else 0) *
    (kuhnTail N σ u j - kuhnTail N σ u (j + 1)))]
  rw [haux (d + 1) le_rfl]
  have hrle : r.1 + 1 ≤ d + 1 := by omega
  have hrne : r.1 + 1 ≠ 0 := Nat.succ_ne_zero r.1
  have hrlt : r.1 + 1 - 1 < d := by omega
  have hd0 : kuhnTail N σ u (d + 1) = 0 := by simp [kuhnTail]
  simp only [hrle, ↓reduceIte, hd0, sub_zero, kuhnTail, hrne, hrlt, ↓reduceDIte]
  congr 2
  apply Fin.ext
  simp

/-- Exact matrix-vector identity: `homMat (kuhnPt N σ) *ᵥ kuhnBary N σ u = homVec u`. -/
lemma homMat_kuhnPt_mulVec_kuhnBary {d : ℕ} {N : ℕ} (hN : 1 ≤ N)
    (σ : KuhnSimplex d) (u : Fin d → ℝ) :
    (homMat (kuhnPt N σ)).mulVec (kuhnBary N σ u) = homVec u := by
  rw [homMat_mulVec_eq_iff]
  refine ⟨sum_kuhnBary N σ u, fun i => ?_⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep : ∑ j : Fin (d + 1), kuhnPt N σ j i * kuhnBary N σ u j =
      ((σ.1 i : ℝ) / (N : ℝ)) * (∑ j : Fin (d + 1), kuhnBary N σ u j) +
      (1 / (N : ℝ)) * (∑ j : Fin (d + 1),
        (if (σ.2.symm i).1 < j.1 then (1 : ℝ) else 0) * kuhnBary N σ u j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kuhnPt, kuhnVertex, Int.cast_add]
    split_ifs <;> simp <;> ring
  rw [hstep, sum_kuhnBary, mul_one, sum_kuhnBary_gt, Equiv.apply_symm_apply, kuhnFrac]
  field_simp [hNne]
  ring

/-- Determinant of the Kuhn simplex matrix: `det (homMat (kuhnPt N σ)) = kuhnSign σ / N^d`. -/
lemma det_homMat_kuhnPt {d : ℕ} {N : ℕ} (σ : KuhnSimplex d) :
    (homMat (kuhnPt N σ)).det = (kuhnSign σ : ℝ) / (N : ℝ) ^ d := by
  rw [det_homMat_eq_det_edgeMat]
  -- Factor `edgeMat (kuhnPt N σ) = (1 / N) • (P * U)` where `P` is the permutation matrix of `σ.2`
  -- and `U` is the unit upper-triangular matrix `U j k = if j ≤ k then 1 else 0`.
  let P : Matrix (Fin d) (Fin d) ℝ := fun r j => if r = σ.2 j then 1 else 0
  let U : Matrix (Fin d) (Fin d) ℝ := fun j k => if j.1 ≤ k.1 then 1 else 0
  have hfac : edgeMat (kuhnPt N σ) = ((1 : ℝ) / (N : ℝ)) • (P * U) := by
    ext r k
    simp only [edgeMat, kuhnPt, kuhnVertex, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply]
    have hPU : ∑ j : Fin d, P r j * U j k = if (σ.2.symm r).1 ≤ k.1 then 1 else 0 := by
      rw [Finset.sum_eq_single (σ.2.symm r)]
      · simp [P, U]
      · intro j _ hj
        have hne : r ≠ σ.2 j := fun h => hj ((Equiv.symm_apply_eq _).mpr h).symm
        simp [P, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hPU]
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero, Fin.val_succ, Int.cast_add]
    have hiff : (σ.2.symm r).1 < k.1 + 1 ↔ (σ.2.symm r).1 ≤ k.1 := by omega
    simp only [hiff]
    split_ifs <;> simp <;> ring
  have hU_tri : Matrix.BlockTriangular U id := by
    intro a b hab
    have hnot : ¬ a.1 ≤ b.1 := not_le.mpr hab
    simp [U, hnot]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun a _ => ?_
    simp [U]
  have hP_det : P.det = (kuhnSign σ : ℝ) := by
    have hP_eq : P = (1 : Matrix (Fin d) (Fin d) ℝ).submatrix σ.2.symm id := by
      ext r j
      simp only [P, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      have hiff : r = σ.2 j ↔ σ.2.symm r = j := (Equiv.symm_apply_eq σ.2).symm
      simp only [hiff]
    rw [hP_eq, Matrix.det_permute, Matrix.det_one, mul_one, kuhnSign]
    have hsign_inv : (Equiv.Perm.sign σ.2.symm : ℤ) = (Equiv.Perm.sign σ.2 : ℤ) := by
      change (Equiv.Perm.sign σ.2⁻¹ : ℤ) = (Equiv.Perm.sign σ.2 : ℤ)
      rw [map_inv]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ.2) with hu | hu <;> simp [hu]
    exact_mod_cast hsign_inv
  rw [hfac, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hP_det, hU_det, mul_one,
    one_div, inv_pow, div_eq_mul_inv, mul_comm]

lemma det_homMat_kuhnPt_ne_zero {d : ℕ} {N : ℕ} (hN : 1 ≤ N) (σ : KuhnSimplex d) :
    (homMat (kuhnPt N σ)).det ≠ 0 := by
  rw [det_homMat_kuhnPt]
  have hsign_ne : (kuhnSign σ : ℝ) ≠ 0 := by
    unfold kuhnSign
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.2) with hu | hu <;> simp [hu]
  have hN_ne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
  exact div_ne_zero hsign_ne hN_ne

/-- Canonical Choquet lattice vertex at threshold `t ∈ (0, 1]` for `u : Fin d → ℝ` at mesh `N`. -/
def canonVertex {d : ℕ} (N : ℕ) (u : Fin d → ℝ) (t : ℝ) : Fin d → ℤ :=
  fun i => ⌊(N : ℝ) * u i⌋ + if t ≤ (N : ℝ) * u i - (⌊(N : ℝ) * u i⌋ : ℝ) then 1 else 0

/-- Scaled canonical Choquet point in `(1/N) ℤ^d`. -/
def canonPt {d : ℕ} (N : ℕ) (u : Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i => (canonVertex N u t i : ℝ) / (N : ℝ)

/-- Every canonical Choquet point lies within `1 / N` of `u` in `‖·‖` (sup norm). -/
lemma norm_canonPt_sub_le {d : ℕ} {N : ℕ} (hN : 1 ≤ N) (u : Fin d → ℝ) (t : ℝ) :
    ‖canonPt N u t - u‖ ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, canonPt, canonVertex, Real.norm_eq_abs]
  have hfl : (⌊(N : ℝ) * u i⌋ : ℝ) ≤ (N : ℝ) * u i := Int.floor_le _
  have hlt : (N : ℝ) * u i < (⌊(N : ℝ) * u i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  split_ifs
  · constructor
    · rw [div_sub' (ne_of_gt hNpos)]
      push_cast
      rw [div_le_iff₀ hNpos] at *
      -- Wait: prove directly using `div_le_div_of_nonneg_right`
      have h1 : -1 ≤ ((⌊(N : ℝ) * u i⌋ : ℝ) + 1) - (N : ℝ) * u i := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hNpos)
      have h3 : (((⌊(N : ℝ) * u i⌋ : ℝ) + 1) - (N : ℝ) * u i) / (N : ℝ) =
          ((⌊(N : ℝ) * u i⌋ : ℝ) + 1) / (N : ℝ) - u i := by field_simp [ne_of_gt hNpos]
      have h4 : (-1 : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by ring
      linarith
    · push_cast
      have h1 : ((⌊(N : ℝ) * u i⌋ : ℝ) + 1) - (N : ℝ) * u i ≤ 1 := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hNpos)
      have h3 : (((⌊(N : ℝ) * u i⌋ : ℝ) + 1) - (N : ℝ) * u i) / (N : ℝ) =
          ((⌊(N : ℝ) * u i⌋ : ℝ) + 1) / (N : ℝ) - u i := by field_simp [ne_of_gt hNpos]
      linarith
  · constructor
    · push_cast
      have h1 : -1 ≤ (⌊(N : ℝ) * u i⌋ : ℝ) - (N : ℝ) * u i := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hNpos)
      have h3 : ((⌊(N : ℝ) * u i⌋ : ℝ) - (N : ℝ) * u i) / (N : ℝ) =
          (⌊(N : ℝ) * u i⌋ : ℝ) / (N : ℝ) - u i := by field_simp [ne_of_gt hNpos]
      have h4 : (-1 : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by ring
      linarith
    · push_cast
      have h1 : (⌊(N : ℝ) * u i⌋ : ℝ) - (N : ℝ) * u i ≤ 1 := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hNpos)
      have h3 : ((⌊(N : ℝ) * u i⌋ : ℝ) - (N : ℝ) * u i) / (N : ℝ) =
          (⌊(N : ℝ) * u i⌋ : ℝ) / (N : ℝ) - u i := by field_simp [ne_of_gt hNpos]
      linarith

/-- Sorted list of distinct Choquet thresholds in `[0, 1]` for `u : Fin d → ℝ` at mesh `N`. -/
def threshSet {d : ℕ} (N : ℕ) (u : Fin d → ℝ) : Finset ℝ := by
  classical
  exact {0, 1} ∪ Finset.univ.image fun i : Fin d => (N : ℝ) * u i - (⌊(N : ℝ) * u i⌋ : ℝ)

def threshList {d : ℕ} (N : ℕ) (u : Fin d → ℝ) : List ℝ :=
  (threshSet N u).sort (· ≤ ·)

lemma threshList_pairwise {d : ℕ} (N : ℕ) (u : Fin d → ℝ) :
    (threshList N u).Pairwise (· < ·) :=
  (Finset.sortedLT_sort (threshSet N u)).pairwise

lemma threshList_length_ge_two {d : ℕ} (N : ℕ) (u : Fin d → ℝ) :
    2 ≤ (threshList N u).length := by
  have h0 : (0 : ℝ) ∈ threshSet N u := by simp [threshSet]
  have h1 : (1 : ℝ) ∈ threshSet N u := by simp [threshSet]
  have hsub : ({0, 1} : Finset ℝ) ⊆ threshSet N u := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : 2 ≤ (threshSet N u).card := by
    calc 2 = ({0, 1} : Finset ℝ).card := by norm_num
      _ ≤ (threshSet N u).card := Finset.card_le_card hsub
  simpa [threshList, Finset.length_sort] using hcard

lemma mem_threshList_bounds {d : ℕ} (N : ℕ) (u : Fin d → ℝ) {x : ℝ} (hx : x ∈ threshList N u) :
    0 ≤ x ∧ x ≤ 1 := by
  rw [threshList, Finset.mem_sort] at hx
  simp only [threshSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with (rfl | rfl) | ⟨i, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (by linarith [Int.lt_floor_add_one ((N : ℝ) * u i)])⟩

lemma threshList_getElem_zero {d : ℕ} (N : ℕ) (u : Fin d → ℝ) :
    (threshList N u)[0]'(by have := threshList_length_ge_two N u; omega) = 0 := by
  have h0mem : (0 : ℝ) ∈ threshList N u := by rw [threshList, Finset.mem_sort]; simp [threshSet]
  obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h0mem
  have hle : (threshList N u)[0]'(by have := threshList_length_ge_two N u; omega) ≤ 0 := by
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact le_of_eq hval
    · rw [← hval]
      exact le_of_lt (List.pairwise_iff_getElem.mp (threshList_pairwise N u) 0 idx _ hidx hpos)
  have hge := (mem_threshList_bounds N u (List.getElem_mem _)).1
  linarith

lemma threshList_getElem_last {d : ℕ} (N : ℕ) (u : Fin d → ℝ) :
    (threshList N u)[(threshList N u).length - 1]'(by have := threshList_length_ge_two N u; omega) = 1 := by
  have h1mem : (1 : ℝ) ∈ threshList N u := by rw [threshList, Finset.mem_sort]; simp [threshSet]
  obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h1mem
  have hge : 1 ≤ (threshList N u)[(threshList N u).length - 1]'(by have := threshList_length_ge_two N u; omega) := by
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt
    · simp only [← heq]; exact le_of_eq hval.symm
    · rw [← hval]
      exact le_of_lt (List.pairwise_iff_getElem.mp (threshList_pairwise N u) idx _ hidx _ hlt)
  have hle := (mem_threshList_bounds N u (List.getElem_mem _)).2
  linarith

/-- Choquet piecewise-linear interpolation of `f : (Fin d → ℝ) → (Fin d → ℝ)` on the Kuhn
triangulation of mesh `N`. -/
def plInterp {d : ℕ} (N : ℕ) (f : (Fin d → ℝ) → (Fin d → ℝ)) (u : Fin d → ℝ) : Fin d → ℝ :=
  let L := threshList N u
  ∑ k : Fin (L.length - 1),
    (L[k.1 + 1]'(by have := threshList_length_ge_two N u; omega) -
     L[k.1]'(by have := threshList_length_ge_two N u; omega)) •
      f (canonPt N u ((L[k.1]'(by have := threshList_length_ge_two N u; omega) +
        L[k.1 + 1]'(by have := threshList_length_ge_two N u; omega)) / 2))

/-- Uniform approximation bound for `plInterp`: if `‖f v - f u‖ ≤ η` on the `1/N`-ball around `u`,
then `‖plInterp N f u - f u‖ ≤ η`. -/
lemma norm_plInterp_sub_le {d : ℕ} {N : ℕ} (hN : 1 ≤ N)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (u : Fin d → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hosc : ∀ v : Fin d → ℝ, ‖v - u‖ ≤ 1 / (N : ℝ) → ‖f v - f u‖ ≤ η) :
    ‖plInterp N f u - f u‖ ≤ η := by
  set L := threshList N u with hL_def
  have hlen : 2 ≤ L.length := threshList_length_ge_two N u
  let w : Fin (L.length - 1) → ℝ := fun k =>
    L[k.1 + 1]'(by omega) - L[k.1]'(by omega)
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by
    dsimp only [w]
    have hlt := List.pairwise_iff_getElem.mp (threshList_pairwise N u) k.1 (k.1 + 1)
      (by omega) (by omega) (Nat.lt_succ_self k.1)
    linarith
  have hw_sum : ∑ k : Fin (L.length - 1), w k = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if h : j + 1 < L.length then L[j + 1]'h - L[j]'(by omega) else 0)]
    · have htel : ∀ m ≤ L.length - 1,
          ∑ j ∈ Finset.range m, (if h : j + 1 < L.length then L[j + 1]'h - L[j]'(by omega) else 0) =
            L[m]'(by omega) - L[0]'(by omega) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ, ih (by omega), dif_pos (by omega)]
          ring
      rw [htel (L.length - 1) le_rfl, threshList_getElem_last, threshList_getElem_zero, sub_zero]
  have hdiff : plInterp N f u - f u =
      ∑ k : Fin (L.length - 1), w k •
        (f (canonPt N u ((L[k.1]'(by omega) + L[k.1 + 1]'(by omega)) / 2)) - f u) := by
    unfold plInterp
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  rw [hdiff]
  calc ‖∑ k : Fin (L.length - 1), w k •
          (f (canonPt N u ((L[k.1]'(by omega) + L[k.1 + 1]'(by omega)) / 2)) - f u)‖
      ≤ ∑ k : Fin (L.length - 1), ‖w k •
          (f (canonPt N u ((L[k.1]'(by omega) + L[k.1 + 1]'(by omega)) / 2)) - f u)‖ :=
        norm_sum_le _ _
    _ = ∑ k : Fin (L.length - 1), w k *
          ‖f (canonPt N u ((L[k.1]'(by omega) + L[k.1 + 1]'(by omega)) / 2)) - f u‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn k)]
    _ ≤ ∑ k : Fin (L.length - 1), w k * η :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (hosc _ (norm_canonPt_sub_le hN u _)) (hw_nn k)
    _ = (∑ k : Fin (L.length - 1), w k) * η := (Finset.sum_mul _ _ _).symm
    _ = η := by rw [hw_sum, one_mul]

/-- **Exact Affine Agreement of Choquet PL Interpolation:**
For ANY Kuhn simplex `σ` at mesh `N ≥ 1` and ANY point `u` in the closed simplex `σ`
(`∀ k, 0 ≤ kuhnBary N σ u k`), `plInterp N f u` equals the affine interpolation of `f` on `σ`! -/
lemma plInterp_eq_simplex_affine {d : ℕ} {N : ℕ} (hN : 1 ≤ N)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (σ : KuhnSimplex d) (u : Fin d → ℝ)
    (hmem : ∀ k : Fin (d + 1), 0 ≤ kuhnBary N σ u k) :
    plInterp N f u = ∑ k : Fin (d + 1), kuhnBary N σ u k • f (kuhnPt N σ k) := by
  classical
  -- Step 1: `kuhnTail N σ u m` is nonincreasing in `m`, from `1` down to `0`, and every value
  -- lies in `threshSet N u`!
  have htail_anti : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → m₂ ≤ d + 1 →
      kuhnTail N σ u m₂ ≤ kuhnTail N σ u m₁ := by
    intro m₁ m₂ hle hm₂
    induction hle with
    | refl => exact le_rfl
    | @step m h1 ih =>
      have hstep : kuhnTail N σ u (m + 1) ≤ kuhnTail N σ u m := by
        have hk := hmem ⟨m, by omega⟩
        unfold kuhnBary at hk
        linarith
      exact le_trans hstep (ih (by omega))
  have htail_bounds : ∀ m ≤ d + 1, 0 ≤ kuhnTail N σ u m ∧ kuhnTail N σ u m ≤ 1 := by
    intro m hm
    have h0 : kuhnTail N σ u 0 = 1 := by simp [kuhnTail]
    have hd : kuhnTail N σ u (d + 1) = 0 := by simp [kuhnTail]
    exact ⟨hd ▸ htail_anti m (d + 1) hm le_rfl, h0 ▸ htail_anti 0 m (Nat.zero_le m) hm⟩
  have hfrac_bounds : ∀ i : Fin d, 0 ≤ kuhnFrac N σ.1 u i ∧ kuhnFrac N σ.1 u i ≤ 1 := by
    intro i
    let r := σ.2.symm i
    have ht := htail_bounds (r.1 + 1) (by omega)
    have heq : kuhnTail N σ u (r.1 + 1) = kuhnFrac N σ.1 u i := by
      simp only [kuhnTail, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, r.2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    rwa [heq] at ht
  -- Step 2: Every `kuhnTail N σ u m` (`m ≤ d + 1`) belongs to `threshSet N u`!
  have htail_in_thresh : ∀ m ≤ d + 1, kuhnTail N σ u m ∈ threshSet N u := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp [kuhnTail, threshSet]
    · by_cases hmd : m - 1 < d
      · have heq : kuhnTail N σ u m = kuhnFrac N σ.1 u (σ.2 ⟨m - 1, hmd⟩) := by
          simp [kuhnTail, hm0, hmd]
        rw [heq]
        set i := σ.2 ⟨m - 1, hmd⟩
        have hfb := hfrac_bounds i
        rcases eq_or_lt_of_le hfb.2 with h1 | hlt1
        · rw [h1]; simp [threshSet]
        · have hfl : ⌊(N : ℝ) * u i⌋ = σ.1 i := by
            rw [Int.floor_eq_iff]
            unfold kuhnFrac at hfb hlt1
            exact ⟨by linarith, by linarith⟩
          simp only [threshSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right
          exact ⟨i, by unfold kuhnFrac; rw [hfl]⟩
      · have heq : kuhnTail N σ u m = 0 := by simp [kuhnTail, hm0, hmd]
        rw [heq]; simp [threshSet]
  -- Step 3: For any `k : Fin (d + 1)` and any `t` with `kuhnTail (k + 1) < t ∧ t ≤ kuhnTail k`:
  -- `canonVertex N u t = kuhnVertex σ k`!
  have hcanon_eq : ∀ (k : Fin (d + 1)) (t : ℝ),
      kuhnTail N σ u (k.1 + 1) < t → t ≤ kuhnTail N σ u k.1 →
      canonVertex N u t = kuhnVertex σ k := by
    intro k t hgt hle
    have ht_pos : 0 < t := lt_of_le_of_lt (htail_bounds (k.1 + 1) (by omega)).1 hgt
    funext i
    let r := σ.2.symm i
    have htr : kuhnTail N σ u (r.1 + 1) = kuhnFrac N σ.1 u i := by
      simp only [kuhnTail, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, r.2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    have hfb := hfrac_bounds i
    simp only [canonVertex, kuhnVertex]
    rcases eq_or_lt_of_le hfb.2 with h1 | hlt1
    · -- `N * u i = σ.1 i + 1`, so `⌊N * u i⌋ = σ.1 i + 1`, frac is `0 < t`, and `r.1 < k.1`!
      have hfl : ⌊(N : ℝ) * u i⌋ = σ.1 i + 1 := by
        rw [Int.floor_eq_iff]; unfold kuhnFrac at h1; push_cast; constructor <;> linarith
      have hfrac0 : (N : ℝ) * u i - (⌊(N : ℝ) * u i⌋ : ℝ) = 0 := by
        rw [hfl]; unfold kuhnFrac at h1; push_cast; linarith
      have hrk : r.1 < k.1 := by
        by_contra hnot
        have h1' : kuhnTail N σ u (k.1 + 1) ≥ kuhnTail N σ u (r.1 + 1) :=
          htail_anti (k.1 + 1) (r.1 + 1) (by omega) (by omega)
        have h2' := (htail_bounds k.1 (by omega)).2
        linarith
      simp only [hfl, hfrac0, not_le.mpr ht_pos, ↓reduceIte, add_zero, hrk, r]
    · have hfl : ⌊(N : ℝ) * u i⌋ = σ.1 i := by
        rw [Int.floor_eq_iff]; unfold kuhnFrac at hfb hlt1; exact ⟨by linarith, by linarith⟩
      rw [hfl]
      congr 1
      have hfrac_eq : (N : ℝ) * u i - (σ.1 i : ℝ) = kuhnTail N σ u (r.1 + 1) := htr.symm
      rw [hfrac_eq]
      by_cases hrk : r.1 < k.1
      · have hle_tr : kuhnTail N σ u k.1 ≤ kuhnTail N σ u (r.1 + 1) :=
          htail_anti (r.1 + 1) k.1 (by omega) (by omega)
        have htle : t ≤ kuhnTail N σ u (r.1 + 1) := le_trans hle hle_tr
        simp [hrk, htle, r]
      · have hge_tr : kuhnTail N σ u (r.1 + 1) ≤ kuhnTail N σ u (k.1 + 1) :=
          htail_anti (k.1 + 1) (r.1 + 1) (by omega) (by omega)
        have hnot : ¬ t ≤ kuhnTail N σ u (r.1 + 1) := not_le.mpr (lt_of_le_of_lt hge_tr hgt)
        simp [hrk, hnot, r]
  -- Step 4: Partition the intervals of `L = threshList N u` by which `k : Fin (d + 1)` satisfies
  -- `kuhnTail (k + 1) ≤ L[j] < L[j + 1] ≤ kuhnTail k`!
  set L := threshList N u with hL_def
  have hlen : 2 ≤ L.length := threshList_length_ge_two N u
  have hL_lt : ∀ j : Fin (L.length - 1), L[j.1]'(by omega) < L[j.1 + 1]'(by omega) := fun j =>
    List.pairwise_iff_getElem.mp (threshList_pairwise N u) j.1 (j.1 + 1) (by omega) (by omega)
      (Nat.lt_succ_self j.1)
  -- For every interval `j`, there is a unique `k` with `kuhnTail (k + 1) ≤ L[j]` and `L[j + 1] ≤ kuhnTail k`.
  have hsub_sum : ∀ k : Fin (d + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (L.length - 1) =>
        kuhnTail N σ u (k.1 + 1) ≤ L[j.1]'(by omega) ∧ L[j.1 + 1]'(by omega) ≤ kuhnTail N σ u k.1),
        (L[j.1 + 1]'(by omega) - L[j.1]'(by omega)) = kuhnBary N σ u k := by
    intro k
    have hmem_hi : kuhnTail N σ u k.1 ∈ L := by
      rw [hL_def, threshList, Finset.mem_sort]; exact htail_in_thresh k.1 (by omega)
    have hmem_lo : kuhnTail N σ u (k.1 + 1) ∈ L := by
      rw [hL_def, threshList, Finset.mem_sort]; exact htail_in_thresh (k.1 + 1) (by omega)
    obtain ⟨a, ha, hLa⟩ := List.getElem_of_mem hmem_lo
    obtain ⟨b, hb, hLb⟩ := List.getElem_of_mem hmem_hi
    have hab : a ≤ b := by
      by_contra hnot
      have hgt := List.pairwise_iff_getElem.mp (threshList_pairwise N u) b a hb ha (not_le.mp hnot)
      have hle := htail_anti k.1 (k.1 + 1) (Nat.le_succ _) (by omega)
      linarith
    have hfilt_eq : Finset.univ.filter (fun j : Fin (L.length - 1) =>
        kuhnTail N σ u (k.1 + 1) ≤ L[j.1]'(by omega) ∧ L[j.1 + 1]'(by omega) ≤ kuhnTail N σ u k.1) =
        Finset.univ.filter (fun j : Fin (L.length - 1) => a ≤ j.1 ∧ j.1 < b) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hLa, ← hLb]
      have hiff1 : L[a]'ha ≤ L[j.1]'(by omega) ↔ a ≤ j.1 := by
        constructor
        · intro h; by_contra hlt
          exact not_lt_of_ge h (List.pairwise_iff_getElem.mp (threshList_pairwise N u) _ _ _ _ (not_le.mp hlt))
        · intro h; rcases eq_or_lt_of_le h with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (List.pairwise_iff_getElem.mp (threshList_pairwise N u) _ _ _ _ hlt)
      have hiff2 : L[j.1 + 1]'(by omega) ≤ L[b]'hb ↔ j.1 < b := by
        constructor
        · intro h; by_contra hle
          have hlt : b < j.1 + 1 := by omega
          exact not_lt_of_ge h (List.pairwise_iff_getElem.mp (threshList_pairwise N u) _ _ _ _ hlt)
        · intro h; rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with heq | hlt
          · simp [heq]
          · exact le_of_lt (List.pairwise_iff_getElem.mp (threshList_pairwise N u) _ _ _ _ hlt)
      rw [hiff1, hiff2]
    rw [hfilt_eq]
    have htel : ∀ m ≤ b, a ≤ m →
        ∑ j ∈ Finset.univ.filter (fun j : Fin (L.length - 1) => a ≤ j.1 ∧ j.1 < m),
          (L[j.1 + 1]'(by omega) - L[j.1]'(by omega)) = L[m]'(by omega) - L[a]'ha := by
      intro m
      induction m with
      | zero =>
        intro _ ha0
        have ha_eq : a = 0 := by omega
        subst ha_eq
        simp
      | succ m ih =>
        intro hmb ham
        by_cases hma : a = m + 1
        · subst hma
          have hempty : Finset.univ.filter (fun j : Fin (L.length - 1) => m + 1 ≤ j.1 ∧ j.1 < m + 1) = ∅ := by
            ext j; simp; omega
          rw [hempty, Finset.sum_empty, sub_self]
        · have ham' : a ≤ m := by omega
          let jm : Fin (L.length - 1) := ⟨m, by omega⟩
          have hsplit : Finset.univ.filter (fun j : Fin (L.length - 1) => a ≤ j.1 ∧ j.1 < m + 1) =
              insert jm (Finset.univ.filter (fun j : Fin (L.length - 1) => a ≤ j.1 ∧ j.1 < m)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]
            omega
          have hnot : jm ∉ Finset.univ.filter (fun j : Fin (L.length - 1) => a ≤ j.1 ∧ j.1 < m) := by
            simp [jm]
          rw [hsplit, Finset.sum_insert hnot, ih (by omega) ham']
          dsimp only [jm]
          ring
    rw [htel b le_rfl hab, hLb, hLa]
    rfl
  -- Every `j : Fin (L.length - 1)` belongs to a unique `k : Fin (d + 1)`.
  have hex_uniq : ∀ j : Fin (L.length - 1),
      ∃! k : Fin (d + 1),
        kuhnTail N σ u (k.1 + 1) ≤ L[j.1]'(by omega) ∧ L[j.1 + 1]'(by omega) ≤ kuhnTail N σ u k.1 := by
    intro j
    let mid := (L[j.1]'(by omega) + L[j.1 + 1]'(by omega)) / 2
    have hmid_gt : L[j.1]'(by omega) < mid := by dsimp only [mid]; linarith [hL_lt j]
    have hmid_lt : mid < L[j.1 + 1]'(by omega) := by dsimp only [mid]; linarith [hL_lt j]
    -- Find largest `k` with `mid ≤ kuhnTail k`!
    let S := Finset.univ.filter fun k : Fin (d + 1) => mid ≤ kuhnTail N σ u k.1
    have hS_ne : S.Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩⟩
      have h0 : kuhnTail N σ u 0 = 1 := by simp [kuhnTail]
      rw [h0]
      exact le_of_lt (lt_of_lt_of_le hmid_lt (mem_threshList_bounds N u (List.getElem_mem _)).2)
    let k := S.max' hS_ne
    have hk_ge : mid ≤ kuhnTail N σ u k.1 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have hk_lt : kuhnTail N σ u (k.1 + 1) < mid := by
      by_cases hkd : k.1 = d
      · have hd0 : kuhnTail N σ u (k.1 + 1) = 0 := by rw [hkd]; simp [kuhnTail]
        rw [hd0]
        exact lt_of_le_of_lt (mem_threshList_bounds N u (List.getElem_mem _)).1 hmid_gt
      · by_contra hnot
        have hmem : (⟨k.1 + 1, by omega⟩ : Fin (d + 1)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
        have hle := Finset.le_max' S ⟨k.1 + 1, by omega⟩ hmem
        exact absurd hle (not_le.mpr (by change k.1 < k.1 + 1; omega))
    -- Since `kuhnTail k` and `kuhnTail (k + 1)` are in `L` (and no element of `L` lies strictly
    -- between `L[j]` and `L[j + 1]`), we must have `kuhnTail (k + 1) ≤ L[j]` and `L[j + 1] ≤ kuhnTail k`!
    have hno_between : ∀ x ∈ L, x ≤ L[j.1]'(by omega) ∨ L[j.1 + 1]'(by omega) ≤ x := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      by_cases hj : idx ≤ j.1
      · left
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp (threshList_pairwise N u) _ _ _ _ hlt)
      · right
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (not_le.mp hj)) with heq | hlt
        · simp [heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp (threshList_pairwise N u) _ _ _ _ hlt)
    have hlo : kuhnTail N σ u (k.1 + 1) ≤ L[j.1]'(by omega) := by
      have hm : kuhnTail N σ u (k.1 + 1) ∈ L := by
        rw [hL_def, threshList, Finset.mem_sort]; exact htail_in_thresh (k.1 + 1) (by omega)
      rcases hno_between _ hm with h1 | h2
      · exact h1
      · linarith
    have hhi : L[j.1 + 1]'(by omega) ≤ kuhnTail N σ u k.1 := by
      have hm : kuhnTail N σ u k.1 ∈ L := by
        rw [hL_def, threshList, Finset.mem_sort]; exact htail_in_thresh k.1 (by omega)
      rcases hno_between _ hm with h1 | h2
      · linarith
      · exact h2
    refine ⟨k, ⟨hlo, hhi⟩, fun k' ⟨hlo', hhi'⟩ => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := htail_anti (k'.1 + 1) k.1 (by omega) (by omega)
      linarith [hL_lt j]
    · have h1 := htail_anti (k.1 + 1) k'.1 (by omega) (by omega)
      linarith [hL_lt j]
  -- Now re-index `plInterp N f u` by grouping `j` according to its unique `k`!
  unfold plInterp
  let bucket : Fin (d + 1) → Finset (Fin (L.length - 1)) := fun k =>
    Finset.univ.filter fun j =>
      kuhnTail N σ u (k.1 + 1) ≤ L[j.1]'(by omega) ∧ L[j.1 + 1]'(by omega) ≤ kuhnTail N σ u k.1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (d + 1)))) bucket := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    obtain ⟨k₀, _, huniq⟩ := hex_uniq j
    exact hne ((huniq k₁ h1).trans (huniq k₂ h2).symm)
  have hcov : (Finset.univ : Finset (Fin (d + 1))).biUnion bucket = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter, iff_true]
    obtain ⟨k, hk, _⟩ := hex_uniq j
    exact ⟨k, hk⟩
  calc ∑ j : Fin (L.length - 1),
        (L[j.1 + 1]'(by omega) - L[j.1]'(by omega)) •
          f (canonPt N u ((L[j.1]'(by omega) + L[j.1 + 1]'(by omega)) / 2))
      = ∑ j ∈ (Finset.univ : Finset (Fin (d + 1))).biUnion bucket,
          (L[j.1 + 1]'(by omega) - L[j.1]'(by omega)) •
            f (canonPt N u ((L[j.1]'(by omega) + L[j.1 + 1]'(by omega)) / 2)) := by
        rw [hcov]
    _ = ∑ k : Fin (d + 1), ∑ j ∈ bucket k,
          (L[j.1 + 1]'(by omega) - L[j.1]'(by omega)) •
            f (canonPt N u ((L[j.1]'(by omega) + L[j.1 + 1]'(by omega)) / 2)) :=
        Finset.sum_biUnion hdisj
    _ = ∑ k : Fin (d + 1), ∑ j ∈ bucket k,
          (L[j.1 + 1]'(by omega) - L[j.1]'(by omega)) • f (kuhnPt N σ k) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
        have hjb := (Finset.mem_filter.mp hj).2
        have hmid_gt : kuhnTail N σ u (k.1 + 1) < (L[j.1]'(by omega) + L[j.1 + 1]'(by omega)) / 2 := by
          linarith [hL_lt j]
        have hmid_le : (L[j.1]'(by omega) + L[j.1 + 1]'(by omega)) / 2 ≤ kuhnTail N σ u k.1 := by
          linarith [hL_lt j]
        have hpt : canonPt N u ((L[j.1]'(by omega) + L[j.1 + 1]'(by omega)) / 2) = kuhnPt N σ k := by
          funext i; simp only [canonPt, kuhnPt, hcanon_eq k _ hmid_gt hmid_le]
        rw [hpt]
    _ = ∑ k : Fin (d + 1), kuhnBary N σ u k • f (kuhnPt N σ k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_smul, hsub_sum k]

/-- Fine sub-cubes inside a coarse cube set `Z` under `k`-fold refinement (`k ≥ 1`). -/
def refineCells {d : ℕ} (k : ℕ) (Z : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) := by
  classical
  exact (Z ×ˢ (Finset.univ : Finset (Fin d → Fin k))).image
    fun p i => (k : ℤ) * p.1 i + (p.2 i).1

/-- Parent permutation `parentPerm q τ` of the unique coarse Kuhn simplex containing the fine
simplex `(k * z + q, τ)`: sorts coordinates `i` by `q i` descending, breaking ties by `τ.symm i`
ascending. -/
def parentPerm {d k : ℕ} (q : Fin d → Fin k) (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  let key : Fin d → ℕ × ℕ := fun i => (k - 1 - (q i).1, (τ.symm i).1)
  Tuple.sort key

lemma parentPerm_key_strictMono {d k : ℕ} (q : Fin d → Fin k) (τ : Equiv.Perm (Fin d)) :
    StrictMono (fun r : Fin d => (k - 1 - (q (parentPerm q τ r)).1, (τ.symm (parentPerm q τ r)).1)) := by
  let key : Fin d → ℕ × ℕ := fun i => (k - 1 - (q i).1, (τ.symm i).1)
  have hmono : Monotone (key ∘ Tuple.sort key) := Tuple.monotone_sort key
  have hinj : Function.Injective (key ∘ Tuple.sort key) := by
    intro a b hab
    have h2 : (τ.symm (Tuple.sort key a)).1 = (τ.symm (Tuple.sort key b)).1 :=
      congrArg Prod.snd hab
    exact (Tuple.sort key).injective (τ.symm.injective (Fin.ext h2))
  exact hmono.strictMono_of_injective hinj

/-- Every vertex of the fine simplex `(k * z + q, τ)` at scale `k * N` lies in the closed coarse
simplex `(z, parentPerm q τ)` at scale `N`! -/
lemma kuhnPt_fine_mem_coarse {d N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (z : Fin d → ℤ) (q : Fin d → Fin k) (τ : Equiv.Perm (Fin d)) (m : Fin (d + 1)) :
    ∀ r : Fin (d + 1),
      0 ≤ kuhnBary N (z, parentPerm q τ) (kuhnPt (k * N) (fun i => (k : ℤ) * z i + (q i).1, τ) m) r := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set π := parentPerm q τ
  set u := kuhnPt (k * N) (fun i => (k : ℤ) * z i + (q i).1, τ) m
  have hfrac : ∀ i : Fin d,
      kuhnFrac N z u i = ((q i).1 + if (τ.symm i).1 < m.1 then (1 : ℝ) else 0) / (k : ℝ) := by
    intro i
    simp only [kuhnFrac, u, kuhnPt, kuhnVertex, Nat.cast_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    split_ifs <;> field_simp [ne_of_gt hNpos, ne_of_gt hkpos] <;> ring
  have hbounds : ∀ i : Fin d, 0 ≤ kuhnFrac N z u i ∧ kuhnFrac N z u i ≤ 1 := by
    intro i
    rw [hfrac i]
    have hqle : ((q i).1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (q i).2
    constructor
    · split_ifs <;> positivity
    · split_ifs
      · exact (div_le_one hkpos).mpr hqle
      · rw [add_zero]; exact (div_le_one hkpos).mpr (by linarith)
  have hanti : ∀ r₁ r₂ : Fin d, r₁ < r₂ → kuhnFrac N z u (π r₂) ≤ kuhnFrac N z u (π r₁) := by
    intro r₁ r₂ hlt
    rw [hfrac, hfrac]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hkpos)
    have hkey := parentPerm_key_strictMono q τ hlt
    rw [Prod.lt_iff] at hkey
    rcases hkey with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hqlt : (q (π r₂)).1 < (q (π r₁)).1 := by
        have hlt1 := (q (π r₁)).2
        have hlt2 := (q (π r₂)).2
        omega
      have hqle : ((q (π r₂)).1 : ℝ) + 1 ≤ ((q (π r₁)).1 : ℝ) := by exact_mod_cast hqlt
      split_ifs <;> linarith
    · have hqeq : (q (π r₁)).1 = (q (π r₂)).1 := by
        have hlt1 := (q (π r₁)).2
        have hlt2 := (q (π r₂)).2
        omega
      rw [hqeq]
      split_ifs with h_a h_b h_b
      · linarith
      · omega
      · linarith
      · linarith
  intro r
  unfold kuhnBary kuhnTail
  by_cases hr0 : r.1 = 0
  · simp only [hr0, ↓reduceIte, Nat.zero_add, one_ne_zero, Nat.sub_self]
    by_cases hd0 : 0 < d
    · simp only [hd0, ↓reduceDIte]
      linarith [(hbounds (π ⟨0, hd0⟩)).2]
    · simp only [hd0, ↓reduceDIte]; norm_num
  · have hrl : r.1 - 1 < d := by omega
    simp only [hr0, ↓reduceIte, hrl, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    by_cases hrd : r.1 < d
    · simp only [hrd, ↓reduceDIte]
      have hlt : (⟨r.1 - 1, hrl⟩ : Fin d) < ⟨r.1, hrd⟩ := by change r.1 - 1 < r.1; omega
      linarith [hanti ⟨r.1 - 1, hrl⟩ ⟨r.1, hrd⟩ hlt]
    · simp only [hrd, ↓reduceDIte]
      linarith [(hbounds (π ⟨r.1 - 1, hrl⟩)).1]

/-- **Kuhn Subdivision Invariance Theorem (`cellDeg_refine_plInterp`):**
For ANY `N ≥ 1`, `k ≥ 1`, finite cube set `Z`, and ANY function `f : (Fin d → ℝ) → (Fin d → ℝ)`,
the simplicial degree of `plInterp N f` on the `k`-fold refined mesh `k * N` equals the coarse
simplicial degree of `f` on `Z` at mesh `N`! -/
theorem cellDeg_refine_plInterp {d N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (Z : Finset (Fin d → ℤ)) (f : (Fin d → ℝ) → (Fin d → ℝ)) :
    cellDeg (k * N) (refineCells k Z) (plInterp N f) = cellDeg N Z f := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKN : 1 ≤ k * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  -- Step 1: Decompose `refineCells k Z` as a disjoint union over `z ∈ Z` of `q : Fin d → Fin k`.
  have hinj_ref : ∀ p₁ ∈ Z ×ˢ (Finset.univ : Finset (Fin d → Fin k)),
      ∀ p₂ ∈ Z ×ˢ (Finset.univ : Finset (Fin d → Fin k)),
      (fun i => (k : ℤ) * p₁.1 i + (p₁.2 i).1) = (fun i => (k : ℤ) * p₂.1 i + (p₂.2 i).1) →
      p₁ = p₂ := by
    rintro ⟨z₁, q₁⟩ _ ⟨z₂, q₂⟩ _ heq
    have hcoord : ∀ i : Fin d, z₁ i = z₂ i ∧ q₁ i = q₂ i := fun i => by
      have hi := congrFun heq i
      have h1 := (q₁ i).2
      have h2 := (q₂ i).2
      have hq : (q₁ i).1 = (q₂ i).1 := by omega
      exact ⟨by omega, Fin.ext hq⟩
    exact Prod.ext (funext fun i => (hcoord i).1) (funext fun i => (hcoord i).2)
  unfold cellDeg
  rw [refineCells, Finset.sum_image hinj_ref, Finset.sum_product]
  -- Reduce to proving equality for each fixed coarse cube `z ∈ Z`!
  refine Finset.sum_congr rfl fun z _ => ?_
  -- Group the inner sum over `(q, τ)` by `π = parentPerm q τ`!
  rw [← Finset.sum_product']
  let bucket : Equiv.Perm (Fin d) → Finset ((Fin d → Fin k) × Equiv.Perm (Fin d)) :=
    fun π => Finset.univ.filter fun p => parentPerm p.1 p.2 = π
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin d)))) bucket := by
    intro π₁ _ π₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcov : (Finset.univ : Finset (Equiv.Perm (Fin d))).biUnion bucket = Finset.univ := by
    ext p; simp [bucket]
  rw [← hcov, Finset.sum_biUnion hdisj]
  -- Now prove equality for EACH fixed coarse simplex `σ = (z, π)`!
  refine Finset.sum_congr rfl fun π _ => ?_
  let σ : KuhnSimplex d := (z, π)
  let wCoarse : Fin (d + 1) → Fin d → ℝ := fun m => f (kuhnPt N σ m)
  let subSimplex : (Fin d → Fin k) × Equiv.Perm (Fin d) → KuhnSimplex d :=
    fun p => (fun i => (k : ℤ) * z i + (p.1 i).1, p.2)
  let wFine : (Fin d → Fin k) × Equiv.Perm (Fin d) → Fin (d + 1) → Fin d → ℝ :=
    fun p m => plInterp N f (kuhnPt (k * N) (subSimplex p) m)
  -- Key matrix factorization on every `p ∈ bucket π`:
  -- `homMat (wFine p) = homMat wCoarse * (homMat (kuhnPt N σ))⁻¹ * homMat (kuhnPt (k*N) (subSimplex p))`!
  have hunit_σ : IsUnit (homMat (kuhnPt N σ)).det :=
    isUnit_iff_ne_zero.mpr (det_homMat_kuhnPt_ne_zero hN σ)
  have hmat_fac : ∀ p ∈ bucket π,
      homMat (wFine p) =
        homMat wCoarse * ((homMat (kuhnPt N σ))⁻¹ * homMat (kuhnPt (k * N) (subSimplex p))) := by
    intro p hp
    have hpar : parentPerm p.1 p.2 = π := (Finset.mem_filter.mp hp).2
    -- Compare column by column (`j : Fin (d + 1)`):
    ext i j
    have hcol : (homMat (wFine p)).mulVec (Pi.single j 1) =
        (homMat wCoarse * ((homMat (kuhnPt N σ))⁻¹ * homMat (kuhnPt (k * N) (subSimplex p)))).mulVec
          (Pi.single j 1) := by
      have hLHS : (homMat (wFine p)).mulVec (Pi.single j 1) = homVec (wFine p j) := by
        funext a; simp [Matrix.mulVec, dotProduct, homMat, homVec]
      have hRHS1 : (homMat (kuhnPt (k * N) (subSimplex p))).mulVec (Pi.single j 1) =
          homVec (kuhnPt (k * N) (subSimplex p) j) := by
        funext a; simp [Matrix.mulVec, dotProduct, homMat, homVec]
      have hRHS2 : (homMat (kuhnPt N σ))⁻¹.mulVec (homVec (kuhnPt (k * N) (subSimplex p) j)) =
          kuhnBary N σ (kuhnPt (k * N) (subSimplex p) j) := by
        have h := congrArg (homMat (kuhnPt N σ))⁻¹.mulVec
          (homMat_kuhnPt_mulVec_kuhnBary hN σ (kuhnPt (k * N) (subSimplex p) j))
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit_σ, Matrix.one_mulVec] at h
      rw [hLHS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRHS1, hRHS2]
      have hpl : wFine p j =
          ∑ m : Fin (d + 1), kuhnBary N σ (kuhnPt (k * N) (subSimplex p) j) m • wCoarse m := by
        dsimp only [wFine, wCoarse]
        refine plInterp_eq_simplex_affine hN f σ _ ?_
        rw [show σ = (z, parentPerm p.1 p.2) by rw [hpar]]
        exact kuhnPt_fine_mem_coarse hN hk z p.1 p.2 j
      rw [hpl]
      symm
      rw [homMat_mulVec_eq_iff]
      refine ⟨sum_kuhnBary N σ _, fun r => ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => mul_comm _ _
    have := congrFun hcol i
    simpa [Matrix.mulVec, dotProduct] using this
  -- Determinant formula for `p ∈ bucket π`:
  have hdet_fac : ∀ p ∈ bucket π,
      (homMat (wFine p)).det =
        (homMat wCoarse).det * (((kuhnSign (subSimplex p) : ℝ) * (kuhnSign σ : ℝ)) / (k : ℝ) ^ d) := by
    intro p hp
    rw [hmat_fac p hp, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      det_homMat_kuhnPt, det_homMat_kuhnPt]
    have hsign_sq : (kuhnSign σ : ℝ) * (kuhnSign σ : ℝ) = 1 := by
      unfold kuhnSign
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ.2) with hu | hu <;> simp [hu]
    have hN_ne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hNpos)
    have hk_ne : (k : ℝ) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hkpos)
    rw [Nat.cast_mul, mul_pow, Ring.inverse_eq_inv', inv_div]
    have h1 : (N : ℝ) ^ d / (kuhnSign σ : ℝ) * ((kuhnSign (subSimplex p) : ℝ) / ((k : ℝ) ^ d * (N : ℝ) ^ d)) =
        (kuhnSign (subSimplex p) : ℝ) * (kuhnSign σ : ℝ) / (k : ℝ) ^ d := by
      have hs_ne : (kuhnSign σ : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hsign_sq; norm_num at hsign_sq
      field_simp [hN_ne, hk_ne, hs_ne]
      nlinarith [hsign_sq]
    rw [h1]
  -- Case split on `(homMat wCoarse).det = 0`!
  by_cases hdet0 : (homMat wCoarse).det = 0
  · have hcoarse0 : simplexValDeg wCoarse = 0 := by simp [simplexValDeg, hdet0]
    rw [hcoarse0, mul_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hfine0 : (homMat (wFine p)).det = 0 := by rw [hdet_fac p hp, hdet0, zero_mul]
    simp [simplexValDeg, hfine0]
  · -- Nondegenerate case: `(homMat wCoarse).det ≠ 0`!
    have hunit_w : IsUnit (homMat wCoarse).det := isUnit_iff_ne_zero.mpr hdet0
    -- Choose ONE tiny `ε > 0` working for `wCoarse` AND all `wFine p` (`p ∈ bucket π`)!
    obtain ⟨εC, hεC_pos, hεC_spec⟩ := simplexValDeg_eq_eventually wCoarse
    have hεF_ex : ∀ p : (Fin d → Fin k) × Equiv.Perm (Fin d),
        ∃ εp : ℝ, 0 < εp ∧ ∀ ε : ℝ, 0 < ε → ε < εp →
          (∀ lam, (homMat (wFine p)).mulVec lam = homVec (perturbVec d ε) → ∀ m, lam m ≠ 0) ∧
          simplexValDeg (wFine p) =
            if ∃ lam, (homMat (wFine p)).mulVec lam = homVec (perturbVec d ε) ∧ ∀ m, 0 < lam m then
              sgnZ (homMat (wFine p)).det
            else 0 := fun p => simplexValDeg_eq_eventually (wFine p)
    choose εF hεF_pos hεF_spec using hεF_ex
    -- Also avoid fine grid/diagonal hyperplanes for `u_ε` directly using `εF` on ALL `(q, τ)`!
    -- Actually `hεF_spec` on ALL `(q, τ) ∈ bucket π` is NOT enough if `u_ε` hits a grid hyperplane
    -- inside `int(σ)` — wait: ANY grid/diagonal hyperplane inside `int(σ)` IS a face of some fine
    -- simplex `p ∈ bucket π`! Even better: we can just ALSO avoid the finitely many hyperplanes
    -- `k * N * u_ε i = m` (`m ∈ ℤ`, `|m| ≤ ...`) and `k * N * u_ε i - z'_i = k * N * u_ε j - z'_j`!
    -- Wait: let's prove DIRECTLY that for any `p ∈ bucket π`, `simplexValDeg (wFine p)` is nonzero
    -- iff `∀ m, 0 < kuhnBary (k * N) (subSimplex p) u_ε m`, AND for `u_ε ∈ int(σ)` there is a UNIQUE
    -- `p ∈ bucket π` with `∀ m, 0 < kuhnBary (k * N) (subSimplex p) u_ε m` (provided `u_ε` avoids the
    -- finite set of fine-cube boundary/diagonal hyperplanes)!
    let ε_min : ℝ := min εC ((Finset.univ : Finset ((Fin d → Fin k) × Equiv.Perm (Fin d))).inf'
      (by
        have hq : Nonempty (Fin d → Fin k) := ⟨fun _ => ⟨0, by omega⟩⟩
        exact Finset.univ_nonempty) εF)
    have hε_min_pos : 0 < ε_min := lt_min hεC_pos ((Finset.lt_inf'_iff _).mpr fun p _ => hεF_pos p)
    -- Define the linear map `uOf ε = (homMat (kuhnPt N σ) * (homMat wCoarse)⁻¹ *ᵥ homVec (perturbVec d ε))`
    -- restricted to spatial coordinates `1 .. d`!
    let M_aff : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := homMat (kuhnPt N σ) * (homMat wCoarse)⁻¹
    let uOf : ℝ → Fin d → ℝ := fun ε i => (M_aff.mulVec (homVec (perturbVec d ε))) i.succ
    -- Note `M_aff *ᵥ homVec v = homVec (uOf)` because row `0` of `homMat (kuhnPt N σ)` is all 1s
    -- and row `0` of `homMat wCoarse` is all 1s, so `(homMat wCoarse)⁻¹ *ᵥ homVec v` has sum `1`!
    have hM_aff_hom : ∀ ε : ℝ, M_aff.mulVec (homVec (perturbVec d ε)) = homVec (uOf ε) := by
      intro ε
      funext a
      cases a using Fin.cases with
      | zero =>
        simp only [homVec, Fin.cases_zero, M_aff, Matrix.mulVec_mulVec]
        have hrow0 : ∀ v : Fin (d + 1) → ℝ, ((homMat (kuhnPt N σ)).mulVec v) 0 = ∑ j, v j := fun v => by
          simp [Matrix.mulVec, dotProduct, homMat]
        rw [hrow0]
        have hsol : (homMat wCoarse).mulVec ((homMat wCoarse)⁻¹.mulVec (homVec (perturbVec d ε))) =
            homVec (perturbVec d ε) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit_w, Matrix.one_mulVec]
        exact (homMat_mulVec_eq_iff wCoarse _ _).mp hsol |>.1
      | succ i => rfl
    -- And `uOf` has invertible linear part, so for any nonzero `α : Fin d → ℝ` and `c : ℝ`,
    -- `ε ↦ c + ∑ α i * uOf ε i` is a NONZERO polynomial!
    have huOf_generic : ∀ (c : ℝ) (α : Fin d → ℝ), α ≠ 0 →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → c + ∑ i : Fin d, α i * uOf ε i ≠ 0 := by
      intro c α hα
      -- Expand `c + ∑ i, α i * uOf ε i` as `c' + ∑ r, β r * perturbVec d ε r`!
      let c' : ℝ := c + ∑ i : Fin d, α i * M_aff i.succ 0
      let β : Fin d → ℝ := fun r => ∑ i : Fin d, α i * M_aff i.succ r.succ
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        -- Let `a : Fin (d + 1) → ℝ := Fin.cases (-∑ i, α i * M_aff i.succ 0) α`?
        -- Even simpler: let `a₀ : Fin (d + 1) → ℝ := Fin.cases 0 α`.
        -- Then `a₀ ⬝ᵥ col_r(M_aff) = β r = 0` for all `r : Fin d`, so `M_affᵀ *ᵥ a₀` is supported ONLY
        -- on coordinate `0`, i.e., `M_affᵀ *ᵥ a₀ = s • e₀`!
        -- Multiply on the left by `(M_affᵀ)⁻¹ = ((homMat wCoarse) * (homMat (kuhnPt N σ))⁻¹)ᵀ`:
        -- wait: row `0` of `M_aff⁻¹ = homMat wCoarse * (homMat (kuhnPt N σ))⁻¹` is `(1, 0, ..., 0)`!
        -- So `(M_aff⁻¹)ᵀ *ᵥ e₀ = e₀`! Hence `a₀ = s • e₀`, so `α i = a₀ i.succ = 0`, contradicting `hα`!!
        have hM_unit : IsUnit M_aff.det := by
          rw [show M_aff = homMat (kuhnPt N σ) * (homMat wCoarse)⁻¹ from rfl,
            Matrix.det_mul, Matrix.det_nonsing_inv]
          exact hunit_σ.mul (Ring.isUnit_inverse.mpr hunit_w)
        let a₀ : Fin (d + 1) → ℝ := Fin.cases 0 α
        let s : ℝ := ∑ i : Fin d, α i * M_aff i.succ 0
        have hMa₀ : M_affᵀ.mulVec a₀ = Fin.cases s (fun _ => 0) := by
          funext j
          cases j using Fin.cases with
          | zero => simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ, a₀, s, mul_comm]
          | succ r =>
            have hr := congrFun hβ0 r
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_succ, a₀,
              Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
            simpa [β, mul_comm] using hr
        -- Check `M_aff * (homMat wCoarse * (homMat (kuhnPt N σ))⁻¹) = 1`, and row `0` of
        -- `homMat wCoarse * (homMat (kuhnPt N σ))⁻¹` is `e₀`!
        have hM_inv : M_aff⁻¹ = homMat wCoarse * (homMat (kuhnPt N σ))⁻¹ := by
          apply Matrix.inv_eq_right_inv
          simp only [M_aff, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (homMat wCoarse)⁻¹, Matrix.nonsing_inv_mul _ hunit_w,
            Matrix.one_mul, Matrix.mul_nonsing_inv _ hunit_σ]
        have hrow0_inv : ∀ j : Fin (d + 1), M_aff⁻¹ 0 j = if j = 0 then 1 else 0 := by
          intro j
          -- Check `((M_aff⁻¹).mulVec (homMat (kuhnPt N σ) col_j))`? No, just compute `e₀ * M_aff = e₀`!
          -- Wait: `M_aff 0 j = (if j = 0 then 1 else 0)` ALREADY! Let's prove `M_aff 0 j = (if j = 0 then 1 else 0)`!
          -- Actually `M_aff *ᵥ homVec v = homVec _` for all `v`, so `(M_aff *ᵥ e_0) 0 = 1` and for `j ≠ 0`,
          -- `M_aff 0 j = (M_aff *ᵥ (e_0 + e_j)) 0 - (M_aff *ᵥ e_0) 0 = 1 - 1 = 0`!
          have hM_row0 : ∀ b : Fin (d + 1), M_aff 0 b = if b = 0 then 1 else 0 := by
            intro b
            have hrow : M_aff.mulVec (homMat wCoarse).col b = (homMat (kuhnPt N σ)).col b := rfl
            -- Even simpler: `e0_row * homMat (kuhnPt N σ) = all_ones = e0_row * homMat wCoarse`!
            -- So `e0_row * M_aff = (e0_row * homMat (kuhnPt N σ)) * (homMat wCoarse)⁻¹ = e0_row * homMat wCoarse * (homMat wCoarse)⁻¹ = e0_row`!
            have he0_eq : (fun j => homMat (kuhnPt N σ) 0 j) = (fun j => homMat wCoarse 0 j) := by
              funext j; simp [homMat]
            have hmul0 : (Matrix.vecMul (fun a : Fin (d + 1) => if a = 0 then (1 : ℝ) else 0) M_aff) b =
                if b = 0 then 1 else 0 := by
              have h1 : Matrix.vecMul (fun a : Fin (d + 1) => if a = 0 then (1 : ℝ) else 0) (homMat (kuhnPt N σ)) =
                  Matrix.vecMul (fun a : Fin (d + 1) => if a = 0 then (1 : ℝ) else 0) (homMat wCoarse) := by
                funext j; simp [Matrix.vecMul, dotProduct, homMat]
              rw [show M_aff = homMat (kuhnPt N σ) * (homMat wCoarse)⁻¹ from rfl,
                ← Matrix.vecMul_vecMul, h1, Matrix.vecMul_vecMul,
                Matrix.mul_nonsing_inv _ hunit_w, Matrix.vecMul_one]
            simpa [Matrix.vecMul, dotProduct] using hmul0
          -- Same for `M_aff⁻¹ = homMat wCoarse * (homMat (kuhnPt N σ))⁻¹`:
          have h1 : Matrix.vecMul (fun a : Fin (d + 1) => if a = 0 then (1 : ℝ) else 0) (homMat wCoarse) =
              Matrix.vecMul (fun a : Fin (d + 1) => if a = 0 then (1 : ℝ) else 0) (homMat (kuhnPt N σ)) := by
            funext c; simp [Matrix.vecMul, dotProduct, homMat]
          have hmul0 : (Matrix.vecMul (fun a : Fin (d + 1) => if a = 0 then (1 : ℝ) else 0) M_aff⁻¹) j =
              if j = 0 then 1 else 0 := by
            rw [hM_inv, ← Matrix.vecMul_vecMul, h1, Matrix.vecMul_vecMul,
              Matrix.mul_nonsing_inv _ hunit_σ, Matrix.vecMul_one]
          simpa [Matrix.vecMul, dotProduct] using hmul0
        -- Now multiply `hMa₀` by `(M_aff⁻¹)ᵀ`!
        have ha₀_eq : a₀ = (M_aff⁻¹)ᵀ.mulVec (Fin.cases s (fun _ => 0)) := by
          rw [← hMa₀, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            Matrix.mul_nonsing_inv _ hM_unit, Matrix.transpose_one, Matrix.one_mulVec]
        apply hα
        funext i
        have hi := congrFun ha₀_eq i.succ
        simp only [a₀, Fin.cases_succ, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Fin.sum_univ_succ, Fin.cases_zero, mul_zero, Finset.sum_const_zero, add_zero] at hi
        rw [hrow0_inv i.succ, if_neg (Fin.succ_ne_zero i), zero_mul] at hi
        exact hi
      let qpoly : Polynomial ℝ :=
        Polynomial.C c' + ∑ r : Fin d, Polynomial.C (β r) * Polynomial.X ^ (r.1 + 1)
      have hq_ne : qpoly ≠ 0 := perturb_linear_poly_ne_zero c' β hβ_ne
      obtain ⟨ε₀, hε₀, hnz⟩ := poly_ne_zero_eventually_ne_zero_zeroPlus qpoly hq_ne
      refine ⟨ε₀, hε₀, fun ε hε hlt => ?_⟩
      have hev : qpoly.eval ε = c + ∑ i : Fin d, α i * uOf ε i := by
        rw [eval_perturb_linear_poly]
        simp only [c', β, Finset.sum_mul, uOf, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          homVec, Fin.cases_zero, Fin.cases_succ, mul_one, Finset.mul_sum]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        ring_nf
      rw [← hev]
      exact hnz ε hε hlt
    -- Avoid the finite set of hyperplanes `k * N * uOf ε i = m` (for `i : Fin d`, `m ∈ [k*z i, k*(z i + 1)]`)
    -- and `(k * N * uOf ε i - m_i) = (k * N * uOf ε j - m_j)` (for `i ≠ j` and `q_i, q_j : Fin k`)!
    have hgrid_ex : ∀ (i : Fin d) (qval : Fin (k + 1)),
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ((k : ℝ) * (N : ℝ)) * uOf ε i ≠ ((k : ℤ) * z i + (qval.1 : ℤ) : ℝ) := by
      intro i qval
      let α : Fin d → ℝ := Pi.single i ((k : ℝ) * (N : ℝ))
      have hα : α ≠ 0 := fun h0 => by
        have := congrFun h0 i
        simp only [α, Pi.single_eq_same, Pi.zero_apply] at this
        have : 0 < (k : ℝ) * (N : ℝ) := mul_pos hkpos hNpos
        linarith
      obtain ⟨ε₀, hε₀, hnz⟩ := huOf_generic (-(((k : ℤ) * z i + (qval.1 : ℤ) : ℤ) : ℝ)) α hα
      refine ⟨ε₀, hε₀, fun ε hε hlt heq => hnz ε hε hlt ?_⟩
      have hsum : ∑ j : Fin d, α j * uOf ε j = ((k : ℝ) * (N : ℝ)) * uOf ε i := by
        rw [Finset.sum_eq_single i]
        · simp [α]
        · intro j _ hj; simp [α, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      push_cast at heq ⊢
      linarith
    have hdiag_ex : ∀ (p : Fin d × Fin d) (q₁ q₂ : Fin k),
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → p.1 ≠ p.2 →
          ((k : ℝ) * (N : ℝ)) * uOf ε p.1 - (((k : ℤ) * z p.1 + (q₁.1 : ℤ) : ℤ) : ℝ) ≠
          ((k : ℝ) * (N : ℝ)) * uOf ε p.2 - (((k : ℤ) * z p.2 + (q₂.1 : ℤ) : ℤ) : ℝ) := by
      intro ⟨i, j⟩ q₁ q₂
      by_cases hij : i = j
      · exact ⟨1, zero_lt_one, fun _ _ _ hne => absurd hij hne⟩
      · let α : Fin d → ℝ := fun r =>
          if r = i then (k : ℝ) * (N : ℝ) else if r = j then -((k : ℝ) * (N : ℝ)) else 0
        have hα : α ≠ 0 := fun h0 => by
          have := congrFun h0 i
          simp only [α, ↓reduceIte, Pi.zero_apply] at this
          have : 0 < (k : ℝ) * (N : ℝ) := mul_pos hkpos hNpos
          linarith
        let c : ℝ := (((k : ℤ) * z j + (q₂.1 : ℤ) : ℤ) : ℝ) - (((k : ℤ) * z i + (q₁.1 : ℤ) : ℤ) : ℝ)
        obtain ⟨ε₀, hε₀, hnz⟩ := huOf_generic c α hα
        refine ⟨ε₀, hε₀, fun ε hε hlt _ heq => hnz ε hε hlt ?_⟩
        have hsum : ∑ r : Fin d, α r * uOf ε r =
            ((k : ℝ) * (N : ℝ)) * uOf ε i - ((k : ℝ) * (N : ℝ)) * uOf ε j := by
          have hpair : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hpair]
          · rw [Finset.sum_pair hij]
            simp only [α, ↓reduceIte, Ne.symm hij]
            ring
          · intro r _ hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            simp [α, hr.1, hr.2]
        rw [hsum]
        dsimp only [c]
        linarith
    choose εG hεG_pos hεG_spec using hgrid_ex
    choose εD hεD_pos hεD_spec using hdiag_ex
    let ε_all : ℝ :=
      min ε_min
        (min (if h : (Finset.univ : Finset (Fin d × Fin (k + 1))).Nonempty then
                Finset.univ.inf' h (fun p => εG p.1 p.2) else 1)
             (if h : (Finset.univ : Finset ((Fin d × Fin d) × Fin k × Fin k)).Nonempty then
                Finset.univ.inf' h (fun p => εD p.1 p.2.1 p.2.2) else 1))
    have hε_all_pos : 0 < ε_all := by
      refine lt_min hε_min_pos (lt_min ?_ ?_)
      · split_ifs with h
        · exact (Finset.lt_inf'_iff _).mpr fun p _ => hεG_pos p.1 p.2
        · exact zero_lt_one
      · split_ifs with h
        · exact (Finset.lt_inf'_iff _).mpr fun p _ => hεD_pos p.1 p.2.1 p.2.2
        · exact zero_lt_one
    let ε : ℝ := ε_all / 2
    have hε_pos : 0 < ε := by positivity
    have hε_lt_all : ε < ε_all := half_lt_self hε_all_pos
    have hε_lt_C : ε < εC := lt_of_lt_of_le hε_lt_all (le_trans (min_le_left _ _) (min_le_left _ _))
    have hε_lt_F : ∀ p, ε < εF p := fun p =>
      lt_of_lt_of_le hε_lt_all (le_trans (min_le_left _ _) (le_trans (min_le_right _ _)
        (Finset.inf'_le _ (Finset.mem_univ p))))
    have hε_lt_G : ∀ i qval, ε < εG i qval := fun i qval => by
      have hne : (Finset.univ : Finset (Fin d × Fin (k + 1))).Nonempty := ⟨(i, qval), Finset.mem_univ _⟩
      have h1 : ε_all ≤ εG i qval := by
        calc ε_all ≤ min _ _ := min_le_right _ _
          _ ≤ (if h : (Finset.univ : Finset (Fin d × Fin (k + 1))).Nonempty then
                Finset.univ.inf' h (fun p => εG p.1 p.2) else 1) := min_le_left _ _
          _ = Finset.univ.inf' hne (fun p => εG p.1 p.2) := by simp [hne]
          _ ≤ εG i qval := Finset.inf'_le (fun p : Fin d × Fin (k + 1) => εG p.1 p.2) (Finset.mem_univ (i, qval))
      exact lt_of_lt_of_le hε_lt_all h1
    have hε_lt_D : ∀ p q₁ q₂, ε < εD p q₁ q₂ := fun p q₁ q₂ => by
      have hne : (Finset.univ : Finset ((Fin d × Fin d) × Fin k × Fin k)).Nonempty :=
        ⟨(p, q₁, q₂), Finset.mem_univ _⟩
      have h1 : ε_all ≤ εD p q₁ q₂ := by
        calc ε_all ≤ min _ _ := min_le_right _ _
          _ ≤ (if h : (Finset.univ : Finset ((Fin d × Fin d) × Fin k × Fin k)).Nonempty then
                Finset.univ.inf' h (fun p => εD p.1 p.2.1 p.2.2) else 1) := min_le_right _ _
          _ = Finset.univ.inf' hne (fun p => εD p.1 p.2.1 p.2.2) := by simp [hne]
          _ ≤ εD p q₁ q₂ := Finset.inf'_le (fun p : (Fin d × Fin d) × Fin k × Fin k => εD p.1 p.2.1 p.2.2)
              (Finset.mem_univ (p, q₁, q₂))
      exact lt_of_lt_of_le hε_lt_all h1
    -- Relate coarse & fine `simplexValDeg` at `ε` directly to `kuhnBary ... (uOf ε) > 0`!
    have hcoarse_iff : (∃ lam, (homMat wCoarse).mulVec lam = homVec (perturbVec d ε) ∧ ∀ m, 0 < lam m) ↔
        ∀ m : Fin (d + 1), 0 < kuhnBary N σ (uOf ε) m := by
      have hsol_bary : (homMat wCoarse).mulVec (kuhnBary N σ (uOf ε)) = homVec (perturbVec d ε) := by
        have h1 := homMat_kuhnPt_mulVec_kuhnBary hN σ (uOf ε)
        rw [← hM_aff_hom ε] at h1
        have h2 := congrArg (homMat (kuhnPt N σ))⁻¹.mulVec h1
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit_σ, Matrix.one_mulVec] at h2
        simp only [M_aff, Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at h2
        rw [Matrix.nonsing_inv_mul _ hunit_σ, Matrix.one_mul] at h2
        rw [h2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit_w, Matrix.one_mulVec]
      constructor
      · rintro ⟨lam, hlam, hpos⟩
        have heq : lam = kuhnBary N σ (uOf ε) := by
          have h := congrArg (homMat wCoarse)⁻¹.mulVec (hlam.trans hsol_bary.symm)
          rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit_w,
            Matrix.one_mulVec, Matrix.one_mulVec] at h
        rwa [← heq]
      · intro hpos; exact ⟨kuhnBary N σ (uOf ε), hsol_bary, hpos⟩
    have hfine_iff : ∀ p ∈ bucket π,
        (∃ lam, (homMat (wFine p)).mulVec lam = homVec (perturbVec d ε) ∧ ∀ m, 0 < lam m) ↔
        ∀ m : Fin (d + 1), 0 < kuhnBary (k * N) (subSimplex p) (uOf ε) m := by
      intro p hp
      have hdetF : (homMat (wFine p)).det ≠ 0 := by
        rw [hdet_fac p hp]
        refine mul_ne_zero hdet0 (div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero d (ne_of_gt hkpos)))
        · unfold kuhnSign; rcases Int.units_eq_one_or (Equiv.Perm.sign (subSimplex p).2) with hu | hu <;> simp [hu]
        · unfold kuhnSign; rcases Int.units_eq_one_or (Equiv.Perm.sign σ.2) with hu | hu <;> simp [hu]
      have hunit_F : IsUnit (homMat (wFine p)).det := isUnit_iff_ne_zero.mpr hdetF
      have hsol_F : (homMat (wFine p)).mulVec (kuhnBary (k * N) (subSimplex p) (uOf ε)) =
          homVec (perturbVec d ε) := by
        rw [hmat_fac p hp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          homMat_kuhnPt_mulVec_kuhnBary hKN (subSimplex p) (uOf ε), ← hM_aff_hom ε]
        simp only [M_aff, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        rw [Matrix.nonsing_inv_mul _ hunit_σ, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hunit_w, Matrix.one_mulVec]
      constructor
      · rintro ⟨lam, hlam, hpos⟩
        have heq : lam = kuhnBary (k * N) (subSimplex p) (uOf ε) := by
          have h := congrArg (homMat (wFine p))⁻¹.mulVec (hlam.trans hsol_F.symm)
          rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit_F,
            Matrix.one_mulVec, Matrix.one_mulVec] at h
        rwa [← heq]
      · intro hpos; exact ⟨kuhnBary (k * N) (subSimplex p) (uOf ε), hsol_F, hpos⟩
    -- Sign identity for every `p ∈ bucket π`:
    -- `kuhnSign (subSimplex p) * sgnZ (det (homMat (wFine p))) = kuhnSign σ * sgnZ (det (homMat wCoarse))`!
    have hsign_eq : ∀ p ∈ bucket π,
        kuhnSign (subSimplex p) * sgnZ (homMat (wFine p)).det =
          kuhnSign σ * sgnZ (homMat wCoarse).det := by
      intro p hp
      rw [hdet_fac p hp, sgnZ_mul]
      have hdiv_sgn : sgnZ (((kuhnSign (subSimplex p) : ℝ) * (kuhnSign σ : ℝ)) / (k : ℝ) ^ d) =
          kuhnSign (subSimplex p) * kuhnSign σ := by
        have hkpow : (0 : ℝ) < (k : ℝ) ^ d := pow_pos hkpos d
        unfold kuhnSign
        rcases Int.units_eq_one_or (Equiv.Perm.sign (subSimplex p).2) with h1 | h1 <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ.2) with h2 | h2 <;>
          simp [h1, h2, sgnZ, div_pos, div_neg_of_neg_of_pos, hkpow]
      rw [hdiv_sgn]
      have hsq : kuhnSign (subSimplex p) * kuhnSign (subSimplex p) = 1 := by
        unfold kuhnSign
        rcases Int.units_eq_one_or (Equiv.Perm.sign (subSimplex p).2) with hu | hu <;> simp [hu]
      linear_combination (kuhnSign σ * sgnZ (homMat wCoarse).det) * hsq
    -- Rewrite LHS and RHS at `ε`:
    rw [(hεC_spec ε hε_pos hε_lt_C).2, hcoarse_iff]
    have hLHS_rw : ∑ p ∈ bucket π, kuhnSign (subSimplex p) * simplexValDeg (wFine p) =
        ∑ p ∈ bucket π,
          if (∀ m : Fin (d + 1), 0 < kuhnBary (k * N) (subSimplex p) (uOf ε) m) then
            kuhnSign σ * sgnZ (homMat wCoarse).det
          else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hεF_spec p ε hε_pos (hε_lt_F p)).2, hfine_iff p hp]
      split_ifs
      · exact hsign_eq p hp
      · simp
    rw [hLHS_rw]
    -- Characterize `∀ m, 0 < kuhnBary N' σ' u m` cleanly!
    have hbary_pos_iff : ∀ (N' : ℕ) (σ' : KuhnSimplex d) (u : Fin d → ℝ),
        (∀ m : Fin (d + 1), 0 < kuhnBary N' σ' u m) ↔
          (∀ i : Fin d, 0 < kuhnFrac N' σ'.1 u i ∧ kuhnFrac N' σ'.1 u i < 1) ∧
          (∀ r₁ r₂ : Fin d, r₁ < r₂ → kuhnFrac N' σ'.1 u (σ'.2 r₂) < kuhnFrac N' σ'.1 u (σ'.2 r₁)) := by
      intro N' σ' u
      constructor
      · intro hall
        have hstrict : ∀ a b : ℕ, a < b → b ≤ d + 1 → kuhnTail N' σ' u b < kuhnTail N' σ' u a := by
          intro a b hab hb
          induction hab with
          | refl =>
            have hm := hall ⟨a, by omega⟩
            unfold kuhnBary at hm
            linarith
          | @step m h1 ih =>
            have hm := hall ⟨m, by omega⟩
            unfold kuhnBary at hm
            linarith [ih (by omega)]
        refine ⟨fun i => ?_, fun r₁ r₂ hlt => ?_⟩
        · let r := σ'.2.symm i
          have ht : kuhnTail N' σ' u (r.1 + 1) = kuhnFrac N' σ'.1 u i := by
            simp only [kuhnTail, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, r.2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
          have h0 : kuhnTail N' σ' u 0 = 1 := by simp [kuhnTail]
          have hd : kuhnTail N' σ' u (d + 1) = 0 := by simp [kuhnTail]
          rw [← ht]
          exact ⟨hd ▸ hstrict (r.1 + 1) (d + 1) (by omega) le_rfl,
                 h0 ▸ hstrict 0 (r.1 + 1) (Nat.succ_pos _) (by omega)⟩
        · have h1 := hstrict (r₁.1 + 1) (r₂.1 + 1) (by omega) (by omega)
          simpa [kuhnTail] using h1
      · rintro ⟨hbnd, hord⟩ m
        unfold kuhnBary kuhnTail
        by_cases hm0 : m.1 = 0
        · simp only [hm0, ↓reduceIte, Nat.zero_add, one_ne_zero, Nat.sub_self]
          by_cases hd0 : 0 < d
          · simp only [hd0, ↓reduceDIte]; linarith [(hbnd (σ'.2 ⟨0, hd0⟩)).2]
          · simp only [hd0, ↓reduceDIte]; norm_num
        · have hml : m.1 - 1 < d := by omega
          simp only [hm0, ↓reduceIte, hml, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          by_cases hmd : m.1 < d
          · simp only [hmd, ↓reduceDIte]
            linarith [hord ⟨m.1 - 1, hml⟩ ⟨m.1, hmd⟩ (by change m.1 - 1 < m.1; omega)]
          · simp only [hmd, ↓reduceDIte]
            linarith [(hbnd (σ'.2 ⟨m.1 - 1, hml⟩)).1]
    -- Key equivalence between `uOf ε ∈ int(subSimplex p)` and `uOf ε ∈ int(σ)`!
    have hfine_implies_coarse : ∀ p ∈ bucket π,
        (∀ m : Fin (d + 1), 0 < kuhnBary (k * N) (subSimplex p) (uOf ε) m) →
        ∀ m : Fin (d + 1), 0 < kuhnBary N σ (uOf ε) m := by
      intro p hp hpos
      have hpar : parentPerm p.1 p.2 = π := (Finset.mem_filter.mp hp).2
      obtain ⟨hbnd, hord⟩ := (hbary_pos_iff (k * N) (subSimplex p) (uOf ε)).mp hpos
      rw [hbary_pos_iff]
      have hrel : ∀ i : Fin d,
          kuhnFrac N z (uOf ε) i = ((p.1 i).1 + kuhnFrac (k * N) (subSimplex p).1 (uOf ε) i) / (k : ℝ) := by
        intro i
        simp only [kuhnFrac, subSimplex, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        field_simp [ne_of_gt hkpos]
        ring
      refine ⟨fun i => ?_, fun r₁ r₂ hlt => ?_⟩
      · rw [hrel i]
        have hqlt : ((p.1 i).1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (p.1 i).2
        have hqnn : (0 : ℝ) ≤ (p.1 i).1 := Nat.cast_nonneg _
        exact ⟨div_pos (by linarith [(hbnd i).1]) hkpos, (div_lt_one hkpos).mpr (by linarith [(hbnd i).2])⟩
      · rw [hrel, hrel]
        refine div_lt_div_of_pos_right ?_ hkpos
        rw [← hpar]
        have hkey := parentPerm_key_strictMono p.1 p.2 hlt
        rw [Prod.lt_iff] at hkey
        rcases hkey with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hqlt : (p.1 (parentPerm p.1 p.2 r₂)).1 < (p.1 (parentPerm p.1 p.2 r₁)).1 := by
            have := (p.1 (parentPerm p.1 p.2 r₁)).2
            have := (p.1 (parentPerm p.1 p.2 r₂)).2
            omega
          have hqle : ((p.1 (parentPerm p.1 p.2 r₂)).1 : ℝ) + 1 ≤ ((p.1 (parentPerm p.1 p.2 r₁)).1 : ℝ) := by
            exact_mod_cast hqlt
          linarith [(hbnd (parentPerm p.1 p.2 r₁)).1, (hbnd (parentPerm p.1 p.2 r₂)).2]
        · have hqeq : (p.1 (parentPerm p.1 p.2 r₁)).1 = (p.1 (parentPerm p.1 p.2 r₂)).1 := by
            have := (p.1 (parentPerm p.1 p.2 r₁)).2
            have := (p.1 (parentPerm p.1 p.2 r₂)).2
            omega
          rw [hqeq]
          have hord' := hord (p.2.symm (parentPerm p.1 p.2 r₁)) (p.2.symm (parentPerm p.1 p.2 r₂)) h2
          simp only [subSimplex, Equiv.apply_symm_apply] at hord'
          linarith
    -- Now split on whether `uOf ε ∈ int(σ)`!
    by_cases hC : ∀ m : Fin (d + 1), 0 < kuhnBary N σ (uOf ε) m
    · simp only [hC, ↓reduceIte]
      -- Construct the UNIQUE `p* = (q*, τ*) ∈ bucket π` containing `uOf ε`!
      obtain ⟨hbndC, hordC⟩ := (hbary_pos_iff N σ (uOf ε)).mp hC
      have hfl_in : ∀ i : Fin d, 0 ≤ ⌊(k : ℝ) * kuhnFrac N z (uOf ε) i⌋ ∧
          ⌊(k : ℝ) * kuhnFrac N z (uOf ε) i⌋ < (k : ℤ) := fun i => by
        constructor
        · exact Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hkpos) (le_of_lt (hbndC i).1))
        · rw [Int.floor_lt]
          have : (k : ℝ) * kuhnFrac N z (uOf ε) i < (k : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (hbndC i).2 hkpos
          simpa using this
      let qStar : Fin d → Fin k := fun i =>
        ⟨(⌊(k : ℝ) * kuhnFrac N z (uOf ε) i⌋).toNat, by have := hfl_in i; omega⟩
      have hqStar_cast : ∀ i : Fin d, ((qStar i).1 : ℤ) = ⌊(k : ℝ) * kuhnFrac N z (uOf ε) i⌋ := fun i => by
        dsimp only [qStar]; have := hfl_in i; omega
      let fracFine : Fin d → ℝ := fun i =>
        kuhnFrac (k * N) (fun j => (k : ℤ) * z j + (qStar j).1) (uOf ε) i
      have hfracFine_eq : ∀ i : Fin d,
          fracFine i = (k : ℝ) * kuhnFrac N z (uOf ε) i - (⌊(k : ℝ) * kuhnFrac N z (uOf ε) i⌋ : ℝ) := by
        intro i
        simp only [fracFine, kuhnFrac, Nat.cast_mul, Int.cast_add, Int.cast_mul, hqStar_cast]
        ring
      have hfracFine_bnd : ∀ i : Fin d, 0 < fracFine i ∧ fracFine i < 1 := fun i => by
        rw [hfracFine_eq i]
        refine ⟨lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _)) ?_, by linarith [Int.lt_floor_add_one ((k : ℝ) * kuhnFrac N z (uOf ε) i)]⟩
        intro h0
        have hne := hεG_spec i ⟨(qStar i).1, by have := (qStar i).2; omega⟩ ε hε_pos (hε_lt_G i _)
        apply hne
        have h1 : (k : ℝ) * kuhnFrac N z (uOf ε) i = ((qStar i).1 : ℝ) := by
          have := hqStar_cast i
          have h2 : (⌊(k : ℝ) * kuhnFrac N z (uOf ε) i⌋ : ℝ) = ((qStar i).1 : ℝ) := by exact_mod_cast this.symm
          linarith
        unfold kuhnFrac at h1
        push_cast
        linarith
      have hfracFine_inj : Function.Injective fracFine := by
        intro i j hij
        by_contra hne
        exact hεD_spec (i, j) (qStar i) (qStar j) ε hε_pos (hε_lt_D (i, j) (qStar i) (qStar j)) hne
          (by simpa [fracFine, kuhnFrac, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hij)
      -- Let `τStar` sort `-fracFine` ascending (i.e. `fracFine` strictly descending)!
      let τStar : Equiv.Perm (Fin d) := Tuple.sort (fun i => -fracFine i)
      have hτStar_anti : ∀ r₁ r₂ : Fin d, r₁ < r₂ → fracFine (τStar r₂) < fracFine (τStar r₁) := by
        intro r₁ r₂ hlt
        have hmono : Monotone ((fun i => -fracFine i) ∘ τStar) := Tuple.monotone_sort _
        have hinj : Function.Injective ((fun i => -fracFine i) ∘ τStar) :=
          (neg_injective.comp hfracFine_inj).comp τStar.injective
        have h := hmono.strictMono_of_injective hinj hlt
        dsimp only [Function.comp_apply] at h
        linarith
      let pStar : (Fin d → Fin k) × Equiv.Perm (Fin d) := (qStar, τStar)
      have hpStar_pos : ∀ m : Fin (d + 1), 0 < kuhnBary (k * N) (subSimplex pStar) (uOf ε) m := by
        rw [hbary_pos_iff]
        exact ⟨hfracFine_bnd, hτStar_anti⟩
      have hpStar_mem : pStar ∈ bucket π := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        -- Both `parentPerm qStar τStar` and `π` sort `kuhnFrac N z (uOf ε)` strictly descending!
        have hpar_anti : ∀ r₁ r₂ : Fin d, r₁ < r₂ →
            kuhnFrac N z (uOf ε) (parentPerm qStar τStar r₂) <
            kuhnFrac N z (uOf ε) (parentPerm qStar τStar r₁) := by
          intro r₁ r₂ hlt
          have hrel : ∀ i : Fin d, kuhnFrac N z (uOf ε) i = ((qStar i).1 + fracFine i) / (k : ℝ) := by
            intro i; rw [hfracFine_eq i]; have h2 : (⌊(k : ℝ) * kuhnFrac N z (uOf ε) i⌋ : ℝ) = ((qStar i).1 : ℝ) := by
              exact_mod_cast (hqStar_cast i).symm
            rw [h2]; field_simp [ne_of_gt hkpos]; ring
          rw [hrel, hrel]
          refine div_lt_div_of_pos_right ?_ hkpos
          have hkey := parentPerm_key_strictMono qStar τStar hlt
          rw [Prod.lt_iff] at hkey
          rcases hkey with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hqlt : (qStar (parentPerm qStar τStar r₂)).1 < (qStar (parentPerm qStar τStar r₁)).1 := by
              have := (qStar (parentPerm qStar τStar r₁)).2
              have := (qStar (parentPerm qStar τStar r₂)).2
              omega
            have hqle : ((qStar (parentPerm qStar τStar r₂)).1 : ℝ) + 1 ≤
                ((qStar (parentPerm qStar τStar r₁)).1 : ℝ) := by exact_mod_cast hqlt
            linarith [(hfracFine_bnd (parentPerm qStar τStar r₁)).1,
                      (hfracFine_bnd (parentPerm qStar τStar r₂)).2]
          · have hqeq : (qStar (parentPerm qStar τStar r₁)).1 = (qStar (parentPerm qStar τStar r₂)).1 := by
              have := (qStar (parentPerm qStar τStar r₁)).2
              have := (qStar (parentPerm qStar τStar r₂)).2
              omega
            rw [hqeq]
            have h := hτStar_anti (τStar.symm (parentPerm qStar τStar r₁))
              (τStar.symm (parentPerm qStar τStar r₂)) h2
            simp only [Equiv.apply_symm_apply] at h
            linarith
        -- Two permutations of `Fin d` making the same function strictly decreasing are EQUAL!
        have hperm_eq : ∀ (p₁ p₂ : Equiv.Perm (Fin d)) (g : Fin d → ℝ),
            (∀ r₁ r₂, r₁ < r₂ → g (p₁ r₂) < g (p₁ r₁)) →
            (∀ r₁ r₂, r₁ < r₂ → g (p₂ r₂) < g (p₂ r₁)) → p₁ = p₂ := by
          intro p₁ p₂ g h1 h2
          -- `p₂⁻¹ * p₁` is strictly increasing on `Fin d`, hence the identity!
          have hmono : StrictMono (fun r : Fin d => p₂.symm (p₁ r)) := by
            intro r₁ r₂ hlt
            by_contra hnot
            rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
            · exact ne_of_lt hlt (p₁.injective (p₂.symm.injective heq.symm))
            · have ha := h1 r₁ r₂ hlt
              have hb := h2 (p₂.symm (p₁ r₂)) (p₂.symm (p₁ r₁)) hgt
              simp only [Equiv.apply_symm_apply] at hb
              linarith
          have hid : ∀ r : Fin d, p₂.symm (p₁ r) = r := by
            intro r
            have hge : ∀ m : ℕ, ∀ s : Fin d, s.1 = m → s.1 ≤ (p₂.symm (p₁ s)).1 := by
              intro m
              induction m with
              | zero => intro s hs; omega
              | succ m ih =>
                intro s hs
                have hlt : (⟨m, by omega⟩ : Fin d) < s := by change m < s.1; omega
                have h1 := ih ⟨m, by omega⟩ rfl
                have h2 := hmono hlt
                exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
            have hle : ∀ m : ℕ, ∀ s : Fin d, d - 1 - s.1 = m → (p₂.symm (p₁ s)).1 ≤ s.1 := by
              intro m
              induction m with
              | zero => intro s hs; omega
              | succ m ih =>
                intro s hs
                have hlt : s < ⟨s.1 + 1, by omega⟩ := by change s.1 < s.1 + 1; omega
                have h1 := ih ⟨s.1 + 1, by omega⟩ (by dsimp only; omega)
                have h2 := hmono hlt
                omega
            exact Fin.ext (le_antisymm (hle (d - 1 - r.1) r rfl) (hge r.1 r rfl))
          ext r
          have := congrArg p₂ (hid r)
          simpa using this
        exact hperm_eq (parentPerm qStar τStar) π (kuhnFrac N z (uOf ε)) hpar_anti hordC
      -- Uniqueness: no OTHER `p ∈ bucket π` can satisfy `∀ m, 0 < kuhnBary (k * N) (subSimplex p) (uOf ε) m`!
      rw [Finset.sum_eq_single pStar]
      · simp [hpStar_pos]
      · intro p _ hne
        rw [if_neg]
        intro hpos
        apply hne
        obtain ⟨hbndP, hordP⟩ := (hbary_pos_iff (k * N) (subSimplex p) (uOf ε)).mp hpos
        have hq_eq : p.1 = qStar := by
          funext i
          have h1 := hbndP i
          have hfl : ((p.1 i).1 : ℤ) = ⌊(k : ℝ) * kuhnFrac N z (uOf ε) i⌋ := by
            rw [Int.floor_eq_iff]
            simp only [kuhnFrac, subSimplex, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h1 ⊢
            constructor <;> linarith
          exact Fin.ext (by have := hqStar_cast i; omega)
        have hτ_eq : p.2 = τStar := by
          -- Both `p.2` and `τStar` sort `fracFine` strictly descending!
          have hordP' : ∀ r₁ r₂ : Fin d, r₁ < r₂ → fracFine (p.2 r₂) < fracFine (p.2 r₁) := by
            intro r₁ r₂ hlt
            have h := hordP r₁ r₂ hlt
            simpa [fracFine, subSimplex, hq_eq] using h
          have hmono : StrictMono (fun r : Fin d => τStar.symm (p.2 r)) := by
            intro r₁ r₂ hlt
            by_contra hnot
            rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
            · exact ne_of_lt hlt (p.2.injective (τStar.symm.injective heq.symm))
            · have ha := hordP' r₁ r₂ hlt
              have hb := hτStar_anti (τStar.symm (p.2 r₂)) (τStar.symm (p.2 r₁)) hgt
              simp only [Equiv.apply_symm_apply] at hb
              linarith
          have hid : ∀ r : Fin d, τStar.symm (p.2 r) = r := by
            intro r
            have hge : ∀ m : ℕ, ∀ s : Fin d, s.1 = m → s.1 ≤ (τStar.symm (p.2 s)).1 := by
              intro m
              induction m with
              | zero => intro s hs; omega
              | succ m ih =>
                intro s hs
                have hlt : (⟨m, by omega⟩ : Fin d) < s := by change m < s.1; omega
                exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih ⟨m, by omega⟩ rfl) (hmono hlt))
            have hle : ∀ m : ℕ, ∀ s : Fin d, d - 1 - s.1 = m → (τStar.symm (p.2 s)).1 ≤ s.1 := by
              intro m
              induction m with
              | zero => intro s hs; omega
              | succ m ih =>
                intro s hs
                have hlt : s < ⟨s.1 + 1, by omega⟩ := by change s.1 < s.1 + 1; omega
                have h1 := ih ⟨s.1 + 1, by omega⟩ (by dsimp only; omega)
                have h2 := hmono hlt
                omega
            exact Fin.ext (le_antisymm (hle (d - 1 - r.1) r rfl) (hge r.1 r rfl))
          ext r
          have := congrArg τStar (hid r)
          simpa using this
        exact Prod.ext hq_eq hτ_eq
      · intro hnot; exact absurd hpStar_mem hnot
    · simp only [hC, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : ¬ ∀ m : Fin (d + 1), 0 < kuhnBary (k * N) (subSimplex p) (uOf ε) m :=
        fun hpos => hC (hfine_implies_coarse p hp hpos)
      simp [hnot]

end SubdivisionInvariance

end Uniform.Frontier.Cardozo
