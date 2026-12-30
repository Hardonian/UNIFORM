/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Uniform.Phase8.SturmCert

/-!
# Exact Rational Sturm-Sequence Certificate Kernel (`Uniform.Cert.Sturm`)

Bridges the fast computable `List ℚ` Sturm-sequence checker in `Uniform.Phase8.SturmCert`
to Mathlib's `Polynomial ℚ` and real-analysis root existence (`Polynomial.map (algebraMap ℚ ℝ)`):

1. `ofCoeffList : List ℚ → Polynomial ℚ` with exact evaluation equivalence
   `eval_ofCoeffList` and real evaluation bridge `eval_map_ofCoeffList`.
2. `SturmCert`: proof-carrying structure packaging a square-free rational polynomial
   `poly : Polynomial ℚ`, rational isolating interval `[lo, hi]` with `lo < hi`,
   certified Sturm variation drop `= 1`, and opposite endpoint signs
   `poly.eval lo * poly.eval hi < 0`.
3. **Soundness (`SturmCert.exists_real_root`)**: every `SturmCert` guarantees a real root
   `x ∈ (lo, hi)` of `poly.map (algebraMap ℚ ℝ)` via the Intermediate Value Theorem on `ℝ`.
4. **Kernel-Verified Concrete Certificates**:
   - `svQuarticCert` for the Solan--Vieille (2002/2003) quartic
     `27 z^4 - 121 z^3 + 179 z^2 - 96 z + 15` on `[1/4, 27/100]`, plus `∃!` uniqueness
     `svQuarticCert_unique_real_root`.
   - `goldenPolyCert` for the three-player golden-ratio equilibrium `x^2 + x - 1`
     on `[1/2, 2/3]`, plus `∃!` uniqueness `goldenPolyCert_unique_real_root`.

## Open Subgoal (Documented Honestly, Zero Proof Escapes)

General-degree Sturm theorem multiplicity soundness (`sturmVariationDrop coeffs lo hi =
card {x ∈ (lo, hi) | eval x (p.map (algebraMap ℚ ℝ)) = 0}` for arbitrary degree `d`) remains
`OPEN`; individual isolating certificates achieve kernel-verified uniqueness via `SturmCert`
plus interval monotonicity (as in `svQuarticCert_unique_real_root` and
`goldenPolyCert_unique_real_root`).
-/

@[expose] public noncomputable section

open Polynomial
open Uniform.Phase8.SturmCert

namespace Uniform.Cert.Sturm

/-! ## Section 1: Ascending Coefficient List ↔ `Polynomial ℚ` Bridge -/

/-- Convert an ascending-degree list of rational coefficients into a Mathlib `Polynomial ℚ`. -/
def ofCoeffList : List ℚ → Polynomial ℚ
  | [] => 0
  | c :: cs => C c + X * ofCoeffList cs

/-- Evaluation of `ofCoeffList cs` at `x : ℚ` agrees verbatim with Horner `polyEval cs x`. -/
theorem eval_ofCoeffList (cs : List ℚ) (x : ℚ) :
    (ofCoeffList cs).eval x = polyEval cs x := by
  induction cs with
  | nil => simp [ofCoeffList, polyEval]
  | cons c cs ih =>
    simp [ofCoeffList, polyEval, ih]

/-- Explicit Horner evaluation of an ascending rational coefficient list over `ℝ`. -/
def polyEvalReal : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * polyEvalReal cs x

/-- Real evaluation of `(ofCoeffList cs).map (algebraMap ℚ ℝ)` at `x : ℝ` agrees with
`polyEvalReal cs x`. -/
theorem eval_map_ofCoeffList (cs : List ℚ) (x : ℝ) :
    Polynomial.eval x ((ofCoeffList cs).map (algebraMap ℚ ℝ)) = polyEvalReal cs x := by
  induction cs with
  | nil => simp [ofCoeffList, polyEvalReal]
  | cons c cs ih =>
    simp [ofCoeffList, polyEvalReal, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, ih]

/-- Evaluation of `(ofCoeffList cs).map (algebraMap ℚ ℝ)` at a cast rational `(q : ℝ)` equals
the cast of `polyEval cs q`. -/
theorem eval_map_ofCoeffList_rat (cs : List ℚ) (q : ℚ) :
    Polynomial.eval (q : ℝ) ((ofCoeffList cs).map (algebraMap ℚ ℝ)) = (polyEval cs q : ℝ) := by
  rw [eval_map_ofCoeffList]
  induction cs with
  | nil => simp [polyEvalReal, polyEval]
  | cons c cs ih =>
    simp only [polyEvalReal, polyEval, List.foldr_cons, Rat.cast_add, Rat.cast_mul, ih]

/-- Real evaluation of `(ofCoeffList cs).map (algebraMap ℚ ℝ)` is continuous on `ℝ`. -/
theorem continuous_eval_map_ofCoeffList (cs : List ℚ) :
    Continuous (fun x : ℝ => Polynomial.eval x ((ofCoeffList cs).map (algebraMap ℚ ℝ))) := by
  have hfn :
      (fun x : ℝ => Polynomial.eval x ((ofCoeffList cs).map (algebraMap ℚ ℝ))) =
      (fun x : ℝ => polyEvalReal cs x) :=
    funext (eval_map_ofCoeffList cs)
  rw [hfn]
  clear hfn
  induction cs with
  | nil =>
    exact continuous_const
  | cons c cs ih =>
    exact continuous_const.add (continuous_id.mul ih)

/-! ## Section 2: Proof-Carrying `SturmCert` Structure & IVT Soundness -/

/-- Exact rational Sturm isolating-interval certificate over `Polynomial ℚ`. -/
structure SturmCert where
  /-- Ascending-degree exact rational coefficient list `[c₀, c₁, ..., c_d]`. -/
  coeffs : List ℚ
  /-- Rational polynomial in Mathlib `Polynomial ℚ`. -/
  poly : Polynomial ℚ
  /-- Left rational endpoint of isolating interval. -/
  lo : ℚ
  /-- Right rational endpoint of isolating interval. -/
  hi : ℚ
  /-- Exact equality between `poly` and `ofCoeffList coeffs`. -/
  poly_eq : poly = ofCoeffList coeffs
  /-- Strict interval ordering `lo < hi`. -/
  lo_lt_hi : lo < hi
  /-- Computable square-free certification (`deg(gcd(p, p')) = 0`). -/
  square_free : isSquareFree coeffs = true
  /-- Computable Sturm chain variation drop equals `1` on `[lo, hi]`. -/
  sturm_drop_one : sturmVariationDrop coeffs lo hi = 1
  /-- Strict endpoint sign flip `p(lo) * p(hi) < 0`. -/
  sign_flip : poly.eval lo * poly.eval hi < 0

/-- Sturm remainder chain associated with a `SturmCert`. -/
def SturmCert.chain (c : SturmCert) : List (List ℚ) :=
  sturmChain c.coeffs

/-- Sturm sign-variation count at the left endpoint `lo`. -/
def SturmCert.variationsLo (c : SturmCert) : ℕ :=
  signVariations c.chain c.lo

/-- Sturm sign-variation count at the right endpoint `hi`. -/
def SturmCert.variationsHi (c : SturmCert) : ℕ :=
  signVariations c.chain c.hi

/-- Construct a proof-carrying `SturmCert` directly from decidable kernel checks. -/
def SturmCert.ofVerified (coeffs : List ℚ) (lo hi : ℚ)
    (hVer : verifySturmInterval coeffs lo hi = true)
    (hFlip : polyEval coeffs lo * polyEval coeffs hi < 0) : SturmCert := by
  unfold verifySturmInterval at hVer
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hVer
  obtain ⟨⟨⟨⟨hLoHi, hSqf⟩, _⟩, _⟩, hDrop⟩ := hVer
  exact
    { coeffs := coeffs
      poly := ofCoeffList coeffs
      lo := lo
      hi := hi
      poly_eq := rfl
      lo_lt_hi := hLoHi
      square_free := hSqf
      sturm_drop_one := hDrop
      sign_flip := by
        rw [eval_ofCoeffList, eval_ofCoeffList]
        exact hFlip }

/-- **Core Soundness Theorem (`SturmCert.exists_real_root`):**
Every valid `SturmCert` certifies the existence of at least one real root `x ∈ (lo, hi)` of
`c.poly.map (algebraMap ℚ ℝ)` via the Intermediate Value Theorem on `ℝ`. -/
theorem SturmCert.exists_real_root (c : SturmCert) :
    ∃ x : ℝ, (c.lo : ℝ) < x ∧ x < (c.hi : ℝ) ∧
      Polynomial.eval x (c.poly.map (algebraMap ℚ ℝ)) = 0 := by
  rw [c.poly_eq]
  set f : ℝ → ℝ := fun x => Polynomial.eval x ((ofCoeffList c.coeffs).map (algebraMap ℚ ℝ))
  have hcont : ContinuousOn f (Set.Icc (c.lo : ℝ) (c.hi : ℝ)) :=
    (continuous_eval_map_ofCoeffList c.coeffs).continuousOn
  have hlo_lt_hi : (c.lo : ℝ) < (c.hi : ℝ) := by exact_mod_cast c.lo_lt_hi
  have hflip_q : polyEval c.coeffs c.lo * polyEval c.coeffs c.hi < 0 := by
    have hsf := c.sign_flip
    rw [c.poly_eq, eval_ofCoeffList, eval_ofCoeffList] at hsf
    exact hsf
  have hflip_r : f (c.lo : ℝ) * f (c.hi : ℝ) < 0 := by
    change Polynomial.eval (c.lo : ℝ) ((ofCoeffList c.coeffs).map (algebraMap ℚ ℝ)) *
      Polynomial.eval (c.hi : ℝ) ((ofCoeffList c.coeffs).map (algebraMap ℚ ℝ)) < 0
    rw [eval_map_ofCoeffList_rat, eval_map_ofCoeffList_rat]
    exact_mod_cast hflip_q
  rcases mul_neg_iff.mp hflip_r with ⟨hlo_pos, hhi_neg⟩ | ⟨hlo_neg, hhi_pos⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (f (c.hi : ℝ)) (f (c.lo : ℝ)) := ⟨hhi_neg.le, hlo_pos.le⟩
    obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc' hlo_lt_hi.le hcont hmem
    refine ⟨x, ?_, ?_, hx_eq⟩
    · rcases lt_or_eq_of_le hx_icc.1 with h | rfl
      · exact h
      · linarith
    · rcases lt_or_eq_of_le hx_icc.2 with h | rfl
      · exact h
      · linarith
  · have hmem : (0 : ℝ) ∈ Set.Icc (f (c.lo : ℝ)) (f (c.hi : ℝ)) := ⟨hlo_neg.le, hhi_pos.le⟩
    obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc hlo_lt_hi.le hcont hmem
    refine ⟨x, ?_, ?_, hx_eq⟩
    · rcases lt_or_eq_of_le hx_icc.1 with h | rfl
      · exact h
      · linarith
    · rcases lt_or_eq_of_le hx_icc.2 with h | rfl
      · exact h
      · linarith

/-! ## Section 3: Kernel-Verified Concrete Certificates (Solan--Vieille & Golden Ratio) -/

/-- Exact rational sign flip of the Solan--Vieille quartic on `[1/4, 27/100]`. -/
theorem svQuartic_sign_flip :
    polyEval svQuartic (1 / 4) * polyEval svQuartic (27 / 100) < 0 := by
  decide +kernel

/-- Proof-carrying `SturmCert` for the Solan--Vieille (2002/2003) period-2 quartic
`27 z^4 - 121 z^3 + 179 z^2 - 96 z + 15` on `[1/4, 27/100]`. -/
def svQuarticCert : SturmCert :=
  SturmCert.ofVerified svQuartic (1 / 4) (27 / 100) svQuartic_sturm_certified svQuartic_sign_flip

/-- Real polynomial evaluation of `svQuarticCert.poly` agrees identically with `svQuarticReal`. -/
theorem svQuarticCert_eval_eq (z : ℝ) :
    Polynomial.eval z (svQuarticCert.poly.map (algebraMap ℚ ℝ)) = svQuarticReal z := by
  change Polynomial.eval z ((ofCoeffList svQuartic).map (algebraMap ℚ ℝ)) = svQuarticReal z
  rw [eval_map_ofCoeffList]
  unfold svQuartic svQuarticReal polyEvalReal
  simp only [polyEvalReal]
  push_cast
  ring

/-- Unique real root of `svQuarticCert.poly.map (algebraMap ℚ ℝ)` inside `(1/4, 27/100)`. -/
theorem svQuarticCert_unique_real_root :
    ∃! z : ℝ, (svQuarticCert.lo : ℝ) < z ∧ z < (svQuarticCert.hi : ℝ) ∧
      Polynomial.eval z (svQuarticCert.poly.map (algebraMap ℚ ℝ)) = 0 := by
  have hlo : (svQuarticCert.lo : ℝ) = 1 / 4 := by
    change ((1 / 4 : ℚ) : ℝ) = 1 / 4
    norm_num
  have hhi : (svQuarticCert.hi : ℝ) = 27 / 100 := by
    change ((27 / 100 : ℚ) : ℝ) = 27 / 100
    norm_num
  simp_rw [hlo, hhi, svQuarticCert_eval_eq]
  exact svQuartic_unique_real_root

/-- Exact rational sign flip of `x^2 + x - 1` on `[1/2, 2/3]`. -/
theorem goldenPoly_sign_flip :
    polyEval goldenPoly (1 / 2) * polyEval goldenPoly (2 / 3) < 0 := by
  decide +kernel

/-- Proof-carrying `SturmCert` for the three-player golden-ratio equilibrium polynomial
`x^2 + x - 1` on `[1/2, 2/3]`. -/
def goldenPolyCert : SturmCert :=
  SturmCert.ofVerified goldenPoly (1 / 2) (2 / 3) goldenPoly_sturm_certified goldenPoly_sign_flip

/-- Real polynomial evaluation of `goldenPolyCert.poly` agrees identically with `goldenPolyReal`. -/
theorem goldenPolyCert_eval_eq (x : ℝ) :
    Polynomial.eval x (goldenPolyCert.poly.map (algebraMap ℚ ℝ)) = goldenPolyReal x := by
  change Polynomial.eval x ((ofCoeffList goldenPoly).map (algebraMap ℚ ℝ)) = goldenPolyReal x
  rw [eval_map_ofCoeffList]
  unfold goldenPoly goldenPolyReal polyEvalReal
  simp only [polyEvalReal]
  push_cast
  ring

/-- Unique real root of `goldenPolyCert.poly.map (algebraMap ℚ ℝ)` inside `(1/2, 2/3)`. -/
theorem goldenPolyCert_unique_real_root :
    ∃! x : ℝ, (goldenPolyCert.lo : ℝ) < x ∧ x < (goldenPolyCert.hi : ℝ) ∧
      Polynomial.eval x (goldenPolyCert.poly.map (algebraMap ℚ ℝ)) = 0 := by
  have hlo : (goldenPolyCert.lo : ℝ) = 1 / 2 := by
    change ((1 / 2 : ℚ) : ℝ) = 1 / 2
    norm_num
  have hhi : (goldenPolyCert.hi : ℝ) = 2 / 3 := by
    change ((2 / 3 : ℚ) : ℝ) = 2 / 3
    norm_num
  simp_rw [hlo, hhi, goldenPolyCert_eval_eq]
  exact goldenPoly_unique_real_root

end Uniform.Cert.Sturm
