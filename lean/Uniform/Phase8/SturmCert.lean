/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Computable Sturm-Sequence Root Certification (Phase 8 / Frontier P5)

Provides a self-contained, computable, kernel-decidable Sturm-sequence certificate checker
over `ℚ[X]` (represented as ascending-degree `List ℚ` coefficient lists, avoiding `Finset` so
`decide +kernel` runs in milliseconds), together with real-analysis existence and uniqueness
theorems (`intermediate_value_Icc` + strict monotonicity) for concrete irrational equilibrium
roots:

1. **Solan--Vieille (2002/2003) exact period-2 quartic**:
   `27 z^4 - 121 z^3 + 179 z^2 - 96 z + 15 = 0` on `[1/4, 27/100]`,
   certified square-free with Sturm variation drop `1` (and ambiguous `[0, 1]` rejected with
   variation drop `2`), plus `∃! z : ℝ` uniqueness inside `(1/4, 27/100)`.
2. **Three-player golden-ratio equilibrium quadratic**:
   `x^2 + x - 1 = 0` on `[1/2, 2/3]`, certified square-free with Sturm variation drop `1`
   and `∃! x : ℝ` uniqueness inside `(1/2, 2/3)`.
-/

@[expose] public section

namespace Uniform.Phase8.SturmCert

/-! ## Section 1: Computable Univariate Polynomial Arithmetic in `ℚ[X]` -/

/-- Drop trailing zero coefficients from an ascending-degree polynomial coefficient list. -/
def trimPoly (p : List ℚ) : List ℚ :=
  (p.reverse.dropWhile (fun c => decide (c = 0))).reverse

/-- Degree of a trimmed polynomial (`0` for constants and the zero polynomial). -/
def polyDeg (p : List ℚ) : ℕ :=
  match trimPoly p with
  | [] => 0
  | _ :: xs => xs.length

/-- Leading coefficient of a polynomial (`0` for the zero polynomial). -/
def polyLead (p : List ℚ) : ℚ :=
  match (trimPoly p).reverse with
  | [] => 0
  | c :: _ => c

/-- Exact Horner evaluation of an ascending-degree polynomial at `x : ℚ`. -/
def polyEval (p : List ℚ) (x : ℚ) : ℚ :=
  p.foldr (fun c acc => c + x * acc) 0

/-- Formal derivative of an ascending-degree polynomial over `ℚ`. -/
def polyDerivAux (idx : ℕ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => ((idx : ℚ) * c) :: polyDerivAux (idx + 1) cs

/-- Exact formal derivative `p'` of `p ∈ ℚ[X]`. -/
def polyDeriv : List ℚ → List ℚ
  | [] => []
  | _ :: cs => trimPoly (polyDerivAux 1 cs)

/-- Multiply every coefficient of `p` by a rational scalar `s`. -/
def polyScale (s : ℚ) (p : List ℚ) : List ℚ :=
  trimPoly (p.map (fun c => s * c))

/-- Subtract two ascending-degree polynomials `p - q`. -/
def polySubAux : List ℚ → List ℚ → List ℚ
  | [], [] => []
  | a :: as, [] => a :: as
  | [], b :: bs => (-b) :: polySubAux [] bs
  | a :: as, b :: bs => (a - b) :: polySubAux as bs

/-- Trimmed polynomial subtraction `p - q`. -/
def polySub (p q : List ℚ) : List ℚ :=
  trimPoly (polySubAux p q)

/-- Negate a polynomial `-p`. -/
def polyNeg (p : List ℚ) : List ℚ :=
  trimPoly (p.map (fun c => -c))

/-- Multiply `p` by `X ^ k` (prepend `k` zeros). -/
def polyShift (k : ℕ) (p : List ℚ) : List ℚ :=
  trimPoly (List.replicate k 0 ++ p)

/-- Bounded-fuel Euclidean remainder `p % q` in `ℚ[X]`. -/
def polyRemFuel : ℕ → List ℚ → List ℚ → List ℚ
  | 0, r, _ => trimPoly r
  | fuel + 1, r, d =>
    let rt := trimPoly r
    let dt := trimPoly d
    if dt.isEmpty || rt.length < dt.length then
      rt
    else
      let shift := rt.length - dt.length
      let factor := polyLead rt / polyLead dt
      let subtrahend := polyShift shift (polyScale factor dt)
      polyRemFuel fuel (polySub rt subtrahend) dt

/-- Exact polynomial remainder `p % q` in `ℚ[X]`. -/
def polyRem (p q : List ℚ) : List ℚ :=
  polyRemFuel (p.length + 1) p q

/-- Bounded-fuel monic GCD of two polynomials in `ℚ[X]`. -/
def polyGcdFuel : ℕ → List ℚ → List ℚ → List ℚ
  | 0, a, _ => trimPoly a
  | fuel + 1, a, b =>
    let at' := trimPoly a
    let bt' := trimPoly b
    if bt'.isEmpty then
      if at'.isEmpty then [] else polyScale (1 / polyLead at') at'
    else
      polyGcdFuel fuel bt' (polyRem at' bt')

/-- Exact monic GCD in `ℚ[X]`. -/
def polyGcd (a b : List ℚ) : List ℚ :=
  polyGcdFuel (a.length + b.length + 2) a b

/-- Decidable check that `p` is non-constant and square-free (`gcd(p, p')` has degree `0`). -/
def isSquareFree (p : List ℚ) : Bool :=
  let pt := trimPoly p
  decide (1 < pt.length) && decide ((polyGcd pt (polyDeriv pt)).length = 1)

/-! ## Section 2: Sturm Chain & Isolating-Interval Certification -/

/-- Bounded-fuel Sturm remainder chain generator starting from `(p0, p1)`. -/
def sturmChainFuel : ℕ → List ℚ → List ℚ → List (List ℚ)
  | 0, a, _ => [a]
  | fuel + 1, a, b =>
    let bt := trimPoly b
    if bt.isEmpty then
      [a]
    else
      let rem := polyRem a bt
      if rem.isEmpty then
        [a, bt]
      else
        a :: sturmChainFuel fuel bt (polyNeg rem)

/-- Construct the Sturm sequence `(p, p', -(p % p'), ...)` for `p ∈ ℚ[X]`. -/
def sturmChain (p : List ℚ) : List (List ℚ) :=
  let pt := trimPoly p
  sturmChainFuel (pt.length + 2) pt (polyDeriv pt)

/-- Exact sign in `{-1, 0, 1}` of a rational number. -/
def ratSign (q : ℚ) : Int :=
  if q > 0 then 1 else if q < 0 then -1 else 0

/-- Count adjacent sign changes in a list of nonzero signs. -/
def countChanges : List Int → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a ≠ b then 1 else 0) + countChanges (b :: rest)

/-- Number of Sturm sign variations of `chain` at rational point `x`. -/
def signVariations (chain : List (List ℚ)) (x : ℚ) : ℕ :=
  let signs := (chain.map (fun p => ratSign (polyEval p x))).filter (fun s => decide (s ≠ 0))
  countChanges signs

/-- Sturm variation drop `V(lo) - V(hi)` for polynomial `p` on `[lo, hi]`. -/
def sturmVariationDrop (p : List ℚ) (lo hi : ℚ) : Int :=
  let chain := sturmChain p
  (signVariations chain lo : Int) - (signVariations chain hi : Int)

/-- Decidable P5 Sturm-sequence isolating-interval certificate checker:
checks `lo < hi`, `isSquareFree p`, nonzero endpoints, and `V(lo) - V(hi) = 1`. -/
def verifySturmInterval (p : List ℚ) (lo hi : ℚ) : Bool :=
  decide (lo < hi) &&
  isSquareFree p &&
  decide (polyEval p lo ≠ 0) &&
  decide (polyEval p hi ≠ 0) &&
  decide (sturmVariationDrop p lo hi = 1)

/-! ## Section 3: Kernel-Decidable Certificates for Canonical Equilibrium Polynomials -/

/-- Solan--Vieille (2002/2003) exact period-2 quartic `27 z^4 - 121 z^3 + 179 z^2 - 96 z + 15`. -/
def svQuartic : List ℚ := [15, -96, 179, -121, 27]

/-- Three-player golden-ratio equilibrium quadratic `x^2 + x - 1`. -/
def goldenPoly : List ℚ := [-1, 1, 1]

/-- Kernel-decidable Sturm certification of the Solan--Vieille quartic on `[1/4, 27/100]`. -/
theorem svQuartic_sturm_certified :
    verifySturmInterval svQuartic (1 / 4) (27 / 100) = true := by
  decide +kernel

/-- Ambiguous interval `[0, 1]` contains `2` roots of `svQuartic` and is rejected. -/
theorem svQuartic_sturm_rejects_ambiguous :
    verifySturmInterval svQuartic 0 1 = false := by
  decide +kernel

/-- Exact Sturm variation drop of `svQuartic` on `[0, 1]` is `2`. -/
theorem svQuartic_variation_drop_unit :
    sturmVariationDrop svQuartic 0 1 = 2 := by
  decide +kernel

/-- Kernel-decidable Sturm certification of `x^2 + x - 1` on `[1/2, 2/3]`. -/
theorem goldenPoly_sturm_certified :
    verifySturmInterval goldenPoly (1 / 2) (2 / 3) = true := by
  decide +kernel

/-- Non-square-free polynomial `(x - 1/2)^2 = 1/4 - x + x^2` is rejected. -/
theorem repeated_root_rejected :
    verifySturmInterval [1 / 4, -1, 1] 0 1 = false := by
  decide +kernel

/-! ## Section 4: Real-Analysis Unique-Root Theorems in `ℝ` -/

/-- Real evaluation of the Solan--Vieille quartic `27 z^4 - 121 z^3 + 179 z^2 - 96 z + 15`. -/
def svQuarticReal (z : ℝ) : ℝ :=
  27 * z ^ 4 - 121 * z ^ 3 + 179 * z ^ 2 - 96 * z + 15

/-- Real evaluation of the golden-ratio quadratic `x^2 + x - 1`. -/
def goldenPolyReal (x : ℝ) : ℝ :=
  x ^ 2 + x - 1

/-- `svQuarticReal` is strictly decreasing on `[1/4, 27/100]`. -/
theorem svQuarticReal_strictAntiOn :
    StrictAntiOn svQuarticReal (Set.Icc (1 / 4 : ℝ) (27 / 100)) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  unfold svQuarticReal
  have hdiff :
      (27 * b ^ 4 - 121 * b ^ 3 + 179 * b ^ 2 - 96 * b + 15) -
      (27 * a ^ 4 - 121 * a ^ 3 + 179 * a ^ 2 - 96 * a + 15) =
      (b - a) * (27 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) -
        121 * (b ^ 2 + b * a + a ^ 2) + 179 * (b + a) - 96) := by
    ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have ha2 : a ^ 2 ≤ (27 / 100 : ℝ) ^ 2 := by nlinarith
  have hb2 : b ^ 2 ≤ (27 / 100 : ℝ) ^ 2 := by nlinarith
  have hab2 : b * a ≤ (27 / 100 : ℝ) ^ 2 := by nlinarith
  have ha2_lo : (1 / 4 : ℝ) ^ 2 ≤ a ^ 2 := by nlinarith
  have hb2_lo : (1 / 4 : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith
  have hab_lo : (1 / 4 : ℝ) ^ 2 ≤ b * a := by nlinarith
  have hcube : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 * (27 / 100 : ℝ) ^ 3 := by
    have h1 : b ^ 3 ≤ (27 / 100 : ℝ) ^ 3 := by nlinarith
    have h2 : b ^ 2 * a ≤ (27 / 100 : ℝ) ^ 3 := by nlinarith
    have h3 : b * a ^ 2 ≤ (27 / 100 : ℝ) ^ 3 := by nlinarith
    have h4 : a ^ 3 ≤ (27 / 100 : ℝ) ^ 3 := by nlinarith
    linarith
  have hquad : 3 * (1 / 4 : ℝ) ^ 2 ≤ b ^ 2 + b * a + a ^ 2 := by linarith
  have hfactor :
      27 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) -
        121 * (b ^ 2 + b * a + a ^ 2) + 179 * (b + a) - 96 < 0 := by
    nlinarith
  have hprod : (b - a) * (27 * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) -
        121 * (b ^ 2 + b * a + a ^ 2) + 179 * (b + a) - 96) < 0 :=
    mul_neg_of_pos_of_neg hba hfactor
  linarith

/-- Certified unique real root of the Solan--Vieille period-2 quartic inside `(1/4, 27/100)`. -/
theorem svQuartic_unique_real_root :
    ∃! z : ℝ, (1 / 4 : ℝ) < z ∧ z < 27 / 100 ∧ svQuarticReal z = 0 := by
  have hcont : ContinuousOn svQuarticReal (Set.Icc (1 / 4 : ℝ) (27 / 100)) := by
    unfold svQuarticReal
    fun_prop
  have hlo : (0 : ℝ) < svQuarticReal (1 / 4) := by
    unfold svQuarticReal; norm_num
  have hhi : svQuarticReal (27 / 100) < 0 := by
    unfold svQuarticReal; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (svQuarticReal (27 / 100)) (svQuarticReal (1 / 4)) :=
    ⟨hhi.le, hlo.le⟩
  obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 27 / 100)
    hcont hmem
  have hz_lo : (1 / 4 : ℝ) < z := by
    rcases lt_or_eq_of_le hz_icc.1 with h | rfl
    · exact h
    · linarith
  have hz_hi : z < 27 / 100 := by
    rcases lt_or_eq_of_le hz_icc.2 with h | rfl
    · exact h
    · linarith
  refine ⟨z, ⟨hz_lo, hz_hi, hz_eq⟩, ?_⟩
  intro y ⟨hy_lo, hy_hi, hy_eq⟩
  have hy_icc : y ∈ Set.Icc (1 / 4 : ℝ) (27 / 100) := ⟨hy_lo.le, hy_hi.le⟩
  rcases lt_trichotomy y z with hlt | rfl | hgt
  · have := svQuarticReal_strictAntiOn hy_icc hz_icc hlt
    linarith
  · rfl
  · have := svQuarticReal_strictAntiOn hz_icc hy_icc hgt
    linarith

/-- Certified unique real root of `x^2 + x - 1 = 0` inside `(1/2, 2/3)`. -/
theorem goldenPoly_unique_real_root :
    ∃! x : ℝ, (1 / 2 : ℝ) < x ∧ x < 2 / 3 ∧ goldenPolyReal x = 0 := by
  have hcont : ContinuousOn goldenPolyReal (Set.Icc (1 / 2 : ℝ) (2 / 3)) := by
    unfold goldenPolyReal
    fun_prop
  have hlo : goldenPolyReal (1 / 2) < 0 := by
    unfold goldenPolyReal; norm_num
  have hhi : (0 : ℝ) < goldenPolyReal (2 / 3) := by
    unfold goldenPolyReal; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (goldenPolyReal (1 / 2)) (goldenPolyReal (2 / 3)) :=
    ⟨hlo.le, hhi.le⟩
  obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3)
    hcont hmem
  have hx_lo : (1 / 2 : ℝ) < x := by
    rcases lt_or_eq_of_le hx_icc.1 with h | rfl
    · exact h
    · linarith
  have hx_hi : x < 2 / 3 := by
    rcases lt_or_eq_of_le hx_icc.2 with h | rfl
    · exact h
    · linarith
  refine ⟨x, ⟨hx_lo, hx_hi, hx_eq⟩, ?_⟩
  intro y ⟨hy_lo, hy_hi, hy_eq⟩
  unfold goldenPolyReal at hx_eq hy_eq
  have hfac : (y - x) * (y + x + 1) = 0 := by nlinarith
  have hpos : 0 < y + x + 1 := by linarith
  have hzero : y - x = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
  linarith

end Uniform.Phase8.SturmCert
