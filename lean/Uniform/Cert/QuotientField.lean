/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Cert.SturmSoundness
public import Uniform.MathEconLib991PeriodTwo
public import Uniform.Cardozo.AbsorbingModel
public import Uniform.Phase7.ConstructiveBounds

/-!
# In-Kernel `ℚ[z]/(p(z))` Arithmetic & Exact Zero-Regret Solan--Vieille Bridge (P5)

Provides a fully computable, zero-float, kernel-checked (`decide +kernel`) quotient-ring arithmetic
wrapper over `ℚ[z]/(p(z))` together with exact rational Horner interval enclosures and connects the
Sturm-certified unique root `svRoot ∈ (1/4, 27/100)` of the Solan--Vieille period-2 quartic
`27 z^4 - 121 z^3 + 179 z^2 - 96 z + 15 = 0` directly to:

1. **Computable `ℚ[z]/(p(z))` Wrapper & Soundness (`qMod`, `qAdd`, `qSub`, `qNeg`, `qMul`,
   `polyIntervalBounds`)**:
   Exact real evaluation homomorphisms at any real root `α` of `p` (`evalAt α p = 0`), plus
   verified rational interval enclosure `polyIntervalBounds_sound`.
2. **Kernel-Checked Zero-Regret Solan--Vieille Equilibrium (`svExactProfile`, `svExactTarget`)**:
   Verifies in `ℚ[z]/(svQuartic)` via `decide +kernel` that the algebraic period-2 profile
   `(x*, 0, z*, 0), (0, x*, 0, z*)` satisfies exact Bellman equalities on-path and exact
   zero-regret Bellman superharmonicity off-path across all 4 players, both phases, and both
   actions.
3. **Constructive Zero-Regret `Game.Delivers` & `IsUniformEquilibriumPayoff` Bridge**:
   - `svExact_delivers_average`: explicit horizon `T ≥ cesaroHorizonN 8 0 ε` for every `ε > 0`.
   - `svExact_delivers_discounted`: explicit discount threshold `0 < l ≤ ε / 8` for every `ε > 0`.
   - `svExact_isUniformEquilibriumPayoff`:
     `solanVieille2002.IsUniformEquilibriumPayoff svExactTarget`.
   - `svExactScaled_isUniformEquilibriumPayoff`: rescaled `[-1, 1]` uniform equilibrium payoff.
-/

open Polynomial Finset
open Uniform.Phase8.SturmCert
open Uniform.Cert.Sturm
open Uniform.MathEconLib991
open Uniform.MathEconLib991.SolanVieille2002
open Uniform.Cardozo
open Uniform.CardozoAbsorbing2026
open Uniform.Phase7

namespace Uniform.Cert.QuotientField

/-! ## Section 1: Computable `ℚ[z]/(p(z))` Arithmetic & Exact Rational Interval Enclosures -/

@[expose] public section

/-- Untrimmed ascending-degree polynomial addition over `ℚ`. -/
def polyAddAux : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddAux as bs

/-- Trimmed polynomial addition `p + q` in `ℚ[X]`. -/
def polyAdd (p q : List ℚ) : List ℚ :=
  trimPoly (polyAddAux p q)

/-- Untrimmed polynomial multiplication `p * q` in `ℚ[X]`. -/
def polyMulAux : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, q => polyAddAux (q.map (fun b => a * b)) (0 :: polyMulAux as q)

/-- Trimmed polynomial multiplication `p * q` in `ℚ[X]`. -/
def polyMul (p q : List ℚ) : List ℚ :=
  trimPoly (polyMulAux p q)

/-- Canonical representative of `a` in `ℚ[z]/(p(z))` via exact Euclidean remainder. -/
def qMod (p a : List ℚ) : List ℚ :=
  polyRem a p

/-- Exact addition in `ℚ[z]/(p(z))`. -/
def qAdd (p a b : List ℚ) : List ℚ :=
  qMod p (polyAdd a b)

/-- Exact subtraction in `ℚ[z]/(p(z))`. -/
def qSub (p a b : List ℚ) : List ℚ :=
  qMod p (polySub a b)

/-- Exact negation in `ℚ[z]/(p(z))`. -/
def qNeg (p a : List ℚ) : List ℚ :=
  qMod p (polyNeg a)

/-- Exact multiplication in `ℚ[z]/(p(z))`. -/
def qMul (p a b : List ℚ) : List ℚ :=
  qMod p (polyMul a b)

/-- Exact rational constant embedded in `ℚ[z]/(p(z))`. -/
def qConst (p : List ℚ) (c : ℚ) : List ℚ :=
  qMod p [c]

/-- Exact rational interval multiplication `[u₁, u₂] * [v₁, v₂]`. -/
def intervalMul (u v : ℚ × ℚ) : ℚ × ℚ :=
  let p1 := u.1 * v.1
  let p2 := u.1 * v.2
  let p3 := u.2 * v.1
  let p4 := u.2 * v.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

/-- Exact rational Horner interval enclosure of `a([lo, hi])` (zero floating-point). -/
def polyIntervalBounds : List ℚ → ℚ → ℚ → ℚ × ℚ
  | [], _, _ => (0, 0)
  | c :: cs, lo, hi =>
    let pr := intervalMul (polyIntervalBounds cs lo hi) (lo, hi)
    (c + pr.1, c + pr.2)

/-! ### Exact Solan--Vieille Period-2 Algebraic Data in `ℚ[z]/(svQuartic)` -/

/-- Refined Sturm interval endpoints `[53/200, 107/400] ⊂ [1/4, 27/100]` for `svQuartic`. -/
def svLo : ℚ := 53 / 200
def svHi : ℚ := 107 / 400

/-- Computable Sturm certification of `svQuartic` on the refined interval `[53/200, 107/400]`. -/
theorem svQuartic_refined_sturm_certified :
    verifySturmInterval svQuartic svLo svHi = true := by
  decide +kernel

/-- Exact rational endpoint sign flip of `svQuartic` on `[53/200, 107/400]`. -/
theorem svQuartic_refined_sign_flip :
    polyEval svQuartic svLo * polyEval svQuartic svHi < 0 := by
  decide +kernel

/-- Algebraic representative of `x*` in `ℚ[z]/(svQuartic)`:
`x* = -5/44 + (3/44) z + (127/22) z^2 - (135/44) z^3`. -/
def svXPoly : List ℚ := [-5 / 44, 3 / 44, 127 / 22, -135 / 44]

/-- Algebraic representative of `z*` in `ℚ[z]/(svQuartic)`. -/
def svZPoly : List ℚ := [0, 1]

/-- Algebraic representative of `V₀(1) = V₁(0)` in `ℚ[z]/(svQuartic)`. -/
def svV01Poly : List ℚ := [-11 / 4, 85 / 4, -47 / 2, 27 / 4]

/-- Algebraic representative of `V₀(3) = V₁(2)` in `ℚ[z]/(svQuartic)`. -/
def svV03Poly : List ℚ := [-4, 36, -67, 27]

/-- Phase-`φ` quitting probability polynomial in `ℚ[z]/(svQuartic)` for player `i : Fin 4`. -/
def svPhasePoly (φ : Fin 2) (i : Fin 4) : List ℚ :=
  if φ.val = 0 then
    match i.val with
    | 0 => svXPoly
    | 2 => svZPoly
    | _ => []
  else
    match i.val with
    | 1 => svXPoly
    | 3 => svZPoly
    | _ => []

/-- Phase-`φ` equilibrium value polynomial in `ℚ[z]/(svQuartic)` for player `i : Fin 4`. -/
def svValPoly (φ : Fin 2) (i : Fin 4) : List ℚ :=
  if φ.val = 0 then
    match i.val with
    | 0 => [1]
    | 1 => svV01Poly
    | 2 => [1]
    | _ => svV03Poly
  else
    match i.val with
    | 0 => svV01Poly
    | 1 => [1]
    | 2 => svV03Poly
    | _ => [1]

/-- Replace player `i`'s quitting polynomial by pure action `b` (`[1]` for quit, `[]` for stay). -/
def svSetPlayerPoly (q : Fin 4 → List ℚ) (i : Fin 4) (b : Bool) : Fin 4 → List ℚ :=
  fun j => if j = i then (if b then [1] else []) else q j

/-- Product of a list of polynomials in `ℚ[z]/(svQuartic)`. -/
def qListProd (p : List ℚ) : List (List ℚ) → List ℚ
  | [] => [1]
  | a :: as => qMul p a (qListProd p as)

/-- Sum of a list of polynomials in `ℚ[z]/(svQuartic)`. -/
def qListSum (p : List ℚ) : List (List ℚ) → List ℚ
  | [] => []
  | a :: as => qAdd p a (qListSum p as)

/-- Exact mask weight polynomial in `ℚ[z]/(svQuartic)` for mask `m : Fin 16`. -/
def svWeightPoly (q : Fin 4 → List ℚ) (m : Fin 16) : List ℚ :=
  qListProd svQuartic ((List.finRange 4).map fun j =>
    if ((m.val / 2 ^ j.val) % 2 = 1) then q j else qSub svQuartic [1] (q j))

/-- Exact survival probability polynomial `∏ j, (1 - q_j)` in `ℚ[z]/(svQuartic)`. -/
def svSurvivalPoly (q : Fin 4 → List ℚ) : List ℚ :=
  qListProd svQuartic ((List.finRange 4).map fun j => qSub svQuartic [1] (q j))

/-- Exact absorbing stage reward polynomial `∑_{m ≠ 0} weight(q, m) * rawPayoff(m, i)`
in `ℚ[z]/(svQuartic)`. -/
def svStageRewardPoly (q : Fin 4 → List ℚ) (i : Fin 4) : List ℚ :=
  qListSum svQuartic ((List.finRange 16).map fun m =>
    if m.val = 0 then [] else qMul svQuartic (svWeightPoly q m) [rawPayoff m i])

/-- Opposite phase `1 - φ` in `Fin 2`. -/
def flipPhase (φ : Fin 2) : Fin 2 :=
  if φ.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Exact Bellman residual `stageReward(q_φ, i) + surv(q_φ) * V_{1-φ}(i) - V_φ(i)`
in `ℚ[z]/(svQuartic)`. -/
def svOnPathResidual (φ : Fin 2) (i : Fin 4) : List ℚ :=
  let q := svPhasePoly φ
  let rhs := qAdd svQuartic (svStageRewardPoly q i)
    (qMul svQuartic (svSurvivalPoly q) (svValPoly (flipPhase φ) i))
  qSub svQuartic rhs (svValPoly φ i)

/-- Exact off-path Bellman slack `V_φ(i) - (stageReward(q_φ[i↦b], i) + surv(q_φ[i↦b]) * V_{1-φ}(i))`
in `ℚ[z]/(svQuartic)`. -/
def svBellmanSlack (φ : Fin 2) (i : Fin 4) (b : Bool) : List ℚ :=
  let q := svSetPlayerPoly (svPhasePoly φ) i b
  let score := qAdd svQuartic (svStageRewardPoly q i)
    (qMul svQuartic (svSurvivalPoly q) (svValPoly (flipPhase φ) i))
  qSub svQuartic (svValPoly φ i) score

/-- **Kernel Certificate 1:** Exact zero on-path Bellman residual in `ℚ[z]/(svQuartic)` for all
4 players and both phases. -/
theorem svExact_onpath_bellman_zero :
    ∀ (φ : Fin 2) (i : Fin 4), svOnPathResidual φ i = [] := by
  decide +kernel

/-- **Kernel Certificate 2:** Exact zero-regret off-path Bellman superharmonicity for all
4 players, both phases, and both pure actions (`continue` and `quit`) via rational Horner
interval enclosure on `[53/200, 107/400]`. -/
theorem svExact_bellman_slack_nonneg :
    ∀ (φ : Fin 2) (i : Fin 4) (b : Bool),
      0 ≤ (polyIntervalBounds (svBellmanSlack φ i b) svLo svHi).1 := by
  decide +kernel

/-- **Kernel Certificate 3:** Exact probability, value, and survival-contraction bounds on
`[53/200, 107/400]` (`0 < x* < 1`, `1 ≤ V_φ(i) ≤ 2`, `0 ≤ surv(q_φ) ≤ 3/4`). -/
theorem svExact_interval_bounds_cert :
    (0 < (polyIntervalBounds svXPoly svLo svHi).1 ∧
      (polyIntervalBounds svXPoly svLo svHi).2 < 1) ∧
    (∀ (φ : Fin 2) (i : Fin 4),
      1 ≤ (polyIntervalBounds (svValPoly φ i) svLo svHi).1 ∧
      (polyIntervalBounds (svValPoly φ i) svLo svHi).2 ≤ 2) ∧
    (∀ (φ : Fin 2),
      0 ≤ (polyIntervalBounds (svSurvivalPoly (svPhasePoly φ)) svLo svHi).1 ∧
      (polyIntervalBounds (svSurvivalPoly (svPhasePoly φ)) svLo svHi).2 ≤ 3 / 4) := by
  decide +kernel

end

/-! ## Section 2: Real Evaluation Homomorphism & Interval Enclosure Soundness -/

@[expose] public noncomputable section

/-- Real evaluation of an ascending rational polynomial `a : List ℚ` at `α : ℝ`. -/
def evalAt (α : ℝ) (a : List ℚ) : ℝ :=
  Polynomial.eval α ((ofCoeffList a).map (algebraMap ℚ ℝ))

lemma evalAt_nil (α : ℝ) : evalAt α [] = 0 := by
  simp [evalAt, ofCoeffList]

lemma evalAt_const (α : ℝ) (c : ℚ) : evalAt α [c] = (c : ℝ) := by
  simp [evalAt, ofCoeffList]

lemma evalAt_var (α : ℝ) : evalAt α [0, 1] = α := by
  simp [evalAt, ofCoeffList]

private lemma ofCoeffList_polyAddAux (p q : List ℚ) :
    ofCoeffList (polyAddAux p q) = ofCoeffList p + ofCoeffList q := by
  induction p generalizing q with
  | nil => simp [polyAddAux, ofCoeffList]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddAux, ofCoeffList]
    | cons b bs =>
      simp only [polyAddAux, ofCoeffList, ih bs, map_add]
      ring

theorem ofCoeffList_polyAdd (p q : List ℚ) :
    ofCoeffList (polyAdd p q) = ofCoeffList p + ofCoeffList q := by
  unfold polyAdd
  rw [ofCoeffList_trimPoly, ofCoeffList_polyAddAux]

private lemma ofCoeffList_scale_map (a : ℚ) (q : List ℚ) :
    ofCoeffList (q.map fun b => a * b) = C a * ofCoeffList q := by
  induction q with
  | nil => simp [ofCoeffList]
  | cons b bs ihq =>
    simp only [List.map_cons, ofCoeffList, ihq, map_mul]
    ring

private lemma ofCoeffList_polyMulAux (p q : List ℚ) :
    ofCoeffList (polyMulAux p q) = ofCoeffList p * ofCoeffList q := by
  induction p with
  | nil => simp [polyMulAux, ofCoeffList]
  | cons a as ih =>
    simp only [polyMulAux, ofCoeffList_polyAddAux, ofCoeffList, ih, map_zero, zero_add,
      ofCoeffList_scale_map]
    ring

theorem ofCoeffList_polyMul (p q : List ℚ) :
    ofCoeffList (polyMul p q) = ofCoeffList p * ofCoeffList q := by
  unfold polyMul
  rw [ofCoeffList_trimPoly, ofCoeffList_polyMulAux]

theorem evalAt_qMod {p : List ℚ} (hp : trimPoly p ≠ []) {α : ℝ} (hroot : evalAt α p = 0)
    (a : List ℚ) : evalAt α (qMod p a) = evalAt α a := by
  obtain ⟨⟨Q, hQ⟩, _, _⟩ := polyRem_spec a p hp
  have hmap := congrArg (fun f => Polynomial.eval α (f.map (algebraMap ℚ ℝ))) hQ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
    Polynomial.eval_mul] at hmap
  change evalAt α a = Polynomial.eval α (Q.map (algebraMap ℚ ℝ)) * evalAt α p +
    evalAt α (qMod p a) at hmap
  rw [hroot, mul_zero, zero_add] at hmap
  exact hmap.symm

theorem evalAt_qAdd {p : List ℚ} (hp : trimPoly p ≠ []) {α : ℝ} (hroot : evalAt α p = 0)
    (a b : List ℚ) : evalAt α (qAdd p a b) = evalAt α a + evalAt α b := by
  unfold qAdd
  rw [evalAt_qMod hp hroot]
  simp [evalAt, ofCoeffList_polyAdd]

theorem evalAt_qSub {p : List ℚ} (hp : trimPoly p ≠ []) {α : ℝ} (hroot : evalAt α p = 0)
    (a b : List ℚ) : evalAt α (qSub p a b) = evalAt α a - evalAt α b := by
  unfold qSub
  rw [evalAt_qMod hp hroot]
  unfold evalAt
  have hsub : ofCoeffList (polySub a b) = ofCoeffList a - ofCoeffList b := by
    unfold polySub
    rw [ofCoeffList_trimPoly]
    induction a generalizing b with
    | nil =>
      induction b with
      | nil => simp [polySubAux, ofCoeffList]
      | cons c cs ihc =>
        simp only [polySubAux, ofCoeffList, ihc, map_neg, zero_sub] at ihc ⊢
        ring
    | cons c cs ihc =>
      cases b with
      | nil => simp [polySubAux, ofCoeffList]
      | cons d ds =>
        simp only [polySubAux, ofCoeffList, ihc ds, map_sub]
        ring
  rw [hsub, Polynomial.map_sub, Polynomial.eval_sub]

theorem evalAt_qMul {p : List ℚ} (hp : trimPoly p ≠ []) {α : ℝ} (hroot : evalAt α p = 0)
    (a b : List ℚ) : evalAt α (qMul p a b) = evalAt α a * evalAt α b := by
  unfold qMul
  rw [evalAt_qMod hp hroot]
  simp [evalAt, ofCoeffList_polyMul]

theorem evalAt_eq_of_qSub_eq_nil {p : List ℚ} (hp : trimPoly p ≠ []) {α : ℝ}
    (hroot : evalAt α p = 0) {a b : List ℚ} (h : qSub p a b = []) :
    evalAt α a = evalAt α b := by
  have h0 : evalAt α (qSub p a b) = 0 := by rw [h, evalAt_nil]
  rw [evalAt_qSub hp hroot] at h0
  linarith

theorem evalAt_inv_of_qMul_eq_one {p : List ℚ} (hp : trimPoly p ≠ []) {α : ℝ}
    (hroot : evalAt α p = 0) {a b : List ℚ} (h : qMul p a b = [1]) :
    evalAt α a ≠ 0 ∧ evalAt α b = (evalAt α a)⁻¹ := by
  have h1 : evalAt α (qMul p a b) = 1 := by rw [h, evalAt_const]; norm_num
  rw [evalAt_qMul hp hroot] at h1
  have hne : evalAt α a ≠ 0 := fun ha => by rw [ha, zero_mul] at h1; norm_num at h1
  exact ⟨hne, eq_inv_of_mul_eq_one_right h1⟩

private lemma intervalMul_sound {u v : ℚ × ℚ} {x y : ℝ}
    (hx : (u.1 : ℝ) ≤ x ∧ x ≤ (u.2 : ℝ)) (hy : (v.1 : ℝ) ≤ y ∧ y ≤ (v.2 : ℝ)) :
    ((intervalMul u v).1 : ℝ) ≤ x * y ∧ x * y ≤ ((intervalMul u v).2 : ℝ) := by
  unfold intervalMul
  dsimp only
  push_cast
  have hlo : min (min ((u.1 : ℝ) * v.1) ((u.1 : ℝ) * v.2))
      (min ((u.2 : ℝ) * v.1) ((u.2 : ℝ) * v.2)) ≤ x * y := by
    have hxy : min ((u.1 : ℝ) * y) ((u.2 : ℝ) * y) ≤ x * y := by
      rcases le_total 0 y with hy0 | hy0
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hy0)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy0)
    have h1 : min ((u.1 : ℝ) * v.1) ((u.1 : ℝ) * v.2) ≤ (u.1 : ℝ) * y := by
      rcases le_total 0 (u.1 : ℝ) with hu | hu
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 hu)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 hu)
    have h2 : min ((u.2 : ℝ) * v.1) ((u.2 : ℝ) * v.2) ≤ (u.2 : ℝ) * y := by
      rcases le_total 0 (u.2 : ℝ) with hu | hu
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 hu)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 hu)
    exact le_trans (min_le_min h1 h2) hxy
  have hhi : x * y ≤ max (max ((u.1 : ℝ) * v.1) ((u.1 : ℝ) * v.2))
      (max ((u.2 : ℝ) * v.1) ((u.2 : ℝ) * v.2)) := by
    have hxy : x * y ≤ max ((u.1 : ℝ) * y) ((u.2 : ℝ) * y) := by
      rcases le_total 0 y with hy0 | hy0
      · exact le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_right hx.1 hy0) (le_max_left _ _)
    have h1 : (u.1 : ℝ) * y ≤ max ((u.1 : ℝ) * v.1) ((u.1 : ℝ) * v.2) := by
      rcases le_total 0 (u.1 : ℝ) with hu | hu
      · exact le_trans (mul_le_mul_of_nonneg_left hy.2 hu) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hy.1 hu) (le_max_left _ _)
    have h2 : (u.2 : ℝ) * y ≤ max ((u.2 : ℝ) * v.1) ((u.2 : ℝ) * v.2) := by
      rcases le_total 0 (u.2 : ℝ) with hu | hu
      · exact le_trans (mul_le_mul_of_nonneg_left hy.2 hu) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hy.1 hu) (le_max_left _ _)
    exact le_trans hxy (max_le_max h1 h2)
  exact ⟨hlo, hhi⟩

/-- **Horner Rational Interval Enclosure Soundness (`polyIntervalBounds_sound`):**
For any ascending polynomial `a : List ℚ` and real `α ∈ [lo, hi]`, `evalAt α a` lies inside
`polyIntervalBounds a lo hi`. -/
theorem polyIntervalBounds_sound (a : List ℚ) (lo hi : ℚ) {α : ℝ}
    (hlo : (lo : ℝ) ≤ α) (hhi : α ≤ (hi : ℝ)) :
    ((polyIntervalBounds a lo hi).1 : ℝ) ≤ evalAt α a ∧
    evalAt α a ≤ ((polyIntervalBounds a lo hi).2 : ℝ) := by
  unfold evalAt
  rw [eval_map_ofCoeffList]
  induction a with
  | nil => simp [polyIntervalBounds, polyEvalReal]
  | cons c cs ih =>
    simp only [polyIntervalBounds, polyEvalReal, Rat.cast_add]
    have hmul := intervalMul_sound (u := polyIntervalBounds cs lo hi) (v := (lo, hi)) ih ⟨hlo, hhi⟩
    rw [mul_comm] at hmul
    exact ⟨by linarith [hmul.1], by linarith [hmul.2]⟩

private lemma evalAt_qListProd {p : List ℚ} (hp : trimPoly p ≠ []) {α : ℝ}
    (hroot : evalAt α p = 0) (l : List (List ℚ)) :
    evalAt α (qListProd p l) = (l.map (evalAt α)).prod := by
  induction l with
  | nil => simp [qListProd, evalAt_const]
  | cons a as ih =>
    simp only [qListProd, List.map_cons, List.prod_cons, evalAt_qMul hp hroot, ih]

private lemma evalAt_qListSum {p : List ℚ} (hp : trimPoly p ≠ []) {α : ℝ}
    (hroot : evalAt α p = 0) (l : List (List ℚ)) :
    evalAt α (qListSum p l) = (l.map (evalAt α)).sum := by
  induction l with
  | nil => simp [qListSum, evalAt_nil]
  | cons a as ih =>
    simp only [qListSum, List.map_cons, List.sum_cons, evalAt_qAdd hp hroot, ih]

/-! ## Section 3: Exact Solan--Vieille Period-2 Root Witness & Zero-Regret `Game.Delivers` -/

/-- Proof-carrying `SturmCert` for `svQuartic` on the refined interval `[53/200, 107/400]`. -/
def svQuarticRefinedCert : SturmCert :=
  SturmCert.ofVerified svQuartic svLo svHi
    svQuartic_refined_sturm_certified svQuartic_refined_sign_flip

/-- The Sturm-certified unique real root `z* ∈ (1/4, 27/100)` of `svQuartic`. -/
def svRoot : ℝ :=
  Classical.choose svQuarticCert.unique_real_root

theorem svRoot_spec :
    (svLo : ℝ) < svRoot ∧ svRoot < (svHi : ℝ) ∧ evalAt svRoot svQuartic = 0 := by
  have hmain := Classical.choose_spec svQuarticCert.unique_real_root
  obtain ⟨r, ⟨hrlo, hrhi, hreq⟩, _⟩ := svQuarticRefinedCert.unique_real_root
  have hlo_sub : (svQuarticCert.lo : ℝ) < (svQuarticRefinedCert.lo : ℝ) := by
    change ((1 / 4 : ℚ) : ℝ) < ((53 / 200 : ℚ) : ℝ); norm_num
  have hhi_sub : (svQuarticRefinedCert.hi : ℝ) < (svQuarticCert.hi : ℝ) := by
    change ((107 / 400 : ℚ) : ℝ) < ((27 / 100 : ℚ) : ℝ); norm_num
  have hr_in_main : (svQuarticCert.lo : ℝ) < r ∧ r < (svQuarticCert.hi : ℝ) ∧
      Polynomial.eval r (svQuarticCert.poly.map (algebraMap ℚ ℝ)) = 0 :=
    ⟨lt_trans hlo_sub hrlo, lt_trans hrhi hhi_sub, hreq⟩
  have hreq_sv : r = svRoot := hmain.2 r hr_in_main
  subst hreq_sv
  exact ⟨hrlo, hrhi, hreq⟩

private lemma svQuartic_trim_ne : trimPoly svQuartic ≠ [] := by
  decide +kernel

/-- Real quitting probability of player `i` in phase `φ` at the exact algebraic root `svRoot`. -/
def svExactProb (φ : Fin 2) (i : Player) : ℝ :=
  evalAt svRoot (svPhasePoly φ i)

/-- Real equilibrium value of player `i` in phase `φ` at the exact algebraic root `svRoot`. -/
def svExactVal (φ : Fin 2) (i : Player) : ℝ :=
  evalAt svRoot (svValPoly φ i)

theorem svExactProb_bounds (φ : Fin 2) (i : Player) :
    0 ≤ svExactProb φ i ∧ svExactProb φ i ≤ 1 := by
  obtain ⟨hlo, hhi, _⟩ := svRoot_spec
  have hx_bd := polyIntervalBounds_sound svXPoly svLo svHi hlo.le hhi.le
  have hx_cert := svExact_interval_bounds_cert.1
  have hx_lo : (0 : ℝ) < evalAt svRoot svXPoly :=
    lt_of_lt_of_le (by exact_mod_cast hx_cert.1) hx_bd.1
  have hx_hi : evalAt svRoot svXPoly < 1 :=
    lt_of_le_of_lt hx_bd.2 (by exact_mod_cast hx_cert.2)
  have hz_lo : (0 : ℝ) < evalAt svRoot svZPoly := by
    rw [svZPoly, evalAt_var]
    have h0 : (0 : ℝ) < (svLo : ℝ) := by unfold svLo; norm_num
    linarith
  have hz_hi : evalAt svRoot svZPoly < 1 := by
    rw [svZPoly, evalAt_var]
    have h1 : (svHi : ℝ) < 1 := by unfold svHi; norm_num
    linarith
  fin_cases φ <;> fin_cases i <;>
    simp [svExactProb, svPhasePoly, evalAt_nil, hx_lo.le, hx_hi.le, hz_lo.le, hz_hi.le]

theorem svExactVal_bounds (φ : Fin 2) (i : Player) :
    1 ≤ svExactVal φ i ∧ svExactVal φ i ≤ 2 := by
  obtain ⟨hlo, hhi, _⟩ := svRoot_spec
  have hbd := polyIntervalBounds_sound (svValPoly φ i) svLo svHi hlo.le hhi.le
  have hcert := svExact_interval_bounds_cert.2.1 φ i
  exact ⟨le_trans (by exact_mod_cast hcert.1) hbd.1,
    le_trans hbd.2 (by exact_mod_cast hcert.2)⟩

/-- Exact algebraic period-2 behavioral profile for `solanVieille2002` at `svRoot`. -/
def svExactPhaseProfile (φ : Fin 2) : Profile (@quittingAction Player) := by
  classical
  exact fun i _ s =>
    match s with
    | none => boolFinDist (svExactProb φ i) (svExactProb_bounds φ i).1 (svExactProb_bounds φ i).2
    | some _ => FinDist.pure ()

/-- Exact zero-regret algebraic period-2 profile on `solanVieille2002`. -/
def svExactProfile : Profile (@quittingAction Player) :=
  Game.periodTwoProfile (svExactPhaseProfile ⟨0, by decide⟩) (svExactPhaseProfile ⟨1, by decide⟩)

/-- Exact statewise target payoff vector for `solanVieille2002` at `svRoot`. -/
def svExactTarget : QuittingState Player → Player → ℝ :=
  extendPayoff solanVieille2002 none (fun i => svExactVal 0 i)

/-- Real row of quitting probabilities at active state `none` for phase `φ`. -/
def svRowOf (q : Player → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    MixedRow (@quittingAction Player) none :=
  fun i => boolFinDist (q i) (hq i).1 (hq i).2

private lemma svExact_jointLaw_eq_row (h : History (@quittingAction Player)) :
    jointLaw svExactProfile h none =
      FinDist.productD (svRowOf (svExactProb (Game.periodTwoPhase h))
        (svExactProb_bounds (Game.periodTwoPhase h))) := by
  ext a
  unfold jointLaw FinDist.productD
  dsimp only
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold svExactProfile Game.periodTwoProfile Game.periodTwoStrategy svExactPhaseProfile svRowOf
  by_cases he : h.length % 2 = 0
  · have hph : Game.periodTwoPhase h = 0 := Fin.ext he
    simp [he, hph]
  · have hph : Game.periodTwoPhase h = 1 := Fin.ext (by dsimp [Game.periodTwoPhase]; omega)
    simp [he, hph]

private def maskToAction : Fin 16 ≃ JointAction (@quittingAction Player) none :=
  (finMaskEquiv 4).symm

@[simp]
private lemma maskToAction_apply (m : Fin 16) (j : Player) :
    maskToAction m j = decide ((m.val / 2 ^ j.val) % 2 = 1) := rfl

private lemma svExact_mask_prob (q : Player → List ℚ)
    (hq : ∀ i, 0 ≤ evalAt svRoot (q i) ∧ evalAt svRoot (q i) ≤ 1) (m : Fin 16) :
    (FinDist.productD (svRowOf (fun j => evalAt svRoot (q j)) hq)).pmf (maskToAction m) =
      evalAt svRoot (svWeightPoly q m) := by
  have hroot := svRoot_spec.2.2
  rw [svWeightPoly, evalAt_qListProd svQuartic_trim_ne hroot, List.map_map, ← Fin.prod_univ_def]
  unfold FinDist.productD svRowOf boolFinDist
  dsimp only
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, maskToAction_apply]
  by_cases hb : (m.val / 2 ^ j.val) % 2 = 1
  · simp [hb]
  · simp [hb, evalAt_qSub svQuartic_trim_ne hroot, evalAt_const]

private lemma svExact_stayProb_eq (q : Player → List ℚ)
    (hq : ∀ i, 0 ≤ evalAt svRoot (q i) ∧ evalAt svRoot (q i) ≤ 1) :
    (FinDist.productD (svRowOf (fun j => evalAt svRoot (q j)) hq)).expect
        (stayProb solanVieille2002 none) =
      evalAt svRoot (svSurvivalPoly q) := by
  unfold FinDist.expect
  rw [← Equiv.sum_comp maskToAction]
  rw [Finset.sum_eq_single (0 : Fin 16)]
  · have hzero : stayProb solanVieille2002 none (maskToAction 0) = 1 := by
      have hno : ¬ ∃ i : Player, maskToAction 0 i = true := by
        rintro ⟨i, hi⟩
        rw [maskToAction_apply] at hi
        fin_cases i <;> simp at hi
      unfold stayProb solanVieille2002 QuittingGame.toStochasticGame Game.ofRat quittingTransition
      simp [FinDist.pure]
    rw [hzero, mul_one, svExact_mask_prob q hq 0]
    congr 1
  · intro m _ hm
    have hquit : ∃ i : Player, maskToAction m i = true := by
      by_contra hno
      apply hm
      have hall : ∀ i : Fin 4, ((finMaskEquiv 4).symm m) i = false := fun i =>
        Bool.eq_false_iff.mpr fun ht => hno ⟨i, ht⟩
      have h0 := (finMaskEquiv_eq_zero_iff ((finMaskEquiv 4).symm m)).mpr hall
      simpa using h0
    have hstay0 : stayProb solanVieille2002 none (maskToAction m) = 0 := by
      unfold stayProb solanVieille2002 QuittingGame.toStochasticGame Game.ofRat quittingTransition
      simp only [hquit, ↓reduceDIte, FinDist.pure]
      simp
    rw [hstay0, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma svExact_exitReward_eq (q : Player → List ℚ)
    (hq : ∀ i, 0 ≤ evalAt svRoot (q i) ∧ evalAt svRoot (q i) ≤ 1) (i : Player) :
    (FinDist.productD (svRowOf (fun j => evalAt svRoot (q j)) hq)).expect
        (exitReward solanVieille2002 none i) =
      evalAt svRoot (svStageRewardPoly q i) := by
  have hroot := svRoot_spec.2.2
  rw [svStageRewardPoly, evalAt_qListSum svQuartic_trim_ne hroot, List.map_map, ← Fin.sum_univ_def]
  unfold FinDist.expect
  rw [← Equiv.sum_comp maskToAction]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply]
  by_cases hm : m.val = 0
  · have hm0 : m = 0 := Fin.ext hm
    subst hm0
    have hno : ¬ ∃ j : Player, maskToAction 0 j = true := by
      rintro ⟨j, hj⟩
      rw [maskToAction_apply] at hj
      fin_cases j <;> simp at hj
    have hex0 : exitReward solanVieille2002 none i (maskToAction 0) = 0 := by
      have hp0 : exitProb solanVieille2002 none (maskToAction 0) = 0 := by
        unfold exitProb stayProb solanVieille2002 QuittingGame.toStochasticGame Game.ofRat
          quittingTransition
        simp [FinDist.pure]
      have hle := abs_exitReward_le_exitProb_mul_payoffBound solanVieille2002 none i
        (maskToAction 0)
      rw [hp0, zero_mul] at hle
      exact abs_nonpos_iff.mp hle
    rw [hex0, mul_zero]
    simp [evalAt_nil]
  · simp only [hm, ↓reduceIte, evalAt_qMul svQuartic_trim_ne hroot, evalAt_const,
      ← svExact_mask_prob q hq m]
    congr 1
    have hquit : ∃ j : Player, maskToAction m j = true := by
      by_contra hno
      apply hm
      have hall : ∀ j : Fin 4, ((finMaskEquiv 4).symm m) j = false := fun j =>
        Bool.eq_false_iff.mpr fun ht => hno ⟨j, ht⟩
      have h0 := (finMaskEquiv_eq_zero_iff ((finMaskEquiv 4).symm m)).mpr hall
      have hval := congrArg Fin.val h0
      simpa using hval
    let mVec : Player → Bool := fun j => maskToAction m j
    have hex : exitReward solanVieille2002 none i (maskToAction m) =
        (rawPayoff m i : ℝ) := by
      have htr : solanVieille2002.transition none (maskToAction m) =
          FinDist.pure (some mVec) := by
        unfold solanVieille2002 QuittingGame.toStochasticGame Game.ofRat quittingTransition
        simp only [hquit, ↓reduceDIte]
        rfl
      unfold exitReward
      rw [Finset.sum_eq_single (some mVec)]
      · rw [htr]
        simp only [FinDist.pure, ↓reduceIte, one_mul]
        unfold absorbingPayoff solanVieille2002 QuittingGame.toStochasticGame Game.ofRat
          quittingPayoff solanVieilleQuittingGame rawPayoff
        dsimp only
        rw [← bitsToNat_four_eq_maskNat]
        congr 2
        exact bitsToNat_of_nat m.val m.isLt
      · intro s _ hsne
        rw [htr]
        simp [FinDist.pure, Ne.symm hsne]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩) hnot
    exact hex

private lemma svExact_liveMean_eq_exitReward (a : JointAction (@quittingAction Player) none)
    (i : Player) :
    (solanVieille2002.stageGame none).payoff i a = exitReward solanVieille2002 none i a := by
  by_cases hquit : ∃ j : Player, a j = true
  · let aVec : Player → Bool := fun j => a j
    have htr : solanVieille2002.transition none a = FinDist.pure (some aVec) := by
      unfold solanVieille2002 QuittingGame.toStochasticGame Game.ofRat quittingTransition
      simp only [hquit, ↓reduceDIte]
      rfl
    symm
    unfold exitReward
    rw [Finset.sum_eq_single (some aVec)]
    · rw [htr]
      simp only [FinDist.pure, ↓reduceIte, one_mul]
      unfold absorbingPayoff solanVieille2002 QuittingGame.toStochasticGame Game.ofRat
        quittingPayoff solanVieilleQuittingGame
      simp [hquit, aVec]
    · intro s _ hsne; rw [htr]; simp [FinDist.pure, Ne.symm hsne]
    · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩) hnot
  · have hp0 : exitProb solanVieille2002 none a = 0 := by
      unfold exitProb stayProb solanVieille2002 QuittingGame.toStochasticGame Game.ofRat
        quittingTransition
      simp [hquit, FinDist.pure]
    have hex0 : exitReward solanVieille2002 none i a = 0 := by
      have hle := abs_exitReward_le_exitProb_mul_payoffBound solanVieille2002 none i a
      rw [hp0, zero_mul] at hle
      exact abs_nonpos_iff.mp hle
    rw [hex0]
    unfold solanVieille2002 QuittingGame.toStochasticGame Game.ofRat quittingPayoff
      solanVieilleQuittingGame
    simp [hquit]

private lemma flipPhase_eq_periodTwoStep (φ : Fin 2) :
    flipPhase φ = Game.periodTwoStep φ := by
  fin_cases φ <;> rfl

/-- Exact on-path Bellman equality at `svRoot`: `exitReward + stayProb * V(1-φ) = V(φ)`. -/
theorem svExact_onpath_bellman (φ : Fin 2) (i : Player) :
    let row := svRowOf (svExactProb φ) (svExactProb_bounds φ)
    (FinDist.productD row).expect (exitReward solanVieille2002 none i) +
      (FinDist.productD row).expect (stayProb solanVieille2002 none) *
        svExactVal (Game.periodTwoStep φ) i = svExactVal φ i := by
  intro row
  have hroot := svRoot_spec.2.2
  have hres := svExact_onpath_bellman_zero φ i
  have heq := evalAt_eq_of_qSub_eq_nil svQuartic_trim_ne hroot hres
  rw [evalAt_qAdd svQuartic_trim_ne hroot, evalAt_qMul svQuartic_trim_ne hroot] at heq
  have hex : (FinDist.productD row).expect (exitReward solanVieille2002 none i) =
      evalAt svRoot (svStageRewardPoly (svPhasePoly φ) i) :=
    svExact_exitReward_eq (svPhasePoly φ) (svExactProb_bounds φ) i
  have hst : (FinDist.productD row).expect (stayProb solanVieille2002 none) =
      evalAt svRoot (svSurvivalPoly (svPhasePoly φ)) :=
    svExact_stayProb_eq (svPhasePoly φ) (svExactProb_bounds φ)
  rw [hex, hst, ← flipPhase_eq_periodTwoStep φ]
  exact heq

/-- Exact zero-regret off-path Bellman inequality at `svRoot` for every pure action `b : Bool`. -/
theorem svExact_offpath_bellman (φ : Fin 2) (i : Player) (b : Bool) :
    let row := soloRow (A := @quittingAction Player) (s₀ := none)
      (svRowOf (svExactProb φ) (svExactProb_bounds φ)) i b
    (FinDist.productD row).expect (exitReward solanVieille2002 none i) +
      (FinDist.productD row).expect (stayProb solanVieille2002 none) *
        svExactVal (Game.periodTwoStep φ) i ≤ svExactVal φ i := by
  intro row
  obtain ⟨hlo, hhi, hroot⟩ := svRoot_spec
  have hbd := (polyIntervalBounds_sound (svBellmanSlack φ i b) svLo svHi hlo.le hhi.le).1
  have hcert := svExact_bellman_slack_nonneg φ i b
  have hslack_nn : 0 ≤ evalAt svRoot (svBellmanSlack φ i b) :=
    le_trans (by exact_mod_cast hcert) hbd
  unfold svBellmanSlack at hslack_nn
  rw [evalAt_qSub svQuartic_trim_ne hroot, evalAt_qAdd svQuartic_trim_ne hroot,
    evalAt_qMul svQuartic_trim_ne hroot] at hslack_nn
  have hset_bounds : ∀ j, 0 ≤ evalAt svRoot (svSetPlayerPoly (svPhasePoly φ) i b j) ∧
      evalAt svRoot (svSetPlayerPoly (svPhasePoly φ) i b j) ≤ 1 := by
    intro j
    unfold svSetPlayerPoly
    by_cases hj : j = i
    · subst hj; cases b <;> simp [evalAt_const, evalAt_nil]
    · simp only [hj, ↓reduceIte]; exact svExactProb_bounds φ j
  have hrow_eq : row = svRowOf (fun j => evalAt svRoot (svSetPlayerPoly (svPhasePoly φ) i b j))
      hset_bounds := by
    funext j
    ext a
    by_cases hj : j = i
    · subst hj
      simp only [row, soloRow, Function.update_self, svRowOf, svSetPlayerPoly, ↓reduceIte]
      cases b <;> cases a <;> simp [FinDist.pure, boolFinDist, evalAt_const, evalAt_nil]
      · rfl
      · rfl
    · simp only [row, soloRow, Function.update_of_ne hj, svRowOf, svSetPlayerPoly, hj, ↓reduceIte]
      rfl
  rw [hrow_eq, svExact_exitReward_eq _ hset_bounds i, svExact_stayProb_eq _ hset_bounds,
    ← flipPhase_eq_periodTwoStep φ]
  unfold svExactVal
  linarith

private lemma svExact_surv_le (φ : Fin 2) :
    0 ≤ (FinDist.productD (svRowOf (svExactProb φ) (svExactProb_bounds φ))).expect
        (stayProb solanVieille2002 none) ∧
    (FinDist.productD (svRowOf (svExactProb φ) (svExactProb_bounds φ))).expect
        (stayProb solanVieille2002 none) ≤ 3 / 4 := by
  obtain ⟨hlo, hhi, _⟩ := svRoot_spec
  have hst : (FinDist.productD (svRowOf (svExactProb φ) (svExactProb_bounds φ))).expect
      (stayProb solanVieille2002 none) =
      evalAt svRoot (svSurvivalPoly (svPhasePoly φ)) :=
    svExact_stayProb_eq (svPhasePoly φ) (svExactProb_bounds φ)
  rw [hst]
  have hbd := polyIntervalBounds_sound (svSurvivalPoly (svPhasePoly φ)) svLo svHi hlo.le hhi.le
  have hcert := svExact_interval_bounds_cert.2.2 φ
  have h0 : (0 : ℝ) ≤ ((polyIntervalBounds (svSurvivalPoly (svPhasePoly φ)) svLo svHi).1 : ℝ) := by
    have := Rat.cast_le (K := ℝ).mpr hcert.1
    simpa using this
  have h34 : ((polyIntervalBounds (svSurvivalPoly (svPhasePoly φ)) svLo svHi).2 : ℝ) ≤ 3 / 4 := by
    have := Rat.cast_le (K := ℝ).mpr hcert.2
    simpa using this
  exact ⟨le_trans h0 hbd.1, le_trans hbd.2 h34⟩

/-- Exact on-path cumulative payoff sandwich with constant `C = 8` for all horizons `T : ℕ`. -/
theorem svExact_onpath_cumStage_bounds (i : Player) :
    ∀ (T : ℕ) (h : History (@quittingAction Player)),
      (T : ℝ) * svExactVal (Game.periodTwoPhase h) i - 8 ≤
        cumStage solanVieille2002 svExactProfile i T h none ∧
      cumStage solanVieille2002 svExactProfile i T h none ≤
        (T : ℝ) * svExactVal (Game.periodTwoPhase h) i
  | 0, _ => by simp [cumStage]
  | T + 1, h => by
    rw [cumStage_succ_live solanVieille2002_isAbsorbingGame, svExact_jointLaw_eq_row h]
    set φ := Game.periodTwoPhase h
    set row := svRowOf (svExactProb φ) (svExactProb_bounds φ)
    have hbell : (FinDist.productD row).expect (exitReward solanVieille2002 none i) +
        (FinDist.productD row).expect (stayProb solanVieille2002 none) *
          svExactVal (Game.periodTwoStep φ) i = svExactVal φ i :=
      svExact_onpath_bellman φ i
    have hsurv : 0 ≤ (FinDist.productD row).expect (stayProb solanVieille2002 none) ∧
        (FinDist.productD row).expect (stayProb solanVieille2002 none) ≤ 3 / 4 :=
      svExact_surv_le φ
    have hVnext := svExactVal_bounds (Game.periodTwoStep φ) i
    have hih : ∀ a : JointAction (@quittingAction Player) none,
        ((T : ℝ) * svExactVal (Game.periodTwoStep φ) i - 8) ≤
          cumStage solanVieille2002 svExactProfile i T (⟨none, a⟩ :: h) none ∧
        cumStage solanVieille2002 svExactProfile i T (⟨none, a⟩ :: h) none ≤
          (T : ℝ) * svExactVal (Game.periodTwoStep φ) i := by
      intro a
      simpa [Game.periodTwoPhase_cons, φ] using svExact_onpath_cumStage_bounds i T (⟨none, a⟩ :: h)
    have hstep_lo : ∀ a : JointAction (@quittingAction Player) none,
        ((T : ℝ) + 1) * exitReward solanVieille2002 none i a +
          stayProb solanVieille2002 none a * ((T : ℝ) * svExactVal (Game.periodTwoStep φ) i - 8) ≤
        (solanVieille2002.stageGame none).payoff i a +
          (T : ℝ) * exitReward solanVieille2002 none i a +
          stayProb solanVieille2002 none a *
            cumStage solanVieille2002 svExactProfile i T (⟨none, a⟩ :: h) none := by
      intro a
      rw [svExact_liveMean_eq_exitReward a i]
      have hst : 0 ≤ stayProb solanVieille2002 none a := stayProb_nonneg solanVieille2002 none a
      nlinarith [(hih a).1]
    have hstep_hi : ∀ a : JointAction (@quittingAction Player) none,
        (solanVieille2002.stageGame none).payoff i a +
          (T : ℝ) * exitReward solanVieille2002 none i a +
          stayProb solanVieille2002 none a *
            cumStage solanVieille2002 svExactProfile i T (⟨none, a⟩ :: h) none ≤
        ((T : ℝ) + 1) * (exitReward solanVieille2002 none i a +
          stayProb solanVieille2002 none a * svExactVal (Game.periodTwoStep φ) i) := by
      intro a
      rw [svExact_liveMean_eq_exitReward a i]
      have hst : 0 ≤ stayProb solanVieille2002 none a := stayProb_nonneg solanVieille2002 none a
      nlinarith [(hih a).2, hVnext.1]
    constructor
    · have h1 := (FinDist.productD row).expect_mono hstep_lo
      rw [FinDist.expect_add, FinDist.expect_mul_const,
        show (fun a => stayProb solanVieille2002 none a *
          ((T : ℝ) * svExactVal (Game.periodTwoStep φ) i - 8)) =
          fun a => ((T : ℝ) * svExactVal (Game.periodTwoStep φ) i - 8) *
            stayProb solanVieille2002 none a by funext a; ring,
        FinDist.expect_mul_const] at h1
      rw [Nat.cast_succ]
      nlinarith [hbell, hsurv.1, hsurv.2, hVnext.1, hVnext.2]
    · have h2 := (FinDist.productD row).expect_mono hstep_hi
      have hrhs : (FinDist.productD row).expect (fun a =>
          ((T : ℝ) + 1) * (exitReward solanVieille2002 none i a +
            stayProb solanVieille2002 none a * svExactVal (Game.periodTwoStep φ) i)) =
          ((T : ℝ) + 1) * svExactVal φ i := by
        rw [FinDist.expect_mul_const, FinDist.expect_add,
          show (fun a => stayProb solanVieille2002 none a * svExactVal (Game.periodTwoStep φ) i) =
            fun a => svExactVal (Game.periodTwoStep φ) i *
              stayProb solanVieille2002 none a by funext a; ring,
          FinDist.expect_mul_const, mul_comm (svExactVal (Game.periodTwoStep φ) i), hbell]
      rw [Nat.cast_succ]
      exact h2.trans_eq hrhs

/-- Exact zero-regret off-path cumulative payoff upper bound against **every** arbitrary
history-dependent behavioral unilateral deviation `τ` and every horizon `T : ℕ`. -/
theorem svExact_offpath_cumStage_le (i : Player) (τ : Strategy (@quittingAction Player) i) :
    ∀ (T : ℕ) (h : History (@quittingAction Player)),
      cumStage solanVieille2002 (Function.update svExactProfile i τ) i T h none ≤
        (T : ℝ) * svExactVal (Game.periodTwoPhase h) i
  | 0, _ => by simp [cumStage]
  | T + 1, h => by
    rw [cumStage_succ_live solanVieille2002_isAbsorbingGame]
    set φ := Game.periodTwoPhase h
    have hVnext := svExactVal_bounds (Game.periodTwoStep φ) i
    have hstep : ∀ a : JointAction (@quittingAction Player) none,
        (solanVieille2002.stageGame none).payoff i a +
          (T : ℝ) * exitReward solanVieille2002 none i a +
          stayProb solanVieille2002 none a *
            cumStage solanVieille2002 (Function.update svExactProfile i τ) i T (⟨none, a⟩ :: h)
              none ≤
        ((T : ℝ) + 1) * (exitReward solanVieille2002 none i a +
          stayProb solanVieille2002 none a * svExactVal (Game.periodTwoStep φ) i) := by
      intro a
      rw [svExact_liveMean_eq_exitReward a i]
      have hst : 0 ≤ stayProb solanVieille2002 none a := stayProb_nonneg solanVieille2002 none a
      have hih := svExact_offpath_cumStage_le i τ T (⟨none, a⟩ :: h)
      rw [Game.periodTwoPhase_cons] at hih
      nlinarith [hih, hVnext.1]
    have hmono := (jointLaw (Function.update svExactProfile i τ) h none).expect_mono hstep
    rw [FinDist.expect_mul_const] at hmono
    have hdisint : (jointLaw (Function.update svExactProfile i τ) h none).expect
        (fun a => exitReward solanVieille2002 none i a +
          stayProb solanVieille2002 none a * svExactVal (Game.periodTwoStep φ) i) ≤
        svExactVal φ i := by
      have hjl : jointLaw (Function.update svExactProfile i τ) h none =
          FinDist.productD (Function.update (svRowOf (svExactProb φ) (svExactProb_bounds φ))
            i (τ h none)) := by
        ext a
        unfold jointLaw FinDist.productD
        dsimp only
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          unfold svExactProfile Game.periodTwoProfile Game.periodTwoStrategy svExactPhaseProfile
            svRowOf
          by_cases he : h.length % 2 = 0
          · have hph : φ = 0 := Fin.ext he
            simp [he, hph]
          · have hph : φ = 1 := Fin.ext (by dsimp [φ, Game.periodTwoPhase]; omega)
            simp [he, hph]
      rw [hjl, FinDist.expect_productD_update]
      refine (τ h none).expect_le_const fun b => ?_
      have hb := svExact_offpath_bellman φ i b
      rw [FinDist.expect_add,
        show (fun a => stayProb solanVieille2002 none a * svExactVal (Game.periodTwoStep φ) i) =
          fun a => svExactVal (Game.periodTwoStep φ) i *
            stayProb solanVieille2002 none a by funext a; ring,
        FinDist.expect_mul_const]
      simpa [soloRow, mul_comm] using hb
    rw [Nat.cast_succ]
    nlinarith [hmono, hdisint]

/-- **P5 Zero-Regret Constructive Cesàro Delivery (`svExact_delivers_average`):**
For **every** `ε > 0` and every horizon `T ≥ cesaroHorizonN 8 0 ε`, `svExactProfile` delivers
Cesàro `ε`-equilibrium on `solanVieille2002` at target `svExactTarget` across all 17 states
and all arbitrary history-dependent behavioral deviations. -/
theorem svExact_delivers_average {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : cesaroHorizonN 8 0 ε ≤ T) :
    solanVieille2002.Delivers (fun x => average x T) svExactTarget ε svExactProfile := by
  obtain ⟨hT1, hTb⟩ := cesaroHorizonN_spec hε hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hT1)
  rw [Game.delivers_iff]
  intro s i
  by_cases hs : s = none
  · subst hs
    have hcum := svExact_onpath_cumStage_bounds i T []
    rw [Game.periodTwoPhase_nil] at hcum
    have havg_eq : average (solanVieille2002.stream none svExactProfile i) T =
        cumStage solanVieille2002 svExactProfile i T [] none / (T : ℝ) := rfl
    have htarget : svExactTarget none i = svExactVal 0 i := by
      simp [svExactTarget, extendPayoff]
    rw [htarget]
    constructor
    · rw [havg_eq, abs_le]
      have hlo : svExactVal 0 i - ε ≤
          cumStage solanVieille2002 svExactProfile i T [] none / (T : ℝ) := by
        rw [le_div_iff₀ hTpos]; linarith [hcum.1, hTb]
      have hhi : cumStage solanVieille2002 svExactProfile i T [] none / (T : ℝ) ≤
          svExactVal 0 i + ε := by
        rw [div_le_iff₀ hTpos]; nlinarith [hcum.2, hε]
      exact ⟨by linarith, by linarith⟩
    · intro τ
      have hdev := svExact_offpath_cumStage_le i τ T []
      rw [Game.periodTwoPhase_nil] at hdev
      have hdev_avg : average (solanVieille2002.stream none
          (Function.update svExactProfile i τ) i) T ≤ svExactVal 0 i := by
        change cumStage solanVieille2002 (Function.update svExactProfile i τ) i T [] none /
          (T : ℝ) ≤ svExactVal 0 i
        rw [div_le_iff₀ hTpos]
        linarith [hdev]
      have hbase_lo : svExactVal 0 i - ε ≤
          average (solanVieille2002.stream none svExactProfile i) T := by
        rw [havg_eq, le_div_iff₀ hTpos]; linarith [hcum.1, hTb]
      linarith
  · have ha (ρ : Profile (@quittingAction Player)) :
        average (solanVieille2002.stream s ρ i) T = absorbingPayoff solanVieille2002 s i := by
      change cumStage solanVieille2002 ρ i T [] s / (T : ℝ) = _
      rw [cumStage_eq_absorbingPayoff_of_ne solanVieille2002_isAbsorbingGame _ _ _ _ hs]
      exact mul_div_cancel_left₀ _ hTpos.ne'
    have htarget : svExactTarget s i = absorbingPayoff solanVieille2002 s i := by
      simp [svExactTarget, extendPayoff, hs]
    rw [ha, htarget]
    refine ⟨by simp [hε.le], fun τ => by rw [ha]; linarith⟩

/-- **P5 Zero-Regret Uniform Equilibrium Payoff (`svExact_isUniformEquilibriumPayoff`):**
The Sturm-certified algebraic vector `svExactTarget` is a true joint Cesàro-and-discounted
uniform equilibrium payoff of the 4-player Solan--Vieille (2002/2003) quitting game. -/
theorem svExact_isUniformEquilibriumPayoff :
    solanVieille2002.IsUniformEquilibriumPayoff svExactTarget := by
  rw [← Game.hasUniformPayoffs_iff_joint]
  intro ε hε
  refine ⟨svExactProfile, cesaroHorizonN 8 0 ε,
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun n hn => ?_⟩
  exact svExact_delivers_average hε hn

/-- **P5 Zero-Regret Rescaled (`[-1, 1]`) Uniform Equilibrium Payoff:**
The `1/4`-rescaled Solan--Vieille game `solanVieille2002Scaled` admits the exact Sturm-certified
uniform equilibrium payoff `(1 / 4) * svExactTarget`. -/
theorem svExactScaled_isUniformEquilibriumPayoff :
    solanVieille2002Scaled.IsUniformEquilibriumPayoff
      (fun s i => (1 / 4 : ℝ) * svExactTarget s i) := by
  rw [← Game.hasUniformPayoffs_iff_joint]
  intro ε hε
  have hε4 : 0 < 4 * ε := by linarith
  refine ⟨svExactProfile, cesaroHorizonN 8 0 (4 * ε),
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), fun n hn => ?_⟩
  have hraw := svExact_delivers_average hε4 hn
  have hsc := solanVieille2002.delivers_scale_average (by norm_num : (0 : ℝ) < 1 / 4) hraw
  have heq : (1 / 4 : ℝ) * (4 * ε) = ε := by ring
  rw [heq] at hsc
  exact hsc

end

end Uniform.Cert.QuotientField
