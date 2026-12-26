/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.MultiController
public import Uniform.Frontier.Cardozo.OpenSetDegree

/-!
# Perturbed One-Stage Score Field & Euclidean Simplex Projection (Cardozo, Section 6)

Formalizes Section 6 of Marcos Cardozo (Dec 2026, `arXiv:2612.27766v1`):
1. Euclidean water-filling projection `simplexProj` onto `FinDist B` and product projection
   `rowProj` onto `MixedRow A s₀`, with variational optimality, Lipschitz continuity, exterior
   projection identity, and root equivalence for `u - Q(Q u + S(D, δ, Q u)) = 0` (Eq. (5)).
2. Failed-protection shortfall weights, squared error `errSq`, test score `testScore`, and
   continuous cutoff `chiCutoff` (`= 1` near `IsInMany` and `= 0` near `safeLabels`).
3. Canonical safe lines `validLines`, departure sums `lineDepart`, conditional menu splits,
   perturbed score field `perturbedScore`, and root identities (6) and (7).
-/

@[expose] public noncomputable section

open Finset Filter Uniform.MathEconLib991

namespace Uniform.Frontier.Cardozo

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## 1. Euclidean Water-Filling Simplex Projection -/

section SimplexProjection

variable {B : Type*} [Fintype B] [Nonempty B]

/-- Piecewise-linear water-filling total mass `∑ a, max (z a - τ) 0`. -/
def wfSum (z : B → ℝ) (τ : ℝ) : ℝ :=
  ∑ a : B, max (z a - τ) 0

lemma continuous_wfSum (z : B → ℝ) : Continuous (wfSum z) :=
  continuous_finsetSum _ fun _ _ => (continuous_const.sub continuous_id).max continuous_const

lemma wfSum_antitone (z : B → ℝ) : Antitone (wfSum z) := by
  intro τ₁ τ₂ hle
  exact Finset.sum_le_sum fun a _ => max_le_max_right 0 (sub_le_sub_left hle (z a))

/-- Existence of a water-filling threshold `τ` with `wfSum z τ = 1`. -/
lemma exists_wfThreshold (z : B → ℝ) : ∃ τ : ℝ, wfSum z τ = 1 := by
  let τ_lo : ℝ := Finset.univ.inf' Finset.univ_nonempty z - 1
  let τ_hi : ℝ := Finset.univ.sup' Finset.univ_nonempty z
  have hlo_le_hi : τ_lo ≤ τ_hi := by
    obtain ⟨a₀⟩ := ‹Nonempty B›
    have h1 : Finset.univ.inf' Finset.univ_nonempty z ≤ z a₀ :=
      Finset.inf'_le z (Finset.mem_univ a₀)
    have h2 : z a₀ ≤ Finset.univ.sup' Finset.univ_nonempty z :=
      Finset.le_sup' z (Finset.mem_univ a₀)
    dsimp only [τ_lo, τ_hi]
    linarith
  have hsum_hi : wfSum z τ_hi = 0 := by
    refine Finset.sum_eq_zero fun a _ => max_eq_right ?_
    have : z a ≤ τ_hi := Finset.le_sup' z (Finset.mem_univ a)
    linarith
  have hsum_lo : 1 ≤ wfSum z τ_lo := by
    obtain ⟨a_min, _, ha_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z
    have h1 : (1 : ℝ) ≤ max (z a_min - τ_lo) 0 := by
      dsimp only [τ_lo]
      rw [← ha_min]
      exact le_trans (by ring_nf; exact le_rfl) (le_max_left _ _)
    unfold wfSum
    exact h1.trans (Finset.single_le_sum
      (f := fun a => max (z a - τ_lo) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ a_min))
  have hmem : (1 : ℝ) ∈ Set.Icc (wfSum z τ_hi) (wfSum z τ_lo) := by
    rw [hsum_hi]
    exact ⟨zero_le_one, hsum_lo⟩
  obtain ⟨τ, _, hτ⟩ :=
    intermediate_value_Icc' hlo_le_hi (continuous_wfSum z).continuousOn hmem
  exact ⟨τ, hτ⟩

/-- Chosen water-filling threshold `τ(z)` satisfying `wfSum z (wfThreshold z) = 1`. -/
def wfThreshold (z : B → ℝ) : ℝ :=
  (exists_wfThreshold z).choose

lemma wfSum_wfThreshold (z : B → ℝ) : wfSum z (wfThreshold z) = 1 :=
  (exists_wfThreshold z).choose_spec

/-- Euclidean projection of `z : B → ℝ` onto the probability simplex `FinDist B`. -/
def simplexProj (z : B → ℝ) : FinDist B where
  pmf a := max (z a - wfThreshold z) 0
  nonneg _ := le_max_right _ _
  sum_one := wfSum_wfThreshold z

/-- Variational optimality inequality: `⟨z - simplexProj z, v - simplexProj z⟩ ≤ 0`
for every `v : FinDist B`. -/
theorem simplexProj_variational (z : B → ℝ) (v : FinDist B) :
    ∑ a : B, (z a - (simplexProj z).pmf a) * (v.pmf a - (simplexProj z).pmf a) ≤ 0 := by
  let τ := wfThreshold z
  let p := simplexProj z
  have hshift :
      ∑ a : B, (z a - p.pmf a) * (v.pmf a - p.pmf a) =
        ∑ a : B, ((z a - τ) - p.pmf a) * (v.pmf a - p.pmf a) +
          τ * ((∑ a : B, v.pmf a) - ∑ a : B, p.pmf a) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hshift, v.sum_one, p.sum_one, sub_self, mul_zero, add_zero]
  refine Finset.sum_nonpos fun a _ => ?_
  have hp_def : p.pmf a = max (z a - τ) 0 := rfl
  rcases le_or_gt (z a - τ) 0 with hle | hgt
  · have hp0 : p.pmf a = 0 := by rw [hp_def]; exact max_eq_right hle
    rw [hp0, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hle (v.nonneg a)
  · have hpeq : p.pmf a = z a - τ := by rw [hp_def]; exact max_eq_left hgt.le
    rw [hpeq, sub_self, zero_mul]

/-- Uniqueness of variational characterization on `FinDist B`. -/
theorem eq_simplexProj_of_variational (z : B → ℝ) (p : FinDist B)
    (hvar : ∀ v : FinDist B,
      ∑ a : B, (z a - p.pmf a) * (v.pmf a - p.pmf a) ≤ 0) :
    p = simplexProj z := by
  let q := simplexProj z
  have h1 := hvar q
  have h2 := simplexProj_variational z p
  have hsq_nonpos : ∑ a : B, (p.pmf a - q.pmf a) ^ 2 ≤ 0 := by
    have hid : ∑ a : B, (p.pmf a - q.pmf a) ^ 2 =
        (∑ a : B, (z a - p.pmf a) * (q.pmf a - p.pmf a)) +
          ∑ a : B, (z a - q.pmf a) * (p.pmf a - q.pmf a) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    dsimp only [q] at h1 hid
    linarith
  have hsq_eq0 : ∑ a : B, (p.pmf a - q.pmf a) ^ 2 = 0 :=
    le_antisymm hsq_nonpos (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp hsq_eq0
  ext a
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall0 a (Finset.mem_univ a)))

lemma simplexProj_pmf (p : FinDist B) : simplexProj p.pmf = p :=
  (eq_simplexProj_of_variational p.pmf p fun v => by simp).symm

/-- `L^2` nonexpansiveness of `simplexProj`. -/
theorem simplexProj_sq_dist_le (z₁ z₂ : B → ℝ) :
    ∑ a : B, ((simplexProj z₁).pmf a - (simplexProj z₂).pmf a) ^ 2 ≤
      ∑ a : B, (z₁ a - z₂ a) ^ 2 := by
  let p₁ := simplexProj z₁
  let p₂ := simplexProj z₂
  have h1 := simplexProj_variational z₁ p₂
  have h2 := simplexProj_variational z₂ p₁
  have hcross : ∑ a : B, (p₁.pmf a - p₂.pmf a) ^ 2 ≤
      ∑ a : B, (z₁ a - z₂ a) * (p₁.pmf a - p₂.pmf a) := by
    have hid : ∑ a : B, (z₁ a - z₂ a) * (p₁.pmf a - p₂.pmf a) -
        ∑ a : B, (p₁.pmf a - p₂.pmf a) ^ 2 =
        -(∑ a : B, (z₁ a - p₁.pmf a) * (p₂.pmf a - p₁.pmf a)) -
          ∑ a : B, (z₂ a - p₂.pmf a) * (p₁.pmf a - p₂.pmf a) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hdiff_nn : 0 ≤ ∑ a : B, ((z₁ a - z₂ a) - (p₁.pmf a - p₂.pmf a)) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hexpand : ∑ a : B, ((z₁ a - z₂ a) - (p₁.pmf a - p₂.pmf a)) ^ 2 =
      (∑ a : B, (z₁ a - z₂ a) ^ 2) -
        2 * (∑ a : B, (z₁ a - z₂ a) * (p₁.pmf a - p₂.pmf a)) +
        ∑ a : B, (p₁.pmf a - p₂.pmf a) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  linarith

lemma continuous_simplexProj_pmf (a : B) :
    Continuous fun z : B → ℝ => (simplexProj z).pmf a := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  let δ := ε / Real.sqrt ((Fintype.card B : ℝ) + 1)
  have hden_pos : 0 < Real.sqrt ((Fintype.card B : ℝ) + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  refine ⟨δ, div_pos hε hden_pos, fun z hz => ?_⟩
  rw [Real.dist_eq]
  have hcoord : ∀ b : B, |z b - z₀ b| ≤ δ := fun b => by
    have h1 := norm_le_pi_norm (z - z₀) b
    rw [Real.norm_eq_abs, Pi.sub_apply] at h1
    rw [dist_eq_norm] at hz
    exact h1.trans hz.le
  have hsq_a : ((simplexProj z).pmf a - (simplexProj z₀).pmf a) ^ 2 ≤
      ∑ b : B, ((simplexProj z).pmf b - (simplexProj z₀).pmf b) ^ 2 :=
    Finset.single_le_sum
      (f := fun b => ((simplexProj z).pmf b - (simplexProj z₀).pmf b) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hsum_le : ∑ b : B, (z b - z₀ b) ^ 2 ≤ (Fintype.card B : ℝ) * δ ^ 2 := by
    calc ∑ b : B, (z b - z₀ b) ^ 2
        ≤ ∑ _b : B, δ ^ 2 := Finset.sum_le_sum fun b _ => by
            rw [← sq_abs (z b - z₀ b)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord b) 2
      _ = (Fintype.card B : ℝ) * δ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlt_eps_sq : ((simplexProj z).pmf a - (simplexProj z₀).pmf a) ^ 2 < ε ^ 2 := by
    have h1 := hsq_a.trans ((simplexProj_sq_dist_le z z₀).trans hsum_le)
    have h2 : (Fintype.card B : ℝ) * δ ^ 2 < ((Fintype.card B : ℝ) + 1) * δ ^ 2 := by
      have hδ_pos : 0 < δ := div_pos hε hden_pos
      nlinarith [sq_pos_of_pos hδ_pos]
    have h3 : ((Fintype.card B : ℝ) + 1) * δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]
      rw [div_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
    linarith
  exact abs_lt_of_sq_lt_sq' hlt_eps_sq hε.le |>.2 |> fun h => by
    have hl := (abs_lt_of_sq_lt_sq' hlt_eps_sq hε.le).1
    exact abs_lt.mpr ⟨hl, h⟩

/-- Fixed-point optimality characterization: `simplexProj (p.pmf + s) = p` iff every
supported action maximizes `s`. -/
theorem simplexProj_add_eq_self_iff (p : FinDist B) (s : B → ℝ) :
    simplexProj (fun a => p.pmf a + s a) = p ↔
      ∀ a : B, 0 < p.pmf a → ∀ b : B, s b ≤ s a := by
  constructor
  · intro heq
    let τ := wfThreshold (fun a => p.pmf a + s a)
    have hp_wf : ∀ a : B, p.pmf a = max (p.pmf a + s a - τ) 0 := fun a => by
      have := congrArg (fun q => q.pmf a) heq
      exact this.symm
    intro a ha_pos b
    have hmax_a := hp_wf a
    have hpos_arg : 0 < p.pmf a + s a - τ := by
      by_contra! hnp
      rw [max_eq_right hnp] at hmax_a
      linarith
    rw [max_eq_left hpos_arg.le] at hmax_a
    have hsa : s a = τ := by linarith
    have hmax_b := hp_wf b
    have hle_b : p.pmf b + s b - τ ≤ p.pmf b := by
      calc p.pmf b + s b - τ ≤ max (p.pmf b + s b - τ) 0 := le_max_left _ _
        _ = p.pmf b := (hp_wf b).symm
    linarith
  · intro hmax
    symm
    refine eq_simplexProj_of_variational (fun a => p.pmf a + s a) p fun v => ?_
    obtain ⟨a₀, ha₀_pos⟩ : ∃ a₀ : B, 0 < p.pmf a₀ := by
      by_contra! hall
      have h := Finset.sum_nonpos (s := Finset.univ) fun b _ => hall b
      rw [p.sum_one] at h
      linarith
    let M := s a₀
    have hs_le : ∀ b : B, s b ≤ M := hmax a₀ ha₀_pos
    have hs_eq : ∀ b : B, 0 < p.pmf b → s b = M := fun b hb =>
      le_antisymm (hs_le b) (hmax b hb a₀)
    have hp_exp : ∑ b : B, s b * p.pmf b = M := by
      calc ∑ b : B, s b * p.pmf b
          = ∑ b : B, M * p.pmf b := Finset.sum_congr rfl fun b _ => by
              rcases (p.nonneg b).eq_or_lt with hb0 | hbp
              · rw [← hb0, mul_zero, mul_zero]
              · rw [hs_eq b hbp]
        _ = M * ∑ b : B, p.pmf b := (Finset.mul_sum _ _ _).symm
        _ = M := by rw [p.sum_one, mul_one]
    have hv_exp : ∑ b : B, s b * v.pmf b ≤ M := by
      calc ∑ b : B, s b * v.pmf b
          ≤ ∑ b : B, M * v.pmf b := Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right (hs_le b) (v.nonneg b)
        _ = M * ∑ b : B, v.pmf b := (Finset.mul_sum _ _ _).symm
        _ = M := by rw [v.sum_one, mul_one]
    have hsimp : ∑ b : B, (p.pmf b + s b - p.pmf b) * (v.pmf b - p.pmf b) =
        (∑ b : B, s b * v.pmf b) - ∑ b : B, s b * p.pmf b := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsimp, hp_exp]
    linarith

/-- Exterior projection identity (Cardozo §7.3): subtracting a nonnegative penalty on zero-mass
coordinates leaves `simplexProj` at `p`. -/
theorem simplexProj_sub_exterior (p : FinDist B) (pen : B → ℝ)
    (hpen_nn : ∀ a, 0 ≤ pen a) (hpen_supp : ∀ a, 0 < p.pmf a → pen a = 0) :
    simplexProj (fun a => p.pmf a - pen a) = p := by
  symm
  refine eq_simplexProj_of_variational (fun a => p.pmf a - pen a) p fun v => ?_
  refine Finset.sum_nonpos fun a _ => ?_
  rw [show p.pmf a - pen a - p.pmf a = -pen a by ring]
  rcases (p.nonneg a).eq_or_lt with ha0 | hap
  · rw [← ha0, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpen_nn a)) (v.nonneg a)
  · rw [hpen_supp a hap, neg_zero, zero_mul]

end SimplexProjection

/-! ## 2. Ambient Product Space & Equation (5) Root Equivalence -/

section AmbientSpace

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Ambient coordinate index `Σ i : I, A s₀ i`. -/
abbrev AmbIdx (A : S → I → Type) (s₀ : S) := Σ i : I, A s₀ i

/-- Ambient real vector `(Σ i : I, A s₀ i) → ℝ`. -/
abbrev AmbVec (A : S → I → Type) (s₀ : S) := AmbIdx A s₀ → ℝ

/-- Embed a `MixedRow` into `AmbVec`. -/
def rowToAmb {s₀ : S} (y : MixedRow A s₀) : AmbVec A s₀ :=
  fun p => (y p.1).pmf p.2

/-- Coordinatewise Euclidean projection `Q : AmbVec A s₀ → MixedRow A s₀`. -/
def rowProj {s₀ : S} (u : AmbVec A s₀) : MixedRow A s₀ :=
  fun i => simplexProj (fun a => u ⟨i, a⟩)

lemma rowToAmb_injective {s₀ : S} : Function.Injective (rowToAmb (A := A) (s₀ := s₀)) := by
  intro y₁ y₂ heq
  funext i
  ext a
  exact congrFun heq ⟨i, a⟩

lemma rowProj_rowToAmb {s₀ : S} (y : MixedRow A s₀) :
    rowProj (rowToAmb y) = y := by
  funext i
  exact simplexProj_pmf (y i)

lemma rowToAmb_mem_Icc {s₀ : S} (y : MixedRow A s₀) (p : AmbIdx A s₀) :
    rowToAmb y p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(y p.1).nonneg p.2,
   (Finset.single_le_sum (fun b _ => (y p.1).nonneg b) (Finset.mem_univ p.2)).trans
     (y p.1).sum_one.le⟩

lemma continuous_rowProj_pmf {s₀ : S} (i : I) (a : A s₀ i) :
    Continuous fun u : AmbVec A s₀ => (rowProj u i).pmf a :=
  (continuous_simplexProj_pmf a).comp
    (continuous_pi fun b => continuous_apply (⟨i, b⟩ : AmbIdx A s₀))

lemma continuous_rowToAmb_rowProj {s₀ : S} :
    Continuous fun u : AmbVec A s₀ => rowToAmb (rowProj u) :=
  continuous_pi fun p => continuous_rowProj_pmf p.1 p.2

/-- A `MixedRow` `y` is a root for score array `sc : I → ∀ i, ...` if every player's supported
actions maximize `sc i`. -/
def IsScoreRoot {s₀ : S} (sc : ∀ i : I, A s₀ i → ℝ) (y : MixedRow A s₀) : Prop :=
  ∀ (i : I) (a : A s₀ i), 0 < (y i).pmf a → ∀ b : A s₀ i, sc i b ≤ sc i a

lemma isScoreRoot_max_eq_expect {s₀ : S} {sc : ∀ i : I, A s₀ i → ℝ} {y : MixedRow A s₀}
    (hroot : IsScoreRoot sc y) (i : I) :
    Finset.univ.sup' Finset.univ_nonempty (sc i) = (y i).expect (sc i) ∧
    (∀ a : A s₀ i, 0 < (y i).pmf a →
      sc i a = Finset.univ.sup' Finset.univ_nonempty (sc i)) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (sc i)
  have hsupp_eq : ∀ a : A s₀ i, 0 < (y i).pmf a → sc i a = M := fun a ha =>
    le_antisymm (Finset.le_sup' (sc i) (Finset.mem_univ a))
      (Finset.sup'_le _ _ fun b _ => hroot i a ha b)
  refine ⟨?_, hsupp_eq⟩
  unfold FinDist.expect
  calc M = (∑ a : A s₀ i, (y i).pmf a) * M := by rw [(y i).sum_one, one_mul]
    _ = ∑ a : A s₀ i, (y i).pmf a * M := Finset.sum_mul _ _ _
    _ = ∑ a : A s₀ i, (y i).pmf a * sc i a := Finset.sum_congr rfl fun a _ => by
        rcases ((y i).nonneg a).eq_or_lt with ha0 | hap
        · rw [← ha0, zero_mul, zero_mul]
        · rw [hsupp_eq a hap]

/-- **Cardozo Section 6, Equation (5) Root Equivalence:**
`u - rowToAmb (fun i => simplexProj ((rowProj u i).pmf + F (rowProj u) i)) = 0` iff
`u = rowToAmb y` for a root `y` of `F y`. -/
theorem ambEq_zero_iff_isScoreRoot {s₀ : S}
    (F : MixedRow A s₀ → ∀ i : I, A s₀ i → ℝ) (u : AmbVec A s₀) :
    u - rowToAmb (fun i =>
      simplexProj (fun a => (rowProj u i).pmf a + F (rowProj u) i a)) = 0 ↔
    ∃ y : MixedRow A s₀, u = rowToAmb y ∧ IsScoreRoot (F y) y := by
  constructor
  · intro h0
    have hu : u = rowToAmb (fun i =>
        simplexProj (fun a => (rowProj u i).pmf a + F (rowProj u) i a)) :=
      sub_eq_zero.mp h0
    let y := rowProj u
    have hy_eq : rowProj u = fun i =>
        simplexProj (fun a => (y i).pmf a + F y i a) := by
      conv_lhs => rw [hu, rowProj_rowToAmb]
    have hu_y : u = rowToAmb y := by
      rw [hu]; congr 1; exact hy_eq.symm
    refine ⟨y, hu_y, fun i => ?_⟩
    have hi : simplexProj (fun a => (y i).pmf a + F y i a) = y i :=
      (congrFun hy_eq i).symm
    exact (simplexProj_add_eq_self_iff (y i) (F y i)).mp hi
  · rintro ⟨y, rfl, hroot⟩
    rw [rowProj_rowToAmb]
    have heq : (fun i => simplexProj (fun a => (y i).pmf a + F y i a)) = y :=
      funext fun i => (simplexProj_add_eq_self_iff (y i) (F y i)).mpr (hroot i)
    rw [heq, sub_self]

end AmbientSpace

/-! ## 3. Protection Test Weights, Cutoff `χ`, Line Corrections, & Perturbed Scores -/

section PerturbedScoreField

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Live test value `f_g(a) = E_{a, y_{-i}}[g_i] - (ℓ_i - h / 4)`. -/
def liveTestVal (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) (a : A s₀ i) : ℝ :=
  soloLiveMean G s₀ y i a - (ℓ i - h / 4)

/-- Mean live test value `E_y[g_i] - (ℓ_i - h / 4)`. -/
def liveTestMean (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) : ℝ :=
  liveMean G s₀ y i - (ℓ i - h / 4)

/-- Live test shortfall weight `w_g = max (-liveTestMean) 0`. -/
def liveTestWeight (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) : ℝ :=
  max (-liveTestMean G s₀ ℓ h y i) 0

/-- Single-switch test value `f_{jc}(a) = E_{a, c, y_{-\{i,j\}}}[p(r_i - (ℓ_i - h / 4))]`. -/
def swTestVal (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i j : I) (c : A s₀ j) (a : A s₀ i) : ℝ :=
  (FinDist.productD (soloRow (soloRow y i a) j c)).expect
    (fun b => exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4))

/-- Mean single-switch test value `E_{c, y_{-j}}[p(r_i - (ℓ_i - h / 4))]`. -/
def swTestMean (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i j : I) (c : A s₀ j) : ℝ :=
  (FinDist.productD (soloRow y j c)).expect
    (fun b => exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4))

/-- Single-switch test shortfall weight (`0` when `j = i`). -/
def swTestWeight (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i j : I) (c : A s₀ j) : ℝ :=
  if j = i then 0 else max (-swTestMean G s₀ ℓ h y i j c) 0

/-- Sum of squared protection test shortfalls `e_i^2`. -/
def errSq (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) : ℝ :=
  liveTestWeight G s₀ ℓ h y i ^ 2 +
    ∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c ^ 2

/-- Weighted protection test score `J_i(a) = ∑_r w_r f_r(a)`. -/
def testScore (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) (a : A s₀ i) : ℝ :=
  liveTestWeight G s₀ ℓ h y i * liveTestVal G s₀ ℓ h y i a +
    ∑ j : I, ∑ c : A s₀ j,
      swTestWeight G s₀ ℓ h y i j c * swTestVal G s₀ ℓ h y i j c a

lemma errSq_nonneg (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) :
    0 ≤ errSq G s₀ ℓ h y i :=
  add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma expect_liveTestVal (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) :
    (y i).expect (liveTestVal G s₀ ℓ h y i) = liveTestMean G s₀ ℓ h y i := by
  unfold liveTestVal liveTestMean
  rw [finDist_expect_sub, expect_soloLiveMean_eq_liveMean, FinDist.expect_const]

lemma expect_swTestVal (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) {i j : I} (hji : j ≠ i) (c : A s₀ j) :
    (y i).expect (swTestVal G s₀ ℓ h y i j c) = swTestMean G s₀ ℓ h y i j c := by
  classical
  let f : JointAction A s₀ → ℝ :=
    fun b => exitReward G s₀ i b - exitProb G s₀ b * (ℓ i - h / 4)
  have hcomm : ∀ a : A s₀ i,
      soloRow (soloRow y i a) j c = Function.update (soloRow y j c) i (FinDist.pure a) := by
    intro a
    unfold soloRow
    exact Function.update_comm hji.symm _ _ _
  have h1 := FinDist.expect_productD_update (soloRow y j c) i (y i) f
  have hupd : Function.update (soloRow y j c) i (y i) = soloRow y j c := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [soloRow, Function.update_of_ne hji.symm]
    · simp [Function.update_of_ne hki]
  rw [hupd] at h1
  unfold swTestVal swTestMean
  rw [h1]
  exact FinDist.expect_congr _ fun a => by rw [hcomm a]

/-- Key quadratic shortfall identity: `⟨y_i, J_i⟩ = -e_i^2`. -/
theorem expect_testScore_eq_neg_errSq (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) :
    (y i).expect (testScore G s₀ ℓ h y i) = -errSq G s₀ ℓ h y i := by
  unfold testScore errSq
  rw [FinDist.expect_add, FinDist.expect_mul_const, expect_liveTestVal]
  rw [finDist_expect_sum]
  have hlive : liveTestWeight G s₀ ℓ h y i * liveTestMean G s₀ ℓ h y i =
      -(liveTestWeight G s₀ ℓ h y i ^ 2) := by
    unfold liveTestWeight
    rcases le_or_gt (-liveTestMean G s₀ ℓ h y i) 0 with hle | hgt
    · rw [max_eq_right hle]; ring
    · rw [max_eq_left hgt.le]; ring
  have hsw : ∑ j : I, (y i).expect (fun a => ∑ c : A s₀ j,
        swTestWeight G s₀ ℓ h y i j c * swTestVal G s₀ ℓ h y i j c a) =
      -∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finDist_expect_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hji : j = i
    · subst hji
      simp [swTestWeight, FinDist.expect_const]
    · rw [FinDist.expect_mul_const, expect_swTestVal G s₀ ℓ h y hji c]
      unfold swTestWeight
      simp only [hji, ↓reduceIte]
      rcases le_or_gt (-swTestMean G s₀ ℓ h y i j c) 0 with hle | hgt
      · rw [max_eq_right hle]; ring
      · rw [max_eq_left hgt.le]; ring
  rw [hlive, hsw]
  ring

/-- `errSq = 0` iff `y` passes all protection tests for player `i` at `ℓ - h / 4`. -/
theorem errSq_eq_zero_iff_protectsPlayer (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) :
    errSq G s₀ ℓ h y i = 0 ↔ ProtectsPlayer G s₀ y (fun k => ℓ k - h / 4) i := by
  unfold errSq ProtectsPlayer
  constructor
  · intro h0
    have hl0 : liveTestWeight G s₀ ℓ h y i ^ 2 = 0 :=
      le_antisymm (by
        have := Finset.sum_nonneg (s := Finset.univ) fun j _ =>
          Finset.sum_nonneg (s := Finset.univ) fun c _ =>
            sq_nonneg (swTestWeight G s₀ ℓ h y i j c)
        linarith) (sq_nonneg _)
    have hsw0 : ∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c ^ 2 = 0 := by linarith
    have hw_l : liveTestWeight G s₀ ℓ h y i = 0 := sq_eq_zero_iff.mp hl0
    have hl_ge : ℓ i - h / 4 ≤ liveMean G s₀ y i := by
      have : -liveTestMean G s₀ ℓ h y i ≤ 0 :=
        (le_max_left _ 0).trans hw_l.le
      unfold liveTestMean at this
      linarith
    refine ⟨hl_ge, fun j hji c => ?_⟩
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      Finset.sum_nonneg fun d _ => sq_nonneg (swTestWeight G s₀ ℓ h y i k d)).mp
      hsw0 j (Finset.mem_univ j)
    have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ =>
      sq_nonneg (swTestWeight G s₀ ℓ h y i j d)).mp hj0 c (Finset.mem_univ c)
    have hwc : swTestWeight G s₀ ℓ h y i j c = 0 := sq_eq_zero_iff.mp hc0
    unfold swTestWeight at hwc
    simp only [hji, ↓reduceIte] at hwc
    have : -swTestMean G s₀ ℓ h y i j c ≤ 0 := (le_max_left _ 0).trans hwc.le
    unfold swTestMean at this
    linarith
  · rintro ⟨hl_ge, hsw_ge⟩
    have hwl : liveTestWeight G s₀ ℓ h y i = 0 := by
      unfold liveTestWeight liveTestMean
      exact max_eq_right (by linarith)
    have hwsw : ∀ j c, swTestWeight G s₀ ℓ h y i j c = 0 := fun j c => by
      unfold swTestWeight swTestMean
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte]
        exact max_eq_right (by linarith [hsw_ge j hji c])
    simp [hwl, hwsw]

/-- Weight sum `w_g + ∑_{j, c} w_{jc}` is bounded by `N_tests * √(errSq)` where
`N_tests = 1 + ∑ j, card (A s₀ j)`. -/
lemma sum_testWeights_le_mul_sqrt_errSq (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (y : MixedRow A s₀) (i : I) :
    liveTestWeight G s₀ ℓ h y i +
      (∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c) ≤
      (1 + ∑ j : I, (Fintype.card (A s₀ j) : ℝ)) *
        Real.sqrt (errSq G s₀ ℓ h y i) := by
  let S_e := Real.sqrt (errSq G s₀ ℓ h y i)
  have hwl : liveTestWeight G s₀ ℓ h y i ≤ S_e := by
    have hnn : 0 ≤ liveTestWeight G s₀ ℓ h y i := le_max_right _ _
    rw [← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt ?_
    unfold errSq
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ =>
      Finset.sum_nonneg (s := Finset.univ) fun c _ =>
        sq_nonneg (swTestWeight G s₀ ℓ h y i j c)]
  have hwsw : ∀ j c, swTestWeight G s₀ ℓ h y i j c ≤ S_e := fun j c => by
    have hnn : 0 ≤ swTestWeight G s₀ ℓ h y i j c := by
      unfold swTestWeight; split_ifs <;> [exact le_rfl; exact le_max_right _ _]
    rw [← Real.sqrt_sq hnn]
    refine Real.sqrt_le_sqrt ?_
    unfold errSq
    have h1 : swTestWeight G s₀ ℓ h y i j c ^ 2 ≤
        ∑ c' : A s₀ j, swTestWeight G s₀ ℓ h y i j c' ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    have h2 : (∑ c' : A s₀ j, swTestWeight G s₀ ℓ h y i j c' ^ 2) ≤
        ∑ j' : I, ∑ c' : A s₀ j', swTestWeight G s₀ ℓ h y i j' c' ^ 2 :=
      Finset.single_le_sum
        (f := fun j' => ∑ c' : A s₀ j', swTestWeight G s₀ ℓ h y i j' c' ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    linarith [sq_nonneg (liveTestWeight G s₀ ℓ h y i)]
  have hsum_sw : (∑ j : I, ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c) ≤
      (∑ j : I, (Fintype.card (A s₀ j) : ℝ)) * S_e := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ c : A s₀ j, swTestWeight G s₀ ℓ h y i j c
        ≤ ∑ _c : A s₀ j, S_e := Finset.sum_le_sum fun c _ => hwsw j c
      _ = (Fintype.card (A s₀ j) : ℝ) * S_e := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-! ### Continuous Cutoff `chiCutoff` Separating `IsInMany` from `safeLabels` -/

/-- Witness tuple `(i₁, i₂, a₁, b₁, a₂, b₂)` for `IsInMany`. -/
abbrev ManyTuple (A : S → I → Type) (s₀ : S) :=
  Σ (i₁ : I) (i₂ : I), A s₀ i₁ × A s₀ i₁ × A s₀ i₂ × A s₀ i₂

/-- Finite set of valid `IsInMany` witness tuples (`i₁ ≠ i₂`, `a₁ ≠ b₁`, `a₂ ≠ b₂`). -/
def validManyTuples (s₀ : S) : Finset (ManyTuple A s₀) := by
  classical
  exact Finset.univ.filter fun t =>
    t.1 ≠ t.2.1 ∧ t.2.2.1 ≠ t.2.2.2.1 ∧ t.2.2.2.2.1 ≠ t.2.2.2.2.2

/-- Nonnegative multilinear hazard sum for a witness tuple `t`. -/
def tupleHazardSum (G : Game A) (s₀ : S) (y : MixedRow A s₀) (t : ManyTuple A s₀) : ℝ :=
  hazard G s₀ y +
    soloHazard G s₀ y t.1 t.2.2.1 + soloHazard G s₀ y t.1 t.2.2.2.1 +
    soloHazard G s₀ y t.2.1 t.2.2.2.2.1 + soloHazard G s₀ y t.2.1 t.2.2.2.2.2

/-- Continuous nonnegative penalty vanishing precisely on `{y | IsInMany G s₀ y}`. -/
def manyPenalty (G : Game A) (s₀ : S) (y : MixedRow A s₀) : ℝ :=
  if hne : (validManyTuples (A := A) s₀).Nonempty then
    (validManyTuples (A := A) s₀).inf' hne (tupleHazardSum G s₀ y)
  else 1

lemma manyPenalty_nonneg (G : Game A) (s₀ : S) (y : MixedRow A s₀) :
    0 ≤ manyPenalty G s₀ y := by
  unfold manyPenalty
  split_ifs with hne
  · obtain ⟨t, _, heq⟩ := Finset.exists_mem_eq_inf' hne (tupleHazardSum G s₀ y)
    rw [heq]
    unfold tupleHazardSum
    linarith [hazard_nonneg G s₀ y,
      soloHazard_nonneg G s₀ y t.1 t.2.2.1,
      soloHazard_nonneg G s₀ y t.1 t.2.2.2.1,
      soloHazard_nonneg G s₀ y t.2.1 t.2.2.2.2.1,
      soloHazard_nonneg G s₀ y t.2.1 t.2.2.2.2.2]
  · exact zero_le_one

lemma manyPenalty_eq_zero_iff (G : Game A) (s₀ : S) (y : MixedRow A s₀) :
    manyPenalty G s₀ y = 0 ↔ IsInMany G s₀ y := by
  classical
  constructor
  · intro h0
    unfold manyPenalty at h0
    split_ifs at h0 with hne
    · obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' hne (tupleHazardSum G s₀ y)
      rw [heq] at h0
      obtain ⟨hi_ne, ha1_ne, ha2_ne⟩ := (Finset.mem_filter.mp ht).2
      unfold tupleHazardSum at h0
      have hh0 := hazard_nonneg G s₀ y
      have h1 := soloHazard_nonneg G s₀ y t.1 t.2.2.1
      have h2 := soloHazard_nonneg G s₀ y t.1 t.2.2.2.1
      have h3 := soloHazard_nonneg G s₀ y t.2.1 t.2.2.2.2.1
      have h4 := soloHazard_nonneg G s₀ y t.2.1 t.2.2.2.2.2
      exact ⟨show hazard G s₀ y = 0 by linarith, t.1, t.2.1, hi_ne,
        ⟨t.2.2.1, t.2.2.2.1, ha1_ne, by linarith, by linarith⟩,
        ⟨t.2.2.2.2.1, t.2.2.2.2.2, ha2_ne, by linarith, by linarith⟩⟩
    · norm_num at h0
  · rintro ⟨hy_safe, i₁, i₂, hi_ne, ⟨a₁, b₁, ha1_ne, hs1, hs2⟩, ⟨a₂, b₂, ha2_ne, hs3, hs4⟩⟩
    let t : ManyTuple A s₀ := ⟨i₁, i₂, a₁, b₁, a₂, b₂⟩
    have ht : t ∈ validManyTuples (A := A) s₀ := by
      unfold validManyTuples
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hi_ne, ha1_ne, ha2_ne⟩
    have hne : (validManyTuples (A := A) s₀).Nonempty := ⟨t, ht⟩
    apply le_antisymm _ (manyPenalty_nonneg G s₀ y)
    unfold manyPenalty
    simp only [hne, ↓reduceDIte]
    refine (Finset.inf'_le _ ht).trans ?_
    unfold tupleHazardSum
    unfold IsSafeProduct at hy_safe
    dsimp only [t]
    linarith

lemma not_isInMany_of_mem_safeLabels (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    {x : MixedRow A s₀} (hx : x ∈ safeLabels G s₀ ℓ) :
    ¬ IsInMany G s₀ x := by
  classical
  unfold safeLabels at hx
  obtain ⟨⟨b, o⟩, hb, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨_, hc⟩ := (Finset.mem_filter.mp hb).2
  rintro ⟨_, i₁, i₂, hi_ne, hc1, hc2⟩
  have h1 : o = some i₁ := (hc i₁).mp hc1
  have h2 : o = some i₂ := (hc i₂).mp hc2
  exact hi_ne (Option.some.inj (h1.symm.trans h2))

/-- Strictly positive separation scale `η_chi > 0` between `IsInMany` and `safeLabels`. -/
def chiScale (G : Game A) (s₀ : S) (ℓ : I → ℝ) : ℝ :=
  if hne : (safeLabels G s₀ ℓ).Nonempty then
    ((safeLabels G s₀ ℓ).inf' hne (manyPenalty G s₀)) / 3
  else 1 / 3

lemma chiScale_pos (G : Game A) (s₀ : S) (ℓ : I → ℝ) :
    0 < chiScale G s₀ ℓ := by
  unfold chiScale
  split_ifs with hne
  · refine div_pos ((Finset.lt_inf'_iff _).mpr fun x hx => ?_) (by norm_num)
    exact lt_of_le_of_ne (manyPenalty_nonneg G s₀ x) fun h0 =>
      not_isInMany_of_mem_safeLabels G s₀ ℓ hx
        ((manyPenalty_eq_zero_iff G s₀ x).mp h0.symm)
  · norm_num

/-- Cardozo §6 cutoff `χ(y) ∈ [0, 1]`, equal to `1` near `IsInMany` and `0` near `safeLabels`. -/
def chiCutoff (G : Game A) (s₀ : S) (ℓ : I → ℝ) (y : MixedRow A s₀) : ℝ :=
  min 1 (max 0 (2 - manyPenalty G s₀ y / chiScale G s₀ ℓ))

lemma chiCutoff_mem_Icc (G : Game A) (s₀ : S) (ℓ : I → ℝ) (y : MixedRow A s₀) :
    chiCutoff G s₀ ℓ y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma chiCutoff_eq_one_of_manyPenalty_le (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    {y : MixedRow A s₀} (hle : manyPenalty G s₀ y ≤ chiScale G s₀ ℓ) :
    chiCutoff G s₀ ℓ y = 1 := by
  unfold chiCutoff
  have hpos := chiScale_pos G s₀ ℓ
  have hdiv : manyPenalty G s₀ y / chiScale G s₀ ℓ ≤ 1 := (div_le_one hpos).mpr hle
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

lemma chiCutoff_eq_zero_of_manyPenalty_ge (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    {y : MixedRow A s₀} (hge : 2 * chiScale G s₀ ℓ ≤ manyPenalty G s₀ y) :
    chiCutoff G s₀ ℓ y = 0 := by
  unfold chiCutoff
  have hpos := chiScale_pos G s₀ ℓ
  have hdiv : 2 ≤ manyPenalty G s₀ y / chiScale G s₀ ℓ := (le_div_iff₀ hpos).mpr hge
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

lemma manyPenalty_ge_three_chiScale_of_mem_safeLabels (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    {x : MixedRow A s₀} (hx : x ∈ safeLabels G s₀ ℓ) :
    3 * chiScale G s₀ ℓ ≤ manyPenalty G s₀ x := by
  have hne : (safeLabels G s₀ ℓ).Nonempty := ⟨x, hx⟩
  unfold chiScale
  simp only [hne, ↓reduceDIte]
  have h1 := Finset.inf'_le (manyPenalty G s₀) hx
  linarith

/-! ### Canonical Safe Lines & Split-Selection Corrections -/

/-- Canonical pure background erasing player `i`'s own coordinate. -/
def canonBg (s₀ : S) (i : I) (bg : JointAction A s₀) : MixedRow A s₀ := by
  classical
  exact Function.update (fun k => FinDist.pure (bg k)) i
    (FinDist.pure (Classical.arbitrary (A s₀ i)))

/-- Safe menu of player `i` against pure background `bg_{-i}`. -/
def lineMenu (G : Game A) (s₀ : S) (i : I) (bg : JointAction A s₀) : Finset (A s₀ i) :=
  Finset.univ.filter fun a => soloHazard G s₀ (canonBg s₀ i bg) i a = 0

/-- Target split `t_B` on line `(i, bg)`. -/
def lineTarget (G : Game A) (s₀ : S) (ℓ : I → ℝ) (i : I) (bg : JointAction A s₀) :
    FinDist (A s₀ i) :=
  lineSplit G s₀ ℓ i (canonBg s₀ i bg)

/-- Canonical set of safe lines owned by player `i` (`bg i = default`, menu size `≥ 2`,
and safe target split). -/
def validLines (G : Game A) (s₀ : S) (ℓ : I → ℝ) (i : I) : Finset (JointAction A s₀) := by
  classical
  exact Finset.univ.filter fun bg =>
    bg i = Classical.arbitrary (A s₀ i) ∧
    2 ≤ (lineMenu G s₀ i bg).card ∧
    IsSafeProduct G s₀ (Function.update (canonBg s₀ i bg) i (lineTarget G s₀ ℓ i bg))

lemma lineTarget_supp_in_menu {G : Game A} {s₀ : S} {ℓ : I → ℝ} {i : I}
    {bg : JointAction A s₀} (hbg : bg ∈ validLines G s₀ ℓ i)
    {a : A s₀ i} (ha : 0 < (lineTarget G s₀ ℓ i bg).pmf a) :
    a ∈ lineMenu G s₀ i bg := by
  classical
  have hsafe := (Finset.mem_filter.mp hbg).2.2.2
  have hsh := soloHazard_eq_zero_of_isSafeProduct_of_pos hsafe
    (i := i) (a := a) (by simpa using ha)
  have hsr : soloRow (Function.update (canonBg s₀ i bg) i (lineTarget G s₀ ℓ i bg)) i a =
      soloRow (canonBg s₀ i bg) i a := by
    funext k; unfold soloRow
    by_cases hki : k = i
    · subst hki; simp
    · simp [Function.update_of_ne hki]
  unfold lineMenu
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
  unfold soloHazard at hsh ⊢
  rwa [← hsr]

lemma lineTarget_sum_menu {G : Game A} {s₀ : S} {ℓ : I → ℝ} {i : I}
    {bg : JointAction A s₀} (hbg : bg ∈ validLines G s₀ ℓ i) :
    ∑ a ∈ lineMenu G s₀ i bg, (lineTarget G s₀ ℓ i bg).pmf a = 1 := by
  rw [← (lineTarget G s₀ ℓ i bg).sum_one]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ hanot => ?_
  exact le_antisymm (not_lt.mp fun hpos => hanot (lineTarget_supp_in_menu hbg hpos))
    ((lineTarget G s₀ ℓ i bg).nonneg a)

/-- Total mass of `y i` on `lineMenu G s₀ i bg`. -/
def menuMass (G : Game A) (s₀ : S) (y : MixedRow A s₀) (i : I)
    (bg : JointAction A s₀) : ℝ :=
  ∑ a ∈ lineMenu G s₀ i bg, (y i).pmf a

/-- Departure sum `s_B(y) = (1 - menuMass) + ∑_{j ≠ i} (1 - y_j(bg_j))`. -/
def lineDepart (G : Game A) (s₀ : S) (y : MixedRow A s₀) (i : I)
    (bg : JointAction A s₀) : ℝ :=
  (1 - menuMass G s₀ y i bg) +
    ∑ j ∈ Finset.univ.erase i, (1 - (y j).pmf (bg j))

lemma menuMass_le_one (G : Game A) (s₀ : S) (y : MixedRow A s₀) (i : I)
    (bg : JointAction A s₀) :
    menuMass G s₀ y i bg ≤ 1 := by
  rw [← (y i).sum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun a _ _ => (y i).nonneg a

lemma lineDepart_nonneg (G : Game A) (s₀ : S) (y : MixedRow A s₀) (i : I)
    (bg : JointAction A s₀) :
    0 ≤ lineDepart G s₀ y i bg := by
  refine add_nonneg (sub_nonneg.mpr (menuMass_le_one G s₀ y i bg))
    (Finset.sum_nonneg fun j _ => sub_nonneg.mpr ?_)
  exact (Finset.single_le_sum (fun b _ => (y j).nonneg b)
    (Finset.mem_univ (bg j))).trans (y j).sum_one.le

/-- Two distinct canonical lines owned by the same player `i` satisfy
`1 ≤ lineDepart bg₁ + lineDepart bg₂`, so at most one can have `lineDepart < δ^2` when `δ < 1/2`. -/
theorem one_le_add_lineDepart_of_ne {G : Game A} {s₀ : S} {ℓ : I → ℝ}
    (y : MixedRow A s₀) {i : I} {bg₁ bg₂ : JointAction A s₀}
    (h1 : bg₁ ∈ validLines G s₀ ℓ i) (h2 : bg₂ ∈ validLines G s₀ ℓ i)
    (hne : bg₁ ≠ bg₂) :
    1 ≤ lineDepart G s₀ y i bg₁ + lineDepart G s₀ y i bg₂ := by
  classical
  have hi1 := (Finset.mem_filter.mp h1).2.1
  have hi2 := (Finset.mem_filter.mp h2).2.1
  obtain ⟨j, hji, hbg_ne⟩ : ∃ j ≠ i, bg₁ j ≠ bg₂ j := by
    by_contra! hall
    apply hne
    funext k
    by_cases hki : k = i
    · subst hki; exact hi1.trans hi2.symm
    · exact hall k hki
  have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hsum_j : (y j).pmf (bg₁ j) + (y j).pmf (bg₂ j) ≤ 1 := by
    rw [← (y j).sum_one]
    have hpair : ({bg₁ j, bg₂ j} : Finset (A s₀ j)) ⊆ Finset.univ := Finset.subset_univ _
    have hp := Finset.sum_le_sum_of_subset_of_nonneg hpair fun a _ _ => (y j).nonneg a
    rwa [Finset.sum_pair hbg_ne] at hp
  have hj1 : 1 - (y j).pmf (bg₁ j) ≤
      ∑ k ∈ Finset.univ.erase i, (1 - (y k).pmf (bg₁ k)) :=
    Finset.single_le_sum (fun k _ => sub_nonneg.mpr
      ((Finset.single_le_sum (fun b _ => (y k).nonneg b) (Finset.mem_univ _)).trans
        (y k).sum_one.le)) hj_er
  have hj2 : 1 - (y j).pmf (bg₂ j) ≤
      ∑ k ∈ Finset.univ.erase i, (1 - (y k).pmf (bg₂ k)) :=
    Finset.single_le_sum (fun k _ => sub_nonneg.mpr
      ((Finset.single_le_sum (fun b _ => (y k).nonneg b) (Finset.mem_univ _)).trans
        (y k).sum_one.le)) hj_er
  unfold lineDepart
  linarith [sub_nonneg.mpr (menuMass_le_one G s₀ y i bg₁),
    sub_nonneg.mpr (menuMass_le_one G s₀ y i bg₂)]

/-- Clamped conditional menu distribution `t(a) = y_i(a) / max(menuMass, 1/2)` on `lineMenu`
(exact conditional distribution whenever `lineDepart < 1/4`, continuous everywhere). -/
def menuCond (G : Game A) (s₀ : S) (y : MixedRow A s₀) (i : I)
    (bg : JointAction A s₀) (a : A s₀ i) : ℝ := by
  classical
  exact if a ∈ lineMenu G s₀ i bg then
    (y i).pmf a / max (menuMass G s₀ y i bg) (1 / 2)
  else 0

lemma menuCond_sum_one {G : Game A} {s₀ : S} {y : MixedRow A s₀} {i : I}
    {bg : JointAction A s₀} (hdep : lineDepart G s₀ y i bg ≤ 1 / 4) :
    ∑ a ∈ lineMenu G s₀ i bg, menuCond G s₀ y i bg a = 1 ∧
    max (menuMass G s₀ y i bg) (1 / 2) = menuMass G s₀ y i bg ∧
    3 / 4 ≤ menuMass G s₀ y i bg := by
  classical
  have hm_ge : 3 / 4 ≤ menuMass G s₀ y i bg := by
    unfold lineDepart at hdep
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, (1 - (y j).pmf (bg j)) :=
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr
        ((Finset.single_le_sum (fun b _ => (y j).nonneg b) (Finset.mem_univ _)).trans
          (y j).sum_one.le)
    linarith
  have hmax : max (menuMass G s₀ y i bg) (1 / 2) = menuMass G s₀ y i bg :=
    max_eq_left (by linarith)
  refine ⟨?_, hmax, hm_ge⟩
  have hsum : ∑ a ∈ lineMenu G s₀ i bg, menuCond G s₀ y i bg a =
      (∑ a ∈ lineMenu G s₀ i bg, (y i).pmf a) / menuMass G s₀ y i bg := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    unfold menuCond
    simp only [ha, ↓reduceIte]
    rw [hmax]
  rw [hsum]
  change menuMass G s₀ y i bg / menuMass G s₀ y i bg = 1
  exact div_self (by linarith)

/-- Line-correction weight `λ_B = max (1 - s_B / δ^2) 0`. -/
def lineLambda (G : Game A) (s₀ : S) (δ : ℝ) (y : MixedRow A s₀) (i : I)
    (bg : JointAction A s₀) : ℝ :=
  max (1 - lineDepart G s₀ y i bg / δ ^ 2) 0

/-- Line split correction `λ_B (t_B(a) - t(a) - ⟨t, t_B - t⟩)` on `lineMenu`, `0` off-menu. -/
def singleLineCorr (G : Game A) (s₀ : S) (ℓ : I → ℝ) (δ : ℝ)
    (y : MixedRow A s₀) (i : I) (bg : JointAction A s₀) (a : A s₀ i) : ℝ := by
  classical
  exact if a ∈ lineMenu G s₀ i bg then
    lineLambda G s₀ δ y i bg *
      ((lineTarget G s₀ ℓ i bg).pmf a - menuCond G s₀ y i bg a -
        ∑ b ∈ lineMenu G s₀ i bg,
          menuCond G s₀ y i bg b *
            ((lineTarget G s₀ ℓ i bg).pmf b - menuCond G s₀ y i bg b))
  else 0

/-- Preliminary score `T_{ia}(D', δ, y) = H_i(a, y, D'_i) + δ χ(y) J_i(a)`. -/
def prelimScore (G : Game A) (s₀ : S) (ℓ D' : I → ℝ) (h δ : ℝ)
    (y : MixedRow A s₀) (i : I) (a : A s₀ i) : ℝ :=
  soloScore G s₀ y i a (D' i) +
    (δ * chiCutoff G s₀ ℓ y) * testScore G s₀ ℓ h y i a

/-- Final perturbed score `S_{ia}(D', δ, y) = T_{ia} + ∑_{bg ∈ validLines i} singleLineCorr`. -/
def perturbedScore (G : Game A) (s₀ : S) (ℓ D' : I → ℝ) (h δ : ℝ)
    (y : MixedRow A s₀) (i : I) (a : A s₀ i) : ℝ :=
  prelimScore G s₀ ℓ D' h δ y i a +
    ∑ bg ∈ validLines G s₀ ℓ i, singleLineCorr G s₀ ℓ δ y i bg a

/-- Ambient projection map `Φ(D', δ, u) = u - Q(Q u + S(D', δ, Q u))` (Cardozo Eq. (5)). -/
def perturbedMap (G : Game A) (s₀ : S) (ℓ D' : I → ℝ) (h δ : ℝ)
    (u : AmbVec A s₀) : AmbVec A s₀ :=
  u - rowToAmb (fun i =>
    simplexProj (fun a => (rowProj u i).pmf a + perturbedScore G s₀ ℓ D' h δ (rowProj u) i a))

/-! ### Equations (6), (7), & Joint Continuity -/

lemma expect_soloScore_eq (G : Game A) (s₀ : S) (y : MixedRow A s₀) (i : I) (z : ℝ) :
    (y i).expect (fun a => soloScore G s₀ y i a z) =
      expectedExitReward G s₀ y i - hazard G s₀ y * z := by
  have h1 := FinDist.expect_productD_update y i (y i)
    (fun b => exitReward G s₀ i b - exitProb G s₀ b * z)
  rw [Function.update_eq_self] at h1
  have hlin : (FinDist.productD y).expect
      (fun b => exitReward G s₀ i b - exitProb G s₀ b * z) =
      expectedExitReward G s₀ y i - hazard G s₀ y * z := by
    rw [FinDist.expect_congr _ (fun b =>
      show exitReward G s₀ i b - exitProb G s₀ b * z =
        exitReward G s₀ i b + (-z) * exitProb G s₀ b by ring),
      FinDist.expect_add, FinDist.expect_mul_const]
    unfold expectedExitReward hazard
    ring
  rw [← hlin, h1]
  refine FinDist.expect_congr _ fun a => ?_
  classical
  unfold soloScore soloRow
  rfl

lemma expect_prelimScore_eq (G : Game A) (s₀ : S) (ℓ D' : I → ℝ) (h δ : ℝ)
    (y : MixedRow A s₀) (i : I) :
    (y i).expect (prelimScore G s₀ ℓ D' h δ y i) =
      (expectedExitReward G s₀ y i - hazard G s₀ y * D' i) -
        (δ * chiCutoff G s₀ ℓ y) * errSq G s₀ ℓ h y i := by
  unfold prelimScore
  rw [FinDist.expect_add, expect_soloScore_eq, FinDist.expect_mul_const,
    expect_testScore_eq_neg_errSq]
  ring

/-- Conditional mean zero of `singleLineCorr` on `lineMenu` and unconditionally under `y i`
for `0 < δ < 1 / 2`. -/
lemma expect_singleLineCorr_eq_zero (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (y : MixedRow A s₀) (i : I) (bg : JointAction A s₀) :
    (∑ a ∈ lineMenu G s₀ i bg,
      menuCond G s₀ y i bg a * singleLineCorr G s₀ ℓ δ y i bg a = 0) ∧
    (y i).expect (singleLineCorr G s₀ ℓ δ y i bg) = 0 := by
  classical
  by_cases hact : lineDepart G s₀ y i bg < δ ^ 2
  · have hdep_q : lineDepart G s₀ y i bg ≤ 1 / 4 := by
      have : δ ^ 2 < 1 / 4 := by nlinarith
      linarith
    obtain ⟨hcsum, hmax_m, hm_ge⟩ := menuCond_sum_one hdep_q
    let lam := lineLambda G s₀ δ y i bg
    let dot := ∑ b ∈ lineMenu G s₀ i bg,
      menuCond G s₀ y i bg b *
        ((lineTarget G s₀ ℓ i bg).pmf b - menuCond G s₀ y i bg b)
    have hcond0 : ∑ a ∈ lineMenu G s₀ i bg,
        menuCond G s₀ y i bg a * singleLineCorr G s₀ ℓ δ y i bg a = 0 := by
      have hrw : ∑ a ∈ lineMenu G s₀ i bg,
          menuCond G s₀ y i bg a * singleLineCorr G s₀ ℓ δ y i bg a =
          lam * (dot - (∑ a ∈ lineMenu G s₀ i bg, menuCond G s₀ y i bg a) * dot) := by
        rw [mul_sub, Finset.sum_mul]
        have hdot_def : lam * dot =
            ∑ a ∈ lineMenu G s₀ i bg,
              lam * (menuCond G s₀ y i bg a *
                ((lineTarget G s₀ ℓ i bg).pmf a - menuCond G s₀ y i bg a)) := by
          dsimp only [dot]
          rw [Finset.mul_sum]
        rw [hdot_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        unfold singleLineCorr
        simp only [ha, ↓reduceIte]
        dsimp only [lam, dot]
        ring
      rw [hrw, hcsum, one_mul, sub_self, mul_zero]
    refine ⟨hcond0, ?_⟩
    unfold FinDist.expect
    have hsub : ∑ a : A s₀ i, (y i).pmf a * singleLineCorr G s₀ ℓ δ y i bg a =
        menuMass G s₀ y i bg *
          ∑ a ∈ lineMenu G s₀ i bg,
            menuCond G s₀ y i bg a * singleLineCorr G s₀ ℓ δ y i bg a := by
      rw [Finset.mul_sum]
      have hsub_menu :
          ∑ a ∈ lineMenu G s₀ i bg, (y i).pmf a * singleLineCorr G s₀ ℓ δ y i bg a =
            ∑ a : A s₀ i, (y i).pmf a * singleLineCorr G s₀ ℓ δ y i bg a :=
        Finset.sum_subset (Finset.subset_univ _) fun a _ hanot => by
          unfold singleLineCorr; simp [hanot]
      rw [← hsub_menu]
      refine Finset.sum_congr rfl fun a ha => ?_
      unfold menuCond
      simp only [ha, ↓reduceIte]
      rw [hmax_m]
      have hm_ne : menuMass G s₀ y i bg ≠ 0 := by linarith
      field_simp [hm_ne]
    rw [hsub, hcond0, mul_zero]
  · push Not at hact
    have hlam0 : lineLambda G s₀ δ y i bg = 0 := by
      unfold lineLambda
      have hsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
      have h1 : 1 ≤ lineDepart G s₀ y i bg / δ ^ 2 := (one_le_div hsq_pos).mpr hact
      exact max_eq_right (by linarith)
    have hcorr0 : ∀ a, singleLineCorr G s₀ ℓ δ y i bg a = 0 := fun a => by
      unfold singleLineCorr
      split_ifs <;> simp [hlam0]
    refine ⟨by simp [hcorr0], ?_⟩
    unfold FinDist.expect
    simp [hcorr0]

/-- **Cardozo Section 6, Equation (6) (`root_max_perturbedScore_eq`):**
At any root `y` of `perturbedScore G s₀ ℓ D' h δ` (`0 < δ < 1/2`),
`max_a S_{ia} = ⟨y_i, T_i⟩ = E_y[p(r_i - D'_i)] - δ χ(y) e_i^2`. -/
theorem root_max_perturbedScore_eq {G : Game A} {s₀ : S} {ℓ D' : I → ℝ} {h δ : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    {y : MixedRow A s₀} (hroot : IsScoreRoot (perturbedScore G s₀ ℓ D' h δ y) y)
    (i : I) :
    Finset.univ.sup' Finset.univ_nonempty (perturbedScore G s₀ ℓ D' h δ y i) =
      (y i).expect (prelimScore G s₀ ℓ D' h δ y i) ∧
    (y i).expect (prelimScore G s₀ ℓ D' h δ y i) =
      (expectedExitReward G s₀ y i - hazard G s₀ y * D' i) -
        (δ * chiCutoff G s₀ ℓ y) * errSq G s₀ ℓ h y i := by
  refine ⟨?_, expect_prelimScore_eq G s₀ ℓ D' h δ y i⟩
  rw [(isScoreRoot_max_eq_expect hroot i).1]
  unfold perturbedScore
  rw [FinDist.expect_add, finDist_expect_sum]
  have h0 : ∑ bg ∈ validLines G s₀ ℓ i,
      (y i).expect (singleLineCorr G s₀ ℓ δ y i bg) = 0 :=
    Finset.sum_eq_zero fun bg _ =>
      (expect_singleLineCorr_eq_zero G s₀ ℓ hδ0 hδ_half y i bg).2
  rw [h0, add_zero]

/-- **Cardozo Section 6, Equation (7) (`root_active_line_target_ineq`):**
If `y` is a root of `perturbedScore G s₀ ℓ D' h δ` (`0 < δ < 1/2`) and line
`bg ∈ validLines G s₀ ℓ i` is active (`lineDepart G s₀ y i bg < δ^2`), then:
1. `max_a S_{ia} = ∑_{a ∈ menu} t(a) T_{ia}`, and
2. `max_a S_{ia} ≥ ⟨t_B, T_i⟩ + λ_B ∑_{a ∈ menu} (t(a) - t_B(a))^2`. -/
theorem root_active_line_target_ineq {G : Game A} {s₀ : S} {ℓ D' : I → ℝ} {h δ : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    {y : MixedRow A s₀} (hroot : IsScoreRoot (perturbedScore G s₀ ℓ D' h δ y) y)
    {i : I} {bg : JointAction A s₀} (hbg : bg ∈ validLines G s₀ ℓ i)
    (hact : lineDepart G s₀ y i bg < δ ^ 2) :
    let M_max := Finset.univ.sup' Finset.univ_nonempty (perturbedScore G s₀ ℓ D' h δ y i)
    M_max = ∑ a ∈ lineMenu G s₀ i bg,
      menuCond G s₀ y i bg a * prelimScore G s₀ ℓ D' h δ y i a ∧
    (lineTarget G s₀ ℓ i bg).expect (prelimScore G s₀ ℓ D' h δ y i) +
      lineLambda G s₀ δ y i bg *
        (∑ a ∈ lineMenu G s₀ i bg,
          (menuCond G s₀ y i bg a - (lineTarget G s₀ ℓ i bg).pmf a) ^ 2) ≤ M_max := by
  classical
  intro M_max
  have hdep_q : lineDepart G s₀ y i bg ≤ 1 / 4 := by
    have : δ ^ 2 < 1 / 4 := by nlinarith
    linarith
  obtain ⟨hcsum, hmax_m, hm_ge⟩ := menuCond_sum_one hdep_q
  -- Every other line `bg' ≠ bg` in `validLines G s₀ ℓ i` has `lineDepart ≥ δ^2`, so `corr = 0`.
  have hother0 : ∀ bg' ∈ (validLines G s₀ ℓ i).erase bg,
      ∀ a, singleLineCorr G s₀ ℓ δ y i bg' a = 0 := by
    intro bg' hbg' a
    obtain ⟨hne, hmem'⟩ := Finset.mem_erase.mp hbg'
    have hsum1 := one_le_add_lineDepart_of_ne y hbg hmem' hne.symm
    have hge : δ ^ 2 ≤ lineDepart G s₀ y i bg' := by
      have : 2 * δ ^ 2 < 1 := by nlinarith
      linarith
    have hlam0 : lineLambda G s₀ δ y i bg' = 0 := by
      unfold lineLambda
      have h1 : 1 ≤ lineDepart G s₀ y i bg' / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ0)).mpr hge
      exact max_eq_right (by linarith)
    unfold singleLineCorr
    split_ifs <;> simp [hlam0]
  have hS_eq : ∀ a : A s₀ i,
      perturbedScore G s₀ ℓ D' h δ y i a =
        prelimScore G s₀ ℓ D' h δ y i a + singleLineCorr G s₀ ℓ δ y i bg a := fun a => by
    unfold perturbedScore
    rw [← Finset.add_sum_erase _ _ hbg]
    have h0 : ∑ bg' ∈ (validLines G s₀ ℓ i).erase bg, singleLineCorr G s₀ ℓ δ y i bg' a = 0 :=
      Finset.sum_eq_zero fun bg' hbg' => hother0 bg' hbg' a
    rw [h0, add_zero]
  have hsupp_max := (isScoreRoot_max_eq_expect hroot i).2
  -- First identity: average `S_{ia} = M_max` over `menuCond` (`menuCond > 0 → y_i(a) > 0`).
  have hM_cond : M_max = ∑ a ∈ lineMenu G s₀ i bg,
      menuCond G s₀ y i bg a * prelimScore G s₀ ℓ D' h δ y i a := by
    have h1 : M_max = ∑ a ∈ lineMenu G s₀ i bg,
        menuCond G s₀ y i bg a * perturbedScore G s₀ ℓ D' h δ y i a := by
      calc M_max = (∑ a ∈ lineMenu G s₀ i bg, menuCond G s₀ y i bg a) * M_max := by
            rw [hcsum, one_mul]
        _ = ∑ a ∈ lineMenu G s₀ i bg, menuCond G s₀ y i bg a * M_max :=
            Finset.sum_mul _ _ _
        _ = ∑ a ∈ lineMenu G s₀ i bg,
            menuCond G s₀ y i bg a * perturbedScore G s₀ ℓ D' h δ y i a :=
            Finset.sum_congr rfl fun a ha => by
              rcases ((y i).nonneg a).eq_or_lt with ha0 | hap
              · unfold menuCond
                simp [ha, ← ha0]
              · rw [hsupp_max a hap]
    rw [h1]
    simp_rw [hS_eq, mul_add]
    rw [Finset.sum_add_distrib,
      (expect_singleLineCorr_eq_zero G s₀ ℓ hδ0 hδ_half y i bg).1, add_zero]
  refine ⟨hM_cond, ?_⟩
  -- Second inequality: compare against `t_B = lineTarget G s₀ ℓ i bg` (supported on `lineMenu`)!
  have htB_le_M : ∑ a ∈ lineMenu G s₀ i bg,
      (lineTarget G s₀ ℓ i bg).pmf a * perturbedScore G s₀ ℓ D' h δ y i a ≤ M_max := by
    calc ∑ a ∈ lineMenu G s₀ i bg,
          (lineTarget G s₀ ℓ i bg).pmf a * perturbedScore G s₀ ℓ D' h δ y i a
        ≤ ∑ a ∈ lineMenu G s₀ i bg, (lineTarget G s₀ ℓ i bg).pmf a * M_max :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (perturbedScore G s₀ ℓ D' h δ y i) (Finset.mem_univ a))
            ((lineTarget G s₀ ℓ i bg).nonneg a)
      _ = (∑ a ∈ lineMenu G s₀ i bg, (lineTarget G s₀ ℓ i bg).pmf a) * M_max :=
          (Finset.sum_mul _ _ _).symm
      _ = M_max := by rw [lineTarget_sum_menu hbg, one_mul]
  have htB_prelim : (lineTarget G s₀ ℓ i bg).expect (prelimScore G s₀ ℓ D' h δ y i) =
      ∑ a ∈ lineMenu G s₀ i bg,
        (lineTarget G s₀ ℓ i bg).pmf a * prelimScore G s₀ ℓ D' h δ y i a := by
    unfold FinDist.expect
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ hanot => ?_).symm
    have h0 : (lineTarget G s₀ ℓ i bg).pmf a = 0 :=
      le_antisymm (not_lt.mp fun hp => hanot (lineTarget_supp_in_menu hbg hp))
        ((lineTarget G s₀ ℓ i bg).nonneg a)
    rw [h0, zero_mul]
  -- Evaluate `∑_{a ∈ menu} t_B(a) * singleLineCorr a = λ_B * ∑_{a ∈ menu} (t(a) - t_B(a))^2`!
  have htB_corr : ∑ a ∈ lineMenu G s₀ i bg,
      (lineTarget G s₀ ℓ i bg).pmf a * singleLineCorr G s₀ ℓ δ y i bg a =
      lineLambda G s₀ δ y i bg *
        ∑ a ∈ lineMenu G s₀ i bg,
          (menuCond G s₀ y i bg a - (lineTarget G s₀ ℓ i bg).pmf a) ^ 2 := by
    let lam := lineLambda G s₀ δ y i bg
    let dot := ∑ b ∈ lineMenu G s₀ i bg,
      menuCond G s₀ y i bg b *
        ((lineTarget G s₀ ℓ i bg).pmf b - menuCond G s₀ y i bg b)
    have h1 : ∑ a ∈ lineMenu G s₀ i bg,
        (lineTarget G s₀ ℓ i bg).pmf a * singleLineCorr G s₀ ℓ δ y i bg a =
        lam * ((∑ a ∈ lineMenu G s₀ i bg,
          (lineTarget G s₀ ℓ i bg).pmf a *
            ((lineTarget G s₀ ℓ i bg).pmf a - menuCond G s₀ y i bg a)) -
          (∑ a ∈ lineMenu G s₀ i bg, (lineTarget G s₀ ℓ i bg).pmf a) * dot) := by
      rw [mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      unfold singleLineCorr
      simp only [ha, ↓reduceIte]
      dsimp only [lam, dot]
      ring
    rw [h1, lineTarget_sum_menu hbg, one_mul]
    congr 1
    dsimp only [dot]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hS_eq, mul_add] at htB_le_M
  rw [Finset.sum_add_distrib, ← htB_prelim, htB_corr] at htB_le_M
  exact htB_le_M

/-! ### Joint Continuity in `(D', δ, u)` (`δ > 0`) -/

section Continuity

variable {X : Type*} [TopologicalSpace X]

lemma continuous_productD_expect (s₀ : S) (y : X → MixedRow A s₀)
    (hy : ∀ i a, Continuous fun x => (y x i).pmf a)
    (f : X → JointAction A s₀ → ℝ) (hf : ∀ b, Continuous fun x => f x b) :
    Continuous fun x => (FinDist.productD (y x)).expect (f x) :=
  continuous_finsetSum _ fun b _ =>
    (continuous_finsetProd _ fun i _ => hy i (b i)).mul (hf b)

lemma continuous_soloRow_pmf (s₀ : S) (y : X → MixedRow A s₀)
    (hy : ∀ i a, Continuous fun x => (y x i).pmf a)
    (i : I) (a : A s₀ i) :
    ∀ j b, Continuous fun x => (soloRow (y x) i a j).pmf b := by
  classical
  intro j b
  by_cases hji : j = i
  · subst hji
    simp only [soloRow, Function.update_self]
    exact continuous_const
  · simp only [soloRow, Function.update_of_ne hji]
    exact hy j b

lemma continuous_perturbedScore_on (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (D' : X → I → ℝ) (hD' : Continuous D')
    (δ : X → ℝ) (hδ : Continuous δ) (hδ_ne : ∀ x, δ x ≠ 0)
    (y : X → MixedRow A s₀) (hy : ∀ i a, Continuous fun x => (y x i).pmf a)
    (i : I) (a : A s₀ i) :
    Continuous fun x => perturbedScore G s₀ ℓ (D' x) h (δ x) (y x) i a := by
  have hsolo (j : I) (c : A s₀ j) := continuous_soloRow_pmf s₀ y hy j c
  have hhaz : Continuous fun x => hazard G s₀ (y x) :=
    continuous_productD_expect s₀ y hy (fun _ => exitProb G s₀) (fun _ => continuous_const)
  have hshaz (j : I) (c : A s₀ j) : Continuous fun x => soloHazard G s₀ (y x) j c :=
    continuous_productD_expect s₀ _ (hsolo j c) (fun _ => exitProb G s₀)
      (fun _ => continuous_const)
  have hmanyP : Continuous fun x => manyPenalty G s₀ (y x) := by
    unfold manyPenalty
    split_ifs with hne
    · refine Continuous.finset_inf'_apply _ fun t _ => ?_
      unfold tupleHazardSum
      exact (((hhaz.add (hshaz _ _)).add (hshaz _ _)).add (hshaz _ _)).add (hshaz _ _)
    · exact continuous_const
  have hchi : Continuous fun x => chiCutoff G s₀ ℓ (y x) := by
    unfold chiCutoff
    exact continuous_const.min
      (continuous_const.max (continuous_const.sub (hmanyP.div_const _)))
  have hscore_base : Continuous fun x => soloScore G s₀ (y x) i a (D' x i) :=
    continuous_productD_expect s₀ _ (hsolo i a)
      (fun x b => exitReward G s₀ i b - exitProb G s₀ b * D' x i)
      (fun _ => continuous_const.sub (continuous_const.mul ((continuous_apply i).comp hD')))
  have hlive_val (b : A s₀ i) : Continuous fun x => liveTestVal G s₀ ℓ h (y x) i b :=
    (continuous_productD_expect s₀ _ (hsolo i b)
      (fun _ c => (G.stageGame s₀).payoff i c) (fun _ => continuous_const)).sub continuous_const
  have hlive_w : Continuous fun x => liveTestWeight G s₀ ℓ h (y x) i :=
    ((continuous_productD_expect s₀ y hy
      (fun _ c => (G.stageGame s₀).payoff i c)
      (fun _ => continuous_const)).sub continuous_const).neg.max continuous_const
  have hsw_val (j : I) (c : A s₀ j) (b : A s₀ i) :
      Continuous fun x => swTestVal G s₀ ℓ h (y x) i j c b :=
    continuous_productD_expect s₀ _
      (continuous_soloRow_pmf s₀ _ (hsolo i b) j c)
      (fun _ d => exitReward G s₀ i d - exitProb G s₀ d * (ℓ i - h / 4))
      (fun _ => continuous_const)
  have hsw_w (j : I) (c : A s₀ j) : Continuous fun x => swTestWeight G s₀ ℓ h (y x) i j c := by
    unfold swTestWeight
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; exact continuous_const
    · simp only [hji, ↓reduceIte]
      exact (continuous_productD_expect s₀ _ (hsolo j c)
        (fun _ d => exitReward G s₀ i d - exitProb G s₀ d * (ℓ i - h / 4))
        (fun _ => continuous_const)).neg.max continuous_const
  have htest : Continuous fun x => testScore G s₀ ℓ h (y x) i a :=
    (hlive_w.mul (hlive_val a)).add
      (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun c _ =>
        (hsw_w j c).mul (hsw_val j c a))
  have hprelim : Continuous fun x => prelimScore G s₀ ℓ (D' x) h (δ x) (y x) i a :=
    hscore_base.add ((hδ.mul hchi).mul htest)
  refine hprelim.add (continuous_finsetSum _ fun bg _ => ?_)
  classical
  unfold singleLineCorr
  by_cases ha_menu : a ∈ lineMenu G s₀ i bg
  · simp only [ha_menu, ↓reduceIte]
    have hm : Continuous fun x => menuMass G s₀ (y x) i bg :=
      continuous_finsetSum _ fun b _ => hy i b
    have hdep : Continuous fun x => lineDepart G s₀ (y x) i bg :=
      (continuous_const.sub hm).add
        (continuous_finsetSum _ fun j _ => continuous_const.sub (hy j (bg j)))
    have hlam : Continuous fun x => lineLambda G s₀ (δ x) (y x) i bg :=
      (continuous_const.sub (hdep.div (hδ.pow 2) fun x => pow_ne_zero 2 (hδ_ne x))).max
        continuous_const
    have hcond (b : A s₀ i) : Continuous fun x => menuCond G s₀ (y x) i bg b := by
      unfold menuCond
      by_cases hb : b ∈ lineMenu G s₀ i bg
      · simp only [hb, ↓reduceIte]
        exact (hy i b).div (hm.max continuous_const) fun x =>
          ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
      · simp only [hb, ↓reduceIte]; exact continuous_const
    exact hlam.mul ((continuous_const.sub (hcond a)).sub
      (continuous_finsetSum _ fun b _ =>
        (hcond b).mul (continuous_const.sub (hcond b))))
  · simp only [ha_menu, ↓reduceIte]; exact continuous_const

lemma continuous_perturbedMap_on (G : Game A) (s₀ : S) (ℓ : I → ℝ) (h : ℝ)
    (D' : X → I → ℝ) (hD' : Continuous D')
    (δ : X → ℝ) (hδ : Continuous δ) (hδ_ne : ∀ x, δ x ≠ 0)
    (u : X → AmbVec A s₀) (hu : Continuous u) :
    Continuous fun x => perturbedMap G s₀ ℓ (D' x) h (δ x) (u x) := by
  have hQ (i : I) (a : A s₀ i) : Continuous fun x => (rowProj (u x) i).pmf a :=
    (continuous_rowProj_pmf i a).comp hu
  refine hu.sub (continuous_pi fun p => ?_)
  refine (continuous_simplexProj_pmf p.2).comp (continuous_pi fun b => ?_)
  exact (hQ p.1 b).add
    (continuous_perturbedScore_on G s₀ ℓ h D' hD' δ hδ hδ_ne
      (fun x => rowProj (u x)) hQ p.1 b)

lemma continuous_perturbedMap (G : Game A) (s₀ : S) (ℓ D' : I → ℝ) (h : ℝ)
    {δ : ℝ} (hδ : δ ≠ 0) :
    Continuous (perturbedMap G s₀ ℓ D' h δ) :=
  continuous_perturbedMap_on G s₀ ℓ h
    (fun _ => D') continuous_const
    (fun _ => δ) continuous_const (fun _ => hδ)
    id continuous_id

end Continuity

end PerturbedScoreField

end Uniform.Frontier.Cardozo
