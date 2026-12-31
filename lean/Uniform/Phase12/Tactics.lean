/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991Core
public import Uniform.Phase8.SturmCert
public import Uniform.Phase10.MertensNeyman1981
public import Uniform.Phase10.SolanVieille2002CE
public import Uniform.Phase11.MertensNeymanProof

/-!
# Phase 12: Domain Tactics & Reusable Equilibrium/Simplex Combinators

Provides reusable, kernel-checked Lean 4 tactics and foundational combinators for
stochastic-game verification on `Uniform.MathEconLib991.Game`:

1. **Boolean Simplex Combinators & Tactic (`boolDist`, `uniform_simplex_bool`)**:
   Constructs `FinDist Bool` from any `p ∈ [0, 1]`, provides `@[simp]` expectation expansion
   `boolDist_expect`, and a tactic `uniform_simplex_bool` discharging standard probability
   simplex side conditions (`0 ≤ p`, `p ≤ 1`, `sum = 1`).
2. **Constant-Stream Equilibrium Combinator & Tactic (`isUniformEquilibrium_of_const_stream`,
   `uniform_bellman_const`)**:
   Discharges `Game.IsUniformEquilibriumPayoff` and `IsUniformCorrelatedEquilibriumPayoff`
   directly from exact constant on-path streams and uniform stage-wise deviation upper bounds.
3. **Constant Discounted Value Transfer (`hasUniformValue_of_const_vLam`)**:
   For any finite two-player zero-sum game whose Shapley `λ`-discounted value `v_λ` is
   constant on `(0, 1)` (`shapleyOp G l w = w`), immediately derives `HasUniformValue G w`
   via `Uniform.Phase11.MertensNeymanProof`.
4. **Kernel-Checked Sturm Tactic (`decide_sturm_root`)**:
   Wraps `decide +kernel` for `Uniform.Phase8.SturmCert.verifySturmInterval` goals using pure
   kernel reduction only.
-/

@[expose] public noncomputable section

open Finset Filter Topology
open Uniform.MathEconLib991
open Uniform.Phase10.MertensNeyman1981
open Uniform.Phase10.SolanVieille2002CE
open Uniform.Phase11.MatrixMinmax
open Uniform.Phase11.MertensNeymanProof

namespace Uniform.Phase12.Tactics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## Section 1: Boolean Simplex Distribution & Expectation Simp Lemmas -/

/-- Probability distribution on `Bool` placing probability `p` on `true` and `1 - p` on `false`. -/
def boolDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  pmf b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp

@[simp]
lemma boolDist_pmf_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolDist p hp0 hp1).pmf true = p := rfl

@[simp]
lemma boolDist_pmf_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolDist p hp0 hp1).pmf false = 1 - p := rfl

@[simp]
lemma boolDist_expect (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    (boolDist p hp0 hp1).expect f = p * f true + (1 - p) * f false := by
  unfold FinDist.expect
  rw [Fintype.sum_bool]
  simp [boolDist]

@[simp]
lemma finDist_expect_bool (d : FinDist Bool) (f : Bool → ℝ) :
    d.expect f = d.pmf true * f true + d.pmf false * f false := by
  unfold FinDist.expect
  rw [Fintype.sum_bool]

lemma finDist_pmf_false_eq (d : FinDist Bool) :
    d.pmf false = 1 - d.pmf true := by
  have h := d.sum_one
  rw [Fintype.sum_bool] at h
  linarith

lemma finDist_pmf_le_one {α : Type*} [Fintype α] (d : FinDist α) (a : α) :
    d.pmf a ≤ 1 := by
  have hle := Finset.single_le_sum (fun b _ => d.nonneg b) (Finset.mem_univ a)
  linarith [d.sum_one]

/-! ## Section 2: Constant-Stream & Stage-Dominance Uniform Equilibrium Combinators -/

/-- If a profile `σ` achieves exact stage stream `v s i` on path (`∀ t, stream = v s i`)
and every unilateral deviation `τ` of player `i` satisfies `stream ≤ v s i` at every stage `t`,
then `σ` is an exact `0`-regret uniform equilibrium delivering `v` (both Cesàro and discounted). -/
theorem isUniformEquilibrium_of_stage_bounds
    {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type*} [∀ s i, Fintype (A s i)]
    (G : Game A) (σ : Profile A) (v : S → I → ℝ)
    (hon : ∀ s i t, G.stream s σ i t = v s i)
    (hdev : ∀ s i (τ : Strategy A i) t,
      G.stream s (Function.update σ i τ) i t ≤ v s i) :
    G.IsUniformEquilibriumPayoff v := by
  rw [← Game.hasUniformPayoffs_iff_joint]
  intro ε hε
  refine ⟨σ, 1, Nat.one_pos, fun n hn => ?_⟩
  rw [Game.delivers_iff]
  intro s i
  have havg_on : average (G.stream s σ i) n = v s i := by
    have hfun : G.stream s σ i = fun _ => v s i := funext (hon s i)
    rw [hfun, average_const (v s i) hn]
  constructor
  · rw [havg_on, sub_self, abs_zero]
    exact hε.le
  · intro τ
    have havg_dev : average (G.stream s (Function.update σ i τ) i) n ≤ v s i := by
      calc average (G.stream s (Function.update σ i τ) i) n
          ≤ average (fun _ => v s i) n := by
            unfold average
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
            exact Finset.sum_le_sum fun t _ => hdev s i τ t
        _ = v s i := average_const (v s i) hn
    linarith

/-- Corollary: stage-wise exact on-path stream and upper-bounded deviations immediately imply
`IsUniformCorrelatedEquilibriumPayoff G v`. -/
theorem isUniformCorrelatedEquilibrium_of_stage_bounds
    {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type*} [∀ s i, Fintype (A s i)]
    (G : Game A) (σ : Profile A) (v : S → I → ℝ)
    (hon : ∀ s i t, G.stream s σ i t = v s i)
    (hdev : ∀ s i (τ : Strategy A i) t,
      G.stream s (Function.update σ i τ) i t ≤ v s i) :
    IsUniformCorrelatedEquilibriumPayoff G v :=
  isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff G
    (isUniformEquilibrium_of_stage_bounds G σ v hon hdev)

/-! ## Section 3: Constant Discounted-Value Transfer (`HasUniformValue`) -/

/-- If a finite two-player zero-sum stochastic game `G` has a constant Shapley discounted fixed
point `shapleyOp G l w = w` for all `l ∈ (0, 1)`, then `w` is its unique Mertens--Neyman
uniform value `HasUniformValue G w`. -/
theorem hasUniformValue_of_const_shapleyFixed
    {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game (I := Fin 2) (S := S) A) (hZ : IsZeroSum G) (w : S → ℝ)
    (hfix : ∀ {l : ℝ}, 0 < l → l < 1 → shapleyOp G l w = w) :
    HasUniformValue G w := by
  have hvLam_eq : ∀ {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1), vLam G hl0 hl1 = w := by
    intro l hl0 hl1
    exact (vLam_eq_of_fixed G hl0 hl1 (hfix hl0 hl1)).symm
  have hvReal_eq : ∀ {l : ℝ}, 0 < l → l < 1 → ∀ s, vLamReal G l s = w s := by
    intro l hl0 hl1 s
    rw [vLamReal_eq G hl0 hl1 s, hvLam_eq hl0 hl1]
  have hv_tend : ∀ s, Tendsto (fun l => vLamReal G l s) (𝓝[>] 0) (𝓝 (w s)) := by
    intro s
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with l hl
    exact (hvReal_eq hl.1 hl.2 s).symm
  have hv_var : ∀ s l₁ l₂, 0 < l₁ → l₁ ≤ l₂ → l₂ ≤ (1 / 2 : ℝ) →
      |vLamReal G l₂ s - vLamReal G l₁ s| ≤
        (1 : ℝ) * l₁ ^ ((1 : ℝ) / ((1 : ℕ) : ℝ) - 1) * (l₂ - l₁) := by
    intro s l₁ l₂ hl₁0 hle hl₂le
    rw [hvReal_eq (lt_of_lt_of_le hl₁0 hle) (by linarith) s,
      hvReal_eq hl₁0 (by linarith) s, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg hl₁0.le _)) (sub_nonneg.mpr hle)
  have hv_swap_eq : ∀ (l : ℝ) (s : S), vLamReal (swapGame G) l s = -vLamReal G l s := by
    intro l s
    unfold vLamReal
    split_ifs with h
    · exact vLam_swapGame hZ h.1 h.2 s
    · simp
  have hv_swap_tend : ∀ s,
      Tendsto (fun l => vLamReal (swapGame G) l s) (𝓝[>] 0) (𝓝 (-w s)) := by
    intro s
    have hfun : (fun l => vLamReal (swapGame G) l s) = fun l => -vLamReal G l s :=
      funext fun l => hv_swap_eq l s
    rw [hfun]
    exact (hv_tend s).neg
  have hv_swap_var : ∀ s l₁ l₂, 0 < l₁ → l₁ ≤ l₂ → l₂ ≤ (1 / 2 : ℝ) →
      |vLamReal (swapGame G) l₂ s - vLamReal (swapGame G) l₁ s| ≤
        (1 : ℝ) * l₁ ^ ((1 : ℝ) / ((1 : ℕ) : ℝ) - 1) * (l₂ - l₁) := by
    intro s l₁ l₂ hl₁0 hle hl₂le
    rw [hv_swap_eq l₂ s, hv_swap_eq l₁ s,
      show -vLamReal G l₂ s - -vLamReal G l₁ s = -(vLamReal G l₂ s - vLamReal G l₁ s) by ring,
      abs_neg]
    exact hv_var s l₁ l₂ hl₁0 hle hl₂le
  refine hasUniformValue_of_average hZ w fun ε hε => ?_
  obtain ⟨σ₀, N₀, hN₀, hlo⟩ :=
    exists_average_guaranteesLower_of_vLam_limit G (K := 1) (C := 1) (lStar := 1 / 2)
      (by omega) (by norm_num) (by norm_num) (by norm_num) hv_tend hv_var ε hε
  obtain ⟨σ₀_swap, N₁, hN₁, hlo_swap⟩ :=
    exists_average_guaranteesLower_of_vLam_limit (swapGame G) (K := 1) (C := 1) (lStar := 1 / 2)
      (by omega) (by norm_num) (by norm_num) (by norm_num) hv_swap_tend hv_swap_var ε hε
  let σ₁ : Strategy A 1 := strat1OfSwap0 σ₀_swap
  refine ⟨σ₀, σ₁, max N₀ N₁, lt_of_lt_of_le hN₀ (le_max_left _ _), fun n hn => ?_⟩
  refine ⟨hlo n (le_trans (le_max_left _ _) hn), fun s τ₀ => ?_⟩
  have hsw := hlo_swap n (le_trans (le_max_right _ _) hn) s (swapStrat1Of0 τ₀)
  have hstream : (swapGame G).stream s (twoPlayerProfile σ₀_swap (swapStrat1Of0 τ₀)) 0 =
      G.stream s (twoPlayerProfile τ₀ σ₁) 1 :=
    funext fun t => stream_swapGame_eq G σ₀_swap τ₀ s t
  dsimp only at hsw ⊢
  rw [hstream, average_one_eq_neg_zero hZ] at hsw
  linarith

/-! ## Section 4: Domain Tactic Macros -/

/-- Discharges boolean probability simplex side conditions (`0 ≤ p`, `p ≤ 1`, `sum = 1`). -/
macro "uniform_simplex_bool" : tactic =>
  `(tactic| (first | norm_num | linarith | positivity | simp [Fintype.sum_bool]))

/-- Kernel-decidable Sturm root isolation proof via pure `decide +kernel`. -/
macro "decide_sturm_root" : tactic =>
  `(tactic| decide +kernel)

/-- Discharges `IsUniformEquilibriumPayoff` by applying `isUniformEquilibrium_of_stage_bounds`. -/
macro "uniform_bellman_const" σ:term : tactic =>
  `(tactic| apply isUniformEquilibrium_of_stage_bounds _ $σ _)

end Uniform.Phase12.Tactics
