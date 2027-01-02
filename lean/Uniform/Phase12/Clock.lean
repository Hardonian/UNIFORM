/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Signal

/-! # Constant-rate Poisson uniformization and continuous-time equilibrium transfer -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12

/-- At a fixed action the normalized generator equation is the discrete Bellman
equation with stage weight β/(β+q), including jumps back to the current state. -/
theorem clockBellman {I S : Type} [Fintype S] {A : S → I → Type}
    (G : Game A) (i : I) (s : S) (a : JointAction A s) (v : S → ℝ)
    {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    β * v s = β * (G.stageGame s).payoff i a +
        q * ((G.transition s a).expect v - v s) ↔
      v s = β / (β + q) * (G.stageGame s).payoff i a +
        (1 - β / (β + q)) * (G.transition s a).expect v := by
  have hn : β + q ≠ 0 := by positivity
  field_simp
  constructor <;> intro h <;> linarith

/-! ## Section 1: Poisson Uniformization Weight, Mixed-Action Generator & Bellman Contraction -/

section PoissonUniformization

/-- Discrete discount factor induced by continuous-time discount rate `β > 0` under Poisson
clock rate `q > 0`: `λ(β, q) = β / (β + q)`. -/
def poissonWeight (β q : ℝ) : ℝ :=
  β / (β + q)

lemma poissonWeight_pos {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    0 < poissonWeight β q :=
  div_pos hb (by linarith)

lemma poissonWeight_lt_one {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    poissonWeight β q < 1 := by
  unfold poissonWeight
  rw [div_lt_one (by linarith)]
  linarith

lemma one_sub_poissonWeight {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    1 - poissonWeight β q = q / (β + q) := by
  unfold poissonWeight
  have hn : β + q ≠ 0 := by linarith
  field_simp [hn]
  ring

/-- Inverse threshold map: `β / (β + q) ≤ l₀` iff `β ≤ q * l₀ / (1 - l₀)` for `0 < l₀ < 1`. -/
theorem poissonWeight_le_iff {β q l₀ : ℝ} (hb : 0 < β) (hq : 0 < q) (hl1 : l₀ < 1) :
    poissonWeight β q ≤ l₀ ↔ β ≤ q * l₀ / (1 - l₀) := by
  unfold poissonWeight
  have hbq : 0 < β + q := by linarith
  have h1l : 0 < 1 - l₀ := sub_pos.mpr hl1
  rw [div_le_iff₀ hbq, le_div_iff₀ h1l]
  constructor <;> intro h <;> nlinarith

/-- Inverse map constructing the continuous-time discount rate `β(l, q) = q * l / (1 - l)`
corresponding to discrete discount factor `l ∈ (0, 1)`. -/
def clockRateOfDiscount (l q : ℝ) : ℝ :=
  q * l / (1 - l)

lemma clockRateOfDiscount_pos {l q : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hq : 0 < q) :
    0 < clockRateOfDiscount l q :=
  div_pos (mul_pos hq hl0) (sub_pos.mpr hl1)

lemma poissonWeight_clockRateOfDiscount {l q : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hq : 0 < q) :
    poissonWeight (clockRateOfDiscount l q) q = l := by
  unfold poissonWeight clockRateOfDiscount
  have h1l : 1 - l ≠ 0 := ne_of_gt (sub_pos.mpr hl1)
  have hq0 : q ≠ 0 := ne_of_gt hq
  field_simp [h1l, hq0]
  ring

lemma clockRateOfDiscount_poissonWeight {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    clockRateOfDiscount (poissonWeight β q) q = β := by
  unfold clockRateOfDiscount poissonWeight
  have hbq : β + q ≠ 0 := ne_of_gt (by linarith)
  have hq0 : q ≠ 0 := ne_of_gt hq
  field_simp [hbq, hq0]
  ring

/-- **Mixed-Action Uniformization Generator Equivalence:**
Under any joint action distribution `μ` at state `s`, the continuous-time generator equation
`β * v s = β * E_μ[r_i(s,·)] + q * (E_μ[E_{q(s,·)}[v]] - v s)` holds iff the discrete
`poissonWeight β q`-discounted Bellman equation holds. -/
theorem clockBellman_expect {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {A : S → I → Type}
    [∀ s i, Fintype (A s i)] (G : Game A) (i : I) (s : S)
    (μ : FinDist (JointAction A s)) (v : S → ℝ) {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    β * v s = β * μ.expect ((G.stageGame s).payoff i) +
        q * (μ.expect (fun a => (G.transition s a).expect v) - v s) ↔
      v s = poissonWeight β q * μ.expect ((G.stageGame s).payoff i) +
        (1 - poissonWeight β q) * μ.expect (fun a => (G.transition s a).expect v) := by
  unfold poissonWeight
  have hn : β + q ≠ 0 := by positivity
  field_simp [hn]
  constructor <;> intro h <;> linarith

/-- **Exact Poisson-Jump Kernel Normalization:**
For any jump rate `q ≥ 0` and time `t ≥ 0`, the Poisson jump-count probabilities
`exp(-q*t) * (q*t)^n / n!` are nonnegative and sum to `1`. -/
def poissonJumpPmf (q t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(q * t)) * (q * t) ^ n / (n.factorial : ℝ)

lemma poissonJumpPmf_nonneg {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ poissonJumpPmf q t n := by
  unfold poissonJumpPmf
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg hq ht) n))
    (Nat.cast_nonneg _)

theorem poissonJumpPmf_tsum_one (q t : ℝ) :
    ∑' n : ℕ, poissonJumpPmf q t n = 1 := by
  unfold poissonJumpPmf
  have hfactor :
      (fun n : ℕ => Real.exp (-(q * t)) * (q * t) ^ n / (n.factorial : ℝ)) =
        fun n : ℕ => Real.exp (-(q * t)) * ((q * t) ^ n / (n.factorial : ℝ)) := by
    funext n
    ring
  rw [hfactor, tsum_mul_left]
  have hexp : ∑' n : ℕ, (q * t) ^ n / (n.factorial : ℝ) = Real.exp (q * t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-! ## Section 2: Continuous-Time Poisson-Clock Uniform Equilibrium Transfer -/

/-- A continuous-time Poisson-clock discounted equilibrium payoff at clock rate `q > 0`:
for every `ε > 0`, there is a profile `σ` and continuous discount threshold `β₀ > 0` such that
for every `0 < β ≤ β₀`, the uniformized `poissonWeight β q`-discounted game delivers `v` within
`ε` (both on-path value accuracy and unilateral deviation regret). -/
def IsPoissonClockDiscountedEquilibriumPayoff {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (q : ℝ) (v : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (σ : Profile A) (β₀ : ℝ), 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β ≤ β₀ →
        G.Delivers (fun x => discounted x (poissonWeight β q)) v ε σ

/-- **Exact Transfer Between Continuous-Time Poisson-Clock Discounting and Discrete Discounting:**
For any positive Poisson clock rate `q > 0`, `v` is a vanishing-discount Poisson-clock
equilibrium payoff of `G` (as `β → 0⁺`) iff `v` is a vanishing-discount discrete equilibrium
payoff of `G` (as `l → 0⁺`). -/
theorem isPoissonClockDiscountedEquilibriumPayoff_iff_discrete
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) {q : ℝ} (hq : 0 < q) (v : S → I → ℝ) :
    IsPoissonClockDiscountedEquilibriumPayoff G q v ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (σ : Profile A) (l₀ : ℝ), 0 < l₀ ∧ l₀ < 1 ∧
          ∀ l : ℝ, 0 < l → l ≤ l₀ → G.Delivers (fun x => discounted x l) v ε σ := by
  constructor
  · intro hclock ε hε
    obtain ⟨σ, β₀, hβ₀, hdel⟩ := hclock ε hε
    refine ⟨σ, poissonWeight β₀ q, poissonWeight_pos hβ₀ hq, poissonWeight_lt_one hβ₀ hq,
      fun l hl0 hll => ?_⟩
    have hl1 : l < 1 := lt_of_le_of_lt hll (poissonWeight_lt_one hβ₀ hq)
    let β := clockRateOfDiscount l q
    have hβ_pos : 0 < β := clockRateOfDiscount_pos hl0 hl1 hq
    have hβ_le : β ≤ β₀ := by
      have h1 : poissonWeight β q ≤ poissonWeight β₀ q := by
        rwa [poissonWeight_clockRateOfDiscount hl0 hl1 hq]
      rw [poissonWeight_le_iff hβ_pos hq (poissonWeight_lt_one hβ₀ hq)] at h1
      have h2 := clockRateOfDiscount_poissonWeight hβ₀ hq
      unfold clockRateOfDiscount at h2
      linarith
    simpa [β, poissonWeight_clockRateOfDiscount hl0 hl1 hq] using hdel β hβ_pos hβ_le
  · intro hdisc ε hε
    obtain ⟨σ, l₀, hl0, hl1, hdel⟩ := hdisc ε hε
    refine ⟨σ, clockRateOfDiscount l₀ q, clockRateOfDiscount_pos hl0 hl1 hq,
      fun β hβ hβle => ?_⟩
    have hwl : poissonWeight β q ≤ l₀ :=
      (poissonWeight_le_iff hβ hq hl1).mpr hβle
    exact hdel (poissonWeight β q) (poissonWeight_pos hβ hq) hwl

/-- Every uniform equilibrium payoff of `G` is automatically a vanishing-discount Poisson-clock
equilibrium payoff at every clock rate `q > 0`. -/
theorem isPoissonClockDiscountedEquilibriumPayoff_of_uniform
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) {q : ℝ} (hq : 0 < q) (v : S → I → ℝ)
    (hunif : G.IsUniformEquilibriumPayoff v) :
    IsPoissonClockDiscountedEquilibriumPayoff G q v := by
  rw [isPoissonClockDiscountedEquilibriumPayoff_iff_discrete G hq v]
  intro ε hε
  obtain ⟨σ, _, l₀, _, hl0, hl1, _, hdisc⟩ := hunif ε hε
  exact ⟨σ, l₀, hl0, hl1, hdisc⟩

end PoissonUniformization

end Uniform.Phase12
