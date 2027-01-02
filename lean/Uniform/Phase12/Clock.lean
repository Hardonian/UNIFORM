/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Uniform.Phase11.Signal

/-! # Constant-rate Poisson uniformization and continuous-time equilibrium transfer -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory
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

/-! ## Section 3: Continuous-Time Measurable Poisson Path Laws & Finite-Horizon Transfer (`#9`) -/

section ContinuousTimePoissonPathLaws

/-- Summability of the Poisson jump-count PMF `poissonJumpPmf q t`. -/
lemma summable_poissonJumpPmf (q t : ℝ) : Summable (poissonJumpPmf q t) := by
  have h1 : Summable (fun n : ℕ => (q * t) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (q * t)
  have h2 := h1.mul_left (Real.exp (-(q * t)))
  refine h2.congr fun n => ?_
  unfold poissonJumpPmf
  ring

/-- Exact first moment of the Poisson jump count: `∑' k, poissonJumpPmf q T k * k = q * T`. -/
lemma poissonJumpPmf_mul_nat_shift (q t : ℝ) (m : ℕ) :
    poissonJumpPmf q t (m + 1) * ((m + 1 : ℕ) : ℝ) = (q * t) * poissonJumpPmf q t m := by
  unfold poissonJumpPmf
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  field_simp [hm]

lemma summable_poissonJumpPmf_mul_nat (q t : ℝ) :
    Summable (fun k : ℕ => poissonJumpPmf q t k * (k : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  have h := (summable_poissonJumpPmf q t).mul_left (q * t)
  refine h.congr fun m => (poissonJumpPmf_mul_nat_shift q t m).symm

theorem tsum_poissonJumpPmf_mul_nat (q t : ℝ) :
    ∑' k : ℕ, poissonJumpPmf q t k * (k : ℝ) = q * t := by
  rw [(summable_poissonJumpPmf_mul_nat q t).tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have hshift :
      (fun m : ℕ => poissonJumpPmf q t (m + 1) * ((m + 1 : ℕ) : ℝ)) =
        fun m : ℕ => (q * t) * poissonJumpPmf q t m := by
    funext m
    exact poissonJumpPmf_mul_nat_shift q t m
  rw [hshift, tsum_mul_left, poissonJumpPmf_tsum_one, mul_one]

/-- **Measurable Poisson Jump-Count Probability Measure on `ℕ`:**
The discrete probability measure on jump counts `ℕ` with density `poissonJumpPmf q t` against
counting measure `Measure.count`. -/
def poissonJumpMeasure (q t : ℝ) : Measure ℕ :=
  Measure.count.withDensity (fun n => ENNReal.ofReal (poissonJumpPmf q t n))

lemma poissonJumpMeasure_apply_singleton (q t : ℝ) (n : ℕ) :
    poissonJumpMeasure q t {n} = ENNReal.ofReal (poissonJumpPmf q t n) := by
  unfold poissonJumpMeasure
  have hs : MeasurableSet ({n} : Set ℕ) := MeasurableSet.of_discrete
  rw [withDensity_apply _ hs]
  simp [Measure.count_singleton']

theorem poissonJumpMeasure_isProbabilityMeasure {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    IsProbabilityMeasure (poissonJumpMeasure q t) := by
  refine ⟨?_⟩
  unfold poissonJumpMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count]
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonJumpPmf_nonneg hq ht) (summable_poissonJumpPmf q t)]
  rw [poissonJumpPmf_tsum_one, ENNReal.ofReal_one]

/-- Continuous-time expected flow of a discrete stream `x : ℕ → ℝ` observed at time `t` along a
rate-`q` Poisson jump clock: `poissonFlow x q t = ∑' n, poissonJumpPmf q t n * x n`. -/
def poissonFlow (x : ℕ → ℝ) (q t : ℝ) : ℝ :=
  ∑' n : ℕ, poissonJumpPmf q t n * x n

lemma summable_poissonJumpPmf_mul {x : ℕ → ℝ} {B : ℝ} (hx : ∀ n, |x n| ≤ B) (q t : ℝ) :
    Summable (fun n : ℕ => poissonJumpPmf q t n * x n) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (x 0)) (hx 0)
  have hdom :
      Summable (fun n : ℕ => Real.exp (-(q * t)) * ((|q * t| ^ n / (n.factorial : ℝ)) * B)) :=
    ((Real.summable_pow_div_factorial |q * t|).mul_right B).mul_left (Real.exp (-(q * t)))
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul]
  unfold poissonJumpPmf
  have hfac : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_pow, hfac]
  have hle :
      Real.exp (-(q * t)) * |q * t| ^ n / (n.factorial : ℝ) * |x n| ≤
        Real.exp (-(q * t)) * |q * t| ^ n / (n.factorial : ℝ) * B :=
    mul_le_mul_of_nonneg_left (hx n) (by positivity)
  linarith [show Real.exp (-(q * t)) * |q * t| ^ n / (n.factorial : ℝ) * B =
      Real.exp (-(q * t)) * ((|q * t| ^ n / (n.factorial : ℝ)) * B) by ring]

/-- **Exact Bochner Integral Representation of `poissonFlow`:**
For any bounded stream `x`, `poissonFlow x q t` equals the Bochner integral of `x` with respect
to the measurable Poisson probability measure `poissonJumpMeasure q t`. -/
theorem poissonFlow_eq_integral {x : ℕ → ℝ} {B : ℝ} (hx : ∀ n, |x n| ≤ B)
    {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ∫ n : ℕ, x n ∂(poissonJumpMeasure q t) = poissonFlow x q t := by
  have : IsProbabilityMeasure (poissonJumpMeasure q t) :=
    poissonJumpMeasure_isProbabilityMeasure hq ht
  have hint : Integrable x (poissonJumpMeasure q t) :=
    Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) B
      (Filter.Eventually.of_forall fun n => by simpa [Real.norm_eq_abs] using hx n)
  rw [integral_countable hint]
  unfold poissonFlow
  refine tsum_congr fun n => ?_
  rw [Measure.real, poissonJumpMeasure_apply_singleton,
    ENNReal.toReal_ofReal (poissonJumpPmf_nonneg hq ht n), smul_eq_mul]

lemma abs_poissonFlow_le {x : ℕ → ℝ} {B : ℝ} (hx : ∀ n, |x n| ≤ B)
    {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) :
    |poissonFlow x q t| ≤ B := by
  unfold poissonFlow
  have hB : 0 ≤ B := le_trans (abs_nonneg (x 0)) (hx 0)
  have hsum : Summable (fun n : ℕ => poissonJumpPmf q t n * B) :=
    (summable_poissonJumpPmf q t).mul_right B
  have habs := norm_tsum_le_tsum_norm (summable_poissonJumpPmf_mul hx q t).norm
  have hle :
      ∑' n : ℕ, ‖poissonJumpPmf q t n * x n‖ ≤ ∑' n : ℕ, poissonJumpPmf q t n * B := by
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_poissonJumpPmf_mul hx q t).norm hsum
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonJumpPmf_nonneg hq ht n)]
    exact mul_le_mul_of_nonneg_left (hx n) (poissonJumpPmf_nonneg hq ht n)
  rw [Real.norm_eq_abs] at habs
  have hrhs : ∑' n : ℕ, poissonJumpPmf q t n * B = B := by
    rw [tsum_mul_right, poissonJumpPmf_tsum_one, one_mul]
  linarith

private lemma hasDerivAt_poissonJumpPmf_zero (q t : ℝ) :
    HasDerivAt (fun s => poissonJumpPmf q s 0) (-q * poissonJumpPmf q t 0) t := by
  have hfn : (fun s => poissonJumpPmf q s 0) = fun s => Real.exp ((-q) * s) := by
    funext s
    unfold poissonJumpPmf
    simp [neg_mul]
  rw [hfn]
  have hlin : HasDerivAt (fun s => (-q) * s) (-q) t := by
    simpa using (hasDerivAt_id t).const_mul (-q)
  have hexp := hlin.exp
  convert hexp using 1
  unfold poissonJumpPmf
  simp [neg_mul, mul_comm]

private lemma hasDerivAt_poissonJumpPmf_succ (q t : ℝ) (m : ℕ) :
    HasDerivAt (fun s => poissonJumpPmf q s (m + 1))
      (q * poissonJumpPmf q t m - q * poissonJumpPmf q t (m + 1)) t := by
  have h1 : HasDerivAt (fun s => Real.exp (-(q * s))) (-q * Real.exp (-(q * t))) t := by
    have hfn : (fun s => Real.exp (-(q * s))) = fun s => Real.exp ((-q) * s) := by
      funext s; ring_nf
    rw [hfn]
    have hlin : HasDerivAt (fun s => (-q) * s) (-q) t := by
      simpa using (hasDerivAt_id t).const_mul (-q)
    convert hlin.exp using 1
    ring_nf
  have h2 : HasDerivAt (fun s => (q * s) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (q * t) ^ m * q) t := by
    have hlin : HasDerivAt (fun s => q * s) q t := by
      simpa using (hasDerivAt_id t).const_mul q
    have hpow := hlin.pow (m + 1)
    convert hpow using 1
    push_cast
    ring
  have hprod := (h1.mul h2).div_const (((m + 1).factorial : ℕ) : ℝ)
  have hfn :
      (fun x => ((fun s => Real.exp (-(q * s))) * fun s => (q * s) ^ (m + 1)) x /
          (((m + 1).factorial : ℕ) : ℝ)) =
        fun s => poissonJumpPmf q s (m + 1) := by
    funext s; rfl
  rw [hfn] at hprod
  convert hprod using 1
  unfold poissonJumpPmf
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  field_simp [hm]
  ring

private lemma hasDerivAt_poissonPartialSum (q t : ℝ) :
    ∀ n : ℕ, HasDerivAt (fun s => ∑ k ∈ Finset.range (n + 1), poissonJumpPmf q s k)
      (-q * poissonJumpPmf q t n) t
  | 0 => by
    simpa using hasDerivAt_poissonJumpPmf_zero q t
  | n + 1 => by
    have hih := hasDerivAt_poissonPartialSum q t n
    have hsucc := hasDerivAt_poissonJumpPmf_succ q t n
    have hadd := hih.add hsucc
    have hfn :
        ((fun s => ∑ k ∈ Finset.range (n + 1), poissonJumpPmf q s k) +
            fun s => poissonJumpPmf q s (n + 1)) =
          fun s => ∑ k ∈ Finset.range (n + 1 + 1), poissonJumpPmf q s k := by
      funext s
      simp only [Pi.add_apply]
      exact (Finset.sum_range_succ (fun k => poissonJumpPmf q s k) (n + 1)).symm
    rw [hfn] at hadd
    convert hadd using 1
    ring

private lemma continuous_poissonJumpPmf (q : ℝ) (n : ℕ) :
    Continuous (fun t => poissonJumpPmf q t n) := by
  unfold poissonJumpPmf
  fun_prop

/-- Exact integral of each Poisson jump probability over `[0, T]`:
`q * ∫ t in Set.Ioc 0 T, poissonJumpPmf q t n = ∑' k, if n < k then poissonJumpPmf q T k else 0`. -/
theorem integral_poissonJumpPmf_eq_tail {q T : ℝ} (hq : 0 < q) (hT : 0 ≤ T) (n : ℕ) :
    q * ∫ t in Set.Ioc (0 : ℝ) T, poissonJumpPmf q t n =
      ∑' k : ℕ, if n < k then poissonJumpPmf q T k else 0 := by
  have hint_eq :
      ∫ t in Set.Ioc (0 : ℝ) T, poissonJumpPmf q t n =
        ∫ t in (0 : ℝ)..T, poissonJumpPmf q t n :=
    (intervalIntegral.integral_of_le hT).symm
  rw [hint_eq]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => ∑ k ∈ Finset.range (n + 1), poissonJumpPmf q s k)
    (f' := fun s => -q * poissonJumpPmf q s n)
    (fun s _ => hasDerivAt_poissonPartialSum q s n)
    (((continuous_poissonJumpPmf q n).const_mul (-q)).intervalIntegrable 0 T)
  have h0 : ∑ k ∈ Finset.range (n + 1), poissonJumpPmf q 0 k = 1 := by
    rw [Finset.sum_eq_single 0]
    · unfold poissonJumpPmf; simp
    · intro k _ hk
      unfold poissonJumpPmf
      rw [mul_zero, zero_pow hk, mul_zero, zero_div]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  rw [h0, intervalIntegral.integral_const_mul] at hftc
  have hqint :
      q * ∫ t in (0 : ℝ)..T, poissonJumpPmf q t n =
        1 - ∑ k ∈ Finset.range (n + 1), poissonJumpPmf q T k := by
    linarith
  rw [hqint]
  have hsplit := (summable_poissonJumpPmf q T).sum_add_tsum_nat_add (n + 1)
  rw [poissonJumpPmf_tsum_one] at hsplit
  have htail :
      1 - ∑ k ∈ Finset.range (n + 1), poissonJumpPmf q T k =
        ∑' m : ℕ, poissonJumpPmf q T (m + (n + 1)) := by
    linarith
  rw [htail]
  have hsum_ite :
      Summable (fun k : ℕ => if n < k then poissonJumpPmf q T k else 0) := by
    refine Summable.of_norm_bounded (summable_poissonJumpPmf q T) fun k => ?_
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) hT k)]
    · rw [norm_zero]
      exact poissonJumpPmf_nonneg (le_of_lt hq) hT k
  have hsplit2 := hsum_ite.sum_add_tsum_nat_add (n + 1)
  have hzero_prefix :
      ∑ k ∈ Finset.range (n + 1), (if n < k then poissonJumpPmf q T k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hle : ¬ n < k := not_lt.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [ite_eq_right hle]
  rw [hzero_prefix, zero_add] at hsplit2
  rw [← hsplit2]
  refine tsum_congr fun m => ?_
  have hlt : n < m + (n + 1) := by omega
  rw [ite_eq_left hlt]

/-- Continuous-time finite-horizon sample-path average of a discrete stream `x : ℕ → ℝ` over
`[0, T]` under a rate-`q` Poisson jump clock:
`(1 / (q * T)) * ∑' k, poissonJumpPmf q T k * (∑ n ∈ Finset.range k, x n)`. -/
def poissonTimeAvg (x : ℕ → ℝ) (q T : ℝ) : ℝ :=
  (1 / (q * T)) * ∑' k : ℕ, poissonJumpPmf q T k * (∑ n ∈ Finset.range k, x n)

lemma summable_poissonJumpPmf_mul_range_sum {x : ℕ → ℝ} {B : ℝ} (hx : ∀ n, |x n| ≤ B)
    {q T : ℝ} (hq : 0 ≤ q) (hT : 0 ≤ T) :
    Summable (fun k : ℕ => poissonJumpPmf q T k * (∑ n ∈ Finset.range k, x n)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (x 0)) (hx 0)
  have hdom : Summable (fun k : ℕ => (poissonJumpPmf q T k * (k : ℝ)) * B) :=
    (summable_poissonJumpPmf_mul_nat q T).mul_right B
  refine Summable.of_norm_bounded hdom fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonJumpPmf_nonneg hq hT k)]
  have hsum_le : |∑ n ∈ Finset.range k, x n| ≤ (k : ℝ) * B := by
    calc
      |∑ n ∈ Finset.range k, x n| ≤ ∑ n ∈ Finset.range k, |x n| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range k, B := Finset.sum_le_sum fun n _ => hx n
      _ = (k : ℝ) * B := by simp
  calc
    poissonJumpPmf q T k * |∑ n ∈ Finset.range k, x n|
        ≤ poissonJumpPmf q T k * ((k : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum_le (poissonJumpPmf_nonneg hq hT k)
    _ = (poissonJumpPmf q T k * (k : ℝ)) * B := by ring

/-- **Exact Continuous-Time Finite-Horizon Bochner Integral Identity (`#9` Core Theorem):**
For any bounded stream `x : ℕ → ℝ`, clock rate `q > 0`, and horizon `T > 0`, the time average
over `[0, T]` of the measurable Poisson-law Bochner integral `∫ n, x n ∂(poissonJumpMeasure q t)`
equals `poissonTimeAvg x q T` identically. -/
theorem continuousTime_avg_integral_eq_poissonTimeAvg {x : ℕ → ℝ} {B : ℝ} (hx : ∀ n, |x n| ≤ B)
    {q T : ℝ} (hq : 0 < q) (hT : 0 < T) :
    (1 / T) * ∫ t in Set.Ioc (0 : ℝ) T, (∫ n : ℕ, x n ∂(poissonJumpMeasure q t)) =
      poissonTimeAvg x q T := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (x 0)) (hx 0)
  have hcongr :
      ∫ t in Set.Ioc (0 : ℝ) T, (∫ n : ℕ, x n ∂(poissonJumpMeasure q t)) =
        ∫ t in Set.Ioc (0 : ℝ) T, poissonFlow x q t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    exact poissonFlow_eq_integral hx (le_of_lt hq) (le_of_lt ht.1)
  rw [hcongr]
  have hswap_int :
      ∫ t in Set.Ioc (0 : ℝ) T, poissonFlow x q t =
        ∑' n : ℕ, ∫ t in Set.Ioc (0 : ℝ) T, (poissonJumpPmf q t n * x n) := by
    unfold poissonFlow
    refine integral_tsum (fun n => ?_) ?_
    · exact ((continuous_poissonJumpPmf q n).mul continuous_const).aestronglyMeasurable
    · have hle : ∀ n : ℕ,
          ∫⁻ t in Set.Ioc (0 : ℝ) T, ‖poissonJumpPmf q t n * x n‖ₑ ≤
            ENNReal.ofReal (T * ((q * T) ^ n / (n.factorial : ℝ) * B)) := by
        intro n
        calc
          ∫⁻ t in Set.Ioc (0 : ℝ) T, ‖poissonJumpPmf q t n * x n‖ₑ
              ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) T,
                  ENNReal.ofReal ((q * T) ^ n / (n.factorial : ℝ) * B) := by
                refine setLIntegral_mono_ae (by fun_prop)
                  (Filter.Eventually.of_forall fun t ht => ?_)
                rw [Real.eNorm_eq_ofReal_abs, abs_mul,
                  abs_of_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt ht.1) n)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hpmf_le : poissonJumpPmf q t n ≤ (q * T) ^ n / (n.factorial : ℝ) := by
                  unfold poissonJumpPmf
                  have hexp : Real.exp (-(q * t)) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
                  have hqt : (q * t) ^ n ≤ (q * T) ^ n :=
                    pow_le_pow_left₀ (by nlinarith [ht.1]) (by nlinarith [ht.2]) n
                  have hnum : Real.exp (-(q * t)) * (q * t) ^ n ≤ (q * T) ^ n := by
                    calc
                      Real.exp (-(q * t)) * (q * t) ^ n ≤ 1 * (q * T) ^ n :=
                        mul_le_mul hexp hqt (pow_nonneg (by nlinarith [ht.1]) n) zero_le_one
                      _ = (q * T) ^ n := one_mul _
                  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
                exact mul_le_mul hpmf_le (hx n) (abs_nonneg _) (by positivity)
          _ = ENNReal.ofReal ((q * T) ^ n / (n.factorial : ℝ) * B) *
                volume (Set.Ioc (0 : ℝ) T) := setLIntegral_const _ _
          _ = ENNReal.ofReal (T * ((q * T) ^ n / (n.factorial : ℝ) * B)) := by
                rw [Real.volume_Ioc, sub_zero, mul_comm, ENNReal.ofReal_mul (le_of_lt hT)]
      have htsum_le :
          ∑' n : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) T, ‖poissonJumpPmf q t n * x n‖ₑ ≤
            ∑' n : ℕ, ENNReal.ofReal (T * ((q * T) ^ n / (n.factorial : ℝ) * B)) :=
        tsum_le_tsum hle
      have hfin :
          ∑' n : ℕ, ENNReal.ofReal (T * ((q * T) ^ n / (n.factorial : ℝ) * B)) < ⊤ := by
        have hsumR : Summable (fun n : ℕ => T * ((q * T) ^ n / (n.factorial : ℝ) * B)) :=
          ((Real.summable_pow_div_factorial (q * T)).mul_right B).mul_left T
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumR]
        exact ENNReal.ofReal_lt_top
      exact ne_of_lt (lt_of_le_of_lt htsum_le hfin)
  rw [hswap_int]
  have hterm : ∀ n : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) T, (poissonJumpPmf q t n * x n) =
        (1 / q) * ∑' k : ℕ, (if n < k then poissonJumpPmf q T k * x n else 0) := by
    intro n
    rw [integral_mul_const]
    have hq_int := integral_poissonJumpPmf_eq_tail hq (le_of_lt hT) n
    have hq_ne : q ≠ 0 := ne_of_gt hq
    have hval :
        ∫ t in Set.Ioc (0 : ℝ) T, poissonJumpPmf q t n =
          (1 / q) * ∑' k : ℕ, if n < k then poissonJumpPmf q T k else 0 := by
      field_simp [hq_ne]
      linarith
    rw [hval, mul_assoc, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun k => ?_
    split_ifs <;> ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  let f : ℕ → ℕ → ℝ := fun n k => if n < k then poissonJumpPmf q T k * x n else 0
  have hprod_sum : Summable (Function.uncurry f) := by
    have hnorm : Summable (fun p : ℕ × ℕ => ‖Function.uncurry f p‖) := by
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      refine ⟨fun n => ?_, ?_⟩
      · refine Summable.of_norm_bounded ((summable_poissonJumpPmf q T).mul_right B) fun k => ?_
        dsimp only [Function.uncurry, f]
        rw [norm_norm]
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)]
          exact mul_le_mul_of_nonneg_left (hx n)
            (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)
        · rw [norm_zero]
          exact mul_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k) hB
      · have hcomm_le : ∀ n : ℕ,
            ∑' k : ℕ, ‖f n k‖ ≤
              (∑' k : ℕ, if n < k then poissonJumpPmf q T k else 0) * B := by
          intro n
          rw [← tsum_mul_right]
          refine Summable.tsum_le_tsum (fun k => ?_) ?_ ?_
          · dsimp only [f]
            split_ifs
            · rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)]
              exact mul_le_mul_of_nonneg_left (hx n)
                (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)
            · simp
          · refine Summable.of_norm_bounded ((summable_poissonJumpPmf q T).mul_right B) fun k => ?_
            dsimp only [f]
            rw [norm_norm]
            split_ifs
            · rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)]
              exact mul_le_mul_of_nonneg_left (hx n)
                (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)
            · rw [norm_zero]
              exact mul_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k) hB
          · refine Summable.of_norm_bounded ((summable_poissonJumpPmf q T).mul_right B) fun k => ?_
            split_ifs
            · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
                (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k) hB)]
            · rw [zero_mul, norm_zero]
              exact mul_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k) hB
        have htail_sum : Summable (fun n : ℕ =>
            (∑' k : ℕ, if n < k then poissonJumpPmf q T k else 0) * B) := by
          have hsub : Summable (fun n : ℕ =>
              ∑' k : ℕ, if n < k then poissonJumpPmf q T k else 0) := by
            have hg_swap : Summable (fun p : ℕ × ℕ =>
                if p.2 < p.1 then poissonJumpPmf q T p.1 else 0) := by
              rw [summable_prod_of_nonneg (fun p => by
                split_ifs
                · exact poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) p.1
                · exact le_rfl)]
              refine ⟨fun k => ?_, ?_⟩
              · refine summable_of_ne_finset_zero (s := Finset.range k) fun n hn => ?_
                have hge : ¬ n < k := by
                  simpa [Finset.mem_range] using hn
                exact ite_eq_right hge
              · have hfin_k : ∀ k : ℕ,
                    (∑' n : ℕ, if n < k then poissonJumpPmf q T k else 0) =
                      poissonJumpPmf q T k * (k : ℝ) := by
                  intro k
                  rw [tsum_eq_sum (s := Finset.range k) (fun n hn => by
                    have hge : ¬ n < k := by simpa [Finset.mem_range] using hn
                    exact ite_eq_right hge)]
                  have hcon :
                      ∑ n ∈ Finset.range k, (if n < k then poissonJumpPmf q T k else 0) =
                        ∑ _n ∈ Finset.range k, poissonJumpPmf q T k :=
                    Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
                  rw [hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
                simp_rw [hfin_k]
                exact summable_poissonJumpPmf_mul_nat q T
            have hg : Summable (fun p : ℕ × ℕ =>
                if p.1 < p.2 then poissonJumpPmf q T p.2 else 0) := by
              have hcomp := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_swap
              exact hcomp
            exact (summable_prod_of_nonneg (fun p => by
              split_ifs
              · exact poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) p.2
              · exact le_rfl)).mp hg |>.2
          exact hsub.mul_right B
        exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
          hcomm_le htail_sum
    exact hnorm.of_norm
  have hcomm := Summable.tsum_comm' hprod_sum
    (fun n => by
      refine Summable.of_norm_bounded ((summable_poissonJumpPmf q T).mul_right B) fun k => ?_
      dsimp only [f]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)]
        exact mul_le_mul_of_nonneg_left (hx n)
          (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)
      · rw [norm_zero]
        exact mul_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k) hB)
    (fun k => by
      refine summable_of_ne_finset_zero (s := Finset.range k) fun n hn => ?_
      dsimp only [f]
      have hge : ¬ n < k := by simpa [Finset.mem_range] using hn
      exact ite_eq_right hge)
  change (1 / T) * ((1 / q) * ∑' n : ℕ, ∑' k : ℕ, f n k) = poissonTimeAvg x q T
  rw [← hcomm]
  have hinner : ∀ k : ℕ,
      (∑' n : ℕ, f n k) = poissonJumpPmf q T k * (∑ n ∈ Finset.range k, x n) := by
    intro k
    rw [tsum_eq_sum (s := Finset.range k) (fun n hn => by
      dsimp only [f]
      have hge : ¬ n < k := by simpa [Finset.mem_range] using hn
      exact ite_eq_right hge)]
    have hcon :
        ∑ n ∈ Finset.range k, f n k = ∑ n ∈ Finset.range k, poissonJumpPmf q T k * x n :=
      Finset.sum_congr rfl fun n hn => by
        dsimp only [f]
        exact ite_eq_left (Finset.mem_range.mp hn)
    rw [hcon, ← Finset.mul_sum]
  simp_rw [hinner]
  unfold poissonTimeAvg
  ring

/-- Linearity of `poissonTimeAvg` under subtraction of bounded streams. -/
lemma poissonTimeAvg_sub {x y : ℕ → ℝ} {Bx By : ℝ}
    (hx : ∀ n, |x n| ≤ Bx) (hy : ∀ n, |y n| ≤ By)
    {q T : ℝ} (hq : 0 < q) (hT : 0 < T) :
    poissonTimeAvg (fun n => y n - x n) q T =
      poissonTimeAvg y q T - poissonTimeAvg x q T := by
  unfold poissonTimeAvg
  have hsum_y := summable_poissonJumpPmf_mul_range_sum hy (le_of_lt hq) (le_of_lt hT)
  have hsum_x := summable_poissonJumpPmf_mul_range_sum hx (le_of_lt hq) (le_of_lt hT)
  have hfn :
      (fun k : ℕ => poissonJumpPmf q T k * (∑ n ∈ Finset.range k, (y n - x n))) =
        fun k : ℕ =>
          poissonJumpPmf q T k * (∑ n ∈ Finset.range k, y n) -
            poissonJumpPmf q T k * (∑ n ∈ Finset.range k, x n) := by
    funext k
    rw [Finset.sum_sub_distrib, mul_sub]
  rw [hfn, hsum_y.tsum_sub hsum_x]
  ring

/-- **Quantitative Continuous-Time Finite-Horizon Delivery Bound:**
If a stream `x : ℕ → ℝ` bounded by `B` satisfies `|average x k - v| ≤ ε` for all `k ≥ K₀`,
then its continuous-time Poisson-clock finite-horizon average over `[0, T]` satisfies
`|poissonTimeAvg x q T - v| ≤ ε + K₀ * (B + |v|) / (q * T)`. -/
theorem abs_poissonTimeAvg_sub_le_of_cesaro {x : ℕ → ℝ} {B v ε : ℝ} {K₀ : ℕ}
    (hx : ∀ n, |x n| ≤ B) (hε : 0 ≤ ε)
    (hces : ∀ k ≥ K₀, |average x k - v| ≤ ε)
    {q T : ℝ} (hq : 0 < q) (hT : 0 < T) :
    |poissonTimeAvg x q T - v| ≤ ε + (K₀ : ℝ) * (B + |v|) / (q * T) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (x 0)) (hx 0)
  have hqT : 0 < q * T := mul_pos hq hT
  have hsum_x := summable_poissonJumpPmf_mul_range_sum hx (le_of_lt hq) (le_of_lt hT)
  have hsum_v : Summable (fun k : ℕ => poissonJumpPmf q T k * ((k : ℝ) * v)) := by
    have h := (summable_poissonJumpPmf_mul_nat q T).mul_right v
    refine h.congr fun k => by ring
  have htsum_v : ∑' k : ℕ, poissonJumpPmf q T k * ((k : ℝ) * v) = (q * T) * v := by
    have hfn :
        (fun k : ℕ => poissonJumpPmf q T k * ((k : ℝ) * v)) =
          fun k : ℕ => (poissonJumpPmf q T k * (k : ℝ)) * v := by
      funext k; ring
    rw [hfn, tsum_mul_right, tsum_poissonJumpPmf_mul_nat]
  have hdiff :
      poissonTimeAvg x q T - v =
        (1 / (q * T)) *
          ∑' k : ℕ, poissonJumpPmf q T k * ((∑ n ∈ Finset.range k, x n) - (k : ℝ) * v) := by
    unfold poissonTimeAvg
    have hsub := hsum_x.tsum_sub hsum_v
    have hfn :
        (fun k : ℕ => poissonJumpPmf q T k * (∑ n ∈ Finset.range k, x n) -
            poissonJumpPmf q T k * ((k : ℝ) * v)) =
          fun k : ℕ => poissonJumpPmf q T k * ((∑ n ∈ Finset.range k, x n) - (k : ℝ) * v) := by
      funext k; ring
    rw [← hfn, hsub, htsum_v]
    field_simp [ne_of_gt hqT]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  have hpw : ∀ k : ℕ,
      |∑ n ∈ Finset.range k, x n - (k : ℝ) * v| ≤ (K₀ : ℝ) * (B + |v|) + (k : ℝ) * ε := by
    intro k
    by_cases hk : K₀ ≤ k
    · by_cases hk0 : k = 0
      · subst hk0
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
        positivity
      · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have h1 := hces k hk
        unfold average at h1
        have heq :
            (∑ n ∈ Finset.range k, x n) - (k : ℝ) * v =
              (k : ℝ) * ((∑ n ∈ Finset.range k, x n) / (k : ℝ) - v) := by
          field_simp [ne_of_gt hkpos]
        rw [heq, abs_mul, abs_of_nonneg (le_of_lt hkpos)]
        have h2 : (k : ℝ) * |(∑ n ∈ Finset.range k, x n) / (k : ℝ) - v| ≤ (k : ℝ) * ε :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hkpos)
        have h3 : 0 ≤ (K₀ : ℝ) * (B + |v|) := by positivity
        linarith
    · have hklt : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (le_of_lt (not_le.mp hk))
      have hsum_bd : |∑ n ∈ Finset.range k, x n - (k : ℝ) * v| ≤ (k : ℝ) * (B + |v|) := by
        have hrewrite : (∑ n ∈ Finset.range k, x n) - (k : ℝ) * v =
            ∑ n ∈ Finset.range k, (x n - v) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hrewrite]
        calc
          |∑ n ∈ Finset.range k, (x n - v)| ≤ ∑ n ∈ Finset.range k, |x n - v| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.range k, (B + |v|) := Finset.sum_le_sum fun n _ => by
              calc |x n - v| ≤ |x n| + |v| := abs_sub _ _
                _ ≤ B + |v| := add_le_add (hx n) le_rfl
          _ = (k : ℝ) * (B + |v|) := by simp; ring
      have hleK : (k : ℝ) * (B + |v|) ≤ (K₀ : ℝ) * (B + |v|) :=
        mul_le_mul_of_nonneg_right hklt (by positivity)
      have hkε : 0 ≤ (k : ℝ) * ε := by positivity
      linarith
  have hdom : Summable (fun k : ℕ =>
      poissonJumpPmf q T k * ((K₀ : ℝ) * (B + |v|) + (k : ℝ) * ε)) := by
    have h1 := (summable_poissonJumpPmf q T).mul_right ((K₀ : ℝ) * (B + |v|))
    have h2 := (summable_poissonJumpPmf_mul_nat q T).mul_right ε
    refine (h1.add h2).congr fun k => by ring
  have hsum_diff : Summable (fun k : ℕ =>
      poissonJumpPmf q T k * ((∑ n ∈ Finset.range k, x n) - (k : ℝ) * v)) := by
    have hfn :
        (fun k : ℕ => poissonJumpPmf q T k * (∑ n ∈ Finset.range k, x n) -
            poissonJumpPmf q T k * ((k : ℝ) * v)) =
          fun k : ℕ => poissonJumpPmf q T k * ((∑ n ∈ Finset.range k, x n) - (k : ℝ) * v) := by
      funext k; ring
    rw [← hfn]
    exact hsum_x.sub hsum_v
  have habs := norm_tsum_le_tsum_norm hsum_diff.norm
  rw [Real.norm_eq_abs] at habs
  have htsum_bd :
      ∑' k : ℕ, ‖poissonJumpPmf q T k * ((∑ n ∈ Finset.range k, x n) - (k : ℝ) * v)‖ ≤
        ∑' k : ℕ, poissonJumpPmf q T k * ((K₀ : ℝ) * (B + |v|) + (k : ℝ) * ε) := by
    refine Summable.tsum_le_tsum (fun k => ?_) hsum_diff.norm hdom
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)]
    exact mul_le_mul_of_nonneg_left (hpw k)
      (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k)
  have hdom_eval :
      ∑' k : ℕ, poissonJumpPmf q T k * ((K₀ : ℝ) * (B + |v|) + (k : ℝ) * ε) =
        (K₀ : ℝ) * (B + |v|) + (q * T) * ε := by
    have h1 := (summable_poissonJumpPmf q T).mul_right ((K₀ : ℝ) * (B + |v|))
    have h2 := (summable_poissonJumpPmf_mul_nat q T).mul_right ε
    have hfn :
        (fun k : ℕ => poissonJumpPmf q T k * ((K₀ : ℝ) * (B + |v|) + (k : ℝ) * ε)) =
          fun k : ℕ =>
            poissonJumpPmf q T k * ((K₀ : ℝ) * (B + |v|)) +
              (poissonJumpPmf q T k * (k : ℝ)) * ε := by
      funext k; ring
    rw [hfn, h1.tsum_add h2, tsum_mul_right, poissonJumpPmf_tsum_one, one_mul,
      tsum_mul_right, tsum_poissonJumpPmf_mul_nat]
  have hmul_le :
      (1 / (q * T)) *
        |∑' k : ℕ, poissonJumpPmf q T k * ((∑ n ∈ Finset.range k, x n) - (k : ℝ) * v)| ≤
        (1 / (q * T)) * ((K₀ : ℝ) * (B + |v|) + (q * T) * ε) :=
    mul_le_mul_of_nonneg_left (le_trans habs (by linarith)) (by positivity)
  calc
    (1 / (q * T)) *
        |∑' k : ℕ, poissonJumpPmf q T k * ((∑ n ∈ Finset.range k, x n) - (k : ℝ) * v)|
        ≤ (1 / (q * T)) * ((K₀ : ℝ) * (B + |v|) + (q * T) * ε) := hmul_le
    _ = ε + (K₀ : ℝ) * (B + |v|) / (q * T) := by
        field_simp [ne_of_gt hqT]
        ring

/-- **Quantitative Continuous-Time Finite-Horizon Upper-Deviation Bound:**
If a stream `z : ℕ → ℝ` bounded by `B` satisfies `average z k ≤ ε` for all `k ≥ K₀`, then
`poissonTimeAvg z q T ≤ ε + K₀ * B / (q * T)`. -/
theorem poissonTimeAvg_le_of_cesaro_le {z : ℕ → ℝ} {B ε : ℝ} {K₀ : ℕ}
    (hz : ∀ n, |z n| ≤ B) (hε : 0 ≤ ε)
    (hces : ∀ k ≥ K₀, average z k ≤ ε)
    {q T : ℝ} (hq : 0 < q) (hT : 0 < T) :
    poissonTimeAvg z q T ≤ ε + (K₀ : ℝ) * B / (q * T) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (z 0)) (hz 0)
  have hqT : 0 < q * T := mul_pos hq hT
  have hsum_z := summable_poissonJumpPmf_mul_range_sum hz (le_of_lt hq) (le_of_lt hT)
  have hpw : ∀ k : ℕ, ∑ n ∈ Finset.range k, z n ≤ (K₀ : ℝ) * B + (k : ℝ) * ε := by
    intro k
    by_cases hk : K₀ ≤ k
    · by_cases hk0 : k = 0
      · subst hk0
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
        positivity
      · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have h1 := hces k hk
        unfold average at h1
        have h2 : ∑ n ∈ Finset.range k, z n ≤ ε * (k : ℝ) := (div_le_iff₀ hkpos).mp h1
        have h3 : 0 ≤ (K₀ : ℝ) * B := by positivity
        linarith
    · have hklt : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (le_of_lt (not_le.mp hk))
      have hsum_bd : ∑ n ∈ Finset.range k, z n ≤ (k : ℝ) * B := by
        calc
          ∑ n ∈ Finset.range k, z n ≤ ∑ n ∈ Finset.range k, |z n| :=
            Finset.sum_le_sum fun n _ => le_abs_self _
          _ ≤ ∑ _n ∈ Finset.range k, B := Finset.sum_le_sum fun n _ => hz n
          _ = (k : ℝ) * B := by simp
      have hleK : (k : ℝ) * B ≤ (K₀ : ℝ) * B := mul_le_mul_of_nonneg_right hklt hB
      have hkε : 0 ≤ (k : ℝ) * ε := by positivity
      linarith
  have hdom : Summable (fun k : ℕ =>
      poissonJumpPmf q T k * ((K₀ : ℝ) * B + (k : ℝ) * ε)) := by
    have h1 := (summable_poissonJumpPmf q T).mul_right ((K₀ : ℝ) * B)
    have h2 := (summable_poissonJumpPmf_mul_nat q T).mul_right ε
    refine (h1.add h2).congr fun k => by ring
  have htsum_le :
      ∑' k : ℕ, poissonJumpPmf q T k * (∑ n ∈ Finset.range k, z n) ≤
        ∑' k : ℕ, poissonJumpPmf q T k * ((K₀ : ℝ) * B + (k : ℝ) * ε) :=
    Summable.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (hpw k)
        (poissonJumpPmf_nonneg (le_of_lt hq) (le_of_lt hT) k))
      hsum_z hdom
  have hdom_eval :
      ∑' k : ℕ, poissonJumpPmf q T k * ((K₀ : ℝ) * B + (k : ℝ) * ε) =
        (K₀ : ℝ) * B + (q * T) * ε := by
    have h1 := (summable_poissonJumpPmf q T).mul_right ((K₀ : ℝ) * B)
    have h2 := (summable_poissonJumpPmf_mul_nat q T).mul_right ε
    have hfn :
        (fun k : ℕ => poissonJumpPmf q T k * ((K₀ : ℝ) * B + (k : ℝ) * ε)) =
          fun k : ℕ =>
            poissonJumpPmf q T k * ((K₀ : ℝ) * B) +
              (poissonJumpPmf q T k * (k : ℝ)) * ε := by
      funext k; ring
    rw [hfn, h1.tsum_add h2, tsum_mul_right, poissonJumpPmf_tsum_one, one_mul,
      tsum_mul_right, tsum_poissonJumpPmf_mul_nat]
  unfold poissonTimeAvg
  calc
    (1 / (q * T)) * ∑' k : ℕ, poissonJumpPmf q T k * (∑ n ∈ Finset.range k, z n)
        ≤ (1 / (q * T)) * ((K₀ : ℝ) * B + (q * T) * ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε + (K₀ : ℝ) * B / (q * T) := by
        field_simp [ne_of_gt hqT]
        ring

/-- **Continuous-Time Poisson-Clock Uniform Equilibrium Payoff (`#9` Capstone Definition):**
A payoff vector `v : S → I → ℝ` is a continuous-time Poisson-clock uniform equilibrium payoff of
`G` at clock rate `q > 0` if for every `ε > 0`, a single profile `σ` delivers `v` within `ε`
simultaneously for:
1. EVERY continuous-time finite horizon `T ≥ T₀`, evaluated by the exact Bochner integral
   `(1 / T) * ∫ t in Set.Ioc 0 T, ∫ n, (x n) ∂(poissonJumpMeasure q t)`, AND
2. EVERY continuous-time discount rate `0 < β ≤ β₀`, evaluated by
   `discounted x (poissonWeight β q)`. -/
def IsPoissonClockUniformEquilibriumPayoff {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (q : ℝ) (v : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (σ : Profile A) (T₀ β₀ : ℝ), 0 < T₀ ∧ 0 < β₀ ∧
      (∀ T : ℝ, T₀ ≤ T →
        G.Delivers
          (fun x => (1 / T) *
            ∫ t in Set.Ioc (0 : ℝ) T, (∫ n : ℕ, x n ∂(poissonJumpMeasure q t)))
          v ε σ) ∧
      (∀ β : ℝ, 0 < β → β ≤ β₀ →
        G.Delivers (fun x => discounted x (poissonWeight β q)) v ε σ)

/-- **Full Continuous-Time Poisson-Clock Uniform Equilibrium Transfer (`#9` Capstone Theorem):**
Every discrete-time uniform equilibrium payoff `v` of `G` is a continuous-time Poisson-clock
uniform equilibrium payoff of `G` at every positive clock rate `q > 0` — simultaneously in both
continuous-time finite-horizon Bochner-integral averages (`T ≥ T₀`) and vanishing-rate continuous
discounting (`0 < β ≤ β₀`)! -/
theorem isPoissonClockUniformEquilibriumPayoff_of_uniform
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) {q : ℝ} (hq : 0 < q) (v : S → I → ℝ)
    (hunif : G.IsUniformEquilibriumPayoff v) :
    IsPoissonClockUniformEquilibriumPayoff G q v := by
  intro ε hε
  obtain ⟨σ, N, l₀, hNpos, hl0, hl1, havg, hdisc⟩ := hunif (ε / 2) (by linarith)
  let V : ℝ := ∑ s : S, ∑ i : I, |v s i|
  have hV_ge : ∀ s i, |v s i| ≤ V := by
    intro s i
    have h1 : |v s i| ≤ ∑ j : I, |v s j| :=
      Finset.single_le_sum (f := fun j => |v s j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ j : I, |v s j| ≤ ∑ t : S, ∑ j : I, |v t j| :=
      Finset.single_le_sum (f := fun t => ∑ j : I, |v t j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    exact le_trans h1 h2
  have hV_nn : 0 ≤ V :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_nn : 0 ≤ G.payoffBound := G.payoffBound_nonneg
  let M : ℝ := 2 * G.payoffBound + V + 1
  have hM_pos : 0 < M := by positivity
  let T₀ : ℝ := 2 * (N : ℝ) * M / (q * ε)
  have hT₀_pos : 0 < T₀ := by
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    positivity
  let β₀ : ℝ := clockRateOfDiscount l₀ q
  have hβ₀_pos : 0 < β₀ := clockRateOfDiscount_pos hl0 hl1 hq
  refine ⟨σ, T₀, β₀, hT₀_pos, hβ₀_pos, ?_, ?_⟩
  · intro T hTge
    have hTpos : 0 < T := lt_of_lt_of_le hT₀_pos hTge
    rw [G.delivers_iff]
    intro s i
    have hT_bound : (N : ℝ) * M / (q * T) ≤ ε / 2 := by
      have hqT : 0 < q * T := mul_pos hq hTpos
      rw [div_le_iff₀ hqT]
      have h1 : 2 * (N : ℝ) * M ≤ (q * ε) * T := by
        have hqε : 0 < q * ε := mul_pos hq hε
        have h := (div_le_iff₀ hqε).mp hTge
        linarith
      linarith
    have hx_bd : ∀ n, |G.stream s σ i n| ≤ G.payoffBound :=
      G.abs_stream_le_payoffBound s σ i
    have hint_eq := continuousTime_avg_integral_eq_poissonTimeAvg hx_bd hq hTpos
    refine ⟨?_, ?_⟩
    · rw [hint_eq]
      have hces : ∀ k ≥ N, |average (G.stream s σ i) k - v s i| ≤ ε / 2 := fun k hk =>
        ((G.delivers_iff _ v (ε / 2) σ).mp (havg k hk) s i).1
      have hbd := abs_poissonTimeAvg_sub_le_of_cesaro hx_bd (by linarith) hces hq hTpos
      have hBM : G.payoffBound + |v s i| ≤ M := by
        have hv := hV_ge s i
        dsimp only [M]
        linarith
      have hN_le : (N : ℝ) * (G.payoffBound + |v s i|) / (q * T) ≤ (N : ℝ) * M / (q * T) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBM (Nat.cast_nonneg N)) (by positivity)
      linarith
    · intro τ
      have hy_bd : ∀ n, |G.stream s (Function.update σ i τ) i n| ≤ G.payoffBound :=
        G.abs_stream_le_payoffBound s (Function.update σ i τ) i
      rw [hint_eq, continuousTime_avg_integral_eq_poissonTimeAvg hy_bd hq hTpos]
      have hz_bd : ∀ n, |G.stream s (Function.update σ i τ) i n - G.stream s σ i n| ≤
          2 * G.payoffBound := fun n => by
        calc
          |G.stream s (Function.update σ i τ) i n - G.stream s σ i n|
              ≤ |G.stream s (Function.update σ i τ) i n| + |G.stream s σ i n| := abs_sub _ _
          _ ≤ G.payoffBound + G.payoffBound := add_le_add (hy_bd n) (hx_bd n)
          _ = 2 * G.payoffBound := by ring
      have hces_dev : ∀ k ≥ N,
          average (fun n => G.stream s (Function.update σ i τ) i n - G.stream s σ i n) k ≤
            ε / 2 := by
        intro k hk
        have hdev := ((G.delivers_iff _ v (ε / 2) σ).mp (havg k hk) s i).2 τ
        unfold average
        rw [Finset.sum_sub_distrib, sub_div]
        unfold average at hdev
        linarith
      have hbd := poissonTimeAvg_le_of_cesaro_le hz_bd (by linarith) hces_dev hq hTpos
      rw [poissonTimeAvg_sub hx_bd hy_bd hq hTpos] at hbd
      have h2BM : 2 * G.payoffBound ≤ M := by
        dsimp only [M]
        linarith
      have hN_le : (N : ℝ) * (2 * G.payoffBound) / (q * T) ≤ (N : ℝ) * M / (q * T) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2BM (Nat.cast_nonneg N)) (by positivity)
      linarith
  · intro β hβ hβle
    have hwl : poissonWeight β q ≤ l₀ :=
      (poissonWeight_le_iff hβ hq hl1).mpr hβle
    have hdel := hdisc (poissonWeight β q) (poissonWeight_pos hβ hq) hwl
    rw [G.delivers_iff] at hdel ⊢
    intro s i
    refine ⟨by linarith [(hdel s i).1], fun τ => by linarith [(hdel s i).2 τ]⟩

end ContinuousTimePoissonPathLaws

end Uniform.Phase12
