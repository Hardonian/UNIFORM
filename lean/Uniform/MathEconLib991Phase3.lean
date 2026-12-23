/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# MathEconLib #991 Phase 3 analysis foundations

Additive boundedness, scaling, Abel/Cesàro, and continuation lemmas for the
`Uniform.MathEconLib991` adapter. Everything here is sequence-level or adapter-level;
the existing exporter and certificate modules are unchanged.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.MathEconLib991

universe u v w

/-! ## L1: expectation and boundedness helpers -/

namespace FinDist

variable {α : Type u} [Fintype α]

/-- Expectation commutes with multiplication by a scalar. -/
lemma expect_mul_const (d : FinDist α) (c : ℝ) (f : α → ℝ) :
    d.expect (fun a => c * f a) = c * d.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Expectation is unchanged when the integrand changes pointwise. -/
lemma expect_congr (d : FinDist α) {f g : α → ℝ} (h : ∀ a, f a = g a) :
    d.expect f = d.expect g := by
  unfold expect
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

/-- Two finite distributions with equal mass functions have equal expectations. -/
lemma expect_eq_of_pmf_eq {d₁ d₂ : FinDist α} (h : ∀ a, d₁.pmf a = d₂.pmf a)
    (f : α → ℝ) : d₁.expect f = d₂.expect f := by
  unfold expect
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

end FinDist

/-- The Cesàro average commutes with scalar multiplication. -/
lemma average_const_mul (c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    average (fun t => c * x t) n = c * average x n := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The normalized discounted sum commutes with scalar multiplication. -/
lemma discounted_const_mul (c l : ℝ) (x : ℕ → ℝ) :
    discounted (fun t => c * x t) l = c * discounted x l := by
  unfold discounted
  calc ∑' t : ℕ, l * (1 - l) ^ t * (c * x t)
      = ∑' t : ℕ, c * (l * (1 - l) ^ t * x t) := by
        congr 1
        funext t
        ring
    _ = c * ∑' t : ℕ, l * (1 - l) ^ t * x t := tsum_mul_left

/-- Cesàro averages of uniformly bounded sequences are bounded for positive lengths. -/
lemma average_abs_le {x : ℕ → ℝ} {B : ℝ} (hx : ∀ t, |x t| ≤ B)
    {n : ℕ} (hn : 1 ≤ n) : |average x n| ≤ B := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  unfold average
  rw [abs_div, abs_of_pos hnpos]
  have hsum : |∑ t ∈ range n, x t| ≤ ∑ t ∈ range n, |x t| :=
    Finset.abs_sum_le_sum_abs _ _
  have hbound : (∑ t ∈ range n, |x t|) ≤ ∑ _t ∈ range n, B := by
    exact Finset.sum_le_sum fun t _ => hx t
  have hbound' : (∑ _t ∈ range n, B) = (n : ℝ) * B := by simp
  calc |∑ t ∈ range n, x t| / (n : ℝ)
      ≤ (∑ t ∈ range n, |x t|) / (n : ℝ) := by
        exact div_le_div_of_nonneg_right hsum (le_of_lt hnpos)
    _ ≤ ((n : ℝ) * B) / (n : ℝ) := by
        rw [← hbound']
        exact div_le_div_of_nonneg_right hbound (le_of_lt hnpos)
    _ = B := by
        field_simp [ne_of_gt hnpos]

/-- Discounted weights for `0 < l < 1` are summable. -/
lemma summable_discounted_weights {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    Summable (fun t : ℕ => l * (1 - l) ^ t) := by
  have hr0 : 0 ≤ 1 - l := le_of_lt (sub_pos.mpr hl1)
  have hr1 : 1 - l < 1 := by linarith
  exact (summable_geometric_of_lt_one hr0 hr1).mul_left l

/-- Bounded streams are summable against discounted weights. -/
lemma discounted_summable {x : ℕ → ℝ} {B l : ℝ}
    (hx : ∀ t, |x t| ≤ B) (hl0 : 0 < l) (hl1 : l < 1) :
    Summable (fun t : ℕ => l * (1 - l) ^ t * x t) := by
  have hr0 : 0 ≤ 1 - l := le_of_lt (sub_pos.mpr hl1)
  have hr1 : 1 - l < 1 := by linarith
  have hw : Summable (fun t : ℕ => l * (1 - l) ^ t * B) := by
    have hgeom := summable_geometric_of_lt_one hr0 hr1
    exact (hgeom.mul_left l).mul_right B
  refine Summable.of_norm_bounded hw ?_
  intro t
  have hlt : 0 ≤ l * (1 - l) ^ t :=
    mul_nonneg (le_of_lt hl0) (pow_nonneg hr0 t)
  calc ‖l * (1 - l) ^ t * x t‖ = |l * (1 - l) ^ t * x t| := Real.norm_eq_abs _
    _ = l * (1 - l) ^ t * |x t| := by
        rw [abs_mul, abs_of_nonneg hlt]
    _ ≤ l * (1 - l) ^ t * B := by
        exact mul_le_mul_of_nonneg_left (hx t) hlt

/-- Normalized discounted sums of uniformly bounded streams are bounded. -/
lemma discounted_abs_le {x : ℕ → ℝ} {B l : ℝ} (hx : ∀ t, |x t| ≤ B)
    (hl0 : 0 < l) (hl1 : l < 1) : |discounted x l| ≤ B := by
  have hr0 : 0 ≤ 1 - l := le_of_lt (sub_pos.mpr hl1)
  have hr1 : 1 - l < 1 := by linarith
  have hsum : Summable (fun t : ℕ => l * (1 - l) ^ t * x t) :=
    discounted_summable hx hl0 hl1
  have hw : Summable (fun t : ℕ => l * (1 - l) ^ t * B) := by
    have hgeom := summable_geometric_of_lt_one hr0 hr1
    exact (hgeom.mul_left l).mul_right B
  have hterm : ∀ t : ℕ, ‖l * (1 - l) ^ t * x t‖ = l * (1 - l) ^ t * |x t| := by
    intro t
    have hlt : 0 ≤ l * (1 - l) ^ t :=
      mul_nonneg (le_of_lt hl0) (pow_nonneg hr0 t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlt]
  have habsTerm : ∀ t : ℕ, |l * (1 - l) ^ t * x t| = l * (1 - l) ^ t * |x t| := by
    intro t
    have hlt : 0 ≤ l * (1 - l) ^ t :=
      mul_nonneg (le_of_lt hl0) (pow_nonneg hr0 t)
    rw [abs_mul, abs_of_nonneg hlt]
  have hsumAbs : Summable (fun t : ℕ => l * (1 - l) ^ t * |x t|) := by
    simpa only [habsTerm] using hsum.abs
  have hbound : ∑' t : ℕ, l * (1 - l) ^ t * |x t| ≤
      ∑' t : ℕ, l * (1 - l) ^ t * B := by
    refine Summable.tsum_le_tsum ?_ hsumAbs hw
    intro t
    have hlt : 0 ≤ l * (1 - l) ^ t :=
      mul_nonneg (le_of_lt hl0) (pow_nonneg hr0 t)
    exact mul_le_mul_of_nonneg_left (hx t) hlt
  have habs : |discounted x l| ≤ ∑' t : ℕ, l * (1 - l) ^ t * |x t| := by
    have hsumNorm : Summable (fun t : ℕ => ‖l * (1 - l) ^ t * x t‖) := by
      simpa only [hterm] using hsumAbs
    have hnorm := norm_tsum_le_tsum_norm (f := fun t : ℕ => l * (1 - l) ^ t * x t) hsumNorm
    simpa only [discounted, Real.norm_eq_abs, hterm] using hnorm
  have hgeomBound : ∑' t : ℕ, l * (1 - l) ^ t * B = B := by
    have hrewrite : (fun t : ℕ => l * (1 - l) ^ t * B) =
        fun t : ℕ => (l * B) * (1 - l) ^ t := by
      funext t
      ring
    rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have hne : (1 - (1 - l)) = l := by ring
    rw [hne]
    field_simp [ne_of_gt hl0]
  calc |discounted x l| ≤ ∑' t : ℕ, l * (1 - l) ^ t * |x t| := habs
    _ ≤ ∑' t : ℕ, l * (1 - l) ^ t * B := hbound
    _ = B := hgeomBound

namespace Game

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)]

/-- Scale every stage payoff of a stochastic game by a real factor, preserving transitions. -/
def scale (G : Game A) (c : ℝ) : Game A where
  transition := G.transition
  stageGame s :=
    { payoff i a := c * (G.stageGame s).payoff i a }

/-- Scaling stage payoffs scales every expected stage reward by the same factor. -/
theorem stage_scale (G : Game A) (c : ℝ) (σ : Profile A) (i : I) (t : ℕ) (h : History A)
    (s : S) : (G.scale c).stage σ i t h s = c * G.stage σ i t h s := by
  induction t generalizing h s with
  | zero =>
      simp only [stage, Game.scale]
      rw [FinDist.expect_mul_const]
  | succ n ih =>
      change (jointLaw σ h s).expect (fun a =>
          (G.transition s a).expect fun s' => (G.scale c).stage σ i n (⟨s, a⟩ :: h) s') =
        c * (jointLaw σ h s).expect (fun a =>
          (G.transition s a).expect fun s' => G.stage σ i n (⟨s, a⟩ :: h) s')
      have h1 : ∀ a : JointAction A s,
          (G.transition s a).expect (fun s' => (G.scale c).stage σ i n (⟨s, a⟩ :: h) s') =
            c * (G.transition s a).expect (fun s' => G.stage σ i n (⟨s, a⟩ :: h) s') := by
        intro a
        rw [FinDist.expect_congr (G.transition s a) (fun s' => ih (⟨s, a⟩ :: h) s')]
        rw [FinDist.expect_mul_const]
      rw [FinDist.expect_congr (jointLaw σ h s) (fun a => h1 a)]
      rw [FinDist.expect_mul_const]

/-- Scaling stage payoffs scales the payoff stream by the same factor. -/
theorem stream_scale (G : Game A) (c : ℝ) (s : S) (σ : Profile A) (i : I) (t : ℕ) :
    (G.scale c).stream s σ i t = c * G.stream s σ i t := by
  unfold stream
  exact G.stage_scale c σ i t [] s

/-- Every Cesàro average of a player's stream is bounded by the derived payoff bound. -/
theorem abs_average_stream_le_payoffBound (G : Game A) (s : S) (σ : Profile A) (i : I)
    {n : ℕ} (hn : 1 ≤ n) :
    |average (G.stream s σ i) n| ≤ G.payoffBound :=
  average_abs_le (fun t => G.abs_stream_le_payoffBound s σ i t) hn

/-- Every normalized discounted stream payoff is bounded by the derived payoff bound. -/
theorem abs_discounted_stream_le_payoffBound (G : Game A) (s : S) (σ : Profile A) (i : I)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    |discounted (G.stream s σ i) l| ≤ G.payoffBound :=
  discounted_abs_le (fun t => G.abs_stream_le_payoffBound s σ i t) hl0 hl1

/-- A witness for `ε₁` witnesses the same payoff at every larger tolerance. -/
theorem Delivers.mono_eps (G : Game A) {E : (ℕ → ℝ) → ℝ} {v : S → I → ℝ}
    {ε₁ ε₂ : ℝ} {σ : Profile A} (hε : ε₁ ≤ ε₂) (hd : G.Delivers E v ε₁ σ) :
    G.Delivers E v ε₂ σ := by
  intro s
  refine ⟨fun i => le_trans ((hd s).1 i) hε, ?_⟩
  refine ⟨(hd s).2.valid, ?_⟩
  intro i τ hdev
  have hmain := (hd s).2.deviation_le i τ hdev
  linarith

/-- Positive payoff scaling transports `Delivers` for a positively homogeneous evaluator. -/
theorem Delivers.scale (G : Game A) {c : ℝ} (hc : 0 < c) {E : (ℕ → ℝ) → ℝ}
    (hE : ∀ x : ℕ → ℝ, E (fun t => c * x t) = c * E x)
    {v : S → I → ℝ} {ε : ℝ} {σ : Profile A} (hd : G.Delivers E v ε σ) :
    (G.scale c).Delivers E (fun s i => c * v s i) (c * ε) σ := by
  rw [delivers_iff] at hd ⊢
  intro s i
  have h1 := (hd s i).1
  have h2 := (hd s i).2
  constructor
  · have hstream : (G.scale c).stream s σ i = fun t => c * G.stream s σ i t :=
      funext fun t => G.stream_scale c s σ i t
    rw [hstream, hE]
    calc |c * E (G.stream s σ i) - c * v s i|
        = c * |E (G.stream s σ i) - v s i| := by
          rw [← mul_sub, abs_mul, abs_of_pos hc]
      _ ≤ c * ε := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
  · intro τ
    have h2τ := h2 τ
    have hstream : (G.scale c).stream s (Function.update σ i τ) i =
        fun t => c * G.stream s (Function.update σ i τ) i t :=
      funext fun t => G.stream_scale c s (Function.update σ i τ) i t
    have hstream0 : (G.scale c).stream s σ i = fun t => c * G.stream s σ i t :=
      funext fun t => G.stream_scale c s σ i t
    rw [hstream, hstream0, hE, hE]
    calc c * E (G.stream s (Function.update σ i τ) i)
        ≤ c * (E (G.stream s σ i) + ε) := mul_le_mul_of_nonneg_left h2τ (le_of_lt hc)
      _ = c * E (G.stream s σ i) + c * ε := by ring

/-- Positive payoff scaling transports Cesàro `Delivers` witnesses. -/
theorem delivers_scale_average (G : Game A) {c : ℝ} (hc : 0 < c)
    {v : S → I → ℝ} {ε : ℝ} {σ : Profile A} {n : ℕ}
    (hd : G.Delivers (fun x => average x n) v ε σ) :
    (G.scale c).Delivers (fun x => average x n) (fun s i => c * v s i) (c * ε) σ :=
  Delivers.scale G hc (fun x => average_const_mul c x n) hd

/-- Positive payoff scaling transports discounted `Delivers` witnesses. -/
theorem delivers_scale_discounted (G : Game A) {c : ℝ} (hc : 0 < c)
    {v : S → I → ℝ} {ε : ℝ} {σ : Profile A} {l : ℝ}
    (hd : G.Delivers (fun x => discounted x l) v ε σ) :
    (G.scale c).Delivers (fun x => discounted x l) (fun s i => c * v s i) (c * ε) σ :=
  Delivers.scale G hc (fun x => discounted_const_mul c l x) hd

/-- Positive payoff scaling transports uniform-equilibrium payoff witnesses. -/
theorem IsUniformEquilibriumPayoff.scale (G : Game A) {c : ℝ} (hc : 0 < c)
    {v : S → I → ℝ} (hv : G.IsUniformEquilibriumPayoff v) :
    (G.scale c).IsUniformEquilibriumPayoff (fun s i => c * v s i) := by
  intro ε hε
  have hεc : 0 < ε / c := div_pos hε hc
  obtain ⟨σ, N, l₀, hNpos, hl0pos, hl0lt, havg, hdisc⟩ := hv (ε / c) hεc
  have hcne : c ≠ 0 := ne_of_gt hc
  have hscaleTol : c * (ε / c) = ε := by field_simp [hcne]
  refine ⟨σ, N, l₀, hNpos, hl0pos, hl0lt, ?_, ?_⟩
  · intro n hn
    have h := G.delivers_scale_average hc (havg n hn)
    simpa [hscaleTol] using h
  · intro l hlpos hll0
    have h := G.delivers_scale_discounted hc (l := l) (hdisc l hlpos hll0)
    simpa [hscaleTol] using h

end Game

/-! ## L2: sequence-only Abel / Cesàro bridge -/

/-- Partial sums of a real sequence. -/
def prefixSum (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ t ∈ range n, x t

lemma prefixSum_zero (x : ℕ → ℝ) : prefixSum x 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_succ (x : ℕ → ℝ) (n : ℕ) :
    prefixSum x (n + 1) = prefixSum x n + x n := by
  simp [prefixSum, Finset.sum_range_succ]

/-- Cesàro averages subtract pointwise. -/
lemma average_sub (x y : ℕ → ℝ) (n : ℕ) :
    average x n - average y n = average (fun t => x t - y t) n := by
  unfold average
  rw [div_sub_div_same, Finset.sum_sub_distrib]

/-- Discounted sums subtract pointwise when both series are summable. -/
lemma discounted_sub {x y : ℕ → ℝ} {l : ℝ}
    (hx : Summable fun t : ℕ => l * (1 - l) ^ t * x t)
    (hy : Summable fun t : ℕ => l * (1 - l) ^ t * y t) :
    discounted (fun t => x t - y t) l = discounted x l - discounted y l := by
  unfold discounted
  have hrewrite : (fun t : ℕ => l * (1 - l) ^ t * (x t - y t)) =
      fun t : ℕ => (l * (1 - l) ^ t * x t) - (l * (1 - l) ^ t * y t) := by
    funext t
    ring
  rw [hrewrite]
  exact hx.tsum_sub hy

/-- Weighted bounded sequences are summable against a geometric factor. -/
lemma summable_pow_mul_of_abs_le {x : ℕ → ℝ} {B r : ℝ}
    (hx : ∀ t, |x t| ≤ B) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun t : ℕ => r ^ t * x t := by
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have hw : Summable fun t : ℕ => r ^ t * B := hgeom.mul_right B
  refine Summable.of_norm_bounded hw ?_
  intro t
  have hpow : 0 ≤ r ^ t := pow_nonneg hr0 t
  calc ‖r ^ t * x t‖ = |r ^ t * x t| := Real.norm_eq_abs _
    _ = r ^ t * |x t| := by rw [abs_mul, abs_of_nonneg hpow]
    _ ≤ r ^ t * B := mul_le_mul_of_nonneg_left (hx t) hpow

lemma summable_pow_mul_nat {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun t : ℕ => (t : ℝ) * r ^ t := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := r) hnorm

lemma summable_pow_mul_linear {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun t : ℕ => r ^ t * ((t : ℝ) + 1) := by
  have hlin := summable_pow_mul_nat hr0 hr1
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have hadd : Summable fun t : ℕ => r ^ t + (t : ℝ) * r ^ t := hgeom.add hlin
  refine Summable.congr hadd ?_
  intro t
  ring

/-- Weighted partial sums of a linearly bounded sequence are summable. -/
lemma summable_weighted_prefixSum {S : ℕ → ℝ} {C r : ℝ}
    (hS : ∀ n, |S n| ≤ C * (n : ℝ)) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun t : ℕ => r ^ t * S (t + 1) := by
  have hlin := summable_pow_mul_linear hr0 hr1
  have hw : Summable fun t : ℕ => C * (r ^ t * ((t : ℝ) + 1)) := hlin.mul_left C
  refine Summable.of_norm_bounded hw ?_
  intro t
  have hpow : 0 ≤ r ^ t := pow_nonneg hr0 t
  have hSt : |S (t + 1)| ≤ C * (((t + 1 : ℕ) : ℝ)) := hS (t + 1)
  have hcast : (((t + 1 : ℕ) : ℝ)) = (t : ℝ) + 1 := by norm_num
  calc ‖r ^ t * S (t + 1)‖ = |r ^ t * S (t + 1)| := Real.norm_eq_abs _
    _ = r ^ t * |S (t + 1)| := by rw [abs_mul, abs_of_nonneg hpow]
    _ ≤ r ^ t * (C * ((t : ℝ) + 1)) := by
        rw [hcast] at hSt
        exact mul_le_mul_of_nonneg_left hSt hpow
    _ = C * (r ^ t * ((t : ℝ) + 1)) := by ring

lemma summable_weighted_prefixSum_zero {S : ℕ → ℝ} {C r : ℝ}
    (hS : ∀ n, |S n| ≤ C * (n : ℝ)) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun t : ℕ => r ^ t * S t := by
  have hlin := summable_pow_mul_nat hr0 hr1
  have hw : Summable fun t : ℕ => C * ((t : ℝ) * r ^ t) := hlin.mul_left C
  refine Summable.of_norm_bounded hw ?_
  intro t
  have hpow : 0 ≤ r ^ t := pow_nonneg hr0 t
  have hSt : |S t| ≤ C * (t : ℝ) := hS t
  calc ‖r ^ t * S t‖ = |r ^ t * S t| := Real.norm_eq_abs _
    _ = r ^ t * |S t| := by rw [abs_mul, abs_of_nonneg hpow]
    _ ≤ r ^ t * (C * (t : ℝ)) := mul_le_mul_of_nonneg_left hSt hpow
    _ = C * ((t : ℝ) * r ^ t) := by ring

lemma tsum_pow_mul_linear {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' t : ℕ, r ^ t * ((t : ℝ) + 1) = (1 - r)⁻¹ ^ 2 := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have hlin : Summable fun t : ℕ => (t : ℝ) * r ^ t :=
    summable_pow_mul_nat hr0 hr1
  calc ∑' t : ℕ, r ^ t * ((t : ℝ) + 1)
      = ∑' t : ℕ, (r ^ t + (t : ℝ) * r ^ t) := by
        congr 1
        funext t
        ring
    _ = ∑' t : ℕ, r ^ t + ∑' t : ℕ, (t : ℝ) * r ^ t := hgeom.tsum_add hlin
    _ = (1 - r)⁻¹ + r / (1 - r) ^ 2 := by
        rw [tsum_geometric_of_lt_one hr0 hr1, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
    _ = (1 - r)⁻¹ ^ 2 := by
        have hne : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
        field_simp [hne]
        ring

/-- Summability-by-parts identity: `discounted d l = l^2 * ∑ r^t * prefixSum d (t+1)`. -/
lemma discounted_eq_l_sq_tsum_prefixSum {d : ℕ → ℝ} {B l : ℝ}
    (hd : ∀ t, |d t| ≤ B) (hl0 : 0 < l) (hl1 : l < 1) :
    discounted d l = l ^ 2 * ∑' t : ℕ, (1 - l) ^ t * prefixSum d (t + 1) := by
  let r : ℝ := 1 - l
  have hr0 : 0 ≤ r := le_of_lt (sub_pos.mpr hl1)
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hS : ∀ n, |prefixSum d n| ≤ B * (n : ℝ) := by
    intro n
    unfold prefixSum
    calc |∑ t ∈ range n, d t| ≤ ∑ t ∈ range n, |d t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range n, B := Finset.sum_le_sum fun t _ => hd t
      _ = B * (n : ℝ) := by simp [mul_comm]
  have hsumf : Summable fun t : ℕ => r ^ t * d t :=
    summable_pow_mul_of_abs_le hd hr0 hr1
  have hsumT : Summable fun t : ℕ => r ^ t * prefixSum d (t + 1) :=
    summable_weighted_prefixSum hS hr0 hr1
  have hsumU : Summable fun t : ℕ => r ^ t * prefixSum d t :=
    summable_weighted_prefixSum_zero hS hr0 hr1
  have hU : ∑' t : ℕ, r ^ t * prefixSum d t =
      r * ∑' t : ℕ, r ^ t * prefixSum d (t + 1) := by
    rw [hsumU.tsum_eq_zero_add]
    have hf0 : r ^ 0 * prefixSum d 0 = 0 := by simp [prefixSum]
    rw [hf0, zero_add]
    calc ∑' t : ℕ, r ^ (t + 1) * prefixSum d (t + 1)
        = ∑' t : ℕ, r * (r ^ t * prefixSum d (t + 1)) := by
          congr 1
          funext t
          rw [pow_succ]
          ring
      _ = r * ∑' t : ℕ, r ^ t * prefixSum d (t + 1) := tsum_mul_left
  have hTUV : ∑' t : ℕ, r ^ t * prefixSum d (t + 1) =
      (∑' t : ℕ, r ^ t * prefixSum d t) + (∑' t : ℕ, r ^ t * d t) := by
    have hsplit : (fun t : ℕ => r ^ t * prefixSum d (t + 1)) =
        fun t : ℕ => (r ^ t * prefixSum d t) + (r ^ t * d t) := by
      funext t
      rw [prefixSum_succ]
      ring
    rw [hsplit, hsumU.tsum_add hsumf]
  have hV : ∑' t : ℕ, r ^ t * d t =
      l * ∑' t : ℕ, r ^ t * prefixSum d (t + 1) := by
    have hsub : ∑' t : ℕ, r ^ t * d t =
        (∑' t : ℕ, r ^ t * prefixSum d (t + 1)) -
          (∑' t : ℕ, r ^ t * prefixSum d t) := by
      rw [hTUV]
      ring
    rw [hsub, hU]
    dsimp [r]
    ring
  have hdisc : discounted d l = l * ∑' t : ℕ, r ^ t * d t := by
    unfold discounted
    have hrewrite : (fun t : ℕ => l * (1 - l) ^ t * d t) =
        fun t : ℕ => l * (r ^ t * d t) := by
      funext t
      dsimp [r]
      ring
    rw [hrewrite, tsum_mul_left]
  rw [hdisc, hV]
  dsimp [r]
  ring

/-- Abel summation by parts: Cesàro average inequalities transfer to all sufficiently small
normalized discounted weights. -/
theorem abel_avg_to_disc_l0 {B e : ℝ} {N : ℕ}
    (hB : 0 ≤ B) (he : 0 < e) (hN : 1 ≤ N) :
    let l₀ : ℝ := min (1 / 2) (e / (4 * ((2 * B) * (N : ℝ) ^ 2 + 1)))
    0 < l₀ ∧ l₀ < 1 ∧
      ∀ {u w : ℕ → ℝ}, (∀ t, |u t| ≤ B) → (∀ t, |w t| ≤ B) →
        (∀ n ≥ N, average u n ≤ average w n + e) →
        ∀ l : ℝ, 0 < l → l ≤ l₀ → discounted u l ≤ discounted w l + 2 * e := by
  let l₀ : ℝ := min (1 / 2) (e / (4 * ((2 * B) * (N : ℝ) ^ 2 + 1)))
  have hB2 : 0 ≤ 2 * B := by linarith
  have hdenpos : 0 < 4 * ((2 * B) * (N : ℝ) ^ 2 + 1) := by
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have : 0 ≤ (2 * B) * (N : ℝ) ^ 2 := mul_nonneg hB2 (sq_nonneg _)
    linarith
  have hl0pos : 0 < l₀ := by
    dsimp [l₀]
    exact lt_min (by norm_num) (div_pos he hdenpos)
  have hl0lt : l₀ < 1 := by
    have hle : l₀ ≤ 1 / 2 := min_le_left _ _
    linarith
  refine ⟨hl0pos, hl0lt, ?_⟩
  intro u w hu hw havg l hl0 hl_le
  let d : ℕ → ℝ := fun t => u t - w t
  have hd_bound : ∀ t, |d t| ≤ 2 * B := by
    intro t
    calc |u t - w t| ≤ |u t| + |w t| := abs_sub (u t) (w t)
      _ ≤ B + B := add_le_add (hu t) (hw t)
      _ = 2 * B := by ring
  have hB2 : 0 ≤ 2 * B := by linarith
  have hS_abs : ∀ n, |prefixSum d n| ≤ (2 * B) * (n : ℝ) := by
    intro n
    unfold prefixSum
    calc |∑ t ∈ range n, d t| ≤ ∑ t ∈ range n, |d t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range n, (2 * B) := Finset.sum_le_sum fun t _ => hd_bound t
      _ = (2 * B) * (n : ℝ) := by simp [mul_comm]
  have hS_avg : ∀ n ≥ N, prefixSum d n ≤ (n : ℝ) * e := by
    intro n hn
    have hN0 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
    have hn0 : 0 < n := lt_of_lt_of_le hN0 hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hdiff : average d n = average u n - average w n := by
      rw [← average_sub]
    have hle : average d n ≤ e := by
      rw [hdiff]
      have h := havg n hn
      linarith
    have hdiv : prefixSum d n / (n : ℝ) ≤ e := by
      simpa [average, prefixSum] using hle
    have hmul := (div_le_iff₀ hnpos).mp hdiv
    simpa [mul_comm] using hmul
  have hl_half : l ≤ 1 / 2 := le_trans hl_le (min_le_left _ _)
  have hl_small : l ≤ e / (4 * ((2 * B) * (N : ℝ) ^ 2 + 1)) :=
    le_trans hl_le (min_le_right _ _)
  have hl1 : l < 1 := lt_of_le_of_lt hl_half (by norm_num)
  have hr0 : 0 ≤ 1 - l := le_of_lt (sub_pos.mpr hl1)
  have hr1 : 1 - l < 1 := by linarith
  have hsumu : Summable fun t : ℕ => l * (1 - l) ^ t * u t :=
    discounted_summable hu hl0 hl1
  have hsumw : Summable fun t : ℕ => l * (1 - l) ^ t * w t :=
    discounted_summable hw hl0 hl1
  have hdiff_disc : discounted d l = discounted u l - discounted w l :=
    discounted_sub hsumu hsumw
  suffices hbound : discounted d l ≤ 2 * e by
    rw [hdiff_disc] at hbound
    linarith
  have hident := discounted_eq_l_sq_tsum_prefixSum (d := d) (B := 2 * B) hd_bound hl0 hl1
  rw [hident]
  have hsumT : Summable fun t : ℕ => (1 - l) ^ t * prefixSum d (t + 1) :=
    summable_weighted_prefixSum hS_abs hr0 hr1
  -- Split T into finite prefix and tail at N-1.
  have hsplit : ∑' t : ℕ, (1 - l) ^ t * prefixSum d (t + 1) =
      (∑ t ∈ range (N - 1), (1 - l) ^ t * prefixSum d (t + 1)) +
        ∑' i : ℕ, (1 - l) ^ (i + (N - 1)) * prefixSum d (i + (N - 1) + 1) := by
    have h := hsumT.sum_add_tsum_nat_add (N - 1)
    exact h.symm
  have hprefix : ∑ t ∈ range (N - 1), (1 - l) ^ t * prefixSum d (t + 1) ≤
      (2 * B) * (N : ℝ) ^ 2 := by
    have hterm : ∀ t ∈ range (N - 1),
        (1 - l) ^ t * prefixSum d (t + 1) ≤ (2 * B) * (N : ℝ) := by
      intro t ht
      have htlt : t < N - 1 := Finset.mem_range.mp ht
      have htle : t + 1 ≤ N := by omega
      have hpow : 0 ≤ (1 - l) ^ t := pow_nonneg hr0 t
      have hpowle : (1 - l) ^ t ≤ 1 := pow_le_one₀ hr0 (le_of_lt hr1)
      have hSle : prefixSum d (t + 1) ≤ (2 * B) * (((t + 1 : ℕ) : ℝ)) := by
        exact le_trans (le_abs_self _) (hS_abs (t + 1))
      have htcast : (((t + 1 : ℕ) : ℝ)) ≤ (N : ℝ) := by exact_mod_cast htle
      have hSleN : prefixSum d (t + 1) ≤ (2 * B) * (N : ℝ) := by
        calc prefixSum d (t + 1) ≤ (2 * B) * (((t + 1 : ℕ) : ℝ)) := hSle
          _ ≤ (2 * B) * (N : ℝ) := mul_le_mul_of_nonneg_left htcast hB2
      have hRnn : 0 ≤ (2 * B) * (N : ℝ) := by
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
        exact mul_nonneg hB2 hNnn
      calc (1 - l) ^ t * prefixSum d (t + 1)
          ≤ (1 - l) ^ t * ((2 * B) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hSleN hpow
        _ ≤ 1 * ((2 * B) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hpowle hRnn
        _ = (2 * B) * (N : ℝ) := one_mul _
    have hsum := Finset.sum_le_sum hterm
    have hconst : ∑ _t ∈ range (N - 1), ((2 * B) * (N : ℝ)) =
        (((N - 1 : ℕ) : ℝ)) * ((2 * B) * (N : ℝ)) := by simp
    have hNcast : (((N - 1 : ℕ) : ℝ)) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hRnn : 0 ≤ (2 * B) * (N : ℝ) := by
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      exact mul_nonneg hB2 hNnn
    calc ∑ t ∈ range (N - 1), (1 - l) ^ t * prefixSum d (t + 1)
        ≤ ∑ _t ∈ range (N - 1), ((2 * B) * (N : ℝ)) := hsum
      _ = (((N - 1 : ℕ) : ℝ)) * ((2 * B) * (N : ℝ)) := hconst
      _ ≤ (N : ℝ) * ((2 * B) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hNcast hRnn
      _ = (2 * B) * (N : ℝ) ^ 2 := by ring
  have htail : ∑' i : ℕ, (1 - l) ^ (i + (N - 1)) *
        prefixSum d (i + (N - 1) + 1) ≤ e / l ^ 2 := by
    have hlin := summable_pow_mul_linear hr0 hr1
    have hg : ∀ t : ℕ, 0 ≤ (1 - l) ^ t * ((t : ℝ) + 1) := by
      intro t
      have hpow : 0 ≤ (1 - l) ^ t := pow_nonneg hr0 t
      have ht : 0 ≤ (t : ℝ) + 1 := by positivity
      exact mul_nonneg hpow ht
    have hshiftSummable : Summable fun i : ℕ =>
        (1 - l) ^ (i + (N - 1)) * (((i + (N - 1) : ℕ) : ℝ) + 1) := by
      have h := (summable_nat_add_iff (f := fun t : ℕ => (1 - l) ^ t * ((t : ℝ) + 1))
        (N - 1)).mpr hlin
      simpa only [Nat.cast_add] using h
    have htermTail : ∀ i : ℕ,
        (1 - l) ^ (i + (N - 1)) * prefixSum d (i + (N - 1) + 1) ≤
          e * ((1 - l) ^ (i + (N - 1)) *
            (((i + (N - 1) + 1 : ℕ) : ℝ))) := by
      intro i
      have hNle : N ≤ i + (N - 1) + 1 := by omega
      have hSle := hS_avg (i + (N - 1) + 1) hNle
      have hpow : 0 ≤ (1 - l) ^ (i + (N - 1)) := pow_nonneg hr0 (i + (N - 1))
      calc (1 - l) ^ (i + (N - 1)) * prefixSum d (i + (N - 1) + 1)
          ≤ (1 - l) ^ (i + (N - 1)) * (((i + (N - 1) + 1 : ℕ) : ℝ) * e) :=
            mul_le_mul_of_nonneg_left hSle hpow
        _ = e * ((1 - l) ^ (i + (N - 1)) * (((i + (N - 1) + 1 : ℕ) : ℝ))) := by ring
    have hrightSummable : Summable fun i : ℕ =>
        e * ((1 - l) ^ (i + (N - 1)) * (((i + (N - 1) + 1 : ℕ) : ℝ))) := by
      refine Summable.mul_left e ?_
      have h := (summable_nat_add_iff (f := fun t : ℕ => (1 - l) ^ t * ((t : ℝ) + 1))
        (N - 1)).mpr hlin
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h
    have hle : ∑' i : ℕ, (1 - l) ^ (i + (N - 1)) * prefixSum d (i + (N - 1) + 1) ≤
        ∑' i : ℕ, e * ((1 - l) ^ (i + (N - 1)) *
          (((i + (N - 1) + 1 : ℕ) : ℝ))) := by
      refine Summable.tsum_le_tsum htermTail ?_ hrightSummable
      have h := (summable_nat_add_iff (f := fun t : ℕ =>
        (1 - l) ^ t * prefixSum d (t + 1)) (N - 1)).mpr hsumT
      simpa only [add_assoc] using h
    have hshift_le : ∑' i : ℕ, (1 - l) ^ (i + (N - 1)) *
        (((i + (N - 1) + 1 : ℕ) : ℝ)) ≤
        ∑' t : ℕ, (1 - l) ^ t * ((t : ℝ) + 1) := by
      have hlinShift : Summable fun i : ℕ =>
          (1 - l) ^ (i + (N - 1)) * (((i + (N - 1) : ℕ) : ℝ) + 1) := hshiftSummable
      have hsumadd := hlin.sum_add_tsum_nat_add (N - 1)
      have hnonneg : ∀ t : ℕ, 0 ≤ (1 - l) ^ t * ((t : ℝ) + 1) := hg
      have hpre : 0 ≤ ∑ t ∈ range (N - 1), (1 - l) ^ t * ((t : ℝ) + 1) :=
        Finset.sum_nonneg fun t _ => hnonneg t
      have hrewrite : ∑' i : ℕ, (1 - l) ^ (i + (N - 1)) *
          (((i + (N - 1) + 1 : ℕ) : ℝ)) =
          ∑' i : ℕ, ((1 - l) ^ (i + (N - 1)) * (((i + (N - 1) : ℕ) : ℝ) + 1)) := by
        congr 1
        funext i
        norm_num
      rw [hrewrite]
      calc ∑' i : ℕ, ((1 - l) ^ (i + (N - 1)) * (((i + (N - 1) : ℕ) : ℝ) + 1))
          ≤ (∑ t ∈ range (N - 1), (1 - l) ^ t * ((t : ℝ) + 1)) +
              ∑' i : ℕ, ((1 - l) ^ (i + (N - 1)) * (((i + (N - 1) : ℕ) : ℝ) + 1)) := by
            linarith
        _ = ∑' t : ℕ, (1 - l) ^ t * ((t : ℝ) + 1) := hsumadd
    have hshift_bound : ∑' i : ℕ, e * ((1 - l) ^ (i + (N - 1)) *
          (((i + (N - 1) + 1 : ℕ) : ℝ))) =
        e * ∑' i : ℕ, (1 - l) ^ (i + (N - 1)) *
          (((i + (N - 1) + 1 : ℕ) : ℝ)) := tsum_mul_left
    have hgeomValue : ∑' t : ℕ, (1 - l) ^ t * ((t : ℝ) + 1) = l⁻¹ ^ 2 := by
      have h := tsum_pow_mul_linear hr0 hr1
      have h1l : 1 - (1 - l) = l := by ring
      rw [h1l] at h
      exact h
    calc ∑' i : ℕ, (1 - l) ^ (i + (N - 1)) * prefixSum d (i + (N - 1) + 1)
        ≤ ∑' i : ℕ, e * ((1 - l) ^ (i + (N - 1)) *
          (((i + (N - 1) + 1 : ℕ) : ℝ))) := hle
      _ = e * ∑' i : ℕ, (1 - l) ^ (i + (N - 1)) *
          (((i + (N - 1) + 1 : ℕ) : ℝ)) := hshift_bound
      _ ≤ e * ∑' t : ℕ, (1 - l) ^ t * ((t : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hshift_le (le_of_lt he)
      _ = e * l⁻¹ ^ 2 := by rw [hgeomValue]
      _ = e / l ^ 2 := by
          rw [inv_pow, ← div_eq_mul_inv]
  have hprefixScaled : l ^ 2 * (∑ t ∈ range (N - 1),
      (1 - l) ^ t * prefixSum d (t + 1)) ≤ e / 2 := by
    have hlpow_le : l ^ 2 ≤ l := by
      have h1 : 1 - l ≥ 0 := le_of_lt (sub_pos.mpr hl1)
      nlinarith [hl0, hl1]
    have h2B_N2_nonneg : 0 ≤ (2 * B) * (N : ℝ) ^ 2 := by
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      exact mul_nonneg hB2 (sq_nonneg _)
    have hprefScaled : l ^ 2 * (∑ t ∈ range (N - 1),
        (1 - l) ^ t * prefixSum d (t + 1)) ≤ l ^ 2 * ((2 * B) * (N : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hprefix (sq_nonneg l)
    have hpow_le : l ^ 2 * ((2 * B) * (N : ℝ) ^ 2) ≤
        l * ((2 * B) * (N : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_right hlpow_le h2B_N2_nonneg
    have hsmall : l * ((2 * B) * (N : ℝ) ^ 2) ≤ e / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hl_small h2B_N2_nonneg
      have hden := hdenpos
      have hfrac : (e / (4 * ((2 * B) * (N : ℝ) ^ 2 + 1))) *
          ((2 * B) * (N : ℝ) ^ 2) ≤ e / 2 := by
        rw [div_mul_eq_mul_div]
        rw [div_le_iff₀ hden]
        nlinarith [hB2, he, h2B_N2_nonneg]
      exact le_trans hmul hfrac
    exact le_trans hprefScaled (le_trans hpow_le hsmall)
  have htailScaled : l ^ 2 * (∑' i : ℕ, (1 - l) ^ (i + (N - 1)) *
      prefixSum d (i + (N - 1) + 1)) ≤ e := by
    have hmul := mul_le_mul_of_nonneg_left htail (sq_nonneg l)
    have hecalc : l ^ 2 * (e / l ^ 2) = e := by
      have hl2ne : l ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hl0)
      field_simp [hl2ne]
    exact le_trans hmul (le_of_eq hecalc)
  rw [hsplit]
  have hsumScaled := add_le_add hprefixScaled htailScaled
  calc l ^ 2 * ((∑ t ∈ range (N - 1), (1 - l) ^ t * prefixSum d (t + 1)) +
        ∑' i : ℕ, (1 - l) ^ (i + (N - 1)) * prefixSum d (i + (N - 1) + 1))
      = l ^ 2 * (∑ t ∈ range (N - 1), (1 - l) ^ t * prefixSum d (t + 1)) +
          l ^ 2 * (∑' i : ℕ, (1 - l) ^ (i + (N - 1)) *
            prefixSum d (i + (N - 1) + 1)) := by ring
    _ ≤ e / 2 + e := hsumScaled
    _ ≤ 2 * e := by linarith

/-- Abel summation by parts (existential threshold form). -/
theorem abel_avg_to_disc {B e : ℝ} {N : ℕ} {u w : ℕ → ℝ}
    (hB : 0 ≤ B) (he : 0 < e) (hN : 1 ≤ N)
    (hu : ∀ t, |u t| ≤ B) (hw : ∀ t, |w t| ≤ B)
    (havg : ∀ n ≥ N, average u n ≤ average w n + e) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ → discounted u l ≤ discounted w l + 2 * e := by
  let l₀ : ℝ := min (1 / 2) (e / (4 * ((2 * B) * (N : ℝ) ^ 2 + 1)))
  obtain ⟨h0, h1, h2⟩ := abel_avg_to_disc_l0 hB he hN
  exact ⟨l₀, h0, h1, h2 hu hw havg⟩

/-! ## Uniform payoff cap and floor -/

namespace Game

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)]

/-- Uniform payoff cap derived from the finite payoff bound. -/
def Cap (G : Game A) : I → ℝ := fun _ => G.payoffBound

/-- Uniform payoff floor derived from the finite payoff bound. -/
def Floor (G : Game A) : I → ℝ := fun _ => -G.payoffBound

/-- Every uniform equilibrium payoff lies weakly above the uniform floor. -/
theorem Floor.le_target (G : Game A) {v : S → I → ℝ}
    (hv : G.IsUniformEquilibriumPayoff v) (s : S) (i : I) :
    G.Floor i ≤ v s i := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨σ, N, l₀, hNpos, -, -, havg, -⟩ := hv ε hε
  have hN1 : 1 ≤ N := by omega
  have hdel := havg N le_rfl
  have hdist : |average (G.stream s σ i) N - v s i| ≤ ε := (hdel s).1 i
  have havgBound : |average (G.stream s σ i) N| ≤ G.payoffBound :=
    G.abs_average_stream_le_payoffBound s σ i hN1
  have hlow : -G.payoffBound ≤ v s i + ε := by
    have h1 : average (G.stream s σ i) N - ε ≤ v s i := by
      have := (abs_le.mp hdist).2
      linarith
    have h2 : -G.payoffBound ≤ average (G.stream s σ i) N := (abs_le.mp havgBound).1
    linarith
  simpa [Floor] using hlow

/-- Every uniform equilibrium payoff lies weakly below the uniform cap. -/
theorem Cap.ge_target (G : Game A) {v : S → I → ℝ}
    (hv : G.IsUniformEquilibriumPayoff v) (s : S) (i : I) :
    v s i ≤ G.Cap i := by
  refine le_of_forall_pos_le_add ?_
  intro δ hδ
  obtain ⟨σ, N, l₀, hNpos, -, -, havg, -⟩ := hv δ hδ
  have hN1 : 1 ≤ N := by omega
  have hdel := havg N le_rfl
  have hdist : |average (G.stream s σ i) N - v s i| ≤ δ := (hdel s).1 i
  have havgBound : |average (G.stream s σ i) N| ≤ G.payoffBound :=
    G.abs_average_stream_le_payoffBound s σ i hN1
  have hhigh : v s i ≤ G.payoffBound + δ := by
    have h1 : v s i ≤ average (G.stream s σ i) N + δ := by
      have := (abs_le.mp hdist).1
      linarith
    have h2 : average (G.stream s σ i) N ≤ G.payoffBound := (abs_le.mp havgBound).2
    linarith
  simpa [Cap] using hhigh

/-- Exact one-step unfolding of the stage recursion. -/
theorem stage_succ (G : Game A) (σ : Profile A) (i : I) (t : ℕ) (h : History A) (s : S) :
    G.stage σ i (t + 1) h s =
      (jointLaw σ h s).expect (fun a =>
        (G.transition s a).expect (fun s' => G.stage σ i t (⟨s, a⟩ :: h) s')) := rfl

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- The period-2 strategy selects phase 0 on even histories and phase 1 on odd histories. -/
theorem periodTwoStrategy_apply (σ₀ σ₁ : Profile A) (i : I) (h : History A) (s : S) :
    periodTwoStrategy σ₀ σ₁ i h s =
      if h.length % 2 = 0 then σ₀ i h s else σ₁ i h s := rfl

lemma succ_mod_two_of_mod_two_zero {n : ℕ} (h : n % 2 = 0) : (n + 1) % 2 = 1 := by
  omega

lemma succ_mod_two_of_mod_two_one {n : ℕ} (h : n % 2 = 1) : (n + 1) % 2 = 0 := by
  omega

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- Prepending a stage to an even-length history selects phase `1` at the new history. -/
theorem periodTwoStrategy_cons_of_even (σ₀ σ₁ : Profile A) (i : I) (h : History A)
    (stage : Σ s, JointAction A s) (s : S) (hh : h.length % 2 = 0) :
    periodTwoStrategy σ₀ σ₁ i (stage :: h) s = σ₁ i (stage :: h) s := by
  unfold periodTwoStrategy
  simp only [List.length_cons]
  split_ifs with hlen
  · omega
  · rfl

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- Prepending a stage to an odd-length history selects phase `0` at the new history. -/
theorem periodTwoStrategy_cons_of_odd (σ₀ σ₁ : Profile A) (i : I) (h : History A)
    (stage : Σ s, JointAction A s) (s : S) (hh : h.length % 2 = 1) :
    periodTwoStrategy σ₀ σ₁ i (stage :: h) s = σ₀ i (stage :: h) s := by
  unfold periodTwoStrategy
  simp only [List.length_cons]
  split_ifs with hlen
  · rfl
  · omega

/-- The initial stage under a period-2 profile agrees with the phase-0 profile. -/
theorem stage_zero_periodTwo (G : Game A) (σ₀ σ₁ : Profile A) (i : I) (s : S) :
    G.stage (periodTwoProfile σ₀ σ₁) i 0 [] s = G.stage σ₀ i 0 [] s := by
  unfold stage jointLaw periodTwoProfile periodTwoStrategy
  simp

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- Prepending a stage flips the period-2 profile to the opposite phase. -/
theorem periodTwoProfile_cons_of_even (σ₀ σ₁ : Profile A) (i : I) (h : History A)
    (stage : Σ s, JointAction A s) (s : S) (hh : h.length % 2 = 0) :
    periodTwoProfile σ₀ σ₁ i (stage :: h) s = σ₁ i (stage :: h) s :=
  periodTwoStrategy_cons_of_even σ₀ σ₁ i h stage s hh

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- Prepending a stage to an odd history flips the period-2 profile to phase 0. -/
theorem periodTwoProfile_cons_of_odd (σ₀ σ₁ : Profile A) (i : I) (h : History A)
    (stage : Σ s, JointAction A s) (s : S) (hh : h.length % 2 = 1) :
    periodTwoProfile σ₀ σ₁ i (stage :: h) s = σ₀ i (stage :: h) s :=
  periodTwoStrategy_cons_of_odd σ₀ σ₁ i h stage s hh

/-- One-step period-2 stage unfolding. -/
theorem stage_succ_periodTwo (G : Game A) (σ₀ σ₁ : Profile A) (i : I) (t : ℕ)
    (h : History A) (s : S) :
    G.stage (periodTwoProfile σ₀ σ₁) i (t + 1) h s =
      (jointLaw (periodTwoProfile σ₀ σ₁) h s).expect (fun a =>
        (G.transition s a).expect fun s' =>
          G.stage (periodTwoProfile σ₀ σ₁) i t (⟨s, a⟩ :: h) s') := by
  exact G.stage_succ (periodTwoProfile σ₀ σ₁) i t h s

end Game

/-! ## L3: continuation and uniform truncation helpers -/

/-- Tail of a real sequence after deleting its first entry. -/
def tail (u : ℕ → ℝ) : ℕ → ℝ := fun t => u (t + 1)

/-- Uniform truncation bound: differencing consecutive Cesàro averages controls the tail. -/
theorem abs_average_succ_sub_average_tail_le {u : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ t, |u t| ≤ B) (n : ℕ) :
    |average u (n + 1) - average (tail u) n| ≤ 2 * B / ((n : ℝ) + 1) := by
  by_cases hn : n = 0
  · subst n
    have h0 : average u 1 = u 0 := by simp [average]
    have htail0 : average (tail u) 0 = 0 := by simp [average]
    rw [h0, htail0, sub_zero]
    have h1 : |u 0| ≤ 2 * B := by
      calc |u 0| ≤ B := hu 0
        _ ≤ 2 * B := by linarith
    simpa using h1
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hn1 : 1 ≤ n := hnpos
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hsum_tail : ∑ t ∈ range n, u (t + 1) = (n : ℝ) * average (tail u) n := by
      change ∑ t ∈ range n, tail u t = (n : ℝ) * average (tail u) n
      unfold average
      rw [mul_div_cancel₀ (∑ t ∈ range n, tail u t) (ne_of_gt hnR)]
    have hsum_u : ∑ t ∈ range (n + 1), u t =
        u 0 + ∑ t ∈ range n, u (t + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have hav : average u (n + 1) =
        (u 0 + (n : ℝ) * average (tail u) n) / ((n : ℝ) + 1) := by
      change (∑ t ∈ range (n + 1), u t) / (((n + 1 : ℕ) : ℝ)) =
        (u 0 + (n : ℝ) * average (tail u) n) / ((n : ℝ) + 1)
      rw [hsum_u, hsum_tail]
      have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by norm_num
      rw [hcast]
    have hdiff : average u (n + 1) - average (tail u) n =
        (u 0 - average (tail u) n) / ((n : ℝ) + 1) := by
      rw [hav]
      field_simp [ne_of_gt hn1R]
      ring
    have htailBound : |average (tail u) n| ≤ B := by
      apply average_abs_le
      · intro t
        exact hu (t + 1)
      · exact hn1
    rw [hdiff, abs_div, abs_of_pos hn1R]
    have hnum : |u 0 - average (tail u) n| ≤ 2 * B := by
      calc |u 0 - average (tail u) n| ≤ |u 0| + |average (tail u) n| := abs_sub _ _
        _ ≤ B + B := add_le_add (hu 0) htailBound
        _ = 2 * B := by ring
    exact div_le_div_of_nonneg_right hnum (le_of_lt hn1R)

end Uniform.MathEconLib991
