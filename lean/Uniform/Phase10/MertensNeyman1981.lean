/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.CardozoAbsorbing2026
public import Uniform.MathEconLib991BellmanBridge
public import Uniform.MathEconLib991Core
public import Uniform.MathEconLib991Minmax

/-!
# P4: Mertens--Neyman (1981) Zero-Sum Uniform Value on `Uniform.MathEconLib991.Game`

This module formalizes the statement, core equivalence and uniqueness architecture,
explicit `1 / λ` discount scaling and `StochasticBellman.Model` / `sigmaFiberEquiv`
guards, and proved subclasses of Mertens--Neyman (1981) on `Uniform.MathEconLib991.Game`:

1. **Zero-sum conservation laws (`IsZeroSum`):** stage, stream, Cesàro average,
   normalized discounted (`discounted`), and unnormalized discounted
   (`unnormalizedDiscounted`, preserving the `1 / λ` scaling guard) conservation.
2. **Uniform value statement & architecture:**
   - `Game.GuaranteesLower`, `Game.GuaranteesUpper`, `Game.HasUniformValue`,
     and `MertensNeyman1981Stmt`.
   - `hasUniformValue_iff_isUniformEquilibriumPayoff`: exact equivalence between
     Mertens--Neyman uniform value `v` and joint uniform equilibrium payoff
     `(v, -v)` on finite two-player zero-sum stochastic games.
   - `hasUniformValue_unique`: uniqueness of the uniform value vector.
   - `hasUniformValue_of_average`: Abel/Cesàro transfer from average-only
     guarantees to joint Cesàro-and-discounted uniform value.
   - `hasUniformValue_scale`: positive payoff scaling invariance.
3. **`1 / λ` discount scaling guard & `StochasticBellman.Model` / `MinmaxGame` bridge:**
   - Explicit `rateOfLambda` (`γ = λ / (1 - λ)`) bridge connecting `MinmaxGame.Tgamma`
     to the `λ`-normalized Shapley--Bellman operator and its `1 / λ` unnormalized
     counterpart (`r + β * cont`, `β = 1 - λ`).
   - Thin `Equiv` action-menu transport via `Game.onePlayerMDPMenuEquiv`
     (`StochasticBellman.sigmaFiberEquiv`).
4. **Proved subclasses:**
   - `exists_uniformValue_of_isAbsorbingGame`: every finite two-player zero-sum
     absorbing game possesses a unique Mertens--Neyman uniform value (via
     `CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite`).
   - `p4TwoStateGame`: the exact non-absorbing cyclic two-state zero-sum game from
     `benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json`, with
     kernel-proved non-absorption (`p4TwoStateGame_non_absorbing`), exact `λ`-discounted
     zero-regret equilibrium at every `λ ∈ (0, 1)` (`p4TwoStateGame_discounted_delivers_zero`),
     exact `1 / λ` unnormalized scaling invariance (`p4TwoStateGame_unnormalized_exact`),
     `StochasticBellman.bellman` fixed-point agreement (`p4TwoStateGame_onePlayerMDP_bellman`),
     and full Mertens--Neyman uniform value `v(s0) = v(s1) = 0`
     (`p4TwoStateGame_hasUniformValue`).

**Scope note:** The general universal theorem `MertensNeyman1981Stmt` for arbitrary
multi-state non-absorbing cyclic zero-sum stochastic games (requiring real-algebraic
Puiseux-series expansion of `v_λ` and adaptive-discounting strategies in the style of
Mertens--Neyman 1981) remains an open Phase 11 frontier beyond the proved subclasses
above.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.Phase10.MertensNeyman1981

open Uniform.MathEconLib991

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

universe u v w

/-! ## Section 1: Two-Player Profile Helpers & Zero-Sum Conservation Laws -/

section ZeroSum

variable {S : Type v} [Fintype S]
variable {A : S → Fin 2 → Type w} [∀ s i, Fintype (A s i)]

/-- Assemble a two-player behavioral profile from player `0`'s strategy `σ₀` and
player `1`'s strategy `σ₁`. -/
def twoPlayerProfile (σ₀ : Strategy A 0) (σ₁ : Strategy A 1) : Profile A
  | ⟨0, _⟩ => σ₀
  | ⟨1, _⟩ => σ₁

@[simp]
lemma twoPlayerProfile_zero (σ₀ : Strategy A 0) (σ₁ : Strategy A 1) :
    twoPlayerProfile σ₀ σ₁ 0 = σ₀ := rfl

@[simp]
lemma twoPlayerProfile_one (σ₀ : Strategy A 0) (σ₁ : Strategy A 1) :
    twoPlayerProfile σ₀ σ₁ 1 = σ₁ := rfl

lemma twoPlayerProfile_eta (σ : Profile A) :
    twoPlayerProfile (σ 0) (σ 1) = σ := by
  funext i
  fin_cases i <;> rfl

lemma update_twoPlayerProfile_zero (σ₀ τ₀ : Strategy A 0) (σ₁ : Strategy A 1) :
    Function.update (twoPlayerProfile σ₀ σ₁) 0 τ₀ = twoPlayerProfile τ₀ σ₁ := by
  funext i
  fin_cases i
  · simp [twoPlayerProfile]
  · change Function.update (twoPlayerProfile σ₀ σ₁) 0 τ₀ 1 = twoPlayerProfile τ₀ σ₁ 1
    rw [Function.update_of_ne (by decide)]
    rfl

lemma update_twoPlayerProfile_one (σ₀ : Strategy A 0) (σ₁ τ₁ : Strategy A 1) :
    Function.update (twoPlayerProfile σ₀ σ₁) 1 τ₁ = twoPlayerProfile σ₀ τ₁ := by
  funext i
  fin_cases i
  · change Function.update (twoPlayerProfile σ₀ σ₁) 1 τ₁ 0 = twoPlayerProfile σ₀ τ₁ 0
    rw [Function.update_of_ne (by decide)]
    rfl
  · simp [twoPlayerProfile]

/-- A two-player finite stochastic game is zero-sum when stage payoffs sum to zero
at every state and joint action. -/
def IsZeroSum (G : Game (I := Fin 2) (S := S) A) : Prop :=
  ∀ s (a : JointAction A s),
    (G.stageGame s).payoff 0 a + (G.stageGame s).payoff 1 a = 0

/-- Embed a scalar state-value function `v : S → ℝ` as the zero-sum payoff vector
`(v s, -v s)`. -/
def zeroSumPayoffVec (v : S → ℝ) : S → Fin 2 → ℝ :=
  fun s i => if i = 0 then v s else -v s

@[simp]
lemma zeroSumPayoffVec_zero (v : S → ℝ) (s : S) :
    zeroSumPayoffVec v s 0 = v s := rfl

@[simp]
lemma zeroSumPayoffVec_one (v : S → ℝ) (s : S) :
    zeroSumPayoffVec v s 1 = -v s := rfl

lemma stage_zeroSum {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    (σ : Profile A) :
    ∀ (t : ℕ) (h : History A) (s : S),
      G.stage σ 0 t h s + G.stage σ 1 t h s = 0
  | 0, h, s => by
    unfold Game.stage
    rw [← FinDist.expect_add]
    calc (jointLaw σ h s).expect
          (fun a => (G.stageGame s).payoff 0 a + (G.stageGame s).payoff 1 a)
        = (jointLaw σ h s).expect (fun _ => (0 : ℝ)) :=
          FinDist.expect_congr _ fun a => hZ s a
      _ = 0 := FinDist.expect_const _ 0
  | t + 1, h, s => by
    unfold Game.stage
    rw [← FinDist.expect_add]
    calc (jointLaw σ h s).expect (fun a =>
          (G.transition s a).expect (fun s' => G.stage σ 0 t (⟨s, a⟩ :: h) s') +
          (G.transition s a).expect (fun s' => G.stage σ 1 t (⟨s, a⟩ :: h) s'))
        = (jointLaw σ h s).expect (fun _ => (0 : ℝ)) := by
          refine FinDist.expect_congr _ fun a => ?_
          rw [← FinDist.expect_add]
          calc (G.transition s a).expect (fun s' =>
                G.stage σ 0 t (⟨s, a⟩ :: h) s' + G.stage σ 1 t (⟨s, a⟩ :: h) s')
              = (G.transition s a).expect (fun _ => (0 : ℝ)) :=
                FinDist.expect_congr _ fun s' => stage_zeroSum hZ σ t (⟨s, a⟩ :: h) s'
            _ = 0 := FinDist.expect_const _ 0
      _ = 0 := FinDist.expect_const _ 0

lemma stream_zeroSum {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    (s : S) (σ : Profile A) (t : ℕ) :
    G.stream s σ 0 t + G.stream s σ 1 t = 0 :=
  stage_zeroSum hZ σ t [] s

lemma stream_one_eq_neg_zero {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    (s : S) (σ : Profile A) (t : ℕ) :
    G.stream s σ 1 t = -G.stream s σ 0 t := by
  linarith [stream_zeroSum hZ s σ t]

lemma average_zeroSum {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    (s : S) (σ : Profile A) (n : ℕ) :
    average (G.stream s σ 0) n + average (G.stream s σ 1) n = 0 := by
  unfold average
  rw [← add_div, ← Finset.sum_add_distrib]
  have hsum : (∑ t ∈ range n, (G.stream s σ 0 t + G.stream s σ 1 t)) = 0 := by
    refine Finset.sum_eq_zero fun t _ => stream_zeroSum hZ s σ t
  rw [hsum, zero_div]

lemma average_one_eq_neg_zero {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    (s : S) (σ : Profile A) (n : ℕ) :
    average (G.stream s σ 1) n = -average (G.stream s σ 0) n := by
  linarith [average_zeroSum hZ s σ n]

lemma discounted_zeroSum {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    (s : S) (σ : Profile A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (G.stream s σ 0) l + discounted (G.stream s σ 1) l = 0 := by
  have hs0 := discounted_summable (G.abs_stream_le_payoffBound s σ 0) hl0 hl1
  have hs1 := discounted_summable (G.abs_stream_le_payoffBound s σ 1) hl0 hl1
  unfold discounted
  rw [← hs0.tsum_add hs1]
  have hzero : (fun t => l * (1 - l) ^ t * G.stream s σ 0 t +
      l * (1 - l) ^ t * G.stream s σ 1 t) = fun _ => 0 := by
    funext t
    have hz := stream_zeroSum hZ s σ t
    calc l * (1 - l) ^ t * G.stream s σ 0 t + l * (1 - l) ^ t * G.stream s σ 1 t
        = l * (1 - l) ^ t * (G.stream s σ 0 t + G.stream s σ 1 t) := by ring
      _ = 0 := by rw [hz, mul_zero]
  rw [hzero, tsum_zero]

lemma discounted_one_eq_neg_zero {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    (s : S) (σ : Profile A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (G.stream s σ 1) l = -discounted (G.stream s σ 0) l := by
  linarith [discounted_zeroSum hZ s σ hl0 hl1]

/-- Zero-sum conservation under unnormalized discounting `β = 1 - λ`, preserving
the explicit `1 / λ` discount scaling bridge. -/
lemma unnormalizedDiscounted_zeroSum {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    (s : S) (σ : Profile A) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    StochasticBellman.unnormalizedDiscounted (G.stream s σ 0) (betaOfLambda l) +
      StochasticBellman.unnormalizedDiscounted (G.stream s σ 1) (betaOfLambda l) = 0 := by
  rw [StochasticBellman.unnormalizedDiscounted_eq_inv_lambda_mul_discounted _ hl0,
    StochasticBellman.unnormalizedDiscounted_eq_inv_lambda_mul_discounted _ hl0,
    ← mul_add, discounted_zeroSum hZ s σ hl0 hl1, mul_zero]

/-! ## Section 2: Mertens--Neyman (1981) Uniform Value & Equivalence Architecture -/

/-- Player `0` guarantees `v - ε` under evaluator `E` across all initial states and
all arbitrary history-dependent opponent strategies `τ₁`. -/
def GuaranteesLower (G : Game (I := Fin 2) (S := S) A) (E : (ℕ → ℝ) → ℝ)
    (v : S → ℝ) (ε : ℝ) (σ₀ : Strategy A 0) : Prop :=
  ∀ s (τ₁ : Strategy A 1), v s - ε ≤ E (G.stream s (twoPlayerProfile σ₀ τ₁) 0)

/-- Player `1` guarantees `v + ε` (from player `0`'s perspective) under evaluator `E`
across all initial states and all arbitrary history-dependent strategies `τ₀`. -/
def GuaranteesUpper (G : Game (I := Fin 2) (S := S) A) (E : (ℕ → ℝ) → ℝ)
    (v : S → ℝ) (ε : ℝ) (σ₁ : Strategy A 1) : Prop :=
  ∀ s (τ₀ : Strategy A 0), E (G.stream s (twoPlayerProfile τ₀ σ₁) 0) ≤ v s + ε

/-- A finite two-player zero-sum stochastic game `G` has Mertens--Neyman uniform value
`v : S → ℝ` when for every `ε > 0`, players `0` and `1` have single behavioral strategies
`σ₀, σ₁` that guarantee `v - ε` and `v + ε` simultaneously across all long finite
horizons `n ≥ N` and all small first-stage weights `0 < l ≤ l₀`. -/
def HasUniformValue (G : Game (I := Fin 2) (S := S) A) (v : S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (σ₀ : Strategy A 0) (σ₁ : Strategy A 1) (N : ℕ) (l₀ : ℝ),
      0 < N ∧ 0 < l₀ ∧ l₀ < 1 ∧
      (∀ n ≥ N, GuaranteesLower G (fun x => average x n) v ε σ₀ ∧
        GuaranteesUpper G (fun x => average x n) v ε σ₁) ∧
      (∀ l : ℝ, 0 < l → l ≤ l₀ →
        GuaranteesLower G (fun x => discounted x l) v ε σ₀ ∧
        GuaranteesUpper G (fun x => discounted x l) v ε σ₁)

/-- Universal statement of Mertens--Neyman (1981) on `Uniform.MathEconLib991.Game`:
every finite two-player zero-sum stochastic game with nonempty finite action spaces
admits a uniform value `v : S → ℝ`. -/
def MertensNeyman1981Stmt : Prop :=
  ∀ {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game (I := Fin 2) (S := S) A),
    IsZeroSum G → ∃ v : S → ℝ, HasUniformValue G v

/-- A pair of `ε`-guaranteeing strategies for a zero-sum evaluator delivers a `2ε`-Nash
equilibrium at `(v, -v)`. -/
lemma delivers_of_guarantees {G : Game (I := Fin 2) (S := S) A}
    {E : (ℕ → ℝ) → ℝ} (hEZ : ∀ s σ, E (G.stream s σ 0) + E (G.stream s σ 1) = 0)
    {v : S → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {σ₀ : Strategy A 0} {σ₁ : Strategy A 1}
    (hlo : GuaranteesLower G E v ε σ₀) (hhi : GuaranteesUpper G E v ε σ₁) :
    G.Delivers E (zeroSumPayoffVec v) (2 * ε) (twoPlayerProfile σ₀ σ₁) := by
  rw [Game.delivers_iff]
  intro s i
  have h0lo : v s - ε ≤ E (G.stream s (twoPlayerProfile σ₀ σ₁) 0) := hlo s σ₁
  have h0hi : E (G.stream s (twoPlayerProfile σ₀ σ₁) 0) ≤ v s + ε := hhi s σ₀
  have hsum : E (G.stream s (twoPlayerProfile σ₀ σ₁) 0) +
      E (G.stream s (twoPlayerProfile σ₀ σ₁) 1) = 0 := hEZ s (twoPlayerProfile σ₀ σ₁)
  fin_cases i
  · constructor
    · change |E (G.stream s (twoPlayerProfile σ₀ σ₁) 0) - zeroSumPayoffVec v s 0| ≤ 2 * ε
      simp only [zeroSumPayoffVec_zero]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · intro τ₀
      change E (G.stream s (Function.update (twoPlayerProfile σ₀ σ₁) 0 τ₀) 0) ≤
        E (G.stream s (twoPlayerProfile σ₀ σ₁) 0) + 2 * ε
      rw [update_twoPlayerProfile_zero]
      have hdev := hhi s τ₀
      linarith
  · constructor
    · change |E (G.stream s (twoPlayerProfile σ₀ σ₁) 1) - zeroSumPayoffVec v s 1| ≤ 2 * ε
      simp only [zeroSumPayoffVec_one]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · intro τ₁
      change E (G.stream s (Function.update (twoPlayerProfile σ₀ σ₁) 1 τ₁) 1) ≤
        E (G.stream s (twoPlayerProfile σ₀ σ₁) 1) + 2 * ε
      rw [update_twoPlayerProfile_one]
      have hdev := hlo s τ₁
      have hsum' := hEZ s (twoPlayerProfile σ₀ τ₁)
      linarith

/-- Conversely, any `ε`-delivery of `(v, -v)` yields `2ε`-guarantees for both players. -/
lemma guarantees_of_delivers {G : Game (I := Fin 2) (S := S) A}
    {E : (ℕ → ℝ) → ℝ} (hEZ : ∀ s σ, E (G.stream s σ 0) + E (G.stream s σ 1) = 0)
    {v : S → ℝ} {ε : ℝ} {σ : Profile A}
    (hdel : G.Delivers E (zeroSumPayoffVec v) ε σ) :
    GuaranteesLower G E v (2 * ε) (σ 0) ∧ GuaranteesUpper G E v (2 * ε) (σ 1) := by
  rw [Game.delivers_iff] at hdel
  constructor
  · intro s τ₁
    have h1 := hdel s 1
    have h1val := abs_le.mp h1.1
    have h1dev := h1.2 τ₁
    have hupd : Function.update σ 1 τ₁ = twoPlayerProfile (σ 0) τ₁ := by
      conv_lhs => rw [← twoPlayerProfile_eta σ]
      exact update_twoPlayerProfile_one (σ 0) (σ 1) τ₁
    rw [hupd] at h1dev
    have hsum := hEZ s (twoPlayerProfile (σ 0) τ₁)
    simp only [zeroSumPayoffVec_one] at h1val
    linarith
  · intro s τ₀
    have h0 := hdel s 0
    have h0val := abs_le.mp h0.1
    have h0dev := h0.2 τ₀
    have hupd : Function.update σ 0 τ₀ = twoPlayerProfile τ₀ (σ 1) := by
      conv_lhs => rw [← twoPlayerProfile_eta σ]
      exact update_twoPlayerProfile_zero (σ 0) τ₀ (σ 1)
    rw [hupd] at h0dev
    simp only [zeroSumPayoffVec_zero] at h0val
    linarith

/-- **Core Equivalence:** In any finite two-player zero-sum stochastic game, `v` is a
Mertens--Neyman uniform value if and only if `(v, -v)` is a uniform equilibrium payoff. -/
theorem hasUniformValue_iff_isUniformEquilibriumPayoff
    {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G) (v : S → ℝ) :
    HasUniformValue G v ↔ G.IsUniformEquilibriumPayoff (zeroSumPayoffVec v) := by
  constructor
  · intro hv ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨σ₀, σ₁, N, l₀, hN, hl0, hl1, havg, hdisc⟩ := hv (ε / 2) hε2
    refine ⟨twoPlayerProfile σ₀ σ₁, N, l₀, hN, hl0, hl1, ?_, ?_⟩
    · intro n hn
      have h := delivers_of_guarantees (fun s σ => average_zeroSum hZ s σ n) hε2.le
        (havg n hn).1 (havg n hn).2
      simpa [show 2 * (ε / 2) = ε by ring] using h
    · intro l hlpos hlle
      have h := delivers_of_guarantees
        (fun s σ => discounted_zeroSum hZ s σ hlpos (lt_of_le_of_lt hlle hl1)) hε2.le
        (hdisc l hlpos hlle).1 (hdisc l hlpos hlle).2
      simpa [show 2 * (ε / 2) = ε by ring] using h
  · intro heq ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨σ, N, l₀, hN, hl0, hl1, havg, hdisc⟩ := heq (ε / 2) hε2
    refine ⟨σ 0, σ 1, N, l₀, hN, hl0, hl1, ?_, ?_⟩
    · intro n hn
      have h := guarantees_of_delivers (fun s ρ => average_zeroSum hZ s ρ n) (havg n hn)
      simpa [show 2 * (ε / 2) = ε by ring] using h
    · intro l hlpos hlle
      have h := guarantees_of_delivers
        (fun s ρ => discounted_zeroSum hZ s ρ hlpos (lt_of_le_of_lt hlle hl1))
        (hdisc l hlpos hlle)
      simpa [show 2 * (ε / 2) = ε by ring] using h

/-- **Uniqueness of the Uniform Value:** A finite two-player stochastic game can have at
most one Mertens--Neyman uniform value vector `v : S → ℝ`. -/
theorem hasUniformValue_unique {G : Game (I := Fin 2) (S := S) A}
    {v₁ v₂ : S → ℝ} (h₁ : HasUniformValue G v₁) (h₂ : HasUniformValue G v₂) :
    v₁ = v₂ := by
  funext s
  by_contra hne
  have hpos : 0 < |v₁ s - v₂ s| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε : ℝ := |v₁ s - v₂ s| / 4
  have hε : 0 < ε := by positivity
  obtain ⟨σ₀, σ₁, N₁, -, -, -, -, havg₁, -⟩ := h₁ ε hε
  obtain ⟨τ₀, τ₁, N₂, -, -, -, -, havg₂, -⟩ := h₂ ε hε
  let n := max N₁ N₂
  have h12 : v₁ s - ε ≤ v₂ s + ε := le_trans
    ((havg₁ n (le_max_left _ _)).1 s τ₁)
    ((havg₂ n (le_max_right _ _)).2 s σ₀)
  have h21 : v₂ s - ε ≤ v₁ s + ε := le_trans
    ((havg₂ n (le_max_right _ _)).1 s σ₁)
    ((havg₁ n (le_max_left _ _)).2 s τ₀)
  have habs : |v₁ s - v₂ s| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp [ε] at habs
  linarith

/-- **Abel/Cesàro Transfer for Uniform Value:** In any zero-sum game, average-only
uniform guarantees imply full joint Cesàro-and-discounted `HasUniformValue`. -/
theorem hasUniformValue_of_average {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    (v : S → ℝ)
    (havg : ∀ ε : ℝ, 0 < ε → ∃ (σ₀ : Strategy A 0) (σ₁ : Strategy A 1) (N : ℕ), 0 < N ∧
      ∀ n ≥ N, GuaranteesLower G (fun x => average x n) v ε σ₀ ∧
        GuaranteesUpper G (fun x => average x n) v ε σ₁) :
    HasUniformValue G v := by
  rw [hasUniformValue_iff_isUniformEquilibriumPayoff hZ, ← Game.hasUniformPayoffs_iff_joint]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨σ₀, σ₁, N, hN, hg⟩ := havg (ε / 2) hε2
  refine ⟨twoPlayerProfile σ₀ σ₁, N, hN, fun n hn => ?_⟩
  have h := delivers_of_guarantees (fun s σ => average_zeroSum hZ s σ n) hε2.le
    (hg n hn).1 (hg n hn).2
  simpa [show 2 * (ε / 2) = ε by ring] using h

/-- Positive payoff scaling preserves zero-sumness and scales the uniform value. -/
lemma isZeroSum_scale {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G) (c : ℝ) :
    IsZeroSum (G.scale c) := by
  intro s a
  simp only [Game.scale]
  calc c * (G.stageGame s).payoff 0 a + c * (G.stageGame s).payoff 1 a
      = c * ((G.stageGame s).payoff 0 a + (G.stageGame s).payoff 1 a) := by ring
    _ = 0 := by rw [hZ s a, mul_zero]

theorem hasUniformValue_scale {G : Game (I := Fin 2) (S := S) A} (hZ : IsZeroSum G)
    {c : ℝ} (hc : 0 < c) {v : S → ℝ} (hv : HasUniformValue G v) :
    HasUniformValue (G.scale c) (fun s => c * v s) := by
  rw [hasUniformValue_iff_isUniformEquilibriumPayoff (isZeroSum_scale hZ c)]
  have hvec : zeroSumPayoffVec (fun s => c * v s) = fun s i => c * zeroSumPayoffVec v s i := by
    funext s i
    fin_cases i <;> simp [zeroSumPayoffVec]
  rw [hvec]
  exact Game.IsUniformEquilibriumPayoff.scale G hc
    ((hasUniformValue_iff_isUniformEquilibriumPayoff hZ v).mp hv)

/-- Any uniform equilibrium payoff vector of a finite zero-sum game automatically
satisfies `u s 0 + u s 1 = 0` at every state `s`. -/
lemma isUniformEquilibriumPayoff_zeroSum_sum {G : Game (I := Fin 2) (S := S) A}
    (hZ : IsZeroSum G) {u : S → Fin 2 → ℝ} (hu : G.IsUniformEquilibriumPayoff u) (s : S) :
    u s 0 + u s 1 = 0 := by
  by_contra hne
  have hpos : 0 < |u s 0 + u s 1| := abs_pos.mpr hne
  let ε : ℝ := |u s 0 + u s 1| / 4
  have hε : 0 < ε := by positivity
  obtain ⟨σ, N, -, -, -, -, havg, -⟩ := hu ε hε
  have hdel := (Game.delivers_iff _ _ _ _ _).mp (havg N le_rfl)
  have h0 := abs_le.mp (hdel s 0).1
  have h1 := abs_le.mp (hdel s 1).1
  have hsum := average_zeroSum hZ s σ N
  have habs : |u s 0 + u s 1| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp [ε] at habs
  linarith

/-! ## Section 3: `1 / λ` Discount Scaling Guard & `StochasticBellman` / `MinmaxGame` Bridge -/

/-- Explicit `1 / λ` conversion for `MinmaxGame.Tgamma`: at rate `γ = rateOfLambda l = l / (1 - l)`
with `0 < l < 1`, the contracted operator `Tgamma` equals the `λ`-normalized minmax operator
`min_y max_d (l * r + (1 - l) * transExpect w)`, which equals `l` times the unnormalized
Bellman minmax operator at continuation discount `β = 1 - l` and scaled table `(1 / l) * w`. -/
theorem minmaxGame_Tgamma_eq_lambda_normalized {D Y : Type*} [Fintype D] [Fintype Y]
    [Nonempty D] [Nonempty Y] (M : MinmaxGame S D Y) {l : ℝ} (_hl0 : 0 < l) (hl1 : l < 1)
    (w : S → ℝ) (s : S) :
    M.Tgamma (rateOfLambda l) w s =
      Finset.univ.inf' Finset.univ_nonempty (fun y =>
        Finset.univ.sup' Finset.univ_nonempty (fun d =>
          l * M.reward s d y + betaOfLambda l * M.transExpect s d y w)) := by
  have h1ml : 0 < 1 - l := sub_pos.mpr hl1
  have h1ml_ne : 1 - l ≠ 0 := ne_of_gt h1ml
  have hden : 1 + rateOfLambda l = 1 / (1 - l) := by
    unfold rateOfLambda
    field_simp [h1ml_ne]
    ring
  have hterm : ∀ y d,
      (rateOfLambda l * M.reward s d y + M.transExpect s d y w) / (1 + rateOfLambda l) =
        l * M.reward s d y + betaOfLambda l * M.transExpect s d y w := by
    intro y d
    rw [hden]
    unfold rateOfLambda betaOfLambda
    field_simp [h1ml_ne]
  have hinv_pos : 0 < 1 - l := h1ml
  unfold MinmaxGame.Tgamma MinmaxGame.minmaxValue
  rw [hden, one_div, div_inv_eq_mul]
  have hmul_inf : ∀ (f : Y → ℝ),
      (Finset.univ.inf' Finset.univ_nonempty f) * (1 - l) =
        Finset.univ.inf' Finset.univ_nonempty (fun y => f y * (1 - l)) := by
    intro f
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun y hy => ?_
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le f hy) hinv_pos.le
    · obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
      have hinf : Finset.univ.inf' Finset.univ_nonempty f = f y :=
        le_antisymm (Finset.inf'_le f hy) (Finset.le_inf' _ _ hmin)
      rw [hinf]
      exact Finset.inf'_le (fun y' => f y' * (1 - l)) hy
  have hmul_sup : ∀ (f : D → ℝ),
      (Finset.univ.sup' Finset.univ_nonempty f) * (1 - l) =
        Finset.univ.sup' Finset.univ_nonempty (fun d => f d * (1 - l)) := by
    intro f
    simpa [mul_comm] using
      (StochasticBellman.supPrime_const_mul (t := Finset.univ) Finset.univ_nonempty hinv_pos f).symm
  rw [hmul_inf]
  congr 1
  funext y
  rw [hmul_sup]
  congr 1
  funext d
  have h1 := hterm y d
  rw [hden, one_div, div_inv_eq_mul] at h1
  exact h1

/-- Explicit `1 / λ` unnormalized scaling counterpart of `minmaxGame_Tgamma_eq_lambda_normalized`:
multiplying `M.Tgamma (rateOfLambda l) w s` by `1 / l` evaluates the unnormalized
`r + (1 - l) * ((1 / l) * transExpect w)` Bellman minmax expression. -/
theorem inv_lambda_mul_minmaxGame_Tgamma {D Y : Type*} [Fintype D] [Fintype Y]
    [Nonempty D] [Nonempty Y] (M : MinmaxGame S D Y) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (w : S → ℝ) (s : S) :
    (1 / l) * M.Tgamma (rateOfLambda l) w s =
      Finset.univ.inf' Finset.univ_nonempty (fun y =>
        Finset.univ.sup' Finset.univ_nonempty (fun d =>
          M.reward s d y + betaOfLambda l * ((1 / l) * M.transExpect s d y w))) := by
  rw [minmaxGame_Tgamma_eq_lambda_normalized M hl0 hl1 w s]
  have hinv_pos : 0 < 1 / l := div_pos one_pos hl0
  have hmul_inf : ∀ (f : Y → ℝ),
      (1 / l) * Finset.univ.inf' Finset.univ_nonempty f =
        Finset.univ.inf' Finset.univ_nonempty (fun y => (1 / l) * f y) := by
    intro f
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun y hy => ?_
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le f hy) hinv_pos.le
    · obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
      have hinf : Finset.univ.inf' Finset.univ_nonempty f = f y :=
        le_antisymm (Finset.inf'_le f hy) (Finset.le_inf' _ _ hmin)
      rw [hinf]
      exact Finset.inf'_le (fun y' => (1 / l) * f y') hy
  rw [hmul_inf]
  congr 1
  funext y
  rw [← StochasticBellman.supPrime_const_mul Finset.univ_nonempty hinv_pos]
  congr 1
  funext d
  exact (StochasticBellman.unnormalized_eq_inv_lambda_mul_normalized hl0
    (M.reward s d y) (M.transExpect s d y w)).symm

/-- Action-menu `Equiv` guard: for any state-dependent two-player game `G` and stationary
opponent policy `opp`, the `StochasticBellman.bellman` operator on `G.onePlayerMDP` at
`β = 1 - l` and scaled table `(1 / l) * v` equals `(1 / l)` times the `λ`-normalized
supremum over the plain `Fintype` action space `A s i`, transported through
`Game.onePlayerMDPMenuEquiv` (`StochasticBellman.sigmaFiberEquiv`). -/
theorem onePlayerMDP_bellman_inv_lambda_equiv {I : Type u} [Fintype I] [DecidableEq I]
    {B : S → I → Type w} [∀ s i, Fintype (B s i)]
    (G : Game B) (i : I) [∀ s, Nonempty (B s i)]
    (opp : Game.OpponentPhaseLaws B i Unit)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (v : S × Unit → ℝ) (s : S) :
    StochasticBellman.bellman (G.onePlayerMDP i id opp)
        (StochasticBellman.betaNNRealOfLambda l hl1) (fun x => (1 / l) * v x) (s, ()) =
      (1 / l) * Finset.univ.sup' Finset.univ_nonempty (fun a : B s i =>
        StochasticBellman.normalizedScore (G.onePlayerMDP i id opp) l v (s, ())
          ((G.onePlayerMDPMenuEquiv i id opp (s, ())).symm a).1) := by
  rw [StochasticBellman.bellman_eq_inv_lambda_mul_normalizedBellman _ hl0 hl1 v (s, ())]
  congr 1
  unfold StochasticBellman.normalizedBellman
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun act hact => ?_
    let a : B s i := G.onePlayerMDPMenuEquiv i id opp (s, ()) ⟨act, hact⟩
    have hval : ((G.onePlayerMDPMenuEquiv i id opp (s, ())).symm a).1 = act := by
      have hsym := G.onePlayerMDPMenuEquiv_symm_apply i id opp (s, ()) ⟨act, hact⟩
      exact congrArg Subtype.val hsym
    rw [← hval]
    exact Finset.le_sup'
      (fun b : B s i => StochasticBellman.normalizedScore (G.onePlayerMDP i id opp) l v (s, ())
        ((G.onePlayerMDPMenuEquiv i id opp (s, ())).symm b).1)
      (Finset.mem_univ a)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_
    exact Finset.le_sup'
      (StochasticBellman.normalizedScore (G.onePlayerMDP i id opp) l v (s, ()))
      ((G.onePlayerMDPMenuEquiv i id opp (s, ())).symm a).2

end ZeroSum

/-! ## Section 4: Proved Subclass A — All Finite Two-Player Zero-Sum Absorbing Games -/

/-- **Mertens--Neyman (1981) for All Finite Absorbing Games:**
Every finite two-player zero-sum absorbing game `(G, s₀)` possesses a unique
Mertens--Neyman uniform value `v : S → ℝ`. -/
theorem exists_uniformValue_of_isAbsorbingGame
    {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game (I := Fin 2) (S := S) A) (s₀ : S)
    (hAbs : Uniform.CardozoAbsorbing2026.IsAbsorbingGame G s₀) (hZ : IsZeroSum G) :
    ∃! v : S → ℝ, HasUniformValue G v := by
  obtain ⟨u, hu⟩ :=
    Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite G s₀ hAbs
  let v : S → ℝ := fun s => u s 0
  have huv : u = zeroSumPayoffVec v := by
    funext s i
    fin_cases i
    · rfl
    · change u s 1 = zeroSumPayoffVec v s 1
      simp only [zeroSumPayoffVec_one, v]
      linarith [isUniformEquilibriumPayoff_zeroSum_sum hZ hu s]
  rw [huv] at hu
  have hv : HasUniformValue G v :=
    (hasUniformValue_iff_isUniformEquilibriumPayoff hZ v).mpr hu
  exact ⟨v, hv, fun w hw => hasUniformValue_unique hw hv⟩

/-! ## Section 5: Proved Subclass B — Non-Absorbing Cyclic 2-State Game (P4 Benchmark) -/

/-- State space `{s0, s1}` of the P4 non-absorbing cyclic stochastic game benchmark. -/
abbrev P4State := Fin 2

/-- Action space `{A, B}` for each player in every state of the P4 benchmark. -/
abbrev P4Act (_s : P4State) (_i : Fin 2) := Fin 2

/-- Uniform `50/50` distribution on `Fin 2`. -/
def p4UniformMix : FinDist (Fin 2) where
  pmf _ := (1 / 2 : ℝ)
  nonneg _ := by norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

/-- Transition distribution `(1/3, 2/3)` on `Fin 2`. -/
def p4ThirdTwoThirds : FinDist P4State where
  pmf s := if s = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)
  nonneg s := by fin_cases s <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

/-- Transition distribution `(2/3, 1/3)` on `Fin 2`. -/
def p4TwoThirdsThird : FinDist P4State where
  pmf s := if s = 0 then (2 / 3 : ℝ) else (1 / 3 : ℝ)
  nonneg s := by fin_cases s <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

/-- Transition kernel of the P4 two-state non-absorbing zero-sum game matching
`benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json`:
- In state `s0 = 0`, every joint action transitions to `(1/2 s0, 1/2 s1)`.
- In state `s1 = 1`, matching actions `(0,0)/(1,1)` transition to `(1/3 s0, 2/3 s1)` and
  mismatched actions `(0,1)/(1,0)` transition to `(2/3 s0, 1/3 s1)`. -/
def p4Transition (s : P4State) (a : JointAction P4Act s) : FinDist P4State :=
  if s = 0 then p4UniformMix
  else if a 0 = a 1 then p4ThirdTwoThirds else p4TwoThirdsThird

/-- Exact rational stage payoffs of the P4 two-state non-absorbing zero-sum game:
- At `s0 = 0`: P1 receives `+2` on matching actions `(0,0)/(1,1)` and `0` on mismatch.
- At `s1 = 1`: P1 receives `-2` on matching actions `(0,0)/(1,1)` and `0` on mismatch.
- P2 receives the negative of P1's payoff. -/
def p4PayoffRat (s : P4State) (i : Fin 2) (a : JointAction P4Act s) : ℚ :=
  let r0 : ℚ := if s = 0 then (if a 0 = a 1 then 2 else 0) else (if a 0 = a 1 then -2 else 0)
  if i = 0 then r0 else -r0

/-- The P4 two-state non-absorbing cyclic zero-sum stochastic game on
`Uniform.MathEconLib991.Game`. -/
def p4TwoStateGame : Game (I := Fin 2) (S := P4State) P4Act :=
  Game.ofRat p4Transition p4PayoffRat

lemma p4TwoStateGame_isZeroSum : IsZeroSum p4TwoStateGame := by
  intro s a
  simp only [p4TwoStateGame, Game.ofRat, p4PayoffRat]
  fin_cases s <;> simp

/-- Every state of `p4TwoStateGame` is strictly non-absorbing (`P(s' = s | s, a) < 1`
for every state `s` and every joint action `a`). -/
theorem p4TwoStateGame_non_absorbing (s : P4State) (a : JointAction P4Act s) :
    (p4TwoStateGame.transition s a).pmf s < 1 := by
  fin_cases s
  · simp [p4TwoStateGame, Game.ofRat, p4Transition, p4UniformMix]
    norm_num
  · simp only [p4TwoStateGame, Game.ofRat, p4Transition]
    by_cases h : a 0 = a 1
    · simp [h, p4ThirdTwoThirds]; norm_num
    · simp [h, p4TwoThirdsThird]; norm_num

/-- Stationary uniform strategy `(1/2, 1/2)` for player `i` in `p4TwoStateGame`. -/
def p4Strat (i : Fin 2) : Strategy P4Act i :=
  fun _ _ => p4UniformMix

/-- Stationary uniform equilibrium profile `((1/2, 1/2), (1/2, 1/2))` in `p4TwoStateGame`. -/
def p4Profile : Profile P4Act :=
  twoPlayerProfile (p4Strat 0) (p4Strat 1)

private def p4JointEquiv (s : P4State) : JointAction P4Act s ≃ Fin 2 × Fin 2 where
  toFun a := (a 0, a 1)
  invFun p
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨x, y⟩; rfl

private def p4PairDist (d0 d1 : FinDist (Fin 2)) (s : P4State) : ∀ i : Fin 2, FinDist (P4Act s i)
  | ⟨0, _⟩ => d0
  | ⟨1, _⟩ => d1

private lemma p4_expect_joint_eq (d0 d1 : FinDist (Fin 2)) (s : P4State)
    (f : JointAction P4Act s → ℝ) :
    (FinDist.productD (p4PairDist d0 d1 s)).expect f =
      ∑ p : Fin 2 × Fin 2,
        d0.pmf p.1 * d1.pmf p.2 * f ((p4JointEquiv s).symm p) := by
  unfold FinDist.expect FinDist.productD
  dsimp only
  rw [← Equiv.sum_comp (p4JointEquiv s).symm]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact Fin.prod_univ_two (fun i : Fin 2 => (p4PairDist d0 d1 s i).pmf ((p4JointEquiv s).symm p i))

private lemma p4_stage_zero_when_p0_uniform (τ₁ : Strategy P4Act 1)
    (h : History P4Act) (s : P4State) :
    p4TwoStateGame.stage (twoPlayerProfile (p4Strat 0) τ₁) 0 0 h s =
      if s = 0 then 1 else -1 := by
  unfold Game.stage jointLaw
  have hlaw : (fun i : Fin 2 => twoPlayerProfile (p4Strat 0) τ₁ i h s) =
      p4PairDist p4UniformMix (τ₁ h s) s := by
    funext i; fin_cases i <;> rfl
  rw [hlaw, p4_expect_joint_eq]
  fin_cases s
  · have hd1 := (τ₁ h 0).sum_one
    rw [Fin.sum_univ_two] at hd1
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
      p4PayoffRat, p4JointEquiv, p4UniformMix]
    linarith
  · have hd1 := (τ₁ h 1).sum_one
    rw [Fin.sum_univ_two] at hd1
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
      p4PayoffRat, p4JointEquiv, p4UniformMix]
    linarith

private lemma p4_stage_zero_when_p1_uniform (τ₀ : Strategy P4Act 0)
    (h : History P4Act) (s : P4State) :
    p4TwoStateGame.stage (twoPlayerProfile τ₀ (p4Strat 1)) 0 0 h s =
      if s = 0 then 1 else -1 := by
  unfold Game.stage jointLaw
  have hlaw : (fun i : Fin 2 => twoPlayerProfile τ₀ (p4Strat 1) i h s) =
      p4PairDist (τ₀ h s) p4UniformMix s := by
    funext i; fin_cases i <;> rfl
  rw [hlaw, p4_expect_joint_eq]
  fin_cases s
  · have hd0 := (τ₀ h 0).sum_one
    rw [Fin.sum_univ_two] at hd0
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
      p4PayoffRat, p4JointEquiv, p4UniformMix]
    linarith
  · have hd0 := (τ₀ h 1).sum_one
    rw [Fin.sum_univ_two] at hd0
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
      p4PayoffRat, p4JointEquiv, p4UniformMix]
    linarith

private lemma p4_trans_next_zero_when_p0_uniform (τ₁ : Strategy P4Act 1)
    (h : History P4Act) (s : P4State) :
    (jointLaw (twoPlayerProfile (p4Strat 0) τ₁) h s).expect (fun a =>
      (p4TwoStateGame.transition s a).expect (fun s' : P4State => if s' = 0 then (1 : ℝ) else -1)) =
      0 := by
  unfold jointLaw
  have hlaw : (fun i : Fin 2 => twoPlayerProfile (p4Strat 0) τ₁ i h s) =
      p4PairDist p4UniformMix (τ₁ h s) s := by
    funext i; fin_cases i <;> rfl
  rw [hlaw, p4_expect_joint_eq]
  fin_cases s
  · simp [Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
      p4Transition, FinDist.expect, p4UniformMix]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
      p4Transition, FinDist.expect, p4JointEquiv, p4UniformMix,
      p4ThirdTwoThirds, p4TwoThirdsThird]
    ring

private lemma p4_trans_next_zero_when_p1_uniform (τ₀ : Strategy P4Act 0)
    (h : History P4Act) (s : P4State) :
    (jointLaw (twoPlayerProfile τ₀ (p4Strat 1)) h s).expect (fun a =>
      (p4TwoStateGame.transition s a).expect (fun s' : P4State => if s' = 0 then (1 : ℝ) else -1)) =
      0 := by
  unfold jointLaw
  have hlaw : (fun i : Fin 2 => twoPlayerProfile τ₀ (p4Strat 1) i h s) =
      p4PairDist (τ₀ h s) p4UniformMix s := by
    funext i; fin_cases i <;> rfl
  rw [hlaw, p4_expect_joint_eq]
  fin_cases s
  · simp [Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
      p4Transition, FinDist.expect, p4UniformMix]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
      p4Transition, FinDist.expect, p4JointEquiv, p4UniformMix,
      p4ThirdTwoThirds, p4TwoThirdsThird]
    ring

/-- Against `p4Strat 0`, EVERY date `t ≥ 1` has expected reward identically `0`,
for every history `h`, state `s`, and arbitrary history-dependent `τ₁`. -/
lemma p4_stage_succ_when_p0_uniform (τ₁ : Strategy P4Act 1) :
    ∀ (t : ℕ) (h : History P4Act) (s : P4State),
      p4TwoStateGame.stage (twoPlayerProfile (p4Strat 0) τ₁) 0 (t + 1) h s = 0
  | 0, h, s => by
    unfold Game.stage
    have hcongr :
        (jointLaw (twoPlayerProfile (p4Strat 0) τ₁) h s).expect (fun a =>
          (p4TwoStateGame.transition s a).expect (fun s' =>
            p4TwoStateGame.stage (twoPlayerProfile (p4Strat 0) τ₁) 0 0 (⟨s, a⟩ :: h) s')) =
        (jointLaw (twoPlayerProfile (p4Strat 0) τ₁) h s).expect (fun a =>
          (p4TwoStateGame.transition s a).expect (fun s' : P4State =>
            if s' = 0 then (1 : ℝ) else -1)) := by
      refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun s' => ?_
      exact p4_stage_zero_when_p0_uniform τ₁ (⟨s, a⟩ :: h) s'
    rw [hcongr]
    exact p4_trans_next_zero_when_p0_uniform τ₁ h s
  | t + 1, h, s => by
    unfold Game.stage
    calc (jointLaw (twoPlayerProfile (p4Strat 0) τ₁) h s).expect (fun a =>
          (p4TwoStateGame.transition s a).expect (fun s' =>
            p4TwoStateGame.stage (twoPlayerProfile (p4Strat 0) τ₁) 0 (t + 1) (⟨s, a⟩ :: h) s'))
        = (jointLaw (twoPlayerProfile (p4Strat 0) τ₁) h s).expect (fun _ => (0 : ℝ)) := by
          refine FinDist.expect_congr _ fun a => ?_
          calc (p4TwoStateGame.transition s a).expect (fun s' =>
                p4TwoStateGame.stage (twoPlayerProfile (p4Strat 0) τ₁) 0 (t + 1)
                  (⟨s, a⟩ :: h) s')
              = (p4TwoStateGame.transition s a).expect (fun _ => (0 : ℝ)) :=
                FinDist.expect_congr _ fun s' =>
                  p4_stage_succ_when_p0_uniform τ₁ t (⟨s, a⟩ :: h) s'
            _ = 0 := FinDist.expect_const _ 0
      _ = 0 := FinDist.expect_const _ 0

/-- Against `p4Strat 1`, EVERY date `t ≥ 1` has expected reward identically `0`,
for every history `h`, state `s`, and arbitrary history-dependent `τ₀`. -/
lemma p4_stage_succ_when_p1_uniform (τ₀ : Strategy P4Act 0) :
    ∀ (t : ℕ) (h : History P4Act) (s : P4State),
      p4TwoStateGame.stage (twoPlayerProfile τ₀ (p4Strat 1)) 0 (t + 1) h s = 0
  | 0, h, s => by
    unfold Game.stage
    have hcongr :
        (jointLaw (twoPlayerProfile τ₀ (p4Strat 1)) h s).expect (fun a =>
          (p4TwoStateGame.transition s a).expect (fun s' =>
            p4TwoStateGame.stage (twoPlayerProfile τ₀ (p4Strat 1)) 0 0 (⟨s, a⟩ :: h) s')) =
        (jointLaw (twoPlayerProfile τ₀ (p4Strat 1)) h s).expect (fun a =>
          (p4TwoStateGame.transition s a).expect (fun s' : P4State =>
            if s' = 0 then (1 : ℝ) else -1)) := by
      refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun s' => ?_
      exact p4_stage_zero_when_p1_uniform τ₀ (⟨s, a⟩ :: h) s'
    rw [hcongr]
    exact p4_trans_next_zero_when_p1_uniform τ₀ h s
  | t + 1, h, s => by
    unfold Game.stage
    calc (jointLaw (twoPlayerProfile τ₀ (p4Strat 1)) h s).expect (fun a =>
          (p4TwoStateGame.transition s a).expect (fun s' =>
            p4TwoStateGame.stage (twoPlayerProfile τ₀ (p4Strat 1)) 0 (t + 1) (⟨s, a⟩ :: h) s'))
        = (jointLaw (twoPlayerProfile τ₀ (p4Strat 1)) h s).expect (fun _ => (0 : ℝ)) := by
          refine FinDist.expect_congr _ fun a => ?_
          calc (p4TwoStateGame.transition s a).expect (fun s' =>
                p4TwoStateGame.stage (twoPlayerProfile τ₀ (p4Strat 1)) 0 (t + 1)
                  (⟨s, a⟩ :: h) s')
              = (p4TwoStateGame.transition s a).expect (fun _ => (0 : ℝ)) :=
                FinDist.expect_congr _ fun s' =>
                  p4_stage_succ_when_p1_uniform τ₀ t (⟨s, a⟩ :: h) s'
            _ = 0 := FinDist.expect_const _ 0
      _ = 0 := FinDist.expect_const _ 0

/-- Exact `λ`-normalized discounted value of `p4TwoStateGame` against any history-dependent
opponent deviation `τ₁`: identically `+λ` from `s0` and `-λ` from `s1`. -/
theorem p4TwoStateGame_discounted_dev1 (τ₁ : Strategy P4Act 1) (s : P4State) (l : ℝ) :
    discounted (p4TwoStateGame.stream s (twoPlayerProfile (p4Strat 0) τ₁) 0) l =
      if s = 0 then l else -l := by
  unfold discounted
  rw [tsum_eq_single 0]
  · simp only [pow_zero, mul_one, Game.stream, p4_stage_zero_when_p0_uniform]
    split_ifs <;> ring
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    simp [Game.stream, p4_stage_succ_when_p0_uniform]

/-- Exact `λ`-normalized discounted value of `p4TwoStateGame` against any history-dependent
deviation `τ₀` of player `0`: identically `+λ` from `s0` and `-λ` from `s1`. -/
theorem p4TwoStateGame_discounted_dev0 (τ₀ : Strategy P4Act 0) (s : P4State) (l : ℝ) :
    discounted (p4TwoStateGame.stream s (twoPlayerProfile τ₀ (p4Strat 1)) 0) l =
      if s = 0 then l else -l := by
  unfold discounted
  rw [tsum_eq_single 0]
  · simp only [pow_zero, mul_one, Game.stream, p4_stage_zero_when_p1_uniform]
    split_ifs <;> ring
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    simp [Game.stream, p4_stage_succ_when_p1_uniform]

/-- **Zero-Regret Discounted Equilibrium (`p4TwoStateGame_discounted_delivers_zero`):**
For every `0 < l < 1`, `p4Profile` is an exact (`ε = 0`) discounted Nash equilibrium of
`p4TwoStateGame` delivering `(l, -l)` at `s0` and `(-l, l)` at `s1`. At `l = 1/2`, this
exactly certifies `benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json`
with value vector `(1/2, -1/2)` at `s0` and `(-1/2, 1/2)` at `s1`. -/
theorem p4TwoStateGame_discounted_delivers_zero {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    p4TwoStateGame.Delivers (fun x => discounted x l)
      (zeroSumPayoffVec fun s => if s = 0 then l else -l) 0 p4Profile := by
  have h := delivers_of_guarantees
    (G := p4TwoStateGame)
    (E := fun x => discounted x l)
    (fun s σ => discounted_zeroSum p4TwoStateGame_isZeroSum s σ hl0 hl1)
    (v := fun s => if s = 0 then l else -l)
    (ε := 0) le_rfl
    (σ₀ := p4Strat 0) (σ₁ := p4Strat 1)
    (fun s τ₁ => by dsimp only; rw [p4TwoStateGame_discounted_dev1]; linarith)
    (fun s τ₀ => by dsimp only; rw [p4TwoStateGame_discounted_dev0]; linarith)
  simpa [p4Profile] using h

/-- **Explicit `1 / λ` Unnormalized Scaling Verification on `p4TwoStateGame`:**
For every `0 < l < 1`, the unnormalized discounted payoff (`β = 1 - l`) is `(1 / l)` times
the normalized value `±l`, i.e. identically `+1` from `s0` and `-1` from `s1`. -/
theorem p4TwoStateGame_unnormalized_exact {l : ℝ} (hl0 : 0 < l) (s : P4State) :
    StochasticBellman.unnormalizedDiscounted (p4TwoStateGame.stream s p4Profile 0)
        (betaOfLambda l) =
      if s = 0 then 1 else -1 := by
  rw [StochasticBellman.unnormalizedDiscounted_eq_inv_lambda_mul_discounted _ hl0]
  have hdisc := p4TwoStateGame_discounted_dev1 (p4Strat 1) s l
  change (1 / l) *
    discounted (p4TwoStateGame.stream s (twoPlayerProfile (p4Strat 0) (p4Strat 1)) 0) l = _
  rw [hdisc]
  have hne : l ≠ 0 := ne_of_gt hl0
  split_ifs <;> field_simp [hne]

/-- **`StochasticBellman.Model` Fixed-Point Verification on `p4TwoStateGame`:**
Against player `1`'s stationary uniform mix, player `0`'s reduced `onePlayerMDP`
satisfies both the normalized Bellman equation at `v(s) = ±l` and the `1 / λ`-scaled
unnormalized `StochasticBellman.bellman` equation at `(1 / l) * v(s) = ±1`. -/
theorem p4TwoStateGame_onePlayerMDP_bellman {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (s : P4State) :
    let opp : Game.OpponentPhaseLaws P4Act 0 Unit := fun _ _ _ _ => p4UniformMix
    let v : P4State × Unit → ℝ := fun x => if x.1 = 0 then l else -l
    StochasticBellman.normalizedBellman (p4TwoStateGame.onePlayerMDP 0 id opp) l v (s, ()) =
        v (s, ()) ∧
      StochasticBellman.bellman (p4TwoStateGame.onePlayerMDP 0 id opp)
        (StochasticBellman.betaNNRealOfLambda l hl1) (fun x => (1 / l) * v x) (s, ()) =
        if s = 0 then 1 else -1 := by
  intro opp v
  have hscore : ∀ a : Fin 2,
      StochasticBellman.normalizedScore (p4TwoStateGame.onePlayerMDP 0 id opp) l v (s, ()) ⟨s, a⟩ =
        v (s, ()) := by
    intro a
    unfold StochasticBellman.normalizedScore
    rw [Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
    unfold Game.mdpReward Game.mdpTransition
    dsimp only
    have hlaw : Game.mdpJointLaw opp s () a =
        FinDist.productD (p4PairDist (FinDist.pure a) p4UniformMix s) := by
      ext b
      unfold Game.mdpJointLaw FinDist.productD
      dsimp only
      refine Finset.prod_congr rfl fun j _ => ?_
      fin_cases j <;> simp [p4PairDist, opp, FinDist.pure]
    rw [hlaw]
    have hrew : (FinDist.productD (p4PairDist (FinDist.pure a) p4UniformMix s)).expect
          ((p4TwoStateGame.stageGame s).payoff 0) = if s = 0 then 1 else -1 := by
      rw [p4_expect_joint_eq]
      fin_cases s <;> fin_cases a <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
          p4PayoffRat, p4JointEquiv, p4UniformMix, FinDist.pure] <;> norm_num
    have hcont : ((FinDist.productD (p4PairDist (FinDist.pure a) p4UniformMix s)).bind fun b =>
          (p4TwoStateGame.transition s b).map fun s' => (s', id ())).expect v = 0 := by
      rw [FinDist.expect_bind]
      simp_rw [FinDist.expect_map]
      rw [p4_expect_joint_eq]
      fin_cases s <;> fin_cases a <;>
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, p4TwoStateGame, Game.ofRat,
          p4Transition, FinDist.expect, FinDist.pure, p4JointEquiv, p4UniformMix,
          p4ThirdTwoThirds, p4TwoThirdsThird, v] <;> ring
    rw [hrew, hcont]
    fin_cases s <;> simp [v]
  have hnorm :
      StochasticBellman.normalizedBellman (p4TwoStateGame.onePlayerMDP 0 id opp) l v (s, ()) =
        v (s, ()) := by
    unfold StochasticBellman.normalizedBellman
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun act hact => ?_
      let a : Fin 2 := p4TwoStateGame.onePlayerMDPMenuEquiv 0 id opp (s, ()) ⟨act, hact⟩
      have hval : (⟨s, a⟩ : Σ s' : P4State, P4Act s' 0) = act := by
        have hsym := p4TwoStateGame.onePlayerMDPMenuEquiv_symm_apply 0 id opp (s, ()) ⟨act, hact⟩
        exact congrArg Subtype.val hsym
      rw [← hval, hscore a]
    · have hmem : (⟨s, (0 : Fin 2)⟩ : Σ s' : P4State, P4Act s' 0) ∈
          (p4TwoStateGame.onePlayerMDP 0 id opp).menu (s, ()) :=
        StochasticBellman.mem_sigmaFiberMenu_mk _ s 0
      rw [← hscore 0]
      exact Finset.le_sup'
        (StochasticBellman.normalizedScore (p4TwoStateGame.onePlayerMDP 0 id opp) l v (s, ())) hmem
  refine ⟨hnorm, ?_⟩
  rw [StochasticBellman.bellman_eq_inv_lambda_mul_normalizedBellman _ hl0 hl1 v (s, ()), hnorm]
  have hne : l ≠ 0 := ne_of_gt hl0
  fin_cases s <;> simp [v] <;> field_simp [hne]

/-- Exact finite-horizon Cesàro average of `p4TwoStateGame` against any history-dependent
opponent deviation `τ₁`: identically `±1 / n`. -/
theorem p4TwoStateGame_average_dev1 (τ₁ : Strategy P4Act 1) (s : P4State) {n : ℕ} (hn : 1 ≤ n) :
    average (p4TwoStateGame.stream s (twoPlayerProfile (p4Strat 0) τ₁) 0) n =
      (if s = 0 then (1 : ℝ) else -1) / (n : ℝ) := by
  unfold average
  have hsum : (∑ t ∈ range n, p4TwoStateGame.stream s (twoPlayerProfile (p4Strat 0) τ₁) 0 t) =
      if s = 0 then 1 else -1 := by
    rw [Finset.sum_eq_single 0]
    · exact p4_stage_zero_when_p0_uniform τ₁ [] s
    · intro t _ ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      exact p4_stage_succ_when_p0_uniform τ₁ k [] s
    · intro h0
      exact (h0 (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))).elim
  rw [hsum]

/-- Exact finite-horizon Cesàro average of `p4TwoStateGame` against any history-dependent
deviation `τ₀` of player `0`: identically `±1 / n`. -/
theorem p4TwoStateGame_average_dev0 (τ₀ : Strategy P4Act 0) (s : P4State) {n : ℕ} (hn : 1 ≤ n) :
    average (p4TwoStateGame.stream s (twoPlayerProfile τ₀ (p4Strat 1)) 0) n =
      (if s = 0 then (1 : ℝ) else -1) / (n : ℝ) := by
  unfold average
  have hsum : (∑ t ∈ range n, p4TwoStateGame.stream s (twoPlayerProfile τ₀ (p4Strat 1)) 0 t) =
      if s = 0 then 1 else -1 := by
    rw [Finset.sum_eq_single 0]
    · exact p4_stage_zero_when_p1_uniform τ₀ [] s
    · intro t _ ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      exact p4_stage_succ_when_p1_uniform τ₀ k [] s
    · intro h0
      exact (h0 (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))).elim
  rw [hsum]

/-- **Mertens--Neyman Uniform Value for the Non-Absorbing Cyclic P4 Benchmark:**
`p4TwoStateGame` possesses the unique Mertens--Neyman uniform value `v(s0) = v(s1) = 0`,
witnessed explicitly by the stationary uniform pair `(p4Strat 0, p4Strat 1)` across all
long horizons `n ≥ ⌈1/ε⌉ + 1` and all small first-stage weights `0 < l ≤ min (1/2) ε`. -/
theorem p4TwoStateGame_hasUniformValue :
    HasUniformValue p4TwoStateGame (fun _ => 0) := by
  intro ε hε
  let N : ℕ := Nat.ceil (1 / ε) + 1
  let l₀ : ℝ := min (1 / 2) ε
  have hNpos : 0 < N := Nat.succ_pos _
  have hl0pos : 0 < l₀ := lt_min (by norm_num) hε
  have hl0lt : l₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨p4Strat 0, p4Strat 1, N, l₀, hNpos, hl0pos, hl0lt, ?_, ?_⟩
  · intro n hn
    have hn1 : 1 ≤ n := le_trans (Nat.succ_le_iff.mpr hNpos) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hinv : 1 / (n : ℝ) ≤ ε := by
      have hceil : (1 / ε) ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
      have hleN : (Nat.ceil (1 / ε) : ℝ) ≤ (n : ℝ) := by
        have hnat : Nat.ceil (1 / ε) ≤ n := le_trans (Nat.le_succ _) hn
        exact_mod_cast hnat
      have h1 : 1 / ε ≤ (n : ℝ) := le_trans hceil hleN
      rw [div_le_iff₀ hn_pos]
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    constructor
    · intro s τ₁
      dsimp only
      rw [p4TwoStateGame_average_dev1 τ₁ s hn1]
      split_ifs
      · linarith [div_pos one_pos hn_pos]
      · rw [neg_div]; linarith
    · intro s τ₀
      dsimp only
      rw [p4TwoStateGame_average_dev0 τ₀ s hn1]
      split_ifs
      · linarith
      · rw [neg_div]; linarith [div_pos one_pos hn_pos]
  · intro l hlpos hlle
    have hlε : l ≤ ε := le_trans hlle (min_le_right _ _)
    constructor
    · intro s τ₁
      dsimp only
      rw [p4TwoStateGame_discounted_dev1 τ₁ s l]
      fin_cases s <;> simp <;> linarith
    · intro s τ₀
      dsimp only
      rw [p4TwoStateGame_discounted_dev0 τ₀ s l]
      fin_cases s <;> simp <;> linarith

end Uniform.Phase10.MertensNeyman1981
