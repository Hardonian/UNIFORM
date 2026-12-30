/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.CardozoAbsorbing2026
public import Uniform.Cert.QuotientField
public import Uniform.MathEconLib991BellmanBridge
public import Uniform.MathEconLib991Core
public import Uniform.Phase10.MertensNeyman1981

/-!
# P4: Solan--Vieille (2002) Uniform Correlated Equilibrium on `Uniform.MathEconLib991.Game`

This module formalizes the statement, autonomous correlation-device architecture,
Abel/Cesàro transfer, convex-hull closure, P5 `Game.Delivers` bridge reuse, and proved
subclasses for Solan--Vieille (2002) multiplayer uniform correlated equilibrium on
`Uniform.MathEconLib991.Game`:

1. **Finite Autonomous Correlation Devices (`CorrelationDevice A`):**
   - A finite signal space `Ω`, public correlation lottery `law : FinDist Ω`, and
     signal-indexed recommended behavioral profile `rec : Ω → Profile A`.
   - Player `i` observes private signal `ω` and may deviate via any signal-contingent
     behavioral strategy map `δ : Ω → Strategy A i`, generating `correlatedDevStream`.
   - Exact linearity of stage expectations, Cesàro averages, normalized discounted sums,
     and unnormalized `1 / λ`-scaled discounted sums under `D.law.expect`.
2. **Uniform Correlated Equilibrium Payoff & Structural Closure:**
   - `CorrelatedDelivers`, `IsUniformCorrelatedEquilibriumPayoff`, and
     `SolanVieille2002CorrelatedEqStmt`.
   - `correlatedDelivers_of_delivers` and
     `isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff`: every Nash
     `Game.Delivers` / `IsUniformEquilibriumPayoff` witness embeds into a singleton
     correlation device.
   - `correlatedDelivers_average_to_discounted` and
     `hasUniformCorrelatedPayoffs_iff_joint`: full Abel/Cesàro average-to-discounted
     transfer for correlated devices.
   - `CorrelationDevice.mixture`, `correlatedDelivers_mixture`, and
     `isUniformCorrelatedEquilibriumPayoff_convex`: finite convex-hull closure of
     uniform correlated equilibrium payoffs on any finite stochastic game `G`.
   - `isUniformCorrelatedEquilibriumPayoff_scale`: positive payoff scaling invariance.
3. **Proved Subclasses & P5 Bridge Reuse:**
   - `solanVieille2002_correlatedDelivers_exact` and
     `solanVieille2002_isUniformCorrelatedEquilibriumPayoff_exact` (plus scaled
     `solanVieille2002Scaled_isUniformCorrelatedEquilibriumPayoff_exact`): reuses P5's
     Sturm-certified zero-regret `Uniform.Cert.QuotientField.svExact_delivers_average`
     bridge on the 4-player Solan--Vieille quitting game.
   - `exists_uniformCorrelatedEquilibrium_of_isAbsorbingGame` and
     `exists_uniformCorrelatedEquilibrium_quitting_finite`: every finite `n`-player
     absorbing game and quitting game possesses a uniform correlated equilibrium payoff
     (via `CardozoAbsorbing2026`).
   - `p4TwoStateGame_isUniformCorrelatedEquilibriumPayoff`: non-absorbing cyclic
     2-state game uniform correlated equilibrium at payoff `(0, 0)`.

**Scope note:** The general universal theorem `SolanVieille2002CorrelatedEqStmt` for
arbitrary multi-state non-absorbing multiplayer stochastic games (requiring recursive
public/private communication-device construction and statistical deviation testing on
irreducible communicating components, Solan--Vieille 2002) remains an open Phase 11
frontier beyond the proved subclasses above.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.Phase10.SolanVieille2002CE

open Uniform.MathEconLib991
open Uniform.MathEconLib991.SolanVieille2002
open Uniform.Phase7
open Uniform.Cert.QuotientField
open Uniform.Phase10.MertensNeyman1981

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

universe u v w

/-! ## Section 1: Finite Autonomous Correlation Devices & Linearity -/

section Correlated

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)]

/-- A finite autonomous correlation device over a finite stochastic game `Game A`:
a finite private-signal space `Ω`, a public distribution `law : FinDist Ω`, and
a recommended behavioral strategy profile `rec ω : Profile A` for each realization `ω`. -/
structure CorrelationDevice (A : S → I → Type w) [∀ s i, Fintype (A s i)] where
  /-- Finite set of correlation signals. -/
  Ω : Type
  /-- Finiteness of the signal space. -/
  [fintypeΩ : Fintype Ω]
  /-- Public correlation lottery over signals. -/
  law : FinDist Ω
  /-- Recommended behavioral profile for each realized signal. -/
  recommend : Ω → Profile A

attribute [instance] CorrelationDevice.fintypeΩ

/-- Expected stage reward at date `t` under correlation device `D`. -/
def correlatedStage (G : Game A) (D : CorrelationDevice A) (i : I) (t : ℕ)
    (h : History A) (s : S) : ℝ :=
  D.law.expect fun ω => G.stage (D.recommend ω) i t h s

/-- Expected initial-state payoff stream under correlation device `D`. -/
def correlatedStream (G : Game A) (D : CorrelationDevice A) (s : S) (i : I) (t : ℕ) : ℝ :=
  D.law.expect fun ω => G.stream s (D.recommend ω) i t

/-- Expected initial-state payoff stream when player `i` deviates via the
signal-contingent strategy map `δ : D.Ω → Strategy A i`. -/
def correlatedDevStream (G : Game A) (D : CorrelationDevice A) (s : S) (i : I)
    (δ : D.Ω → Strategy A i) (t : ℕ) : ℝ :=
  D.law.expect fun ω => G.stream s (Function.update (D.recommend ω) i (δ ω)) i t

lemma abs_correlatedStream_le_payoffBound (G : Game A) (D : CorrelationDevice A)
    (s : S) (i : I) (t : ℕ) :
    |correlatedStream G D s i t| ≤ G.payoffBound :=
  D.law.abs_expect_le fun ω => G.abs_stream_le_payoffBound s (D.recommend ω) i t

lemma abs_correlatedDevStream_le_payoffBound (G : Game A) (D : CorrelationDevice A)
    (s : S) (i : I) (δ : D.Ω → Strategy A i) (t : ℕ) :
    |correlatedDevStream G D s i δ t| ≤ G.payoffBound :=
  D.law.abs_expect_le fun ω =>
    G.abs_stream_le_payoffBound s (Function.update (D.recommend ω) i (δ ω)) i t

/-- Cesàro average commutes with finite expectation over correlation signals. -/
lemma average_expect_finDist {Ω : Type*} [Fintype Ω] (d : FinDist Ω)
    (f : Ω → ℕ → ℝ) (n : ℕ) :
    average (fun t => d.expect (fun ω => f ω t)) n =
      d.expect (fun ω => average (f ω) n) := by
  unfold average FinDist.expect
  rw [Finset.sum_comm]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Normalized discounted payoff commutes with finite expectation over correlation signals. -/
lemma discounted_expect_finDist {Ω : Type*} [Fintype Ω] (d : FinDist Ω)
    (f : Ω → ℕ → ℝ) {B l : ℝ} (hf : ∀ ω t, |f ω t| ≤ B)
    (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (fun t => d.expect (fun ω => f ω t)) l =
      d.expect (fun ω => discounted (f ω) l) := by
  unfold discounted FinDist.expect
  have hterm : ∀ t : ℕ,
      l * (1 - l) ^ t * (∑ ω : Ω, d.pmf ω * f ω t) =
        ∑ ω : Ω, d.pmf ω * (l * (1 - l) ^ t * f ω t) := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  simp_rw [hterm]
  have hs : ∀ ω ∈ (Finset.univ : Finset Ω),
      Summable (fun t : ℕ => d.pmf ω * (l * (1 - l) ^ t * f ω t)) := by
    intro ω _
    exact (discounted_summable (hf ω) hl0 hl1).mul_left (d.pmf ω)
  rw [Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [tsum_mul_left]

lemma average_correlatedStream (G : Game A) (D : CorrelationDevice A)
    (s : S) (i : I) (n : ℕ) :
    average (correlatedStream G D s i) n =
      D.law.expect fun ω => average (G.stream s (D.recommend ω) i) n :=
  average_expect_finDist D.law (fun ω => G.stream s (D.recommend ω) i) n

lemma average_correlatedDevStream (G : Game A) (D : CorrelationDevice A)
    (s : S) (i : I) (δ : D.Ω → Strategy A i) (n : ℕ) :
    average (correlatedDevStream G D s i δ) n =
      D.law.expect fun ω => average (G.stream s (Function.update (D.recommend ω) i (δ ω)) i) n :=
  average_expect_finDist D.law
    (fun ω => G.stream s (Function.update (D.recommend ω) i (δ ω)) i) n

lemma discounted_correlatedStream (G : Game A) (D : CorrelationDevice A)
    (s : S) (i : I) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (correlatedStream G D s i) l =
      D.law.expect fun ω => discounted (G.stream s (D.recommend ω) i) l :=
  discounted_expect_finDist D.law (fun ω => G.stream s (D.recommend ω) i)
    (fun ω t => G.abs_stream_le_payoffBound s (D.recommend ω) i t) hl0 hl1

lemma discounted_correlatedDevStream (G : Game A) (D : CorrelationDevice A)
    (s : S) (i : I) (δ : D.Ω → Strategy A i) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted (correlatedDevStream G D s i δ) l =
      D.law.expect fun ω => discounted (G.stream s (Function.update (D.recommend ω) i (δ ω)) i) l :=
  discounted_expect_finDist D.law
    (fun ω => G.stream s (Function.update (D.recommend ω) i (δ ω)) i)
    (fun ω t => G.abs_stream_le_payoffBound s (Function.update (D.recommend ω) i (δ ω)) i t)
    hl0 hl1

/-- Explicit `1 / λ` discount scaling guard for correlated streams: unnormalized discounted
correlated payoff at `β = 1 - l` equals `(1 / l)` times the `l`-normalized correlated
discounted payoff. -/
theorem unnormalizedDiscounted_correlatedStream (G : Game A) (D : CorrelationDevice A)
    (s : S) (i : I) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    StochasticBellman.unnormalizedDiscounted (correlatedStream G D s i) (betaOfLambda l) =
      (1 / l) * D.law.expect (fun ω => discounted (G.stream s (D.recommend ω) i) l) := by
  rw [StochasticBellman.unnormalizedDiscounted_eq_inv_lambda_mul_discounted _ hl0,
    discounted_correlatedStream G D s i hl0 hl1]

/-! ## Section 2: Correlated Delivery, Abel Transfer, and Convex-Hull Closure -/

/-- Under evaluator `E`, correlation device `D` delivers target payoff `v` within `ε`
and no player `i` can gain more than `ε` by any signal-contingent deviation `δ`. -/
def CorrelatedDelivers (G : Game A) (E : (ℕ → ℝ) → ℝ) (v : S → I → ℝ) (ε : ℝ)
    (D : CorrelationDevice A) : Prop :=
  ∀ s i,
    |E (correlatedStream G D s i) - v s i| ≤ ε ∧
    ∀ δ : D.Ω → Strategy A i,
      E (correlatedDevStream G D s i δ) ≤ E (correlatedStream G D s i) + ε

/-- A vector `v : S → I → ℝ` is a uniform correlated equilibrium payoff of `G` when for
every `ε > 0`, a single finite autonomous correlation device `D` delivers `v` within `ε`
simultaneously across all long finite horizons `n ≥ N` and all small first-stage weights
`0 < l ≤ l₀`. -/
def IsUniformCorrelatedEquilibriumPayoff (G : Game A) (v : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (D : CorrelationDevice A) (N : ℕ) (l₀ : ℝ),
      0 < N ∧ 0 < l₀ ∧ l₀ < 1 ∧
      (∀ n ≥ N, CorrelatedDelivers G (fun x => average x n) v ε D) ∧
      (∀ l : ℝ, 0 < l → l ≤ l₀ → CorrelatedDelivers G (fun x => discounted x l) v ε D)

/-- Universal statement of Solan--Vieille (2002) on `Uniform.MathEconLib991.Game`:
every finite multiplayer stochastic game with nonempty finite action spaces possesses
a uniform correlated equilibrium payoff. -/
def SolanVieille2002CorrelatedEqStmt : Prop :=
  ∀ {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A),
    ∃ v : S → I → ℝ, IsUniformCorrelatedEquilibriumPayoff G v

lemma CorrelatedDelivers.mono_eps {G : Game A} {E : (ℕ → ℝ) → ℝ} {v : S → I → ℝ}
    {ε₁ ε₂ : ℝ} {D : CorrelationDevice A} (hε : ε₁ ≤ ε₂)
    (hD : CorrelatedDelivers G E v ε₁ D) :
    CorrelatedDelivers G E v ε₂ D := by
  intro s i
  refine ⟨le_trans (hD s i).1 hε, fun δ => ?_⟩
  linarith [(hD s i).2 δ]

/-- Trivial singleton correlation device recommending a single profile `σ`. -/
def CorrelationDevice.ofProfile (σ : Profile A) : CorrelationDevice A where
  Ω := Unit
  law := FinDist.pure ()
  recommend _ := σ

@[simp]
lemma correlatedStream_ofProfile (G : Game A) (σ : Profile A) (s : S) (i : I) :
    correlatedStream G (CorrelationDevice.ofProfile σ) s i = G.stream s σ i := by
  funext t
  exact FinDist.expect_pure () (fun _ => G.stream s σ i t)

@[simp]
lemma correlatedDevStream_ofProfile (G : Game A) (σ : Profile A) (s : S) (i : I)
    (δ : (CorrelationDevice.ofProfile σ).Ω → Strategy A i) :
    correlatedDevStream G (CorrelationDevice.ofProfile σ) s i δ =
      G.stream s (Function.update σ i (δ ())) i := by
  funext t
  exact FinDist.expect_pure () (fun ω => G.stream s (Function.update σ i (δ ω)) i t)

/-- Every Nash `Game.Delivers` witness embeds directly as a `CorrelatedDelivers` witness. -/
theorem correlatedDelivers_of_delivers (G : Game A) {E : (ℕ → ℝ) → ℝ}
    {v : S → I → ℝ} {ε : ℝ} {σ : Profile A} (hdel : G.Delivers E v ε σ) :
    CorrelatedDelivers G E v ε (CorrelationDevice.ofProfile σ) := by
  rw [Game.delivers_iff] at hdel
  intro s i
  rw [correlatedStream_ofProfile]
  refine ⟨(hdel s i).1, fun δ => ?_⟩
  rw [correlatedDevStream_ofProfile]
  exact (hdel s i).2 (δ ())

/-- Every uniform equilibrium payoff is automatically a uniform correlated equilibrium payoff. -/
theorem isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff
    (G : Game A) {v : S → I → ℝ} (hv : G.IsUniformEquilibriumPayoff v) :
    IsUniformCorrelatedEquilibriumPayoff G v := by
  intro ε hε
  obtain ⟨σ, N, l₀, hN, hl0, hl1, havg, hdisc⟩ := hv ε hε
  exact ⟨CorrelationDevice.ofProfile σ, N, l₀, hN, hl0, hl1,
    fun n hn => correlatedDelivers_of_delivers G (havg n hn),
    fun l hlpos hlle => correlatedDelivers_of_delivers G (hdisc l hlpos hlle)⟩

/-- **Abel/Cesàro Transfer for Correlated Devices:**
A single correlation device delivering Cesàro averages within `ε` also delivers discounted
correlated payoffs within `2ε` for all sufficiently small `l ≤ l₀`, with one threshold `l₀`
independent of all signal-contingent deviations `δ`. -/
theorem correlatedDelivers_average_to_discounted (G : Game A) (D : CorrelationDevice A)
    {v : S → I → ℝ} {ε : ℝ} {N : ℕ} (hN : 1 ≤ N) (hε : 0 < ε)
    (havg : ∀ n ≥ N, CorrelatedDelivers G (fun x => average x n) v ε D) :
    let Bv : ℝ := ∑ s : S, ∑ i : I, |v s i|
    let Btot : ℝ := G.payoffBound + Bv
    let l₀ : ℝ := min (1 / 2) (ε / (4 * ((2 * Btot) * (N : ℝ) ^ 2 + 1)))
    0 < l₀ ∧ l₀ < 1 ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        CorrelatedDelivers G (fun x => discounted x l) v (2 * ε) D := by
  intro Bv Btot l₀
  have hBvnonneg : 0 ≤ Bv :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => abs_nonneg (v s i)
  have hBtot : 0 ≤ Btot := add_nonneg G.payoffBound_nonneg hBvnonneg
  have hthr := abel_avg_to_disc_l0 (B := Btot) (e := ε) (N := N) hBtot hε hN
  refine ⟨hth.1, hth.2.1, ?_⟩
  · intro l hl0 hl_le
    have hl1 : l < 1 := lt_of_le_of_lt hl_le hth.2.1
    have hconstB : ∀ s i, |v s i| ≤ Btot := fun s i => by
      have h := Game.abs_target_le_sum v s i
      dsimp [Btot, Bv]
      linarith [h, G.payoffBound_nonneg]
    have hstreamB : ∀ s i t, |correlatedStream G D s i t| ≤ Btot := fun s i t =>
      le_trans (abs_correlatedStream_le_payoffBound G D s i t) (by dsimp [Btot]; linarith)
    have hdevB : ∀ s i δ t, |correlatedDevStream G D s i δ t| ≤ Btot := fun s i δ t =>
      le_trans (abs_correlatedDevStream_le_payoffBound G D s i δ t) (by dsimp [Btot]; linarith)
    intro s i
    constructor
    · have hupper : discounted (correlatedStream G D s i) l ≤
          discounted (fun _ => v s i) l + 2 * ε := by
        refine hth.2.2 (hstreamB s i) (fun _ => hconstB s i) ?_ l hl0 hl_le
        intro n hn
        have hn1 : 1 ≤ n := le_trans hN hn
        have hval := abs_le.mp ((havg n hn s i).1)
        simpa [average_const (v s i) hn1] using
          (show average (correlatedStream G D s i) n ≤ v s i + ε by linarith)
      have hlower : discounted (fun _ => v s i) l ≤
          discounted (correlatedStream G D s i) l + 2 * ε := by
        refine hth.2.2 (fun _ => hconstB s i) (hstreamB s i) ?_ l hl0 hl_le
        intro n hn
        have hn1 : 1 ≤ n := le_trans hN hn
        have hval := abs_le.mp ((havg n hn s i).1)
        simpa [average_const (v s i) hn1] using
          (show v s i ≤ average (correlatedStream G D s i) n + ε by linarith)
      rw [discounted_const (v s i) l hl0 hl1] at hupper hlower
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro δ
      exact hth.2.2 (hdevB s i δ) (hstreamB s i)
        (fun n hn => (havg n hn s i).2 δ) l hl0 hl_le
  where
    hth := abel_avg_to_disc_l0 (B := G.payoffBound + ∑ s : S, ∑ i : I, |v s i|)
      (e := ε) (N := N)
      (add_nonneg G.payoffBound_nonneg
        (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => abs_nonneg (v s i)))
      hε hN

/-- Average-only uniform correlated equilibrium payoffs coincide with joint
Cesàro-and-discounted uniform correlated equilibrium payoffs. -/
theorem hasUniformCorrelatedPayoffs_iff_joint (G : Game A) (v : S → I → ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ (D : CorrelationDevice A) (N : ℕ), 0 < N ∧
      ∀ n ≥ N, CorrelatedDelivers G (fun x => average x n) v ε D) ↔
      IsUniformCorrelatedEquilibriumPayoff G v := by
  constructor
  · intro havgOnly ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨D, N, hN, havg⟩ := havgOnly (ε / 2) hε2
    have hres := correlatedDelivers_average_to_discounted G D (Nat.succ_le_iff.mpr hN) hε2 havg
    refine ⟨D, N, _, hN, hres.1, hres.2.1, ?_, ?_⟩
    · intro n hn
      exact (havg n hn).mono_eps (by linarith)
    · intro l hlpos hlle
      have h := hres.2.2 l hlpos hlle
      simpa [show 2 * (ε / 2) = ε by ring] using h
  · intro hv ε hε
    obtain ⟨D, N, -, hN, -, -, havg, -⟩ := hv ε hε
    exact ⟨D, N, hN, havg⟩

/-- Finite convex mixture of a family of correlation devices `D : K → CorrelationDevice A`
weighted by a public lottery `p : FinDist K`. -/
def CorrelationDevice.mixture {K : Type} [Fintype K]
    (p : FinDist K) (D : K → CorrelationDevice A) : CorrelationDevice A where
  Ω := Σ k : K, (D k).Ω
  law := p.bind fun k => (D k).law.map (fun ω => (⟨k, ω⟩ : Σ k' : K, (D k').Ω))
  recommend x := (D x.1).recommend x.2

lemma correlatedStream_mixture {K : Type} [Fintype K]
    (G : Game A) (p : FinDist K) (D : K → CorrelationDevice A)
    (s : S) (i : I) (t : ℕ) :
    correlatedStream G (CorrelationDevice.mixture p D) s i t =
      p.expect fun k => correlatedStream G (D k) s i t := by
  unfold correlatedStream CorrelationDevice.mixture
  simp only [FinDist.expect_bind, FinDist.expect_map]

lemma correlatedDevStream_mixture {K : Type} [Fintype K]
    (G : Game A) (p : FinDist K) (D : K → CorrelationDevice A)
    (s : S) (i : I) (δ : (Σ k : K, (D k).Ω) → Strategy A i) (t : ℕ) :
    correlatedDevStream G (CorrelationDevice.mixture p D) s i δ t =
      p.expect fun k => correlatedDevStream G (D k) s i (fun ω => δ ⟨k, ω⟩) t := by
  unfold correlatedDevStream CorrelationDevice.mixture
  simp only [FinDist.expect_bind, FinDist.expect_map]

/-- Mixing correlation devices `D k` that each deliver `v k` within `ε` under a linear
evaluator (Cesàro average or discounted sum) delivers the convex combination
`∑ k, p k * v k` within the same tolerance `ε`. -/
lemma correlatedDelivers_mixture_of_linear {K : Type} [Fintype K]
    (G : Game A) (p : FinDist K) (D : K → CorrelationDevice A)
    (E : (ℕ → ℝ) → ℝ)
    (hLin : ∀ (f : K → ℕ → ℝ),
      (∀ k t, |f k t| ≤ G.payoffBound) →
      E (fun t => p.expect fun k => f k t) = p.expect fun k => E (f k))
    {v : K → S → I → ℝ} {ε : ℝ}
    (hD : ∀ k, CorrelatedDelivers G E (v k) ε (D k)) :
    CorrelatedDelivers G E (fun s i => p.expect fun k => v k s i) ε
      (CorrelationDevice.mixture p D) := by
  intro s i
  have hbase : E (correlatedStream G (CorrelationDevice.mixture p D) s i) =
      p.expect fun k => E (correlatedStream G (D k) s i) := by
    have hfun : correlatedStream G (CorrelationDevice.mixture p D) s i =
        fun t => p.expect fun k => correlatedStream G (D k) s i t :=
      funext fun t => correlatedStream_mixture G p D s i t
    rw [hfun]
    exact hLin (fun k => correlatedStream G (D k) s i)
      (fun k t => abs_correlatedStream_le_payoffBound G (D k) s i t)
  constructor
  · rw [hbase]
    have hsub :
        (p.expect fun k => E (correlatedStream G (D k) s i)) - (p.expect fun k => v k s i) =
          p.expect fun k => E (correlatedStream G (D k) s i) - v k s i := by
      unfold FinDist.expect
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsub]
    exact p.abs_expect_le fun k => (hD k s i).1
  · intro δ
    have hdev : E (correlatedDevStream G (CorrelationDevice.mixture p D) s i δ) =
        p.expect fun k => E (correlatedDevStream G (D k) s i (fun ω => δ ⟨k, ω⟩)) := by
      have hfun : correlatedDevStream G (CorrelationDevice.mixture p D) s i δ =
          fun t => p.expect fun k => correlatedDevStream G (D k) s i (fun ω => δ ⟨k, ω⟩) t :=
        funext fun t => correlatedDevStream_mixture G p D s i δ t
      rw [hfun]
      exact hLin (fun k => correlatedDevStream G (D k) s i (fun ω => δ ⟨k, ω⟩))
        (fun k t => abs_correlatedDevStream_le_payoffBound G (D k) s i _ t)
    rw [hbase, hdev]
    calc (p.expect fun k => E (correlatedDevStream G (D k) s i (fun ω => δ ⟨k, ω⟩)))
        ≤ p.expect fun k => E (correlatedStream G (D k) s i) + ε :=
          p.expect_mono fun k => (hD k s i).2 (fun ω => δ ⟨k, ω⟩)
      _ = (p.expect fun k => E (correlatedStream G (D k) s i)) + p.expect (fun _ => ε) :=
          p.expect_add _ _
      _ = (p.expect fun k => E (correlatedStream G (D k) s i)) + ε := by
          rw [p.expect_const]

/-- **Convex Hull Closure of Uniform Correlated Equilibrium Payoffs:**
For any finite stochastic game `G`, any finite convex combination `∑ k, p k * v k` of
uniform correlated equilibrium payoffs is again a uniform correlated equilibrium payoff. -/
theorem isUniformCorrelatedEquilibriumPayoff_convex {K : Type} [Fintype K]
    (G : Game A) (p : FinDist K) (v : K → S → I → ℝ)
    (hv : ∀ k, IsUniformCorrelatedEquilibriumPayoff G (v k)) :
    IsUniformCorrelatedEquilibriumPayoff G (fun s i => p.expect fun k => v k s i) := by
  rw [← hasUniformCorrelatedPayoffs_iff_joint]
  intro ε hε
  have hex : ∀ k : K, ∃ (D : CorrelationDevice A) (N : ℕ), 0 < N ∧
      ∀ n ≥ N, CorrelatedDelivers G (fun x => average x n) (v k) ε D := by
    intro k
    obtain ⟨D, N, -, hN, -, -, havg, -⟩ := hv k ε hε
    exact ⟨D, N, hN, havg⟩
  choose D N hN havg using hex
  let Nmax : ℕ := Finset.univ.sup N + 1
  refine ⟨CorrelationDevice.mixture p D, Nmax, Nat.succ_pos _, fun n hn => ?_⟩
  refine correlatedDelivers_mixture_of_linear G p D (fun x => average x n)
    (fun f _ => average_expect_finDist p f n) (fun k => havg k n ?_)
  have hk : N k ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ k)
  omega

/-- Positive payoff scaling transports uniform correlated equilibrium payoffs. -/
theorem isUniformCorrelatedEquilibriumPayoff_scale (G : Game A) {c : ℝ} (hc : 0 < c)
    {v : S → I → ℝ} (hv : IsUniformCorrelatedEquilibriumPayoff G v) :
    IsUniformCorrelatedEquilibriumPayoff (G.scale c) (fun s i => c * v s i) := by
  rw [← hasUniformCorrelatedPayoffs_iff_joint]
  intro ε hε
  have hεc : 0 < ε / c := div_pos hε hc
  obtain ⟨D, N, -, hN, -, -, havg, -⟩ := hv (ε / c) hεc
  refine ⟨D, N, hN, fun n hn s i => ?_⟩
  have hbase : correlatedStream (G.scale c) D s i =
      fun t => c * correlatedStream G D s i t := by
    funext t
    unfold correlatedStream
    simp only [G.stream_scale]
    exact D.law.expect_mul_const c _
  have hdev : ∀ δ, correlatedDevStream (G.scale c) D s i δ =
      fun t => c * correlatedDevStream G D s i δ t := by
    intro δ
    funext t
    unfold correlatedDevStream
    simp only [G.stream_scale]
    exact D.law.expect_mul_const c _
  have hdel := havg n hn s i
  have hcne : c ≠ 0 := ne_of_gt hc
  have htol : c * (ε / c) = ε := by field_simp [hcne]
  constructor
  · dsimp only
    rw [hbase, average_const_mul]
    calc |c * average (correlatedStream G D s i) n - c * v s i|
        = c * |average (correlatedStream G D s i) n - v s i| := by
          rw [← mul_sub, abs_mul, abs_of_pos hc]
      _ ≤ c * (ε / c) := mul_le_mul_of_nonneg_left hdel.1 hc.le
      _ = ε := htol
  · intro δ
    dsimp only
    rw [hdev δ, hbase, average_const_mul, average_const_mul]
    calc c * average (correlatedDevStream G D s i δ) n
        ≤ c * (average (correlatedStream G D s i) n + ε / c) :=
          mul_le_mul_of_nonneg_left (hdel.2 δ) hc.le
      _ = c * average (correlatedStream G D s i) n + ε := by
          rw [mul_add, htol]

end Correlated

/-! ## Section 3: Proved Subclasses & P5 `Game.Delivers` Bridge Reuse -/

/-- **P5 Bridge Reuse (Constructive Cesàro Correlated Delivery):**
Reusing P5's Sturm-certified zero-regret `Uniform.Cert.QuotientField.svExact_delivers_average`
bridge, the singleton device over `svExactProfile` delivers exact Cesàro `ε`-correlated
equilibrium on the 4-player Solan--Vieille (2002/2003) quitting game for every `ε > 0`
and every horizon `T ≥ cesaroHorizonN 8 0 ε`. -/
theorem solanVieille2002_correlatedDelivers_exact {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : cesaroHorizonN 8 0 ε ≤ T) :
    CorrelatedDelivers solanVieille2002 (fun x => average x T) svExactTarget ε
      (CorrelationDevice.ofProfile svExactProfile) :=
  correlatedDelivers_of_delivers solanVieille2002 (svExact_delivers_average hε hT)

/-- **P5 Bridge Reuse (Uniform Correlated Equilibrium on Solan--Vieille 4-Player Game):**
The Sturm-certified algebraic vector `svExactTarget` is a uniform correlated equilibrium
payoff of `solanVieille2002`. -/
theorem solanVieille2002_isUniformCorrelatedEquilibriumPayoff_exact :
    IsUniformCorrelatedEquilibriumPayoff solanVieille2002 svExactTarget :=
  isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff
    solanVieille2002 svExact_isUniformEquilibriumPayoff

/-- **P5 Bridge Reuse (`[-1, 1]`-Rescaled Solan--Vieille 4-Player Game):**
The `1 / 4`-rescaled Solan--Vieille game `solanVieille2002Scaled` admits the Sturm-certified
uniform correlated equilibrium payoff `(1 / 4) * svExactTarget`. -/
theorem solanVieille2002Scaled_isUniformCorrelatedEquilibriumPayoff_exact :
    IsUniformCorrelatedEquilibriumPayoff solanVieille2002Scaled
      (fun s i => (1 / 4 : ℝ) * svExactTarget s i) :=
  isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff
    solanVieille2002Scaled svExactScaled_isUniformEquilibriumPayoff

/-- **Solan--Vieille (2002) for All Finite `n`-Player Absorbing Games:**
Every finite `n`-player absorbing game possesses a uniform correlated equilibrium payoff. -/
theorem exists_uniformCorrelatedEquilibrium_of_isAbsorbingGame
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : Uniform.CardozoAbsorbing2026.IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, IsUniformCorrelatedEquilibriumPayoff G v := by
  obtain ⟨v, hv⟩ :=
    Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite G s₀ hAbs
  exact ⟨v, isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff G hv⟩

/-- **Solan--Vieille (2002) for All Finite `n`-Player Quitting Games:**
Every finite `n`-player quitting game possesses a uniform correlated equilibrium payoff. -/
theorem exists_uniformCorrelatedEquilibrium_quitting_finite
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) :
    ∃ v : QuittingState I → I → ℝ,
      IsUniformCorrelatedEquilibriumPayoff Q.toStochasticGame v := by
  obtain ⟨v, hv⟩ :=
    Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite Q
  exact ⟨v, isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff _ hv⟩

/-- **Solan--Vieille (2002) for the Non-Absorbing Cyclic P4 Benchmark:**
The non-absorbing cyclic two-state game `p4TwoStateGame` possesses the uniform correlated
equilibrium payoff `0` (in every state for both players). -/
theorem p4TwoStateGame_isUniformCorrelatedEquilibriumPayoff :
    IsUniformCorrelatedEquilibriumPayoff p4TwoStateGame (fun _ _ => 0) := by
  have heq :=
    (hasUniformValue_iff_isUniformEquilibriumPayoff p4TwoStateGame_isZeroSum (fun _ => 0)).mp
      p4TwoStateGame_hasUniformValue
  have hvec : zeroSumPayoffVec (fun _ : P4State => (0 : ℝ)) = fun _ _ => 0 := by
    funext s i; fin_cases i <;> simp [zeroSumPayoffVec]
  rw [hvec] at heq
  exact isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff p4TwoStateGame heq

end Uniform.Phase10.SolanVieille2002CE
