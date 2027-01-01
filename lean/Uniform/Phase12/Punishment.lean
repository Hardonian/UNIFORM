/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Uniform.Phase11.Bottom

/-! # Recurrent punishment by a superharmonic ceiling and equilibrium lifting -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Local response tests imply a ceiling even for deviations that never exit. -/
theorem punishment (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hp : ∀ h s (d : FinDist (A s i)),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i d)
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (τ : Strategy A i) (n : ℕ) (h : History A) (s : S) :
    G.stage (Function.update σ i τ) i n h s ≤ v s := by
  induction n generalizing h s with
  | _ =>
    have he : jointLaw (Function.update σ i τ) h s =
        FinDist.productD (Function.update (fun j => σ j h s) i (τ h s)) := by
      unfold jointLaw
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    rw [Game.stage, he]
    first
    | exact (hp h s (τ h s)).1
    | refine le_trans (FinDist.expect_mono _ fun a => FinDist.expect_mono _ fun u => ?_)
        (hp h s (τ h s)).2
      apply_assumption

/-- Pure-action one-step superharmonic bounds automatically extend to all mixed responses
`d : FinDist (A s i)`. -/
theorem superharmonic_of_pure_responses (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (h : History A) (s : S) [DecidableEq (A s i)]
    (hpure : ∀ b : A s i,
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (d : FinDist (A s i)) :
    let μ := FinDist.productD (Function.update (fun j => σ j h s) i d)
    μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
      μ.expect (fun a => (G.transition s a).expect v) ≤ v s := by
  constructor
  · rw [FinDist.expect_productD_update]
    refine le_trans (FinDist.expect_mono d (g := fun _ => v s) fun b => ?_) ?_
    · convert (hpure b).1
    · unfold FinDist.expect
      rw [← Finset.sum_mul, d.sum_one, one_mul]
  · rw [FinDist.expect_productD_update]
    refine le_trans (FinDist.expect_mono d (g := fun _ => v s) fun b => ?_) ?_
    · convert (hpure b).2
    · unfold FinDist.expect
      rw [← Finset.sum_mul, d.sum_one, one_mul]

/-- Pure-action superharmonic tests suffice to bound every future stage under arbitrary
behavioral deviations `τ`. -/
theorem punishment_of_pure [∀ s i, DecidableEq (A s i)]
    (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hpure : ∀ h s (b : A s i),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (τ : Strategy A i) (n : ℕ) (h : History A) (s : S) :
    G.stage (Function.update σ i τ) i n h s ≤ v s :=
  punishment G σ i v (fun h s d => superharmonic_of_pure_responses G σ i v h s (hpure h s) d)
    τ n h s

/-- Superharmonic punishment lifts to every finite-horizon Cesàro average (`n ≥ 1`) under
arbitrary behavioral deviations `τ`. -/
theorem punishment_average [∀ s i, DecidableEq (A s i)]
    (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hpure : ∀ h s (b : A s i),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (τ : Strategy A i) {n : ℕ} (hn : 1 ≤ n) (s : S) :
    average (G.stream s (Function.update σ i τ) i) n ≤ v s := by
  calc average (G.stream s (Function.update σ i τ) i) n
      ≤ average (fun _ => v s) n := by
        unfold average
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        exact Finset.sum_le_sum fun t _ => punishment_of_pure G σ i v hpure τ t [] s
    _ = v s := average_const (v s) hn

/-- Superharmonic punishment lifts to normalized `l`-discounted payoffs for every `0 < l < 1`
under arbitrary behavioral deviations `τ`. -/
theorem punishment_discounted [∀ s i, DecidableEq (A s i)]
    (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hpure : ∀ h s (b : A s i),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s ∧
        μ.expect (fun a => (G.transition s a).expect v) ≤ v s)
    (τ : Strategy A i) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (s : S) :
    discounted (G.stream s (Function.update σ i τ) i) l ≤ v s := by
  have hsum_dev :
      Summable (fun t : ℕ => l * (1 - l) ^ t * G.stream s (Function.update σ i τ) i t) :=
    discounted_summable (G.abs_stream_le_payoffBound s (Function.update σ i τ) i) hl0 hl1
  have hsum_const : Summable (fun t : ℕ => l * (1 - l) ^ t * v s) :=
    discounted_summable (B := |v s|) (fun _ => le_rfl) hl0 hl1
  calc discounted (G.stream s (Function.update σ i τ) i) l
      ≤ discounted (fun _ => v s) l := by
        unfold discounted
        exact hsum_dev.tsum_le_tsum
          (fun t => mul_le_mul_of_nonneg_left
            (punishment_of_pure G σ i v hpure τ t [] s)
            (mul_nonneg hl0.le (pow_nonneg (by linarith) t)))
          hsum_const
    _ = v s := discounted_const (v s) l hl0 hl1

/-- Exact on-path harmonic recursion: if stage reward and expected continuation both equal `v`,
then every future stage expectation equals `v`. -/
theorem harmonic_stage (G : Game A) (σ : Profile A) (i : I) (v : S → ℝ)
    (hh : ∀ h s,
      (jointLaw σ h s).expect ((G.stageGame s).payoff i) = v s ∧
        (jointLaw σ h s).expect (fun a => (G.transition s a).expect v) = v s)
    (n : ℕ) (h : History A) (s : S) :
    G.stage σ i n h s = v s := by
  induction n generalizing h s with
  | zero => exact (hh h s).1
  | succ n ih =>
    rw [Game.stage]
    calc (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun u => G.stage σ i n _ u))
        = (jointLaw σ h s).expect (fun a => (G.transition s a).expect v) := by
          refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun u => ?_
          exact ih _ u
      _ = v s := (hh h s).2

/-- **Behavioral Equilibrium from Cesàro Delivery and Pure-Action Superharmonic Ceilings:**
If for every `ε > 0` there is a behavioral profile `σ` delivering `v` within `ε` in Cesàro
average and satisfying one-step pure-action superharmonic ceilings `v s i + ε` against all
unilateral deviations (including non-exiting deviations on arbitrary cyclic state graphs),
then `v` is a uniform equilibrium payoff of `G` (for both Cesàro averages and discounted
evaluations). -/
theorem equilibrium_of_superharmonic_delivery [∀ s i, DecidableEq (A s i)]
    (G : Game A) (v : S → I → ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A) (N : ℕ), 1 ≤ N ∧
        (∀ n ≥ N, ∀ s i, |average (G.stream s σ i) n - v s i| ≤ ε) ∧
        (∀ i h s (b : A s i),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff i) ≤ v s i + ε ∧
            μ.expect (fun a => (G.transition s a).expect (fun u => v u i)) ≤ v s i)) :
    G.IsUniformEquilibriumPayoff v := by
  rw [← Game.hasUniformPayoffs_iff_joint]
  intro ε hε
  obtain ⟨σ, N, hN, havg, hsup⟩ := h (ε / 2) (half_pos hε)
  refine ⟨σ, N, hN, fun n hn => ?_⟩
  rw [Game.delivers_iff]
  intro s i
  have hval := havg n hn s i
  constructor
  · exact hval.trans (by linarith)
  · intro τ
    have hshift : ∀ h' s' (b : A s' i),
        let μ := FinDist.productD (Function.update (fun j => σ j h' s') i (FinDist.pure b))
        μ.expect ((G.stageGame s').payoff i) ≤ v s' i + ε / 2 ∧
          μ.expect (fun a => (G.transition s' a).expect (fun u => v u i + ε / 2)) ≤
            v s' i + ε / 2 := by
      intro h' s' b
      obtain ⟨hpay, htrans⟩ := hsup i h' s' b
      refine ⟨hpay, ?_⟩
      have hexp : ∀ a,
          (G.transition s' a).expect (fun u => v u i + ε / 2) =
            (G.transition s' a).expect (fun u => v u i) + ε / 2 := by
        intro a
        unfold FinDist.expect
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          (G.transition s' a).sum_one, one_mul]
      simp_rw [hexp]
      let μ := FinDist.productD (Function.update (fun j => σ j h' s') i (FinDist.pure b))
      have hμ : μ.expect (fun a => (G.transition s' a).expect (fun u => v u i) + ε / 2) =
          μ.expect (fun a => (G.transition s' a).expect (fun u => v u i)) + ε / 2 := by
        unfold FinDist.expect
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
      rw [hμ]
      linarith
    have hdev := punishment_average G σ i (fun u => v u i + ε / 2) hshift τ (le_trans hN hn) s
    have hlow := (abs_le.mp hval).1
    linarith

/-- One-shot behavioral equilibrium theorem: any profile `σ` that is harmonic for `v` on path
and satisfies pure-action superharmonic ceilings for every player induces a uniform equilibrium
payoff `v` on an arbitrary finite state graph. -/
theorem equilibrium_of_harmonic_superharmonic [∀ s i, DecidableEq (A s i)]
    (G : Game A) (σ : Profile A) (v : S → I → ℝ)
    (hharm : ∀ i h s,
      (jointLaw σ h s).expect ((G.stageGame s).payoff i) = v s i ∧
        (jointLaw σ h s).expect (fun a => (G.transition s a).expect (fun u => v u i)) = v s i)
    (hsup : ∀ i h s (b : A s i),
      let μ := FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure b))
      μ.expect ((G.stageGame s).payoff i) ≤ v s i ∧
        μ.expect (fun a => (G.transition s a).expect (fun u => v u i)) ≤ v s i) :
    G.IsUniformEquilibriumPayoff v := by
  refine equilibrium_of_superharmonic_delivery G v fun ε hε => ⟨σ, 1, le_rfl, ?_, ?_⟩
  · intro n hn s i
    have hfun : G.stream s σ i = fun _ => v s i :=
      funext fun t => harmonic_stage G σ i (fun u => v u i) (hharm i) t [] s
    rw [hfun, average_const (v s i) hn, sub_self, abs_zero]
    exact hε.le
  · intro i h s b
    obtain ⟨hp, ht⟩ := hsup i h s b
    exact ⟨by linarith, ht⟩

/-- Two-player (`I = Fin 2`) pure-action superharmonic equilibrium criterion on arbitrary
finite state graphs: explicitly splits player `0` and player `1` pure-response ceilings against
behavioral opponent play `σ`. -/
theorem twoPlayer_equilibrium_of_pure_superharmonic
    {A2 : S → Fin 2 → Type} [∀ s i, Fintype (A2 s i)] [∀ s i, DecidableEq (A2 s i)]
    (G : Game (I := Fin 2) (S := S) A2) (v : S → Fin 2 → ℝ)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A2) (N : ℕ), 1 ≤ N ∧
        (∀ n ≥ N, ∀ s i, |average (G.stream s σ i) n - v s i| ≤ ε) ∧
        (∀ h s (b : A2 s 0),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) 0 (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff 0) ≤ v s 0 + ε ∧
            μ.expect (fun a => (G.transition s a).expect (fun u => v u 0)) ≤ v s 0) ∧
        (∀ h s (b : A2 s 1),
          let μ := FinDist.productD (Function.update (fun j => σ j h s) 1 (FinDist.pure b))
          μ.expect ((G.stageGame s).payoff 1) ≤ v s 1 + ε ∧
            μ.expect (fun a => (G.transition s a).expect (fun u => v u 1)) ≤ v s 1)) :
    G.IsUniformEquilibriumPayoff v := by
  refine equilibrium_of_superharmonic_delivery G v fun ε hε => ?_
  obtain ⟨σ, N, hN, havg, h0, h1⟩ := h ε hε
  refine ⟨σ, N, hN, havg, fun i h' s b => ?_⟩
  fin_cases i
  · exact h0 h' s b
  · exact h1 h' s b

end Uniform.Phase12
