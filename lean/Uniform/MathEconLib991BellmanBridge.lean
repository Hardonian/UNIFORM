/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991Core
public import Mathlib.Basic.NNReal.Basic

/-!
# StochasticBellman.Model alignment and one-player MDP reduction bridge

This additive module aligns UNIFORM's MathEconLib #991 Phase 3 reduction with
Bo Cowgill's `StochasticBellman.Model` framing (MathEconLib #856):

1. **Minimal `StochasticBellman` shim:** `StochasticBellman.Model`, `score`,
   `bellman`, `score_le_bellman`, `attained`, and the one-player `Game`
   embedding whose state-dependent action type is `{a // a ∈ M.menu s}`.
2. **Discount scaling compatibility (`0 < λ ≤ 1`):** explicit `1 / λ`
   conversion between unnormalized `r + β * cont` (`β = 1 - λ`, matching
   `StochasticBellman.score`) and normalized `λ * r + (1 - λ) * cont` at the
   scalar, `score`, `bellman`, and infinite-stream levels.
3. **Action subtype adapters:** thin `Equiv` adapters (`menuUnivEquiv`,
   `menuMapEquiv`, `sigmaFiberEquiv`) between `{a // a ∈ M.menu s}` (requiring
   `(M.menu s).Nonempty` / `Nonempty`) and plain `Fintype` action types, with
   `@[simp]` round-trip lemmas and `FinDist` transport.
4. **One-player `(S × Φ)` MDP reduction and conditional-law bridge:** for
   opponents factoring through a public phase `phaseOf : History A → Φ` with
   step law `phaseOf (st :: h) = stepPhase (phaseOf h)`, proves that for every
   public history `h` ending at `(s, phaseOf h)`, every arbitrary
   history-dependent deviator `τ : Strategy A i`, and every legal unilateral
   action `a : A s i`:
   * expected immediate stage reward equals the MDP reward input,
   * next-state distribution projected to `(s', phaseOf (⟨s, b⟩ :: h))` equals
     the MDP transition kernel `row`,
   * one-step reward plus discounted continuation reduces to
     `StochasticBellman.score` and is bounded by `StochasticBellman.bellman`
     (in both unnormalized and normalized conventions), and
   * Bellman superharmonicity bounds the full normalized discounted stream
     payoff for every arbitrary history-dependent deviator.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.MathEconLib991

universe u v w p

/-! ## `FinDist` extensionality, bind, map, and unilateral disintegration -/

namespace FinDist

/-- Two finite distributions with identical mass functions are equal. -/
@[ext]
lemma ext {α : Type u} [Fintype α] {d₁ d₂ : FinDist α}
    (h : ∀ a, d₁.pmf a = d₂.pmf a) : d₁ = d₂ := by
  cases d₁
  cases d₂
  simp only [mk.injEq]
  funext a
  exact h a

/-- Any type supporting a finite probability distribution is nonempty. -/
theorem nonempty {α : Type u} [Fintype α] (d : FinDist α) : Nonempty α := by
  by_contra h
  have hU : (Finset.univ : Finset α) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun a _ => h ⟨a⟩
  have hsum : (∑ a : α, d.pmf a) = 0 := by
    rw [hU, Finset.sum_empty]
  linarith [d.sum_one]

/-- Expectation of a function bounded above by a constant is bounded by that constant. -/
lemma expect_le_const {α : Type u} [Fintype α] (d : FinDist α)
    {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : d.expect f ≤ c := by
  calc d.expect f ≤ d.expect (fun _ => c) := d.expect_mono h
    _ = c := d.expect_const c

/-- Expectation commutes with finite sums of integrands. -/
lemma expect_finset_sum {α : Type u} [Fintype α] {ι : Type*} (d : FinDist α)
    (s : Finset ι) (f : ι → α → ℝ) :
    d.expect (fun a => ∑ k ∈ s, f k a) = ∑ k ∈ s, d.expect (f k) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Kleisli composition (monadic bind) of finite distributions. -/
def bind {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (d : FinDist α) (k : α → FinDist β) : FinDist β where
  pmf b := ∑ a, d.pmf a * (k a).pmf b
  nonneg b := Finset.sum_nonneg fun a _ =>
    mul_nonneg (d.nonneg a) ((k a).nonneg b)
  sum_one := by
    rw [Finset.sum_comm]
    calc ∑ a, ∑ b, d.pmf a * (k a).pmf b
        = ∑ a, d.pmf a * ∑ b, (k a).pmf b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ a, d.pmf a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [(k a).sum_one, mul_one]
      _ = 1 := d.sum_one

/-- Expectation under a bound distribution equals iterated expectation. -/
@[simp]
lemma expect_bind {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (d : FinDist α) (k : α → FinDist β) (f : β → ℝ) :
    (d.bind k).expect f = d.expect fun a => (k a).expect f := by
  unfold expect bind
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

/-- Pushforward of a finite distribution along a function. -/
def map {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (d : FinDist α) (f : α → β) : FinDist β := by
  classical
  exact d.bind fun a => FinDist.pure (f a)

/-- Expectation under a pushforward distribution composes the integrand. -/
@[simp]
lemma expect_map {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (d : FinDist α) (f : α → β) (g : β → ℝ) :
    (d.map f).expect g = d.expect fun a => g (f a) := by
  classical
  unfold map
  rw [expect_bind]
  refine expect_congr d fun a => ?_
  exact expect_pure (f a) g

/-- Pushforward of a point mass is the point mass at the image. -/
@[simp]
lemma map_pure {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a : α) (f : α → β) :
    (FinDist.pure a).map f = FinDist.pure (f a) := by
  classical
  ext b
  unfold map bind pure
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : f a = b <;> simp [h]

/-- Transport a finite distribution along an equivalence of finite types. -/
def mapEquiv {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (d : FinDist α) (e : α ≃ β) : FinDist β where
  pmf b := d.pmf (e.symm b)
  nonneg b := d.nonneg (e.symm b)
  sum_one := by
    calc ∑ b : β, d.pmf (e.symm b)
        = ∑ a : α, d.pmf a := Equiv.sum_comp e.symm d.pmf
      _ = 1 := d.sum_one

/-- Expectation under `mapEquiv` composes with the equivalence. -/
@[simp]
lemma expect_mapEquiv {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (d : FinDist α) (e : α ≃ β) (f : β → ℝ) :
    (d.mapEquiv e).expect f = d.expect fun a => f (e a) := by
  unfold expect mapEquiv
  simpa using (Equiv.sum_comp e.symm (fun a => d.pmf a * f (e a)))

/-- Unilateral disintegration of an independent product distribution:
replacing coordinate `i` with `di` equals integrating pure unilateral choices
`a ~ di` against the product distribution holding all `j ≠ i` fixed. -/
theorem expect_productD_update {ι : Type u} [Fintype ι] [DecidableEq ι]
    {β : ι → Type v} [∀ j, Fintype (β j)]
    (d : ∀ j, FinDist (β j)) (i : ι) (di : FinDist (β i))
    (f : (∀ j, β j) → ℝ) :
    (FinDist.productD (Function.update d i di)).expect f =
      di.expect fun a =>
        (FinDist.productD (Function.update d i
          (by classical exact FinDist.pure a))).expect f := by
  classical
  unfold expect productD
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hlhs :
      (∏ j : ι, (Function.update d i di j).pmf (x j)) =
        di.pmf (x i) * ∏ j ∈ Finset.univ.erase i, (d j).pmf (x j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hrhs_term : ∀ a : β i,
      di.pmf a *
        ((∏ j : ι, (Function.update d i (FinDist.pure a) j).pmf (x j)) * f x) =
      if a = x i then
        di.pmf a * ((∏ j ∈ Finset.univ.erase i, (d j).pmf (x j)) * f x)
      else 0 := by
    intro a
    have hprod :
        (∏ j : ι, (Function.update d i (FinDist.pure a) j).pmf (x j)) =
          (if a = x i then 1 else 0) *
            ∏ j ∈ Finset.univ.erase i, (d j).pmf (x j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod]
    split_ifs <;> ring
  rw [hlhs]
  calc (di.pmf (x i) * ∏ j ∈ Finset.univ.erase i, (d j).pmf (x j)) * f x
      = di.pmf (x i) * ((∏ j ∈ Finset.univ.erase i, (d j).pmf (x j)) * f x) := by ring
    _ = ∑ a : β i, if a = x i then
          di.pmf a * ((∏ j ∈ Finset.univ.erase i, (d j).pmf (x j)) * f x)
        else 0 := by
          rw [Finset.sum_ite_eq']
          simp
    _ = ∑ a : β i,
          di.pmf a *
            ((∏ j : ι, (Function.update d i (FinDist.pure a) j).pmf (x j)) * f x) := by
          refine Finset.sum_congr rfl fun a _ => (hrhs_term a).symm

end FinDist

/-! ## `StochasticBellman.Model` shim (MathEconLib #856 interface) -/

namespace StochasticBellman

/-- A finite stochastic decision problem, mirroring
`MathEconLib.DynamicProgramming.StochasticBellman.Model`. -/
structure Model (S : Type u) (A : Type v) [Fintype S] where
  /-- Feasible actions at each state. -/
  menu : S → Finset A
  /-- Each state admits at least one legal action. -/
  available : ∀ s, (menu s).Nonempty
  /-- One-period stage return. -/
  reward : S → A → ℝ
  /-- Conditional transition law of the next state. -/
  row : S → A → FinDist S

variable {S : Type u} {A : Type v} [Fintype S]

/-- Legal menu action subtype `{a // a ∈ M.menu s}` at state `s`. -/
abbrev Model.MenuAction (M : Model S A) (s : S) : Type v := {a : A // a ∈ M.menu s}

/-- Every state's legal menu subtype is nonempty by `M.available`. -/
theorem menuAction_nonempty (M : Model S A) (s : S) : Nonempty (M.MenuAction s) :=
  let ⟨a, ha⟩ := M.available s
  ⟨⟨a, ha⟩⟩

/-- Reward plus `β`-discounted expected continuation
(`MathEconLib.DynamicProgramming.StochasticBellman.score`). -/
def score (M : Model S A) (β : NNReal) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  M.reward s a + (β : ℝ) * (M.row s a).expect v

/-- Optimal one-step Bellman update over the feasible menu
(`MathEconLib.DynamicProgramming.StochasticBellman.bellman`). -/
def bellman (M : Model S A) (β : NNReal) (v : S → ℝ) (s : S) : ℝ :=
  (M.menu s).sup' (M.available s) (score M β v s)

/-- Every legal action's score is bounded above by the Bellman update. -/
theorem score_le_bellman (M : Model S A) (β : NNReal) (v : S → ℝ) (s : S)
    {a : A} (ha : a ∈ M.menu s) :
    score M β v s a ≤ bellman M β v s :=
  Finset.le_sup' (score M β v s) ha

/-- Some legal action attains the Bellman update at every state. -/
theorem attained (M : Model S A) (β : NNReal) (v : S → ℝ) (s : S) :
    ∃ a ∈ M.menu s, bellman M β v s = score M β v s a := by
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image _ (score M β v s) (M.available s)
  exact ⟨a, ha, le_antisymm (Finset.sup'_le _ _ hm) (score_le_bellman M β v s ha)⟩

/-- Any randomized choice over legal actions scores at most the Bellman update. -/
theorem expect_score_le_bellman (M : Model S A) (β : NNReal) (v : S → ℝ) (s : S)
    (d : FinDist (M.MenuAction s)) :
    d.expect (fun u => score M β v s u.1) ≤ bellman M β v s :=
  d.expect_le_const fun u => score_le_bellman M β v s u.2

/-- View a `StochasticBellman.Model` as a one-player `Game` whose action type at
state `s` is the legal menu subtype `{a // a ∈ M.menu s}`. -/
def Model.toOnePlayerGame (M : Model S A) :
    Game (I := Unit) (S := S) (fun s _ => M.MenuAction s) where
  transition s a := M.row s (a ()).1
  stageGame s := { payoff _ a := M.reward s (a ()).1 }

/-- On a legal action `a : M.MenuAction s`, immediate reward plus `β`-discounted
continuation in `M.toOnePlayerGame` reduces definitionally to `score M β v s a.1`. -/
@[simp]
theorem Model.toOnePlayerGame_oneStep_eq_score (M : Model S A) (β : NNReal)
    (v : S → ℝ) (s : S) (a : M.MenuAction s) :
    (M.toOnePlayerGame.stageGame s).payoff () (fun _ => a) +
      (β : ℝ) * (M.toOnePlayerGame.transition s (fun _ => a)).expect v =
      score M β v s a.1 := rfl

/-! ## Compatibility guard 1: explicit `1 / λ` discount scaling (`0 < λ ≤ 1`) -/

/-- Nonnegative continuation discount factor `β = 1 - l : NNReal` for `l ≤ 1`. -/
def betaNNRealOfLambda (l : ℝ) (hl1 : l ≤ 1) : NNReal :=
  ⟨betaOfLambda l, sub_nonneg.mpr hl1⟩

@[simp]
lemma coe_betaNNRealOfLambda (l : ℝ) (hl1 : l ≤ 1) :
    (betaNNRealOfLambda l hl1 : ℝ) = 1 - l := rfl

/-- Normalized one-step score `l * r + (1 - l) * E[v]` in the #991 convention. -/
def normalizedScore (M : Model S A) (l : ℝ) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  l * M.reward s a + (1 - l) * (M.row s a).expect v

/-- Normalized one-step Bellman operator over `M.menu s`. -/
def normalizedBellman (M : Model S A) (l : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  (M.menu s).sup' (M.available s) (normalizedScore M l v s)

/-- Every legal action's normalized score is bounded by `normalizedBellman`. -/
theorem normalizedScore_le_normalizedBellman (M : Model S A) (l : ℝ) (v : S → ℝ) (s : S)
    {a : A} (ha : a ∈ M.menu s) :
    normalizedScore M l v s a ≤ normalizedBellman M l v s :=
  Finset.le_sup' (normalizedScore M l v s) ha

/-- Explicit scalar `1 / l` conversion from normalized continuation `cont` to
unnormalized `r + (1 - l) * ((1 / l) * cont)` for `0 < l`. -/
theorem unnormalized_eq_inv_lambda_mul_normalized {l : ℝ} (hl0 : 0 < l)
    (r cont : ℝ) :
    r + betaOfLambda l * ((1 / l) * cont) =
      (1 / l) * (l * r + (1 - l) * cont) := by
  unfold betaOfLambda
  have hne : l ≠ 0 := ne_of_gt hl0
  field_simp [hne]

/-- Inverse scalar conversion: multiplying the unnormalized score by `l`
recovers `l * r + (1 - l) * cont`. -/
theorem lambda_mul_unnormalized_eq_normalized {l : ℝ} (hl0 : 0 < l)
    (r cont : ℝ) :
    l * (r + betaOfLambda l * ((1 / l) * cont)) =
      l * r + (1 - l) * cont := by
  unfold betaOfLambda
  have hne : l ≠ 0 := ne_of_gt hl0
  field_simp [hne]

/-- Explicit `1 / l` conversion starting from an unnormalized continuation value. -/
theorem unnormalized_eq_inv_lambda_of_unnormalized {l : ℝ} (hl0 : 0 < l)
    (r cont : ℝ) :
    r + betaOfLambda l * cont =
      (1 / l) * (l * r + (1 - l) * (l * cont)) := by
  unfold betaOfLambda
  have hne : l ≠ 0 := ne_of_gt hl0
  field_simp [hne]

/-- `StochasticBellman.score` at `β = 1 - l` and scaled table `(1 / l) * v` equals
`(1 / l)` times the normalized #991 score, for `0 < l ≤ 1`. -/
theorem score_eq_inv_lambda_mul_normalizedScore (M : Model S A)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (v : S → ℝ) (s : S) (a : A) :
    score M (betaNNRealOfLambda l hl1) (fun s' => (1 / l) * v s') s a =
      (1 / l) * normalizedScore M l v s a := by
  unfold score normalizedScore
  rw [coe_betaNNRealOfLambda, FinDist.expect_mul_const]
  exact unnormalized_eq_inv_lambda_mul_normalized hl0 (M.reward s a)
    ((M.row s a).expect v)

/-- Multiplying `StochasticBellman.score` by `l` recovers `normalizedScore`. -/
theorem lambda_mul_score_eq_normalizedScore (M : Model S A)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (v : S → ℝ) (s : S) (a : A) :
    l * score M (betaNNRealOfLambda l hl1) (fun s' => (1 / l) * v s') s a =
      normalizedScore M l v s a := by
  rw [score_eq_inv_lambda_mul_normalizedScore M hl0 hl1 v s a]
  have hne : l ≠ 0 := ne_of_gt hl0
  field_simp [hne]

/-- Positive scalar multiplication commutes with `Finset.sup'` on `ℝ`. -/
lemma supPrime_const_mul {α : Type*} {t : Finset α} (ht : t.Nonempty)
    {c : ℝ} (hc : 0 < c) (f : α → ℝ) :
    t.sup' ht (fun a => c * f a) = c * t.sup' ht f := by
  apply le_antisymm
  · refine Finset.sup'_le ht _ fun a ha => ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f ha) (le_of_lt hc)
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image t f ht
    have hsup : t.sup' ht f = f a :=
      le_antisymm (Finset.sup'_le ht f hmax) (Finset.le_sup' f ha)
    rw [hsup]
    exact Finset.le_sup' (fun b => c * f b) ha

/-- `StochasticBellman.bellman` at `β = 1 - l` and scaled table `(1 / l) * v`
equals `(1 / l)` times `normalizedBellman`, for `0 < l ≤ 1`. -/
theorem bellman_eq_inv_lambda_mul_normalizedBellman (M : Model S A)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (v : S → ℝ) (s : S) :
    bellman M (betaNNRealOfLambda l hl1) (fun s' => (1 / l) * v s') s =
      (1 / l) * normalizedBellman M l v s := by
  unfold bellman normalizedBellman
  have hcongr :
      (M.menu s).sup' (M.available s)
          (score M (betaNNRealOfLambda l hl1) (fun s' => (1 / l) * v s') s) =
        (M.menu s).sup' (M.available s)
          (fun a => (1 / l) * normalizedScore M l v s a) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (M.available s) _ fun a ha => ?_
      rw [score_eq_inv_lambda_mul_normalizedScore M hl0 hl1 v s a]
      exact Finset.le_sup' (fun b => (1 / l) * normalizedScore M l v s b) ha
    · refine Finset.sup'_le (M.available s) _ fun a ha => ?_
      rw [← score_eq_inv_lambda_mul_normalizedScore M hl0 hl1 v s a]
      exact Finset.le_sup'
        (score M (betaNNRealOfLambda l hl1) (fun s' => (1 / l) * v s') s) ha
  rw [hcongr]
  exact supPrime_const_mul (M.available s) (div_pos one_pos hl0) (normalizedScore M l v s)

/-- Multiplying `StochasticBellman.bellman` by `l` recovers `normalizedBellman`. -/
theorem lambda_mul_bellman_eq_normalizedBellman (M : Model S A)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (v : S → ℝ) (s : S) :
    l * bellman M (betaNNRealOfLambda l hl1) (fun s' => (1 / l) * v s') s =
      normalizedBellman M l v s := by
  rw [bellman_eq_inv_lambda_mul_normalizedBellman M hl0 hl1 v s]
  have hne : l ≠ 0 := ne_of_gt hl0
  field_simp [hne]

/-- Unnormalized discounted stream `∑' t, β ^ t * x t`. -/
def unnormalizedDiscounted (x : ℕ → ℝ) (β : ℝ) : ℝ :=
  ∑' t : ℕ, β ^ t * x t

/-- Stream-level `1 / l` conversion between unnormalized discounting (`β = 1 - l`)
and normalized `#991` discounting (`discounted x l`), for `0 < l`. -/
theorem unnormalizedDiscounted_eq_inv_lambda_mul_discounted (x : ℕ → ℝ)
    {l : ℝ} (hl0 : 0 < l) :
    unnormalizedDiscounted x (betaOfLambda l) = (1 / l) * discounted x l := by
  unfold unnormalizedDiscounted discounted betaOfLambda
  have hne : l ≠ 0 := ne_of_gt hl0
  rw [← tsum_mul_left]
  congr 1
  funext t
  field_simp [hne]

/-- Stream-level inverse conversion: `discounted x l = l * unnormalizedDiscounted x (1 - l)`. -/
theorem discounted_eq_lambda_mul_unnormalizedDiscounted (x : ℕ → ℝ)
    {l : ℝ} (hl0 : 0 < l) :
    discounted x l = l * unnormalizedDiscounted x (betaOfLambda l) := by
  rw [unnormalizedDiscounted_eq_inv_lambda_mul_discounted x hl0]
  have hne : l ≠ 0 := ne_of_gt hl0
  field_simp [hne]

/-- One-step Bellman decomposition of the normalized discounted stream for any
bounded sequence and `0 < l ≤ 1`. -/
theorem discounted_eq_one_step {x : ℕ → ℝ} {B l : ℝ}
    (hx : ∀ t, |x t| ≤ B) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    discounted x l = l * x 0 + (1 - l) * discounted (tail x) l := by
  rcases eq_or_lt_of_le hl1 with rfl | hl_lt
  · unfold discounted
    have hzero : ∀ t : ℕ, t ≠ 0 → (1 : ℝ) * (1 - 1) ^ t * x t = 0 := by
      intro t ht
      rw [sub_self, zero_pow ht]
      ring
    rw [tsum_eq_single 0 (fun t ht => hzero t ht)]
    simp
  · have hsum : Summable fun t : ℕ => l * (1 - l) ^ t * x t :=
      discounted_summable hx hl0 hl_lt
    unfold discounted tail
    rw [hsum.tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    congr 1
    calc ∑' t : ℕ, l * (1 - l) ^ (t + 1) * x (t + 1)
        = ∑' t : ℕ, (1 - l) * (l * (1 - l) ^ t * x (t + 1)) := by
          congr 1
          funext t
          rw [pow_succ]
          ring
      _ = (1 - l) * ∑' t : ℕ, l * (1 - l) ^ t * x (t + 1) := tsum_mul_left

/-- One-step Bellman decomposition of the unnormalized discounted stream for any
bounded sequence and `0 < l ≤ 1`. -/
theorem unnormalizedDiscounted_eq_one_step {x : ℕ → ℝ} {B l : ℝ}
    (hx : ∀ t, |x t| ≤ B) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    unnormalizedDiscounted x (betaOfLambda l) =
      x 0 + betaOfLambda l * unnormalizedDiscounted (tail x) (betaOfLambda l) := by
  rw [unnormalizedDiscounted_eq_inv_lambda_mul_discounted x hl0,
    unnormalizedDiscounted_eq_inv_lambda_mul_discounted (tail x) hl0,
    discounted_eq_one_step hx hl0 hl1]
  exact (unnormalized_eq_inv_lambda_mul_normalized hl0 (x 0)
    (discounted (tail x) l)).symm

/-! ## Compatibility guard 2: action subtype `Equiv` adapters -/

/-- When `M.menu s = Finset.univ` on a `Fintype` ambient action space, the legal
menu subtype `{a // a ∈ M.menu s}` is canonically equivalent to `A`. -/
def menuUnivEquiv {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : Model S A) (s : S) (hmenu : M.menu s = Finset.univ) :
    M.MenuAction s ≃ A where
  toFun u := u.1
  invFun a := ⟨a, by rw [hmenu]; exact Finset.mem_univ a⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

@[simp]
lemma menuUnivEquiv_apply {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : Model S A) (s : S) (hmenu : M.menu s = Finset.univ) (u : M.MenuAction s) :
    menuUnivEquiv M s hmenu u = u.1 := rfl

@[simp]
lemma menuUnivEquiv_symm_val {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : Model S A) (s : S) (hmenu : M.menu s = Finset.univ) (a : A) :
    ((menuUnivEquiv M s hmenu).symm a).1 = a := rfl

@[simp]
lemma menuUnivEquiv_apply_symm {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : Model S A) (s : S) (hmenu : M.menu s = Finset.univ) (a : A) :
    menuUnivEquiv M s hmenu ((menuUnivEquiv M s hmenu).symm a) = a := rfl

@[simp]
lemma menuUnivEquiv_symm_coe {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : Model S A) (s : S) (hmenu : M.menu s = Finset.univ) (u : M.MenuAction s) :
    (menuUnivEquiv M s hmenu).symm u.1 = u :=
  Subtype.ext rfl

lemma menuUnivEquiv_symm_apply {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (M : Model S A) (s : S) (hmenu : M.menu s = Finset.univ) (u : M.MenuAction s) :
    (menuUnivEquiv M s hmenu).symm (menuUnivEquiv M s hmenu u) = u :=
  Subtype.ext rfl

/-- Any equivalence `M.MenuAction s ≃ B` transfers `(M.menu s).Nonempty` to
`Nonempty B`. -/
theorem nonempty_of_menuEquiv {S : Type u} {A : Type v} {B : Type w} [Fintype S]
    (M : Model S A) (s : S) (e : M.MenuAction s ≃ B) : Nonempty B :=
  let ⟨u⟩ := menuAction_nonempty M s
  ⟨e u⟩

/-- General action subtype adapter: if `M.menu s` is the image of a `Fintype`
action type `B` under an embedding `emb : B ↪ A`, then `{a // a ∈ M.menu s} ≃ B`. -/
def menuMapEquiv {S : Type u} {A : Type v} {B : Type w} [Fintype S] [Fintype B]
    (M : Model S A) (s : S) (emb : B ↪ A)
    (hmenu : M.menu s = Finset.univ.map emb) :
    M.MenuAction s ≃ B where
  toFun u :=
    have hu : u.1 ∈ Finset.univ.map emb := by
      rw [← hmenu]
      exact u.2
    Classical.choose (Finset.mem_map.mp hu)
  invFun b :=
    ⟨emb b, by
      rw [hmenu]
      exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩
  left_inv u := by
    apply Subtype.ext
    have hu : u.1 ∈ Finset.univ.map emb := by
      rw [← hmenu]
      exact u.2
    exact (Classical.choose_spec (Finset.mem_map.mp hu)).2
  right_inv b := by
    apply emb.injective
    have hb : emb b ∈ Finset.univ.map emb :=
      Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
    exact (Classical.choose_spec (Finset.mem_map.mp hb)).2

@[simp]
lemma menuMapEquiv_symm_val {S : Type u} {A : Type v} {B : Type w}
    [Fintype S] [Fintype B] (M : Model S A) (s : S) (emb : B ↪ A)
    (hmenu : M.menu s = Finset.univ.map emb) (b : B) :
    ((menuMapEquiv M s emb hmenu).symm b).1 = emb b := rfl

@[simp]
lemma emb_menuMapEquiv_apply {S : Type u} {A : Type v} {B : Type w}
    [Fintype S] [Fintype B] (M : Model S A) (s : S) (emb : B ↪ A)
    (hmenu : M.menu s = Finset.univ.map emb) (u : M.MenuAction s) :
    emb (menuMapEquiv M s emb hmenu u) = u.1 := by
  have hu : u.1 ∈ Finset.univ.map emb := by
    rw [← hmenu]
    exact u.2
  exact (Classical.choose_spec (Finset.mem_map.mp hu)).2

lemma menuMapEquiv_apply_symm {S : Type u} {A : Type v} {B : Type w}
    [Fintype S] [Fintype B] (M : Model S A) (s : S) (emb : B ↪ A)
    (hmenu : M.menu s = Finset.univ.map emb) (b : B) :
    menuMapEquiv M s emb hmenu ((menuMapEquiv M s emb hmenu).symm b) = b :=
  (menuMapEquiv M s emb hmenu).apply_symm_apply b

lemma menuMapEquiv_symm_apply {S : Type u} {A : Type v} {B : Type w}
    [Fintype S] [Fintype B] (M : Model S A) (s : S) (emb : B ↪ A)
    (hmenu : M.menu s = Finset.univ.map emb) (u : M.MenuAction s) :
    (menuMapEquiv M s emb hmenu).symm (menuMapEquiv M s emb hmenu u) = u :=
  (menuMapEquiv M s emb hmenu).symm_apply_apply u

/-- Embedding of a single fiber `Act s` into the tagged ambient action type
`Σ s', Act s'`. -/
def sigmaFiberEmb {S : Type u} (Act : S → Type w) (s : S) :
    Act s ↪ Σ s', Act s' where
  toFun a := ⟨s, a⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj h).2

/-- Finite legal menu for state `s` inside the tagged ambient action space
`Σ s', Act s'`. -/
def sigmaFiberMenu {S : Type u} (Act : S → Type w) [∀ s, Fintype (Act s)]
    (s : S) : Finset (Σ s', Act s') :=
  Finset.univ.map (sigmaFiberEmb Act s)

@[simp]
lemma mem_sigmaFiberMenu_mk {S : Type u} (Act : S → Type w)
    [∀ s, Fintype (Act s)] (s : S) (a : Act s) :
    (⟨s, a⟩ : Σ s', Act s') ∈ sigmaFiberMenu Act s :=
  Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩

lemma sigmaFiberMenu_nonempty {S : Type u} (Act : S → Type w)
    [∀ s, Fintype (Act s)] [hNonempty : ∀ s, Nonempty (Act s)] (s : S) :
    (sigmaFiberMenu Act s).Nonempty := by
  obtain ⟨a⟩ := hNonempty s
  exact ⟨⟨s, a⟩, mem_sigmaFiberMenu_mk Act s a⟩

/-- Thin `Equiv` between the tagged sigma-menu subtype `{u // u ∈ sigmaFiberMenu Act s}`
and the plain `Fintype` state-dependent action field `Act s`. -/
def sigmaFiberEquiv {S : Type u} (Act : S → Type w) [∀ s, Fintype (Act s)]
    (s : S) : {u : Σ s', Act s' // u ∈ sigmaFiberMenu Act s} ≃ Act s where
  toFun u :=
    have h1 : u.1.1 = s := by
      rcases Finset.mem_map.mp u.2 with ⟨a, _, ha⟩
      exact (congrArg Sigma.fst ha).symm
    h1 ▸ u.1.2
  invFun a := ⟨⟨s, a⟩, mem_sigmaFiberMenu_mk Act s a⟩
  left_inv u := by
    rcases u with ⟨⟨s', a'⟩, hu⟩
    have h1 : s' = s := by
      rcases Finset.mem_map.mp hu with ⟨a, _, ha⟩
      exact (congrArg Sigma.fst ha).symm
    subst h1
    rfl
  right_inv _ := rfl

@[simp]
lemma sigmaFiberEquiv_symm_val {S : Type u} (Act : S → Type w)
    [∀ s, Fintype (Act s)] (s : S) (a : Act s) :
    ((sigmaFiberEquiv Act s).symm a).1 = ⟨s, a⟩ := rfl

@[simp]
lemma sigmaFiberEquiv_mk {S : Type u} (Act : S → Type w)
    [∀ s, Fintype (Act s)] (s : S) (a : Act s) :
    sigmaFiberEquiv Act s ⟨⟨s, a⟩, mem_sigmaFiberMenu_mk Act s a⟩ = a := rfl

@[simp]
lemma sigmaFiberEquiv_apply_symm {S : Type u} (Act : S → Type w)
    [∀ s, Fintype (Act s)] (s : S) (a : Act s) :
    sigmaFiberEquiv Act s ((sigmaFiberEquiv Act s).symm a) = a := rfl

lemma sigmaFiberEquiv_symm_apply {S : Type u} (Act : S → Type w)
    [∀ s, Fintype (Act s)] (s : S)
    (u : {u : Σ s', Act s' // u ∈ sigmaFiberMenu Act s}) :
    (sigmaFiberEquiv Act s).symm (sigmaFiberEquiv Act s u) = u :=
  (sigmaFiberEquiv Act s).symm_apply_apply u

end StochasticBellman

/-! ## One-player `(gameState × publicPhase)` MDP reduction and conditional-law bridge -/

namespace Game

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)]
variable {Φ : Type p} [Fintype Φ]

/-- A strategy profile indexed directly by `(gameState, publicPhase)`. -/
abbrev PhaseProfile (A : S → I → Type w) [∀ s i, Fintype (A s i)] (Φ : Type p) :=
  ∀ i : I, (s : S) → Φ → FinDist (A s i)

/-- Lift a phase-Markov profile to a full history-dependent behavioral profile via
a public phase readout `phaseOf : History A → Φ`. -/
def PhaseProfile.toProfile (σφ : PhaseProfile A Φ) (phaseOf : History A → Φ) :
    Profile A :=
  fun i h s => σφ i s (phaseOf h)

/-- Fixed opponent behavioral laws indexed by `(gameState, publicPhase)`. -/
abbrev OpponentPhaseLaws (A : S → I → Type w) [∀ s i, Fintype (A s i)]
    (i : I) (Φ : Type p) :=
  ∀ (j : I), j ≠ i → (s : S) → Φ → FinDist (A s j)

/-- Extract player `i`'s opponents' phase laws from a `PhaseProfile`. -/
def PhaseProfile.opponents (σφ : PhaseProfile A Φ) (i : I) :
    OpponentPhaseLaws A i Φ :=
  fun j _ s φ => σφ j s φ

/-- Opponents of player `i` in profile `σ` factor through the public phase `phaseOf`. -/
def OpponentsFactorThroughPhase (σ : Profile A) (i : I)
    (phaseOf : History A → Φ) (opp : OpponentPhaseLaws A i Φ) : Prop :=
  ∀ (j : I) (hj : j ≠ i) (h : History A) (s : S),
    σ j h s = opp j hj s (phaseOf h)

omit [Fintype I] [DecidableEq I] [Fintype S] [Fintype Φ] in
/-- Any `PhaseProfile.toProfile` automatically has opponents factoring through `phaseOf`. -/
lemma PhaseProfile.opponentsFactorThroughPhase (σφ : PhaseProfile A Φ) (i : I)
    (phaseOf : History A → Φ) :
    OpponentsFactorThroughPhase (σφ.toProfile phaseOf) i phaseOf (σφ.opponents i) :=
  fun _ _ _ _ => rfl

/-- Conditional joint-action law at history `h` and state `s` when player `i`
plays pure unilateral action `a : A s i` against the other players in `σ`. -/
def condJointLaw (σ : Profile A) (i : I) (h : History A) (s : S)
    (a : A s i) : FinDist (JointAction A s) := by
  classical
  exact FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure a))

/-- Conditional next-state law projected to `(s', phaseOf (⟨s, b⟩ :: h))` at
history `h`, state `s`, and unilateral action `a : A s i`. -/
def condNextStateLaw (G : Game A) (σ : Profile A) (i : I)
    (phaseOf : History A → Φ) (h : History A) (s : S) (a : A s i) :
    FinDist (S × Φ) :=
  (condJointLaw σ i h s a).bind fun b =>
    (G.transition s b).map fun s' => (s', phaseOf (⟨s, b⟩ :: h))

/-- Projected next-state law under full profile `σ` at history `h` and state `s`. -/
def nextStateLaw (G : Game A) (σ : Profile A) (phaseOf : History A → Φ)
    (h : History A) (s : S) : FinDist (S × Φ) :=
  (jointLaw σ h s).bind fun b =>
    (G.transition s b).map fun s' => (s', phaseOf (⟨s, b⟩ :: h))

/-- Joint-action law in the reduced `(S × Φ)` MDP when player `i` plays legal
action `a : A s i` against phase-Markov opponents `opp`. -/
def mdpJointLaw {i : I} (opp : OpponentPhaseLaws A i Φ)
    (s : S) (φ : Φ) (a : A s i) : FinDist (JointAction A s) := by
  classical
  exact FinDist.productD fun j =>
    if hj : j = i then hj ▸ FinDist.pure a else opp j hj s φ

/-- Immediate expected stage reward in the reduced `(S × Φ)` MDP. -/
def mdpReward (G : Game A) (i : I) (opp : OpponentPhaseLaws A i Φ)
    (x : S × Φ) (a : A x.1 i) : ℝ :=
  (mdpJointLaw opp x.1 x.2 a).expect ((G.stageGame x.1).payoff i)

/-- Next-state transition kernel on `S × Φ` in the reduced MDP. -/
def mdpTransition (G : Game A) (i : I) (stepPhase : Φ → Φ)
    (opp : OpponentPhaseLaws A i Φ) (x : S × Φ) (a : A x.1 i) :
    FinDist (S × Φ) :=
  (mdpJointLaw opp x.1 x.2 a).bind fun b =>
    (G.transition x.1 b).map fun s' => (s', stepPhase x.2)

/-- The one-player `StochasticBellman.Model` on state space `(S × Φ)` and tagged
ambient action space `Σ s : S, A s i` induced by fixing opponents `opp`. -/
def onePlayerMDP (G : Game A) (i : I) [∀ s, Nonempty (A s i)]
    (stepPhase : Φ → Φ) (opp : OpponentPhaseLaws A i Φ) :
    StochasticBellman.Model (S × Φ) (Σ s : S, A s i) where
  menu x := StochasticBellman.sigmaFiberMenu (fun s => A s i) x.1
  available x := StochasticBellman.sigmaFiberMenu_nonempty (fun s => A s i) x.1
  reward x act := by
    classical
    exact if h : act.1 = x.1 then mdpReward G i opp x (h ▸ act.2) else 0
  row x act := by
    classical
    exact if h : act.1 = x.1 then
      mdpTransition G i stepPhase opp x (h ▸ act.2)
    else
      FinDist.pure x

/-- Action subtype adapter for `onePlayerMDP`: `{u // u ∈ M.menu (s, φ)} ≃ A s i`. -/
def onePlayerMDPMenuEquiv (G : Game A) (i : I) [∀ s, Nonempty (A s i)]
    (stepPhase : Φ → Φ) (opp : OpponentPhaseLaws A i Φ) (x : S × Φ) :
    (onePlayerMDP G i stepPhase opp).MenuAction x ≃ A x.1 i :=
  StochasticBellman.sigmaFiberEquiv (fun s => A s i) x.1

@[simp]
lemma onePlayerMDP_reward_mk (G : Game A) (i : I) [∀ s, Nonempty (A s i)]
    (stepPhase : Φ → Φ) (opp : OpponentPhaseLaws A i Φ)
    (s : S) (φ : Φ) (a : A s i) :
    (onePlayerMDP G i stepPhase opp).reward (s, φ) ⟨s, a⟩ =
      mdpReward G i opp (s, φ) a := by
  classical
  simp [onePlayerMDP]

@[simp]
lemma onePlayerMDP_row_mk (G : Game A) (i : I) [∀ s, Nonempty (A s i)]
    (stepPhase : Φ → Φ) (opp : OpponentPhaseLaws A i Φ)
    (s : S) (φ : Φ) (a : A s i) :
    (onePlayerMDP G i stepPhase opp).row (s, φ) ⟨s, a⟩ =
      mdpTransition G i stepPhase opp (s, φ) a := by
  classical
  simp [onePlayerMDP]

@[simp]
lemma onePlayerMDPMenuEquiv_symm_val (G : Game A) (i : I) [∀ s, Nonempty (A s i)]
    (stepPhase : Φ → Φ) (opp : OpponentPhaseLaws A i Φ)
    (x : S × Φ) (a : A x.1 i) :
    ((onePlayerMDPMenuEquiv G i stepPhase opp x).symm a).1 = ⟨x.1, a⟩ := rfl

@[simp]
lemma onePlayerMDPMenuEquiv_apply_symm (G : Game A) (i : I) [∀ s, Nonempty (A s i)]
    (stepPhase : Φ → Φ) (opp : OpponentPhaseLaws A i Φ)
    (x : S × Φ) (a : A x.1 i) :
    onePlayerMDPMenuEquiv G i stepPhase opp x
      ((onePlayerMDPMenuEquiv G i stepPhase opp x).symm a) = a := rfl

lemma onePlayerMDPMenuEquiv_symm_apply (G : Game A) (i : I) [∀ s, Nonempty (A s i)]
    (stepPhase : Φ → Φ) (opp : OpponentPhaseLaws A i Φ)
    (x : S × Φ) (u : (onePlayerMDP G i stepPhase opp).MenuAction x) :
    (onePlayerMDPMenuEquiv G i stepPhase opp x).symm
      (onePlayerMDPMenuEquiv G i stepPhase opp x u) = u :=
  (onePlayerMDPMenuEquiv G i stepPhase opp x).symm_apply_apply u

/-- Scaling stage payoffs of `G` by `c` scales the induced MDP reward by `c`. -/
theorem onePlayerMDP_scale_reward (G : Game A) (c : ℝ) (i : I)
    [∀ s, Nonempty (A s i)] (stepPhase : Φ → Φ) (opp : OpponentPhaseLaws A i Φ)
    (x : S × Φ) (act : Σ s : S, A s i) :
    (onePlayerMDP (G.scale c) i stepPhase opp).reward x act =
      c * (onePlayerMDP G i stepPhase opp).reward x act := by
  classical
  unfold onePlayerMDP
  dsimp
  split_ifs with h
  · unfold mdpReward
    simp only [Game.scale]
    exact FinDist.expect_mul_const _ _ _
  · ring

/-- Scaling stage payoffs of `G` preserves the induced MDP transition kernel. -/
theorem onePlayerMDP_scale_row (G : Game A) (c : ℝ) (i : I)
    [∀ s, Nonempty (A s i)] (stepPhase : Φ → Φ) (opp : OpponentPhaseLaws A i Φ)
    (x : S × Φ) (act : Σ s : S, A s i) :
    (onePlayerMDP (G.scale c) i stepPhase opp).row x act =
      (onePlayerMDP G i stepPhase opp).row x act := rfl

omit [Fintype S] [Fintype Φ] in
/-- Under any arbitrary history-dependent unilateral deviation `τ : Strategy A i`,
the conditional joint-action law at history `h` and state `s` given pure action
`a : A s i` depends only on `(s, phaseOf h)` and equals `mdpJointLaw`. -/
theorem condJointLaw_update_eq_mdpJointLaw
    {σ : Profile A} {i : I} {phaseOf : History A → Φ}
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (h : History A) (s : S) (a : A s i) :
    condJointLaw (Function.update σ i τ) i h s a =
      mdpJointLaw opp s (phaseOf h) a := by
  classical
  ext b
  unfold condJointLaw mdpJointLaw FinDist.productD
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp [FinDist.pure]
  · simp [hj, hOpp j hj h s]

omit [Fintype S] in
/-- Disintegration of the deviated joint-action law into player `i`'s mixed
action `τ h s` and the conditional joint-action laws. -/
theorem jointLaw_update_expect_eq_cond
    (σ : Profile A) (i : I) (τ : Strategy A i) (h : History A) (s : S)
    (f : JointAction A s → ℝ) :
    (jointLaw (Function.update σ i τ) h s).expect f =
      (τ h s).expect fun a =>
        (condJointLaw (Function.update σ i τ) i h s a).expect f := by
  classical
  have hfun : (fun j => Function.update σ i τ j h s) =
      Function.update (fun j => σ j h s) i (τ h s) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have hcond : ∀ a : A s i,
      condJointLaw (Function.update σ i τ) i h s a =
        FinDist.productD (Function.update (fun j => σ j h s) i (FinDist.pure a)) := by
    intro a
    ext b
    unfold condJointLaw FinDist.productD
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp [FinDist.pure]
    · simp [hj]
  unfold jointLaw
  rw [hfun]
  rw [FinDist.expect_productD_update (fun j => σ j h s) i (τ h s) f]
  refine FinDist.expect_congr (τ h s) fun a => ?_
  rw [hcond a]

/-- **Conditional-law bridge (Part 1 — immediate stage reward):**
For every public history `h` ending at `(s, phaseOf h)`, every arbitrary
history-dependent deviator `τ : Strategy A i`, and every legal unilateral
action `a : A s i`, the conditional expected immediate stage reward equals
the MDP reward input. -/
theorem cond_stage_reward_eq_mdp_reward (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (h : History A) (s : S) (a : A s i) :
    (condJointLaw (Function.update σ i τ) i h s a).expect
        ((G.stageGame s).payoff i) =
      (onePlayerMDP G i stepPhase opp).reward (s, phaseOf h) ⟨s, a⟩ := by
  rw [condJointLaw_update_eq_mdpJointLaw hOpp τ h s a, onePlayerMDP_reward_mk]
  rfl

/-- **Conditional-law bridge (Part 2 — projected next-state kernel):**
For every public history `h` ending at `(s, phaseOf h)`, every arbitrary
history-dependent deviator `τ : Strategy A i`, and every legal unilateral
action `a : A s i`, the next-state distribution projected to
`(s', phaseOf (⟨s, b⟩ :: h))` equals the MDP transition kernel `row`. -/
theorem cond_nextStateLaw_eq_mdp_row (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (h : History A) (s : S) (a : A s i) :
    condNextStateLaw G (Function.update σ i τ) i phaseOf h s a =
      (onePlayerMDP G i stepPhase opp).row (s, phaseOf h) ⟨s, a⟩ := by
  unfold condNextStateLaw
  rw [condJointLaw_update_eq_mdpJointLaw hOpp τ h s a, onePlayerMDP_row_mk]
  unfold mdpTransition
  congr 1
  funext b
  congr 1
  funext s'
  simp [hStep ⟨s, b⟩ h]

/-- Expectation form of the projected next-state conditional-law bridge. -/
theorem cond_nextState_expect_eq_mdp_row_expect (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (h : History A) (s : S) (a : A s i)
    (v : S × Φ → ℝ) :
    (condJointLaw (Function.update σ i τ) i h s a).expect (fun b =>
        (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h))) =
      ((onePlayerMDP G i stepPhase opp).row (s, phaseOf h) ⟨s, a⟩).expect v := by
  have hlaw := cond_nextStateLaw_eq_mdp_row G hStep hOpp τ h s a
  calc (condJointLaw (Function.update σ i τ) i h s a).expect (fun b =>
          (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h)))
      = (condNextStateLaw G (Function.update σ i τ) i phaseOf h s a).expect v := by
        unfold condNextStateLaw
        simp only [FinDist.expect_bind, FinDist.expect_map]
    _ = ((onePlayerMDP G i stepPhase opp).row (s, phaseOf h) ⟨s, a⟩).expect v := by
        rw [hlaw]

/-- Conditional one-step reward plus `β`-discounted continuation equals
`StochasticBellman.score` at `(s, phaseOf h)` on every legal unilateral action `a`,
for every arbitrary history-dependent deviator `τ`. -/
theorem cond_oneStep_eq_score (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (β : NNReal) (v : S × Φ → ℝ)
    (h : History A) (s : S) (a : A s i) :
    (condJointLaw (Function.update σ i τ) i h s a).expect
        ((G.stageGame s).payoff i) +
      (β : ℝ) * (condJointLaw (Function.update σ i τ) i h s a).expect (fun b =>
        (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h))) =
      StochasticBellman.score (onePlayerMDP G i stepPhase opp) β v
        (s, phaseOf h) ⟨s, a⟩ := by
  rw [cond_stage_reward_eq_mdp_reward G hOpp τ h s a,
    cond_nextState_expect_eq_mdp_row_expect G hStep hOpp τ h s a v]
  rfl

/-- Menu-subtype form of the conditional-law bridge (reward) for any history `h`
ending at `(s, φ)` (`phaseOf h = φ`) and any legal menu action
`u : (onePlayerMDP ...).MenuAction (s, φ)`. -/
theorem cond_stage_reward_menuAction_eq_mdp_reward (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (h : History A) (s : S) {φ : Φ} (hφ : phaseOf h = φ)
    (u : (onePlayerMDP G i stepPhase opp).MenuAction (s, φ)) :
    (condJointLaw (Function.update σ i τ) i h s
        (onePlayerMDPMenuEquiv G i stepPhase opp (s, φ) u)).expect
        ((G.stageGame s).payoff i) =
      (onePlayerMDP G i stepPhase opp).reward (s, φ) u.1 := by
  have hval :
      (⟨s, onePlayerMDPMenuEquiv G i stepPhase opp (s, φ) u⟩ : Σ s', A s' i) = u.1 := by
    have hrt := onePlayerMDPMenuEquiv_symm_apply G i stepPhase opp (s, φ) u
    exact congrArg Subtype.val hrt
  rw [cond_stage_reward_eq_mdp_reward G (stepPhase := stepPhase) hOpp τ h s _, hφ, hval]

/-- Menu-subtype form of the conditional-law bridge (projected next-state kernel)
for any history `h` ending at `(s, φ)` and legal menu action `u`. -/
theorem cond_nextStateLaw_menuAction_eq_mdp_row (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (h : History A) (s : S) {φ : Φ} (hφ : phaseOf h = φ)
    (u : (onePlayerMDP G i stepPhase opp).MenuAction (s, φ)) :
    condNextStateLaw G (Function.update σ i τ) i phaseOf h s
        (onePlayerMDPMenuEquiv G i stepPhase opp (s, φ) u) =
      (onePlayerMDP G i stepPhase opp).row (s, φ) u.1 := by
  have hval :
      (⟨s, onePlayerMDPMenuEquiv G i stepPhase opp (s, φ) u⟩ : Σ s', A s' i) = u.1 := by
    have hrt := onePlayerMDPMenuEquiv_symm_apply G i stepPhase opp (s, φ) u
    exact congrArg Subtype.val hrt
  rw [cond_nextStateLaw_eq_mdp_row G hStep hOpp τ h s _, hφ, hval]

/-- Immediate stage reward under an arbitrary history-dependent behavioral
deviator `τ` equals the `τ h s`-expectation of the MDP reward input. -/
theorem stage_zero_update_eq_expect_mdp_reward (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (h : History A) (s : S) :
    G.stage (Function.update σ i τ) i 0 h s =
      (τ h s).expect fun a =>
        (onePlayerMDP G i stepPhase opp).reward (s, phaseOf h) ⟨s, a⟩ := by
  unfold stage
  rw [jointLaw_update_expect_eq_cond]
  refine FinDist.expect_congr (τ h s) fun a => ?_
  exact cond_stage_reward_eq_mdp_reward G hOpp τ h s a

/-- Projected next-state distribution under an arbitrary history-dependent
behavioral deviator `τ` equals mixing the MDP kernel `row` over `τ h s`. -/
theorem nextStateLaw_update_eq_bind_mdp_row (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (h : History A) (s : S) :
    nextStateLaw G (Function.update σ i τ) phaseOf h s =
      (τ h s).bind fun a =>
        (onePlayerMDP G i stepPhase opp).row (s, phaseOf h) ⟨s, a⟩ := by
  classical
  ext y
  have hpmf : ∀ d : FinDist (S × Φ), d.pmf y = d.expect (fun x => if x = y then 1 else 0) := by
    intro d
    unfold FinDist.expect
    simp
  rw [hpmf, hpmf]
  unfold nextStateLaw
  rw [FinDist.expect_bind, jointLaw_update_expect_eq_cond, FinDist.expect_bind]
  refine FinDist.expect_congr (τ h s) fun a => ?_
  have hcond := cond_nextState_expect_eq_mdp_row_expect G hStep hOpp τ h s a
    (fun x => if x = y then 1 else 0)
  simpa only [FinDist.expect_map] using hcond

/-- One-step unnormalized Bellman upper bound at ANY public history `h` and state
`s`, for ANY arbitrary history-dependent behavioral deviator `τ : Strategy A i`. -/
theorem oneStep_unnormalized_le_bellman (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) (β : NNReal) (v : S × Φ → ℝ)
    (h : History A) (s : S) :
    G.stage (Function.update σ i τ) i 0 h s +
      (β : ℝ) * (jointLaw (Function.update σ i τ) h s).expect (fun b =>
        (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h))) ≤
      StochasticBellman.bellman (onePlayerMDP G i stepPhase opp) β v
        (s, phaseOf h) := by
  have hnext :
      (jointLaw (Function.update σ i τ) h s).expect (fun b =>
        (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h))) =
      (τ h s).expect fun a =>
        ((onePlayerMDP G i stepPhase opp).row (s, phaseOf h) ⟨s, a⟩).expect v := by
    rw [jointLaw_update_expect_eq_cond]
    refine FinDist.expect_congr (τ h s) fun a => ?_
    exact cond_nextState_expect_eq_mdp_row_expect G hStep hOpp τ h s a v
  rw [stage_zero_update_eq_expect_mdp_reward G (stepPhase := stepPhase) hOpp τ h s,
    hnext, ← FinDist.expect_mul_const, ← FinDist.expect_add]
  refine (τ h s).expect_le_const fun a => ?_
  have hmem : (⟨s, a⟩ : Σ s', A s' i) ∈
      (onePlayerMDP G i stepPhase opp).menu (s, phaseOf h) :=
    StochasticBellman.mem_sigmaFiberMenu_mk (fun s' => A s' i) s a
  exact StochasticBellman.score_le_bellman
    (onePlayerMDP G i stepPhase opp) β v (s, phaseOf h) hmem

/-- One-step normalized Bellman upper bound at ANY public history `h` and state
`s`, for ANY arbitrary history-dependent behavioral deviator `τ : Strategy A i`
and `0 < l ≤ 1`, using the explicit `1 / l` scaling bridge to
`StochasticBellman.bellman`. -/
theorem oneStep_normalized_le_bellman (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (v : S × Φ → ℝ) (h : History A) (s : S) :
    l * G.stage (Function.update σ i τ) i 0 h s +
      (1 - l) * (jointLaw (Function.update σ i τ) h s).expect (fun b =>
        (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h))) ≤
      l * StochasticBellman.bellman (onePlayerMDP G i stepPhase opp)
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun x => (1 / l) * v x) (s, phaseOf h) := by
  have hunnorm := oneStep_unnormalized_le_bellman G hStep hOpp τ
    (StochasticBellman.betaNNRealOfLambda l hl1) (fun x => (1 / l) * v x) h s
  have hmul := mul_le_mul_of_nonneg_left hunnorm (le_of_lt hl0)
  have hpull :
      (jointLaw (Function.update σ i τ) h s).expect (fun b =>
          (G.transition s b).expect fun s' =>
            (1 / l) * v (s', phaseOf (⟨s, b⟩ :: h))) =
        (1 / l) * (jointLaw (Function.update σ i τ) h s).expect (fun b =>
          (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h))) := by
    have hinner : ∀ b,
        (G.transition s b).expect (fun s' =>
            (1 / l) * v (s', phaseOf (⟨s, b⟩ :: h))) =
          (1 / l) * (G.transition s b).expect (fun s' =>
            v (s', phaseOf (⟨s, b⟩ :: h))) := fun b =>
      FinDist.expect_mul_const _ _ _
    rw [FinDist.expect_congr _ hinner, FinDist.expect_mul_const]
  rw [hpull, StochasticBellman.coe_betaNNRealOfLambda] at hmul
  have hlhs :
      l * (G.stage (Function.update σ i τ) i 0 h s +
        (1 - l) * ((1 / l) * (jointLaw (Function.update σ i τ) h s).expect
          (fun b => (G.transition s b).expect fun s' =>
            v (s', phaseOf (⟨s, b⟩ :: h))))) =
      l * G.stage (Function.update σ i τ) i 0 h s +
        (1 - l) * (jointLaw (Function.update σ i τ) h s).expect (fun b =>
          (G.transition s b).expect fun s' =>
            v (s', phaseOf (⟨s, b⟩ :: h))) := by
    have hne : l ≠ 0 := ne_of_gt hl0
    field_simp [hne]
  rwa [hlhs] at hmul

/-! ## Multi-step Bellman verification for arbitrary history-dependent deviators -/

/-- Expected terminal value `v (s_t, phaseOf h_t)` at date `t` after history `h`
and state `s` under profile `σ`. -/
def stageValueExpect (G : Game A) (σ : Profile A) (phaseOf : History A → Φ)
    (v : S × Φ → ℝ) : ℕ → History A → S → ℝ
  | 0, h, s => v (s, phaseOf h)
  | t + 1, h, s => (jointLaw σ h s).expect fun b =>
      (G.transition s b).expect fun s' =>
        stageValueExpect G σ phaseOf v t (⟨s, b⟩ :: h) s'

omit [Fintype Φ] in
lemma stageValueExpect_succ (G : Game A) (σ : Profile A) (phaseOf : History A → Φ)
    (v : S × Φ → ℝ) (t : ℕ) (h : History A) (s : S) :
    G.stageValueExpect σ phaseOf v (t + 1) h s =
      (jointLaw σ h s).expect fun b =>
        (G.transition s b).expect fun s' =>
          G.stageValueExpect σ phaseOf v t (⟨s, b⟩ :: h) s' := rfl

/-- Every finite-stage terminal expectation is bounded by `∑ x, |v x|`. -/
lemma abs_stageValueExpect_le (G : Game A) (σ : Profile A)
    (phaseOf : History A → Φ) (v : S × Φ → ℝ) (t : ℕ) (h : History A) (s : S) :
    |G.stageValueExpect σ phaseOf v t h s| ≤ ∑ x : S × Φ, |v x| := by
  induction t generalizing h s with
  | zero =>
    unfold stageValueExpect
    exact Finset.single_le_sum (fun x _ => abs_nonneg (v x))
      (Finset.mem_univ (s, phaseOf h))
  | succ n ih =>
    unfold stageValueExpect
    exact (jointLaw σ h s).abs_expect_le fun b =>
      (G.transition s b).abs_expect_le fun s' => ih (⟨s, b⟩ :: h) s'

/-- Finite-horizon discounted supermartingale bound: if `v` is normalized
Bellman-superharmonic for `onePlayerMDP`, then for every horizon `n`, public
history `h`, state `s`, and arbitrary history-dependent deviator `τ`, the
`n`-step discounted reward plus discounted terminal expectation is at most
`v (s, phaseOf h)`. -/
theorem finiteHorizon_discounted_le_of_bellman_superharmonic (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    {v : S × Φ → ℝ}
    (hSuper : ∀ x,
      l * StochasticBellman.bellman (onePlayerMDP G i stepPhase opp)
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun y => (1 / l) * v y) x ≤ v x)
    (n : ℕ) (h : History A) (s : S) :
    (∑ t ∈ range n, l * (1 - l) ^ t * G.stage (Function.update σ i τ) i t h s) +
      (1 - l) ^ n * G.stageValueExpect (Function.update σ i τ) phaseOf v n h s ≤
      v (s, phaseOf h) := by
  induction n generalizing h s with
  | zero =>
    simp [stageValueExpect]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have htailSum :
        (∑ t ∈ range m, l * (1 - l) ^ (t + 1) *
            G.stage (Function.update σ i τ) i (t + 1) h s) =
          (1 - l) * (jointLaw (Function.update σ i τ) h s).expect (fun b =>
            (G.transition s b).expect fun s' =>
              ∑ t ∈ range m, l * (1 - l) ^ t *
                G.stage (Function.update σ i τ) i t (⟨s, b⟩ :: h) s') := by
      have hterm : ∀ t : ℕ,
          l * (1 - l) ^ (t + 1) * G.stage (Function.update σ i τ) i (t + 1) h s =
            (1 - l) * (jointLaw (Function.update σ i τ) h s).expect (fun b =>
              (G.transition s b).expect fun s' =>
                l * (1 - l) ^ t *
                  G.stage (Function.update σ i τ) i t (⟨s, b⟩ :: h) s') := by
        intro t
        rw [G.stage_succ]
        have h1 : ∀ b,
            (G.transition s b).expect (fun s' =>
              l * (1 - l) ^ t *
                G.stage (Function.update σ i τ) i t (⟨s, b⟩ :: h) s') =
            l * (1 - l) ^ t * (G.transition s b).expect (fun s' =>
              G.stage (Function.update σ i τ) i t (⟨s, b⟩ :: h) s') := fun b =>
          FinDist.expect_mul_const _ _ _
        rw [FinDist.expect_congr _ h1, FinDist.expect_mul_const, pow_succ]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← FinDist.expect_finset_sum]
      refine FinDist.expect_congr _ fun b => ?_
      rw [← FinDist.expect_finset_sum]
    have htermVal :
        (1 - l) ^ (m + 1) *
            G.stageValueExpect (Function.update σ i τ) phaseOf v (m + 1) h s =
          (1 - l) * (jointLaw (Function.update σ i τ) h s).expect (fun b =>
            (G.transition s b).expect fun s' =>
              (1 - l) ^ m *
                G.stageValueExpect (Function.update σ i τ) phaseOf v m
                  (⟨s, b⟩ :: h) s') := by
      rw [stageValueExpect_succ]
      have h1 : ∀ b,
          (G.transition s b).expect (fun s' =>
            (1 - l) ^ m *
              G.stageValueExpect (Function.update σ i τ) phaseOf v m
                (⟨s, b⟩ :: h) s') =
          (1 - l) ^ m * (G.transition s b).expect (fun s' =>
            G.stageValueExpect (Function.update σ i τ) phaseOf v m
              (⟨s, b⟩ :: h) s') := fun b =>
        FinDist.expect_mul_const _ _ _
      rw [FinDist.expect_congr _ h1, FinDist.expect_mul_const, pow_succ]
      ring
    have hcombine :
        ((∑ t ∈ range m, l * (1 - l) ^ (t + 1) *
            G.stage (Function.update σ i τ) i (t + 1) h s) +
            l * G.stage (Function.update σ i τ) i 0 h s) +
          (1 - l) ^ (m + 1) *
            G.stageValueExpect (Function.update σ i τ) phaseOf v (m + 1) h s =
        l * G.stage (Function.update σ i τ) i 0 h s +
          (1 - l) * (jointLaw (Function.update σ i τ) h s).expect (fun b =>
            (G.transition s b).expect fun s' =>
              (∑ t ∈ range m, l * (1 - l) ^ t *
                G.stage (Function.update σ i τ) i t (⟨s, b⟩ :: h) s') +
              (1 - l) ^ m *
                G.stageValueExpect (Function.update σ i τ) phaseOf v m
                  (⟨s, b⟩ :: h) s') := by
      rw [htailSum, htermVal]
      have hadd :
          (jointLaw (Function.update σ i τ) h s).expect (fun b =>
            (G.transition s b).expect fun s' =>
              (∑ t ∈ range m, l * (1 - l) ^ t *
                G.stage (Function.update σ i τ) i t (⟨s, b⟩ :: h) s') +
              (1 - l) ^ m *
                G.stageValueExpect (Function.update σ i τ) phaseOf v m
                  (⟨s, b⟩ :: h) s') =
          (jointLaw (Function.update σ i τ) h s).expect (fun b =>
            (G.transition s b).expect fun s' =>
              ∑ t ∈ range m, l * (1 - l) ^ t *
                G.stage (Function.update σ i τ) i t (⟨s, b⟩ :: h) s') +
          (jointLaw (Function.update σ i τ) h s).expect (fun b =>
            (G.transition s b).expect fun s' =>
              (1 - l) ^ m *
                G.stageValueExpect (Function.update σ i τ) phaseOf v m
                  (⟨s, b⟩ :: h) s') := by
        rw [← FinDist.expect_add]
        refine FinDist.expect_congr _ fun b => ?_
        exact FinDist.expect_add _ _ _
      rw [hadd]
      ring
    rw [hcombine]
    have hmono :
        (jointLaw (Function.update σ i τ) h s).expect (fun b =>
          (G.transition s b).expect fun s' =>
            (∑ t ∈ range m, l * (1 - l) ^ t *
              G.stage (Function.update σ i τ) i t (⟨s, b⟩ :: h) s') +
            (1 - l) ^ m *
              G.stageValueExpect (Function.update σ i τ) phaseOf v m
                (⟨s, b⟩ :: h) s') ≤
        (jointLaw (Function.update σ i τ) h s).expect (fun b =>
          (G.transition s b).expect fun s' => v (s', phaseOf (⟨s, b⟩ :: h))) := by
      refine FinDist.expect_mono _ fun b => ?_
      refine FinDist.expect_mono _ fun s' => ?_
      exact ih (⟨s, b⟩ :: h) s'
    have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl1
    have hstepBound := oneStep_normalized_le_bellman G hStep hOpp τ hl0 hl1 v h s
    have hsup := hSuper (s, phaseOf h)
    linarith [mul_le_mul_of_nonneg_left hmono h1l, hstepBound, hsup]

/-- Infinite-horizon Bellman verification theorem for arbitrary history-dependent
deviators: if `v : S × Φ → ℝ` is normalized Bellman-superharmonic for
`onePlayerMDP` at `0 < l ≤ 1`, then no history-dependent deviator `τ : Strategy A i`
can exceed `v (s, phaseOf [])` in normalized discounted payoff. -/
theorem discounted_le_of_bellman_superharmonic (G : Game A)
    {σ : Profile A} {i : I} [∀ s, Nonempty (A s i)]
    {phaseOf : History A → Φ} {stepPhase : Φ → Φ}
    (hStep : ∀ (st : Σ s, JointAction A s) (h : History A),
      phaseOf (st :: h) = stepPhase (phaseOf h))
    {opp : OpponentPhaseLaws A i Φ}
    (hOpp : OpponentsFactorThroughPhase σ i phaseOf opp)
    (τ : Strategy A i) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    {v : S × Φ → ℝ}
    (hSuper : ∀ x,
      l * StochasticBellman.bellman (onePlayerMDP G i stepPhase opp)
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun y => (1 / l) * v y) x ≤ v x)
    (s : S) :
    discounted (G.stream s (Function.update σ i τ) i) l ≤ v (s, phaseOf []) := by
  rcases eq_or_lt_of_le hl1 with rfl | hl_lt
  · have h1 := finiteHorizon_discounted_le_of_bellman_superharmonic G hStep hOpp τ
      hl0 le_rfl hSuper 1 [] s
    have hdisc1 : discounted (G.stream s (Function.update σ i τ) i) 1 =
        G.stage (Function.update σ i τ) i 0 [] s := by
      have h := StochasticBellman.discounted_eq_one_step
        (x := G.stream s (Function.update σ i τ) i) (B := G.payoffBound)
        (fun t => G.abs_stream_le_payoffBound s (Function.update σ i τ) i t)
        hl0 le_rfl
      simpa [stream] using h
    rw [hdisc1]
    simpa using h1
  · have hsum : Summable fun t : ℕ =>
        l * (1 - l) ^ t * G.stream s (Function.update σ i τ) i t :=
      discounted_summable
        (fun t => G.abs_stream_le_payoffBound s (Function.update σ i τ) i t)
        hl0 hl_lt
    have hpart : Filter.Tendsto
        (fun n => ∑ t ∈ range n,
          l * (1 - l) ^ t * G.stream s (Function.update σ i τ) i t)
        Filter.atTop (nhds (discounted (G.stream s (Function.update σ i τ) i) l)) :=
      hsum.hasSum.tendsto_sum_nat
    let Bv : ℝ := ∑ x : S × Φ, |v x|
    have hpow : Filter.Tendsto (fun n : ℕ => (1 - l) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hl1) (by linarith)
    have hrem : Filter.Tendsto
        (fun n => (1 - l) ^ n *
          G.stageValueExpect (Function.update σ i τ) phaseOf v n [] s)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n => (1 - l) ^ n * Bv) ?_ ?_
      · filter_upwards with n
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hl1) n)]
        exact mul_le_mul_of_nonneg_left
          (G.abs_stageValueExpect_le (Function.update σ i τ) phaseOf v n [] s)
          (pow_nonneg (sub_nonneg.mpr hl1) n)
      · simpa using hpow.mul_const Bv
    have htot : Filter.Tendsto
        (fun n =>
          (∑ t ∈ range n,
            l * (1 - l) ^ t * G.stream s (Function.update σ i τ) i t) +
          (1 - l) ^ n *
            G.stageValueExpect (Function.update σ i τ) phaseOf v n [] s)
        Filter.atTop
        (nhds (discounted (G.stream s (Function.update σ i τ) i) l + 0)) :=
      hpart.add hrem
    rw [add_zero] at htot
    refine le_of_tendsto htot ?_
    filter_upwards with n
    exact finiteHorizon_discounted_le_of_bellman_superharmonic G hStep hOpp τ
      hl0 hl1 hSuper n [] s

/-! ## Generic period-2 public phase helpers -/

/-- Public phase readout (`Fin 2`) for period-2 profiles via history-length parity. -/
def periodTwoPhase (h : History A) : Fin 2 :=
  ⟨h.length % 2, Nat.mod_lt h.length (by decide)⟩

/-- Deterministic period-2 phase transition (`0 ↦ 1`, `1 ↦ 0`). -/
def periodTwoStep (φ : Fin 2) : Fin 2 :=
  if φ = 0 then 1 else 0

omit [Fintype I] [DecidableEq I] [Fintype S] [∀ s i, Fintype (A s i)] in
@[simp]
lemma periodTwoPhase_nil : periodTwoPhase (A := A) [] = 0 := rfl

omit [Fintype I] [DecidableEq I] [Fintype S] [∀ s i, Fintype (A s i)] in
/-- Prepending any completed stage advances `periodTwoPhase` by `periodTwoStep`. -/
lemma periodTwoPhase_cons (st : Σ s, JointAction A s) (h : History A) :
    periodTwoPhase (st :: h) = periodTwoStep (periodTwoPhase h) := by
  unfold periodTwoPhase periodTwoStep
  apply Fin.ext
  split_ifs with hEq
  · have h0 : h.length % 2 = 0 := congrArg Fin.val hEq
    simp only [List.length_cons, Fin.val_one]
    omega
  · have hne : h.length % 2 ≠ 0 := fun h0 => hEq (Fin.ext h0)
    simp only [List.length_cons, Fin.val_zero]
    omega

/-- Package two stationary phase maps into a `PhaseProfile A (Fin 2)`. -/
def periodTwoPhaseProfile (σ₀ σ₁ : ∀ i : I, (s : S) → FinDist (A s i)) :
    PhaseProfile A (Fin 2) :=
  fun i s φ => if φ = 0 then σ₀ i s else σ₁ i s

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- If the phase-0 and phase-1 profiles are history-independent on opponents `j ≠ i`,
then `Game.periodTwoProfile σ₀ σ₁` factors through `periodTwoPhase`. -/
theorem periodTwoProfile_opponentsFactorThroughPhase (σ₀ σ₁ : Profile A) (i : I)
    (h₀ : ∀ j, j ≠ i → ∀ h s, σ₀ j h s = σ₀ j [] s)
    (h₁ : ∀ j, j ≠ i → ∀ h s, σ₁ j h s = σ₁ j [] s) :
    OpponentsFactorThroughPhase (periodTwoProfile σ₀ σ₁) i periodTwoPhase
      ((periodTwoPhaseProfile (fun j s => σ₀ j [] s) (fun j s => σ₁ j [] s)).opponents i) := by
  intro j hj h s
  unfold periodTwoProfile periodTwoStrategy PhaseProfile.opponents periodTwoPhaseProfile
    periodTwoPhase
  split_ifs with hlen hEq hEq
  · exact h₀ j hj h s
  · exfalso
    exact hEq (Fin.ext hlen)
  · exfalso
    exact hlen (congrArg Fin.val hEq)
  · exact h₁ j hj h s

end Game

end Uniform.MathEconLib991
