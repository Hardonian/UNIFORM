/-
Copyright (c) 2026 Marcos Cardozo, Yannik Ole Schiffner, UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcos Cardozo, Yannik Ole Schiffner, UNIFORM Contributors
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.InfinitePi
public import Uniform.MathEconLib991Core

/-!
# Phase 7 Measure-Theoretic Public Play-Law Layer (`Uniform.Phase7.Draws`)

Formalizes the public-history measure-theoretic model of repeated finite absorbing games and
constructs the unique probability law on infinite public plays via independent random tables
and Kolmogorov projective limits:

1. **Public Play-Law & Anti-Vacuity Safeguard (`Law`, `PathwiseUniform`, `TwoForms`)**:
   Defines public records `Record A`, infinite plays `Play A := ℕ → Record A`, chronological
   behavioral strategies `Behavior A i` and profiles `Plan A`, cylinder weights `weight`, and the
   path-law predicate `Law p σ μ`. Embeds `∀ σ : Plan A, ∃! μ : Measure (Play A), Law p σ μ`
   directly inside both `PathwiseUniform` (Theorem 1) and `TwoForms` (Corollary 1) so no integral
   comparison can hold vacuously.
2. **Projective Uniqueness & Random-Table Existence (`Law.unique`, `unique_law`)**:
   Proves `Law.unique` via `IsProjectiveLimit.unique` and constructs `distribution G σ` by pushing
   forward an explicit `Measure.infinitePi` random-table measure `Draws.probability`, establishing
   `unique_law`, `law_integrals`, and `integrable`.
3. **Pathwise Cesàro `liminf` / `limsup` & Almost-Sure Summation (`Cesaro`, `ae_bounded`,
   `ae_fourth`)**:
   Provides bounded pathwise Cesàro `liminf`/`limsup` calculus (`drop`, `of_debt`, `neg_upper`)
   and fourth-moment Borel–Cantelli convergence (`ae_fourth`).

Modification Notice (Apache License 2.0, Section 4(b)):
Adapted from `Absorbing/{Paper,Cylinders,Record,Distribution,Transfer,Checks,Support}.lean`,
`Direct/{Statement,Almost}.lean`, and `UniformEquilibrium/{Draws,Path}.lean` in Marcos Cardozo's
`mhcardozo/absorbing-games-lean` (commit `a24927e68daff38252fcc16ad356d080651eff94`, Apache-2.0),
which builds on Yannik Ole Schiffner's formalization work (Zenodo DOIs `10.5281/zenodo.25285193`
and `10.5281/zenodo.25012846`, Apache-2.0), modified by UNIFORM Contributors for Lean 4.36.0
(`module`, `autoImplicit = false`), Mathlib v4.36.0, and `Uniform.MathEconLib991Core`. See `NOTICE`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false

@[expose] public section

namespace Uniform.Phase7

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal
open Uniform.MathEconLib991

/-! ## 1. Public-History Play-Law Specification (`TheoremOne` & `CorollaryOne`) -/

section PublicModel

variable {I : Type}

/-- Joint pure action profile across players `I`. -/
abbrev Action (A : I → Type) := ∀ i : I, A i

/-- One date of public play: the realized joint action and whether absorption has occurred.
Once absorbed, the stopping record is repeated at all subsequent dates. -/
structure Record (A : I → Type) where
  /-- Realized joint action. -/
  action : Action A
  /-- `true` once the game has absorbed. -/
  stopped : Bool

instance instMeasurableSpaceRecord {A : I → Type} : MeasurableSpace (Record A) := ⊤

instance instMeasurableSingletonRecord {A : I → Type} :
    MeasurableSingletonClass (Record A) := ⟨fun _ => trivial⟩

instance instCountableRecord {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] :
    Countable (Record A) :=
  Function.Injective.countable (f := fun d : Record A => (d.action, d.stopped))
    (by rintro ⟨a, v⟩ ⟨b, w⟩ h; cases h; rfl)

/-- An infinite public play `ℕ → Record A`. -/
abbrev Play (A : I → Type) := ℕ → Record A

/-- Chronological public-history behavioral strategy for player `i`. -/
abbrev Behavior (A : I → Type) [∀ i, Fintype (A i)] (i : I) :=
  List (Action A) → FinDist (A i)

/-- Behavioral strategy profile in the public-history model. -/
abbrev Plan (A : I → Type) [∀ i, Fintype (A i)] :=
  ∀ i : I, Behavior A i

/-- Continuation profile after observing live action profile `a` at date `0`. -/
noncomputable def after {A : I → Type} [∀ i, Fintype (A i)]
    (σ : Plan A) (a : Action A) : Plan A :=
  fun i h => σ i (a :: h)

/-- One-step shift of an infinite public play. -/
def tailPlay {A : I → Type} (x : Play A) : Play A :=
  fun k => x (k + 1)

/-- `n`-step cylinder set of infinite plays agreeing with `x` on dates `0, …, n - 1`. -/
def cylinder {A : I → Type} (x : Play A) (n : ℕ) : Set (Play A) :=
  {y | ∀ k < n, y k = x k}

/-- Exact `n`-step cylinder probability specified by absorption probabilities `p` and
behavioral profile `σ`. -/
noncomputable def weight {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (p : Action A → ℝ) : Plan A → Play A → ℕ → ℝ
  | _, _, 0 => 1
  | σ, x, n + 1 =>
    let a := (x 0).action
    (∏ i : I, (σ i []).pmf (a i)) *
      if (x 0).stopped then
        p a * (if ∀ k < n, x (k + 1) = x 0 then 1 else 0)
      else
        (1 - p a) * weight p (after σ a) (tailPlay x) n

/-- `μ` is the probability law on `Play A` induced by absorption table `p` and profile `σ`. -/
def Law {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (p : Action A → ℝ) (σ : Plan A) (μ : Measure (Play A)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (x : Play A) (n : ℕ), μ.real (cylinder x n) = weight p σ x n

/-- Realized stage payoff at date `n` along play `x`: date `0` pays `g`, and if `x 0` absorbed
then all subsequent dates `n + 1` pay `r (x 0).action`. -/
def playPayoff {A : I → Type} (g r : Action A → I → ℝ) (i : I) : Play A → ℕ → ℝ
  | x, 0 => g (x 0).action i
  | x, n + 1 =>
    if (x 0).stopped then r (x 0).action i else playPayoff g r i (tailPlay x) n

/-- Realized `T`-period Cesàro average payoff along infinite play `x`. -/
noncomputable def playAverage {A : I → Type} (g r : Action A → I → ℝ) (i : I)
    (x : Play A) (T : ℕ) : ℝ :=
  (∑ k ∈ Finset.range T, playPayoff g r i x k) / (T : ℝ)

/-- The four uniform equilibrium comparisons for payoff vector `w`, tolerance `ε`, and profile `σ`:
finite-horizon expected averages for all `T ≥ T₀` AND expected pathwise `liminf` / `limsup`
bounds across every player `i` and every unilateral behavioral deviation `τ`. -/
def Achieves {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ)
    (w : I → ℝ) (ε : ℝ) (σ : Plan A) : Prop :=
  ∃ T₀ : ℕ, 0 < T₀ ∧
    ∀ (i : I) (τ : Behavior A i) (T : ℕ), T₀ ≤ T →
      ∀ (μ ν : Measure (Play A)),
        Law p σ μ →
        Law p (by classical exact Function.update σ i τ) ν →
          (w i - ε ≤ ∫ x, playAverage g r i x T ∂μ) ∧
          ((∫ x, playAverage g r i x T ∂ν) ≤ w i + ε) ∧
          (w i - ε ≤ ∫ x, liminf (playAverage g r i x) atTop ∂μ) ∧
          ((∫ x, limsup (playAverage g r i x) atTop ∂ν) ≤ w i + ε)

/-- **Pathwise Uniform Equilibrium Payoff Existence (`PathwiseUniform`):**
Includes `∀ σ : Plan A, ∃! μ : Measure (Play A), Law p σ μ` directly in the definition as an
anti-vacuity safeguard so that universal quantification over `Law p σ μ` and
`Law p (Function.update σ i τ) ν` cannot hold vacuously. -/
def PathwiseUniform {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ) : Prop :=
  (∀ σ : Plan A, ∃! μ : Measure (Play A), Law p σ μ) ∧
  ∃ w : I → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ σ : Plan A, Achieves g p r w ε σ

/-- Cardozo (2026) Theorem 1 quantified over all finite absorbing games `(g, p, r)`. -/
def TheoremOne : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ),
    (∀ a, 0 ≤ p a ∧ p a ≤ 1) → PathwiseUniform g p r

/-- Product mixed action profile `∀ i, FinDist (A i)` at the live state. -/
abbrev ProductLaw (A : I → Type) [∀ i, Fintype (A i)] := ∀ i : I, FinDist (A i)

/-- Product expectation of `f : Action A → ℝ` under `x : ProductLaw A`. -/
noncomputable def productMean {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (x : ProductLaw A) (f : Action A → ℝ) : ℝ :=
  ∑ a : Action A, (∏ i : I, (x i).pmf (a i)) * f a

/-- Unilateral pure replacement `x[i ↦ pure d]`. -/
noncomputable def soloMove {A : I → Type} [∀ i, Fintype (A i)]
    (x : ProductLaw A) (i : I) (d : A i) : ProductLaw A := by
  classical
  exact Function.update x i (FinDist.pure d)

/-- Normalized discounted payoff rate at discount odds `u > 0` (`u = λ / (1 - λ)`). -/
noncomputable def discountedOdds {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ)
    (u : ℝ) (i : I) (x : ProductLaw A) : ℝ :=
  (productMean x (fun a => p a * r a i) + u * productMean x (fun a => g a i)) /
    (productMean x p + u)

/-- Limiting independent discounted minmax vector `ℓ : I → ℝ` as discount odds `u → 0⁺`. -/
def MinmaxLimit {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ)
    (ℓ : I → ℝ) : Prop :=
  ∀ i : I, ∃ v : ℝ → ℝ, Tendsto v (𝓝[>] 0) (𝓝 (ℓ i)) ∧
    ∀ u : ℝ, 0 < u →
      (∃ x : ProductLaw A, ∀ d : A i,
        discountedOdds g p r u i (soloMove x i d) ≤ v u) ∧
      (∀ x : ProductLaw A, ∃ d : A i,
        v u ≤ discountedOdds g p r u i (soloMove x i d))

/-- Finite contingent public tree over live product mixes `ProductLaw A`. -/
inductive Trial (A : I → Type) [∀ i, Fintype (A i)] where
  /-- Terminal live leaf. -/
  | leaf : Trial A
  /-- Internal live node prescribing `x` and branching on the realized joint action. -/
  | node (x : ProductLaw A) (children : Action A → Trial A) : Trial A

/-- Evaluation triple `(U, Z, b)` of compliance payoff, best unilateral deviation payoff, and
survival probability. -/
abbrev Outcomes (I : Type) := (I → ℝ) × (I → ℝ) × ℝ

/-- Recursive backward-induction evaluation of `Trial A` with live-leaf fallback `ℓ`. -/
noncomputable def evaluateTrial {A : I → Type} [Fintype I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (p : Action A → ℝ) (r : Action A → I → ℝ) (ℓ : I → ℝ) :
    Trial A → Outcomes I
  | .leaf => (ℓ, ℓ, 1)
  | .node x f =>
    let t := fun a => evaluateTrial p r ℓ (f a)
    (fun i => productMean x (fun a => p a * r a i + (1 - p a) * (t a).1 i),
     fun i => Finset.univ.sup' Finset.univ_nonempty fun d =>
       productMean (soloMove x i d) (fun a => p a * r a i + (1 - p a) * (t a).2.1 i),
     productMean x (fun a => (1 - p a) * (t a).2.2))

/-- Event of surviving unabsorbed through the first `n` dates (`0, …, n - 1`). -/
def Survives (A : I → Type) (n : ℕ) : Set (Play A) :=
  {y | ∀ k < n, (y k).stopped = false}

/-- **Form 1 (`AbsorbingPlay`):**
Fixed payoff vector `w` lies in the vanishing-survival limit `(w, w, 0)` of finite contingent
trials `Trial A`, and for every `ε > 0` there is a behavioral profile `σ` achieving `w` within
`ε` whose absorption probability by some finite horizon `n > 0` is at least `1 - ε`. -/
def AbsorbingPlay {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ)
    (ℓ w : I → ℝ) : Prop :=
  (∃ T : ℕ → Trial A, Tendsto (fun n => evaluateTrial p r ℓ (T n)) atTop (𝓝 (w, w, 0))) ∧
  ∀ ε : ℝ, 0 < ε → ∃ σ : Plan A, Achieves g p r w ε σ ∧
    ∃ n : ℕ, 0 < n ∧ ∀ μ : Measure (Play A), Law p σ μ → 1 - ε ≤ μ.real (Survives A n)ᶜ

/-- Safe product condition (`SafeProduct`) fixed independently of `ε`, holding for all mixed
unilateral replacements `d : FinDist (A j)`. -/
def SafeProduct {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ)
    (ℓ w : I → ℝ) (x : ProductLaw A) : Prop :=
  productMean x p = 0 ∧
  (∀ i : I, w i = productMean x (fun a => g a i) ∧ ℓ i ≤ w i) ∧
  ∀ (j : I) (d : FinDist (A j)),
    let y : ProductLaw A := by classical exact Function.update x j d
    0 < productMean y p →
      productMean y (fun a => p a * r a j) / productMean y p ≤ ℓ j ∧
      ∀ i : I, i ≠ j → ℓ i ≤ productMean y (fun a => p a * r a i) / productMean y p

/-- Running public clock `(t, S)` tracking elapsed live rounds and cumulative conditional excess
live payoffs. -/
abbrev Running (I : Type) := ℕ × (I → ℝ)

/-- One-step update of the running public clock `(t, S)` on observing action profile `a`. -/
noncomputable def countStep {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (g : Action A → I → ℝ) (x : ProductLaw A) (s : Running I) (a : Action A) : Running I :=
  (s.1 + 1, fun i => s.2 i +
    (productMean (soloMove x i (a i)) (fun b => g b i) - productMean x (fun b => g b i)))

/-- Chronological public-history test checking action support at every date and cumulative
conditional live excess from date `N` onwards. -/
def Passes {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (g : Action A → I → ℝ) (x : ProductLaw A) (α : ℝ) (N : ℕ) :
    Running I → List (Action A) → Prop
  | _, [] => True
  | s, a :: h =>
    (∀ i : I, 0 < (x i).pmf (a i) ∧
      (N ≤ s.1 + 1 → (countStep g x s a).2 i ≤ α * ((s.1 : ℝ) + 1))) ∧
    Passes g x α N (countStep g x s a) h

/-- First `n` realized joint actions along an infinite play `y : Play A`. -/
def moves (A : I → Type) : ℕ → Play A → List (Action A)
  | 0, _ => []
  | n + 1, y => (y 0).action :: moves A n (tailPlay y)

/-- Event of `n` quiet unabsorbed rounds with no support or excess-payoff alarm. -/
def Quiet {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (g : Action A → I → ℝ) (x : ProductLaw A) (α : ℝ) (N : ℕ) (n : ℕ) : Set (Play A) :=
  {y | y ∈ Survives A n ∧ Passes g x α N (0, 0) (moves A n y)}

/-- **Form 2 (`SafePlay`):**
Fixes a single safe product `x : ProductLaw A` *before* `∀ ε > 0` with `w = g(x)`, and for each
`ε > 0` prescribes `x` on all passing public histories while bounding the perpetual false-alarm
probability below `ε` (`1 - ε ≤ μ.real (⋂ n, Quiet g x α N n)`). -/
def SafePlay {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ)
    (ℓ w : I → ℝ) : Prop :=
  ∃ x : ProductLaw A, SafeProduct g p r ℓ w x ∧
    ∀ ε : ℝ, 0 < ε → ∃ (σ : Plan A) (α : ℝ) (N : ℕ),
      0 < α ∧ 0 < N ∧ Achieves g p r w ε σ ∧
      (∀ h : List (Action A), Passes g x α N (0, 0) h → ∀ i : I, σ i h = x i) ∧
      (∀ μ : Measure (Play A), Law p σ μ → 1 - ε ≤ μ.real (⋂ n, Quiet g x α N n))

/-- **True Paper Corollary 1 (`TwoForms`):**
Fixes the path-law existence/uniqueness anti-vacuity witness, the limiting minmax vector `ℓ`,
the equilibrium payoff vector `w`, AND the alternative (`AbsorbingPlay` vs. `SafePlay` with its
safe product `x`) *before* `∀ ε > 0`. -/
def TwoForms {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ) : Prop :=
  (∀ σ : Plan A, ∃! μ : Measure (Play A), Law p σ μ) ∧
  ∃ ℓ w : I → ℝ, MinmaxLimit g p r ℓ ∧
    (AbsorbingPlay g p r ℓ w ∨ SafePlay g p r ℓ w)

/-- Cardozo (2026) Corollary 1 quantified over all finite absorbing games `(g, p, r)`. -/
def CorollaryOne : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ),
    (∀ a, 0 ≤ p a ∧ p a ≤ 1) → TwoForms g p r

/-- `TwoForms` (Corollary 1) immediately implies `PathwiseUniform` (Theorem 1) with the exact
same payoff vector `w` and path-law uniqueness guarantee. -/
theorem TwoForms.pathwiseUniform {A : I → Type} [Fintype I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {g : Action A → I → ℝ} {p : Action A → ℝ} {r : Action A → I → ℝ}
    (h : TwoForms g p r) :
    PathwiseUniform g p r := by
  obtain ⟨hlaw, ℓ, w, _, halt⟩ := h
  refine ⟨hlaw, w, fun ε hε => ?_⟩
  rcases halt with habs | ⟨x, _, hsafe⟩
  · obtain ⟨σ, hach, _⟩ := habs.2 ε hε
    exact ⟨σ, hach⟩
  · obtain ⟨σ, _, _, _, _, hach, _, _⟩ := hsafe ε hε
    exact ⟨σ, hach⟩

end PublicModel

/-! ## 2. Cylinder Measurability and Projective Uniqueness (`Law.unique`) -/

section Cylinders

variable {I : Type} {A : I → Type}

theorem mem_cylinder_succ (x y : Play A) (n : ℕ) :
    y ∈ cylinder x (n + 1) ↔ y 0 = x 0 ∧ tailPlay y ∈ cylinder (tailPlay x) n := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.succ_pos n), fun k hk => h (k + 1) (Nat.succ_lt_succ hk)⟩
  · rintro ⟨h₀, h⟩ (_ | k) hk
    · exact h₀
    · exact h k (Nat.lt_of_succ_lt_succ hk)

theorem cylinder_eq (x : Play A) (n : ℕ) :
    cylinder x n =
      (Finset.restrict (π := fun _ => Record A) (Finset.range n)) ⁻¹'
        {(Finset.range n).restrict x} := by
  ext y
  change (∀ k < n, y k = x k) ↔ (Finset.range n).restrict y = (Finset.range n).restrict x
  constructor
  · exact fun h => funext fun k => h k (Finset.mem_range.mp k.property)
  · exact fun h k hk => congrFun h ⟨k, Finset.mem_range.mpr hk⟩

theorem measurable_cylinder (x : Play A) (n : ℕ) :
    MeasurableSet (cylinder x n) := by
  rw [cylinder_eq]
  exact (measurableSet_singleton _).preimage (Finset.measurable_restrict _)

theorem tailPlay_measurable : Measurable (tailPlay (A := A)) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)

theorem playPayoff_measurable [Fintype I] [∀ i, Fintype (A i)]
    (g r : Action A → I → ℝ) (i : I) (n : ℕ) :
    Measurable (fun x : Play A => playPayoff g r i x n) := by
  have hatStart (u : Action A → I → ℝ) :
      Measurable (fun x : Play A => u (x 0).action i) :=
    (measurable_of_countable (fun a : Record A => u a.action i)).comp (measurable_pi_apply 0)
  induction n with
  | zero => simpa only [playPayoff] using hatStart g
  | succ n ih =>
    simp only [playPayoff]
    have hstop : MeasurableSet {x : Play A | (x 0).stopped = true} :=
      (show MeasurableSet {d : Record A | d.stopped = true} from trivial).preimage
        (measurable_pi_apply 0)
    exact Measurable.ite hstop (hatStart r) (ih.comp tailPlay_measurable)

theorem playAverage_measurable [Fintype I] [∀ i, Fintype (A i)]
    (g r : Action A → I → ℝ) (i : I) (T : ℕ) :
    Measurable (fun x : Play A => playAverage g r i x T) :=
  (Finset.measurable_fun_sum _ (fun k _ => playPayoff_measurable g r i k)).div_const _

/-- **Kolmogorov Projective Uniqueness (`Law.unique`):**
Any two probability measures on `Play A` assigning the prescribed `weight p σ` to every finite
cylinder set are equal. -/
theorem Law.unique [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {p : Action A → ℝ} {σ : Plan A} {μ ν : Measure (Play A)}
    (h : Law p σ μ) (k : Law p σ ν) : μ = ν := by
  have : IsProbabilityMeasure μ := h.1
  have : IsProbabilityMeasure ν := k.1
  have hsame (x : Play A) (n : ℕ) : μ (cylinder x n) = ν (cylinder x n) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
      ((h.2 x n).trans (k.2 x n).symm)
  have heq (n : ℕ) : μ.map (Finset.range n).restrict = ν.map (Finset.range n).restrict := by
    refine Measure.ext_of_singleton fun y => ?_
    rw [Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _),
      Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _)]
    let d : Record A := ⟨fun i => Classical.arbitrary (A i), false⟩
    let x : Play A := fun j => if hj : j ∈ Finset.range n then y ⟨j, hj⟩ else d
    have hx : (Finset.range n).restrict x = y := by
      funext j
      exact dite_eq_left j.property
    simpa only [cylinder_eq, hx] using hsame x n
  let P := fun J : Finset ℕ => μ.map J.restrict
  have hμ : IsProjectiveLimit μ P := fun _ => rfl
  refine hμ.unique fun J => ?_
  obtain ⟨n, hsub⟩ := J.exists_nat_subset_range
  have e := congrArg (Measure.map (Finset.restrict₂ (π := fun _ => Record A) hsub)) (heq n)
  rw [Measure.map_map (Finset.measurable_restrict₂ hsub) (Finset.measurable_restrict _),
    Measure.map_map (Finset.measurable_restrict₂ hsub) (Finset.measurable_restrict _),
    Finset.restrict₂_comp_restrict] at e
  exact e.symm

end Cylinders

/-! ## 3. Cesàro `liminf` / `limsup` Calculus and Almost-Sure Convergence -/

namespace Cesaro

/-- `n`-step Cesàro average of a real sequence `u : ℕ → ℝ`. -/
noncomputable def avg (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, u k) / (n : ℝ)

theorem avg_bound {u : ℕ → ℝ} {B : ℝ} (hu : ∀ t, |u t| ≤ B) {n : ℕ} (hn : 0 < n) :
    |avg u n| ≤ B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (u 0)) (hu 0)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold avg
  rw [abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
  calc |∑ k ∈ Finset.range n, u k|
      ≤ ∑ k ∈ Finset.range n, |u k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, B := Finset.sum_le_sum fun k _ => hu k
    _ = B * (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem avg_constant (c : ℝ) {n : ℕ} (hn : 0 < n) :
    avg (fun _ => c) n = c := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold avg
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ c hne]

theorem bounds {u : ℕ → ℝ} {B : ℝ} (hu : ∀ t, |u t| ≤ B) :
    IsBoundedUnder (· ≥ ·) atTop (avg u) ∧ IsBoundedUnder (· ≤ ·) atTop (avg u) := by
  have h : ∀ᶠ n in atTop, -B ≤ avg u n ∧ avg u n ≤ B :=
    (eventually_gt_atTop 0).mono fun n hn => abs_le.mp (avg_bound hu hn)
  exact ⟨isBoundedUnder_of_eventually_ge (h.mono fun _ h => h.1),
    isBoundedUnder_of_eventually_le (h.mono fun _ h => h.2)⟩

theorem lower_bound {u : ℕ → ℝ} {B : ℝ} (hu : ∀ t, |u t| ≤ B) :
    |liminf (avg u) atTop| ≤ B := by
  obtain ⟨lo, hi⟩ := bounds hu
  have h : ∀ᶠ n in atTop, -B ≤ avg u n ∧ avg u n ≤ B :=
    (eventually_gt_atTop 0).mono fun n hn => abs_le.mp (avg_bound hu hn)
  exact abs_le.mpr ⟨le_liminf_of_le hi.isCoboundedUnder_ge (h.mono fun _ h => h.1),
    liminf_le_of_frequently_le (h.mono fun _ h => h.2).frequently lo⟩

theorem of_debt {u : ℕ → ℝ} {B b c : ℝ} (hu : ∀ t, |u t| ≤ B)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) * c ≤ (∑ k ∈ Finset.range n, u k) + b) :
    c ≤ liminf (avg u) atTop := by
  apply le_of_forall_pos_le_add
  intro e he
  rw [← sub_le_iff_le_add]
  obtain ⟨N, hN⟩ := exists_nat_gt (b / e)
  refine le_liminf_of_le (bounds hu).2.isCoboundedUnder_ge ?_
  filter_upwards [h, eventually_ge_atTop N, eventually_gt_atTop 0] with n hn big hp
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp
  have hb := (div_le_iff₀ he).mp (hN.le.trans (Nat.cast_le.mpr big))
  rw [avg, le_div_iff₀ hpos]
  linarith only [hn, hb]

/-- Dropping the bounded date-`0` payoff cannot decrease the Cesàro `liminf`. -/
theorem drop {u : ℕ → ℝ} {B : ℝ} (hu : ∀ t, |u t| ≤ B) :
    liminf (avg (fun t => u (t + 1))) atTop ≤ liminf (avg u) atTop := by
  refine liminf_le_of_le (bounds (fun t => hu (t + 1))).1 ?_
  intro c hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  apply of_debt (b := c - u 0) hu
  filter_upwards [eventually_gt_atTop (N + 1)] with n hn
  cases n with
  | zero => omega
  | succ k =>
    have hp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h := hN k (by omega)
    rw [avg, le_div_iff₀ hp] at h
    rw [Finset.sum_range_succ', Nat.cast_succ]
    linarith only [h]

theorem neg_upper {u : ℕ → ℝ} {B : ℝ} (hu : ∀ t, |u t| ≤ B) :
    liminf (avg (fun t => -u t)) atTop = -limsup (avg u) atTop := by
  have hn : ∀ t, |-u t| ≤ B := fun t => (abs_neg _).trans_le (hu _)
  have heq (n : ℕ) : avg (fun t => -u t) n = -avg u n := by
    rw [avg, avg, Finset.sum_neg_distrib, neg_div]
  obtain ⟨lo, hi⟩ := bounds hu
  obtain ⟨ln, hn'⟩ := bounds hn
  apply le_antisymm
  · refine liminf_le_of_le ln ?_
    intro b hb
    rw [le_neg]
    refine limsup_le_of_le lo.isCoboundedUnder_le ?_
    filter_upwards [hb] with n hn
    rw [heq] at hn
    exact le_neg.mp hn
  · rw [neg_le]
    refine le_limsup_of_le hi ?_
    intro b hb
    rw [neg_le]
    refine le_liminf_of_le hn'.isCoboundedUnder_ge ?_
    filter_upwards [hb] with n hn
    rw [heq]
    exact neg_le_neg hn

theorem upper_bound {u : ℕ → ℝ} {B : ℝ} (hu : ∀ t, |u t| ≤ B) :
    |limsup (avg u) atTop| ≤ B := by
  have h := lower_bound (fun t => (abs_neg (u t)).trans_le (hu t))
  rw [neg_upper hu, abs_neg] at h
  exact h

end Cesaro

section AlmostSure

/-- Monotone nonnegative sequences with uniformly bounded expectations are almost surely bounded. -/
theorem ae_bounded {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {C : ℝ}
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n x, 0 ≤ f n x) (mono : Monotone f)
    (bd : ∀ n, (∫ x, f n x ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, ∃ b : ℝ, ∀ n, f n x ≤ b := by
  let g (n : ℕ) (x : X) := ENNReal.ofReal (f n x)
  have hg (n : ℕ) : Measurable (g n) := (hm n).ennreal_ofReal
  have mg : Monotone g := fun _ _ le x => ENNReal.ofReal_le_ofReal (mono le x)
  have b : (∫⁻ x, ⨆ n, g n x ∂μ) ≤ ENNReal.ofReal C := by
    rw [lintegral_iSup hg mg]
    apply iSup_le
    intro n
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (bd n)
  filter_upwards [ae_lt_top (Measurable.iSup hg) (b.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
  exact ⟨_, fun n => (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (le_iSup (fun n => g n x) n)⟩

/-- Fourth-moment `O(1 / n^2)` decay implies almost-sure convergence to `0`. -/
theorem ae_fourth {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}
    (hm : ∀ n, Measurable (f n))
    (hi : ∀ n, Integrable (fun x => f n x ^ 4) μ)
    (bd : ∀ n, (∫ x, f n x ^ 4 ∂μ) ≤ 8 * (1 / (n : ℝ) ^ 2)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  let g (n : ℕ) (x : X) := ∑ k ∈ Finset.range n, f k x ^ 4
  have sm : Summable (fun n : ℕ => 8 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left 8
  have m (n : ℕ) : Measurable (g n) :=
    Finset.measurable_sum _ fun k _ => (hm k).pow_const 4
  have ig (n : ℕ) : Integrable (g n) μ := integrable_finsetSum _ fun k _ => hi k
  have pos (n : ℕ) (x : X) : 0 ≤ g n x := Finset.sum_nonneg fun _ _ => by positivity
  have mono : Monotone g := by
    intro n l le x
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le) (fun _ _ _ => by positivity)
  have bound (n : ℕ) : (∫ x, g n x ∂μ) ≤ ∑' k : ℕ, 8 * (1 / (k : ℝ) ^ 2) := by
    unfold g
    rw [integral_finsetSum _ (fun k _ => hi k)]
    exact (Finset.sum_le_sum fun k _ => bd k).trans (sm.sum_le_tsum _ (fun _ _ => by positivity))
  filter_upwards [ae_bounded m ig pos mono bound] with x hx
  obtain ⟨b, h⟩ := hx
  have sf : Summable (fun n => f n x ^ 4) := summable_of_sum_range_le (fun _ => by positivity) h
  have t := sf.tendsto_atTop_zero
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have sq := (Real.continuous_sqrt.tendsto 0).comp t
  simp only [Function.comp_def, show 4 = 2 * 2 by rfl, pow_mul, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (sq_nonneg (_ : ℝ)), Real.sqrt_zero] at sq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp sq

end AlmostSure

/-! ## 4. Independent Random-Table Probability Space (`Ticket`, `Draws`) -/

/-- Discrete measurable wrapper around a finite outcome `T`. -/
structure Ticket (T : Type) where
  /-- Wrapped value. -/
  val : T

namespace Ticket

instance instMeasurableSpace {T : Type} : MeasurableSpace (Ticket T) := ⊤

instance instMeasurableSingletonClass {T : Type} :
    MeasurableSingletonClass (Ticket T) := ⟨fun _ => trivial⟩

instance instCountable {T : Type} [Countable T] : Countable (Ticket T) :=
  Function.Injective.countable (f := Ticket.val) (fun ⟨x⟩ ⟨y⟩ h => by cases h; rfl)

end Ticket

/-- Probability measure on `Ticket T` associated with a finite distribution `p : FinDist T`. -/
noncomputable def finDistMeasure {T : Type} [Fintype T] (p : FinDist T) : Measure (Ticket T) :=
  ∑ a : T, ENNReal.ofReal (p.pmf a) • Measure.dirac (Ticket.mk a)

instance instIsProbabilityMeasureFinDist {T : Type} [Fintype T] (p : FinDist T) :
    IsProbabilityMeasure (finDistMeasure p) where
  measure_univ := by
    simp only [finDistMeasure, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i), p.sum_one, ENNReal.ofReal_one]

theorem integral_finDistMeasure {T : Type} [Fintype T] (p : FinDist T) (f : Ticket T → ℝ) :
    (∫ t, f t ∂finDistMeasure p) = p.expect (fun a => f ⟨a⟩) := by
  unfold finDistMeasure FinDist.expect
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (p.nonneg i), smul_eq_mul]
  · exact fun a _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem finDistMeasure_positive_ae {T : Type} [Fintype T] (p : FinDist T) :
    ∀ᵐ y ∂finDistMeasure p, 0 < p.pmf y.val := by
  rw [ae_iff]
  unfold finDistMeasure
  rw [sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases (p.nonneg t).eq_or_lt with h | h
  · simp [← h]
  · simp [smul_apply, Set.indicator]

namespace Draws

/-- Absorbing state tag: `none` denotes continued live play; `some a` denotes absorption at `a`. -/
abbrev AbsState {I : Type} (A : I → Type) := Option (Action A)

/-- Table index: every one-step distribution over `(Action A × AbsState A)`. -/
abbrev Key {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] :=
  FinDist (Action A × AbsState A)

/-- Outcome cell for table key `k`. -/
abbrev Cell {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (_k : Key A) :=
  Ticket (Action A × AbsState A)

/-- One date's random table containing an independent draw for every one-step distribution. -/
abbrev Table {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] :=
  ∀ k : Key A, Cell k

/-- Infinite sequence of independent random tables across dates `n : ℕ`. -/
abbrev Ω {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] :=
  ℕ → Table A

/-- Product probability measure on a single random table `Table A`. -/
noncomputable def tableMeasure {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] :
    Measure (Table A) :=
  Measure.infinitePi fun k : Key A => finDistMeasure k

instance instIsProbTable {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] :
    IsProbabilityMeasure (tableMeasure A) := by
  unfold tableMeasure; infer_instance

/-- Product probability measure on `Ω A = ℕ → Table A`. -/
noncomputable def probability {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] :
    Measure (Ω A) :=
  Measure.infinitePi fun _ : ℕ => tableMeasure A

instance instIsProbOmega {I : Type} (A : I → Type) [Fintype I] [∀ i, Fintype (A i)] :
    IsProbabilityMeasure (probability A) := by
  unfold probability; infer_instance

/-- Shift the random-table stream by one date. -/
def shift {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (ω : Ω A) : Ω A :=
  fun n => ω (n + 1)

theorem shift_measurable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] :
    Measurable (shift (A := A)) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)

theorem head_tail {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (k : Key A) :
    (probability A).map (fun ω => (ω 0 k, shift ω)) =
      (finDistMeasure k).prod (probability A) := by
  have hi : iIndepFun (fun n (ω : Ω A) => ω n) (probability A) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => tableMeasure A)
      (X := fun _ x => x) (fun _ => measurable_id)
  have sep : Disjoint ({0} : Set ℕ) {n | 0 < n} := by
    rw [Set.disjoint_singleton_left]; exact lt_irrefl (0 : ℕ)
  have h := hi.indepFun_set _ _ sep (fun n => measurable_pi_apply n)
  let f := fun y : ({0} : Set ℕ) → Table A => y ⟨0, rfl⟩ k
  let g := fun y : {n : ℕ | 0 < n} → Table A => fun n : ℕ => y ⟨n + 1, Nat.succ_pos _⟩
  have hf : Measurable f := (measurable_pi_apply k).comp (measurable_pi_apply _)
  have hg : Measurable g := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hi' : IndepFun (fun ω : Ω A => ω 0 k) shift (probability A) := h.comp hf hg
  have hm : Measurable (fun ω : Ω A => ω 0 k) :=
    (measurable_pi_apply k).comp (measurable_pi_apply 0)
  rw [hi'.map_prod_eq_prod_map_map hm.aemeasurable shift_measurable.aemeasurable]
  have h₀ : (probability A).map (fun ω => ω 0 k) = finDistMeasure k := by
    change (probability A).map ((fun t : Table A => t k) ∘ (fun ω : Ω A => ω 0)) = _
    rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _)]
    unfold probability
    rw [Measure.infinitePi_map_eval]
    exact Measure.infinitePi_map_eval (fun k' : Key A => finDistMeasure k') k
  have h₁ : (probability A).map shift = probability A :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => tableMeasure A)
      (f := Nat.succ) Nat.succ_injective
  rw [h₀, h₁]

theorem integrate {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    (k : Key A) (f : Cell k → Ω A → ℝ)
    (hm : ∀ a, Measurable (f a)) {B : ℝ} (hb : ∀ a ω, |f a ω| ≤ B) :
    (∫ ω, f (ω 0 k) (shift ω) ∂probability A) =
      k.expect (fun p => ∫ ω, f ⟨p⟩ ω ∂probability A) := by
  let g := fun p : Cell k × Ω A => f p.1 p.2
  have mg : Measurable g := measurable_from_prod_countable_right hm
  have h : Measurable (fun ω : Ω A => (ω 0 k, shift ω)) :=
    ((measurable_pi_apply k).comp (measurable_pi_apply 0)).prodMk shift_measurable
  have hg : Integrable g ((finDistMeasure k).prod (probability A)) :=
    Integrable.of_bound mg.aestronglyMeasurable B <|
      Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _ _
  rw [← integral_map h.aemeasurable mg.aestronglyMeasurable, head_tail,
    integral_prod _ hg, integral_finDistMeasure]

theorem shift_ae {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    {P : Ω A → Prop} (h : ∀ᵐ ω ∂probability A, P ω) :
    ∀ᵐ ω ∂probability A, P (shift ω) := by
  have he : (probability A).map shift = probability A :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => tableMeasure A)
      (f := Nat.succ) Nat.succ_injective
  exact ae_of_ae_map shift_measurable.aemeasurable
    (he.symm ▸ h : ∀ᵐ ω ∂(probability A).map shift, P ω)

theorem sample_map {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (k : Key A) :
    (probability A).map (fun ω => ω 0 k) = finDistMeasure k := by
  change (probability A).map ((fun t : Table A => t k) ∘ (fun ω : Ω A => ω 0)) = _
  rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _)]
  unfold probability
  rw [Measure.infinitePi_map_eval]
  exact Measure.infinitePi_map_eval (fun k' : Key A => finDistMeasure k') k

theorem sample_ae {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] (k : Key A) :
    ∀ᵐ ω ∂probability A, 0 < k.pmf (ω 0 k).val := by
  have hm : Measurable (fun ω : Ω A => ω 0 k) :=
    (measurable_pi_apply k).comp (measurable_pi_apply 0)
  refine ae_of_ae_map (p := fun y => 0 < k.pmf y.val) hm.aemeasurable ?_
  rw [sample_map]
  exact finDistMeasure_positive_ae k

end Draws

/-! ## 5. Absorbing Table Game (`AbsGame`), Pushforward Law, and `unique_law` -/

/-- Reverse-chronological behavioral strategy for player `i` (most recent action first). -/
abbrev AbsStrategy {I : Type} (A : I → Type) [∀ i, Fintype (A i)] (i : I) :=
  List (Action A) → FinDist (A i)

/-- Reverse-chronological behavioral profile. -/
abbrev AbsProfile {I : Type} (A : I → Type) [∀ i, Fintype (A i)] :=
  ∀ i : I, AbsStrategy A i

/-- Advance an `AbsProfile` after observing live action profile `a`. -/
noncomputable def absAfter {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
    (σ : AbsProfile A) (a : Action A) : AbsProfile A :=
  fun i h => σ i (h ++ [a])

/-- Current-stage mixed action row `fun i => σ i []`. -/
noncomputable def absRow {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
    (σ : AbsProfile A) : ProductLaw A :=
  fun i => σ i []

/-- Encode a chronological `Behavior A i` as a reverse-chronological `AbsStrategy A i`. -/
noncomputable def encode {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
    (_i : I) (τ : Behavior A _i) : AbsStrategy A _i :=
  fun h => τ h.reverse

/-- Encode a chronological `Plan A` as a reverse-chronological `AbsProfile A`. -/
noncomputable def internal {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
    (σ : Plan A) : AbsProfile A :=
  fun i => encode i (σ i)

/-- Read an `AbsProfile A` as a chronological public `Plan A`. -/
noncomputable def readPlan {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
    (ρ : AbsProfile A) : Plan A :=
  fun i h => ρ i h.reverse

theorem internal_read {I : Type} {A : I → Type} [∀ i, Fintype (A i)] (ρ : AbsProfile A) :
    internal (readPlan ρ) = ρ := by
  funext i h
  simp [internal, encode, readPlan, List.reverse_reverse]

theorem internal_update {I : Type} {A : I → Type} [DecidableEq I] [∀ i, Fintype (A i)]
    (σ : Plan A) (i : I) (τ : Behavior A i) :
    internal (Function.update σ i τ) = Function.update (internal σ) i (encode i τ) := by
  funext j
  by_cases h : j = i
  · subst h; simp [internal]
  · simp [internal, Function.update_of_ne h]

theorem internal_after {I : Type} {A : I → Type} [∀ i, Fintype (A i)]
    (σ : Plan A) (a : Action A) :
    internal (after σ a) = absAfter (internal σ) a := by
  funext i h
  simp [internal, encode, after, absAfter]

/-- Finite absorbing game in primitive table form `(g, p, r)`. -/
structure AbsGame {I : Type} (A : I → Type) where
  /-- Live stage payoff table. -/
  g : Action A → I → ℝ
  /-- Absorption probability table. -/
  p : Action A → ℝ
  /-- Post-absorption permanent payoff table. -/
  r : Action A → I → ℝ
  /-- Every absorption probability lies in `[0, 1]`. -/
  prob : ∀ a : Action A, 0 ≤ p a ∧ p a ≤ 1

namespace AbsGame

section FixedGame

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
variable (G : AbsGame A)

/-- Transition distribution over `Option (Action A)` after joint action `a`. -/
noncomputable def transition (a : Action A) : FinDist (Draws.AbsState A) where
  pmf
    | none => 1 - G.p a
    | some b => by classical exact if b = a then G.p a else 0
  nonneg := by
    rintro (_ | b)
    · exact sub_nonneg.mpr (G.prob a).2
    · classical
      by_cases h : b = a <;> simp [h, (G.prob a).1]
  sum_one := by
    rw [Fintype.sum_option]
    simp

/-- Combined one-step distribution over `(Action A × AbsState A)` under `σ`. -/
noncomputable def stepDist (σ : AbsProfile A) : Draws.Key A where
  pmf y := (FinDist.productD (absRow σ)).pmf y.1 * (G.transition y.1).pmf y.2
  nonneg y := mul_nonneg ((FinDist.productD (absRow σ)).nonneg _) ((G.transition _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, FinDist.sum_one, mul_one]

/-- Date-`0` realized `(action, nextState)` read from random table `ω 0`. -/
noncomputable def draw (σ : AbsProfile A) (ω : Draws.Ω A) : Action A × Draws.AbsState A :=
  (ω 0 (G.stepDist σ)).val

/-- Uniform finite bound `∑ a, ∑ j, (|g a j| + |r a j|)` on all stage payoffs. -/
noncomputable def budget : ℝ :=
  ∑ a : Action A, ∑ j : I, (|G.g a j| + |G.r a j|)

theorem budget_nonneg : 0 ≤ G.budget :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem budget_bound (a : Action A) (i : I) :
    |G.g a i| + |G.r a i| ≤ G.budget := by
  have pos (d : Action A) (j : I) : 0 ≤ |G.g d j| + |G.r d j| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  unfold budget
  exact (Finset.single_le_sum (f := fun j => |G.g a j| + |G.r a j|)
    (fun j _ => pos a j) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun d => ∑ j : I, (|G.g d j| + |G.r d j|))
      (fun d _ => Finset.sum_nonneg fun j _ => pos d j) (Finset.mem_univ a))

/-- Realized stage payoff at date `n` on sample space `Draws.Ω A`. -/
noncomputable def payoff (i : I) : AbsProfile A → Draws.Ω A → ℕ → ℝ
  | σ, ω, 0 => G.g (G.draw σ ω).1 i
  | σ, ω, n + 1 =>
    match (G.draw σ ω).2 with
    | none => payoff i (absAfter σ (G.draw σ ω).1) (Draws.shift ω) n
    | some _ => G.r (G.draw σ ω).1 i

/-- Realized `T`-period Cesàro average on `Draws.Ω A`. -/
noncomputable def average (i : I) (σ : AbsProfile A) (ω : Draws.Ω A) (T : ℕ) : ℝ :=
  (∑ k ∈ Finset.range T, G.payoff i σ ω k) / (T : ℝ)

/-- Expected `T`-period average payoff under `Draws.probability A`. -/
noncomputable def expected (i : I) (σ : AbsProfile A) (T : ℕ) : ℝ :=
  ∫ ω, G.average i σ ω T ∂Draws.probability A

/-- Expected pathwise `liminf` of Cesàro averages under `Draws.probability A`. -/
noncomputable def lower (i : I) (σ : AbsProfile A) : ℝ :=
  ∫ ω, liminf (G.average i σ ω) atTop ∂Draws.probability A

/-- Expected pathwise `limsup` of Cesàro averages under `Draws.probability A`. -/
noncomputable def upper (i : I) (σ : AbsProfile A) : ℝ :=
  ∫ ω, limsup (G.average i σ ω) atTop ∂Draws.probability A

/-- Internal four-comparison attainment predicate on `Draws.Ω A`. -/
def Attains (w : I → ℝ) (ε : ℝ) (σ : AbsProfile A) : Prop :=
  ∃ T₀ : ℕ, 0 < T₀ ∧
    ∀ (i : I) (τ : AbsStrategy A i) (T : ℕ), T₀ ≤ T →
      w i - ε ≤ G.expected i σ T ∧
      G.expected i (by classical exact Function.update σ i τ) T ≤ w i + ε ∧
      w i - ε ≤ G.lower i σ ∧
      G.upper i (by classical exact Function.update σ i τ) ≤ w i + ε

theorem draw_integral (σ : AbsProfile A) (f : Action A → Draws.AbsState A → Draws.Ω A → ℝ)
    (hm : ∀ a t, Measurable (f a t)) {B : ℝ} (hb : ∀ a t ω, |f a t ω| ≤ B) :
    (∫ ω, f (G.draw σ ω).1 (G.draw σ ω).2 (Draws.shift ω) ∂Draws.probability A) =
      ∑ a : Action A, (∏ j : I, (σ j []).pmf (a j)) *
        ((1 - G.p a) * (∫ ω, f a none ω ∂Draws.probability A) +
          G.p a * (∫ ω, f a (some a) ω ∂Draws.probability A)) := by
  refine (Draws.integrate (G.stepDist σ) (fun y ω => f y.val.1 y.val.2 ω)
    (fun y => hm _ _) (fun y => hb _ _)).trans ?_
  unfold FinDist.expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  classical
  simp [Fintype.sum_option, stepDist, FinDist.productD, absRow, transition, mul_add, mul_assoc]

theorem draw_measurable (σ : AbsProfile A) (f : Action A → Draws.AbsState A → Draws.Ω A → ℝ)
    (hm : ∀ a t, Measurable (f a t)) :
    Measurable fun ω => f (G.draw σ ω).1 (G.draw σ ω).2 (Draws.shift ω) := by
  let k : Draws.Key A := G.stepDist σ
  let g := fun p : Ticket (Action A × Draws.AbsState A) × Draws.Ω A =>
    f p.1.val.1 p.1.val.2 p.2
  have hg : Measurable g := measurable_from_prod_countable_right fun p => hm p.val.1 p.val.2
  exact hg.comp (((measurable_pi_apply k).comp (measurable_pi_apply 0)).prodMk
    Draws.shift_measurable)

theorem payoff_bound (i : I) (σ : AbsProfile A) (ω : Draws.Ω A) (n : ℕ) :
    |G.payoff i σ ω n| ≤ G.budget := by
  induction n generalizing σ ω with
  | zero =>
    rw [payoff]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (G.budget_bound _ i)
  | succ n ih =>
    rw [payoff]
    split
    · exact ih _ _
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (G.budget_bound _ i)

theorem payoff_measurable (i : I) (σ : AbsProfile A) (n : ℕ) :
    Measurable (fun ω => G.payoff i σ ω n) := by
  induction n generalizing σ with
  | zero =>
    simp only [payoff]
    exact G.draw_measurable σ (fun a _ _ => G.g a i) (fun _ _ => measurable_const)
  | succ n ih =>
    simp only [payoff]
    let f := fun (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) =>
      match t with
      | none => G.payoff i (absAfter σ a) ω n
      | some _ => G.r a i
    have mf : ∀ a t, Measurable (f a t) := by
      rintro a (_ | _)
      · exact ih _
      · exact measurable_const
    exact G.draw_measurable σ f mf

theorem payoff_integrable (i : I) (σ : AbsProfile A) (n : ℕ) :
    Integrable (fun ω => G.payoff i σ ω n) (Draws.probability A) :=
  Integrable.of_bound (G.payoff_measurable i σ n).aestronglyMeasurable G.budget
    (Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (G.payoff_bound i σ ω n))

theorem integrable_all (i : I) (σ : AbsProfile A) :
    (∀ T : ℕ, Integrable (fun ω => G.average i σ ω T) (Draws.probability A)) ∧
    Integrable (fun ω => liminf (G.average i σ ω) atTop) (Draws.probability A) ∧
    Integrable (fun ω => limsup (G.average i σ ω) atTop) (Draws.probability A) := by
  have hm (n : ℕ) : Measurable (fun ω => G.average i σ ω n) :=
    (Finset.measurable_fun_sum _ (fun k _ => G.payoff_measurable i σ k)).div_const _
  refine ⟨fun T => ?_, ?_, ?_⟩
  · exact (integrable_finsetSum _ (fun k _ => G.payoff_integrable i σ k)).div_const _
  · exact Integrable.of_bound (Measurable.liminf hm).aestronglyMeasurable G.budget
      (Eventually.of_forall fun ω =>
        (Real.norm_eq_abs _).trans_le (Cesaro.lower_bound (G.payoff_bound i σ ω)))
  · exact Integrable.of_bound (Measurable.limsup hm).aestronglyMeasurable G.budget
      (Eventually.of_forall fun ω =>
        (Real.norm_eq_abs _).trans_le (Cesaro.upper_bound (G.payoff_bound i σ ω)))

/-- Recursive stage-`n` expected payoff without random tables. -/
noncomputable def stage (i : I) : AbsProfile A → ℕ → ℝ
  | σ, 0 => ∑ a : Action A, (∏ j : I, (σ j []).pmf (a j)) * G.g a i
  | σ, n + 1 => ∑ a : Action A, (∏ j : I, (σ j []).pmf (a j)) *
      ((1 - G.p a) * stage i (absAfter σ a) n + G.p a * G.r a i)

theorem stage_mean (i : I) (σ : AbsProfile A) (n : ℕ) :
    (∫ ω, G.payoff i σ ω n ∂Draws.probability A) = G.stage i σ n := by
  induction n generalizing σ with
  | zero =>
    have eq := G.draw_integral σ (fun a _ _ => G.g a i) (fun _ _ => measurable_const)
      (B := G.budget) (fun a _ _ =>
        (le_add_of_nonneg_right (abs_nonneg _)).trans (G.budget_bound a i))
    simp only [payoff, stage]
    refine eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    simp only [integral_const, probReal_univ, one_smul]
    ring
  | succ n ih =>
    let f := fun (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) =>
      match t with
      | none => G.payoff i (absAfter σ a) ω n
      | some _ => G.r a i
    have hm : ∀ a t, Measurable (f a t) := by
      rintro a (_ | _)
      · exact G.payoff_measurable _ _ _
      · exact measurable_const
    have hb : ∀ a t ω, |f a t ω| ≤ G.budget := by
      rintro a (_ | _) ω
      · exact G.payoff_bound _ _ _ _
      · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (G.budget_bound a i)
    simp only [payoff, stage]
    refine (G.draw_integral σ f hm hb).trans ?_
    simp only [f, ih, integral_const, probReal_univ, one_smul]

theorem finite_formula (i : I) (σ : AbsProfile A) (T : ℕ) :
    G.expected i σ T = (∑ n ∈ Finset.range T, G.stage i σ n) / (T : ℝ) := by
  unfold expected average
  rw [integral_div, integral_finsetSum _ (fun n _ => G.payoff_integrable i σ n)]
  simp only [stage_mean]

/-- Signed realized lower limit `liminf (avg (z * payoff))` on `Draws.Ω A`. -/
noncomputable def tailValue (i : I) (z : ℝ) (σ : AbsProfile A) (ω : Draws.Ω A) : ℝ :=
  liminf (Cesaro.avg (fun n => z * G.payoff i σ ω n)) atTop

/-- Expected signed lower limit `∫ ω, tailValue i z σ ω ∂ℙ`. -/
noncomputable def tailExpect (i : I) (z : ℝ) (σ : AbsProfile A) : ℝ :=
  ∫ ω, G.tailValue i z σ ω ∂Draws.probability A

theorem signed_payoff_bound (i : I) {z : ℝ} (hz : |z| = 1) (σ : AbsProfile A)
    (ω : Draws.Ω A) (n : ℕ) :
    |z * G.payoff i σ ω n| ≤ G.budget := by
  rw [abs_mul, hz, one_mul]
  exact G.payoff_bound i σ ω n

theorem tail_bound (i : I) {z : ℝ} (hz : |z| = 1) (σ : AbsProfile A) (ω : Draws.Ω A) :
    |G.tailValue i z σ ω| ≤ G.budget :=
  Cesaro.lower_bound (G.signed_payoff_bound i hz σ ω)

theorem tail_measurable (i : I) (z : ℝ) (σ : AbsProfile A) :
    Measurable (G.tailValue i z σ) := by
  refine Measurable.liminf (f := fun n ω => Cesaro.avg (fun k => z * G.payoff i σ ω k) n) ?_
  intro n
  exact (Finset.measurable_fun_sum _ fun k _ =>
    measurable_const.mul (G.payoff_measurable i σ k)).div_const _

theorem tail_integrable (i : I) {z : ℝ} (hz : |z| = 1) (σ : AbsProfile A) :
    Integrable (G.tailValue i z σ) (Draws.probability A) :=
  Integrable.of_bound (G.tail_measurable i z σ).aestronglyMeasurable G.budget
    (Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (G.tail_bound i hz σ ω))

theorem lower_eq_tailExpect (i : I) (σ : AbsProfile A) :
    G.lower i σ = G.tailExpect i 1 σ := by
  unfold lower tailExpect tailValue average Cesaro.avg
  simp only [one_mul]

theorem neg_tailExpect (i : I) (σ : AbsProfile A) :
    G.tailExpect i (-1) σ = -G.upper i σ := by
  have heq (ω : Draws.Ω A) :
      G.tailValue i (-1) σ ω = -limsup (G.average i σ ω) atTop := by
    have havg : G.average i σ ω = Cesaro.avg (G.payoff i σ ω) := rfl
    rw [havg]
    simpa only [tailValue, neg_one_mul] using Cesaro.neg_upper (G.payoff_bound i σ ω)
  unfold tailExpect upper
  simp only [heq, integral_neg]

/-- One-step supermartingale inequality for expected signed `liminf` on `Draws.Ω A`. -/
theorem tailExpect_step (i : I) {z : ℝ} (hz : |z| = 1) (σ : AbsProfile A) :
    (∑ a : Action A, (∏ j : I, (σ j []).pmf (a j)) *
      ((1 - G.p a) * G.tailExpect i z (absAfter σ a) + G.p a * (z * G.r a i))) ≤
      G.tailExpect i z σ := by
  let f : Action A → Draws.AbsState A → Draws.Ω A → ℝ := fun a t ω =>
    match t with
    | none => G.tailValue i z (absAfter σ a) ω
    | some _ => z * G.r a i
  have hm : ∀ a t, Measurable (f a t) := by
    rintro a (_ | _)
    · exact G.tail_measurable i z _
    · exact measurable_const
  have hb : ∀ a t ω, |f a t ω| ≤ G.budget := by
    rintro a (_ | _) ω
    · exact G.tail_bound i hz _ ω
    · rw [abs_mul, hz, one_mul]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (G.budget_bound a i)
  have hdraw := G.draw_integral σ f hm hb
  have hsum : (∫ ω, f (G.draw σ ω).1 (G.draw σ ω).2 (Draws.shift ω) ∂Draws.probability A) =
      ∑ a : Action A, (∏ j : I, (σ j []).pmf (a j)) *
        ((1 - G.p a) * G.tailExpect i z (absAfter σ a) + G.p a * (z * G.r a i)) := by
    refine hdraw.trans (Finset.sum_congr rfl fun a _ => ?_)
    simp only [f, tailExpect, integral_const, probReal_univ, one_smul]
  rw [← hsum]
  unfold tailExpect
  refine integral_mono
    (Integrable.of_bound (G.draw_measurable σ f hm).aestronglyMeasurable G.budget
      (Eventually.of_forall fun ω =>
        (Real.norm_eq_abs _).trans_le (hb (G.draw σ ω).1 (G.draw σ ω).2 (Draws.shift ω))))
    (G.tail_integrable i hz σ) fun ω => ?_
  have hdrop := Cesaro.drop (G.signed_payoff_bound i hz σ ω)
  refine le_trans ?_ hdrop
  obtain ht | ⟨d, ht⟩ : (G.draw σ ω).2 = none ∨ ∃ d, (G.draw σ ω).2 = some d := by
    cases (G.draw σ ω).2 with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d, rfl⟩
  · have hfn : (fun t => z * G.payoff i σ ω (t + 1)) =
        fun t => z * G.payoff i (absAfter σ (G.draw σ ω).1) (Draws.shift ω) t := by
      funext t
      rw [payoff, ht]
    rw [ht]
    dsimp only [f, tailValue]
    rw [hfn]
  · have hfn : (fun t => z * G.payoff i σ ω (t + 1)) =
        fun _ => z * G.r (G.draw σ ω).1 i := by
      funext t
      rw [payoff, ht]
    rw [ht]
    dsimp only [f]
    rw [hfn]
    have hconst : Tendsto (Cesaro.avg (fun _ : ℕ => z * G.r (G.draw σ ω).1 i)) atTop
        (𝓝 (z * G.r (G.draw σ ω).1 i)) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn =>
        (Cesaro.avg_constant _ hn).symm)
    exact hconst.liminf_eq.ge

/-! ### Public Play Pushforward (`record`, `distribution`, `law`, `unique_law`) -/

/-- Realized infinite public play `Play A` extracted from random-table stream `ω`. -/
noncomputable def record : AbsProfile A → Draws.Ω A → Play A
  | ρ, ω, 0 => ⟨(G.draw ρ ω).1, (G.draw ρ ω).2.isSome⟩
  | ρ, ω, k + 1 =>
    match (G.draw ρ ω).2 with
    | none => record (absAfter ρ (G.draw ρ ω).1) (Draws.shift ω) k
    | some _ => ⟨(G.draw ρ ω).1, true⟩

/-- Prepend date-`0` outcome `(a, t)` to continuation play `y`. -/
def startPlay (a : Action A) (t : Draws.AbsState A) (y : Play A) : Play A
  | 0 => ⟨a, t.isSome⟩
  | k + 1 =>
    match t with
    | none => y k
    | some _ => ⟨a, true⟩

theorem record_start (ρ : AbsProfile A) (ω : Draws.Ω A) :
    G.record ρ ω = startPlay (G.draw ρ ω).1 (G.draw ρ ω).2
      (G.record (absAfter ρ (G.draw ρ ω).1) (Draws.shift ω)) := by
  funext k
  cases k <;> rw [record] <;> cases (G.draw ρ ω).2 <;> rfl

theorem startPlay_measurable (a : Action A) (t : Draws.AbsState A) :
    Measurable (startPlay a t) := by
  refine measurable_pi_iff.mpr ?_
  rintro (_ | n)
  · exact measurable_const
  · cases t with
    | none => exact measurable_pi_apply n
    | some _ => exact measurable_const

theorem record_measurable (ρ : AbsProfile A) :
    Measurable (G.record ρ) := by
  refine measurable_pi_iff.mpr fun n => ?_
  have hread (σ : AbsProfile A)
      (f : Action A → Draws.AbsState A → Draws.Ω A → Record A)
      (hm : ∀ a t, Measurable (f a t)) :
      Measurable fun ω => f (G.draw σ ω).1 (G.draw σ ω).2 (Draws.shift ω) := by
    let k : Draws.Key A := G.stepDist σ
    let g := fun p : Ticket (Action A × Draws.AbsState A) × Draws.Ω A =>
      f p.1.val.1 p.1.val.2 p.2
    have hg : Measurable g := measurable_from_prod_countable_right fun p => hm p.val.1 p.val.2
    exact hg.comp (((measurable_pi_apply k).comp (measurable_pi_apply 0)).prodMk
      Draws.shift_measurable)
  induction n generalizing ρ with
  | zero =>
    simp only [record]
    exact hread ρ (fun a t _ => ⟨a, t.isSome⟩) (fun _ _ => measurable_const)
  | succ n ih =>
    let f := fun (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) =>
      match t with
      | none => G.record (absAfter ρ a) ω n
      | some _ => (⟨a, true⟩ : Record A)
    have hm : ∀ a t, Measurable (f a t) := by
      rintro a (_ | _)
      · exact ih _
      · exact measurable_const
    simp only [record]
    exact hread ρ f hm

theorem payoff_record (i : I) (ρ : AbsProfile A) (ω : Draws.Ω A) (n : ℕ) :
    playPayoff G.g G.r i (G.record ρ ω) n = G.payoff i ρ ω n := by
  induction n generalizing ρ ω with
  | zero => rw [playPayoff, record, payoff]
  | succ n ih =>
    rw [playPayoff, payoff, record_start]
    cases h : (G.draw ρ ω).2 with
    | none =>
      change playPayoff G.g G.r i
        (G.record (absAfter ρ (G.draw ρ ω).1) (Draws.shift ω)) n = _
      exact ih _ _
    | some _ => rfl

theorem average_record (i : I) (ρ : AbsProfile A) (ω : Draws.Ω A) :
    playAverage G.g G.r i (G.record ρ ω) = G.average i ρ ω := by
  funext n
  simp only [playAverage, average, payoff_record]

/-- Pushforward public path measure on `Play A` induced by chronological profile `σ : Plan A`. -/
noncomputable def distribution (σ : Plan A) : Measure (Play A) :=
  (Draws.probability A).map (G.record (internal σ))

instance instIsProbDistribution (σ : Plan A) :
    IsProbabilityMeasure (G.distribution σ) :=
  (Measure.isProbabilityMeasure_map_iff (G.record_measurable _).aemeasurable).mpr inferInstance

private noncomputable def hitCylinder (x : Play A) (n : ℕ) : Play A → ℝ :=
  (cylinder x n).indicator 1

private theorem hitCylinder_measurable (x : Play A) (n : ℕ) :
    Measurable (hitCylinder x n) :=
  measurable_const.indicator (measurable_cylinder x n)

private theorem hitCylinder_bound (x : Play A) (n : ℕ) (y : Play A) :
    |hitCylinder x n y| ≤ 1 := by
  classical
  by_cases hy : y ∈ cylinder x n <;> simp [hitCylinder, Set.indicator, hy]

private theorem hitCylinder_continue (x y : Play A) (n : ℕ) (a : Action A) :
    hitCylinder x (n + 1) (startPlay a none y) =
      by classical exact
        if (⟨a, false⟩ : Record A) = x 0 then hitCylinder (tailPlay x) n y else 0 := by
  classical
  simp only [hitCylinder, Set.indicator, mem_cylinder_succ, Pi.one_apply]
  change (if (⟨a, false⟩ : Record A) = x 0 ∧ y ∈ cylinder (tailPlay x) n
    then (1 : ℝ) else 0) = _
  split_ifs <;> simp_all

private theorem hitCylinder_stop (x y : Play A) (n : ℕ) (a : Action A) :
    hitCylinder x (n + 1) (startPlay a (some a) y) =
      by classical exact
        if (⟨a, true⟩ : Record A) = x 0 then
          (if ∀ k < n, x (k + 1) = x 0 then 1 else 0)
        else 0 := by
  classical
  simp only [hitCylinder, Set.indicator, mem_cylinder_succ, Pi.one_apply]
  have h₀ : startPlay a (some a) y 0 = (⟨a, true⟩ : Record A) := rfl
  have ht : tailPlay (startPlay a (some a) y) ∈ cylinder (tailPlay x) n ↔
      ∀ k < n, (⟨a, true⟩ : Record A) = x (k + 1) := Iff.rfl
  by_cases h : (⟨a, true⟩ : Record A) = x 0
  · simp only [h₀, ht, h, true_and, ↓reduceIte]
    simp [eq_comm]
  · simp [h₀, h]

private theorem integral_hitCylinder (σ : Plan A) (x : Play A) (n : ℕ) :
    (∫ ω, hitCylinder x n (G.record (internal σ) ω) ∂Draws.probability A) =
      weight G.p σ x n := by
  classical
  induction n generalizing σ x with
  | zero =>
    have h : cylinder x 0 = Set.univ := by ext y; simp [cylinder]
    simp [hitCylinder, h, weight]
  | succ n ih =>
    let f := fun (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) =>
      hitCylinder x (n + 1) (startPlay a t (G.record (absAfter (internal σ) a) ω))
    have hm (a : Action A) (t : Draws.AbsState A) : Measurable (f a t) :=
      (hitCylinder_measurable _ _).comp
        ((startPlay_measurable _ _).comp (G.record_measurable _))
    have hb (a : Action A) (t : Draws.AbsState A) (ω : Draws.Ω A) : |f a t ω| ≤ 1 :=
      hitCylinder_bound _ _ _
    have heq (ω : Draws.Ω A) :
        hitCylinder x (n + 1) (G.record (internal σ) ω) =
          f (G.draw (internal σ) ω).1 (G.draw (internal σ) ω).2 (Draws.shift ω) := by
      rw [G.record_start]
    simp_rw [heq]
    refine (G.draw_integral (internal σ) f hm hb).trans ?_
    rw [Finset.sum_eq_single (x 0).action]
    · rw [weight]
      have hprod : (∏ j : I, (internal σ j []).pmf ((x 0).action j)) =
          ∏ j : I, (σ j []).pmf ((x 0).action j) := rfl
      rw [hprod]
      cases hx : x 0 with
      | mk b v =>
        cases v <;>
          simp only [f, hitCylinder_continue, hitCylinder_stop, hx, Record.mk.injEq,
            ← internal_after, Bool.false_eq_true, Bool.true_eq_false, true_and, ↓reduceIte,
            integral_zero, integral_const, probReal_univ, one_smul, ih, mul_zero,
            add_zero, zero_add]
    · intro b _ hb_ne
      have hne (z : Bool) : (⟨b, z⟩ : Record A) ≠ x 0 :=
        fun e => hb_ne (congrArg Record.action e)
      simp [f, hitCylinder_continue, hitCylinder_stop, hne]
    · simp

/-- `G.distribution σ` satisfies `Law G.p σ`. -/
theorem law (σ : Plan A) : Law G.p σ (G.distribution σ) := by
  refine ⟨inferInstance, fun x n => ?_⟩
  rw [← integral_indicator_one (measurable_cylinder x n)]
  change (∫ y, hitCylinder x n y ∂(Draws.probability A).map (G.record (internal σ))) = _
  rw [integral_map (G.record_measurable _).aemeasurable
    (hitCylinder_measurable _ _).aestronglyMeasurable]
  exact G.integral_hitCylinder σ x n

/-- **Existence and Uniqueness of the Public Path Law (`unique_law`):**
For every public behavioral profile `σ : Plan A`, there exists a unique probability measure
`μ : Measure (Play A)` satisfying `Law G.p σ μ`. -/
theorem unique_law [∀ i, Nonempty (A i)] (σ : Plan A) :
    ∃! μ : Measure (Play A), Law G.p σ μ :=
  ⟨G.distribution σ, G.law σ, fun _ h => h.unique (G.law σ)⟩

/-- Any measure `μ` satisfying `Law G.p σ μ` integrates `playAverage`, `liminf playAverage`,
and `limsup playAverage` identically to `G.expected`, `G.lower`, and `G.upper`. -/
theorem law_integrals [∀ i, Nonempty (A i)] {σ : Plan A} {μ : Measure (Play A)}
    (h : Law G.p σ μ) (i : I) (T : ℕ) :
    ((∫ x, playAverage G.g G.r i x T ∂μ) = G.expected i (internal σ) T) ∧
    ((∫ x, liminf (playAverage G.g G.r i x) atTop ∂μ) = G.lower i (internal σ)) ∧
    ((∫ x, limsup (playAverage G.g G.r i x) atTop ∂μ) = G.upper i (internal σ)) := by
  rw [h.unique (G.law σ)]
  unfold distribution
  have hm := (G.record_measurable (internal σ)).aemeasurable (μ := Draws.probability A)
  have m := playAverage_measurable G.g G.r i
  rw [integral_map hm (m T).aestronglyMeasurable,
    integral_map hm (Measurable.liminf m).aestronglyMeasurable,
    integral_map hm (Measurable.limsup m).aestronglyMeasurable]
  simp only [G.average_record]
  exact ⟨rfl, rfl, rfl⟩

/-- Transfer `G.Attains w ε ρ` on `Draws.Ω A` to public-history `Achieves G.g G.p G.r w ε`. -/
theorem transfer_attains [∀ i, Nonempty (A i)] {w : I → ℝ} {ε : ℝ} {ρ : AbsProfile A}
    (h : G.Attains w ε ρ) :
    Achieves G.g G.p G.r w ε (readPlan ρ) := by
  classical
  obtain ⟨T₀, hT₀, hworks⟩ := h
  refine ⟨T₀, hT₀, fun i τ T hT μ ν hμ hν => ?_⟩
  obtain ⟨c, l, _⟩ := G.law_integrals hμ i T
  obtain ⟨d, _, u⟩ := G.law_integrals hν i T
  rw [c, d, l, u, internal_update, internal_read]
  exact hworks i (encode i τ) T hT

end FixedGame

end AbsGame

/-- Every integral appearing in `PathwiseUniform` and `TwoForms` is Bochner-integrable for every
profile `σ : Plan A` and every consistent path law `Law p σ μ`. -/
theorem playAverage_integrable {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (g : Action A → I → ℝ) (p : Action A → ℝ) (r : Action A → I → ℝ)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) {σ : Plan A} {μ : Measure (Play A)}
    (h : Law p σ μ) (i : I) :
    (∀ T : ℕ, Integrable (fun x => playAverage g r i x T) μ) ∧
    Integrable (fun x => liminf (playAverage g r i x) atTop) μ ∧
    Integrable (fun x => limsup (playAverage g r i x) atTop) μ := by
  let G : AbsGame A := ⟨g, p, r, hp⟩
  rw [h.unique (G.law σ)]
  unfold AbsGame.distribution
  have hm := (G.record_measurable (internal σ)).aemeasurable (μ := Draws.probability A)
  have m := playAverage_measurable G.g G.r i
  obtain ⟨hfin, hlo, hhi⟩ := G.integrable_all i (internal σ)
  refine ⟨fun T => ?_, ?_, ?_⟩
  · apply (integrable_map_measure (m T).aestronglyMeasurable hm).mpr
    simpa only [Function.comp_def, G.average_record] using hfin T
  · apply (integrable_map_measure (Measurable.liminf m).aestronglyMeasurable hm).mpr
    simpa only [Function.comp_def, G.average_record] using hlo
  · apply (integrable_map_measure (Measurable.limsup m).aestronglyMeasurable hm).mpr
    simpa only [Function.comp_def, G.average_record] using hhi

end Uniform.Phase7
