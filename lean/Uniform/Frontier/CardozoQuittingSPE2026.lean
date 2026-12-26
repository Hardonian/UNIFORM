/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.Cardozo.AbsorbingModel

/-!
# Subgame Perfect Equilibria in Finite Quitting Games — Frontier Statement Stub

Isolated, statement-only (`Prop`) frontier specification for Marcos Cardozo's
companion paper *Subgame Perfect Equilibria in Finite Quitting Games* (`arXiv:2612.27767v1`,
Dec 2026), aligned with UNIFORM's `Uniform.MathEconLib991` UG1--UG4 `QuittingGame` and `Game`
interface:

1. `CardozoQuittingSPEAtMostFourStmt`: every finite undiscounted quitting game with at most four
   players (`Fintype.card I ≤ 4`) admits a periodic subgame-perfect `ε`-equilibrium in independent
   behavioral strategies for every `ε > 0`.
2. `CardozoQuittingSPEFivePlayerCounterexampleStmt`: sharpness at four players — there exists a
   five-player quitting game (`Fin 5`) admitting a pure stationary Nash equilibrium from the
   initial history while admitting no undiscounted subgame-perfect `ε₀`-equilibrium (even
   non-periodic) at some `ε₀ > 0`.
3. `CardozoQuittingSPESoloQuitPreferenceStmt`: for any finite player set `I`, if every player
   weakly prefers quitting alone to perpetual continuation, then a periodic subgame-perfect
   `ε`-equilibrium exists for every `ε > 0`.

The root library `Uniform.lean` does not import this file.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991

namespace Uniform.Frontier.CardozoQuittingSPE2026

/-- Expected stage-payoff stream starting from arbitrary public history `h` and state `s`. -/
def subgameStream {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (h : History A) (s : S) (σ : Profile A) (i : I) (t : ℕ) : ℝ :=
  G.stage σ i t h s

/-- Behavioral strategy profile `σ` is periodic with period `p > 0` if its action distributions
depend on history length solely modulo `p`. -/
def IsPeriodicProfile {I S : Type} {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (p : ℕ) (σ : Profile A) : Prop :=
  0 < p ∧ ∀ (i : I) (h₁ h₂ : History A) (s : S),
    h₁.length % p = h₂.length % p → σ i h₁ s = σ i h₂ s

/-- Subgame-level `ε`-delivery under evaluation functional `E` across all public histories `h`
and states `s`. -/
def SubgameDelivers {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (E : (ℕ → ℝ) → ℝ) (v : History A → S → I → ℝ) (ε : ℝ) (σ : Profile A) : Prop :=
  ∀ (h : History A) (s : S) (i : I),
    |E (subgameStream G h s σ i) - v h s i| ≤ ε ∧
    ∀ τ : Profile A, (∀ j, j ≠ i → τ j = σ j) →
      E (subgameStream G h s τ i) ≤ E (subgameStream G h s σ i) + ε

/-- Equivalence of `SubgameDelivers` with single-player `Function.update σ i ρ` deviations. -/
theorem subgameDelivers_iff_update {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (E : (ℕ → ℝ) → ℝ) (v : History A → S → I → ℝ) (ε : ℝ) (σ : Profile A) :
    SubgameDelivers G E v ε σ ↔
      ∀ (h : History A) (s : S) (i : I),
        |E (subgameStream G h s σ i) - v h s i| ≤ ε ∧
        ∀ ρ : Strategy A i,
          E (subgameStream G h s (Function.update σ i ρ) i) ≤
            E (subgameStream G h s σ i) + ε := by
  constructor
  · intro hSub h s i
    refine ⟨(hSub h s i).1, fun ρ => (hSub h s i).2 (Function.update σ i ρ) ?_⟩
    exact (deviation_iff σ (Function.update σ i ρ) i).mpr ⟨ρ, rfl⟩
  · intro hUpd h s i
    refine ⟨(hUpd h s i).1, fun τ hdev => ?_⟩
    obtain ⟨ρ, rfl⟩ := (deviation_iff σ τ i).mp hdev
    exact (hUpd h s i).2 ρ

/-- Undiscounted subgame-perfect `ε`-equilibrium profile `σ` (uniform across all sufficiently
long horizons `n ≥ N` and sufficiently small first-stage discount weights `0 < l ≤ l₀`). -/
def IsUndiscountedSubgamePerfectEpsEq {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (G : Game A) (ε : ℝ) (σ : Profile A) : Prop :=
  ∃ (v : History A → S → I → ℝ) (N : ℕ) (l₀ : ℝ),
    0 < N ∧ 0 < l₀ ∧ l₀ < 1 ∧
    (∀ n ≥ N, SubgameDelivers G (fun x => average x n) v ε σ) ∧
    (∀ l : ℝ, 0 < l → l ≤ l₀ → SubgameDelivers G (fun x => discounted x l) v ε σ)

/-- Pure initial-history Nash equilibrium predicate for `Q : QuittingGame I` (used to state the
five-player sharpness counterexample of `arXiv:2612.27767v1`). -/
def HasPureInitialEquilibrium {I : Type} [Fintype I] [DecidableEq I]
    (Q : QuittingGame I) : Prop :=
  ∃ (a : I → Bool) (v : QuittingState I → I → ℝ),
    let σ : Profile (@quittingAction I) := fun i _ s =>
      match s with
      | none => (FinDist.pure (a i) : FinDist Bool)
      | some _ => (FinDist.pure () : FinDist Unit)
    (∀ n ≥ 1, Q.toStochasticGame.Delivers (fun x => average x n) v 0 σ) ∧
    (∀ l : ℝ, 0 < l → l < 1 → Q.toStochasticGame.Delivers (fun x => discounted x l) v 0 σ)

/-- **Statement 1 (`arXiv:2612.27767v1`, Main Existence Theorem for `|I| ≤ 4`):**
Every finite quitting game with at most four players admits a periodic undiscounted
subgame-perfect `ε`-equilibrium in independent behavioral strategies for every `ε > 0`. -/
def CardozoQuittingSPEAtMostFourStmt (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  Fintype.card I ≤ 4 →
    ∀ (Q : QuittingGame I) (ε : ℝ), 0 < ε →
      ∃ (p : ℕ) (σ : Profile (@quittingAction I)),
        IsPeriodicProfile p σ ∧
        IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ

/-- **Statement 2 (`arXiv:2612.27767v1`, Five-Player Sharpness Counterexample):**
There exists a five-player quitting game possessing a pure initial-history equilibrium that has
no undiscounted subgame-perfect `ε₀`-equilibrium (periodic or non-periodic) for some `ε₀ > 0`. -/
def CardozoQuittingSPEFivePlayerCounterexampleStmt : Prop :=
  ∃ (Q : QuittingGame (Fin 5)) (ε₀ : ℝ),
    0 < ε₀ ∧
    HasPureInitialEquilibrium Q ∧
    ¬ ∃ σ : Profile (@quittingAction (Fin 5)),
        IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε₀ σ

/-- **Statement 3 (`arXiv:2612.27767v1`, Solo-Quitting Preference Sufficient Condition):**
For any finite player set `I`, if every player weakly prefers unilateral solo quitting to
perpetual continuation, then `Q` admits a periodic undiscounted subgame-perfect `ε`-equilibrium
for every `ε > 0`. -/
def CardozoQuittingSPESoloQuitPreferenceStmt (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  ∀ (Q : QuittingGame I),
    (∀ i : I, Q.continuation i ≤ Q.payoff (fun j => decide (j = i)) i) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (p : ℕ) (σ : Profile (@quittingAction I)),
        IsPeriodicProfile p σ ∧
        IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ

end Uniform.Frontier.CardozoQuittingSPE2026
