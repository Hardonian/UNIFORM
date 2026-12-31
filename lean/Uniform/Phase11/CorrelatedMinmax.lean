/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Phase10.SolanVieille2002CE
public import Uniform.Phase11.MertensNeymanProof

/-!
# Phase 11 (Track B.1): General `n`-Player Correlated Minmax & Universal Subclasses

Applies the closed general-graph Mertens--Neyman (1981) theorem (`mertensNeyman1981`) to
general finite multiplayer stochastic games on `Uniform.MathEconLib991.Game`:

1. **All Finite Two-Player Zero-Sum Games (`exists_uniformCorrelatedEquilibrium_zeroSum`)**:
   Every finite two-player zero-sum stochastic game on an arbitrary graph admits a uniform
   correlated equilibrium payoff `(v, -v)` in `SolanVieille2002CE`.
2. **All Finite One-Player MDPs (`exists_uniformEquilibrium_onePlayer`,
   `exists_uniformCorrelatedEquilibrium_onePlayer`)**:
   Every finite stochastic game with at most one player (`Fintype.card I ≤ 1`) on an arbitrary
   state graph admits both a uniform equilibrium payoff and a uniform correlated equilibrium
   payoff, obtained by embedding into a two-player zero-sum game with a dummy opponent.
3. **General Finite `n`-Player Correlated Minmax (`coalitionGame`, `exists_correlatedMinmax`)**:
   For every finite `n`-player stochastic game `G` on an arbitrary state graph and every
   player `i : I`, collapsing the opponent coalition `I \ {i}` into a single correlated
   super-player yields a finite two-player zero-sum stochastic game `coalitionGame G i`.
   Applying `mertensNeyman1981` proves existence and uniqueness of the correlated minmax
   vector `vMinmax : S → I → ℝ` with uniform Cesàro and discounted guarantees on both sides
   (Solan--Vieille 2002, Section 2 foundation for correlated punishment).
-/

@[expose] public noncomputable section

open Finset
open Uniform.MathEconLib991
open Uniform.Phase10.MertensNeyman1981
open Uniform.Phase10.SolanVieille2002CE
open Uniform.Phase11.MatrixMinmax
open Uniform.Phase11.MertensNeymanProof

namespace Uniform.Phase11.CorrelatedMinmax

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## Section 1: Universal Two-Player Zero-Sum Correlated Equilibrium -/

/-- **Universal Two-Player Zero-Sum Uniform Correlated Equilibrium:**
Every finite two-player zero-sum stochastic game on an arbitrary state graph possesses a
uniform correlated equilibrium payoff `(v, -v)`. -/
theorem exists_uniformCorrelatedEquilibrium_zeroSum
    {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game (I := Fin 2) (S := S) A) (hZ : IsZeroSum G) :
    ∃ v : S → Fin 2 → ℝ, IsUniformCorrelatedEquilibriumPayoff G v := by
  obtain ⟨v, hv⟩ := exists_uniformEquilibrium_zeroSum G hZ
  exact ⟨zeroSumPayoffVec v,
    isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff G hv⟩

/-! ## Section 2: Universal One-Player (MDP) Uniform & Correlated Equilibrium -/

section OnePlayer

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Action family for the two-player zero-sum embedding of a single-player game at `i₀ : I`:
player `0` uses `A s i₀` and dummy player `1` uses `Unit`. -/
abbrev onePlayerAct (A : S → I → Type) (i₀ : I) (s : S) : Fin 2 → Type
  | ⟨0, _⟩ => A s i₀
  | ⟨1, _⟩ => Unit

instance onePlayerAct_fintype (i₀ : I) (s : S) : ∀ j : Fin 2, Fintype (onePlayerAct A i₀ s j)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (A s i₀))
  | ⟨1, _⟩ => inferInstanceAs (Fintype Unit)

instance onePlayerAct_nonempty (i₀ : I) (s : S) : ∀ j : Fin 2, Nonempty (onePlayerAct A i₀ s j)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty (A s i₀))
  | ⟨1, _⟩ => inferInstanceAs (Nonempty Unit)

/-- Lift a single action `a₀ : A s i₀` to a full `JointAction A s` when `I` has card `≤ 1`. -/
def onePlayerJointOf (hSub : ∀ i j : I, i = j) (i₀ : I) {s : S} (a₀ : A s i₀) :
    JointAction A s :=
  fun j => (hSub i₀ j) ▸ a₀

/-- Embed a single-player stochastic game `(G, i₀)` into a two-player zero-sum game with
a dummy opponent `Unit`. -/
def onePlayerToZeroSum (hSub : ∀ i j : I, i = j) (i₀ : I) (G : Game A) :
    Game (I := Fin 2) (S := S) (onePlayerAct A i₀) where
  transition s a := G.transition s (onePlayerJointOf hSub i₀ (a 0))
  stageGame s :=
    ⟨fun j a =>
      if j = 0 then (G.stageGame s).payoff i₀ (onePlayerJointOf hSub i₀ (a 0))
      else -(G.stageGame s).payoff i₀ (onePlayerJointOf hSub i₀ (a 0))⟩

lemma onePlayerToZeroSum_isZeroSum (hSub : ∀ i j : I, i = j) (i₀ : I) (G : Game A) :
    IsZeroSum (onePlayerToZeroSum hSub i₀ G) := by
  intro s a
  simp [onePlayerToZeroSum]

/-- Map a history of `A` to a history of `onePlayerAct A i₀`. -/
def toOnePlayerHist (i₀ : I) (h : History A) : History (onePlayerAct A i₀) :=
  h.map fun x => ⟨x.1, twoAct (A := onePlayerAct A i₀) (x.2 i₀) ()⟩

/-- Map a history of `onePlayerAct A i₀` back to a history of `A`. -/
def fromOnePlayerHist (hSub : ∀ i j : I, i = j) (i₀ : I)
    (h : History (onePlayerAct A i₀)) : History A :=
  h.map fun x => ⟨x.1, onePlayerJointOf hSub i₀ (x.2 0)⟩

lemma fromOnePlayerHist_toOnePlayerHist (hSub : ∀ i j : I, i = j) (i₀ : I) (h : History A) :
    fromOnePlayerHist hSub i₀ (toOnePlayerHist i₀ h) = h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s, a⟩
    simp only [toOnePlayerHist, fromOnePlayerHist, List.map_cons]
    refine congrArg₂ List.cons (Sigma.ext rfl (heq_of_eq ?_)) ih
    funext j
    have hj : i₀ = j := hSub i₀ j
    subst hj
    rfl

lemma toOnePlayerHist_fromOnePlayerHist (hSub : ∀ i j : I, i = j) (i₀ : I)
    (h : History (onePlayerAct A i₀)) :
    toOnePlayerHist i₀ (fromOnePlayerHist hSub i₀ h) = h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s, a⟩
    simp only [toOnePlayerHist, fromOnePlayerHist, List.map_cons]
    refine congrArg₂ List.cons (Sigma.ext rfl (heq_of_eq ?_)) ih
    funext j
    fin_cases j
    · rfl
    · exact Subsingleton.elim () (a 1)

/-- Transport a Player `0` strategy of `onePlayerToZeroSum` to a profile on `G`. -/
def profileOfOnePlayer0 (hSub : ∀ i j : I, i = j) (i₀ : I)
    (σ₀ : Strategy (onePlayerAct A i₀) 0) : Profile A :=
  fun j h s => (hSub i₀ j) ▸ σ₀ (toOnePlayerHist i₀ h) s

/-- Dummy strategy for Player `1` (`Unit`) in `onePlayerToZeroSum`. -/
def dummyStrat1 (i₀ : I) : Strategy (onePlayerAct A i₀) 1 :=
  fun _ _ => FinDist.pure ()

/-- Transport a strategy of player `i₀` in `G` to Player `0` of `onePlayerToZeroSum`. -/
def strat0OfOnePlayer (hSub : ∀ i j : I, i = j) (i₀ : I) (τ : Strategy A i₀) :
    Strategy (onePlayerAct A i₀) 0 :=
  fun h s => τ (fromOnePlayerHist hSub i₀ h) s

lemma expect_jointLaw_onePlayer (hSub : ∀ i j : I, i = j) (i₀ : I)
    (σ : Profile A) (h : History A) (s : S) (f : JointAction A s → ℝ) :
    (jointLaw σ h s).expect f =
      (σ i₀ h s).expect (fun a₀ => f (onePlayerJointOf hSub i₀ a₀)) := by
  let e : A s i₀ ≃ JointAction A s :=
    { toFun := onePlayerJointOf hSub i₀
      invFun := fun a => a i₀
      left_inv := fun a₀ => rfl
      right_inv := fun a => by
        funext j
        have hj : i₀ = j := hSub i₀ j
        subst hj
        rfl }
  unfold jointLaw FinDist.expect FinDist.productD
  dsimp only
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  congr 1
  rw [Finset.prod_eq_single i₀]
  · rfl
  · intro j _ hji
    exact absurd (hSub i₀ j).symm hji
  · intro hnot
    exact absurd (Finset.mem_univ i₀) hnot

lemma stage_onePlayer_eq (hSub : ∀ i j : I, i = j) (i₀ : I) (G : Game A)
    (σ : Profile A) :
    ∀ (t : ℕ) (h : History A) (s : S),
      G.stage σ i₀ t h s =
        (onePlayerToZeroSum hSub i₀ G).stage
          (twoPlayerProfile (strat0OfOnePlayer hSub i₀ (σ i₀)) (dummyStrat1 i₀))
          0 t (toOnePlayerHist i₀ h) s
  | 0, h, s => by
    unfold Game.stage
    rw [expect_jointLaw_onePlayer hSub i₀, expect_jointLaw_twoPlayer]
    simp only [dummyStrat1, FinDist.expect_pure, strat0OfOnePlayer,
      fromOnePlayerHist_toOnePlayerHist, onePlayerToZeroSum, ↓reduceIte, twoAct_zero]
  | t + 1, h, s => by
    unfold Game.stage
    rw [expect_jointLaw_onePlayer hSub i₀, expect_jointLaw_twoPlayer]
    simp only [dummyStrat1, FinDist.expect_pure, strat0OfOnePlayer,
      fromOnePlayerHist_toOnePlayerHist, onePlayerToZeroSum, twoAct_zero]
    refine FinDist.expect_congr _ fun a₀ => FinDist.expect_congr _ fun s' => ?_
    have hcons : toOnePlayerHist i₀ (⟨s, onePlayerJointOf hSub i₀ a₀⟩ :: h) =
        ⟨s, twoAct (A := onePlayerAct A i₀) a₀ ()⟩ :: toOnePlayerHist i₀ h := by
      simp only [toOnePlayerHist, List.map_cons]
      refine congrArg (· :: toOnePlayerHist i₀ h) (Sigma.ext rfl (heq_of_eq ?_))
      funext j
      fin_cases j
      · rfl
      · rfl
    rw [← hcons]
    exact stage_onePlayer_eq hSub i₀ G σ t (⟨s, onePlayerJointOf hSub i₀ a₀⟩ :: h) s'

/-- **Universal One-Player (MDP) Uniform Equilibrium Theorem (Arbitrary Finite Graphs):**
Every finite stochastic game with at most one player (`Fintype.card I ≤ 1`) on an arbitrary
state graph possesses a uniform equilibrium payoff `v : S → I → ℝ`. -/
theorem exists_uniformEquilibrium_onePlayer (G : Game A) (hcard : Fintype.card I ≤ 1) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v := by
  by_cases hIne : Nonempty I
  · obtain ⟨i₀⟩ := hIne
    have hSub : ∀ i j : I, i = j := fun i j =>
      (Fintype.card_le_one_iff.mp hcard) i j
    let G₂ := onePlayerToZeroSum hSub i₀ G
    obtain ⟨v₀, hv₀⟩ := mertensNeyman1981 G₂ (onePlayerToZeroSum_isZeroSum hSub i₀ G)
    let v : S → I → ℝ := fun s _ => v₀ s
    refine ⟨v, (Game.hasUniformPayoffs_iff_joint G v).mp fun ε hε => ?_⟩
    obtain ⟨σ₀, σ₁, N, -, hN, -, -, havg, -⟩ := hv₀ (ε / 2) (half_pos hε)
    -- Any strategy of player `1` in `G₂` equals `dummyStrat1 i₀` since `Unit` is a subsingleton!
    have hσ₁_eq : σ₁ = dummyStrat1 i₀ := by
      funext h s
      ext u
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      have h1 : (σ₁ h s).pmf () = 1 := by
        have hsum := (σ₁ h s).sum_one
        simpa using hsum
      simp [dummyStrat1, FinDist.pure, h1]
    rw [hσ₁_eq] at havg
    let σ : Profile A := profileOfOnePlayer0 hSub i₀ σ₀
    refine ⟨σ, N, hN, fun n hn => ?_⟩
    rw [Game.delivers_iff]
    intro s j
    have hj : i₀ = j := hSub i₀ j
    subst hj
    have hstream_base : G.stream s σ i₀ =
        G₂.stream s (twoPlayerProfile σ₀ (dummyStrat1 i₀)) 0 := by
      funext t
      have hst := stage_onePlayer_eq hSub i₀ G σ t [] s
      have hstrat : strat0OfOnePlayer hSub i₀ (σ i₀) = σ₀ := by
        funext h' s'
        simp only [strat0OfOnePlayer, σ, profileOfOnePlayer0, toOnePlayerHist_fromOnePlayerHist]
      rw [hstrat] at hst
      exact hst
    have hlo : v₀ s - ε / 2 ≤ average (G.stream s σ i₀) n := by
      rw [hstream_base]
      exact (havg n hn).1 s (dummyStrat1 i₀)
    have hhi : average (G.stream s σ i₀) n ≤ v₀ s + ε / 2 := by
      rw [hstream_base]
      exact (havg n hn).2 s σ₀
    refine ⟨abs_le.mpr ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩, fun τ => ?_⟩
    have hstream_dev : G.stream s (Function.update σ i₀ τ) i₀ =
        G₂.stream s (twoPlayerProfile (strat0OfOnePlayer hSub i₀ τ) (dummyStrat1 i₀)) 0 := by
      funext t
      have hst := stage_onePlayer_eq hSub i₀ G (Function.update σ i₀ τ) t [] s
      rw [Function.update_self] at hst
      exact hst
    have hdev_hi : average (G.stream s (Function.update σ i₀ τ) i₀) n ≤ v₀ s + ε / 2 := by
      rw [hstream_dev]
      exact (havg n hn).2 s (strat0OfOnePlayer hSub i₀ τ)
    linarith
  · -- Empty player set: vacuous equilibrium!
    refine ⟨fun _ _ => 0, fun ε hε => ?_⟩
    refine ⟨fun i => (hIne ⟨i⟩).elim, 1, 1 / 2, zero_lt_one, by norm_num, by norm_num,
      fun n _ => (Game.delivers_iff _ _ _ _ _).mpr fun _ i => (hIne ⟨i⟩).elim,
      fun l _ _ => (Game.delivers_iff _ _ _ _ _).mpr fun _ i => (hIne ⟨i⟩).elim⟩

/-- **Universal One-Player (MDP) Uniform Correlated Equilibrium Theorem:**
Every finite stochastic game with at most one player (`Fintype.card I ≤ 1`) possesses a
uniform correlated equilibrium payoff. -/
theorem exists_uniformCorrelatedEquilibrium_onePlayer (G : Game A) (hcard : Fintype.card I ≤ 1) :
    ∃ v : S → I → ℝ, IsUniformCorrelatedEquilibriumPayoff G v := by
  obtain ⟨v, hv⟩ := exists_uniformEquilibrium_onePlayer G hcard
  exact ⟨v, isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff G hv⟩

end OnePlayer

/-! ## Section 3: General Finite `n`-Player Correlated Minmax (Solan--Vieille 2002, Sec. 2) -/

section CoalitionMinmax

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Correlated action profile of the opponent coalition `I \ {i}` at state `s`. -/
abbrev CoalitionAct (A : S → I → Type) (s : S) (i : I) :=
  ∀ j : {j : I // j ≠ i}, A s j.1

/-- Two-player action family for the coalition-vs-player-`i` zero-sum stochastic game:
Player `0` is player `i` (`A s i`), and Player `1` is the correlated coalition `I \ {i}`
(`CoalitionAct A s i`). -/
abbrev coalitionGameAct (A : S → I → Type) (i : I) (s : S) : Fin 2 → Type
  | ⟨0, _⟩ => A s i
  | ⟨1, _⟩ => CoalitionAct A s i

instance coalitionGameAct_fintype (i : I) (s : S) :
    ∀ k : Fin 2, Fintype (coalitionGameAct A i s k)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (A s i))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (CoalitionAct A s i))

instance coalitionGameAct_nonempty (i : I) (s : S) :
    ∀ k : Fin 2, Nonempty (coalitionGameAct A i s k)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty (A s i))
  | ⟨1, _⟩ => ⟨fun j => Classical.arbitrary (A s j.1)⟩

/-- Combine player `i`'s action `a_i` and the coalition action `a_opp` into a full
`JointAction A s`. -/
def combineCoalitionAct (i : I) {s : S} (a_i : A s i) (a_opp : CoalitionAct A s i) :
    JointAction A s :=
  fun j => if h : j = i then h ▸ a_i else a_opp ⟨j, h⟩

/-- The finite two-player zero-sum coalition game `coalitionGame G i` associated with
player `i` in an arbitrary finite `n`-player stochastic game `G`:
- Player `0` (player `i`) maximizes `G`'s payoff for `i`;
- Player `1` (the correlated coalition `I \ {i}`) minimizes `G`'s payoff for `i`. -/
def coalitionGame (G : Game A) (i : I) :
    Game (I := Fin 2) (S := S) (coalitionGameAct A i) where
  transition s a := G.transition s (combineCoalitionAct i (a 0) (a 1))
  stageGame s :=
    ⟨fun k a =>
      if k = 0 then (G.stageGame s).payoff i (combineCoalitionAct i (a 0) (a 1))
      else -(G.stageGame s).payoff i (combineCoalitionAct i (a 0) (a 1))⟩

lemma coalitionGame_isZeroSum (G : Game A) (i : I) :
    IsZeroSum (coalitionGame G i) := by
  intro s a
  simp [coalitionGame]

/-- Predicate asserting that `vMinmax : S → I → ℝ` is the correlated minmax value vector of
a general finite `n`-player stochastic game `G` (for every player `i`, `fun s => vMinmax s i`
is the Mertens--Neyman uniform value of `coalitionGame G i`). -/
def IsCorrelatedMinmax (G : Game A) (vMinmax : S → I → ℝ) : Prop :=
  ∀ i : I, HasUniformValue (coalitionGame G i) (fun s => vMinmax s i)

/-- **General Finite `n`-Player Correlated Minmax Existence & Uniqueness
(Solan--Vieille 2002, Section 2):**
Every finite `n`-player stochastic game `G` on an arbitrary state graph admits a **unique**
correlated minmax value vector `vMinmax : S → I → ℝ` such that for every player `i` and
`ε > 0`, both player `i` and the correlated punishing coalition `I \ {i}` possess single
behavioral strategies guaranteeing `vMinmax s i ∓ ε` uniformly over all long finite
horizons `n ≥ N` and all small discount weights `0 < l ≤ l₀`. -/
theorem existsUnique_correlatedMinmax (G : Game A) :
    ∃! vMinmax : S → I → ℝ, IsCorrelatedMinmax G vMinmax := by
  have hper : ∀ i : I, ∃ vi : S → ℝ, HasUniformValue (coalitionGame G i) vi := fun i =>
    mertensNeyman1981 (coalitionGame G i) (coalitionGame_isZeroSum G i)
  choose v_by_i hv_by_i using hper
  let vMinmax : S → I → ℝ := fun s i => v_by_i i s
  refine ⟨vMinmax, fun i => hv_by_i i, fun w hw => ?_⟩
  funext s i
  have heq : (fun s' => w s' i) = v_by_i i :=
    hasUniformValue_unique (hw i) (hv_by_i i)
  exact congrFun heq s

end CoalitionMinmax

end Uniform.Phase11.CorrelatedMinmax
