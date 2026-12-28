/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Uniform.MathEconLib991SolanVieille
public import Uniform.Cardozo.TwoAndThreePlayer

/-!
# Proof-Carrying Rational Equilibrium Certificate Checker

Provides a small, computable, kernel-decidable rational certificate checker for:
1. **Finite `n`-player period-2 quitting games (`QuittingTable n`)**: takes a
   rational payoff table, a candidate period-2 profile `(q0, q1)`, and a target
   regret bound `eps : ℚ`, verifies probability validity, strict cycle absorption,
   and every unilateral pure period-2 deviation regret bound, and emits a
   proof-carrying `PeriodTwoReceipt`.
2. **Finite `n`-player stationary absorbing games (`AbsorbingTable n`)**: takes
   rational live payoffs, exit probabilities, terminal payoffs, a candidate
   stationary profile `q`, and target regret `eps : ℚ`, and emits a proof-carrying
   `StationaryAbsorbingReceipt`.

All concrete checks run strictly inside the Lean 4.36.0 kernel using `decide`
and `norm_num` (zero metaprogramming bypasses, zero external trust).

## Concrete Instantiations

* **Solan--Vieille (2002/2003) 4-player witness `(x, z) = (1/4, 1/4)`**:
  - `svRawReceipt`: verified raw receipt at exact regret `128 / 6475`.
  - `svRescaledReceipt`: verified `1/4`-rescaled receipt at exact regret `32 / 6475`.
  - `svRawReceipt_delivers_discounted`: semantic bridge linking the verified
    rational receipt to `solanVieille2002.Delivers (discounted · l)` across all
    17 states and arbitrary history-dependent deviations.
* **2-player stationary absorbing witness**: `twoPlayerAbsorbingReceipt` at
  exact regret `0`.
-/

@[expose] public section

namespace Uniform.Audit.RationalCertificate

/-! ## Computable List-Based Rational Aggregators -/

/-- Exact rational sum over a list (computable, fast under kernel reduction). -/
def listSum : List ℚ → ℚ
  | [] => 0
  | x :: xs => x + listSum xs

/-- Exact rational product over a list (computable, fast under kernel reduction). -/
def listProd : List ℚ → ℚ
  | [] => 1
  | x :: xs => x * listProd xs

/-- Exact rational maximum over a nonempty list with explicit base value. -/
def listMax (base : ℚ) : List ℚ → ℚ
  | [] => base
  | x :: xs => max x (listMax base xs)

lemma listSum_map_mul {α : Type*} (c : ℚ) (l : List α) (f : α → ℚ) :
    listSum (l.map fun x => c * f x) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [List.map_cons, listSum, ih]
    ring

lemma listMax_le_iff {base bound : ℚ} {l : List ℚ} :
    listMax base l ≤ bound ↔ base ≤ bound ∧ ∀ x ∈ l, x ≤ bound := by
  induction l with
  | nil => simp [listMax]
  | cons a t ih =>
    simp only [listMax, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

lemma le_listMax_base (base : ℚ) (l : List ℚ) : base ≤ listMax base l := by
  induction l with
  | nil => simp [listMax]
  | cons a t ih => exact le_trans ih (le_max_right _ _)

lemma mem_le_listMax {base : ℚ} {l : List ℚ} {x : ℚ} (hx : x ∈ l) :
    x ≤ listMax base l := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [listMax]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

lemma max_mul_pos {c : ℚ} (hc : 0 < c) (a b : ℚ) : max (c * a) (c * b) = c * max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hc.le)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hc.le)]

lemma listMax_map_mul_pos {α : Type*} {c : ℚ} (hc : 0 < c) (base : ℚ) (l : List α) (f : α → ℚ) :
    listMax (c * base) (l.map fun x => c * f x) = c * listMax base (l.map f) := by
  induction l with
  | nil => simp [listMax]
  | cons a t ih =>
    simp only [List.map_cons, listMax, ih, max_mul_pos hc]

/-! ## Part 1: Finite `n`-Player Period-2 Quitting-Game Certificate Checker -/

/-- Exact rational payoff table for an `n`-player quitting game indexed by `n`-bit masks.
Mask `0` represents all-continue (`continuation`); positive masks `m` represent absorption. -/
structure QuittingTable (n : ℕ) where
  /-- Payoff vector if all players continue forever. -/
  continuation : Fin n → ℚ
  /-- Absorbing payoff vector for bitmask `m` (bit `i` = player `i` quits). -/
  payoff : Fin (2 ^ n) → Fin n → ℚ

/-- Scale all payoffs in a quitting table by a rational factor `c`. -/
def QuittingTable.scale {n : ℕ} (G : QuittingTable n) (c : ℚ) : QuittingTable n where
  continuation i := c * G.continuation i
  payoff m i := c * G.payoff m i

/-- Extract bit `i` of mask `m` (`true` iff player `i` quits). -/
def maskBit {n : ℕ} (m : Fin (2 ^ n)) (i : Fin n) : Bool :=
  decide ((m.val / 2 ^ i.val) % 2 = 1)

/-- Independent product probability of bitmask `m` under quitting probabilities `q`. -/
def weight {n : ℕ} (q : Fin n → ℚ) (m : Fin (2 ^ n)) : ℚ :=
  listProd ((List.finRange n).map fun i => if maskBit m i then q i else 1 - q i)

/-- Probability that all `n` players continue in a single stage under `q`. -/
def survival {n : ℕ} (q : Fin n → ℚ) : ℚ :=
  listProd ((List.finRange n).map fun i => 1 - q i)

/-- Expected one-stage absorbing reward for player `i` under quitting profile `q`. -/
def stageReward {n : ℕ} (G : QuittingTable n) (q : Fin n → ℚ) (i : Fin n) : ℚ :=
  listSum ((List.finRange (2 ^ n)).map fun m =>
    if m.val = 0 then 0 else weight q m * G.payoff m i)

/-- Limiting payoff from phase `0` of a period-2 quitting profile `(q0, q1)`. -/
def value0 {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) (i : Fin n) : ℚ :=
  (stageReward G q0 i + survival q0 * stageReward G q1 i) /
    (1 - survival q0 * survival q1)

/-- Limiting payoff from phase `1` of a period-2 quitting profile `(q0, q1)`. -/
def value1 {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) (i : Fin n) : ℚ :=
  (stageReward G q1 i + survival q1 * stageReward G q0 i) /
    (1 - survival q0 * survival q1)

/-- Replace player `i`'s quitting probability with a pure action (`true` = quit, `false` = stay). -/
def setPlayer {n : ℕ} (q : Fin n → ℚ) (i : Fin n) (act : Bool) : Fin n → ℚ :=
  fun j => if j = i then (if act then 1 else 0) else q j

/-- Phase-0 value for player `i` under pure period-2 unilateral deviation `(a0, a1)`. -/
def policyValue0 {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ)
    (i : Fin n) (a0 a1 : Bool) : ℚ :=
  value0 G (setPlayer q0 i a0) (setPlayer q1 i a1) i

/-- Phase-1 value for player `i` under pure period-2 unilateral deviation `(a0, a1)`. -/
def policyValue1 {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ)
    (i : Fin n) (a0 a1 : Bool) : ℚ :=
  value1 G (setPlayer q0 i a0) (setPlayer q1 i a1) i

/-- Best pure period-2 unilateral response payoff from phase `0` (including incumbent value). -/
def bestDev0 {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) (i : Fin n) : ℚ :=
  max (value0 G q0 q1 i)
    (max (policyValue0 G q0 q1 i false false)
      (max (policyValue0 G q0 q1 i false true)
        (max (policyValue0 G q0 q1 i true false)
          (policyValue0 G q0 q1 i true true))))

/-- Best pure period-2 unilateral response payoff from phase `1` (including incumbent value). -/
def bestDev1 {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) (i : Fin n) : ℚ :=
  max (value1 G q0 q1 i)
    (max (policyValue1 G q0 q1 i false false)
      (max (policyValue1 G q0 q1 i false true)
        (max (policyValue1 G q0 q1 i true false)
          (policyValue1 G q0 q1 i true true))))

/-- Phase-0 unilateral period-2 regret for player `i`. -/
def regret0 {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) (i : Fin n) : ℚ :=
  bestDev0 G q0 q1 i - value0 G q0 q1 i

/-- Phase-1 unilateral period-2 regret for player `i`. -/
def regret1 {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) (i : Fin n) : ℚ :=
  bestDev1 G q0 q1 i - value1 G q0 q1 i

/-- Maximum unilateral period-2 regret across all `n` players and both phases. -/
def maxRegret {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) : ℚ :=
  max
    (listMax 0 ((List.finRange n).map fun i => regret0 G q0 q1 i))
    (listMax 0 ((List.finRange n).map fun i => regret1 G q0 q1 i))

/-- Decidable certificate checker for a finite `n`-player period-2 quitting profile. -/
def verifyPeriodTwoCert {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) (eps : ℚ) : Bool :=
  decide (0 ≤ eps) &&
  (List.finRange n).all (fun i => decide (0 ≤ q0 i ∧ q0 i ≤ 1)) &&
  (List.finRange n).all (fun i => decide (0 ≤ q1 i ∧ q1 i ≤ 1)) &&
  decide (survival q0 * survival q1 < 1) &&
  (List.finRange n).all (fun i => decide (regret0 G q0 q1 i ≤ eps ∧ regret1 G q0 q1 i ≤ eps))

/-- Proof-carrying receipt emitted by `emitPeriodTwoReceipt` carrying computed limiting
payoffs `(v0, v1)` together with kernel-verified proofs of probability validity, strict
absorption per cycle, and unilateral regret bounds `≤ eps`. -/
structure PeriodTwoReceipt {n : ℕ} (G : QuittingTable n) (q0 q1 : Fin n → ℚ) (eps : ℚ) where
  /-- Computed phase-0 limiting payoff vector. -/
  v0 : Fin n → ℚ
  /-- Computed phase-1 limiting payoff vector. -/
  v1 : Fin n → ℚ
  /-- Certified phase-0 payoff vector matches `value0`. -/
  v0_eq : v0 = value0 G q0 q1
  /-- Certified phase-1 payoff vector matches `value1`. -/
  v1_eq : v1 = value1 G q0 q1
  /-- Certified regret bound is nonnegative. -/
  eps_nonneg : 0 ≤ eps
  /-- Phase-0 quitting probabilities lie in `[0, 1]`. -/
  q0_valid : ∀ i : Fin n, 0 ≤ q0 i ∧ q0 i ≤ 1
  /-- Phase-1 quitting probabilities lie in `[0, 1]`. -/
  q1_valid : ∀ i : Fin n, 0 ≤ q1 i ∧ q1 i ≤ 1
  /-- Two-stage continuation probability is strictly less than `1`. -/
  cycle_absorbs : survival q0 * survival q1 < 1
  /-- Every player's phase-0 period-2 regret is bounded by `eps`. -/
  regret0_le : ∀ i : Fin n, regret0 G q0 q1 i ≤ eps
  /-- Every player's phase-1 period-2 regret is bounded by `eps`. -/
  regret1_le : ∀ i : Fin n, regret1 G q0 q1 i ≤ eps

/-- Soundness theorem: passing `verifyPeriodTwoCert` emits a kernel-verified `PeriodTwoReceipt`. -/
def emitPeriodTwoReceipt {n : ℕ} {G : QuittingTable n} {q0 q1 : Fin n → ℚ} {eps : ℚ}
    (h : verifyPeriodTwoCert G q0 q1 eps = true) :
    PeriodTwoReceipt G q0 q1 eps := by
  unfold verifyPeriodTwoCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨heps, hq0⟩, hq1⟩, hsurv⟩, hreg⟩ := h
  exact
    { v0 := value0 G q0 q1
      v1 := value1 G q0 q1
      v0_eq := rfl
      v1_eq := rfl
      eps_nonneg := heps
      q0_valid := fun i => hq0 i (List.mem_finRange i)
      q1_valid := fun i => hq1 i (List.mem_finRange i)
      cycle_absorbs := hsurv
      regret0_le := fun i => (hreg i (List.mem_finRange i)).1
      regret1_le := fun i => (hreg i (List.mem_finRange i)).2 }

/-- A verified `PeriodTwoReceipt` implies `maxRegret G q0 q1 ≤ eps`. -/
theorem PeriodTwoReceipt.maxRegret_le {n : ℕ} {G : QuittingTable n} {q0 q1 : Fin n → ℚ}
    {eps : ℚ} (r : PeriodTwoReceipt G q0 q1 eps) :
    maxRegret G q0 q1 ≤ eps := by
  unfold maxRegret
  rw [max_le_iff, listMax_le_iff, listMax_le_iff]
  refine ⟨⟨r.eps_nonneg, ?_⟩, ⟨r.eps_nonneg, ?_⟩⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact r.regret0_le i
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact r.regret1_le i

/-! ### Positive Scaling Equivariance for Receipts -/

lemma stageReward_scale {n : ℕ} (G : QuittingTable n) (c : ℚ) (q : Fin n → ℚ) (i : Fin n) :
    stageReward (G.scale c) q i = c * stageReward G q i := by
  unfold stageReward QuittingTable.scale
  have hfun :
      (fun m : Fin (2 ^ n) => if m.val = 0 then (0 : ℚ) else weight q m * (c * G.payoff m i)) =
      (fun m : Fin (2 ^ n) => c * (if m.val = 0 then (0 : ℚ) else weight q m * G.payoff m i)) := by
    funext m
    split_ifs <;> ring
  rw [hfun, listSum_map_mul]

lemma value0_scale {n : ℕ} (G : QuittingTable n) (c : ℚ) (q0 q1 : Fin n → ℚ) (i : Fin n) :
    value0 (G.scale c) q0 q1 i = c * value0 G q0 q1 i := by
  unfold value0
  rw [stageReward_scale, stageReward_scale]
  ring

lemma value1_scale {n : ℕ} (G : QuittingTable n) (c : ℚ) (q0 q1 : Fin n → ℚ) (i : Fin n) :
    value1 (G.scale c) q0 q1 i = c * value1 G q0 q1 i := by
  unfold value1
  rw [stageReward_scale, stageReward_scale]
  ring

lemma regret0_scale {n : ℕ} (G : QuittingTable n) {c : ℚ} (hc : 0 < c)
    (q0 q1 : Fin n → ℚ) (i : Fin n) :
    regret0 (G.scale c) q0 q1 i = c * regret0 G q0 q1 i := by
  unfold regret0 bestDev0 policyValue0
  simp only [value0_scale, max_mul_pos hc]
  ring

lemma regret1_scale {n : ℕ} (G : QuittingTable n) {c : ℚ} (hc : 0 < c)
    (q0 q1 : Fin n → ℚ) (i : Fin n) :
    regret1 (G.scale c) q0 q1 i = c * regret1 G q0 q1 i := by
  unfold regret1 bestDev1 policyValue1
  simp only [value1_scale, max_mul_pos hc]
  ring

/-- Positive payoff scaling `c > 0` scales a verified `PeriodTwoReceipt` bound from `eps`
to `c * eps`. -/
def PeriodTwoReceipt.scale {n : ℕ} {G : QuittingTable n} {q0 q1 : Fin n → ℚ} {eps : ℚ}
    (r : PeriodTwoReceipt G q0 q1 eps) {c : ℚ} (hc : 0 < c) :
    PeriodTwoReceipt (G.scale c) q0 q1 (c * eps) where
  v0 i := c * r.v0 i
  v1 i := c * r.v1 i
  v0_eq := by
    funext i
    rw [r.v0_eq, value0_scale]
  v1_eq := by
    funext i
    rw [r.v1_eq, value1_scale]
  eps_nonneg := mul_nonneg hc.le r.eps_nonneg
  q0_valid := r.q0_valid
  q1_valid := r.q1_valid
  cycle_absorbs := r.cycle_absorbs
  regret0_le i := by
    rw [regret0_scale G hc]
    exact mul_le_mul_of_nonneg_left (r.regret0_le i) hc.le
  regret1_le i := by
    rw [regret1_scale G hc]
    exact mul_le_mul_of_nonneg_left (r.regret1_le i) hc.le

lemma maxRegret_scale {n : ℕ} (G : QuittingTable n) {c : ℚ} (hc : 0 < c) (q0 q1 : Fin n → ℚ) :
    maxRegret (G.scale c) q0 q1 = c * maxRegret G q0 q1 := by
  unfold maxRegret
  have h0 : (fun i : Fin n => regret0 (G.scale c) q0 q1 i) =
      (fun i : Fin n => c * regret0 G q0 q1 i) := funext fun i => regret0_scale G hc q0 q1 i
  have h1 : (fun i : Fin n => regret1 (G.scale c) q0 q1 i) =
      (fun i : Fin n => c * regret1 G q0 q1 i) := funext fun i => regret1_scale G hc q0 q1 i
  rw [h0, h1]
  have hz : (0 : ℚ) = c * 0 := by ring
  conv_lhs => rw [hz, listMax_map_mul_pos hc, listMax_map_mul_pos hc, max_mul_pos hc]

/-! ## Part 2: Solan--Vieille (2002/2003) `(x, z) = (1/4, 1/4)` Verified Receipts -/

/-- Exact rational Solan--Vieille (2002/2003) 4-player quitting table
(raw payoffs in `{-1, 0, 1, 4}`). -/
def svRawTable : QuittingTable 4 where
  continuation := ![0, 0, 0, 0]
  payoff m := Uniform.MathEconLib991.SolanVieille2002.rawPayoff m

/-- Exact `1/4`-rescaled Solan--Vieille quitting table (payoffs in `[-1, 1]`). -/
def svRescaledTable : QuittingTable 4 := svRawTable.scale (1 / 4)

/-- Phase-0 witness `(1/4, 0, 1/4, 0)` for `(x, z) = (1/4, 1/4)`. -/
def svPhase0 : Fin 4 → ℚ := Uniform.MathEconLib991.SolanVieille2002.phase0

/-- Phase-1 witness `(0, 1/4, 0, 1/4)` for `(x, z) = (1/4, 1/4)`. -/
def svPhase1 : Fin 4 → ℚ := Uniform.MathEconLib991.SolanVieille2002.phase1

/-- Kernel-decidable certificate check for raw Solan--Vieille at `ε = 128 / 6475`. -/
theorem svRaw_cert_passes :
    verifyPeriodTwoCert svRawTable svPhase0 svPhase1 (128 / 6475) = true := by
  decide +kernel

/-- Proof-carrying raw equilibrium receipt for Solan--Vieille `(1/4, 1/4)` at `ε = 128 / 6475`. -/
def svRawReceipt : PeriodTwoReceipt svRawTable svPhase0 svPhase1 (128 / 6475) :=
  emitPeriodTwoReceipt svRaw_cert_passes

/-- Kernel-decidable certificate check for `1/4`-rescaled Solan--Vieille at `ε = 32 / 6475`. -/
theorem svRescaled_cert_passes :
    verifyPeriodTwoCert svRescaledTable svPhase0 svPhase1 (32 / 6475) = true := by
  decide +kernel

/-- Proof-carrying rescaled equilibrium receipt for Solan--Vieille `(1/4, 1/4)` at `ε = 32 / 6475`,
certified directly by the kernel checker. -/
def svRescaledReceipt : PeriodTwoReceipt svRescaledTable svPhase0 svPhase1 (32 / 6475) :=
  emitPeriodTwoReceipt svRescaled_cert_passes

/-- Exact raw maximum period-2 regret computed by the decidable checker equals `128 / 6475`. -/
theorem svRaw_maxRegret_exact :
    maxRegret svRawTable svPhase0 svPhase1 = 128 / 6475 := by
  decide +kernel

/-- Exact `1/4`-rescaled maximum period-2 regret computed by the decidable checker equals
`32 / 6475`. -/
theorem svRescaled_maxRegret_exact :
    maxRegret svRescaledTable svPhase0 svPhase1 = 32 / 6475 := by
  decide +kernel

/-- The computable certificate checker agrees verbatim with
`Uniform.MathEconLib991.SolanVieille2002.maxRegret`. -/
theorem svRaw_maxRegret_agrees_with_model :
    maxRegret svRawTable svPhase0 svPhase1 =
      Uniform.MathEconLib991.SolanVieille2002.maxRegret
        Uniform.MathEconLib991.SolanVieille2002.rawPayoff := by
  rw [svRaw_maxRegret_exact, Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RegretMax]

/-- The computable rescaled checker agrees verbatim with
`Uniform.MathEconLib991.SolanVieille2002.maxRegret rescaledPayoff`. -/
theorem svRescaled_maxRegret_agrees_with_model :
    maxRegret svRescaledTable svPhase0 svPhase1 =
      Uniform.MathEconLib991.SolanVieille2002.maxRegret
        Uniform.MathEconLib991.SolanVieille2002.rescaledPayoff := by
  rw [svRescaled_maxRegret_exact,
    Uniform.MathEconLib991.SolanVieille2002.solanVieille2002RegretMaxRescaled]

/-- Tightness: no strictly smaller bound passes for raw Solan--Vieille `(1/4, 1/4)`
(specifically `127 / 6475` is rejected by the checker). -/
theorem svRaw_cert_rejects_below_bound :
    verifyPeriodTwoCert svRawTable svPhase0 svPhase1 (127 / 6475) = false := by
  decide +kernel

/-- Semantic bridge: the verified Solan--Vieille raw receipt implies full statewise
discounted `ε`-equilibrium delivery across all 17 states and all arbitrary history-dependent
behavioral deviations for every real `ε > 128 / 6475`. -/
theorem svRawReceipt_delivers_discounted
    {ε : ℝ} (hε : ((maxRegret svRawTable svPhase0 svPhase1 : ℚ) : ℝ) < ε) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ < 1 ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        Uniform.MathEconLib991.SolanVieille2002.solanVieille2002.Delivers
          (fun x => Uniform.MathEconLib991.discounted x l)
          Uniform.Cardozo.svTargetPayoff ε
          Uniform.MathEconLib991.SolanVieille2002.periodTwoProfile := by
  rw [svRaw_maxRegret_exact] at hε
  have hε' : (128 / 6475 : ℝ) < ε := by
    simpa using hε
  exact Uniform.Cardozo.solanVieille2002_delivers_discounted_of_gt_regret hε'

/-! ## Part 3: Stationary Finite Absorbing-Game Certificate Checker -/

/-- Exact rational table for a binary-action `n`-player absorbing game with stochastic exit.
At each joint binary action mask `m : Fin (2 ^ n)`, absorption occurs with probability
`exitProb m ∈ [0, 1]` paying `exitPayoff m i`, and otherwise play continues with stage payoff
`livePayoff m i`. -/
structure AbsorbingTable (n : ℕ) where
  /-- Absorption probability `p(m) ∈ [0, 1]` at joint action mask `m`. -/
  exitProb : Fin (2 ^ n) → ℚ
  /-- Conditional post-absorption payoff vector at joint action mask `m`. -/
  exitPayoff : Fin (2 ^ n) → Fin n → ℚ
  /-- Non-absorbing one-stage payoff vector at joint action mask `m`. -/
  livePayoff : Fin (2 ^ n) → Fin n → ℚ

/-- Expected one-stage absorption hazard under stationary profile `q`. -/
def absHazard {n : ℕ} (G : AbsorbingTable n) (q : Fin n → ℚ) : ℚ :=
  listSum ((List.finRange (2 ^ n)).map fun m => weight q m * G.exitProb m)

/-- Expected one-stage hazard-weighted terminal reward under `q`. -/
def absExitReward {n : ℕ} (G : AbsorbingTable n) (q : Fin n → ℚ) (i : Fin n) : ℚ :=
  listSum ((List.finRange (2 ^ n)).map fun m => weight q m * G.exitProb m * G.exitPayoff m i)

/-- Expected one-stage live (non-absorbing) payoff under `q`. -/
def absLivePayoff {n : ℕ} (G : AbsorbingTable n) (q : Fin n → ℚ) (i : Fin n) : ℚ :=
  listSum ((List.finRange (2 ^ n)).map fun m => weight q m * G.livePayoff m i)

/-- Stationary limiting payoff for player `i`: ratio `absExitReward / absHazard` when
absorption hazard is positive, else `absLivePayoff`. -/
def absValue {n : ℕ} (G : AbsorbingTable n) (q : Fin n → ℚ) (i : Fin n) : ℚ :=
  if absHazard G q = 0 then absLivePayoff G q i else absExitReward G q i / absHazard G q

/-- Stationary unilateral regret of player `i` against pure actions `false` and `true`. -/
def absRegret {n : ℕ} (G : AbsorbingTable n) (q : Fin n → ℚ) (i : Fin n) : ℚ :=
  max (absValue G q i)
    (max (absValue G (setPlayer q i false) i) (absValue G (setPlayer q i true) i)) -
    absValue G q i

/-- Decidable certificate checker for a stationary absorbing-game profile. -/
def verifyStationaryAbsorbingCert {n : ℕ} (G : AbsorbingTable n) (q : Fin n → ℚ)
    (eps : ℚ) : Bool :=
  decide (0 ≤ eps) &&
  (List.finRange (2 ^ n)).all (fun m => decide (0 ≤ G.exitProb m ∧ G.exitProb m ≤ 1)) &&
  (List.finRange n).all (fun i => decide (0 ≤ q i ∧ q i ≤ 1)) &&
  (List.finRange n).all (fun i => decide (absRegret G q i ≤ eps))

/-- Proof-carrying receipt for a stationary absorbing-game `ε`-equilibrium profile. -/
structure StationaryAbsorbingReceipt {n : ℕ} (G : AbsorbingTable n) (q : Fin n → ℚ) (eps : ℚ) where
  /-- Computed stationary limiting payoff vector. -/
  value : Fin n → ℚ
  /-- Certified payoff vector matches `absValue`. -/
  value_eq : value = absValue G q
  /-- Nonnegative certified regret bound. -/
  eps_nonneg : 0 ≤ eps
  /-- Every exit probability lies in `[0, 1]`. -/
  exitProb_valid : ∀ m : Fin (2 ^ n), 0 ≤ G.exitProb m ∧ G.exitProb m ≤ 1
  /-- Stationary mixing probabilities lie in `[0, 1]`. -/
  q_valid : ∀ i : Fin n, 0 ≤ q i ∧ q i ≤ 1
  /-- Every player's unilateral stationary regret is bounded by `eps`. -/
  regret_le : ∀ i : Fin n, absRegret G q i ≤ eps

/-- Soundness theorem for stationary absorbing-game certificates. -/
def emitStationaryAbsorbingReceipt {n : ℕ} {G : AbsorbingTable n} {q : Fin n → ℚ} {eps : ℚ}
    (h : verifyStationaryAbsorbingCert G q eps = true) :
    StationaryAbsorbingReceipt G q eps := by
  unfold verifyStationaryAbsorbingCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨heps, hexit⟩, hq⟩, hreg⟩ := h
  exact
    { value := absValue G q
      value_eq := rfl
      eps_nonneg := heps
      exitProb_valid := fun m => hexit m (List.mem_finRange m)
      q_valid := fun i => hq i (List.mem_finRange i)
      regret_le := fun i => hreg i (List.mem_finRange i) }

/-- Nontrivial 2-player absorbing witness with stochastic absorption (`1/2`, `1/4`, `1`)
and an exact `0`-regret stationary equilibrium at `q = (1, 1)`. -/
def twoPlayerAbsorbingWitness : AbsorbingTable 2 where
  exitProb m :=
    match m.val with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 1 / 4
    | _ => 1
  exitPayoff m :=
    match m.val with
    | 0 => ![0, 0]
    | 1 => ![1, 0]
    | 2 => ![0, 1]
    | _ => ![2, 2]
  livePayoff _ := ![0, 0]

/-- Kernel-decidable verification of `twoPlayerAbsorbingWitness` at `q = (1, 1)`, `ε = 0`. -/
theorem twoPlayerAbsorbing_cert_passes :
    verifyStationaryAbsorbingCert twoPlayerAbsorbingWitness ![1, 1] 0 = true := by
  decide +kernel

/-- Proof-carrying receipt for the nontrivial 2-player stochastic absorbing witness. -/
def twoPlayerAbsorbingReceipt :
    StationaryAbsorbingReceipt twoPlayerAbsorbingWitness ![1, 1] 0 :=
  emitStationaryAbsorbingReceipt twoPlayerAbsorbing_cert_passes

end Uniform.Audit.RationalCertificate
