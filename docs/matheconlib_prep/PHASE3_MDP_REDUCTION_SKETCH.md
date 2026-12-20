# Phase 3 Proof Sketch: 2-State MDP Reduction & Uniform-Equilibrium Bridge

> **Status:** Local additive mathematical & Lean-architecture sketch for `matheconlib#856` Phase 3/5 planning (prep only; downstream integration stays in a `v4.37.0-rc2` workspace until MathEconLib Phase 3/5 interfaces land).
> **Verified Sources:** `examples/solan_vieille_2002.json` (Solan & Vieille, *IJGT* 31(3), pp. 365–381, Vol. 31 2002/2003, Fig. 2, p. 370) and `docs/VERIFICATION_SOLAN_VIEILLE_2026-12-18.md` (landed on `main` via PR #12 at `bc75cb7`; current baseline `0ee1624`; internal pre-squash `feat/additive-rigor-suite` branch commit `c531c5320eded04761e8bbbc4f7d4c31df974a53`; Lean `4.36.0`).
> **Note on Lean Snippets:** Every Lean block below is a **design skeleton (not a compiled proof)**.

---

## 1. Boundary: Already Verified vs. Phase 3 Obligations

To keep the trust boundary completely honest, we separate what `Hardonian/UNIFORM` already verifies today from what Phase 3 must formalize in Lean:

| Layer | Status | Exact Scope & Verified Facts |
| :--- | :--- | :--- |
| **Python Exact `Fraction` Engine** | **Already verified** | Exact period-2 evaluation at `(x, z) = (1/4, 1/4)` on `examples/solan_vieille_2002.json`: stage survival `9/16`, cycle survival `81/256`, absorption `175/256`, Phase-0 values `(181/175, 244/175, 172/175, 228/175)`, Phase-1 values `(244/175, 181/175, 228/175, 172/175)`, max unilateral pure period-2 regret `128/6475` (raw, $B = 4$) and `32/6475` (rescaled, $B = 1$). Cross-checked by standalone Gaussian-elimination oracle (`tests/test_differential_oracle.py`) and 120 seeded property-invariant tests. |
| **Algebraic Period-2 Root** | **Already verified** | Sturm root-count isolation + 40-step exact rational bisection for $27z^4 - 121z^3 + 179z^2 - 96z + 15 = 0$ on $(26547470883022/10^{14}, 26547470883024/10^{14})$ (width $< 10^{-24}$), with zero symbolic periodic regret in $\mathbb{Q}[\alpha]$. Scope is still strictly pure period-2 unilateral deviations. |
| **Lean 4.36.0 Standalone Certificates** | **Already verified** | Exported arithmetic certificates (`Uniform.SolanVieille2002`) compiled via `lake env lean` with `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`. They check `ℚ` identities/inequalities on reported values (`best_deviation - value = regret ≤ maximumRegret`), **not** game semantics or history-dependent strategies. |
| **Phase 3: History-Dependent MDP Reduction & UE Bridge** | **Target to formalize** | Prove inside Lean that against independent period-2 opponents $\sigma_{-i}$, no **arbitrary history-dependent behavioral deviation** $\tau_i$ can beat the optimal pure period-2 deviation value $v_i^*(0)$, and combine this with geometric absorption convergence to conclude uniform $\varepsilon$-equilibrium (`avg` and `disc`) for every $\varepsilon > 32/6475$ (rescaled) / $\varepsilon > 128/6475$ (raw). |

---

## 2. The 2-State Best-Response MDP Theorem

Fix a player $i \in \mathrm{Fin}\;4$ and hold the opponents' independent period-2 quitting profile $\sigma_{-i}$ fixed at `(x, z) = (1/4, 1/4)`:
- Phase 0 (even stages $t \equiv 0 \pmod 2$): $q_0 = (1/4, 0, 1/4, 0)$.
- Phase 1 (odd stages $t \equiv 1 \pmod 2$): $q_1 = (0, 1/4, 0, 1/4)$.

### Environment Reduction
Because $\sigma_{-i}$ depends only on the stage parity $\phi = t \bmod 2 \in \mathrm{Fin}\;2$ and draws opponent actions independently at each non-absorbing stage, player $i$'s unilateral decision problem is a finite-state absorbing Markov Decision Process with:
- **Non-absorbing states:** $\phi \in \{0, 1\}$ (current stage parity while the game has not yet absorbed).
- **Absorbing terminal state:** $\bot$ (once any player quits with subset $S \neq \emptyset$, the payoff freezes at $r_i(S)$ for all remaining stages).
- **Actions:** $a \in \{\text{cont}, \text{quit}\}$.
- **One-step expected absorbing reward & continuation probability:**
  $$R_i(\phi, a) := \sum_{S_{-i} \subseteq \{j \neq i\}} \Pr_{\sigma_{-i},\phi}(S_{-i}) \cdot \mathbf{1}_{\{a = \text{quit} \,\lor\, S_{-i} \neq \emptyset\}} \cdot r_i\!\left(S_{-i} \cup \{i \mid a = \text{quit}\}\right)$$
  $$s_{-i}(\phi, a) := \mathbf{1}_{\{a = \text{cont}\}} \cdot \prod_{j \neq i} (1 - q_{\phi, j})$$

At `(x, z) = (1/4, 1/4)`, the opponent survival probabilities when player $i$ plays `cont` are:
- Players 1 & 3 ($i \in \{0, 2\}$): $s_{-i}(0, \text{cont}) = 3/4$, $s_{-i}(1, \text{cont}) = 9/16$.
- Players 2 & 4 ($i \in \{1, 3\}$): $s_{-i}(0, \text{cont}) = 9/16$, $s_{-i}(1, \text{cont}) = 3/4$.

Hence for **every** player $i \in \mathrm{Fin}\;4$, the 2-stage opponent survival product is strictly less than $1$:
$$\rho_{\text{dev}} := s_{-i}(0, \text{cont}) \cdot s_{-i}(1, \text{cont}) = \frac{3}{4} \cdot \frac{9}{16} = \frac{27}{64} < 1.$$

### Theorem (2-State Best-Response Reduction)
*For each player $i \in \mathrm{Fin}\;4$, the supremum limiting expected payoff over all arbitrary history-dependent behavioral strategies $\tau_i$ against $\sigma_{-i}$ equals the optimal pure period-2 policy value:*
$$\sup_{\tau_i \in \Sigma_i^{\text{hist}}} \limsup_{T \to \infty} \mathbb{E}_{\tau_i, \sigma_{-i}}\!\left[\frac{1}{T} \sum_{t=0}^{T-1} X_t^{(i)}\right] \;=\; \max_{(a_0, a_1) \in \{\text{cont}, \text{quit}\}^2} V_i^{\text{per}}(0; a_0, a_1) \;=\; v_i^*(0).$$

### Bellman Optimality / Dynamic-Programming Step List

1. **Bellman Operator:** Define $\mathcal{T}_i : \mathbb{R}^2 \to \mathbb{R}^2$ by
   $$(\mathcal{T}_i u)(\phi) := \max_{a \in \{\text{cont}, \text{quit}\}} \Big( R_i(\phi, a) + s_{-i}(\phi, a) \cdot u(1 - \phi) \Big).$$
2. **2-Step Contraction & Unique Fixed Point:** Because $0 \le s_{-i}(\phi, a) \le 1$ and $s_{-i}(0, a_0)\,s_{-i}(1, a_1) \le 27/64 < 1$ for all $(a_0, a_1)$, the squared operator $\mathcal{T}_i^2$ is a strict contraction in $\ell_\infty(\mathbb{R}^2)$ with modulus $\rho_{\text{dev}} = 27/64$. By Banach's fixed-point theorem, $\mathcal{T}_i$ has a unique fixed point $v_i^* = (v_i^*(0), v_i^*(1)) \in \mathbb{R}^2$.
3. **Attainment by Pure Period-2 Policy:** Pick greedy actions $a_\phi^* \in \arg\max_a \big(R_i(\phi, a) + s_{-i}(\phi, a)\,v_i^*(1 - \phi)\big)$ for $\phi \in \{0, 1\}$. Then $v_i^*$ solves the linear period-2 system for $(a_0^*, a_1^*)$, so $v_i^*(\phi) = V_i^{\text{per}}(\phi; a_0^*, a_1^*) = \max_{(a_0, a_1)} V_i^{\text{per}}(\phi; a_0, a_1)$.
4. **History-Dependent Supermartingale Upper Bound:** Index stages by 0-indexed `t : ℕ` ($t = 0, 1, 2, \dots$). For *any* history-dependent behavioral strategy $\tau_i$, define the value-to-go process $M_t := \mathbf{1}_{\{\tau < t\}}\,r_i(S_\tau) + \mathbf{1}_{\{\tau \ge t\}}\,v_i^*(t \bmod 2)$, where $\tau \in \mathbb{N} \cup \{\infty\}$ is the 0-indexed absorption stage (so $\{\tau < 0\} = \emptyset$ and $M_0 = v_i^*(0)$ is exact). Conditional on any non-absorbing history $h_t$ of length $t$ (with parity $\phi = t \bmod 2$), player $i$'s mixed action $\tau_i(h_t)$ is a convex combination of `cont` and `quit`, so:
   $$\mathbb{E}_{\tau_i, \sigma_{-i}}[M_{t+1} \mid h_t] \le (\mathcal{T}_i v_i^*)(\phi) = v_i^*(\phi) = M_t.$$
   Thus $(M_t)_{t \ge 0}$ is a supermartingale, yielding $\mathbb{E}_{\tau_i, \sigma_{-i}}[M_t] \le M_0 = v_i^*(0)$ for every $t : \mathbb{N}$.
5. **Uniform Tail Bound Under Any Deviation $\tau_i$:** For 0-indexed `t : ℕ` (under state-before-action, where $\{\tau \ge t\}$ means stages $0, \dots, t-1$ survived; action-then-payoff satisfies the same bound via $M_{t+1}$ and $\{\tau > t\}$), $|X_t^{(i)} - M_t| = \mathbf{1}_{\{\tau \ge t\}} |g_i - v_i^*(t \bmod 2)| \le 2B \cdot \mathbf{1}_{\{\tau \ge t\}}$ and $\Pr_{\tau_i, \sigma_{-i}}(\tau \ge t) \le (27/64)^{\lfloor t/2 \rfloor}$ (uniformly over all $\tau_i$, because opponent quitting alone forces survival $\le 27/64$ per 2-stage cycle). Hence for every 0-indexed stage $t : \mathbb{N}$ and every history-dependent $\tau_i$:
   $$\mathbb{E}_{\tau_i, \sigma_{-i}}[X_t^{(i)}] \le v_i^*(0) + 2B \cdot \left(\frac{27}{64}\right)^{\lfloor t/2 \rfloor}.$$
   Averaging over $t = 0, \dots, T-1$ (or taking the $\lambda$-discounted sum) immediately bounds any history-dependent deviation by $v_i^*(0) + O(1/T)$ (resp. $v_i^*(0) + O(\lambda)$), uniformly in $\tau_i$.

---

## 3. Geometric Convergence Tail Bound & Exact $\varepsilon$ Condition

### On-Path Stage Stream Convergence
Under the on-path period-2 profile $\sigma$ at `(x, z) = (1/4, 1/4)`, let $\text{stream}_{t,i} := \mathbb{E}_\sigma[X_t^{(i)}]$ be player $i$'s expected stage-$t$ payoff for 0-indexed `t : ℕ` ($t = 0, 1, 2, \dots$), and $v_i := v_{0,i} = \mathbb{E}_\sigma[X_\infty^{(i)}]$ be the limiting absorbing payoff.

1. On the event $\{\tau < t\}$ (absorption has already occurred before stage $t$; or $\{\tau \le t\}$ under action-then-payoff), $X_t^{(i)} = X_\infty^{(i)} = r_i(S_\tau)$.
2. On the complementary non-absorbing event ($\{\tau \ge t\}$, or $\{\tau > t\}$ under action-then-payoff), both $X_t^{(i)} = g_i$ and $X_\infty^{(i)}$ lie in $[-B, B]$, so $|X_t^{(i)} - X_\infty^{(i)}| \le 2B$ (and since $g_i = 0$ in Solan–Vieille, the tighter constant $B$ also holds).
3. Because each 2-stage cycle survives with probability $s_0 s_1 = (9/16)^2 = 81/256$ (and any residual single stage survives with probability $9/16 \le 1$), for 0-indexed `t : ℕ` the non-absorption probability satisfies
   $$\Pr_\sigma(\tau \ge t) = \left(\frac{9}{16}\right)^t \le \left(\frac{81}{256}\right)^{\lfloor t/2 \rfloor}$$
   (and $\Pr_\sigma(\tau > t) = (9/16)^{t+1} \le (81/256)^{\lfloor t/2 \rfloor}$ under action-then-payoff).
4. Taking expectations yields the exact geometric convergence tail bound:
   $$|\text{stream}_{t,i} - v_i| \le 2B \cdot \left(\frac{81}{256}\right)^{\lfloor t/2 \rfloor}.$$

| Scale Convention | Payoff Bound $B$ | Exact Geometric Tail Bound | Exact Period-2 Max Regret | Strict $\varepsilon$-UE Condition |
| :--- | :---: | :---: | :---: | :---: |
| **Raw (Fig. 2 verbatim)** | $B = 4$ | $|\text{stream}_{t,i} - v_i| \le 8 \cdot (81/256)^{\lfloor t/2 \rfloor}$ | `128/6475` | `128/6475 < ε` |
| **Rescaled (`1/4` into `[-1, 1]`)** | $B = 1$ | $|\text{stream}_{t,i} - v_i| \le 2 \cdot (81/256)^{\lfloor t/2 \rfloor}$ | `32/6475` | **`32/6475 < ε`** |

### Uniform-Equilibrium Slack Budget (Rescaled $B = 1$)
Given any $\varepsilon > 32/6475$, define the positive slack $\delta := \varepsilon - 32/6475 > 0$.
- On-path Cesàro average error after $T$ stages:
  $$\left|\frac{1}{T}\sum_{t=0}^{T-1} \text{stream}_{t,i} - v_i\right| \le \frac{2}{T} \sum_{t=0}^{T-1} \left(\frac{81}{256}\right)^{\lfloor t/2 \rfloor} \le \frac{4}{T(1 - 81/256)} = \frac{1024}{175\,T}.$$
- Off-path deviation Cesàro tail (uniformly over all history-dependent $\tau_i$):
  $$\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}_{\tau_i,\sigma_{-i}}[X_t^{(i)}] - v_i^*(0) \le \frac{2}{T}\sum_{t=0}^{T-1} \left(\frac{27}{64}\right)^{\lfloor t/2 \rfloor} \le \frac{4}{T(1 - 27/64)} = \frac{256}{37\,T}.$$
- Combining both bounds with $v_i^*(0) - v_i \le 32/6475$ gives, for every $i \in \mathrm{Fin}\;4$ and every history-dependent $\tau_i$:
  $$\frac{1}{T}\sum_{t=0}^{T-1} \mathbb{E}_{\tau_i,\sigma_{-i}}[X_t^{(i)}] - \frac{1}{T}\sum_{t=0}^{T-1} \text{stream}_{t,i} \le \frac{32}{6475} + \left(\frac{1024}{175} + \frac{256}{37}\right)\frac{1}{T} = \frac{32}{6475} + \frac{82688}{6475\,T}.$$
  Thus choosing $T_0(\varepsilon) > \frac{82688}{6475\,\delta}$ guarantees uniform $\varepsilon$-equilibrium for all $T \ge T_0(\varepsilon)$, and the Abel link transfers the exact same uniform bound to all sufficiently small discount factors $\lambda \in (0, \lambda_0(\varepsilon)]$.

---

## 4. Target Bridge Slot Mapping (Downstream `v4.37.0-rc2` Workspace)

> **Scope note:** All bridge glue below stays in a downstream `v4.37.0-rc2` workspace until MathEconLib's Phase 3/5 `UE` interfaces land upstream.

| Target Bridge Slot | Mathematical Obligation | Concrete Instantiation for Solan–Vieille (2002) |
| :--- | :--- | :--- |
| **`UE.Game`** | Package players, finite action spaces, absorbing/continuation transition kernel, and bounded payoffs (`[-1, 1]` or bound `B`). | `Fin 4`, `Action = {cont, quit}`, `rescaledPayoffByMask` (values in `{-1/4, 0, 1/4, 1} ⊆ [-1, 1]`), continuation `(0, 0, 0, 0)`. |
| **`UE.Deviation`** | Represent unilateral history-dependent behavioral deviations $\tau_i$ against fixed $\sigma_{-i}$, inducing a stage-payoff stream `stream_t`. | 2-state MDP reduction: prove `sup_{τ_i} E[X_t] ≤ v_i^*(0) + 2*(27/64)^⌊t/2⌋` via Bellman supermartingale `M_t` and contraction modulus `27/64`. |
| **`Anchor`** | Provide the limiting target payoff vector $v \in \mathbb{R}^4$ and on-path convergence rate `|stream_t - v_i| ≤ 2B * (81/256)^⌊t/2⌋`. | Anchor `v = (181/700, 61/175, 43/175, 57/175)` (rescaled) with cycle survival `81/256` and exact regret gap `v_i^*(0) - v_i ≤ 32/6475`. |
| **`avg → disc` (Abel link)** | Convert uniform Cesàro $T$-stage average convergence / regret bounds into $\lambda$-discounted bounds via Abel summation by parts (`λ ∑ (1-λ)^t X_t`). | Uniform tail `O(1/T)` on both on-path `Anchor` and off-path `UE.Deviation` implies `∀ ε > 32/6475, ∃ λ₀ > 0, ∀ λ ∈ (0, λ₀], discRegret(λ) ≤ ε`. |
| **`glue` / `onePlan` / `uniform_equilibrium`** | Assemble `UE.Game`, `UE.Deviation`, `Anchor`, and `avg → disc` into the final `IsUniformEpsilonEquilibrium` theorem for a single strategy profile (`onePlan`). | Export `solanVieille2002_isUniformEpsilonEquilibrium (hε : 32 / 6475 < ε)` with `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`. |

### Lean 4 Bridge Design Skeleton (Not Compiled Proof)

```lean
/-!
DESIGN SKELETON ONLY — NOT A COMPILED PROOF.
Target downstream workspace: Lean `v4.37.0-rc2` once MathEconLib Phase 3/5 `UE`
interfaces land. All names under `UE.*` are illustrative placeholders.
-/

namespace SolanVieilleBridgeSketch

/-- Slot 1: `UE.Game` instantiation (rescaled `[-1, 1]` payoffs, `B = 1`). -/
-- def svGame : UE.Game (Fin 4) := ...

/-- Slot 2: 2-state Bellman operator & contraction (`ρ_dev = 27/64`). -/
-- theorem bellman_two_step_contraction (i : Fin 4) :
--     ContractingWith (27 / 64 : NNReal) (bellmanOp i ∘ bellmanOp i) := by sorry

/-- Slot 2b: `UE.Deviation` supermartingale reduction from arbitrary history-dependent `τ_i`. -/
-- theorem history_deviation_le_period2 (i : Fin 4) (τ : UE.Deviation svGame svProfile i) (t : ℕ) :
--     expectedStagePayoff τ t ≤ bestPurePeriod2ValueRescaled i + 2 * (27 / 64 : ℝ) ^ (t / 2) := by
--   sorry

/-- Slot 3: `Anchor` geometric convergence for on-path profile `(1/4, 1/4)`. -/
-- theorem on_path_stream_anchor (i : Fin 4) (t : ℕ) :
--     |onPathStream svProfile i t - anchorValueRescaled i| ≤ 2 * (81 / 256 : ℝ) ^ (t / 2) := by
--   sorry

/-- Slot 4 & 5: `avg → disc` (Abel link) + `glue` / `onePlan` / `uniform_equilibrium`. -/
-- theorem solanVieille2002_uniform_equilibrium
--     {ε : ℝ} (hε : (32 / 6475 : ℝ) < ε) :
--     UE.IsUniformEpsilonEquilibrium svGame svProfile ε := by
--   -- 1. Apply `on_path_stream_anchor` for Cesàro on-path convergence to `anchorValueRescaled`.
--   -- 2. Apply `history_deviation_le_period2` + exact `ℚ` bound `best - anchor ≤ 32/6475`.
--   -- 3. Combine Cesàro `T ≥ T₀(ε)` bound with `UE.avg_to_disc` (Abel link) for `λ ≤ λ₀(ε)`.
--   sorry

end SolanVieilleBridgeSketch
```
