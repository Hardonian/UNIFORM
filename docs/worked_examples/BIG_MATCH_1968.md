# Worked Example 1: The Big Match (Blackwell & Ferguson, 1968)

## Citation & Provenance

- **Primary source:** D. Blackwell and T. S. Ferguson, *"The Big Match"*, *The Annals of Mathematical Statistics* 39(1), pp. 159–163, 1968. DOI: [`10.1214/aoms/1177698513`](https://doi.org/10.1214/aoms/1177698513).
- **Machine-readable game:** [`examples/worked_examples/big_match_1968.json`](../../examples/worked_examples/big_match_1968.json) (`uniform.stochastic-game/v1`).
- **Exact verification script:** [`scripts/worked_examples/big_match_analysis.py`](../../scripts/worked_examples/big_match_analysis.py).
- **Reproduce:** `uv run python scripts/worked_examples/big_match_analysis.py`

---

## Game Definition & Payoff Convention

The Big Match is a two-player absorbing stochastic game with stage payoffs to Player 1 in $\{0, 1\} \subseteq [-1, 1]$ (no rescaling needed):

| Player 1 \ Player 2 | Action `0` (Col 0) | Action `1` (Col 1) |
| :--- | :---: | :---: |
| **`0` (`continue`)** | `1` *(stay active)* | `0` *(stay active)* |
| **`1` (`quit`)** | `0*` *(absorb at 0)* | `1*` *(absorb at 1)* |

- **3-state encoding (`big_match_1968.json`):** State `0` is the active non-absorbing state; State `1` is absorbing with Player 1 payoff `0`; State `2` is absorbing with Player 1 payoff `1`.
- **Zero-sum vs. constant-sum convention:** The JSON fixture uses strict **zero-sum** payoffs `(r, -r)` so both players' payoffs lie in `[-1, 1]` and the game has value `(+1/2, -1/2)`. The **constant-sum-1** convention `(r, 1 - r)` is affinely equivalent (adding `+1` to every payoff of Player 2 shifts Player 2's value to `+1/2` without changing any best response or regret).
- **Indexing:** Stages are 0-indexed (`t = 0, 1, 2, ...`).

---

## Exact Value & Discounted Optimal Strategies

1. **Player 2 guarantees $\le 1/2$ uniformly:** Playing stationary i.i.d. $(1/2, 1/2)$ at every stage yields expected stage payoff $1/2$ regardless of whether Player 1 continues or quits (even under arbitrary history-dependent strategies).
2. **Discounted value $v_\lambda = 1/2$ for every $\lambda \in (0, 1)$:** Under normalized $\lambda$-discounting $V_\lambda = \lambda \sum_{t=0}^{\infty} (1 - \lambda)^t \mathbb{E}[X_t]$ ($\delta = 1 - \lambda$), if Player 1 quits with stationary probability $p \in [0, 1]$:
   $$V_\lambda(p, 0) = \frac{(1 - p)\lambda}{\lambda + p(1 - \lambda)}, \qquad V_\lambda(p, 1) = \frac{p}{\lambda + p(1 - \lambda)}.$$
   Setting $V_\lambda(p, 0) = V_\lambda(p, 1)$ gives the unique discounted-optimal stationary quit probability
   $$p_\lambda^* = \frac{\lambda}{1 + \lambda},$$
   which achieves $V_\lambda(p_\lambda^*, 0) = V_\lambda(p_\lambda^*, 1) = 1/2$ (cross-checked against `StochasticGame.discounted_values`).

---

## Failure of Stationary Strategies for Player 1

No fixed stationary strategy $p \in [0, 1]$ for Player 1 is uniformly optimal (or even guarantees any positive payoff):

- **If $p = 0$ (always `continue`):** Player 2's pure response `a2 = 1` holds Player 1 to **exactly `0`** at every stage ($V_T(0, 1) = 0$ for all $T$, $V_\lambda(0, 1) = 0$ for all $\lambda$).
- **If $p > 0$:** Player 2's pure response `a2 = 0` forces absorption at `0*` with probability $1$, yielding exact finite-horizon and discounted payoffs
  $$V_T(p, 0) = \frac{1 - p}{p T}\bigl(1 - (1 - p)^T\bigr) \xrightarrow{T \to \infty} 0, \qquad V_\lambda(p, 0) = \frac{(1 - p)\lambda}{\lambda + p(1 - \lambda)} \xrightarrow{\lambda \to 0^+} 0.$$

| Stationary $p_{\text{quit}}$ | Punishing P2 Action | Limiting Payoff | $V_{T=10}$ | $V_{T=100}$ | $V_{\lambda=1/10}$ | $V_{\lambda=1/100}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0` | `1` | `0` | `0.000000` | `0.000000` | `0` | `0` |
| `1/10` | `0` | `0` | `0.586189` | `0.089998` | `9/19` | `9/109` |
| `1/4` | `0` | `0` | `0.283106` | `0.030000` | `3/13` | `3/103` |
| `1/2` | `0` | `0` | `0.099902` | `0.010000` | `1/11` | `1/101` |
| `1` | `0` | `0` | `0.000000` | `0.000000` | `0` | `0` |

---

## Blackwell–Ferguson (1968) Counting Strategy $\text{BF}(N)$

Fix an integer parameter $N \ge 1$. At stage $t$ (while still active), let $c_0(t)$ and $c_1(t)$ be the counts of past stages $< t$ where Player 2 played `0` and `1`, respectively, and define the counter $m_t := N + 1 + c_0(t) - c_1(t) \ge 1$. Player 1 plays `quit` with probability
$$q(m_t) = \frac{1}{m_t^2}.$$
(When $m_t = 1$, $q(1) = 1$, so the game absorbs immediately and $m_t$ never drops below $1$.)

- **Against pure `0` forever:** $m_t = N + 1 + t$, so the non-absorption probability telescopes to $\prod_{m=N+1}^{\infty} (1 - 1/m^2) = \frac{N}{N + 1}$, giving limiting payoff $\frac{N}{N+1}$.
- **Against pure `1` forever:** $m_t = N + 1 - t$ hits $1$ at $t = N$, forcing absorption at `1*` by stage $N$ for limiting payoff `1`.
- **Against alternating `(1, 0, 1, 0, ...)`:** The limiting payoff is **exactly** $\frac{N}{2(N + 1)} = \frac{1}{2} - \frac{1}{2(N + 1)}$, matching Blackwell & Ferguson (1968) Theorem 1's uniform guarantee against *all* Player 2 strategies.

| Parameter $N$ | Limiting Guarantee $\frac{N}{2(N+1)}$ | vs. $0^\infty$ | vs. $1^\infty$ | Exact DP Worst ($T = 10$) | Exact DP Worst ($T = 20$) | vs. $(1, 0)^{10}$ ($T = 20$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `1/4` (`0.2500`) | `1/2` | `1` | `0.250000` | `0.250000` | `0.250000` |
| `2` | `1/3` (`0.3333`) | `2/3` | `1` | `0.311111` | `0.322222` | `0.366089` |
| `4` | `2/5` (`0.4000`) | `4/5` | `1` | `0.314000` | `0.357000` | `0.458619` |
| `9` | `9/20` (`0.4500`) | `9/10` | `1` | `0.167187` | `0.308593` | `0.494279` |

*(For fixed $N$ and short horizons $T \lesssim N$, Player 2 can temporarily play `1` for up to $N$ stages before Player 1 hits $m = 1$; as $T \to \infty$, the exact DP worst-case payoff converges upward to $\frac{N}{2(N+1)}$.)*
