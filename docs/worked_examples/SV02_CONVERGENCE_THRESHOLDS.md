# Worked Example 2: Explicit $T_0(\varepsilon)$ and $\lambda_0(\varepsilon)$ Convergence Thresholds for Solan–Vieille (2002)

## Overview & Reproducibility

- **Game:** [`examples/solan_vieille_2002.json`](../../examples/solan_vieille_2002.json) — E. Solan and N. Vieille, *"Quitting games — an example"*, *International Journal of Game Theory* 31(3), pp. 365–381, 2002/2003, Fig. 2, p. 370.
- **Profiles compared:** Symmetric period-2 profiles $q_0 = (x, 0, z, 0)$, $q_1 = (0, x, 0, z)$:
  1. **Rational canary `(1/4, 1/4)`**
  2. **Refined rational `(1/4, 4/15)`**
  3. **16-digit rational approximation** of the exact algebraic period-2 root ([`examples/profiles/solan_vieille_period2_rational_approx.json`](../../examples/profiles/solan_vieille_period2_rational_approx.json))
- **Scale conventions:** Raw Fig. 2 payoffs lie in $\{-1, 0, 1, 4\}$ ($B = 4$); rescaling by $1/4$ maps payoffs into $\{-1/4, 0, 1/4, 1\} \subseteq [-1, 1]$ ($B = 1$).
- **Indexing:** 0-indexed stages $t \in \mathbb{N}$ ($t = 0, 1, 2, \dots$).
- **Reproduce:** `uv run python scripts/worked_examples/sv02_thresholds.py`

---

## Exact Tail-Bound Formulas & Cross-Check of `82688 / (6475 * T)`

For any symmetric period-2 profile $(x, z) \in (0, 1)^2$:

- **On-path stage survival:** $s = (1 - x)(1 - z)$, with 2-stage cycle survival $\rho_{\text{on}} = s^2$.
- **Off-path opponent-only 2-stage cycle survival** (worst-case always-continue deviation by player $i$):
  - Players 1 & 2: $\rho_{\text{dev}, 12} = (1 - z) s$
  - Players 3 & 4: $\rho_{\text{dev}, 34} = (1 - x) s$
  - Uniform maximum: $\rho_{\text{dev}} = \max(\rho_{\text{dev}, 12}, \rho_{\text{dev}, 34}) = s \cdot \max(1 - x, 1 - z)$.

### 1. Canonical 2-Stage Cycle Bound (`C_cycle`, matching Phase 3 sketch)

Using $|X_t^{(i)} - X_\infty^{(i)}| \le 2B$ and $\Pr(\tau \ge t) \le \rho^{\lfloor t/2 \rfloor}$ with $\sum_{t=0}^{\infty} \rho^{\lfloor t/2 \rfloor} = \frac{2}{1 - \rho}$:
$$C_{\text{cycle}}(B) = C_{\text{on}}^{\text{cycle}}(B) + C_{\text{off}}^{\text{cycle}}(B) = \frac{4B}{1 - \rho_{\text{on}}} + \frac{4B}{1 - \rho_{\text{dev}}}.$$
At $(x, z) = (1/4, 1/4)$ with $B = 1$ ($\rho_{\text{on}} = 81/256$, $\rho_{\text{dev}} = 27/64$):
$$C_{\text{cycle}}(1) = \frac{1024}{175} + \frac{256}{37} = \frac{82688}{6475} \approx 12.770347.$$
This **matches `82688 / (6475 * T)` identically**.

### 2. Tighter Exact Per-Stage Bounds (Flagged Comparison)

Two strictly tighter exact constants hold without changing the proof architecture:

1. **Exact per-stage geometric sum (`C_stage_2B`, general $2B$):** Keeping $\Pr_\sigma(\tau \ge t) = s^t$ (sum $\frac{1}{1 - s}$ instead of $\frac{2}{1 - s^2}$) and exact off-path parity sums $\frac{1 + s_{-i}(0, \text{cont})}{1 - \rho_{\text{dev}, i}}$ gives:
   $$C_{\text{stage}, 2B}(B) = \frac{2B}{1 - s} + 2B \max_{i \in \{0,1,2,3\}} \frac{1 + s_{-i}(0, \text{cont})}{1 - \rho_{\text{dev}, i}}.$$
   At $(1/4, 1/4)$, $B = 1$: $C_{\text{stage}, 2B}(1) = \frac{32}{7} + \frac{224}{37} = \frac{2752}{259} = \frac{68800}{6475} \approx 10.625483$ (**16.8% tighter** than `82688/6475`).
2. **Zero continuation payoff (`C_stage_g0`, using $g = (0,0,0,0)$):** Because Solan–Vieille has $g_i = 0$ and all payoffs lie in $[-B, B]$, the factor $2B$ tightens to $B$, halving the constant:
   $$C_{\text{stage}, g=0}(B) = \frac{1}{2} C_{\text{stage}, 2B}(B).$$
   At $(1/4, 1/4)$, $B = 1$: $C_{\text{stage}, g=0}(1) = \frac{1376}{259} = \frac{34400}{6475} \approx 5.312741$ (**58.4% tighter** than `82688/6475`).

### 3. Cesàro Horizon $T_0(\varepsilon)$ and Discounted / Abel Threshold $\lambda_0(\varepsilon)$

For any target $\varepsilon > \text{regret}$ with slack $\Delta := \varepsilon - \text{regret} > 0$:
- **Minimum Cesàro horizon:** $T_0(\varepsilon) := \lceil C / \Delta \rceil$ is the smallest positive integer $T$ satisfying $\text{regret} + C / T \le \varepsilon$.
- **Discounted / Abel threshold ($\lambda = 1 - \delta \in (0, 1)$):** From the exact 0-indexed identity
  $$\lambda \sum_{t=0}^{\infty} (1 - \lambda)^t \rho^{\lfloor t/2 \rfloor} = \frac{\lambda(2 - \lambda)}{1 - \rho(1 - \lambda)^2} < \frac{2\lambda}{1 - \rho},$$
  the total discounted tail is strictly bounded by $C_{\text{cycle}}(B)\,\lambda$. Hence setting
  $$\lambda_0(\varepsilon) := \frac{\varepsilon - \text{regret}}{C_{\text{cycle}}(B)}, \qquad \delta_0(\varepsilon) := 1 - \lambda_0(\varepsilon)$$
  guarantees that every discount step $\lambda \in (0, \lambda_0(\varepsilon)]$ (equivalently every discount factor $\delta \in [\delta_0(\varepsilon), 1)$) achieves discounted regret strictly below $\varepsilon$.

---

## Profile Constants Summary

### Rescaled Scale ($B = 1$, payoffs in $[-1, 1]$)

| Profile | Exact Regret | $s$ | $\rho_{\text{on}}$ | $\rho_{\text{dev}}$ | $C_{\text{cycle}}(1)$ | $C_{\text{stage}, 2B}(1)$ | $C_{\text{stage}, g=0}(1)$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `(1/4, 1/4)` | `32/6475` (`0.004942`) | `9/16` | `81/256` | `27/64` | `82688/6475` (`12.7703`) | `2752/259` (`10.6255`) | `1376/259` (`5.3127`) |
| `(1/4, 4/15)` | `1/372` (`0.002688`) | `11/20` | `121/400` | `33/80` | `164480/13113` (`12.5433`) | `4400/423` (`10.4019`) | `2200/423` (`5.2010`) |
| `16-digit approx` | `≈ 2.0101e-17` | `≈ 0.5480` | `≈ 0.3003` | `≈ 0.4089` | `≈ 12.4839` | `≈ 10.3328` | `≈ 5.1664` |

### Raw Scale ($B = 4$, payoffs in $\{-1, 0, 1, 4\}$)

| Profile | Exact Regret | $C_{\text{cycle}}(4)$ | $C_{\text{stage}, 2B}(4)$ | $C_{\text{stage}, g=0}(4)$ |
| :--- | :--- | :--- | :--- | :--- |
| `(1/4, 1/4)` | `128/6475` (`0.019768`) | `330752/6475` (`51.0814`) | `11008/259` (`42.5019`) | `5504/259` (`21.2510`) |
| `(1/4, 4/15)` | `1/93` (`0.010753`) | `657920/13113` (`50.1731`) | `17600/423` (`41.6076`) | `8800/423` (`20.8038`) |
| `16-digit approx` | `≈ 8.0402e-17` | `≈ 49.9354` | `≈ 41.3313` | `≈ 20.6657` |

---

## Exact $T_0(\varepsilon)$ and $\lambda_0(\varepsilon)$ Tables — Rescaled ($B = 1$)

### Profile 1: `(1/4, 1/4)` (`regret = 32/6475 ≈ 0.004942`)

| $\varepsilon$ | $T_0(\text{cycle})$ | $T_0(\text{stage } 2B)$ | $T_0(g = 0)$ | Exact $\lambda_0(\text{cycle})$ | $\delta_0(\text{cycle}) = 1 - \lambda_0$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `1/10` | `135` | `112` | `56` | `1231/165376` | `0.9925563564` |
| `1/20` | `284` | `236` | `118` | `1167/330752` | `0.9964716767` |
| `1/50` | `849` | `706` | `353` | `195/165376` | `0.9988208688` |
| `1/100` | `2525` | `2101` | `1051` | `131/330752` | `0.9996039329` |
| `1/200` | `220502` | `183467` | `91734` | `3/661504` | `0.9999954649` |
| `1/1000` | `N/A` | `N/A` | `N/A` | `N/A` | `N/A` |

### Profile 2: `(1/4, 4/15)` (`regret = 1/372 ≈ 0.002688`)

| $\varepsilon$ | $T_0(\text{cycle})$ | $T_0(\text{stage } 2B)$ | $T_0(g = 0)$ | Exact $\lambda_0(\text{cycle})$ | $\delta_0(\text{cycle}) = 1 - \lambda_0$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `1/10` | `129` | `107` | `54` | `25521/3289600` | `0.9922419139` |
| `1/20` | `266` | `220` | `110` | `1551/411200` | `0.9962281128` |
| `1/50` | `725` | `601` | `301` | `22701/16448000` | `0.9986198322` |
| `1/100` | `1716` | `1423` | `712` | `2397/4112000` | `0.9994170720` |
| `1/200` | `5426` | `4500` | `2250` | `6063/32896000` | `0.9998156919` |
| `1/1000` | `N/A` | `N/A` | `N/A` | `N/A` | `N/A` |

### Profile 3: 16-Digit Rational Approximation (`regret ≈ 2.0101e-17`)

| $\varepsilon$ | $T_0(\text{cycle})$ | $T_0(\text{stage } 2B)$ | $T_0(g = 0)$ | $\lambda_0(\text{cycle})$ *(exact `Fraction` in script)* | $\delta_0(\text{cycle}) = 1 - \lambda_0$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `1/10` | `125` | `104` | `52` | `≈ 8.010348e-03` | `0.9919896516` |
| `1/20` | `250` | `207` | `104` | `≈ 4.005174e-03` | `0.9959948258` |
| `1/50` | `625` | `517` | `259` | `≈ 1.602070e-03` | `0.9983979303` |
| `1/100` | `1249` | `1034` | `517` | `≈ 8.010348e-04` | `0.9991989652` |
| `1/200` | `2497` | `2067` | `1034` | `≈ 4.005174e-04` | `0.9995994826` |
| `1/1000` | `12484` | `10333` | `5167` | `≈ 8.010348e-05` | `0.9999198965` |

---

## Exact $T_0(\varepsilon)$ and $\lambda_0(\varepsilon)$ Tables — Raw ($B = 4$)

*(Note exact scale invariance: raw $B = 4$ at $\varepsilon$ equals rescaled $B = 1$ at $\varepsilon / 4$ — e.g., raw $\varepsilon = 1/50$ matches rescaled $\varepsilon = 1/200$.)*

| Profile | $\varepsilon = 1/10$ ($T_0$ / $\lambda_0$) | $\varepsilon = 1/20$ ($T_0$ / $\lambda_0$) | $\varepsilon = 1/50$ ($T_0$ / $\lambda_0$) | $\varepsilon \in \{1/100, 1/200, 1/1000\}$ |
| :--- | :--- | :--- | :--- | :--- |
| `(1/4, 1/4)` | `637` / `1039/661504` | `1690` / `783/1323008` | `220502` / `3/661504` | `N/A` (regret `128/6475 ≈ 0.019768`) |
| `(1/4, 4/15)` | `563` / `11703/6579200` | `1279` / `10293/13158400` | `5426` / `6063/32896000` | `N/A` (regret `1/93 ≈ 0.010753`) |
| `16-digit approx` | `500` / `≈ 2.0026e-03` | `999` / `≈ 1.0013e-03` | `2497` / `≈ 4.0052e-04` | `4994`, `9988`, `49936` (`λ₀ ≈ 2.003e-4, 1.001e-4, 2.003e-5`) |
