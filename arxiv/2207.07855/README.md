# Formalization of *Dynamics and Stability under Iterated Sanctions and Counter-sanctions* (`arXiv:2207.07855`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of Alexander Fradkov's preprint *Dynamics and Stability under Iterated Sanctions and Counter-sanctions* (`arXiv:2207.07855`, `2022-07-16` staged source in `main.tex`).

## Formalization Notes

This file documents five mathematical discrepancies observed in the compiled source `main.tex` (`arXiv:2207.07855`, `2022-07-16`) of Alexander Fradkov, *Dynamics and Stability under Iterated Sanctions and Counter-sanctions*, together with compiling Lean 4 counterexamples in `Papers/arxiv_2207_07855/Counterexamples.lean` on genuine carriers satisfying the paper's standing assumptions, and sharp amended theorems in `Deterministic.lean`, `Stochastic.lean`, `StochasticStability.lean`, and `StochasticAlmostSure.lean`.

---

### 1. Closed-Form Trajectory Formula in Equation (6)

- **Source location**: `main.tex`, Section 2, lines 156–166 (Eq. (6)).
- **Note**: For given initial conditions $x_0, x_1, y_0, y_1$ and total gain $q = \alpha\beta$, the preprint writes
  $$x_{2n} = \frac{q^n - 1}{q - 1}\frac{y_1 - y_0}{\beta}, \qquad x_{2n+1} = \frac{q^n - 1}{q - 1}\frac{x_1 - x_0}{\beta}, \qquad n = 1, 2, \dots$$
  Under the recurrence $x_{n+1} = x_n + \alpha(y_n - y_{n-1})$, $y_{n+1} = y_n + \beta(x_n - x_{n-1})$, this formula:
  1. omits the initial baseline $x_0$;
  2. omits the $(x_1 - x_0)$ geometric sum in $x_{2n}$ and the $\alpha(y_1 - y_0)$ geometric sum in $x_{2n+1}$;
  3. divides by $\beta$ instead of multiplying by $\alpha$ (which differs by a factor of $q = \alpha\beta$ even when $x_0 = x_1 = 0$);
  4. uses the exponent $q^n$ rather than $q^{n+1}$ in the $(x_1 - x_0)$ sum of $x_{2n+1}$; and
  5. requires $q \ne 1$ in the fraction $(q^n - 1)/(q - 1)$.
- **Compiling counterexamples**: `Papers.arxiv_2207_07855.counterexample_eq6` and `Papers.arxiv_2207_07855.counterexample_eq6_zero_x_init` (`Counterexamples.lean`). Taking $\alpha = 2 > 0$, $\beta = 2 > 0$ ($q = 4 \ne 1$) and $(x_0, x_1, y_0, y_1) = (0, 1, 0, 1)$, the recurrence gives $x_2 = 3$ and $x_3 = 7$, whereas Eq. (6) evaluates at $n = 1$ to $1/2$ for both $x_2$ and $x_3$. Even with $x_0 = x_1 = 0$, $y_0 = 0$, $y_1 = 1$, we get $x_2 = 2 \ne 1/2$ and $x_3 = 2 \ne 0$.
- **Amended formalization**: `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_even`, `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_odd`, `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_ne_one` (for $q \ne 1$), and `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_eq_one` (for $q = 1$) in `Deterministic.lean`:
  $$x_{2n} = x_0 + \Bigl(\sum_{k=0}^{n-1} q^k\Bigr)(x_1 - x_0) + \alpha\Bigl(\sum_{k=0}^{n-1} q^k\Bigr)(y_1 - y_0),$$
  $$x_{2n+1} = x_0 + \Bigl(\sum_{k=0}^{n} q^k\Bigr)(x_1 - x_0) + \alpha\Bigl(\sum_{k=0}^{n-1} q^k\Bigr)(y_1 - y_0),$$
  and symmetrically for $y_{2n}, y_{2n+1}$.

---

### 2. Comparison Between Averaged Gain $\bar q$ and Deterministic Gain $q$

- **Source location**: `main.tex`, Section 3, line 213.
- **Note**: The preprint states that "stability conditions for stochastic case are more strict since $\bar q > q$", where $q = \alpha\beta$ (line 147) and $\bar q = (\alpha^2 + \sigma_x^2)(\beta^2 + \sigma_y^2)$ (line 208). Because $q$ is linear in $\alpha\beta$ whereas $\bar q \ge (\alpha\beta)^2 = q^2$ is quadratic, the inequality $\bar q > q$ does not hold in general when $0 < q < 1$ and the variances are small.
- **Compiling counterexample**: `Papers.arxiv_2207_07855.counterexample_averagedGain_lt_totalGain` (`Counterexamples.lean`). For $\alpha = \beta = 1/2 > 0$ and symmetric Bernoulli errors of variance $\sigma_x^2 = \sigma_y^2 = 1/100 > 0$ on an infinite-product probability space, $q = 1/4$ while $\bar q = 676/10000 < 1/4 = q$.
- **Amended formalization**: `Papers.arxiv_2207_07855.totalGain_sq_le_averagedGain` ($\bar q \ge q^2$), `Papers.arxiv_2207_07855.totalGain_sq_lt_averagedGain` ($\bar q > q^2$ whenever $\alpha \ne 0$, $\beta \ne 0$, and $\sigma_x^2 + \sigma_y^2 > 0$), `Papers.arxiv_2207_07855.totalGain_lt_one_of_averagedGain_lt_one` ($\bar q < 1 \implies q < 1$ for $\alpha, \beta > 0$), and `Papers.arxiv_2207_07855.exists_deterministic_stable_stochastic_unstable` (showing that whenever $\sigma_x^2 + \sigma_y^2 > 0$, there exist $\alpha, \beta > 0$ with $q < 1 < \bar q$, so the stability condition $\bar q < 1$ is strictly more restrictive than $q < 1$).

---

### 3. Necessary Variance Condition for Stochastic Stability

- **Source location**: `main.tex`, Section 3, lines 214–215 and Section 4, line 229.
- **Note**: The preprint states that mean-square stability ($\bar q < 1$) "may be achieved in principle only under condition $(\sigma_x^2 + \sigma_y^2) < 1$". In fact, $\sigma_x^2 + \sigma_y^2 < 1$ is sufficient (by AM–GM, $\sigma_x^2 \sigma_y^2 \le (\frac{\sigma_x^2 + \sigma_y^2}{2})^2 < 1/4 < 1$), not necessary.
- **Compiling counterexample**: `Papers.arxiv_2207_07855.counterexample_variance_sum_ge_one_stable` (`Counterexamples.lean`). On an infinite-product probability space with independent symmetric Bernoulli errors taking values $\pm \sqrt{3}/2$, we have $\sigma_x^2 = \sigma_y^2 = 3/4 > 0$, so $\sigma_x^2 + \sigma_y^2 = 3/2 \ge 1$; yet choosing $\alpha = \beta = 1/4 > 0$ yields $\bar q = 169/256 < 1$ and mean-square convergence $E[v_n^2] \to 0$, $E[w_n^2] \to 0$ for every deterministic initial pair $(v_1, w_1)$.
- **Amended formalization**: `Papers.arxiv_2207_07855.exists_alpha_beta_averagedGain_lt_one_iff` (`Stochastic.lean`) establisheses the exact necessary and sufficient threshold
  $$(\exists \alpha > 0,\, \exists \beta > 0,\, \bar q < 1) \iff \sigma_x^2 \sigma_y^2 < 1,$$
  alongside the sufficient condition `Papers.arxiv_2207_07855.averagedGain_lt_one_of_sum_lt_one` ($\sigma_x^2 + \sigma_y^2 < 1$) and the unilateral stabilization threshold `Papers.arxiv_2207_07855.exists_alpha_averagedGain_lt_one_iff` ($\sigma_x^2(\beta^2 + \sigma_y^2) < 1$ for fixed $\beta > 0$).

---

### 4. Pairwise Uncorrelatedness Versus Mutual Independence in Section 3

- **Source location**: `main.tex`, Section 3, lines 199–209.
- **Note**: Line 199 states zero cross-correlation $E[\xi_n \eta_m] = 0$ (without assuming mutual independence across opponents and time) and uses this to obtain $E[v_{n+1}^2] = \bar q E[v_{n-1}^2]$ and $\bar q = (\alpha^2 + \sigma_x^2)(\beta^2 + \sigma_y^2)$. Uncorrelatedness alone does not determine fourth moments $E[\xi_n^2 \eta_{n-1}^2]$, mixed third moments $E[\xi_n \eta_{n-1}^2]$, or decoupling between $(v_{n-1}, w_{n-1})$ and $(\xi_n, \eta_{n-1})$. (Additionally, at time step $n \ge 2$, substitution of (7) yields $v_{n+1} = (\alpha + \xi_n)(\beta + \eta_{n-1})v_{n-1}$, involving $\eta_{n-1}$ rather than $\eta_n$ as written on line 202.)
- **Compiling counterexample**: `Papers.arxiv_2207_07855.counterexample_uncorrelated_insufficient` (`Counterexamples.lean`). Using a shared Bernoulli switch $\omega_{\mathrm{none}} \in \{-1, 1\}$ with $\xi_n = \frac{1 + \omega_{\mathrm{none}}}{2} \varepsilon_n$ and $\eta_n = \frac{1 - \omega_{\mathrm{none}}}{2} \delta_n$ (for i.i.d. Rademacher $\varepsilon_n, \delta_n$), every error has mean $0$ and variance $1/2$, $E[\xi_n \eta_m] = 0$ for all $m, n$, and $E[\xi_m \xi_n] = E[\eta_m \eta_n] = 0$ for all $m \ne n$; yet for $\alpha = \beta = 1$ and $(v_1, w_1) = (1, 0)$, $E[v_3^2] = 2 \ne 9/4 = \bar q E[v_1^2]$.
- **Amended formalization**: `StochasticStability.lean` assumes mutual independence of the noise family `Papers.arxiv_2207_07855.stochasticNoiseFamily ξ η` (and independence from initial random increments via `Papers.arxiv_2207_07855.stochasticStateNoiseFamily` when $(v_1, w_1)$ is random) to prove `Papers.arxiv_2207_07855.integral_sq_twoStep_of_isStochasticIncrementSystem` and `Papers.arxiv_2207_07855.meanSquare_stability_iff`.

---

### 5. Unconditional Probability-One Divergence Under Unilateral Gain Escalation

- **Source location**: `main.tex`, Section 4, line 224.
- **Note**: Line 224 states that if one opponent increases its gain unlimitedly without coordination, instability occurs "in stochastic case in mean square and with probability one". While mean-square divergence holds unconditionally whenever $\beta > 0$ (`Papers.arxiv_2207_07855.exists_alpha_one_lt_averagedGain`), probability-one divergence can fail if the fixed opponent's randomized gain $\beta + \eta_n$ hits $0$ with positive probability.
- **Compiling counterexample**: `Papers.arxiv_2207_07855.counterexample_unconditional_ae_instability` (`Counterexamples.lean`). Taking $\beta = 1$, i.i.d. $\xi_n \in \{-1/2, 1/2\}$ ($\sigma_x^2 = 1/4$), and i.i.d. $\eta_n \in \{-1, 1\}$ ($\sigma_y^2 = 1$), we have $\bar q = 2(\alpha^2 + 1/4) > 1$ and mean-square divergence for every $\alpha > 1/2$; yet because $P(\beta + \eta_n = 0) = 1/2 > 0$ independently across $n$, trajectories hit $0$ in finite time and converge to $(0, 0)$ almost surely for every $\alpha > 0$.
- **Amended formalization**: `Papers.arxiv_2207_07855.ae_tendsto_atTop_of_log_integral_pos`, `Papers.arxiv_2207_07855.ae_tendsto_abs_atTop_of_log_integral_pos`, and `Papers.arxiv_2207_07855.exists_alpha_ae_and_meanSquare_divergence_of_bounded_noise` (`StochasticAlmostSure.lean`) prove almost-sure divergence via Kolmogorov's strong law of large numbers under the sharp i.i.d. non-vanishing and log-integrability conditions ($\alpha + \xi_1 \ne 0$ a.s., $\beta + \eta_1 \ne 0$ a.s., $\log |\alpha + \xi_1|, \log |\beta + \eta_1| \in L^1$, and $E[\log |\alpha + \xi_1|] + E[\log |\beta + \eta_1|] > 0$, guaranteed for all sufficiently large $\alpha$ when $|\xi_1|$ is bounded a.s. and $\log |\beta + \eta_1| \in L^1$).

---

### Minor Typesetting Notes

Three typographical slips in `main.tex` are noted for completeness without mathematical ambiguity:
- Line 199: "mean square stability of (6)" refers to system (7).
- Line 204: the second factor in $\bar q = E(\alpha^2 + 2\alpha\xi_n + \xi_n^2)(\beta^2 + 2\beta\xi_n + \xi_n^2)$ prints $\xi_n$ in place of $\eta_n$ (or $\eta_{n-1}$).
- Line 208 (Eq. (8)): prints $\beta_y^2$ in place of $\beta^2$.

## Source & Attribution

- **Title**: *Dynamics and Stability under Iterated Sanctions and Counter-sanctions*
- **Author(s)**: Alexander Fradkov
- **Source**: https://arxiv.org/abs/2207.07855 (`arXiv:2207.07855v1`, `2022-07-16`)
- **Copyright**: Copyright © 2022 Alexander Fradkov (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided without warranties (see Section 5 of CC BY 4.0).
- **Modifications**: AI-generated Lean 4 formalization (`Papers/arxiv_2207_07855.lean`, `Papers/arxiv_2207_07855/*.lean`, and `README.md`) adapted from the source preprint; no endorsement by the original author is implied.

## Scope & Repaired Statements

- **Scope**: Formalizes every mathematical model, stability criterion, closed-form trajectory identity, measure-zero boundary property, and qualitative strategy conclusion in Sections 1–4 of the compiled preprint (`main.tex`) inside `namespace Papers.arxiv_2207_07855`.
- **Amended Statements & Counterexamples**: Five statements in the compiled preprint require sharper hypotheses or corrected formulas under the paper's standing assumptions (specifically Eq. (6), the gain inequality $\bar q > q$, the variance condition $\sigma_x^2 + \sigma_y^2 < 1$, pairwise uncorrelatedness vs. mutual independence in Section 3, and unconditional probability-one divergence in Section 4). Each discrepancy is documented in [Formalization Notes](#formalization-notes), witnessed by compiling counterexamples on genuine carriers in `Counterexamples.lean`, and proved in sharp amended form in `Deterministic.lean`, `Stochastic.lean`, `StochasticStability.lean`, and `StochasticAlmostSure.lean`.

## Source Correspondence

| Source Section & Items (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Eqs. (1)–(2) (lines 72–95): continuous & forward-Euler Osipov–Lanchester combat models | `Papers.arxiv_2207_07855.OsipovLanchester` | `Papers.arxiv_2207_07855.IsOsipovLanchesterODE`, `Papers.arxiv_2207_07855.osipovLanchesterODE_squareLaw`, `Papers.arxiv_2207_07855.isOsipovLanchesterODE_sol`, `Papers.arxiv_2207_07855.eq_osipovLanchesterODE_sol`, `Papers.arxiv_2207_07855.IsOsipovLanchesterDiscrete`, `Papers.arxiv_2207_07855.eulerQuotient_iff_isOsipovLanchesterDiscrete` |
| Section 2, Eqs. (3)–(5), stability ($q < 1$), divergence ($q > 1$), boundary ($q = 1$), strategy notes (lines 96–153) | `Papers.arxiv_2207_07855.Deterministic` | `Papers.arxiv_2207_07855.totalGain`, `Papers.arxiv_2207_07855.IsSanctionsSystem`, `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`, `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem`, `Papers.arxiv_2207_07855.deterministic_asymptotic_stability_iff`, `Papers.arxiv_2207_07855.tendsto_atTop_of_one_lt_totalGain`, `Papers.arxiv_2207_07855.lyapunovStable_of_totalGain_eq_one`, `Papers.arxiv_2207_07855.volume_totalGain_eq_one` |
| Section 2, Eq. (6) & cumulative limits (lines 154–171) | `Papers.arxiv_2207_07855.Deterministic`, `Counterexamples` | `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_even`, `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_odd`, `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_ne_one`, `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_eq_one`, `Papers.arxiv_2207_07855.sanctionsSystem_tendsto_of_totalGain_lt_one`, `Papers.arxiv_2207_07855.counterexample_eq6` |
| Section 3, Eqs. (7)–(8), averaged gain $\bar q$, gain comparison, variance threshold (lines 172–216) | `Papers.arxiv_2207_07855.Stochastic`, `Counterexamples` | `Papers.arxiv_2207_07855.IsStochasticIncrementSystem`, `Papers.arxiv_2207_07855.averagedGain`, `Papers.arxiv_2207_07855.totalGain_sq_le_averagedGain`, `Papers.arxiv_2207_07855.exists_alpha_beta_averagedGain_lt_one_iff`, `Papers.arxiv_2207_07855.counterexample_averagedGain_lt_totalGain`, `Papers.arxiv_2207_07855.counterexample_variance_sum_ge_one_stable` |
| Section 3, mean-square stability ($\bar q < 1$), divergence ($\bar q > 1$), boundary ($\bar q = 1$) (lines 199–216) | `Papers.arxiv_2207_07855.StochasticStability`, `Counterexamples` | `Papers.arxiv_2207_07855.integral_sq_add_mul_add_eq_averagedGain`, `Papers.arxiv_2207_07855.integral_sq_twoStep_of_isStochasticIncrementSystem`, `Papers.arxiv_2207_07855.meanSquare_stability_iff`, `Papers.arxiv_2207_07855.meanSquare_periodic_two_of_averagedGain_eq_one`, `Papers.arxiv_2207_07855.meanSquare_lyapunovStable_of_averagedGain_eq_one`, `Papers.arxiv_2207_07855.volume_averagedGain_eq_one`, `Papers.arxiv_2207_07855.counterexample_uncorrelated_insufficient` |
| Section 4, unilateral gain escalation & probability-one divergence (lines 217–231) | `Papers.arxiv_2207_07855.StochasticAlmostSure`, `Counterexamples` | `Papers.arxiv_2207_07855.ae_tendsto_atTop_of_log_integral_pos`, `Papers.arxiv_2207_07855.ae_tendsto_abs_atTop_of_log_integral_pos`, `Papers.arxiv_2207_07855.exists_alpha_ae_and_meanSquare_divergence_of_bounded_noise`, `Papers.arxiv_2207_07855.exists_beta_ae_and_meanSquare_divergence_of_bounded_noise`, `Papers.arxiv_2207_07855.counterexample_unconditional_ae_instability` |
| Concrete infinite-product probability realizations (stable, boundary, unstable, separating regimes) | `Papers.arxiv_2207_07855.CanonicalModel` | `Papers.arxiv_2207_07855.canonicalNoiseMeasure`, `Papers.arxiv_2207_07855.canonicalXi`, `Papers.arxiv_2207_07855.canonicalEta`, `Papers.arxiv_2207_07855.canonical_stable_regime`, `Papers.arxiv_2207_07855.canonical_boundary_regime`, `Papers.arxiv_2207_07855.canonical_unstable_regime`, `Papers.arxiv_2207_07855.canonical_deterministic_stable_stochastic_unstable_regime` |

## Building & Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
```
