# A Note on the Multivariate Generalization of a Basic Simple Inequality

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasiliki Bitsouni and Nikolaos Gialelis, *"A note on the multivariate generalization of a basic simple inequality"* (`arXiv:2203.08313v2`).

## Formalization Notes

The notes below record minor statement discrepancies found while formalizing `BG2022_arXiv_v2.tex` (Vasiliki Bitsouni and Nikolaos Gialelis, *"A note on the multivariate generalization of a basic simple inequality"*, `arXiv:2203.08313v2`), together with verified counterexamples and the sharp statements formalized in Lean 4.

### 1. Section 2.2 (line 364): Partial-Fraction Exponents in the $y_0 > k_n$ Regime

- **Compiled text (`BG2022_arXiv_v2.tex`, line 364)**: After establishing the strict integral upper bound (2.8) and exact blow-up formula (2.13) for $y_0 > k_n$, item 2 states that setting $x_i \coloneqq (k_i / y_0) / (1 - k_i / y_0)$ yields (1.2) directly.
- **Note**: In (2.13), the exponents are $-B_i = -(-1)^{n+1} a_i(k)$, where $a_i(k) = \frac{\prod_{j \ne i} k_j}{\prod_{j \ne i} (k_j - k_i)}$. Under the change of variables $x_i = \frac{k_i / y_0}{1 - k_i / y_0}$, we have $1 - \frac{k_i}{y_0} = (1 + x_i)^{-1}$, so the base is $1 + x_i$, but the exponent is
  $$B_i = (-1)^{n+1} a_i(k) = (-1)^{n-1} (1 + x_i)^{n-1} a_i(x),$$
  which differs from $a_i(x)$ by the factor $(-1)^{n-1} (1 + x_i)^{n-1}$.
- **Formalized counterexample and sharp companion result (`Papers/arxiv_2203_08313/ODEDerivation.lean`)**:
  - `Papers.arxiv_2203_08313.upperEscape_exponent_mismatch_fin_two` explicitly evaluates $n = 2$, $k = (1, 2)$, $y_0 = 3$ ($x = (1/2, 2)$), showing $B = (-2, 1) \ne a(x) = (4/3, -1/3)$ and $\prod_{i=1}^2 (1 + x_i)^{a_i(x)} = (27/16)^{1/3} < \prod_{i=1}^2 (1 - k_i / y_0)^{-B_i} = 4/3 < \exp(\frac{1}{2} x_1 x_2) = \mathrm{e}^{1/2}$.
  - `Papers.arxiv_2203_08313.upperEscape_multivariateExp_relation` proves the exact exponent transformation $B_i = (-1)^{n-1} (1 + x_i)^{n-1} a_i(x)$, and `Papers.arxiv_2203_08313.upperEscape_companion_ineq` proves the resulting sharp companion inequality
    $$\prod_{i=1}^n (1 + x_i)^{(-1)^{n-1} (1 + x_i)^{n-1} a_i(x)} < \exp\!\left(\frac{1}{n} \prod_{i=1}^n x_i\right).$$
  - The main inequality (1.2) itself follows unconditionally from the $y_0 < 0$ regime (item 1 of Section 2.2, `ode_prod_one_add_rpow_multivariateExp_lt_exp`).

### 2. Section 4 (line 414): Typographical Symbol ${\tau_k}^{r_k}$ in the Exponent Numerator

- **Compiled text (`BG2022_arXiv_v2.tex`, line 414)**: The unnumbered display defining $a_{ij}$ for general weights $\tau_{ij}$ writes
  $$a_{ij} \coloneqq \frac{\left(\prod_{k \ne i} {\tau_k}^{r_k} \prod_{\ell=1}^{r_k} \tau_{k\ell}\right)\left(\prod_{\ell \ne j} \tau_{i\ell}\right)}{\left(\prod_{k \ne i} \prod_{\ell=1}^{r_k} (\tau_{k\ell} x_k - \tau_{ij} x_i)\right)\left(\prod_{\ell \ne j} (\tau_{i\ell} - \tau_{ij})\right)}.$$
- **Note**: Because $\tau$ is doubly indexed as $\tau_{k\ell}$, the factor ${\tau_k}^{r_k}$ in the numerator is a typographical slip for ${x_k}^{r_k}$, arising after cancelling $x_i^{r_i - 1}$ from the numerator $\prod_{(k, \ell) \ne (i, j)} (\tau_{k\ell} x_k)$ and denominator $\prod_{\ell \ne j} (\tau_{i\ell} x_i - \tau_{ij} x_i)$. This is confirmed on line 419, where specializing $\tau_{k\ell} = \ell$ produces $\prod_{k \ne i} r_k! {x_k}^{r_k}$.
- **Formalization (`Papers/arxiv_2203_08313/Repetitions.lean`)**: `Papers.arxiv_2203_08313.scaledMultivariateExp` uses `x k ^ r k` and `Papers.arxiv_2203_08313.scaledMultivariateExp_eq_multivariateExp` verifies its exact equality with `multivariateExp` on the flattened tuple $(\tau_{ij} x_i)_{i, j}$.

### 3. Section 4 (eq. (4.1), lines 415–420): Cross-Block Non-Collision Hypothesis for $\tau_{ij} = j$

- **Compiled text (`BG2022_arXiv_v2.tex`, lines 415–420)**: Specializing to $\tau_{ij} = j$ ($1 \le j \le r_i$), eq. (4.1) states that
  $$\prod_{i=1}^n \prod_{j=1}^{r_i} (1 + j x_i)^{a_{ij}} \le \exp\!\left(\frac{1}{m} \prod_{i=1}^n r_i! {x_i}^{r_i}\right)$$
  for all pairwise distinct nonnegative real numbers $x_1, \dots, x_n$, with equality only when some $x_i = 0$.
- **Note**: Even when $x_1, \dots, x_n \ge 0$ are pairwise distinct, distinct blocks can have colliding scaled products $\ell x_k = j x_i$ ($i \ne k$, $1 \le j \le r_i$, $1 \le \ell \le r_k$), causing the cross-block denominator factor $\prod_{k \ne i} \prod_{\ell=1}^{r_k} (\ell x_k - j x_i)$ of $a_{ij}$ to vanish.
- **Formalized counterexample and adjusted formulation (`Papers/arxiv_2203_08313/Repetitions.lean`)**:
  - For $n = 2$, $r = (2, 1)$, and $x = (1, 2)$, the entries of $x$ are pairwise distinct and positive, yet $1 \cdot x_2 = 2 \cdot x_1 = 2$. At $(i, j) = (1, 2)$ (0-indexed `i = 0`, `j = ⟨1, _⟩`), `repeated_collision_num_eq_two` and `repeated_collision_denom_eq_zero` show that the numerator of $a_{12}$ equals $2$ while its denominator vanishes; under totalized division $2 / 0 = 0$, `repeated_collision_exp_lt_prod` and `counterexample_repeated_collision` prove that the inequality reverses strictly: $\exp(4 / 3) < 16$.
  - `Papers.arxiv_2203_08313.forall_repeatedMultivariateExp_denom_ne_zero_iff` proves that the denominators of $a_{ij}$ are everywhere nonzero (for $r_i \ge 1$) if and only if $\ell x_k \ne j x_i$ for all $i \ne k$, $1 \le j \le r_i$, and $1 \le \ell \le r_k$. Adding this cross-block non-collision hypothesis yields the sharp strict inequality (`prod_one_add_repeated_rpow_lt_exp`), non-strict inequality (`prod_one_add_repeated_rpow_le_exp`), and equality characterization (`prod_one_add_repeated_rpow_eq_exp_iff`).

## Source & Attribution

- **Title**: *A note on the multivariate generalization of a basic simple inequality*
- **Author(s)**: Vasiliki Bitsouni, Nikolaos Gialelis
- **Copyright**: Copyright © 2022 Vasiliki Bitsouni, Nikolaos Gialelis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.08313 (`arXiv:2203.08313v2`); arXiv `math.CA` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

For pairwise distinct nonnegative real numbers $x_1, \dots, x_n$ ($n \ge 1$), define the Lagrange-type exponents

$$a_i = \frac{\prod_{j \ne i} x_j}{\prod_{j \ne i} (x_j - x_i)}.$$

The main theorem of Bitsouni and Gialelis generalizes the elementary inequality $1 + x \le \mathrm{e}^x$ to $n$ variables:

$$\prod_{i = 1}^n (1 + x_i)^{a_i} \le \exp\!\left(\frac{1}{n} \prod_{i = 1}^n x_i\right),$$

with strict inequality when all $x_i > 0$, and equality if and only if $x_i = 0$ for at least one index $i$.

All sections, definitions, intermediate lemmas, and main results of `BG2022_arXiv_v2.tex` (`arXiv:2203.08313v2`) are formalized in namespace `Papers.arxiv_2203_08313` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms. Three minor statement discrepancies in `arXiv:2203.08313v2` are documented with verified counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2203_08313.lean`](Papers/arxiv_2203_08313/) | All | Top-level entry point re-exporting all five formalization modules. |
| [`Straightforward.lean`](Papers/arxiv_2203_08313/Straightforward.lean) | Sections 1 & 3 | Basic inequality $1 + x \le \mathrm{e}^x$, multivariate exponents $a_i$, planar $\mathbb{R}^2$ non-extensibility examples, strict complete monotonicity of $f(x) = \ln(1 + x)/x$, higher-order mean value theorem for divided differences, and the direct analytic proof of the main inequality and its equality case. |
| [`ODEFlow.lean`](Papers/arxiv_2203_08313/ODEFlow.lean) | Section 2.1 (flow) | Autonomous scalar ODE $y' = y \prod_{i=1}^n (1 - y / k_i)$, maximal forward/backward existence times, smooth dependence on initial data, phase-line invariance across equilibria $0 < k_1 < \dots < k_n$, and global continuation on bounded equilibria-free intervals. |
| [`ODEBlowup.lean`](Papers/arxiv_2203_08313/ODEBlowup.lean) | Section 2.1 (blow-up) | Finite-time blow-up characterization via improper integrals and strict upper bounds for the escape time in the lower escape ($y_0 < 0$, odd/even $n$) and upper escape ($y_0 > k_n$) regimes. |
| [`ODEDerivation.lean`](Papers/arxiv_2203_08313/ODEDerivation.lean) | Section 2.2 | Polynomial partial-fraction decompositions, closed-form logarithmic blow-up time formulas, independent ODE proof of the multivariate exponential inequality (`ode_prod_one_add_rpow_multivariateExp_le_exp`), and analysis of the $y_0 > k_n$ regime. |
| [`Repetitions.lean`](Papers/arxiv_2203_08313/Repetitions.lean) | Section 4 | General $\tau_{ij}$-scaled repeated-entry inequality (`prod_one_add_scaled_rpow_le_exp`), collision counterexample and cross-block non-collision repair for $\tau_{ij} = j$ (`prod_one_add_repeated_rpow_le_exp`), and exact equality characterizations. |

## Key Formalized Results

- **Main Multivariate Exponential Inequality (Analytic Proof, Section 3)**:
  - `Papers.arxiv_2203_08313.isStrictlyCompletelyMonotoneOnIoi_logDiv`: $x \mapsto \ln(1 + x)/x$ is strictly completely monotone on $(0, \infty)$.
  - `Papers.arxiv_2203_08313.exists_mem_Ioo_dividedDiff_eq`: Cauchy–Popoviciu mean value theorem for $(n - 1)$-st divided differences.
  - `Papers.arxiv_2203_08313.prod_one_add_rpow_multivariateExp_lt_exp`, `prod_one_add_rpow_multivariateExp_le_exp`, `prod_one_add_rpow_multivariateExp_eq_exp_iff`: strict inequality for pairwise distinct positive entries, non-strict inequality for pairwise distinct nonnegative entries, and equality iff some entry vanishes.
- **Dynamical Systems & ODE Proof (Section 2)**:
  - `Papers.arxiv_2203_08313.maximalInterval_eq_univ_of_mem_Icc`: global existence on $[0, k_n]$ for $0 < k_1 < \dots < k_n$.
  - `Papers.arxiv_2203_08313.toReal_posMaxTime_eq_log_of_neg_odd`, `toReal_negMaxTime_eq_log_of_neg_even`, `toReal_negMaxTime_eq_log_of_gt_last`: closed-form logarithmic blow-up times.
  - `Papers.arxiv_2203_08313.ode_prod_one_add_rpow_multivariateExp_lt_exp`, `ode_prod_one_add_rpow_multivariateExp_le_exp`, `ode_prod_one_add_rpow_multivariateExp_eq_exp_iff`: independent ODE derivation of the main inequality and its equality characterization.
- **Repeated-Entry Generalizations (Section 4)**:
  - `Papers.arxiv_2203_08313.prod_one_add_scaled_rpow_le_exp`, `prod_one_add_scaled_rpow_eq_exp_iff`: $\tau_{ij}$-scaled repeated-entry inequality and equality criterion.
  - `Papers.arxiv_2203_08313.prod_one_add_repeated_rpow_le_exp`, `prod_one_add_repeated_rpow_eq_exp_iff`: linear multiplicity specialization $\tau_{ij} = j$ under cross-block non-collision $\ell x_k \ne j x_i$ ($i \ne k$).
