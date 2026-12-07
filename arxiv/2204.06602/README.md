# An inequality for completely monotone functions (`arXiv:2204.06602v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor typographical and $n = 1$ boundary discrepancies encountered while formalizing the compiled LaTeX source `BG2022_arXiv.tex` of Vasiliki Bitsouni, Nikolaos Gialelis, and Dan-Stefan Marinescu, *"An inequality for completely monotone functions"* (`arXiv:2204.06602v1`).

### 1. Missing Minus Sign in the Exponent of Example 2(ii)

- **Source location**: Section 4 (*Examples and corollaries*), Item 2(ii), `BG2022_arXiv.tex:233`.
- **Published formula**: For $f(x) = (\alpha + \beta x)^{-\gamma}$ with $\alpha, \beta, \gamma \in (0, \infty)$ and $n \in \mathbb{N} = \{1, 2, \dots\}$, the preprint prints
  $$\lim_{x \to 0^+} f^{(n-1)}(x) = \alpha^{\gamma + n - 1}\beta^{n-1}\binom{-\gamma}{n-1}(n-1)!, \qquad 0 < \sum_{i=1}^n \frac{f(x_i)}{\prod_{j \ne i}(x_j - x_i)} < \alpha^{\gamma + n - 1}\beta^{n-1}\binom{\gamma + n - 2}{n-1}.$$
- **Actual value and formalization**: Differentiating $(\alpha + \beta x)^{-\gamma}$ $(n-1)$ times gives $f^{(n-1)}(x) = \beta^{n-1}\binom{-\gamma}{n-1}(n-1)!(\alpha + \beta x)^{-(\gamma + n - 1)}$, so the power of $\alpha$ at $x \to 0^+$ and in the upper bound carries a negative exponent:
  $$\lim_{x \to 0^+} f^{(n-1)}(x) = \alpha^{-(\gamma + n - 1)}\beta^{n-1}\binom{-\gamma}{n-1}(n-1)!, \qquad 0 < \sum_{i=1}^n \frac{f(x_i)}{\prod_{j \ne i}(x_j - x_i)} < \alpha^{-(\gamma + n - 1)}\beta^{n-1}\binom{\gamma + n - 2}{n-1}.$$
  This corrected formula is formalized in `tendsto_iteratedDeriv_add_mul_rpow_neg_nhdsGT_zero` and `altDividedDiffSum_add_mul_rpow_neg_bounds` (`Papers/arxiv_2204_06602/Examples.lean`).
- **Counterexample (`erratum_rpow_exponent_counterexample`)**: Taking $\alpha = 1/2$, $\beta = 1$, $\gamma = 1$, $n = 1$, and $x_1 = 1/4$ gives $f(x_1) = 4/3$, whereas $\alpha^{\gamma + n - 1}\beta^{n-1}\binom{\gamma + n - 2}{n-1} = (1/2)^1 \cdot 1 \cdot 1 = 1/2 < 4/3$.

### 2. Sign in the $x \to 0^+$ Derivative Limit of $f(x) = \ln(1+x)/x$

- **Source location**: Section 4 (*Examples and corollaries*), Eq. (4), `BG2022_arXiv.tex:212`.
- **Published formula**: For $f(x) = \ln(1+x)/x$ and $n \in \mathbb{N} = \{1, 2, \dots\}$, the preprint writes
  $$\lim_{x \to 0^+} f^{(n-1)}(x) = \frac{(-1)^n (n-1)!}{n}.$$
- **Actual value and formalization**: Since $f(x) = \int_0^1 (1 + xt)^{-1}\,\mathrm{d}t$, differentiating $(n-1)$ times yields
  $$\lim_{x \to 0^+} f^{(n-1)}(x) = \frac{(-1)^{n-1}(n-1)!}{n}$$
  (for instance, at $n = 1$, $\lim_{x \to 0^+} \ln(1+x)/x = 1 \ne -1$). Notice that substituting the true sign $(-1)^{n-1}$ into Proposition 1(2), Eq. (3), produces the exact upper bound $1/n$ stated by the authors on line 214. Formalized in `tendsto_iteratedDeriv_log_one_add_div_nhdsGT_zero` (`Papers/arxiv_2204_06602/LogInequality.lean`).

### 3. $n = 1$ Boundary Cases in Theorem 1, Proposition 1(2), and Example 1(ii)

- **Source locations**:
  1. Section 2, Theorem 1, `BG2022_arXiv.tex:185`: when $n = 1$, $m = M = x_1$, so the open interval $(m, M)$ is empty (`erratum_fin_one_empty_open_interval` in `Examples.lean`). The theorem holds for $n \ge 2$ with $x_0 \in (m, M)$ (`dividedDiff_mean_value` in `MainTheorem.lean`), and for $n = 1$ with $x_0 = x_1 \in [m, M]$ (`dividedDiff_mean_value_fin_one`).
  2. Section 1 (proved in Section 3), Proposition 1(2), Eq. (3), `BG2022_arXiv.tex:162`: for strictly completely monotone $f$, strict inequality holds at all $(a, b) \in [0, m] \times [M, \infty]$ whenever $n \ge 2$ (`altDividedDiffSum_strict_bounds_of_strictlyCompletelyIncreasing` and `altDividedDiffSum_strict_bounds_of_strictlyCompletelyDecreasing` in `MainTheorem.lean`); when $n = 1$ and $a = m = x_1$ or $b = M = x_1$, equality holds at that endpoint because $f(x_1) = f(m) = f(M)$.
  3. Section 4, Example 1(ii), `BG2022_arXiv.tex:228`: for $f(x) = \ln(\beta(x+\alpha)/(\alpha(x+\beta)))$ with $0 < \alpha < \beta$, the preprint writes $\lim_{x \to \infty} f^{(n-1)}(x) = 0$ for all $n \in \mathbb{N} = \{1, 2, \dots\}$. At $n = 1$ ($n - 1 = 0$), $\lim_{x \to \infty} f(x) = \ln(\beta/\alpha) \ne 0$ (`erratum_log_ratio_top_limit_fin_one` in `Examples.lean`), whereas $\lim_{x \to \infty} f^{(n)}(x) = 0$ holds for all $n \ge 1$ (`tendsto_iteratedDeriv_log_ratio_atTop`), so $\lim_{x \to \infty} f^{(n-1)}(x) = 0$ holds for all $n \ge 2$ as used in the subsequent inequality on line 228.

## Source & Attribution

- **Title**: *An inequality for completely monotone functions*
- **Author(s)**: Vasiliki Bitsouni, Nikolaos Gialelis, Dan-Stefan Marinescu
- **Copyright**: Copyright © 2022 Vasiliki Bitsouni, Nikolaos Gialelis, Dan-Stefan Marinescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06602 (`arXiv:2204.06602v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Vasiliki Bitsouni, Nikolaos Gialelis, and Dan-Stefan Marinescu, *"An inequality for completely monotone functions"* (`arXiv:2204.06602v1`, compiled source `BG2022_arXiv.tex`). All declarations live inside `namespace Papers.arxiv_2204_06602`.

The formalization covers every definition, theorem, proposition, inequality, and parametric example in the paper:

1. **Complete monotonicity on $(0, \infty)$** (`Defs.lean`): Definition 1 defining completely increasing, strictly completely increasing, completely decreasing, strictly completely decreasing, and (strictly) completely monotone smooth functions on $(0, \infty)$, together with canonical bridges to `TauCeti.IsCompletelyMonotoneOnIoi` and `TauCeti.IsBernsteinFunction`.
2. **Cauchy–Popoviciu mean-value theorem and the main inequality** (`MainTheorem.lean`): Theorem 1 for divided differences of functions in $C([m, M]; \mathbb{R}) \cap C^{n-1}((m, M); \mathbb{R})$, extended-real (`EReal`) endpoint limits $f^{(n-1)}(0^+)$ and $f^{(n-1)}(\infty)$ (Proposition 1(1), Eq. (2)), and two-sided non-strict and strict bounds on the alternating divided-difference sum (Proposition 1(2), Eq. (3)).
3. **Logarithmic quotient and multivariate exponential inequality** (`LogInequality.lean`): the constant-function divided-difference vanishing identity ($n \ge 2$), the integral representation and strict complete monotonicity of $f(x) = \ln(1 + x)/x$ with endpoint limits (Eq. (4)), and the multivariate inequality (Eq. (1))
   $$\prod_{i=1}^n (1 + x_i)^{a_i} \le \exp\!\left(\frac{1}{n}\prod_{i=1}^n x_i\right), \qquad a_i := \frac{\prod_{j \ne i} x_j}{\prod_{j \ne i} (x_j - x_i)},$$
   for pairwise distinct $x_1, \dots, x_n \ge 0$ ($n \ge 1$), with equality if and only if some $x_i = 0$.
4. **Section 4 parametric examples and formalization notes verification** (`Examples.lean`): complete monotonicity, endpoint derivative limits, and strict two-sided divided-difference bounds for $x/(\alpha + x)$ ($\alpha > 0$), $\ln(\beta(x+\alpha)/(\alpha(x+\beta)))$ ($0 < \alpha < \beta$), $\mathrm{e}^{-\alpha x}$ ($\alpha > 0$), and $(\alpha + \beta x)^{-\gamma}$ ($\alpha, \beta, \gamma > 0$), plus compiling counterexamples for three minor preprint slips documented in `## Formalization Notes`.

## Scope

- **Natural-number convention**: Throughout the paper, $\mathbb{N} = \{1, 2, 3, \dots\}$; in Lean (`0 ∈ ℕ`), positive-integer assumptions appear explicitly as `1 ≤ n` or `2 ≤ n` as appropriate.
- **Discrepancies**: Minor typographical and $n = 1$ boundary discrepancies in `BG2022_arXiv.tex` are documented with compiling counterexamples in `## Formalization Notes`.

## Module Structure

- [Papers/arxiv_2204_06602.lean](Papers/arxiv_2204_06602/): root module re-exporting all submodules.
- [Papers/arxiv_2204_06602/Defs.lean](Papers/arxiv_2204_06602/Defs.lean): Definition 1, canonical bridges to `TauCeti`, alternating divided-difference sum `altDividedDiffSum`, and `EReal` endpoint limits `derivZeroLim`, `derivTopLim`, `derivExtVal`.
- [Papers/arxiv_2204_06602/MainTheorem.lean](Papers/arxiv_2204_06602/MainTheorem.lean): Theorem 1 and Proposition 1 (Eqs. (2) and (3)).
- [Papers/arxiv_2204_06602/LogInequality.lean](Papers/arxiv_2204_06602/LogInequality.lean): constant function identity, $f(x) = \ln(1+x)/x$ (Eq. (4)), and multivariate exponential inequality (Eq. (1)).
- [Papers/arxiv_2204_06602/Examples.lean](Papers/arxiv_2204_06602/Examples.lean): Section 4 examples 1(i), 1(ii), 2(i), 2(ii) and compiling formalization notes counterexamples.
- `## Formalization Notes`: formalization notes on typographical and $n = 1$ boundary discrepancies in `arXiv:2204.06602v1`.

## Source-to-Lean Correspondence

| Paper reference (`BG2022_arXiv.tex`) | Lean declaration (`Papers.arxiv_2204_06602`) |
|:--- |:--- |
| Section 1, Eq. (1), lines 135–142 | `lagrangeZeroWeight`, `prod_one_add_rpow_lt_exp_of_pos`, `prod_one_add_rpow_eq_exp_of_exists_zero`, `prod_one_add_rpow_le_exp`, `prod_one_add_rpow_eq_exp_iff` |
| Section 2, Definition 1, lines 173–179 | `IsCompletelyIncreasingOnIoi`, `IsStrictlyCompletelyIncreasingOnIoi`, `IsCompletelyDecreasingOnIoi`, `IsStrictlyCompletelyDecreasingOnIoi`, `IsCompletelyMonotonePaper`, `IsStrictlyCompletelyMonotonePaper` |
| Section 2, Theorem 1, lines 183–186 | `dividedDiff_mean_value`, `dividedDiff_mean_value_of_contDiffOn`, `dividedDiff_mean_value_fin_one` |
| Section 1 (proved in Section 3), Proposition 1(1), Eq. (2), lines 149–153 | `tendsto_iteratedDeriv_ereal_endpoints`, `derivZeroLim_eq_of_tendsto`, `derivTopLim_eq_of_tendsto` |
| Section 1 (proved in Section 3), Proposition 1(2), Eq. (3), lines 154–163 | `altDividedDiffSum_bounds_of_completelyIncreasing`, `altDividedDiffSum_strict_bounds_of_strictlyCompletelyIncreasing`, `altDividedDiffSum_bounds_of_completelyDecreasing`, `altDividedDiffSum_strict_bounds_of_strictlyCompletelyDecreasing` |
| Section 4, constant $f(x) = 1$, line 207 | `isCompletelyIncreasingOnIoi_one`, `isCompletelyDecreasingOnIoi_one`, `altDividedDiffSum_one_eq_zero` |
| Section 4, $f(x) = \ln(1+x)/x$, Eq. (4), lines 209–215 | `log_one_add_div_eq_integral`, `iteratedDeriv_log_one_add_div_eq_integral`, `isStrictlyCompletelyDecreasingOnIoi_log_one_add_div`, `tendsto_iteratedDeriv_log_one_add_div_nhdsGT_zero`, `tendsto_iteratedDeriv_log_one_add_div_atTop`, `zero_lt_altDividedDiffSum_log_one_add_div_lt` |
| Section 4, Example 1(i): $x / (\alpha + x)$, lines 226–227 | `iteratedDeriv_div_add`, `isStrictlyCompletelyIncreasingOnIoi_div_add`, `tendsto_iteratedDeriv_div_add_nhdsGT_zero`, `tendsto_iteratedDeriv_div_add_atTop`, `altDividedDiffSum_div_add_bounds` |
| Section 4, Example 1(ii): $\ln(\beta(x+\alpha)/(\alpha(x+\beta)))$, line 228 | `iteratedDeriv_log_ratio`, `isStrictlyCompletelyIncreasingOnIoi_log_ratio`, `tendsto_iteratedDeriv_log_ratio_nhdsGT_zero`, `tendsto_iteratedDeriv_log_ratio_atTop`, `altDividedDiffSum_log_ratio_bounds` |
| Section 4, Example 2(i): $\mathrm{e}^{-\alpha x}$, line 232 | `isStrictlyCompletelyDecreasingOnIoi_exp_neg_mul`, `tendsto_iteratedDeriv_exp_neg_mul_nhdsGT_zero`, `tendsto_iteratedDeriv_exp_neg_mul_atTop`, `altDividedDiffSum_exp_neg_mul_bounds` |
| Section 4, Example 2(ii): $(\alpha + \beta x)^{-\gamma}$, line 233 | `iteratedDeriv_add_mul_rpow_neg`, `isStrictlyCompletelyDecreasingOnIoi_add_mul_rpow_neg`, `tendsto_iteratedDeriv_add_mul_rpow_neg_nhdsGT_zero`, `tendsto_iteratedDeriv_add_mul_rpow_neg_atTop`, `altDividedDiffSum_add_mul_rpow_neg_bounds` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2204_06602
lake exe axioms --module Papers.arxiv_2204_06602
```
