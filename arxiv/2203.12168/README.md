# Averages of Exponential Twists of the von Mangoldt Function (`arXiv:2203.12168v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiumin Ren and Wei Zhang, *"Averages of exponential twists of the von Mangoldt function"*, `arXiv:2203.12168v1` (`arXiv:2203.12168`).

## Formalization Notes

Source paper: Xiumin Ren and Wei Zhang, *"Averages of exponential twists of the von Mangoldt function"*, `arXiv:2203.12168v1` (`arXiv:2203.12168`, DOI: `10.1017/S0004972722000430`, *Bull. Aust. Math. Soc.* 2022).

- **Dyadic high-ordinate endpoint term ($x^{(A - 1)/2}$)**: In Section 2 of the source paper (`main.tex`, lines 257–263), the dyadic sum over high-ordinate zeros $4(1 + \theta \pi k |\alpha| (2x)^\theta) \le |\gamma| \le x$ evaluates $T_1^{A(\sigma)(1 - \sigma) - 1} x^\sigma$ only at the lower cutoff $T_1 \asymp k x^\theta$ across all $\sigma \in [1/2, \sigma_0]$. However, near $\sigma = 1/2$ the exponent $A(1 - \sigma) - 1$ equals $A/2 - 1 \ge 0$ whenever $A \ge 2$ (strictly positive for Huxley's $A = 12/5$), so $T_1^{A/2 - 1} x^{1/2}$ is maximized at the upper dyadic endpoint $T_1 = x$, giving $x^{(A - 1)/2}$ rather than $x^{1/2}$. In `Papers/arxiv_2203_12168/ZeroDensitySums.lean`, both `exists_high_ordinate_zero_sum_le` and `exists_combined_ordinate_zero_sum_le` retain this exact $x^{(A - 1)/2}$ term. For $2 \le A \le 12/5$ and $1 \le k < x^{1/A - \theta - \varepsilon}$, we have $x^{(A - 1)/2} \le k^{-1/2} x^{1 - \theta/2} x^{-11/120}$, so the term is strictly dominated by the main sub-exponential bound and both Theorem 1.1 and Theorem 1.2 hold verbatim.

## Source & Attribution

- **Title**: *Averages of exponential twists of the von Mangoldt function*
- **Author(s)**: Xiumin Ren, Wei Zhang
- **Copyright**: Copyright © 2022 Xiumin Ren, Wei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12168 (`arXiv:2203.12168`, `arXiv:2203.12168v1`); DOI: https://doi.org/10.1017/S0004972722000430; *Bull. Aust. Math. Soc.* 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Lemma 2.1 and Section 2 estimates**: Formalizes Lemma 2.1 (`norm_integral_mul_stdExp_le_of_deriv_ge`, `norm_integral_mul_stdExp_le_of_deriv2_ge`, `norm_integral_mul_stdExp_le_of_deriv2_ge_of_inv_monotoneOn`), the explicit-formula decomposition Eq. (2.1) (`exists_vinogradovTwistSum_explicit_decomp`), the oscillatory bounds Eq. (2.2) (`norm_integral_stdExp_rpow_le`) and Eq. (2.3) (`norm_integral_cpow_sub_one_mul_stdExp_le_triv`), and the zero-moment estimates combining Huxley's $A = 12/5$ zero-density bound (`RiemannZeta.exists_hasZeroDensityBound_twelve_fifths`) with the Korobov–Vinogradov zero-free region (`RiemannZeta.exists_korobov_vinogradov_zero_free_region`).
- **Theorem 1.1**: Formalizes unconditional **Theorem 1.1** (`exists_vinogradovTwistSum_le`, plus the sharper Korobov–Vinogradov saving `exists_vinogradovTwistSum_le_korobov`) for $0 < \theta < 5/12$ and $1 \le k < x^{5/12 - \theta - \varepsilon}$, along with joint non-vacuity and sharpness theorems (`admissible_params_witness`, `not_exists_vinogradovTwistSum_zero_alpha_le`, `not_exists_vinogradovTwistSum_zero_theta_le`).
- **Theorem 1.2**: Formalizes **Theorem 1.2** (`exists_vinogradovTwistSum_le_of_logDensityHypothesis`) for $0 < \theta < 1/2$ and $1 \le k < x^{1/2 - \theta - \varepsilon}$ under the explicit logarithmic Density Hypothesis Eq. (1.3), formalized as `RiemannZeta.LogDensityHypothesis` ($\exists B > 0,\ N(\sigma, T) \ll T^{2(1-\sigma)} (\log T)^B$ for $\sigma \ge 1/2$, $T \ge 2$), together with the explicit `RiemannHypothesis` corollary `exists_vinogradovTwistSum_le_lt_half_of_rh`.

All declarations reside inside `namespace Papers.arxiv_2203_12168`, depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and use upstream carriers `ArithmeticFunction.vonMangoldt`, `Chebyshev.psi`, `CircleMethod.stdExp`, `RiemannZeta.zetaZerosInBox`, `RiemannZeta.zetaZeroCount`, `RiemannZeta.HasZeroDensityBound`, and `RiemannZeta.LogDensityHypothesis`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2203_12168/Defs.lean` | Definition of Vinogradov's exponential twist sum `vinogradovTwistSum` ($S(k, x, \theta) = \sum_{x < n \le 2x} \Lambda(n)\,e(k \alpha n^\theta)$), dyadic index characterization, degenerate evaluations, Chebyshev upper bounds, and nonvanishing at $x = 2$. |
| `Papers/arxiv_2203_12168/OscillatoryIntegral.lean` | First- and second-derivative oscillatory integral estimates (Lemma 2.1), main-term substitution and bound (Eq. (2.2)), zero-mode phase `zeroModePhase` and trivial bound (Eq. (2.3)), and piecewise low/high-ordinate zero-mode bounds. |
| `Papers/arxiv_2203_12168/ExplicitDecomposition.lean` | Stationary-phase cutoff `zeroCutoff`, exact Abel summation via `Chebyshev.psi`, truncated explicit-formula decomposition (Eq. (2.1)) for $1 \le T \le x$ and at $T = x$, and the low/high-ordinate zero-sum split. |
| `Papers/arxiv_2203_12168/ZeroDensitySums.lean` | Exponent `zeroDensityExponent` ($g(\sigma)$), exact Fubini / Stieltjes zero-moment identity and upper bound, weighted low-ordinate and dyadic high-ordinate zero-sum bounds, and Korobov–Vinogradov sub-exponential saving under `RiemannZeta.HasZeroDensityBound`. |
| `Papers/arxiv_2203_12168/MainResults.lean` | Unified zero-density bound `exists_vinogradovTwistSum_le_of_hasZeroDensityBound`, sharper Korobov–Vinogradov bound `exists_vinogradovTwistSum_le_korobov`, Theorem 1.1 (`exists_vinogradovTwistSum_le`), Theorem 1.2 (`exists_vinogradovTwistSum_le_of_logDensityHypothesis`), conditional `RiemannHypothesis` corollary `exists_vinogradovTwistSum_le_lt_half_of_rh`, and joint non-vacuity and sharpness theorems (`admissible_params_witness`, `not_exists_vinogradovTwistSum_zero_alpha_le`, `not_exists_vinogradovTwistSum_zero_theta_le`). |

## Supporting Shared Modules Added

- `PaperLib/NumberTheory/RiemannHypothesis/ZeroDensity.lean`: two-parameter zero-density bounds `RiemannZeta.HasZeroDensityBound`, open-conjecture predicates `RiemannZeta.LogDensityHypothesis` and `RiemannZeta.DensityHypothesis`, structural equivalences, Huxley's unconditional $A = 12/5$ witness, and critical-line sharpness refutations.
- `PaperLib/NumberTheory/LFunctions/KorobovZeroFree.lean`: unconditional Richert vertical-strip bound and Korobov–Vinogradov zero-free region for `riemannZeta`, finite-box abscissa corollaries, and critical-line sharpness.
- `PaperLib/NumberTheory/LFunctions/PsiExplicitFormula.lean`: half-jump Chebyshev function `RiemannZeta.psiZero` and continuous-parameter truncated explicit formulas for `Chebyshev.psi` across $2 \le T \le x$ and $1 \le T \le x$.
