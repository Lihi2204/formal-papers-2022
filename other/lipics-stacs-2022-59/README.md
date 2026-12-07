# Sharp Indistinguishability Bounds from Non-Uniform Approximations

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.STACS.2022.59`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Christopher Williamson, *Sharp Indistinguishability Bounds from Non-Uniform Approximations* (LIPIcs STACS 2022, DOI `10.4230/LIPIcs.STACS.2022.59`).

All 22 numbered results of the paper (Theorems 1, 2, 18, 19; Corollaries 3, 4, 8, 9, 14; Lemmas 7, 10, 11, 16, 17, 21, 22; Claims 12, 15, 20; and Facts 5, 6, 13) are formally proved under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Sharp Indistinguishability Bounds from Non-Uniform Approximations*
- **Author(s)**: Christopher Williamson
- **Copyright**: Copyright © Christopher Williamson (retained under CC BY 4.0).
- **Source**: `lipics-stacs-2022-59`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2022.59; LIPIcs STACS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.lipics_stacs_2022_59` and are re-exported from `Papers/lipics-stacs-2022-59.lean`. The formalization builds directly on Mathlib, `Cslib` (`Cslib.Foundations.Data.BitString`, `Cslib.Probability.StatisticalDistance`), and `CslibFrontier` (`CslibFrontier.Foundations.Data.BitString.{Sign,Weight}`, `CslibFrontier.Probability.StatisticalDistance`, `CslibFrontier.Foundations.BooleanAnalysis.{LowDegree,Symmetrization}`, `CslibFrontier.Computability.QueryComplexity.ApproximateDegree`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.{Farkas,LinearProgramming}`).

| Module | Contents |
| :--- | :--- |
| `Papers/lipics-stacs-2022-59.lean` | Top-level umbrella re-exporting all seven submodules. |
| `Papers/lipics-stacs-2022-59/Preliminaries.lean` | Discrete grids $D_n^{\mathrm{out}}, D_n^{\mathrm{in}}$ (Eqs. 1–2), symmetric functions/distributions, $j$-wise indistinguishability, Facts 5–6, symmetrization, Claim 20, Wallis product, and Stirling bounds. |
| `Papers/lipics-stacs-2022-59/DiscreteChebyshev.lean` | Discrete Chebyshev (Gram) polynomials $\{\phi_d\}$ on $D_n^{\mathrm{in}}$ via discrete Rodrigues formulas, orthonormality (Eqs. 3–5), three-term recurrence (Eqs. 6–7), $L^\infty$ bound, and second-moment identity. |
| `Papers/lipics-stacs-2022-59/MonomialApprox.lean` | Lemma 7 (exact Gram coefficient of $x^k$), Corollary 8 (non-uniform monomial approximation), Lemmas 10–11, and Corollary 9 (monomial approximation hardness). |
| `Papers/lipics-stacs-2022-59/SymmetrizationDuality.lean` | Polynomial characterization of $j$-wise indistinguishability, Claim 12 (LP duality), Fact 13 (Minsky–Papert symmetrization $p_w$), Corollary 14, Claim 15, and Lemma 16. |
| `Papers/lipics-stacs-2022-59/MainBounds.lean` | Bound function $B(n, k)$, Stirling ratios, Lemma 17, Theorem 18, Theorem 1, and Theorem 19. |
| `Papers/lipics-stacs-2022-59/SharpLowerBound.lean` | Sharp constant-$1$ Theorem 2 with zero polynomial loss for all $1 \le k < n$ via discrete Chebyshev dual distributions tested against $k$-bit parity. |
| `Papers/lipics-stacs-2022-59/Corollaries.lean` | Lemmas 21–22, Corollary 3 (optimal strategy $k^* \approx 0.6 n$ in the indistinguishability game), and Corollary 4 (Fourier coefficient bound). |

## Result Mapping

| Paper item | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem 1** | `theorem1_upper_bound` | `MainBounds.lean` |
| **Theorem 2** | `theorem2_lower_bound`, `theorem2_lower_bound_dist` | `SharpLowerBound.lean` |
| **Corollary 3** | `corollary3_optimal_strategy`, `player2Payoff_le_upper`, `boundFun_le_player2Payoff` | `Corollaries.lean` |
| **Corollary 4** | `corollary4_fourier_bound`, `corollary4_fourier_bound_expect_one` | `Corollaries.lean` |
| **Fact 5** | `fact5_isSymmetricPMF_marginal` | `Preliminaries.lean` |
| **Fact 6** | `fact6_exists_symmetric_optimal_test`, `fact6_sSup_symmetric_eq_sSup` | `Preliminaries.lean` |
| **Lemma 7** | `lemma7_exact`, `lemma7_bounds` | `MonomialApprox.lean` |
| **Corollary 8** | `corollary8_monomial_approx`, `corollary8_monomial_approx_sharp` | `MonomialApprox.lean` |
| **Corollary 9** | `corollary9_monomial_hardness` | `MonomialApprox.lean` |
| **Lemma 10** | `lemma10_hardness_in` | `MonomialApprox.lean` |
| **Lemma 11** | `lemma11_transfer_in_to_out` | `MonomialApprox.lean` |
| **Claim 12** | `claim12_lp_duality`, `claim12_lp_duality_strict` | `SymmetrizationDuality.lean` |
| **Fact 13** | `fact13_symmWeightPoly`, `symmWeightPoly_eval_weightToGrid` | `SymmetrizationDuality.lean` |
| **Corollary 14** | `corollary14_approx_error_lower`, `corollary14_approx_degree_lower` | `SymmetrizationDuality.lean` |
| **Claim 15** | `claim15_leadingCoeff`, `claim15_leadingCoeff_abs`, `claim15_doubleFactorial_formula` | `SymmetrizationDuality.lean` |
| **Lemma 16** | `lemma16_max_leadingCoeff`, `lemma16_even_formula` | `SymmetrizationDuality.lean` |
| **Lemma 17** | `lemma17_weightTest_upper` | `MainBounds.lean` |
| **Theorem 18** | `theorem18_upper_bound` | `MainBounds.lean` |
| **Theorem 19** | `theorem19_lower_bound_weightTest` | `MainBounds.lean` |
| **Claim 20** | `claim20_le_one`, `claim20_lower`, `claim20_bounds` | `Preliminaries.lean` |
| **Lemma 21** | `lemma21_g_gt_four_fifths`, `gameFactor_three_fifths`, `gameFactor_strictAntiOn`, `gameFactor_strictMonoOn` | `Corollaries.lean` |
| **Lemma 22** | `lemma22_asymptotic_comparison`, `lemma22_paper_form` | `Corollaries.lean` |

## Formalization Notes

1. **Degree indexing in Claim 12** (`Papers.lipics_stacs_2022_59.claim12_literal_counterexample`):
   In the statement of Claim 12, the paper writes that $\widetilde{\deg}_{\varepsilon/2}(F) \ge k$ is equivalent to the existence of $k$-wise indistinguishable distributions achieving distinguishing advantage $> \varepsilon$. Because $\widetilde{\deg}_{\varepsilon/2}(F) \ge k$ means that no polynomial of degree at most $k - 1$ approximates $F$ within $\varepsilon / 2$, the LP dual gives $(k - 1)$-wise indistinguishable distributions (which is indeed the indexing used throughout the rest of the paper, e.g. in Theorems 1, 2, 18, and 19). The theorem `claim12_literal_counterexample` in `SymmetrizationDuality.lean` exhibits this indexing shift on $n = 1$ bit with $F(x) = x_0$, $k = 1$, and $\varepsilon = 1/2$: $\widetilde{\deg}_{1/4}(F) = 1$, yet any two $1$-wise indistinguishable distributions on $\{0, 1\}^1$ are identical and therefore have distinguishing advantage $0$. Both the non-strict form (`claim12_lp_duality`) and the strict approximate-degree form (`claim12_lp_duality_strict`) are proved with the sharp $(k - 1)$-wise indexing.

2. **Boundary case $k = 0$ in Theorem 2 and Corollary 3** (`Papers.lipics_stacs_2022_59.theorem2_k_zero_counterexample`, `Papers.lipics_stacs_2022_59.corollary3_k_zero_witness`):
   At $k = 0$, the bound function evaluates to $B(n, 0) = 1$ for every $n \ge 1$, whereas every statistical test on $\{0, 1\}^0$ is constant and has total-variation distinguishing advantage $0 < 1$. The witnesses `theorem2_k_zero_counterexample` (in `SharpLowerBound.lean`) and `corollary3_k_zero_witness` (in `Corollaries.lean`) verify that for every $n \ge 1$, $0$-bit marginals have distance $0 < B(n, 0) = 1$ and hence `player2Payoff n 0 = 0`, `player1Payoff n 0 = 1`. Accordingly, Theorem 2 (`theorem2_lower_bound`, `theorem2_lower_bound_dist`) and the indistinguishability game of Corollary 3 (`IsOptimalStrategy`, `corollary3_optimal_strategy`) are stated over the intended nontrivial range $1 \le k < n$.

3. **$\ell_1$-norm convention in Corollary 4** (`Papers.lipics_stacs_2022_59.corollary4_fourier_bound_expect_one`, `Papers.lipics_stacs_2022_59.corollary4_fourier_bound`):
   Under the uniform-expectation Fourier convention $\hat{f}(S) = \mathbb{E}_{x \sim \{0, 1\}^n}[f(x)\chi_S(x)]$, the proof's decomposition $f = \frac{1}{2}(\mu - \nu)$ into probability distributions yields $\hat{f}(S) = \frac{1}{2}(\mathbb{E}_\mu[\chi_S] - \mathbb{E}_\nu[\chi_S])$ when $\mathbb{E}_x[|f(x)|] = 1$ (`corollary4_fourier_bound_expect_one`). When instead $\sum_x |f(x)| = 1$ as literally written in Corollary 4, the bound holds a fortiori with an extra factor of $2^{-n} \le 1$, which is formalized in `corollary4_fourier_bound`.

4. **Sharp constant in Theorem 2** (`Papers.lipics_stacs_2022_59.theorem2_lower_bound`):
   In the proof of Theorem 2 in Section 7, the paper proves the sharp constant-$1$ lower bound $\ge B(n, k)$ directly via explicit dual distributions built from discrete Chebyshev polynomials on $D_{n+1}^{\mathrm{in}}$ tested against $k$-bit parity. Our formalization proves this exact constant-$1$ lower bound with zero polynomial loss for all $1 \le k < n$ (using a discrete Cauchy–Schwarz bound for $k / n \le 14 / 15$ and a discrete Carlson inequality for $k / n > 14 / 15$), in addition to formalizing the standalone weight-test lower bound of Theorem 19 (`theorem19_lower_bound_weightTest`).
