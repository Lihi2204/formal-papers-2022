# IID Time Series Testing (`arXiv:2203.10405v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *IID Time Series Testing*
- **Author(s)**: Andrey Sarantsev
- **Copyright**: Copyright © 2022 Andrey Sarantsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10405 (`arXiv:2203.10405v2`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical theory in Andrey Sarantsev,
*IID Time Series Testing* (`arXiv:2203.10405v2`, source file `testing.tex`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical definitions, assumptions, remarks, lemmas, theorems, and corollaries in
**Section 2** (Limit Theorems), **Section 3** (Statistical Tests), and the **Appendix** (Fourth
Cumulants) are formalized inside `namespace Papers.arxiv_2203_10405` on standard `Mathlib`,
`TauCeti`, and `PaperLib` probability carriers (`TendstoInDistribution`, `HasLaw`,
`multivariateGaussian`, `TauCeti.Probability.chiSquaredMeasure`, `Measure.infinitePi`, `Matrix`,
and `EuclideanSpace`).

- **Outside formal scope**: Section 4 (`testing.tex:380-507`) reports empirical Monte Carlo
  simulation studies (AR(1), MA(1), SV, and GARCH(1,1) tables) and Figures 1(A)–(B) display
  empirical ACF plots from an external dataset; these empirical tables and plots are not
  formalized.
- **Source discrepancies**: Two minor typographical discrepancies in `testing.tex` (the display formula
  in Assumption 3 and the matrix-transpose orientation in the general whitening factorization)
  are documented with formal counterexamples and repaired statements in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Sections & Content |
|---|---|
| `Defs.lean` | Section 2.1, Section 3.1, Appendix: `IsIIDTimeSeries`, `HasFiniteFourthMoments` (Assumption 1), `IsSymmetricDist` (Assumption 2), `HasFiniteFourthMomentRV` (repaired Assumption 3), `HasZeroFourthMomentRV` (literal typo), theoretical/empirical means, variances, standard deviations, autocovariances, autocorrelations, cross-covariances, cross-correlations, `fourCumulant`, and `CanArrangeIntoIndepBivariate`. |
| `MatrixTestDefs.lean` | Section 2.1–2.2, Section 3: covariance/correlation matrices $\mathcal{Q}, \mathcal{C}$, limiting matrices $\mathbf{Q}, \mathbf{C}$ with Kronecker identities (**Remark 1**), stacked empirical vectors, empirical zero-lag matrices $\hat{\mathcal{Q}}, \hat{\mathcal{C}}$, and Box–Pierce / Ljung–Box test statistics $\mathbb{T}_N, \mathbb{L}_N, \tilde{\mathbb{T}}_N, \tilde{\mathbb{L}}_N$ and their covariance analogues. |
| `AppendixCumulant.lean` | Appendix: **Lemma 9** (`fourCumulant_eq_zero_of_canArrangeIntoIndepBivariate`), **Lemma 10** (`canArrangeIntoIndepBivariate_shifted_lags`, `canArrangeIntoIndepBivariate_shifted_lags_int`), and the exact shifted-lag fourth-moment / covariance factorization identities used in the CLT proof. |
| `CovarianceCLT.lean` | Section 2.1–2.2: positive semidefiniteness of $\mathcal{Q}, \mathcal{C}, \mathbf{Q}, \mathbf{C}$, and strong consistency (a.s. convergence via the strong law of large numbers) of empirical means, variances, standard deviations, and $\hat{\mathcal{Q}}_N \to \mathcal{Q}$, $\hat{\mathcal{C}}_N \to \mathcal{C}$. |
| `SymmetricTestFunctions.lean` | Section 3.1: formal counterexample to the literal Assumption 3 typo (`gaussianReal_std_counterexample_literal_assumption3`), odd/even zero-covariance results under symmetry, **Remark 2** (`simpleTestFunctions`: $x, |x|$), bounded odd/even and trigonometric test functions (`trigTestFunctions`: $\sin(ax), \cos(ax)$), and the concrete infinite-product Gaussian witness `stdGaussianIIDProcess`. |
| `LagProductMartingale.lean` | Section 2.1 (proof engine for Theorem 1): $L^2$ bounds, in-probability algebra, and the lag-product martingale difference array satisfying the Lindeberg condition and predictable quadratic variation convergence. |
| `WhitenedMatrixSlutsky.lean` | Section 2.2 & Section 3.2 (proof engine): `IsContinuousWhiteningMap`, canonical square-root inverse whitening `canonicalWhiteningMap`, counterexample to the non-symmetric $BB^\top = A^{-1}$ whitening condition (`exists_posDef_mul_transpose_eq_inv_and_mul_mul_transpose_ne_one`), Kronecker quadratic-form identities, matrix Slutsky, $\chi^2$ squared-norm transfer, and Ljung–Box rescaling. |
| `MainCLTs.lean` | Section 2.1–2.2: **Theorem 1** (`tendstoInDistribution_empiricalCovMultiVec`), **Theorem 2** (`tendstoInDistribution_empiricalCorrMultiVec`), and **Lemma 3** (`tendstoInDistribution_empiricalCorrMultiVec_of_uncorrelated`). |
| `StatisticalTests.lean` | Section 2.2 & Section 3: **Lemma 4** (`tendstoInDistribution_whitened_empiricalCovMultiVec`, `tendstoInDistribution_whitened_empiricalCorrMultiVec`), **Theorem 5** (`tendstoInDistribution_estimated_whitened_empiricalCovMultiVec`, `tendstoInDistribution_estimated_whitened_empiricalCorrMultiVec`), **Corollary 6** (`tendstoInDistribution_boxPierceStat`), **Corollary 7** (`tendstoInDistribution_ljungBoxStat`), **Corollary 8** (`tendstoInDistribution_generalBoxPierceCorrStat`, `tendstoInDistribution_generalLjungBoxCorrStat`, `tendstoInDistribution_generalBoxPierceCovStat`, `tendstoInDistribution_generalLjungBoxCovStat`), Remark 2 & trigonometric test specializations, and an end-to-end joint non-vacuity witness on `stdGaussianIIDProcess` (`stdGaussianIID_simpleTestFunctions_all_tests_converge_self`). |

## Formalization Notes

This file records typographical mathematical discrepancies observed in the compiled source
`testing.tex` of Andrey Sarantsev, *IID Time Series Testing*
(`arXiv:2203.10405v2`). Each entry gives the exact source location, a Lean 4 counterexample to the
literal statement on standard probability/matrix carriers, and the repaired formalization used
in the main theorems.

### 1. Assumption 3 Display Formula (`arXiv:2203.10405v2`, `testing.tex:340`)

- **Compiled source**: `arXiv:2203.10405v2`, `testing.tex`, Section 3.1, Assumption 3 (line 340):
  > "The distribution of $X$ has finite fourth moment: $\mathbb{E}[X^4] = 0$."
- **Discrepancy**: The prose correctly states "finite fourth moment", whereas the display equation
  writes $\mathbb{E}[X^4] = 0$ instead of $\mathbb{E}[X^4] < \infty$. Because $X^4 \ge 0$, the
  literal equality $\mathbb{E}[X^4] = 0$ forces $X = 0$ almost surely and $\mathrm{Var}(X) = 0$,
  which is incompatible with any non-degenerate innovation distribution (including the standard
  normal distribution $\mathcal{N}(0, 1)$ used in Section 4) and with the positive-variance
  requirement for empirical correlations.
- **Formal counterexample**: In `Papers/arxiv_2203_10405/SymmetricTestFunctions.lean`:
  - `ae_eq_zero_of_hasZeroFourthMomentRV` and `variance_eq_zero_of_hasZeroFourthMomentRV` prove
    that `HasZeroFourthMomentRV X P` forces $X = 0$ a.s. and $\mathrm{Var}(X) = 0$.
  - `gaussianReal_std_counterexample_literal_assumption3` proves that the standard normal
    distribution $\mathcal{N}(0, 1)$ satisfies symmetry (`IsSymmetricDist`), finite fourth moment
    (`HasFiniteFourthMomentRV`), and unit variance, yet violates `HasZeroFourthMomentRV`.
- **Repaired statement**: Formalized via `HasFiniteFourthMomentRV` (`MemLp X 4 P`, i.e.,
  $\mathbb{E}[X^4] < \infty$), under which Remark 2 (`hasFiniteFourthMoments_simpleTestFunctions`,
  `theoreticalCov_simpleTestFunctions_eq_zero`) and the resulting Box–Pierce and Ljung–Box tests
  (`tendstoInDistribution_boxPierceStat_simpleTestFunctions`,
  `tendstoInDistribution_ljungBoxStat_simpleTestFunctions`) hold.

### 2. Whitening Matrix Factorization Orientation (`arXiv:2203.10405v2`, `testing.tex:226, 242, 371–374`)

- **Compiled source**: `arXiv:2203.10405v2`, `testing.tex`, Section 2.2 (lines 226 and 242) and
  Section 3.2, proof of Corollary 8 (lines 371–374):
  - Line 226 defines a continuous map $\Phi : \mathcal{P}(n) \to \mathbb{R}^{n \times n}$ by the
    condition $\Phi(A)\Phi(A)' = A^{-1}$ (explicitly allowing non-symmetric $\Phi(A)$), and
    cites $\Phi(A) = (A^{1/2})^{-1}$ as one example.
  - Line 242 writes $(\mathbf{E}\mathbf{E}')^{-1} = \mathbf{Q}$ for
    $\mathbf{E} = \Phi(\mathcal{Q}) \otimes \Phi(\mathcal{Q})$ and concludes that
    $\mathbf{E} Y \sim \mathcal{N}(0, I)$ for $Y \sim \mathcal{N}(0, \mathbf{Q})$.
  - Line 373 writes
    $\|\hat{\mathbf{E}}_N \hat{\mathbb{C}}_k\|^2 = [\hat{\mathbf{E}}_N \hat{\mathbb{C}}_k]' [\hat{\mathbf{E}}_N \hat{\mathbb{C}}_k] = \hat{\mathbb{C}}_k' \hat{\mathbf{E}}_N \hat{\mathbf{E}}_N' \hat{\mathbb{C}}_k = \hat{\mathbb{C}}_k' \hat{\mathbf{C}}^{-1} \hat{\mathbb{C}}_k$.
- **Discrepancy**: For a random vector $Y \sim \mathcal{N}(0, A)$, left multiplication gives
  $\mathrm{Cov}(BY) = B A B'$, which equals $I$ if and only if $B' B = A^{-1}$ (equivalently
  $B A B' = I$), and similarly $\|B v\|^2 = (B v)' (B v) = v' (B' B) v$ (not $v' (B B') v$).
  For the paper's canonical symmetric choice $\Phi(A) = (A^{1/2})^{-1}$, $B' = B$ so $B B' = B' B = A^{-1}$
  and every result holds verbatim. For a general non-symmetric $B$ satisfying $B B' = A^{-1}$,
  however, both $B A B' = I$ and $B' B = A^{-1}$ can fail.
- **Formal counterexample**: In `Papers/arxiv_2203_10405/WhitenedMatrixSlutsky.lean`,
  `exists_posDef_mul_transpose_eq_inv_and_mul_mul_transpose_ne_one` exhibits the concrete
  $2 \times 2$ positive-definite matrix $A = \mathrm{diag}(1, 4)$ and invertible matrix
  $B = \bigl(\begin{smallmatrix} 0 & 1 \\ -1/2 & 0 \end{smallmatrix}\bigr)$ satisfying
  $B B^\top = A^{-1}$ while $B A B^\top \ne I_2$ and $B^\top B \ne A^{-1}$.
- **Repaired statement**: `IsContinuousWhiteningMap` requires continuity on the positive-definite
  cone $\mathcal{P}(m)$ together with $B^\top B = A^{-1}$ (equivalently $B A B^\top = I_m$, proved
  equivalent for invertible $A$ in `transpose_mul_eq_inv_iff_mul_mul_transpose_eq_one`, and
  equivalent to $B B^\top = A^{-1}$ for symmetric $B$ in
  `mul_transpose_eq_inv_iff_transpose_mul_eq_inv_of_isSymm`). The canonical choice
  `canonicalWhiteningMap` ($\Phi(A) = (A^{1/2})^{-1}$) directly satisfies `IsContinuousWhiteningMap`
  (`isContinuousWhiteningMap_canonicalWhiteningMap`), and Lemma 4, Theorem 5, and Corollary 8 are
  proved both for every `IsContinuousWhiteningMap Φ` and for `canonicalWhiteningMap`.
