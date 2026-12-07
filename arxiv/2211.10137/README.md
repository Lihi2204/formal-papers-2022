# Identifying Correlation in Stream of Samples (`arXiv:2211.10137`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, streaming algorithms, moment
and variance bounds, and space-accuracy guarantees in Zhenhao Gu and Hao Zhang,
*"Identifying Correlation in Stream of Samples"* (`arXiv:2211.10137`).

## Source & Attribution

- **Title**: *Identifying Correlation in Stream of Samples*
- **Author(s)**: Zhenhao Gu, Hao Zhang
- **Copyright**: Copyright © 2022 Zhenhao Gu, Hao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10137 (`arXiv:2211.10137v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, streaming algorithms, lemmas, corollaries,
remarks, and theorems from Sections 1–4 and the Appendix of `arXiv:2211.10137` unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s,
reusing `Mathlib.Probability.Distributions.Cauchy`, `TauCeti.Probability.Distributions.Cauchy.Basic`,
and the streaming, median, and $k$-wise independent hash libraries of `CslibFrontier`.

Two cited background lemmas in Section 2 ( and ) contain
statement discrepancies in the preprint (`arXiv:2211.10137`): we formalize compiling counterexamples
to both literal statements under standard Lean axioms and prove their sharp repaired versions
(see [Formalization Notes](#formalization-notes)). Section 5 (`main.tex:444-613`) consists of
empirical simulation tables and benchmark plots rather than mathematical claims and is outside
the formalization scope.

## Modules

- `Papers/arxiv_2211_10137.lean`: top-level public re-export module (`Papers.arxiv_2211_10137`).
- `Papers/arxiv_2211_10137/Defs.lean`: discrete joint distributions, marginals, independence
  metrics ($\ell_1$, $\ell_2$, mutual information, $\chi^2$), empirical stream counts, hash
  compression, row/column/total zero-sum lemmas, and the
  independent-case theorem.
- `Papers/arxiv_2211_10137/RelatedL2.lean`: Section 2.1 bilinear AMS sketching (
  unbiasedness, exact variance formula, sharp repaired variance bound `8`, counterexamples to the
  literal constant `3`, and Algorithm 1 ).
- `Papers/arxiv_2211_10137/TruncatedCauchy.lean`: Section 2.2 $T$-truncated Cauchy distribution, Cauchy tail and truncated moment bounds, Cauchy $1$-stability, and
  the expectation identity and sum bound.
- `Papers/arxiv_2211_10137/RelatedL1.lean`: Section 2.2 repaired high-probability $\ell_1$ ratio
  bound for all $n \ge 2$ together with disproofs of the literal reversed inequality, and Algorithm 2.
- `Papers/arxiv_2211_10137/CounterMatrixMoments.lean`: Section 4.1 and Appendix collision
  identities, expectation of $\|\tilde{\Delta}\|^2$ and $X$, unbiasedness,
  the $A = 1$ remark, exact variance identity, and variance bounds.
- `Papers/arxiv_2211_10137/CounterMatrix.lean`: Section 4 single-copy and multi-copy Counter
  Matrix streaming algorithms, Chebyshev and median-trick amplification,
  public-coin and seed-inclusive bit-space bounds, main $\mathcal{O}(\epsilon^{-4}\log\delta^{-1})$
  Counter Matrix theorems, and an unconditional non-vacuity witness on a correlated stream.

## Source Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2211_10137`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1 metrics (`main.tex:112-122`) | `l1Diff_diffMatrix_eq_zero_iff`, `l2Diff_diffMatrix_eq_zero_iff`, `mutualInfo_nonneg`, `mutualInfo_eq_zero_iff` |
| Lemma 1 (, `main.tex:165-167`) | `expect_bilinearAms`, `variance_bilinearAms_eq`, `variance_bilinearAms_le`, `not_variance_bilinearAms_le_three_mul`, `not_variance_bilinearAms_le_three_mul_diffMatrix` |
| Algorithm 1 (, `main.tex:172-188`) | `sketchL2Alg`, `run_sketchL2Alg` |
| Definition 1 (, `main.tex:207-218`) | `truncatedCauchyMap`, `truncatedCauchyMap_eq_piecewise`, `truncatedCauchyMeasure`, `truncatedCauchyVecMeasure` |
| Lemma 2 (, `main.tex:220-225`) | `truncatedCauchy_l1_ratio_prob_ge`, `truncatedCauchy_l1_ratio_prob_gt`, `not_truncatedCauchy_l1_ratio_prob_le`, `not_truncatedCauchy_l1_ratio_prob_le_diffMatrix` |
| Lemma 3 (, `main.tex:227-231`) | `integral_abs_truncatedCauchy`, `integral_abs_truncatedCauchy_le`, `integral_sum_abs_truncatedCauchy_le` |
| Algorithm 2 (, `main.tex:236-255`) | `sketchL1Alg`, `run_sketchL1Alg` |
| Algorithm 3 (, `main.tex:322-339`) | `counterMatrixSingleAlg`, `run_counterMatrixSingleAlg`, `counterMatrixAlg`, `counterMatrixRandom`, `run_counterMatrixAlg` |
| Theorem (, `main.tex:349-360`) | `l1Diff_compress_eq_zero_of_indep`, `l2Diff_compress_eq_zero_of_indep`, `tendsto_l1Diff_compress_zero_of_indep`, `tendsto_l2Diff_compress_zero_of_indep` |
| Lemma (, `main.tex:372-382`) | `sum_diffMatrix_row`, `sum_diffMatrix_col`, `hasZeroMarginals_diffMatrix` |
| Corollary (, `main.tex:384-386`) | `sum_diffMatrix_all` |
| Lemma (, `main.tex:417-419`) | `expect_l2DiffSq_compress`, `expect_collisionTerm`, `expect_counterMatrixEstimator` |
| Remark (`main.tex:423`) | `l2DiffSq_compress_one` |
| Lemma (, `main.tex:427-429`) & Appendix (`main.tex:627-695`) | `variance_l2DiffSq_compress_eq`, `variance_l2DiffSq_compress_le_sharp`, `variance_l2DiffSq_compress_le`, `variance_counterMatrixEstimator_le`, `variance_counterMatrixEstimator_le_eight_div` |
| Theorem (Counter Matrix Algorithm, `main.tex:431-436`) | `dens_counterMatrixSingle_error_le`, `dens_counterMatrixAlg_error_le`, `solves_counterMatrixRandom`, `spaceLE_counterMatrixRandom`, `counterMatrix_algorithm_exists`, `counterMatrix_trinomial_exists`, `counterMatrix_nonvacuity_witness` |

## Formalization Notes

1. **Variance constant in Lemma 1 (, `main.tex:165-167`, `arXiv:2211.10137`)**:
   The preprint quotes the variance bound $\mathrm{Var}[\Upsilon] \le 3 (\mathbb{E}[\Upsilon])^2$
   for the bilinear AMS estimator $\Upsilon = (\sum_{i,j} x_i y_j v_{i,j})^2$ with independent
   $4$-wise independent vectors $x, y \in \{-1, 1\}^n$. While unbiasedness
   $\mathbb{E}[\Upsilon] = \|v\|^2$ holds as stated (`expect_bilinearAms`), the constant `3` does
   not hold for $n \ge 3$: for $v = \mathbf{1}_{3 \times 3}$ we obtain $\mathbb{E}[\Upsilon] = 9$
   and $\mathrm{Var}[\Upsilon] = 360 > 243 = 3 (\mathbb{E}[\Upsilon])^2$
   (`Papers.arxiv_2211_10137.not_variance_bilinearAms_le_three_mul`), and for a valid
   $4 \times 4$ joint distribution $s$ (`IsJointDist s`) whose difference matrix $\Delta = s - r$
   has zero row and column sums, $\mathrm{Var}[\Upsilon] = \frac{21}{4}(\mathbb{E}[\Upsilon])^2 >
   3(\mathbb{E}[\Upsilon])^2$
   (`Papers.arxiv_2211_10137.not_variance_bilinearAms_le_three_mul_diffMatrix`).
   The exact variance formula (`variance_bilinearAms_eq`) gives the sharp repaired bound
   $\mathrm{Var}[\Upsilon] \le 8 (\mathbb{E}[\Upsilon])^2$ (`variance_bilinearAms_le`).

2. **Inequality direction and dimension in Lemma 2 (, `main.tex:220-225`,
   `arXiv:2211.10137`)**:
   The preprint prints $\Pr[1/100 \le (\sum_j |y \cdot v^j|) / (\sum_j |v^j|) \le 20 \ln n]
   \le 9/10$ with the outer inequality reversed relative to the intended high-probability guarantee
   (where $|v^j|$ denotes the $\ell_1$ norm $\|v^j\|_1$ and $n \ge 2$ since $20 \ln 1 = 0 < 1/100$).
   The literal `≤ 9/10` inequality is refuted for $n = 2$ on a unit coordinate vector
   (`Papers.arxiv_2211_10137.not_truncatedCauchy_l1_ratio_prob_le`) and on a genuine
   $2 \times 2$ correlation difference matrix $\Delta = s - r$
   (`Papers.arxiv_2211_10137.not_truncatedCauchy_l1_ratio_prob_le_diffMatrix`).
   We prove the repaired lower bound `≥ 9/10` (in fact strictly `> 9/10`) for every $n \ge 2$ and
   every finite nonzero family of vectors $v^j \in \mathbb{R}^n$
   (`Papers.arxiv_2211_10137.truncatedCauchy_l1_ratio_prob_ge`).

3. **Notation clarification in Lemma 3 (, `main.tex:227-231`,
   `arXiv:2211.10137`)**:
   The display $\mathbb{E}[\sum_j y_j^T] \le k [\frac{\ln T^2 + 1}{\pi} + b]$ uses superscript $T$
   as truncation notation (for $|y_j|$ with $y_j$ $T$-truncated Cauchy), with $k = n$ coordinates
   and constant $b$. We prove the exact identity
   $\mathbb{E}[|Y|] = \frac{\ln(T^2 + 1)}{\pi} + \frac{2 T}{\pi}\arctan(T^{-1})$
   (`integral_abs_truncatedCauchy`) and the explicit multivariate bound with $k = n$ and
   $b = 2 / \pi$ (`integral_sum_abs_truncatedCauchy_le`).

4. **Variance scaling and Chebyshev phrasing in the Counter Matrix Algorithm Theorem
   (`main.tex:427-436`, `arXiv:2211.10137`)**:
   Lemma  bounds the unscaled variance
   $\mathrm{Var}[\|\tilde{\Delta}\|^2] \le 8 \|\hat{\Delta}\|^4 / A$, whereas the rescaled
   unbiased estimator divides by $(1 - 1/A)^2$ and the proof at `main.tex:435` writes
   "with probability at least $1/4$" for the failure-probability bound $\le 1/4$ (success
   probability $\ge 3/4$). Our exact variance identity (`variance_l2DiffSq_compress_eq`) yields
   the sharper unscaled bound
   $\mathrm{Var}[\|\tilde{\Delta}\|^2] \le \frac{4}{A}(1 - 1/A)^2 \|\hat{\Delta}\|^4$
   (`variance_l2DiffSq_compress_le_sharp`), which implies both the paper's `8 / A` bound
   (`variance_l2DiffSq_compress_le`) and, for the rescaled unbiased estimator at $A \ge 4$,
   $\mathrm{Var}[\Upsilon] \le \frac{8}{A} \|\hat{\Delta}\|^4$
   (`variance_counterMatrixEstimator_le_eight_div`), making the single-copy Chebyshev bound
   $\le 1/4$ for $A \ge 32 / \epsilon^2$ (`dens_counterMatrixSingle_error_le`) and the median
   amplification (`solves_counterMatrixRandom`, `counterMatrix_algorithm_exists`) completely exact.
