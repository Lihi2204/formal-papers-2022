# Lower Bounds for the Total Variation Distance Given Means and Variances of Distributions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomohiro Nishiyama, *"Lower Bounds for the Total Variation Distance Given Means and Variances of Distributions"* (`arXiv:2212.05820v2`, compiled from `TVDistance_v2.tex`).

## Overview & Scope

This formalization covers all definitions, lemmas, remarks, propositions, and theorems in `arXiv:2212.05820v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Univariate & Multivariate Total Variation Moment Sets (Definitions 1 & 2)**: total variation distance `ProbabilityTheory.probTvDist`, Radon–Nikodym and supremum characterizations (`probTvDist_eq_half_integral_and_iSup_of_ac`), and moment-constrained sets `momentPairSet` and `mvMomentPairSet` on `ℝ` and `EuclideanSpace ℝ (Fin d)`.
- **Main Univariate Lower Bound & Attainment (Theorem 1)**:
  - `theorem_1_a` (Eq. `(1)`): tight lower bound $\mathrm{TV}(P, Q) \ge a^2 / ((\sigma_P + \sigma_Q)^2 + a^2)$ for all $(P, Q) \in \mathcal{P}[m_P, \sigma_P; m_Q, \sigma_Q]$ with $a = m_P - m_Q \ne 0$.
  - `theorem_1_b`: explicit attainment by 3-point distributions when $\sigma_P, \sigma_Q > 0$ and 2-point distributions when $\sigma_P = 0$ or $\sigma_Q = 0$.
  - `theorem_1_c` (Eq. `(2)`): vanishing infimum $\inf \mathrm{TV}(P, Q) = 0$ when $m_P = m_Q$, realized by the explicit 4-point symmetric sequence `fourPointEqualMeanSeq`.
- **Two-Point Non-Attainment & Discrete KKT Optimality (Lemmas 1–5, Remark 1, Appendices A & B)**:
  - `isLeast_probTvDist_threePointStarSet_inter_momentPairSet` (Lemma 1) and `mem_discretePairSet_two_inter_momentPairSet_probTvDist_eq` / `twoPoint_probTvDist_gt_lowerBound_of_pos` (Lemma 2 & Remark 1).
  - `momentConstraintGradients_linearIndependent` & `momentConstraintGradients_oneVar_linearIndependent` (Lemma 4 / Appendix A), `lagrange_multiplier_polys_ne_zero` & `exists_kktSupportConds_witness` (Lemma 5), and support-partition classification including Cases (A)–(D) (`caseC_probTvDist_eq_and_gt`, `caseD_probTvDist_eq_and_gt`, Eqs. `(40)`–`(41)`, Appendix B).
  - `exists_globalMin_boundedDiscretePairSet_dichotomy` (Lemma 3 three-way dichotomy), `lemma3_literal_dichotomy_counterexample` & `exists_globalMin_lemma3_literal_dichotomy_counterexample` (counterexamples to the literal two-way statement in Lemma 3; see `## Formalization Notes`), `exists_globalMin_boundedDiscretePairSet_two_way_dichotomy` (repaired two-way Lemma 3), and dyadic grid approximation `dyadicGridDiscretization` / `dyadicGridDiscretization_tv_error_le` / `dyadicGridProbDiscretization_tendsto` (unnumbered dyadic display, lines 496–504).
- **Multivariate Covariance Lower Bound & Witnesses (Proposition 1)**:
  - `coord_abs_moment_sq_le` and `proposition_1` (Eq. `(3)`): $\mathrm{TV}(P, Q) \ge \|\mathbf{m}_P - \mathbf{m}_Q\|_2^2 / (2(\mathrm{tr}(\Sigma_P) + \mathrm{tr}(\Sigma_Q)) + \|\mathbf{m}_P - \mathbf{m}_Q\|_2^2)$ on `EuclideanSpace ℝ (Fin d)` (see `## Formalization Notes` and `prop1_proof_display_counterexample` for the intermediate Eqs. `(4)`–`(5)` display correction), along with non-vacuity and integrability witnesses `exists_nontrivial_mv_probTvDist_covMatrix_witness` and `exists_heavyTail_not_memLp_probTvDist_lt`.

## Formalization Notes

1. **Support-cardinality and radius feasibility hypotheses in Lemma 3 (`TVDistance_v2.tex`, Section 3.1, lines 302–315, `arXiv:2212.05820v2`)**:
   - The literal two-way dichotomy in Lemma 3 states that for $R > 0$, $m_P \ne m_Q$, and a global minimizer $(P^*, Q^*, x^*)$ of $\mathrm{TV}(P, Q)$ over $\mathcal{P}_{n, R} \cap \mathcal{P}[m_P, \sigma_P; m_Q, \sigma_Q]$, either $\mathrm{TV}(P^*, Q^*) = \frac{a^2}{(\sigma_P + \sigma_Q)^2 + a^2}$ and $\max_{1 \le i \le n} |x^*_i| < R$ (with $(P^*, Q^*) \in \mathcal{P}_3^*$ if $\sigma_P, \sigma_Q > 0$, and $(P^*, Q^*) \in \mathcal{P}_2$ otherwise), or $\max_{1 \le i \le n} |x^*_i| = R$.
   - Under the standing and local hypotheses as literally stated—without assuming $n \ge 3$ when $\sigma_P, \sigma_Q > 0$ or assuming $R$ bounds the optimal three-point or two-point support points—taking $n = 2$, $R = 10$, $m_P = 1$, $\sigma_P = 1$, $m_Q = -1$, and $\sigma_Q = 2$ yields a nonempty feasible set $\mathcal{P}_{2, 10} \cap \mathcal{P}[1, 1; -1, 2]$ whose global minimizer is the unique two-point pair from Lemma 2 supported strictly inside $(-10, 10)$ with $\mathrm{TV}(P^*, Q^*) = \frac{4}{\sqrt{65}} > \frac{4}{13}$, falsifying both disjuncts (`Papers.arxiv_2212_05820.lemma3_literal_dichotomy_counterexample` and `Papers.arxiv_2212_05820.exists_globalMin_lemma3_literal_dichotomy_counterexample` in [`BoundedMinimum.lean`](Papers/arxiv_2212_05820/BoundedMinimum.lean)).
   - In Lean 4, we formalize the unconditional three-way dichotomy (`Papers.arxiv_2212_05820.globalMin_boundedDiscretePairSet_dichotomy`, `Papers.arxiv_2212_05820.exists_globalMin_boundedDiscretePairSet_dichotomy`), which suffices directly for the $R \to \infty$ support-escape proof of Theorem 1 (`Papers.arxiv_2212_05820.discretePairSet_probTvDist_ge` in [`DiscreteLimitApproximation.lean`](Papers/arxiv_2212_05820/DiscreteLimitApproximation.lean)), together with the sharp repaired two-way dichotomy under the missing support-cardinality (`3 ≤ n` when `0 < σ_P, 0 < σ_Q`, `2 ≤ n` otherwise) and radius `R` feasibility conditions (`Papers.arxiv_2212_05820.globalMin_boundedDiscretePairSet_two_way_dichotomy`, `Papers.arxiv_2212_05820.exists_globalMin_boundedDiscretePairSet_two_way_dichotomy`). All downstream results, including `Papers.arxiv_2212_05820.theorem_1_a`, `Papers.arxiv_2212_05820.theorem_1_b`, `Papers.arxiv_2212_05820.theorem_1_c`, and `Papers.arxiv_2212_05820.theorem_1`, hold as stated.

2. **Intermediate proof display in Proposition 1 (`TVDistance_v2.tex`, Section 2.2, Eqs. `(4)`–`(5)`, lines 144–152, `arXiv:2212.05820v2`)**:
   - In the proof of Proposition 1 (`arXiv:2212.05820v2`, lines 144–152), the coordinatewise second-moment bound after centering $(P, Q) \in \mathcal{P}[\frac{\mathbf{a}}{2}, \Sigma_P; -\frac{\mathbf{a}}{2}, \Sigma_Q]$ writes squared diagonal covariance entries $(\Sigma_P)_{kk}^2 + (\Sigma_Q)_{kk}^2$ rather than linear diagonal entries $(\Sigma_P)_{kk} + (\Sigma_Q)_{kk}$.
   - In dimension $d = 1$ with $P = \frac{3}{4}\delta_{1/2} + \frac{1}{4}\delta_{-1/2}$ and $Q = \frac{1}{4}\delta_{1/2} + \frac{3}{4}\delta_{-1/2}$, $2\mathrm{TV}(P, Q)\bigl((\Sigma_P)_{00}^2 + (\Sigma_Q)_{00}^2 + \frac{a_0^2}{2}\bigr) = \frac{25}{128} < \frac{1}{4} = a_0^2$ (`Papers.arxiv_2212_05820.prop1_proof_display_counterexample` in [`MultivariateBounds.lean`](Papers/arxiv_2212_05820/MultivariateBounds.lean)). Using the linear diagonal entries gives the sharp coordinatewise inequality `Papers.arxiv_2212_05820.coord_abs_moment_sq_le`, from which Proposition 1 (`TVDistance_v2.tex`, Eq. `(3)`, line 137) follows verbatim as `Papers.arxiv_2212_05820.proposition_1`.

## Module Map

- [`Papers/arxiv_2212_05820/Preliminaries.lean`](Papers/arxiv_2212_05820/Preliminaries.lean): Definitions 1 & 2 (`momentPairSet`, `mvMomentPairSet`), discrete measure sets `discretePairSet`, `boundedDiscretePairSet`, and `threePointStarSet`, and Radon–Nikodym / finite-atomic helpers on `ProbabilityTheory.probTvDist` and `ProbabilityTheory.finiteAtomicMeasure`.
- [`Papers/arxiv_2212_05820/DiscreteOptimality.lean`](Papers/arxiv_2212_05820/DiscreteOptimality.lean): Lemmas 1, 2, 4, Remark 1, and Appendix A (3-point star optimization, unique 2-point solution, and Jacobian linear independence).
- [`Papers/arxiv_2212_05820/LagrangeAnalysis.lean`](Papers/arxiv_2212_05820/LagrangeAnalysis.lean): Lemma 5, KKT support-partition classification conditions (`KKTSupportConds`), and Appendix B algebraic derivations for Cases (C) and (D) (Eqs. `(40)`–`(41)`).
- [`Papers/arxiv_2212_05820/BoundedAttainment.lean`](Papers/arxiv_2212_05820/BoundedAttainment.lean): Compactness of `feasibleTupleSet` and existence of a global minimizer.
- [`Papers/arxiv_2212_05820/KKTSupportClassification.lean`](Papers/arxiv_2212_05820/KKTSupportClassification.lean): Synthesis of KKT stationarity conditions into the Case (A)–(D) and single-variance lower-bound classifications.
- [`Papers/arxiv_2212_05820/ActiveSupportReduction.lean`](Papers/arxiv_2212_05820/ActiveSupportReduction.lean): Reduction of an interior bounded global minimizer to its active support $p_i^* + q_i^* > 0$.
- [`Papers/arxiv_2212_05820/KKTMultiplierExtraction.lean`](Papers/arxiv_2212_05820/KKTMultiplierExtraction.lean): Nonlinear-program LICQ verification and KKT multiplier extraction for positive variances ($\sigma_P, \sigma_Q > 0$).
- [`Papers/arxiv_2212_05820/OneVarKKTExtraction.lean`](Papers/arxiv_2212_05820/OneVarKKTExtraction.lean): Nonlinear-program LICQ verification and KKT multiplier extraction when $\sigma_P > 0$ and $\sigma_Q = 0$.
- [`Papers/arxiv_2212_05820/BoundedMinimum.lean`](Papers/arxiv_2212_05820/BoundedMinimum.lean): Lemma 3 (`globalMin_boundedDiscretePairSet_dichotomy`, `exists_globalMin_boundedDiscretePairSet_dichotomy`, `lemma3_literal_dichotomy_counterexample`, `exists_globalMin_lemma3_literal_dichotomy_counterexample`, `globalMin_boundedDiscretePairSet_two_way_dichotomy`, and `exists_globalMin_boundedDiscretePairSet_two_way_dichotomy`).
- [`Papers/arxiv_2212_05820/DiscreteLimitApproximation.lean`](Papers/arxiv_2212_05820/DiscreteLimitApproximation.lean): Support-escape `R → ∞` limit derivation of Theorem 1(a) on finite discrete distributions (`discretePairSet_probTvDist_ge`).
- [`Papers/arxiv_2212_05820/DyadicDiscretization.lean`](Papers/arxiv_2212_05820/DyadicDiscretization.lean): Dyadic grid partition and total variation error bound (`dyadicGridDiscretization`, `dyadicGridDiscretization_tv_error_le`, lines 496–504).
- [`Papers/arxiv_2212_05820/DyadicApproximation.lean`](Papers/arxiv_2212_05820/DyadicApproximation.lean): Tail-completed dyadic grid approximation (`dyadicGridProbDiscretization`, `dyadicGridProbDiscretization_tendsto`, lines 489–504).
- [`Papers/arxiv_2212_05820/MultivariateBounds.lean`](Papers/arxiv_2212_05820/MultivariateBounds.lean): Proposition 1 (`coord_abs_moment_sq_le`, `proposition_1`, Eq. `(3)`), squared-diagonal display counterexample (`prop1_proof_display_counterexample`), and multivariate/heavy-tail witnesses.
- [`Papers/arxiv_2212_05820/MainResults.lean`](Papers/arxiv_2212_05820/MainResults.lean): 4-point equal-mean sequence (`fourPointEqualMeanSeq`) and Theorem 1 (`theorem_1_a`, `theorem_1_b`, `theorem_1_c`, `theorem_1`).

## Source & Attribution

- **Title**: *Lower Bounds for the Total Variation Distance Given Means and Variances of Distributions*
- **Author(s)**: Tomohiro Nishiyama
- **Copyright**: Copyright © 2022 Tomohiro Nishiyama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05820 (`arXiv:2212.05820v2`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
