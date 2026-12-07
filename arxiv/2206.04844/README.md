# Hu–Liu (`arXiv:2206.04844v1`): Exact $\ell_1$ Penalty for MPGCCs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Yukuan Hu and Xin Liu
- **Title**: *The Exactness of the $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized Complementarity Constraints*
- **Source**: `L1EP-submit.tex` (`arXiv:2206.04844v1`, submitted 2022-06-09; published in *Fundamental Research* (2023), DOI `10.1016/j.fmre.2023.04.006`, as recorded in `.source/NOTICE`)
- **Modules**: [Papers/arxiv_2206_04844/](Papers/arxiv_2206_04844/)

## Source & Attribution

- **Title**: *The Exactness of the $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized Complementarity Constraints*
- **Author(s)**: Yukuan Hu, Xin Liu
- **Copyright**: Copyright © 2022 Yukuan Hu, Xin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04844 (`arXiv:2206.04844v1`); DOI: https://doi.org/10.1016/j.fmre.2023.04.006; Fundamental Research (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

- **Compiled TeX coverage**: Covers all compiled mathematical statements across Sections 1–4 of `L1EP-submit.tex`, including the Section 2 multi-marginal optimal transport (MOT) instance and failure of the Luo–Pang–Ralph error bound (Theorem 1), extreme-point attainment (Lemma 1), partial and full $\ell_1$ exactness (Theorem 2, Lemma 2, Theorem 3), the LPCC specialization ($n = 2$, affine objective), the general multi-affine equality-constrained extension in Section 4, and the applicability of exact penalization to the MOT instance itself.
- **Cited background remark**: In Section 2 (`L1EP-submit.tex:241`), optimality of $Z^*$ for the continuous 1D repulsive multi-marginal optimal transport model is cited from Colombo–De Pascale–Di Marino (2015) only as motivation for choosing $Z^*$; feasibility of $Z^*$ for $4 \mid K$, its objective value $416/3$ at $K = 8$, Theorem 1 for all $K > 4$ with $4 \mid K$, and exactness of the $\ell_1$ penalty for all $K \ge 4$ are all verified directly in Lean.

## Formalization Notes

1. **Omitted feasibility hypothesis $\mathcal{F} \ne \emptyset$ in exactness theorems (`L1EP-submit.tex:349–351`, `372–374`, `386–388`, `409–415`, `arXiv:2206.04844v1`)**:
   - Theorems 2 and 3 and Lemma 2 state only Assumption 1 ($\Omega = \prod_{i=1}^n \Omega_i^+$ is nonempty and compact), without explicitly assuming nonemptiness of the complementarity-constrained feasible set $\mathcal{F}$. However, the proof of Theorem 2 (`L1EP-submit.tex:359`) picks an arbitrary feasible point $\mathbf{z} \in \mathcal{F}$. When $\Omega$ is a nonempty compact product of convex polyhedra with $\mathcal{F} = \emptyset$, Lemma 1 still guarantees $\bar S_\beta^{\mathrm{opt}} \ne \emptyset$ and $S_\beta^{\mathrm{opt}} \ne \emptyset$ for all $\beta \in \mathbb{R}$, whereas $S^{\mathrm{opt}} = \emptyset$, falsifying $\bar S_\beta^{\mathrm{opt}} \subseteq S^{\mathrm{opt}}$, Lemma 2, and $S_\beta^{\mathrm{opt}} = S^{\mathrm{opt}}$ for all $\beta > 0$. Similarly, the Section 4 extension (`L1EP-submit.tex:409–415`) leaves compactness/nonemptiness of $\prod_{i=1}^n \Omega_i$ and nonemptiness of $\{ \mathbf{z} \in \prod_{i=1}^n \Omega_i \mid h_j(\mathbf{z}) = 0 \ \forall j \}$ implicit.
   - **Verified counterexamples under all stated hypotheses**:
     - `Papers.arxiv_2206_04844.erratum_partial_exact_penalty_counterexample`, `Papers.arxiv_2206_04844.erratum_one_not_extreme_counterexample`, and `Papers.arxiv_2206_04844.erratum_exact_penalty_counterexample` (`MotExactnessAndCounterexamples.lean`) on `erratumOmega` ($\Omega_0 = [1, 2]^2$, $\Omega_1 = \{ \mathbf{x} \in [0, 1]^2 \mid x_1 + x_2 \ge 1 \}$, $f = 0$), which satisfies polyhedrality, nonemptiness, compactness, and Lemma 1 (`erratum_extreme_optimal_holds`) while `erratumFeasibleSet_eq_empty` holds.
     - `Papers.arxiv_2206_04844.motVecFeasibleSet_two_eq_empty` and `Papers.arxiv_2206_04844.motVec_partial_exact_penalty_fails_two` (`MotExactnessAndCounterexamples.lean`), showing that Section 2's MOT instance at $K = 2$ satisfies Assumption 1, polyhedrality, multi-affinity, and Lemma 1 yet has empty feasible set, contrasting with $K \ge 4$ (`motMatrixFeasibleSet_nonempty`, `motVec_exact_penalty`).
   - **Repaired statements**: `Papers.arxiv_2206_04844.general_partial_exact_penalty`, `Papers.arxiv_2206_04844.general_one_not_extreme`, `Papers.arxiv_2206_04844.general_exact_penalty`, `Papers.arxiv_2206_04844.general_multiaffine_penaltySum_exact`, `Papers.arxiv_2206_04844.mpgcc_partial_exact_penalty`, `Papers.arxiv_2206_04844.mpgcc_one_not_extreme`, `Papers.arxiv_2206_04844.mpgcc_exact_penalty`, and `Papers.arxiv_2206_04844.conclusions_multiaffine_exact_penalty` include explicit feasible-set nonemptiness (and domain nonemptiness/compactness in Section 4).

2. **Block dimension of $R$ in the `(P)` reformulation of the MOT instance (`L1EP-submit.tex:230–233`, `arXiv:2206.04844v1`)**:
   - After vectorizing $X_i \in \mathbb{R}^{K \times K}$ into $\mathbf{x}_i := \mathrm{vec}(X_i) \in \mathbb{R}^{K^2}$, the manuscript writes $R = \frac{1}{2}\begin{bmatrix} 0 & C \otimes I \\ C \otimes I & 0 \end{bmatrix}$ in $\langle \mathbf{x}_i, R \mathbf{x}_j \rangle$. As a $2 \times 2$ block matrix of $K^2 \times K^2$ blocks, `writtenMotPairMatrix` has dimension $2K^2 \times 2K^2$ (`writtenMotPairMatrix_card_ne`) rather than $K^2 \times K^2$; it realizes $\langle X_i, X_j C \rangle$ as the quadratic form on stacked pairs $(\mathbf{x}_i, \mathbf{x}_j) \in \mathbb{R}^{2K^2}$ (`writtenMotPairMatrix_quadForm`), while the $K^2 \times K^2$ coupling matrix for $\langle \mathbf{x}_i, R \mathbf{x}_j \rangle = \langle X_i, X_j C \rangle$ is $R = C \otimes I$ (`motCouplingMatrix`, `motVecObjective_vecTripleEquiv`).

3. **Notation and dimension conventions (`L1EP-submit.tex:225–241`, `415`)**:
   - At `L1EP-submit.tex:415`, the inline text writes "$h_j : \mathbb{R}^{mn} \to \mathbb{R}$ ($j = 1, \ldots, p$)" for the $q$ equality constraints $j = 1, \ldots, q$; `conclusions_multiaffine_exact_penalty` indexes the family by `Fin q`.
   - In Section 2's MOT instance, non-affinity of the objective (`not_isAffine_motMatrixObjective`) assumes $K \ge 2$ (as `motVecBlockSet 1 = ∅` at $K = 1$), and feasibility in `motVec_exact_penalty` holds for all $K \ge 4$.

## Problem Formulation

Given block dimensions $n, m \in \mathbb{N}$, convex polyhedra $\Omega_1, \ldots, \Omega_n \subseteq \mathbb{R}^m$ with nonnegative slices $\Omega_i^+ := \Omega_i \cap \mathbb{R}^m_+$ and product $\Omega := \prod_{i=1}^n \Omega_i^+$, and a multi-affine objective $f : \mathbb{R}^{mn} \to \mathbb{R}$, the paper studies
$$\min_{\mathbf{z}} f(\mathbf{x}_1,\ldots,\mathbf{x}_n) \quad \text{s.t.} \quad \mathbf{x}_i \in \Omega_i^+,\quad \langle \mathbf{x}_i, \mathbf{x}_j \rangle = 0 \ \ (\forall\, i \ne j),$$
together with its $\ell_1$-penalized problem $(P_\beta)$ with objective $f_\beta(\mathbf{z}) := f(\mathbf{z}) + \beta\,p(\mathbf{z})$, where
$$p(\mathbf{z}) := \sum_{i=1}^n \sum_{j > i} \langle \mathbf{x}_i, \mathbf{x}_j \rangle.$$
All vector blocks live on canonical `EuclideanSpace ℝ (Fin m)` and block tuples on `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))`.

## Module Structure and Source Mapping

All public declarations live inside `namespace Papers.arxiv_2206_04844`.

| Source Location (`L1EP-submit.tex`) | Mathematical Content | Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (`L1EP-submit.tex:150`), Section 3 (`L1EP-submit.tex:327–345`) | Block updates on `PiLp 2`, multi-affine functions `IsMultiAffine`, `IsMultiAffineLp`, continuity | [`MultiAffine.lean`](Papers/arxiv_2206_04844/MultiAffine.lean) | `blockUpdate`, `IsMultiAffine`, `IsMultiAffineLp`, `IsMultiAffineLp.affineMap`, `IsMultiAffineLp.continuous` |
| Section 1 (`L1EP-submit.tex:150`), Assumption 1, Lemma 1, Theorem 2, Lemma 2, Theorem 3 | Nonnegative slices `nonnegSlice`, polytope extreme points, Bauer's minimum principle, optimal-face elimination | [`PolyhedralProducts.lean`](Papers/arxiv_2206_04844/PolyhedralProducts.lean) | `nonnegSlice`, `isPolytope_nonnegSlice`, `extremePoints_productSet`, `extremePoints_productSet_finite`, `exists_extremePoint_isMinOn_affine`, `mem_convexHull_extremePoints_isMinOn`, `affine_eq_zero_of_mem_convexHull_extremePoints_isMinOn` |
| Section 2 (Eqs. (2.1), (2.4), `L1EP-submit.tex:216–265`) | MOT MPGCC (matrix & Kronecker `(P)` forms), `writtenMotPairMatrix`, non-LPCC & strict-complementarity failure, reference feasible point $Z^*$ | [`MotInstance.lean`](Papers/arxiv_2206_04844/MotInstance.lean) | `motCostMatrix`, `motMatrixFeasibleSet`, `motConstraintMatrix`, `motCouplingMatrix`, `motVecObjective`, `writtenMotPairMatrix_quadForm`, `not_strict_complementarity_of_mem_matrixFeasibleSet`, `not_isAffine_motMatrixObjective`, `motOptTriple`, `motOptTriple_mem_matrixFeasibleSet`, `motOptTriple_eight_objective` |
| Section 2 (Theorem 1, Eqs. (2.6)–(2.8), `L1EP-submit.tex:267–313`) | Perturbation $Z(\varepsilon)$ and failure of the Luo–Pang–Ralph error bound for $K > 4$, $4 \mid K$ | [`MultiMarginalOTCounterexample.lean`](Papers/arxiv_2206_04844/MultiMarginalOTCounterexample.lean) | `motPerturbTriple`, `motMatrixPenalty_motPerturbTriple`, `dist_motVecOptTriple_motVecPerturbTriple`, `tendsto_motVecPerturbTriple`, `sqrt_mul_le_infDist_motPerturbTriple`, `pos_limsup_infDist_div_motPerturbTriple`, `not_exists_errorBound_motExample`, `not_exists_errorBound_motExample_finSq`, `not_exists_errorBound_motExample_eight` |
| Section 1.3 (`L1EP-submit.tex:208`), Assumption 1, Lemma 1, Theorem 2, Section 4 | General problem sets, extreme-point attainment, `exactPenaltyThreshold`, partial exact penalty | [`GeneralExactPenalty.lean`](Papers/arxiv_2206_04844/GeneralExactPenalty.lean) | `feasibleSet`, `optSet`, `penaltyObj`, `penaltyOptSet`, `extremePenaltyOptSet`, `extremeOptSet`, `exactPenaltyThreshold`, `penaltyOptSet_nonempty`, `exists_extremePoint_isMinOn_productSet`, `general_partial_exact_penalty`, `partial_exact_penalty_of_exactPenaltyThreshold_le` |
| Lemma 2, Theorem 3, Section 4 (`L1EP-submit.tex:372–415`) | Optimal-face block induction and general exact $\ell_1$ penalty | [`FullExactPenalty.lean`](Papers/arxiv_2206_04844/FullExactPenalty.lean) | `nonExtremeBlocks`, `mem_optSet_of_card_nonExtremeBlocks_le`, `general_atMostOne_not_extreme`, `general_one_not_extreme`, `general_exact_penalty`, `general_multiaffine_penaltySum_exact` |
| Sections 1, 3–4 (Eqs. (1.1), (1.4), (P), (P$_\beta$), Assumption 1, Lemma 1, Theorem 2, Lemma 2, Theorem 3) | MPGCC `(P)` / `(P_\beta)` specialization, LPCC coverage, Section 4 multi-constraint extension | [`ComplementarityExactness.lean`](Papers/arxiv_2206_04844/ComplementarityExactness.lean) | `mpgccOmega`, `compPenalty`, `mpgccFeasibleSet`, `mpgccOptSet`, `mpgccPenaltyOptSet`, `mpgccExactThreshold`, `mpgcc_extreme_optimal`, `mpgcc_partial_exact_penalty`, `mpgcc_one_not_extreme`, `mpgcc_exact_penalty`, `lpcc_exact_penalty`, `conclusions_multiaffine_exact_penalty` |
| Sections 2–3 (Eq. (2.1), Theorem 2, Lemma 2, Theorem 3, feasibility counterexamples) | MOT exactness ($K \ge 4$) and empty-feasible-set counterexamples (`erratumOmega`, MOT at $K = 2$) | [`MotExactnessAndCounterexamples.lean`](Papers/arxiv_2206_04844/MotExactnessAndCounterexamples.lean) | `motFinSqPolyhedron`, `motFinSqObjective`, `motMatrixFeasibleSet_nonempty`, `motVec_exact_penalty`, `motVec_exact_penalty_and_no_errorBound`, `erratum_partial_exact_penalty_counterexample`, `erratum_one_not_extreme_counterexample`, `erratum_exact_penalty_counterexample`, `motVecFeasibleSet_two_eq_empty`, `motVec_partial_exact_penalty_fails_two` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2206_04844'
```
