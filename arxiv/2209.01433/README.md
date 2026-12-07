# A note on quadratic constraints with indicator variables: Convex hull description and perspective relaxation (`arXiv:2209.01433`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrés Gómez and Weijun Xie, *A note on quadratic constraints with indicator variables: Convex hull description and perspective relaxation* (`arXiv:2209.01433v1`, math.OC, 2022).

All compiled definitions, lemmas, propositions, theorems, examples, and mathematical remarks in `main.tex` are formalized inside `namespace Papers.arxiv_2209_01433` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 empirical benchmark plots (`Figure 1`, `k5b5.pdf`–`k20b20.pdf` and CPLEX timing tables) are computational experiments and carry no formal theorem obligation beyond the mathematical formulations in Section 6.1.

## Source & Attribution

- **Title**: *A note on quadratic constraints with indicator variables: Convex hull description and perspective relaxation*
- **Author(s)**: Andrés Gómez, Weijun Xie
- **Copyright**: Copyright © 2022 Andrés Gómez, Weijun Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01433 (`arXiv:2209.01433v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2209_01433.lean` — Top-level export module (`Papers.arxiv_2209_01433`).
- `Papers/arxiv_2209_01433/Defs.lean` — Core Euclidean carriers (`Euc`, `binaryCube`, `unitCube`, `cardLeBinarySet`, `cardEqBinarySet`), extended division `extDiv` (`0/0 = 0`, `a/0 = ±∞`), feasible sets `indicatorQuadSet` ($X$), `polyBaseSet` ($P_0(\bm\alpha)$), `polyHullSet` ($P(\bm\alpha)$), `natRelaxSet` ($C(\bm\alpha)$), `interNatRelaxSet` ($\bar C$), `perspRelaxSet` ($R_{\text{persp}}$), `discreteUncertaintySet` ($\mathcal{U}$), `perspApproxInnerSet`, `robustSocpFeasibleSet`, and top-$k$ ratio sum `largestKSum`.
- `Papers/arxiv_2209_01433/Projection.lean` — Continuous projection lemmas (`isLeast_linObj_fiber`, `isLeast_linObj_indicatorQuadSet_iff`, `discreteObj_le_linObj_of_abs_sum_le`, `optPolyVec_abs_sum_and_obj`) and Section 1 applications (ellipsoidal change of variables, sparse PCA feasible set, general convex quadratic conic lift `mem_quadIndicatorSet_iff_exists_quadConicLiftSet`).
- `Papers/arxiv_2209_01433/NPHardness.lean` — Section 2 Lagrangian dual (`isLeast_optDiagFixedLagrangian_of_pos`, `isGreatest_optDiagFixedDual`), Turing-machine Karp reduction from `posPartitionLanguage` (`polyTimeManyOneReducible_posPartition_optDiag`, `prop_np_hard`, `optDiagLanguage_witness_separation`), and Remark 1 (`isLeast_discreteObj_zero_cardEq`, `convexHull_sparseUnitBall_eq_proj_perspRelax`, `remark_polySolvable_not_ideal_for_nonzero_c`).
- `Papers/arxiv_2209_01433/ConvexHull.lean` — Section 3 validity (`convexHull_indicatorQuadSet_subset_polyHullSet`), optimality (`prop_optD`), convex hull intersection (`convexHull_indicatorQuadSet_eq_iInter_polyHullSet`), Examples 1–2 (`polyHullSet_stdBasisVec`, `polyHullSet_onesVec_cardEqBinarySet`, `sum_abs_le_sqrt_of_mem_convexHull_cardEqBinarySet`), and Section 4.1 submodular inequalities (`isPolymatroidFn_sqrtWeightFn`, `submodular_ineq1_valid`, `submodular_ineq2_valid`) and base facet theorem (`base_ineq_valid`, `baseIneqFace_isExposed`, `base_ineq_facet_defining`).
- `Papers/arxiv_2209_01433/NaturalRelaxation.lean` — Section 4.2 natural convex relaxation `C(α)` (`convex_natRelaxSet`, `isLeast_linObj_natRelaxSet_iff`), edge optimality and $(4/5, 5/4)$ approximation bounds with sharpness witness (`prop_relax_face_le_one`, `prop_relax_edge`, `prop_relax_approx`, `prop_relax`, `prop_relax_sharpness`), perspective equivalence (`interNatRelaxSet_eq_perspRelaxSet`), and Remark 2 (`remark_bigM_not_implied_by_perspRelax`).
- `Papers/arxiv_2209_01433/RobustCounterpart.lean` — Section 5 Fenchel dual (`lem_fenchel_isGreatest_of_pos`, `lem_fenchel_zero_zero`, `lem_fenchel_isLUB`), closed-form and rotated-cone SOCP reformulations (`prop_counterpart_isGLB`, `prop_counterpart_isLeast`, `convex_robustSocpFeasibleSet`), worst-case MIO equivalence (`discreteUncertaintySet_eq_mio`), and conservative / $5/4$-approximation guarantees (`robust_persp_conservative_and_approx`).
- `Papers/arxiv_2209_01433/Computations.lean` — Section 6 portfolio simplex (`portfolioSimplex`, `convex_portfolioSimplex`), ellipsoidal uncertainty SOCP (`isGreatest_ellipsoidUncertaintyInnerSet`), and budgeted uncertainty LP reformulation (`budgetedUncertainty_fiber_eq_correctedLP`, `budgetedUncertainty_eq_correctedLP`, `budgetedLP_printed_counterexample`, `budgetedLP_printed_underestimation_counterexample`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2209_01433.*`) |
|---|---|
| §1 Set $X$, big-M constraint (1), scaling (`main.tex:35-42`) | `indicatorQuadSet`, `indicatorQuadSet_eq_bigM`, `ellipsoidScale_mem_indicatorQuadSet_iff`, `extDiv` |
| §1.1 Sparse PCA (2) (`main.tex:48-54`) | `sparsePCAFeasibleSet_eq_indicatorQuadSet` |
| §1.1 General quadratic conic lift (3)–(4) (`main.tex:57-64`) | `mem_quadIndicatorSet_iff_exists_quadConicLiftSet` |
| §1.1–1.2 Uncertainty set (6), perspective relaxation $R_{\text{persp}}$ (7) (`main.tex:73-83`) | `discreteUncertaintySet`, `perspRelaxSet` |
| §2 Proposition 1 (`prop:NP`, `main.tex:104-130`) | `isLeast_optDiagFixedLagrangian_of_pos`, `isGreatest_optDiagFixedDual`, `mem_optDiagLanguage_iff_discrete`, `polyTimeManyOneReducible_posPartition_optDiag`, `prop_np_hard`, `optDiagLanguage_witness_separation` |
| §2 Remark 1 (`rem:polySolvable`, `main.tex:132-140`) | `isLeast_discreteObj_zero_cardEq`, `convexHull_sparseUnitBall_eq_proj_perspRelax`, `remark_polySolvable_not_ideal_for_nonzero_c` |
| §3 Definition 1 ($P_0(\bm\alpha), P(\bm\alpha)$, `main.tex:146-152`) | `polyBaseSet`, `polyHullSet` |
| §3 Proposition 2 (`prop:valid`, `main.tex:157-168`) | `indicatorQuadSet_subset_polyBaseSet`, `convexHull_indicatorQuadSet_subset_polyHullSet` |
| §3 Proposition 3 (`prop:optD`, `main.tex:171-196`) | `isLeast_linObj_polyBaseSet_iff`, `isLeast_linObj_polyHullSet_iff`, `prop_optD` |
| §3 Theorem 1 (`theo:hull`, `main.tex:199-214`) | `convexHull_indicatorQuadSet_eq_iInter_polyHullSet` |
| §3 Example 1 (`ex:bigM`, `main.tex:218-223`) | `polyHullSet_stdBasisVec` |
| §3 Example 2 (`ex:card`, `main.tex:225-231`) | `convexHull_cardEqBinarySet`, `polyHullSet_onesVec_cardEqBinarySet`, `sum_abs_le_sqrt_of_mem_convexHull_cardEqBinarySet` |
| §4.1 Submodular inequalities (17a)–(17b) and base facet (18) (`main.tex:251-260`) | `isPolymatroidFn_sqrtWeightFn`, `submodular_ineq1_valid`, `submodular_ineq2_valid`, `base_ineq_valid`, `baseIneqFace_isExposed`, `base_ineq_facet_defining` |
| §4.2 Proposition 4 (`prop:relax`, `main.tex:280-290`) | `isLeast_linObj_natRelaxSet_iff`, `prop_relax_face_le_one`, `prop_relax_edge`, `prop_relax_approx`, `prop_relax`, `prop_relax_sharpness` |
| §4.2 Proposition 5 (`prop:perspective`, `main.tex:299-318`) | `natRelax_forall_iff_bddAbove_and_extDiv`, `interNatRelaxSet_eq_perspRelaxSet` |
| §4.2 Remark 2 (big-M not implied by $R_{\text{persp}}$, `main.tex:320-322`) | `remark_bigM_not_implied_by_perspRelax` |
| §5 Perspective approximation (23) & $5/4$ bound (`main.tex:344-348`) | `isGreatest_perspApproxInnerSet`, `isGreatest_discreteUncertaintySet`, `robust_persp_conservative_and_approx` |
| §5 Proposition 6 (`prop:counterpart`, `main.tex:351-363, 375-390`) | `prop_counterpart_isGLB`, `prop_counterpart_isLeast`, `convex_robustSocpFeasibleSet` |
| §5 Lemma 1 (`lem:fenchel`, `main.tex:367-373`) | `lem_fenchel_isGreatest_of_pos`, `lem_fenchel_zero_zero`, `lem_fenchel_isLUB` |
| §6.1 Portfolio simplex, budgeted & ellipsoidal approximations, MIO (25) (`main.tex:396-429`) | `portfolioSimplex`, `isGreatest_ellipsoidUncertaintyInnerSet`, `budgetedUncertainty_eq_correctedLP`, `discreteUncertaintySet_eq_mio` |

## Formalization Notes

- **Section 6.1 Budgeted-uncertainty LP objective (`main.tex:406-410`, `arXiv:2209.01433v1`)**: The dual linear program displayed for the budgeted uncertainty problem with box constraints $|x_i| \le \sqrt{b}/d_i$ and cardinality constraint $\sum_{i=1}^n z_i \le k$ prints the objective $\tilde{\bm a}'\bm y + b\mu + \sum_{i=1}^n t_i$ with coefficient $b$ on $\mu$ rather than the cardinality parameter $k$ (`k \mu`). In `Papers/arxiv_2209_01433/Computations.lean`, we prove two concrete counterexamples on the portfolio simplex $Y = \mathrm{portfolioSimplex}\; 2$ with $\tilde{\bm a} = 0$ and $\bm d = \mathbf{e}$ showing that the printed objective `budgetedLPObjPrinted` disagrees with the budgeted-uncertainty robust problem in both directions:
  - `Papers.arxiv_2209_01433.budgetedLP_printed_counterexample` ($b = 4, k = 1$): the budgeted-uncertainty problem and corrected LP have optimal value $1$, whereas the printed LP attains $2 \neq 1$.
  - `Papers.arxiv_2209_01433.budgetedLP_printed_underestimation_counterexample` ($b = 1, k = 2$): the budgeted-uncertainty problem and corrected LP have optimal value $1$, whereas the printed LP attains $1/2 < 1$ (failing conservativeness).
  Replacing $b\mu$ by $k\mu$ (`budgetedLPObjCorrected`) restores exact LP duality, proved in `Papers.arxiv_2209_01433.budgetedUncertainty_fiber_eq_correctedLP` and `Papers.arxiv_2209_01433.budgetedUncertainty_eq_correctedLP`.
