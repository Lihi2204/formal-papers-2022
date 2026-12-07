# A Novel Criterion for Global Incremental Stability of Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Robert Vrabel
- **Source**: `arXiv:2206.12945v1` (*Communications in Nonlinear Science and Numerical Simulation*, DOI: `10.1016/j.cnsns.2022.106700`, `ms.tex`)
- **Entrypoint**: `Papers/arxiv_2206_12945.lean` (`Papers.arxiv_2206_12945`)

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A novel criterion for global incremental stability of dynamical systems*
- **Author(s)**: Robert Vrabel
- **Copyright**: Copyright © 2022 Robert Vrabel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12945 (`arXiv:2206.12945v1`); DOI: https://doi.org/10.1016/j.cnsns.2022.106700; arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete Lean 4 formalization of `arXiv:2206.12945v1` with no omitted sections, no external `megatheorem` axioms, and no open-conjecture hypotheses.

The paper studies perturbed non-autonomous nonlinear ordinary differential equations

$$\dot{x} = f(x, t) + \delta(t), \qquad x \in \mathbb{R}^n, \quad t \ge t_0,$$

without assuming that the origin $x = 0$ is an equilibrium of either the nominal or the perturbed system, and establishes:

1. **Global incremental stability (GIS) via the logarithmic norm**: if there exist a continuous rate function $\alpha : [t_0, \infty) \to \mathbb{R}$ and a constant $\alpha_0 > 0$ such that $\mu[J_x f(x, t)] \le -\alpha(t) \le -\alpha_0 < 0$ on $\mathbb{R}^n \times [t_0, \infty)$, then any two solutions $x, x^*$ contract uniformly and exponentially, $|x(t) - x^*(t)| \le e^{-\alpha_0 (t - t_0)} |x(t_0) - x^*(t_0)|$, so the system is globally incrementally stable.
2. **Global convergence to the origin under potentially unbounded perturbations**: if additionally $|f(0, t) + \delta(t)| / \alpha(t) \to 0$ as $t \to \infty$, then every solution converges to $0$ as $t \to \infty$.
3. **Generalizations of the Demidovich criterion and variable-rate contraction**: equivalence of Demidovich's weighted quadratic condition $\frac{1}{2}(P J_x F + J_x^T F P) \prec 0$ with $\mu_P[J_x F(x, t)] \le -\alpha < 0$, strict extension to norms not induced by any inner product (such as $\ell^\infty$), and non-exponential mutual convergence and attraction under $\int_{t_0}^\infty \alpha(\tau)\,d\tau = \infty$.
4. **Sharpness on a planar nonlinear system**: exact Euclidean logarithmic-norm calculation, global existence and uniqueness of solutions, convergence to $(0, 0)^T$ under unbounded $o(t^3)$ perturbations, and explicit convergence to $(0, 4)^T \ne (0, 0)^T$ under a borderline $O(t^3)$ perturbation.

Core definitions and main theorems in `Preliminaries.lean` and `MainTheorem.lean` are proved on general real Banach spaces (`[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`), with specializations to continuous linear equivalences, $\ell^p$ coordinate spaces `WithLp p (n → ℝ)`, weighted positive-definite inner-product norms `Matrix.qNorm P`, `EuclideanSpace ℝ (Fin 2)`, and $\mathbb{R}$.

## Section-to-Module Mapping

| Paper section / item (`ms.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Section 2, Eq. (1) | `Preliminaries.lean` | `Papers.arxiv_2206_12945.IsPerturbedODESol` |
| Section 2, Definition 1 | `Preliminaries.lean` | `Papers.arxiv_2206_12945.IsPositivelyInvariantFrom`, `Papers.arxiv_2206_12945.IsIncrementallyAsymptoticallyStableOn`, `Papers.arxiv_2206_12945.IsGloballyIncrementallyStable`, `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_exp_decay`, `Papers.arxiv_2206_12945.exists_isIncrementallyAsymptoticallyStableOn_proper_witness` |
| Section 2.1, Lemma 1, Appendix | `Preliminaries.lean` | `Papers.arxiv_2206_12945.isGreatest_norm_image_sphere`, `Papers.arxiv_2206_12945.spatialJacobian`, `Papers.arxiv_2206_12945.jacobianMatrix`, `Papers.arxiv_2206_12945.lpJacobianMatrix`, `Papers.arxiv_2206_12945.integral_spatialJacobian_zero`, `Papers.arxiv_2206_12945.integral_spatialJacobian_sub`, `Papers.arxiv_2206_12945.integral_jacobianMatrix_mulVec` |
| Section 2.1, Eqs. (2)–(3), Properties `(P1)`–`(P5)` | `Preliminaries.lean` | `Papers.arxiv_2206_12945.weightedLogNorm`, `Papers.arxiv_2206_12945.tendsto_weightedLogNorm`, `Papers.arxiv_2206_12945.weightedLogNorm_eq_half_maxEigenvalue_sqrtConj`, `Papers.arxiv_2206_12945.weightedLogNorm_one_eq_half_maxEigenvalue`, `Papers.arxiv_2206_12945.IsFundamentalMatrixSol`, `Papers.arxiv_2206_12945.fundamentalMatrix_norm_bounds`, `Papers.arxiv_2206_12945.fundamentalMatrix_qOpNorm_bounds`, `Papers.arxiv_2206_12945.linearODESol_norm_bounds`, `Papers.arxiv_2206_12945.linearODESol_qNorm_bounds`, `Papers.arxiv_2206_12945.exists_isFundamentalMatrixSol_weighted_witness` |
| Section 3, Theorem 1 (Eqs. (4)–(6)) | `MainTheorem.lean` | `Papers.arxiv_2206_12945.segmentJacobian`, `Papers.arxiv_2206_12945.logNorm_segmentJacobian_le`, `Papers.arxiv_2206_12945.norm_le_exp_neg_integral_add_integral`, `Papers.arxiv_2206_12945.integral_exp_neg_integral_eq_div`, `Papers.arxiv_2206_12945.norm_sub_le_exp_of_logNorm_le`, `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_logNorm_le`, `Papers.arxiv_2206_12945.tendsto_zero_of_logNorm_le`, `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_equiv_logNorm_le`, `Papers.arxiv_2206_12945.tendsto_zero_of_equiv_logNorm_le`, `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_lpLogNorm_le`, `Papers.arxiv_2206_12945.real_tendsto_zero_of_deriv_le`, `Papers.arxiv_2206_12945.exists_theorem_main_nonautonomous_noneq_witness` |
| Section 3, Remark 1 (Eq. (7)) | `Demidovich.lean` | `Papers.arxiv_2206_12945.demidovichMatrix`, `Papers.arxiv_2206_12945.isGreatest_demidovichMatrix_rayleigh_weightedLogNorm`, `Papers.arxiv_2206_12945.weightedLogNorm_jacobianMatrix_le_iff_demidovichMatrix_le`, `Papers.arxiv_2206_12945.exists_demidovichMatrix_neg_def_iff_weightedLogNorm_le`, `Papers.arxiv_2206_12945.qNorm_sub_le_exp_of_weightedLogNorm_le`, `Papers.arxiv_2206_12945.euclidean_exp_decay_and_gis_of_demidovichMatrix_neg_def`, `Papers.arxiv_2206_12945.tendsto_zero_of_weightedLogNorm_le`, `Papers.arxiv_2206_12945.not_exists_posDef_qNorm_eq_lp_top`, `Papers.arxiv_2206_12945.lp_top_exp_decay_and_gis_demidovichGapMatrix`, `Papers.arxiv_2206_12945.exists_demidovich_nonDiag_weighted_witness` |
| Section 3, Remark 2 | `MainTheorem.lean` | `Papers.arxiv_2206_12945.norm_sub_le_exp_neg_integral_of_logNorm_le`, `Papers.arxiv_2206_12945.tendsto_sub_zero_of_logNorm_le_of_tendsto_integral_atTop`, `Papers.arxiv_2206_12945.tendsto_zero_of_logNorm_le_of_tendsto_integral_atTop`, `Papers.arxiv_2206_12945.exists_variableRate_nonUniform_witness` |
| Section 4, Example 1 (Eq. (8), Figs. 1–2) | `SimulationExample.lean` | `Papers.arxiv_2206_12945.existsUnique_isPerturbedODESol`, `Papers.arxiv_2206_12945.planarExampleField`, `Papers.arxiv_2206_12945.planarExampleDiscriminant`, `Papers.arxiv_2206_12945.planarExampleDiscriminant_eq_add_sq`, `Papers.arxiv_2206_12945.logNorm_spatialJacobian_planarExampleField`, `Papers.arxiv_2206_12945.existsUnique_isPerturbedODESol_planarExampleField`, `Papers.arxiv_2206_12945.logNorm_planarExampleField_cubic_le`, `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_planarExampleField_cubic`, `Papers.arxiv_2206_12945.tendsto_zero_planarExampleField_cubic_of_isLittleO`, `Papers.arxiv_2206_12945.fig1Perturbation`, `Papers.arxiv_2206_12945.existsUnique_fig1_solution_and_tendsto_zero`, `Papers.arxiv_2206_12945.fig2Perturbation`, `Papers.arxiv_2206_12945.tendsto_fig2_solution` |
