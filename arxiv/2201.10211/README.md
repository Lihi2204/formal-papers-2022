# An active-set method for sparse approximations. Part I: Separable $\ell_1$ terms (`arXiv:2201.10211v2`)

Lean 4 (`v4.36.0`) formalization of **Spyridon Pougkakiotis, Jacek Gondzio, and Dionysios S. Kalogerias**, *"An active-set method for sparse approximations. Part I: Separable $\ell_1$ terms"*, `arXiv:2201.10211v2` (`SSN_PMM_report.tex`).

## Formalization Notes

The notes below record minor typographical/boundary discrepancies observed in the staged LaTeX source `SSN_PMM_report.tex` of **`arXiv:2201.10211v2`** (Spyridon Pougkakiotis, Jacek Gondzio, and Dionysios S. Kalogerias, *"An active-set method for sparse approximations. Part I: Separable $\ell_1$ terms"*), together with two minor algorithmic parameterizations retained from `arXiv:2201.10211v1`. Each typographical/boundary item is accompanied by a compiling Lean 4 counterexample on genuine convex quadratic programming carriers satisfying all standing assumptions of the paper, together with the amended statement proved under standard Lean axioms. (Note: `arXiv:2201.10211v1` printed `\min` in Equation `(D)`, which was corrected to `\max` in `arXiv:2201.10211v2`; `Papers.arxiv_2201_10211.erratum_dualObjective_not_min_and_unbounded_below` in [`ProblemDuality.lean`](Papers/arxiv_2201_10211/ProblemDuality.lean) verifies the maximization direction.)

---

### 1. Interchanged Component Labels `u'` and `v'` in Equation `(2.10)`

- **Source location**: Section 2.2, Equation `(2.10)` (`SSN_PMM_report.tex`, `\label{maximal monotone operator associated to primal-dual problem}` of `arXiv:2201.10211v2`).
- **Note**: Equation `(2.10)` defines $T_\ell : \mathbb{R}^{2n+m} \rightrightarrows \mathbb{R}^{2n+m}$ on $(x, y, z) \in \mathbb{R}^n \times \mathbb{R}^m \times \mathbb{R}^n$ as
  $$T_\ell(x, y, z) \coloneqq \{(u', v', w') : v' \in Q x + c - A^\top y + z + \partial g(x),\; u' = A x - b,\; w' + x \in \partial \delta_{\mathcal{K}}^*(z)\},$$
  interchanging the labels $u'$ and $v'$ relative to Equation `(2.11)` (which pairs $u'^\top x - v'^\top y - w'^\top z$, requiring $u' \in \mathbb{R}^n$ and $v' \in \mathbb{R}^m$) and the proof of Proposition 1 (which places the primal subgradient residual in the first slot and $A x_{k+1} - b$ in the second slot). When $m \neq n$ the swapped tuple has mismatched dimensions $\mathbb{R}^m \times \mathbb{R}^n \times \mathbb{R}^n$; even when $m = n$, placing $A x - b$ in the first slot and $Q x + c - A^\top y + z + \partial g(x)$ in the second slot breaks monotonicity.
- **Lean counterexample**: `Papers.arxiv_2201_10211.erratum_literalSwappedKKTOperator_not_monotone` in [`ProblemDuality.lean`](Papers/arxiv_2201_10211/ProblemDuality.lean) (on the feasible instance $n = m = 1$, $Q = 1$, $A = 1$, $b = 0$, $c = 0$, $D = 0$, $\mathcal{K} = [-2, 2]$, $(0, 0, 0) \in T_{\text{swapped}}(0, 0, 0)$ and $(0, -1, 0) \in T_{\text{swapped}}(0, 1, 0)$ yield inner product $-1 < 0$).
- **Formalized statement**: `Papers.arxiv_2201_10211.kktOperator` and `Papers.arxiv_2201_10211.isMaximalMonotone_kktOperator` in [`KKTOperator.lean`](Papers/arxiv_2201_10211/KKTOperator.lean).

---

### 2. Omitted Proximal Operator $P_k$ on First Argument in Equation `(2.14)`

- **Source location**: Section 2.2, Equation `(2.14)` (`SSN_PMM_report.tex`, `\label{non-expansiveness of P_k}` of `arXiv:2201.10211v2`).
- **Note**: Equation `(2.14)` states non-expansiveness of $P_k = (R_k + \beta_k T_\ell)^{-1} R_k$ for all $p_1 = (u_1, v_1, w_1)$ and $p_2 = (u_2, v_2, w_2)$ in $\mathbb{R}^{2n+m}$ as
  $$\|(u_1, v_1, w_1) - P_k(u_2, v_2, w_2)\|_{R_k} \le \|(u_1, v_1, w_1) - (u_2, v_2, w_2)\|_{R_k},$$
  omitting $P_k$ on the first tuple $(u_1, v_1, w_1)$ on the left-hand side (as confirmed by the subsequent remark that $P_k(x^*, y^*, z^*) = (x^*, y^*, z^*)$ when $(x^*, y^*, z^*) \in T_\ell^{-1}(0)$, and by the proof of Proposition 1, which applies non-expansiveness to $\|P_k(\tilde{p}) - P_k(p_k)\|_{R_k}$). Without $P_k$ on the first argument, taking $p_1 = p_2 \notin T_\ell^{-1}(0)$ makes the right-hand side $0$ while the left-hand side $\|p_1 - P_k(p_1)\|_{R_k}$ is strictly positive.
- **Lean counterexample**: `Papers.arxiv_2201_10211.erratum_literal_nonexpansive_display_false` in [`ProximalMultiplier.lean`](Papers/arxiv_2201_10211/ProximalMultiplier.lean) (counterexample to the literal display on the feasible 1D instance $n = m = 1$, $Q = 1$, $A = 1$, $b = 0$, $c = 0$, $D = 0$, $\mathcal{K} = [-2, 2]$, $\tau = \beta = 1$).
- **Formalized statement**: `Papers.arxiv_2201_10211.metricNorm_pmmProxOp_sub_le` in [`ProximalMultiplier.lean`](Papers/arxiv_2201_10211/ProximalMultiplier.lean).

---

### 3. Degenerate Singleton-Interval Case $l_i = u_i$ in Coordinatewise Clarke Subdifferential of $\Pi_{[l_i, u_i]}$

- **Source location**: Section 3, unnumbered display following Equation `(3.3)` (`SSN_PMM_report.tex` of `arXiv:2201.10211v2`).
- **Note**: Under the standing box assumption $a_l \le a_u$ (Section 1), the display characterizes the scalar Clarke subdifferential of $\Pi_{[l_i, u_i]}$ as
  $$\partial_{w_i}^C\bigl(\Pi_{[l_i, u_i]}(w_i)\bigr) = \begin{cases} \{1\}, & w_i \in (l_i, u_i), \\ \{0\}, & w_i \notin [l_i, u_i], \\ [0, 1], & w_i \in \{l_i, u_i\}. \end{cases}$$
  The third branch $[0, 1]$ at $w_i \in \{l_i, u_i\}$ requires strict inequality $l_i < u_i$. When $l_i = u_i = r \in \mathbb{R}$ (a fixed-variable equality box constraint allowed by $a_l \le a_u$), $\Pi_{[r, r]}(w_i) = r$ is constant on all of $\mathbb{R}$, so its Clarke subdifferential at $w_i = r \in \{l_i, u_i\}$ is $\{0\}$ rather than $[0, 1]$. Notably, the paper's subsequent algorithmic choice $B_{k_j}$ in Equation `(3.5)` assigns $1$ on the open interval $(l_i, u_i)$ and $0$ otherwise, which evaluates to $0 \in \{0\}$ when $l_i = u_i$ and therefore remains a valid Bouligand and Clarke Jacobian element for all $l \le u$.
- **Lean counterexample**: `Papers.arxiv_2201_10211.clarkeSubdiff_extendedScalarBoxProj_eq` and `Papers.arxiv_2201_10211.erratum_clarkeSubdiff_proj_singleton_box` in [`SemismoothNewton.lean`](Papers/arxiv_2201_10211/SemismoothNewton.lean).
- **Formalized statement**: `Papers.arxiv_2201_10211.clarkeSubdiff_extendedScalarBoxProj_of_lt` (under $l_i < u_i$) and `Papers.arxiv_2201_10211.diag_box_mem_bouligandJacobian_extendedEuclideanBoxProj` (valid for all `IsExtendedBox l u`, including $l_i = u_i$) in [`SemismoothNewton.lean`](Papers/arxiv_2201_10211/SemismoothNewton.lean).

---

### 4. Inexact Krylov Tolerance Parameterization in `IsSSNStep`

- **Source location**: Section 3, Algorithm `SSN` (`SSN_PMM_report.tex` of `arXiv:2201.10211v2`).
- **Note**: `arXiv:2201.10211v2` specifies the inexact Krylov linear-solve tolerance in Algorithm `SSN` as $\|M_{k_j} d + \widehat{F}\| \le \eta_j \|\widehat{F}\|$ with $\eta_j \in (0, 1)$, whereas `Papers.arxiv_2201_10211.IsSSNStep` in [`SemismoothNewton.lean`](Papers/arxiv_2201_10211/SemismoothNewton.lean) uses the `arXiv:2201.10211v1` tolerance $\min\{\eta_1, \|\widehat{F}\|^{1 + \eta_2}\}$ with $\eta_1 \in (0, 1)$ and $\eta_2 \in (0, 1]$. Both tolerances vanish at exact solves and at roots $\widehat{F} = 0$, and are satisfied with zero residual by exact active-set SQD solves (`ssn_reduced_sqd_sol_zero_krylov_residual`).

---

### 5. Denominator Norms in `pdpmmTerminationCriterion`

- **Source location**: Appendix A.3, Equation `(A.2)` (`SSN_PMM_report.tex` of `arXiv:2201.10211v2`).
- **Note**: `arXiv:2201.10211v2` normalizes the termination residuals in `(A.2)` using $\ell_\infty$ denominator norms, whereas `Papers.arxiv_2201_10211.pdpmmTerminationCriterion` in [`ProblemDuality.lean`](Papers/arxiv_2201_10211/ProblemDuality.lean) uses Euclidean $\ell_2$ denominator norms $1 + \|c\|$, $1 + \|b\|$, and $1 + \|x\| + \|z\|$ (as in `arXiv:2201.10211v1`). At tolerance $\varepsilon = 0$, both criteria are equivalent to KKT zero-set membership (`pdpmmTerminationCriterion_zero_iff_mem_zeroSet`).

## Source & Attribution

- **Title**: *An active-set method for sparse approximations. Part I: Separable $\ell_1$ terms* (`arXiv:2201.10211v2`; initial `v1` preprint titled *A semismooth Newton-proximal method of multipliers for $\ell_1$-regularized convex quadratic programming*)
- **Author(s)**: Spyridon Pougkakiotis, Jacek Gondzio, and Dionysios S. Kalogerias
- **Copyright**: Copyright © 2022–2023 Spyridon Pougkakiotis, Jacek Gondzio, Dionysios S. Kalogerias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10211 (formalized version: `arXiv:2201.10211v2`, submitted 2022-01-25, updated 2023-02-28; arXiv math.OC)
- **Version Pin Disclosure**: The staged LaTeX source is `arXiv:2201.10211v2` (`SSN_PMM_report.tex`). All section headings, equation labels, and formalization notes in `## Formalization Notes` refer to `arXiv:2201.10211v2`, with the two `v1` algorithmic parameterizations noted in items 4–5 above.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, proposition, theorem, algorithmic iteration relation, and analytical remark in Sections 1–4, the discretized PDE-constrained optimal control formulation in Section 5, and Appendices A.1–A.3 of `arXiv:2201.10211v2` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero unproved conjecture hypotheses:

- **Foundational external pillars proved under standard Lean axioms**:
  - Frank–Wolfe convex quadratic attainment on polyhedra and polyhedral KKT multiplier existence (used to establish Assumption 1 solution existence and zero-gap strong duality for arbitrary positive-semidefinite $Q \succeq 0$, diagonal $D \succeq 0$, and extended-real box bounds $l \le u$ in $-\infty \le l_i \le u_i \le +\infty$).
  - Robinson's local metric subregularity error bound for polyhedral multifunctions (establishing Lemma 2.1 for the primal-dual KKT operator $T_\ell$).
  - Preconditioned inexact proximal point theory for maximally monotone operators with varying metric operators $R_k = \tau_k I_n \oplus I_m \oplus I_n$ (establishing Proposition 1, Theorem 2.2, Theorem 2.3, and Remark 2).
  - Bouligand and Clarke generalized Jacobians and scalar Clarke subdifferentials on Euclidean spaces (establishing the nonsmooth calculus of Section 3).
  - Bergamaschi–Gondzio–Martínez–Pearson–Pougkakiotis Theorem 3 spectral enclosures for block-diagonally preconditioned symmetric quasi-definite saddle-point matrices (establishing Lemma 3.1, Theorem 3.2, and Remarks 3–4).
- **Section 5 boundary**: Tables 1–4 in Section 5 report empirical MATLAB wall-clock timings and outer/inner/MINRES iteration counts on IFISS finite-element grids rather than mathematical theorems. The mathematical content of Section 5 — the Galerkin mass/stiffness and nodal-quadrature $L^1$ discretization into `(P)` with unbounded states and box-constrained controls, unconditional primal-dual feasibility and strong duality whenever the discrete PDE operator is invertible or coercive (covering both symmetric Poisson and SUPG convection–diffusion discretizations), and a concrete non-degenerate 2-node Poisson control witness jointly inhabiting all theorem hypotheses — is formalized in [`ControlWitness.lean`](Papers/arxiv_2201_10211/ControlWitness.lean).

All paper-specific declarations reside inside `namespace Papers.arxiv_2201_10211` and are exported via [`Papers/arxiv_2201_10211.lean`](Papers/arxiv_2201_10211/). Statement discrepancies and parameterization disclosures are documented in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Source sections in `arXiv:2201.10211v2` | Principal Lean declarations |
|:--- |:--- |:--- |
| [`ProblemFormulation.lean`](Papers/arxiv_2201_10211/ProblemFormulation.lean) | Section 1 (`(P)`, `(D)`); Section 2.1 (Lagrangian derivation); Section 3 (soft-thresholding) | `PrimalDualPair`, `PrimalDualTriple`, `l1Reg`, `l1RegEReal`, `subdiffL1Proj`, `softThreshold`, `proximalOp_l1RegEReal_eq_softThreshold`, `quadSmoothObj`, `primalObjective`, `IsPrimalFeasible`, `perturbedPrimalObj`, `lagrangian`, `iInf_perturbedPrimalObj_eq_lagrangian`, `dualObjective`, `IsDualFeasible`, `dualObjective_le_primalObjective` |
| [`KKTOperator.lean`](Papers/arxiv_2201_10211/KKTOperator.lean) | Section 2.2 (`(2.10)`–`(2.12)`, Lemma 2.1) | `kktOperator`, `mem_subdifferential_fenchelConjugate_extendedBox_iff`, `mem_kktOperator_iff_charIndicator`, `isMaximalMonotone_kktOperator`, `isPolyhedralMultifunction_kktOperator`, `exists_error_bound_kktOperator`, `exists_infDist_error_bound_kktOperator`, `exists_kkt_of_primalFeasible_of_bddBelow` |
| [`ProblemDuality.lean`](Papers/arxiv_2201_10211/ProblemDuality.lean) | Section 1 (Assumption 1); Appendix A.1; Appendix A.3 `(A.1)`–`(A.2)` | `fenchelConjugate_quadSmoothObj`, `fenchelConjugate_quadSmoothObj_add_l1Reg`, `iInf_lagrangian_eq_iSup_dualObjective`, `iSup_iInf_lagrangian_eq_iSup_dualObjective`, `nonempty_zeroSet_kktOperator_of_feasible`, `strong_duality_of_feasible`, `mem_zeroSet_kktOperator_iff_proximal_opt`, `pdpmmTerminationCriterion_zero_iff_mem_zeroSet`, `erratum_dualObjective_not_min_and_unbounded_below`, `erratum_literalSwappedKKTOperator_not_monotone` |
| [`SaddlePreconditioner.lean`](Papers/arxiv_2201_10211/SaddlePreconditioner.lean) | Section 1 Notation; Section 3.2 spectral machinery; Section 4 $R_x$ splitting | `diagPart`, `offDiagPart`, `offDiagProxMatrix`, `posDef_offDiagProxMatrix_of_offDiagRowSum_lt`, `colSubmatrix`, `prinSubmatrix`, `approxSchurFull`, `approxSchurDropped`, `mem_spectrum_approxSchur_bounds_mono`, `sqdSaddleMatrix`, `sqdBlockPrecond`, `normPrimalMatrix_diagPart_eig_bounds`, `bergamaschi_sqd_precond_spectrum_enclosure`, `spectrum_sqdPrecond_eq_singleton_one_of_isEmpty` |
| [`ProximalMultiplier.lean`](Papers/arxiv_2201_10211/ProximalMultiplier.lean) | Section 2.1 (`(2.1)`–`(2.9)`, Algorithm `PD-PMM`); Section 2.2 (`(2.13)`–`(2.20)`, Proposition 1, Theorems 2.2–2.3); Appendix A.2 | `moreau_identity_rescaled`, `prox_norm_sq_add_conjugate_eq`, `augLagrangianSup_eq_augLagrangian`, `hasGradientAt_pmmSmoothObj`, `zero_mem_pmmSubproblemMap_iff`, `existsUnique_zero_mem_pmmSubproblemMap`, `infDist_zero_pmmSubproblemMap`, `pmmMetricOp`, `pmmProxOp`, `metricNorm_pmmProxOp_sub_le`, `erratum_literal_nonexpansive_display_false`, `IsPDPMMTrajectory.dist_pmmProxOp_le`, `pdpmm_isBounded_and_tendsto_solution`, `pdpmm_local_superlinear_decay`, `tendsto_pdpmmContractionRate_nhds`, `tendsto_pdpmmContractionRate_atTop`, `pdpmm_global_linear_decay_of_rate_lt_one` |
| [`SemismoothNewton.lean`](Papers/arxiv_2201_10211/SemismoothNewton.lean) | Section 3 (`(3.1)`–`(3.4)`, Clarke subdifferentials, Algorithm `SSN`) | `proximalOp_zeta_l1RegEReal_eq_softThreshold`, `ssnNaturalMap`, `ssnNaturalMap_eq_zero_iff`, `clarkeSubdiff_extendedScalarBoxProj_of_lt`, `clarkeSubdiff_extendedScalarBoxProj_eq`, `erratum_clarkeSubdiff_proj_singleton_box`, `clarkeSubdiff_scalarSoftThreshold`, `ssnClarkeMatrixSet`, `ssnClarkeMatrix_choice_mem_ssnClarkeMatrixSet`, `nonempty_ssnClarkeMatrixSet`, `ssnCompMerit`, `isMinOn_ssnCompMerit_iff_zero_mem_pmmSubproblemMap`, `ssnNormMerit`, `IsSSNStep`, `IsSSNTrajectory` |
| [`ActiveSetPreconditioner.lean`](Papers/arxiv_2201_10211/ActiveSetPreconditioner.lean) | Section 3.1–3.2 (`(3.5)`–`(3.9)`, Lemma 3.1, Theorem 3.2) | `ssnBoxDiag`, `ssnProxDiag`, `ssnHessian`, `posDef_ssnHessian`, `ssnSaddleMatrix`, `ssnActiveIndices`, `ssnInactiveIndices`, `ssnPermMatrix`, `ssnReducedMatrix`, `ssn_saddle_system_iff_reduced_system`, `isUnit_ssnSaddleMatrix`, `ssnDropDiagMatrix`, `ssnBlockPrecond`, `posDef_ssnBlockPrecond`, `ssn_schur_eigenvalue_bounds`, `ssn_preconditioned_spectrum_enclosure`, `ssn_preconditioned_spectrum_empty_active`, `ssn_preconditioned_spectrum_uniform_bound` |
| [`WarmStart.lean`](Papers/arxiv_2201_10211/WarmStart.lean) | Section 4 (`(P')`, Algorithm `pADMM`, $3 \times 3$ SQD linear system, warm-start multiplier recovery); Appendix A.3 `(A.3)` | `padmmSplitObj`, `iInf_padmmSplitObj_eq_iInf_primalObjective`, `padmmAugLagrangian`, `isMinOn_padmmAugLagrangian_w_iff_proximalOp`, `IsPADMMStep`, `padmmSystemMatrix`, `isUnit_padmmSystemMatrix`, `padmm_step_iff_linear_system`, `padmmWarmStartZ`, `padmmWarmStartTriple`, `padmmTerminationCriterion_zero_iff_warmStart_mem_zeroSet`, `padmm_optimality_of_terminationCriterion_zero` |
| [`ControlWitness.lean`](Papers/arxiv_2201_10211/ControlWitness.lean) | Section 3 Clarke–SQD bridge; Section 5 discretized PDE optimal control (`(5.2)`) & joint intended-domain witness | `ssnClarkeMatrix_activeSet_mem`, `ssn_clarke_system_iff_reduced_sqd_system`, `pdeControlHessian`, `pdeControlL1Matrix`, `pdeControlConstraintMatrix`, `pdeControl_primalObjective_eq`, `pdeControl_isUnit_of_coercive`, `pdeControl_nonempty_kkt_and_strong_duality`, `exists_pde_control_joint_intended_domain_witness` |
