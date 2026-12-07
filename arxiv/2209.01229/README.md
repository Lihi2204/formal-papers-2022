# Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and its Application to Fairness (`arXiv:2209.01229v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and
its Application to Fairness* by Casey Garner, Gilad Lerman, and Shuzhong Zhang
(`arXiv:2209.01229v1`).

## Formalization Notes

The notes below record four minor statement discrepancies and domain-guard clarifications
encountered while formalizing *Cubic-Regularized Newton for Spectral Constrained Matrix
Optimization and its Application to Fairness* by Casey Garner, Gilad Lerman, and Shuzhong Zhang
(`arXiv:2209.01229v1`, `arxiv_main.tex`), together with Lean 4 counterexamples on genuine
symmetric matrix spaces satisfying all standing assumptions and the corresponding repaired
statements.

---

### 1. Swapped Gradient Difference in Lemma 3 (Equation (8))

- **Source location**: `arXiv:2209.01229v1`, Section 3, Lemma 3 (Equation (8),
  `arxiv_main.tex:320–324`), compared with Appendix A, Lemma 7 (Equation (27),
  `arxiv_main.tex:893–897`) and Appendix C (`arxiv_main.tex:1250`).
- **Note**: In Section 3, Equation (8) writes the left-hand side of the
  first Lipschitz-Hessian bound as
  $$\|\bm{\nabla} F(\bm{X}) - \bm{\nabla} F(\bm{Y}) - \bm{\nabla}^2 F(\bm{X})[\bm{Y} - \bm{X}]\|_F \leq \frac{L}{2}\|\bm{X} - \bm{Y}\|_F^2,$$
  with $\bm{\nabla} F(\bm{X}) - \bm{\nabla} F(\bm{Y})$ reversed relative to the intended first-order
  Taylor remainder $\bm{\nabla} F(\bm{Y}) - \bm{\nabla} F(\bm{X}) - \bm{\nabla}^2 F(\bm{X})[\bm{Y} - \bm{X}]$.
  In the restated Lemma 7 in Appendix A (Equation (27), `arxiv_main.tex:896`) and in
  the proof of Lemma 16 in Appendix C (`arxiv_main.tex:1250`), the authors write and prove the
  intended order $\bm{\nabla} F(\bm{Y}) - \bm{\nabla} F(\bm{X}) - \bm{\nabla}^2 F(\bm{X})[\bm{Y} - \bm{X}]$.
- **Counterexample on $\mathcal{S}^{2 \times 2}$**: Let $\mathcal{V} = \mathcal{S}^{2 \times 2}$
  (`symmSubmodule 2`) and $F(\bm{X}) = \frac{1}{2}\|\bm{X}\|_F^2$. Then $F \in C^2(\mathcal{V})$ has
  constant Hessian $\bm{\nabla}^2 F(\bm{X})[\bm{H}] = \bm{H}$, so $F$ satisfies the Lipschitz-Hessian
  condition with parameter $L = 1 > 0$. At $\bm{X} = \bm{0}$ and $\bm{Y} = \bm{I}_2$,
  $$\|\bm{\nabla} F(\bm{X}) - \bm{\nabla} F(\bm{Y}) - \bm{\nabla}^2 F(\bm{X})[\bm{Y} - \bm{X}]\|_F = \|{-2}\bm{I}_2\|_F = 2\sqrt{2} > 1 = \frac{L}{2}\|\bm{X} - \bm{Y}\|_F^2.$$
  Formalized in `Papers.arxiv_2209_01229.hess_lip_printed_sign_counterexample`
  (`Papers/arxiv_2209_01229/MatrixCalculus.lean`).
- **Formalized statement**: Using the Appendix A order
  $\|\bm{\nabla} F(\bm{Y}) - \bm{\nabla} F(\bm{X}) - \bm{\nabla}^2 F(\bm{X})[\bm{Y} - \bm{X}]\|_F \leq \frac{L}{2}\|\bm{X} - \bm{Y}\|_F^2$,
  both inequalities hold for all $\bm{X}, \bm{Y} \in \mathcal{V}$, formalized in
  `Papers.arxiv_2209_01229.norm_matGrad_sub_matHessian_le` and
  `Papers.arxiv_2209_01229.hess_lip_bounds` (`Papers/arxiv_2209_01229/MatrixCalculus.lean`).

---

### 2. Step Acceptance Criterion in Algorithm 1 and Global Convergence in Theorem 5

- **Source location**: `arXiv:2209.01229v1`, Section 4, Theorem 5
  (`arxiv_main.tex:365–366`) and Algorithm 1 (`arxiv_main.tex:377–395`), compared with Appendix C,
  proof of Theorem 5 (`arxiv_main.tex:1293–1329`, specifically lines `1305–1308`) and Nesterov and
  Polyak (*Mathematical Programming* 108(1):177–205, 2006, Sections 3 and 5).
- **Note**: Algorithm 1 takes an arbitrary lower bound $L_0 \in (0, L]$ and, in Step (1),
  requires choosing $M_k \in [L_0, 2L]$ satisfying only monotone objective non-increase
  $F(\bm{T}_{M_k}(\bm{X}_k)) \leq F(\bm{X}_k)$. In Appendix C (`arxiv_main.tex:1305–1306`), the
  global convergence proof notes that per-step decrease requires $M_k > \frac{2}{3}L$ and imposes
  $M_k \geq L$ to obtain $F(\bm{X}_{k+1}) - F(\bm{X}_k) \leq -\frac{L}{12}\|\bm{z}_{\bm{X}_k}\|^3$
  (compare Nesterov and Polyak, 2006, who accept $M_k \in [L_0, 2L]$ under the cubic-model upper
  bound $F(\bm{T}_{M_k}(\bm{X}_k)) \leq m_{M_k}(\bm{X}_k; \bm{T}_{M_k}(\bm{X}_k))$). When
  $L_0 < \frac{2}{3}L$, bare monotonicity $F(\bm{T}_{M_k}(\bm{X}_k)) \leq F(\bm{X}_k)$ permits zero
  progress on non-stationary 2-cycles.
- **Counterexample on $\mathcal{S}^{2 \times 2}$**: Let $\mathcal{V} = \mathcal{S}^{2 \times 2}$
  (`symmSubmodule 2`, $\dim(\mathcal{V}) = 3$) and define
  $$F(\bm{X}) = \cos(X_{00}) + \frac{1}{2}(X_{01}^2 + X_{10}^2 + X_{11}^2).$$
  Then $F \in C^2(\mathcal{V})$ has $1$-Lipschitz Hessian ($L = 1 > 0$) and is bounded below on
  $\mathcal{V}$ by $F^* = -1$. Choose $L_0 = \frac{2}{\pi^2} \in (0, 1]$, set
  $M_k = \frac{2}{\pi^2} \in [L_0, 2L]$ for all $k \geq 0$, and let $\bm{X}_k = \mathrm{Diag}(\pi/2, 0)$
  for even $k$ and $\bm{X}_k = \mathrm{Diag}(3\pi/2, 0)$ for odd $k$. At every iteration $k$,
  $\bm{X}_{k+1}$ is the unique global minimizer of the cubic subproblem for $M_k$ at $\bm{X}_k$ and
  $F(\bm{X}_{k+1}) = 0 \leq 0 = F(\bm{X}_k)$, yet $\|\bm{\nabla} F(\bm{X}_k)\|_F = 1$ for all
  $k \geq 0$, so $(\bm{X}_k)$ never visits a second-order $\epsilon$-stationary point for any
  $\epsilon \in (0, 1)$. Formalized in
  `Papers.arxiv_2209_01229.alg_crn_monotone_step_counterexample`
  (`Papers/arxiv_2209_01229/CubicNewton.lean`).
- **Amended statements**:
  1. Under the Appendix C condition $M_k \in [L, 2L]$ (`∀ k, L ≤ M k`), Algorithm 1 achieves both
     the explicit potential bound
     $\min_{1 \leq k \leq K} \mu_L(\bm{X}_k) \leq \frac{8}{3}\left(\frac{3}{2}\cdot\frac{F(\bm{X}_0) - F^*}{KL}\right)^{1/3}$
     (`Papers.arxiv_2209_01229.exists_min_crnPotential_le`,
     `Papers.arxiv_2209_01229.exists_min_subspacePotential_le`) and global
     $\mathcal{O}(\epsilon^{-3/2})$ convergence to second-order $\epsilon$-stationary points
     (`Papers.arxiv_2209_01229.global_convergence_CRN`).
  2. For arbitrary $L_0 \in (0, L]$, enforcing the Nesterov–Polyak cubic-model decrease condition
     $F(\bm{X}_{k+1}) \leq F(\bm{X}_k) + m_{M_k}(\bm{X}_k; \bm{X}_{k+1})$ (which is always
     satisfiable in $[L_0, 2L]$, in particular whenever $M_k \geq L$) likewise yields global
     $\mathcal{O}(\epsilon^{-3/2})$ convergence to second-order $\epsilon$-stationary points
     (`Papers.arxiv_2209_01229.global_convergence_CRN_cubicModel`).
  3. By contrast, Theorem 6 / Appendix C Theorem 18 (local quadratic convergence near a
     non-degenerate local minimum) holds unconditionally for all $L_0 \in (0, L]$ and all
     $M_k \in [L_0, 2L]$ without modification (`Papers.arxiv_2209_01229.superlinear_CRN`).

---

### 3. Potential-Function Stationarity Bound in Appendix C

- **Source location**: `arXiv:2209.01229v1`, Appendix C (`arxiv_main.tex:1256–1260`).
- **Note**: In Appendix C (`arxiv_main.tex:1257`), the potential function is defined as
  $$\mu_M(\bm{X}) := \max\left\{\sqrt{\frac{2}{L+M}\|\bm{b}_{\bm{X}}\|_2},\;\; \frac{-2}{2L+M}\lambda_n(\bm{A}_{\bm{X}})\right\},$$
  and the prose at `arxiv_main.tex:1259` writes that if
  $\mu_M(\bm{X}) \leq \max\left\{\sqrt{\frac{2\epsilon}{L+M}},\, \frac{-2\epsilon}{2L+M}\right\}$,
  then $\bm{X}$ is a second-order $\epsilon$-stationary point. This contains two typographical
  errors (`max` instead of `min`, and $-2\epsilon$ instead of $2\sqrt{\epsilon}$): because
  $\mu_M(\bm{X})$ is a maximum of the gradient and minimum-eigenvalue terms and second-order
  $\epsilon$-stationarity requires both $\|\bm{b}_{\bm{X}}\|_2 \leq \epsilon$ and
  $\lambda_n(\bm{A}_{\bm{X}}) \geq -\sqrt{\epsilon}$, both terms must be bounded simultaneously
  by the minimum of the two thresholds, with the second threshold being
  $\frac{2\sqrt{\epsilon}}{2L+M}$.
- **Counterexample on $\mathcal{S}^{2 \times 2}$**: Let $\mathcal{V} = \mathcal{S}^{2 \times 2}$
  (`symmSubmodule 2`) and $F(\bm{X}) = -\frac{3}{8}\|\bm{X}\|_F^2$. Then $F \in C^2(\mathcal{V})$
  has $1$-Lipschitz Hessian ($L = 1 > 0$). For $M = 1$, $\epsilon = \frac{1}{4}$, and
  $\bm{X} = \bm{0}$, we have
  $$\mu_1(\bm{0}) = \frac{1}{2} \leq \max\left\{\sqrt{\frac{2\epsilon}{L+M}},\, \frac{-2\epsilon}{2L+M}\right\} = \frac{1}{2}$$
  (and even $\mu_1(\bm{0}) \leq \max\left\{\sqrt{\frac{2\epsilon}{L+M}},\, \frac{2\sqrt{\epsilon}}{2L+M}\right\} = \frac{1}{2}$),
  yet $\langle \bm{\nabla}^2 F(\bm{0})[\bm{H}], \bm{H} \rangle = -\frac{3}{4} < -\frac{1}{2} = -\sqrt{\epsilon}\|\bm{H}\|_F^2$
  for unit $\bm{H} \in \mathcal{S}^{2 \times 2}$. Formalized in
  `Papers.arxiv_2209_01229.subspacePotential_printed_max_counterexample`
  (`Papers/arxiv_2209_01229/CubicSubproblem.lean`).
- **Formalized statement**: Using the sharp threshold
  $\mu_M(\bm{X}) \leq \min\left\{\sqrt{\frac{2\epsilon}{L+M}},\, \frac{2\sqrt{\epsilon}}{2L+M}\right\}$,
  second-order $\epsilon$-stationarity follows for both `crnPotential` (`[NeZero d]`) and
  `subspacePotential` (all subspaces $\mathcal{V}$), formalized in
  `Papers.arxiv_2209_01229.isSecondOrderStationary_of_crnPotential_le` and
  `Papers.arxiv_2209_01229.isSecondOrderStationary_of_subspacePotential_le`
  (`Papers/arxiv_2209_01229/CubicSubproblem.lean`).

---

### 4. Nonsingularity and Domain Non-Degeneracy Guards in Fair TME (Section 6.1)

- **Source location**: `arXiv:2209.01229v1`, Section 6.1 (`arxiv_main.tex:436–480`, Equations
  (19)–(25)), Section 6.2 (`arxiv_main.tex:500`, Equation (26)), and Appendix C
  (`arxiv_main.tex:1117–1290`).
- **Note**: In Equation (24) (`arxiv_main.tex:471–474`), the square reformulation of the Fair TME
  model (Equation (23)) minimizes over $\bm{R} \in \mathcal{S}^{p \times p}$ and recovers
  $(\bm{R}^*)^{-2}$ as a solution to Equation (23). Mathematically, $(\bm{R}^*)^{-2}$ exists and
  $\log\det(\bm{R}^2)$ is finite only when $\bm{R}$ is nonsingular (`IsUnit U`); in Lean,
  moreover, the totalization `Real.log 0 = 0` assigns spurious finite values to singular matrices.
  On `witnessDataset` with $(\mu_1, \mu_2) = (1, 0)$, the zero matrix $U = \bm{0}$ evaluates under
  `Real.log 0 = 0` to $-2\log(4/3) < 0$ whereas every nonsingular $U$ has nonnegative objective
  value (`Papers.arxiv_2209_01229.fairTME_uncon_sq_singular_totalization_counterexample` in
  `Papers/arxiv_2209_01229/FairTME.lean`).
- **Formalized statement**: `Papers.arxiv_2209_01229.fairTME_uncon_sq_min_iff` and
  `Papers.arxiv_2209_01229.fairTME_uncon_exp_exists_min_iff_sq` restrict minimization of
  `fairTMEUnconSqObj` to nonsingular symmetric matrices
  `{U : symmSubmodule p | IsUnit (U : Matrix (Fin p) (Fin p) ℝ)}`. Standard implicit domain
  non-degeneracy hypotheses are likewise stated explicitly as binders: nonzero data points
  $x_i \neq 0$ (`hx`) for TME derivatives and scale invariance (with $n > 0$ via `hn` in
  `tmeObjective_smul`), `[NeZero p]` for trace normalization, `[NeZero r]` for `fairnessValue`
  ($\max_{i,j}$ over $r \geq 1$ subgroups), `BddBelow` on $\mathcal{S}^{p \times p}_{++}$ for $f_j^*$
  (`sInf`), and `[NeZero d]` for $d \times d$ vectorized minimum-eigenvalue lemmas (with $d$-free
  `subspacePotential` variants also proved for all subspaces $\mathcal{V}$).

## Source & Attribution

- **Title**: *Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and its Application to Fairness*
- **Author(s)**: Casey Garner, Gilad Lerman, Shuzhong Zhang
- **Copyright**: Copyright © 2022 Casey Garner, Gilad Lerman, Shuzhong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01229 (`arXiv:2209.01229v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations reside in `namespace Papers.arxiv_2209_01229` across the eight
  modules under `Papers/arxiv_2209_01229/*.lean`.
- **Mathematical coverage**: Covers all mathematical definitions, formulas, lemmas, corollaries,
  examples, algorithms, theorems, and appendix proofs across Sections 1–5, Section 6.1, the
  fairness value definition in Section 6.2, and Appendices A–D:
  - Primary symmetric matrix functions $F(\bm{X}) = \bm{Q} F(\bm{\Lambda}) \bm{Q}^\top$, basis
    independence, $C^2$ regularity, and Brinkhuis–Luo–Zhang divided-difference directional
    derivative formulas (Section 2, Definition 1 & Theorem 1).
  - Constrained-to-unconstrained spectral optimization reformulations for all seven eigenvalue
    interval types $\mathcal{I}_1, \dots, \mathcal{I}_7$ via $\bm{G}_1, \dots, \bm{G}_7$
    (Section 2.1, Theorem 2).
  - Matrix subspace calculus, Frobenius trace inner product, Hessian operator norm,
    Lipschitz-Hessian bounds, cubic Taylor remainder asymptotics, Hessian vectorization, finite
    matrix polynomial derivative formulas, power-series convergence to `matrixFun`, and first- and
    second-order chain rule identities (Section 3, Lemma 3, Theorem 4, Appendix A Lemma 7, and
    Appendix B Theorem 8, Lemma 9, Corollary 10, Lemmas 11–12).
  - Orthonormal-basis reduction of the matrix cubic subproblem (Section 5), vectorized subspace
    bases and the explicit $9 \times 6$ basis for $\mathcal{S}^{3 \times 3}$ (Appendix C Theorem 13
    & Example 1), global subproblem minimizer existence and optimality conditions, and Lemmas 14–17.
  - Global $\mathcal{O}(\epsilon^{-3/2})$ convergence to second-order $\epsilon$-stationary points
    and local quadratic convergence near non-degenerate local minima for cubic-regularized Newton on
    matrix subspaces (Section 4 Algorithm 1, Theorem 5, Theorem 6, and Appendix C Theorem 18).
  - Tyler's M-estimator (TME) fixed-point equation and negative log-likelihood first-order
    optimality equivalence, the multi-subgroup Fair TME model, perfectly fair covariance matrices
    (Definition 7), the fairness value (Equation (26)), nonsingular square and global
    matrix-exponential reformulations (Section 6.1 & Appendix D), and an explicit centered
    two-subgroup dataset in $\mathbb{R}^2$ demonstrating global subgroup attainment, perfect
    fairness, and subgroup-optimizer unfairness.
- **Empirical benchmark tables and plots**: Sections 6.2 and 6.3 otherwise present numerical MATLAB
  benchmark tables and convergence plots comparing Fair TME against standard TME on synthetic
  elliptical samples and three UCI Machine Learning Repository datasets (Wine, Skills, Credit),
  which are empirical experiments rather than formal theorems.
- **Statement discrepancies**: Minor statement discrepancies in Lemma 3 (Equation (8)), Algorithm 1
  / Theorem 5 (when $L_0 < \frac{2}{3} L$ under bare monotone step acceptance), Appendix C
  (`arxiv_main.tex:1259`), and the nonsingularity / domain guards in Section 6.1 (Equation (24)) are
  documented in `## Formalization Notes` alongside counterexamples on $\mathcal{S}^{2 \times 2}$ and
  amended statements.

## Module Structure & Section Mapping

| Paper Section (`arXiv:2209.01229v1`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 2 (Def. 1, Thm. 1) | `Papers/arxiv_2209_01229/MatrixFunctions.lean` | `symmEigenvalues`, `matrixFun`, `firstDividedDiff`, `secondDividedDiff`, `contDiff_two_matrixFun`, `primary_matrix_func_deriv` |
| Section 2.1 (Thm. 2), Section 3 (Thm. 4), Appendix B (Thm. 8) | `Papers/arxiv_2209_01229/SpectralTransforms.lean` | `spectralConstraintSet`, `specTransform₁`–`specTransform₇`, `transform_problem`, `hasSum_matrixFun_of_hasSum`, `chain_rule_matrixFun_analytic` |
| Section 3 (Defs. 2–6, Lem. 3), Appendix A (Lem. 7) | `Papers/arxiv_2209_01229/MatrixCalculus.lean` | `symmSubmodule`, `matGrad`, `matDirDeriv`, `matHessian`, `matDirDeriv2`, `hessianOpNorm`, `HasLipschitzHessian`, `hess_lip_bounds`, `hessianVecMatrix`, `chain_rule_first_and_second_order` |
| Appendix B (Lem. 9, Cor. 10, Lems. 11–12) | `Papers/arxiv_2209_01229/MatrixPolynomials.lean` | `matDirDeriv_pow`, `vecDirDeriv2_pow`, `matPoly`, `symmMatPoly`, `ambientMatGrad_comp_matPoly`, `ambientMatHessian_comp_matPoly`, `matDirDeriv2_comp_symmMatPoly` |
| Section 4 ($\epsilon$-stationarity), Section 5, Appendix C (Thm. 13, Ex. 1) | `Papers/arxiv_2209_01229/SubspaceVecBasis.lean` | `IsSecondOrderStationary`, `minSymmEigenvalue`, `isMinOn_matCubicSubproblemObj_iff`, `IsSubspaceVecBasis`, `exists_subspaceVecBasis`, `exampleSymm3BasisMatrix_spec` |
| Appendix C (Lems. 14–17, subproblem optimality) | `Papers/arxiv_2209_01229/CubicSubproblem.lean` | `crnVecGrad`, `crnVecHess`, `crnModel`, `exists_crnNextSubproblem_min`, `crnModel_firstOrder_opt`, `hasLipschitzHessian_iff_crnVecHess_lip`, `isSecondOrderStationary_iff_vec`, `grad_bdd_of_crnModel_min`, `potential_func_bdd`, `subspacePotential_printed_max_counterexample` |
| Section 4 (Alg. 1, Thms. 5–6), Appendix C (Thm. 18) | `Papers/arxiv_2209_01229/CubicNewton.lean` | `IsCRNTrajectory`, `exists_crnTrajectory`, `alg_crn_monotone_step_counterexample`, `global_convergence_CRN`, `global_convergence_CRN_cubicModel`, `superlinear_CRN` |
| Section 6.1, Section 6.2 (Equation (26)), Appendix D | `Papers/arxiv_2209_01229/FairTME.lean` | `symmPosDefSet`, `IsTMESolution`, `tmeObjective`, `matGrad_tmeObjective_eq_zero_iff_isTMESolution`, `IsPerfectlyFairCovMat`, `fairnessValue`, `fairTMEObj`, `fairTME_uncon_sq_min_iff`, `fairTME_uncon_exp_min_iff`, `witnessDataset`, `fairTME_uncon_sq_singular_totalization_counterexample` |
