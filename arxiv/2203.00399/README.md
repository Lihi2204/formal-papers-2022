# Nonlinear Kernel Support Vector Machine with 0-1 Soft Margin Loss (`arXiv:2203.00399v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, algorithms, and
theorems of **Ju Liu, Ling-Wei Huang, Yuan-Hai Shao, Wei-Jie Chen, and Chun-Na Li**,
*"Nonlinear Kernel Support Vector Machine with 0-1 Soft Margin Loss"* (`arXiv:2203.00399v2`).

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies encountered while formalizing
`L01-KSVM.tex` (`arXiv:2203.00399v2`), together with the repaired
statements and compiling counterexample theorems in `Papers/arxiv_2203_00399/`.

1. **Section 2.1, Theorem 1(i) (`L01-KSVM.tex:272`) —
   Existential vs. universal quantification over $\gamma \in (0, 1/\lambda_H)$**:
   - **Compiled text**: *"Assume $\widetilde{A}$ has a full column rank. For a given $C>0$, if
     $(\mathbf{w}^*; b^*; \mathbf{u}^*)$ is a global minimizer of problem (1), then it is
     a P-stationary point of problem (1) with $0 < \gamma < 1/\lambda_H$, where
     $\lambda_H$ represents the maximum eigenvalue of $H^\top H$."*
   - **Note**: In Section 2.1, Definition 1 (`L01-KSVM.tex:249`), linear
     P-stationarity is existential in $\gamma > 0$, whereas the parallel $L_{0/1}$-KSVM proof in
     Appendix A.2 (`L01-KSVM.tex:1104`) quantifies universally over all $\gamma \in (0, 1/L)$. When
     $m > n + 1$, the affine constraint $\mathbf{u} + A\mathbf{w} + b\mathbf{y} = \mathbf{e}$
     restricts $\mathbf{e} - \mathbf{u}$ to the proper $(n + 1)$-dimensional column space of
     $\widetilde{A}$, so a global minimizer need not satisfy the proximal fixed-point condition for
     every $\gamma \in (0, 1/\lambda_H)$ (for instance, when a misclassified slack coordinate
     satisfies $0 < u_i^* \le \sqrt{2 \gamma C}$ for larger $\gamma < 1/\lambda_H$).
   - **Counterexample and formalization**: `Papers.arxiv_2203_00399.not_forall_gamma_isLinearPStationaryWith`
     (`LinearSVM.lean`) constructs an explicit dataset in $\mathbb{R}^1$ with $m = 3$, binary
     labels $\mathbf{y} = (1, -1, 1)^\top$, full-column-rank $\widetilde{A}$, $C = 4$, global
     minimizer $(\mathbf{w}^*, b^*, \mathbf{u}^*) = (0, 1, (0, 2, 0)^\top)$, and
     $\lambda_H = 1/2$ for which linear P-stationarity fails at $\gamma = 1 \in (0, 1/\lambda_H)$.
     The existential statement holds for all $m, n \ge 1$ under full column rank
     (`Papers.arxiv_2203_00399.isLinearPStationary_of_isGlobalMin`), and the universal statement
     for all $\gamma \in (0, 1/\lambda_H)$ holds in the square regime $m = n + 1$
     (`Papers.arxiv_2203_00399.isLinearPStationaryWith_of_isGlobalMin_of_sq`).

2. **Section 2.2, Sigmoid kernel example (`L01-KSVM.tex:301`, following Definition 2)**:
   - **Compiled text**: *"The most frequently used kernel function includes ... and Sigmoid kernel
     function [29] $k(\mathbf{x},\mathbf{x}') = \tanh(\beta \langle \mathbf{x},\mathbf{x}' \rangle +
     \theta)$ ($\beta > 1, \theta < 0$), etc."*
   - **Note**: Every function admitting a real inner-product feature map as in Definition 2
     (`L01-KSVM.tex:295-300`) satisfies $k(\mathbf{x}, \mathbf{x}) = \|\Phi(\mathbf{x})\|^2 \ge 0$
     for all $\mathbf{x} \in \mathcal{X}$. On any real inner product space, evaluating at
     $\mathbf{x} = \mathbf{0}$ yields $k(\mathbf{0}, \mathbf{0}) = \tanh(\theta) < 0$ whenever
     $\theta < 0$.
   - **Counterexample**: `Papers.arxiv_2203_00399.not_isKernelFunction_sigmoidFunction`
     (`KernelModel.lean`) proves that `sigmoidFunction β θ` satisfies `¬ IsKernelFunction` on every
     real inner product space for all $\beta \in \mathbb{R}$ and $\theta < 0$.

3. **Section 2.2, Theorem 2 (`L01-KSVM.tex:310-334`) — Nonzero labels and
   finiteness of the extended-real cost in the label-weighted representer expansion**:
   - **Compiled text**: Given $(\mathbf{x}_i, y_i) \in \mathcal{X} \times \mathbb{R}$
     ($i \in \mathbb{N}_m$), strictly increasing $g$ on $[0, +\infty)$, and arbitrary
     $c : (\mathcal{X} \times \mathbb{R}^2)^m \to \mathbb{R} \cup \{\infty\}$, any minimizer $f$ of
     $c((\mathbf{x}_1, y_1, f(\mathbf{x}_1)), \dots, (\mathbf{x}_m, y_m, f(\mathbf{x}_m))) +
     g(\|f\|)$ is stated to admit a representation
     $f(\cdot) = -\sum_{i=1}^m \alpha_i y_i k(\mathbf{x}_i, \cdot)$.
   - **Note**: Reparameterizing the unweighted Schölkopf–Herbrich–Smola expansion (cited
     in-text as `[24]` at `L308, 311`; listed as `[32]` in the bibliography at `L988`)
     $\sum_{i=1}^m \beta_i k(\mathbf{x}_i, \cdot)$ as $-\sum_{i=1}^m \alpha_i y_i
     k(\mathbf{x}_i, \cdot)$ requires $y_i \ne 0$ (otherwise the $i$-th basis function has zero
     coefficient for every $\alpha_i \in \mathbb{R}$), and allowing extended-real costs valued in
     $\mathbb{R} \cup \{+\infty\}$ requires $c((\mathbf{x}_1, y_1, f(\mathbf{x}_1)), \dots) < +\infty$
     at the minimizer (otherwise $c \equiv +\infty$ makes every $f \in H_k$ a global minimizer,
     including functions outside $\mathrm{span}\{k(\mathbf{x}_i, \cdot)\}$). Both conditions hold
     automatically in the Section 3.1 application (`L01-KSVM.tex:342-371`), where
     $y_i \in \{+1, -1\}$ and the empirical 0-1 loss is finite-valued.
   - **Counterexample and formalization**:
     `Papers.arxiv_2203_00399.not_nonparametric_representer_of_zero_label` and
     `Papers.arxiv_2203_00399.not_nonparametric_representer_of_top_cost` (`KernelModel.lean`)
     provide Gaussian-kernel counterexamples when a label vanishes or when $c \equiv +\infty$.
     `Papers.arxiv_2203_00399.unweighted_representer_theorem` proves the unweighted expansion
     without label restrictions, and `Papers.arxiv_2203_00399.nonparametric_representer_theorem`
     (together with `nonparametric_representer_theorem_real` and
     `nonparametric_representer_theorem_ofKernel`) proves the label-weighted expansion under
     $y_i \ne 0$ and finite empirical cost at the minimizer.

4. **Appendix A.3, Proof of Theorem 4 (`L01-KSVM.tex:1236, 1250`) — Boundary proximal parameter
   $\gamma = 1/\sigma$ and singular $\widetilde{\mathbf{K}}$**:
   - **Compiled text**: In the proof of Theorem 4 (`L01-KSVM.tex:1236`), the proximal fixed-point
     step asserts $\mathbf{u}^* = \mathrm{Prox}_{(C/\sigma)\|(\cdot)_+\|_0}(\mathbf{u}^* -
     \boldsymbol{\lambda}^*/\sigma)$ (i.e., proximal stationarity at $\gamma = 1/\sigma$), and line
     1250 deduces $\alpha^* = \boldsymbol{\lambda}^*$ by invoking invertibility of
     $\widetilde{\mathbf{K}}$ (which is not assumed in Theorem 4, `L01-KSVM.tex:550-551`).
   - **Note**: For $i \in \overline{T}$ with $z_i^j > \sqrt{2C/\sigma}$ along the
     working-set subsequence, passing to the limit yields only the non-strict inequality
     $u_i^* = z_i^* \ge \sqrt{2C/\sigma}$. If $z_i^* = \sqrt{2C/\sigma}$, then
     $\mathrm{Prox}_{(C/\sigma)\|(\cdot)_+\|_0}$ maps $z_i^*$ to $0 \ne u_i^*$, so proximal
     stationarity can fail at the exact endpoint $\gamma = 1/\sigma$, though it holds at every
     strictly smaller parameter $\gamma' \in (0, 1/\sigma)$ because
     $\sqrt{2\gamma' C} < \sqrt{2C/\sigma} \le u_i^*$. Moreover, Theorem 4's conclusion itself
     requires no invertibility assumption on $\widetilde{\mathbf{K}}$ because
     $\widetilde{\mathbf{K}}(\alpha^* - \boldsymbol{\lambda}^*) = \mathbf{0}$ holds for every
     symmetric positive-semidefinite kernel matrix, preserving feasibility and objective values
     under translation by $\alpha^* - \boldsymbol{\lambda}^*$. (Note also that `L01-KSVM.tex:1214`
     explicitly defines "the limit point" of the sequence as full-sequence convergence
     $\boldsymbol{\Psi}^k \to \boldsymbol{\Psi}^*$; for subsequential cluster points without
     full-sequence convergence, feasibility can fail, as shown by
     `Papers.arxiv_2203_00399.exists_admm_periodic_clusterPt_not_feasible`.)
   - **Counterexample and formalization**:
     `Papers.arxiv_2203_00399.exists_admm_limit_not_pStationary_at_inv_sigma`
     (`ADMMConvergence.lean`) constructs a convergent $m = 2$ positive-definite Gaussian-kernel
     $L'_{0/1}$-ADMM trajectory whose limit fails `IsKSVMPStationary` at $\gamma = 1/\sigma$ while
     satisfying `IsKSVMPStationary` for all $\gamma' \in (0, 1/\sigma)$
     (`Papers.arxiv_2203_00399.admm_limit_lam_isKSVMPStationary`,
     `Papers.arxiv_2203_00399.admm_limit_isKSVMPStationary_of_isUnit_det`). Combining this with
     kernel-nullspace translation proves Theorem 4 (`Papers.arxiv_2203_00399.ksvm_admm_limit_isLocalMinOn`)
     for every kernel function without assuming invertibility of $\widetilde{\mathbf{K}}$.

## Source & Attribution

- **Title**: *Nonlinear Kernel Support Vector Machine with 0-1 Soft Margin Loss*
- **Author(s)**: Ju Liu, Ling-Wei Huang, Yuan-Hai Shao, Wei-Jie Chen, Chun-Na Li
- **Copyright**: Copyright © 2022 Ju Liu, Ling-Wei Huang, Yuan-Hai Shao, Wei-Jie Chen, Chun-Na Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00399 (`arXiv:2203.00399v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate lemmas, propositions, and theorems in Sections 2–3 and
Appendix A of `arXiv:2203.00399v2`, together with the P-stationarity stopping criterion in
Section 4, are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with no external megatheorems or conditional conjecture hypotheses. Informal big-$\mathcal{O}$
floating-point operation counts in Section 3.3.3 (`L01-KSVM.tex:554-564`) and empirical 10-fold
cross-validation benchmark tables on UCI datasets in Section 4 (`L01-KSVM.tex:566-894`) are
non-theorem experimental material outside formal theorem scope. Statement-level and proof-step
formalization notes (each accompanied by a compiling counterexample on Euclidean/Gaussian-kernel
carriers) are documented in `## Formalization Notes`.

## Module Overview

- `Papers/arxiv_2203_00399/Defs.lean`:
  - Binary classification labels (`IsBinaryLabelVec`), 0-1 loss (`zeroOneLoss`), positive-part
    $\ell_0$ support count (`l0PosCount`, defined via canonical `EuclideanSpace.l0Norm`), and sum
    identity `sum_zeroOneLoss_eq_l0PosCount`.
  - Proximal operator $\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}$ (`proxL01Coord`, `proxL01`) and
    coordinatewise/vectorwise global optimality (`proxL01Coord_minimal`, `proxL01_minimal`).
  - Table 1 matrices (`dataMatrix`, `labelSignedMatrix`, `labelDiag`, `augmentedDataMatrix`,
    `leftPseudoinverse`, `weightProjMatrix`) and full column rank (`HasFullColumnRank`).
  - Linear $L_{0/1}$-SVM (`linearSVMObjective`, `biasRegLinearSVMObjective`,
    `IsLinearSVMFeasible`, `IsLinearPStationaryAt`, `IsLinearPStationaryWith`,
    `IsLinearPStationary`), feature-map kernels (`IsKernelFunction`), $L_{0/1}$-KSVM
    (`augmentPoint`, `ksvmGramMatrix`, `ksvmTildeK`, `ksvmDecisionFun`, `ksvmObjective`,
    `IsKSVMFeasible`, `IsKSVMPStationary`, `ksvmSupportSet`), and $L'_{0/1}$-ADMM operators and
    stopping residuals (`admmAugLagrangian`, `admmWorkingSet`, `admmUUpdate`,
    `admmAlphaSubproblemObj`, `IsAdmmAlphaNormalEq`, `admmLambdaUpdate`, `IsAdmmStep`,
    `IsAdmmTrajectory`, `stoppingResidual1`, `stoppingResidual2`).
- `Papers/arxiv_2203_00399/LinearSVM.lean`:
  - Full-column-rank equivalences (`hasFullColumnRank_iff_linearIndependent_col`), Moore-Penrose
    pseudoinverse identification (`leftPseudoinverse_eq_pinv`,
    `isMoorePenroseInverse_leftPseudoinverse`), and spectral positivity $\lambda_H > 0$ on
    canonical `Matrix.IsHermitian.maxEigenvalue` (`maxEigenvalue_transpose_mul_weightProjMatrix_pos`).
  - Section 2.1 Theorem 1(i)–(ii): existential-$\gamma$ global-to-P-stationary optimality for all
    $m, n \ge 1$ (`isLinearPStationary_of_isGlobalMin`), universal-$\gamma$ optimality when
    $m = n + 1$ (`isLinearPStationaryWith_of_isGlobalMin_of_sq`), $m > n + 1$ counterexample to
    universal $\gamma$ (`not_forall_gamma_isLinearPStationaryWith`), and P-stationary-to-local
    optimality (`isLocalMinOn_of_isLinearPStationaryWith`, `isLocalMinOn_of_isLinearPStationary`).
  - Support vectors on parallel hyperplanes $\langle \mathbf{w}^*, \mathbf{x}_i \rangle + b^* =
    \pm 1$ (`linearDecisionFun_eq_one_or_neg_one_of_support`), unconditional existence of global
    minimizers and P-stationary points (`exists_isGlobalMin_linearSVM`,
    `exists_isLinearPStationary`), and joint active-support witness
    (`exists_linearSVM_globalMin_with_active_support`).
- `Papers/arxiv_2203_00399/KernelModel.lean`:
  - Equivalence of `IsKernelFunction` with `Matrix.PosSemidef`, `RKHS.IsPsdKernel`, and `RKHS`
    (`isKernelFunction_iff_posSemidef`, `isKernelFunction_iff_isPsdKernel`,
    `isKernelFunction_iff_exists_rkhs`); linear, polynomial, and Gaussian kernels (`linearKernel`,
    `polyKernel`, `polyKernel_eq_rkhsPolyKernel`, `paperGaussianKernel`); strict positive
    definiteness of $\mathbf{K}$ and $\widetilde{\mathbf{K}}$ on distinct inputs
    (`posDef_ksvmGramMatrix`, `posDef_ksvmTildeK`); and non-positive-semidefiniteness of
    $\tanh(\beta \langle \mathbf{x}, \mathbf{x}' \rangle + \theta)$ for $\theta < 0$
    (`not_isKernelFunction_sigmoidFunction`).
  - Section 2.2 Theorem 2: RKHS norm identities (`rkhs_norm_sq_sum_kerFun`,
    `rkhs_norm_sq_hasSum_kerFun`), unweighted and label-weighted nonparametric representer theorems
    (`unweighted_representer_theorem`, `nonparametric_representer_theorem`,
    `nonparametric_representer_theorem_real`, `nonparametric_representer_theorem_ofKernel`), and
    counterexamples when $y_i = 0$ or $c \equiv +\infty$
    (`not_nonparametric_representer_of_zero_label`, `not_nonparametric_representer_of_top_cost`).
  - Section 3.1 RKHS-to-KSVM reduction (`rkhsKSVMObjective_rkhsDecisionVec_eq_ksvmObjective`,
    `exists_ksvm_globalMin_of_rkhs_globalMin`, `rkhs_globalMin_of_ksvm_globalMin`) and
    Proposition 1 linear-kernel degeneracy to bias-regularized $L_{0/1}$-SVM
    (`ksvmObjective_linearKernel_eq_biasRegLinearSVMObjective`, `ksvm_linearKernel_globalMin_iff`,
    `exists_alpha_of_biasRegLinearSVM_globalMin`).
- `Papers/arxiv_2203_00399/OptimalityAndSV.lean`:
  - Moreau-Yosida resolvent bridge (`proxL01_mem_moreauYosidaResolvent`) and Appendix A.2 Lemma A.1
    (`le_add_inner_add_half_mul_norm_sq_of_lipschitzGrad`,
    `proxL01_eq_self_of_isGlobalMin_lipschitzGrad`, `proxL01_eq_self_of_isGlobalMin_lt_inv`,
    `proxL01_eq_self_of_isGlobalMin_gradient`, `proxL01_eq_self_of_isGlobalMin_lipschitzWith`).
  - Section 3.2 Theorem 3(i)–(ii): spectral reciprocal identity
    $1 / \lambda_{\max}(\widetilde{\mathbf{K}}^{-1}) = \lambda_{\min}(\widetilde{\mathbf{K}})$ on
    canonical `Matrix.IsHermitian.{max,min}Eigenvalue` (`inv_maxEigenvalue_inv_eq_minEigenvalue`),
    global-to-P-stationary optimality (`isKSVMPStationary_of_isGlobalMin_posDef`,
    `ksvm_isPStationary_of_isGlobalMin`), P-stationary-to-local optimality without invertibility
    (`isLocalMinOn_of_isKSVMPStationary`, `ksvm_isLocalMinOn_of_isPStationary`), global minimizer
    existence (`exists_ksvm_globalMin_of_posDef`), and Gaussian-kernel joint non-vacuity
    (`exists_gaussianKernel_ksvm_globalMin_and_pStationary`).
  - Section 3.3.1 support-vector characterizations (`proxL01_sub_smul_eq_self_iff`,
    `ksvm_alpha_mem_Ico_of_mem_supportSet`, `ksvmDecisionFun_eq_sum_supportSet`,
    `ksvmDecisionFun_eq_one_or_neg_one_of_mem_supportSet`), nonempty support-set witnesses
    (`ksvmSupportSet_nonempty_of_isGlobalMin_large_C`,
    `exists_gaussianKernel_ksvm_nonempty_supportSet`), and Section 4 stopping-residual
    characterization (`stoppingResiduals_eq_zero_iff_isKSVMPStationary`).
- `Papers/arxiv_2203_00399/ADMMConvergence.lean`:
  - Section 3.3.2 subproblem derivations (`rowSubmatrixGram_eq_transpose_submatrix_mul`,
    `admmUUpdate_eq_proxL01`, `isMinOn_admmAugLagrangian_admmUUpdate`,
    `admmAugLagrangian_sub_prox_eq_admmAlphaSubproblemObj`,
    `isMinOn_admmAugLagrangian_sub_prox_iff_admmAlphaSubproblemObj`,
    `isMinOn_admmAlphaSubproblemObj_iff_normalEq`) and Algorithm 1 single-step and trajectory
    existence/uniqueness (`existsUnique_isAdmmStep_of_posDef`,
    `existsUnique_isAdmmTrajectory_of_posDef`).
  - Section 3.3.3 & Appendix A.3 Theorem 4: constant working-set subsequence
    (`exists_strictMono_const_workingSet`), limit feasibility (`admm_limit_isKSVMFeasible`), normal
    limit equation $\widetilde{\mathbf{K}} \alpha^* = \widetilde{\mathbf{K}} \boldsymbol{\lambda}^*$
    (`admm_limit_toEuclideanLin_eq`), P-stationarity for $\gamma' \in (0, 1/\sigma)$
    (`admm_limit_lam_isKSVMPStationary`, `admm_limit_isKSVMPStationary_of_isUnit_det`), and
    unconditional local optimality (`admm_limit_isLocalMinOn`, `ksvm_admm_limit_isLocalMinOn`).
  - Period-2 cluster-point and $\gamma = 1/\sigma$ boundary counterexamples
    (`exists_admm_periodic_clusterPt_not_feasible`,
    `exists_admm_limit_not_pStationary_at_inv_sigma`).
