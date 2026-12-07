# Iterative PDE-Constrained Optimization for Seismic Full-Waveform Inversion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of M. Malovichko, A. Orazbayev, and N. Khokhlov, *Iterative PDE-constrained optimization for seismic full-waveform inversion* (`arXiv:2204.06489v1`).

## Formalization Notes

The following two minor weighting-matrix discrepancies appear in `fwi-oc.tex` (`arXiv:2204.06489v1`). Both are resolved in the formalized normal-equation and Schur-elimination statements in `Papers/arxiv_2204_06489/GaussNewtonKKT.lean` (under standard Lean axioms), where they are accompanied by explicit `Fin 1` counterexamples.

### 1. Normal-Equation Right-Hand Side Weighting (Section 3, lines 320–326, 370, 395–398)

- **Source text (`fwi-oc.tex`, lines 320–326, 370, 397)**: For the weighted discrete Gauss–Newton objective
  $$\frac{1}{2}\lVert W(r - Q G\,\delta s)\rVert_2^2 + \frac{\varepsilon}{2}\lVert s_n + \delta s\rVert_2^2,$$
  the source writes the normal-equation right-hand side as $W^T G^* Q^* r - L s_n$ (line 325), $W^T J^* r - L s_n$ (line 370), and $\sum_{j=0}^{K-1} W_j^T J_j^* r_j - L s_n$ (line 397).
- **Note**: Differentiating $\frac{1}{2}\lVert W(r - Q G\,\delta s)\rVert_2^2 + \frac{\varepsilon}{2}\lVert s_n + \delta s\rVert_2^2$ with respect to $\delta s$ yields the normal-equation right-hand side
  $$g = G^* Q^* W^T W r - L s_n = J^* W^T W r - L s_n,$$
  which matches the first block $Q^* W^T W r$ of the KKT right-hand side in Section 4 (line 485). When the receiver dimension differs from the parameter dimension, $W^T$ and $J^*$ are not conformable in the order $W^T J^*$. When the dimensions coincide and $W = 2 I$ is a real diagonal weight matrix, the expression $W^T J^* r - L s_n$ omits one factor of $W$ and fails to solve the optimality condition for the weighted objective. When $W = I$, both expressions agree.
- **Formalization & Counterexample (`Papers/arxiv_2204_06489/GaussNewtonKKT.lean`)**:
  - Amended definition: `Papers.arxiv_2204_06489.reducedRhs` and global optimality equivalence `isGlobalMin_reducedObjective_iff_normalSystem`.
  - Unit-weight agreement: `reducedRhs_one_weight`.
  - Compiling `Fin 1` counterexample with $W = 2 I$, $Q = A = P = I$, $\varepsilon = 1$, $r = 1$, $s_n = 0$: `erratum_weighted_reducedRhs_counterexample` proves that $\delta s_{\mathrm{opt}} = 4/5$ solves $H\,\delta s = J^* W^T W r - L s_n$, whereas $\delta s_{\mathrm{written}} = 2/5$ solves $H\,\delta s = W^T J^* r - L s_n$ and gives strictly larger objective value.

### 2. Omitted $W^T W$ Factor in Schur Elimination (Section 4, lines 506–516)

- **Source text (`fwi-oc.tex`, lines 506–516)**: Eliminating $\delta u = A^{-1} P\,\delta s$ from the weighted KKT system (with $F = Q^* W^T W Q$ and first-block right-hand side $Q^* W^T W r$) is written as
  $$\lambda = A^{-*}\left(Q^* r - Q^* Q A^{-1} P\,\delta s\right)$$
  and
  $$\left(P^* A^{-*} Q^* Q A^{-1} P + L\right)\delta s = P^* A^{-*} Q^* r - L s_n.$$
- **Note**: Substituting $\delta u = A^{-1} P\,\delta s$ into the first block equation $F\,\delta u + A^* \lambda = Q^* W^T W r$ with $F = Q^* W^T W Q$ gives
  $$\lambda = A^{-*}\left(Q^* W^T W r - F A^{-1} P\,\delta s\right)$$
  and substituting $\lambda$ into the second block equation $L\,\delta s - P^* \lambda = -L s_n$ yields
  $$\left(P^* A^{-*} F A^{-1} P + L\right)\delta s = P^* A^{-*} Q^* W^T W r - L s_n.$$
  The printed lines 507 and 515 omit $W^T W$, giving the unweighted ($W = I$) elimination formulas rather than the general weighted ones.
- **Formalization & Counterexample (`Papers/arxiv_2204_06489/GaussNewtonKKT.lean`)**:
  - Repaired Schur-elimination equivalence: `kktMatrix_mulVec_vec3_iff_normalSystem`.
  - Unweighted ($W = I$) specialization matching lines 507 and 515 verbatim: `kkt_unweighted_elim_eq`.
  - Compiling `Fin 1` counterexample with $W = 2 I$, $Q = A = P = I$, $\varepsilon = 1$, $r = 1$, $s_n = 0$: `erratum_weighted_kktElim_counterexample` proves that $(\delta u, \delta s, \lambda) = (4/5, 4/5, 4/5)$ solves the weighted KKT system while violating both unweighted elimination equations.

## Source & Attribution

- **Title**: *Iterative PDE-constrained optimization for seismic full-waveform inversion*
- **Author(s)**: M. Malovichko, A. Orazbayev, N. Khokhlov
- **Copyright**: Copyright © 2022 M. Malovichko, A. Orazbayev, N. Khokhlov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06489 (`arXiv:2204.06489v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical formulations, equivalence theorems, preconditioner factorizations, spectral/Krylov (RSGN-CG and FSGN-GMRes) properties, and iterative continuation equations in Sections 1–6 of `fwi-oc.tex` (`arXiv:2204.06489v1`) are formalized in Lean 4 under standard Lean axioms. Empirical wall-clock runtimes, iteration counts on the Marmousi synthetic test case, and velocity-model plots in Section 6 are experimental benchmarks rather than mathematical theorem statements, while the underlying mathematical definitions and residual identities ($E_{\mathrm{cg}}$, relative CG residual $\|H \delta s_n - g\|_2 / \|g\|_2$, $E_{\mathrm{gmres}}$, relative data residual misfit, low-to-high multi-frequency continuation, and the $-L s_n = 0$ update-penalizing variant) are proved in `IterativeInversion.lean`.

Two minor weighting-matrix discrepancies in Sections 3 and 4 of `arXiv:2204.06489v1` are resolved in the formalized statements and accompanied by compiling counterexamples; see `## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2204_06489` and are re-exported by `Papers/arxiv_2204_06489.lean`:

- [`Papers/arxiv_2204_06489/ForwardProblem.lean`](Papers/arxiv_2204_06489/ForwardProblem.lean) (Sections 1–3):
  - Reduced-space Tikhonov objective (`tikhonovObjective`) and lower-bound / data-match properties.
  - Continuous 2D PML acoustic Helmholtz differential operator (`pmlHelmholtzOp`), classical regularity guard (`IsClassicalPMLReg`), boundary-value predicates (`SatisfiesPMLHelmholtzPrelim`, `SatisfiesPMLHelmholtz`, `SatisfiesMultiSourceHelmholtz`), superposition lemmas (`satisfiesPMLHelmholtz_smul`, `satisfiesPMLHelmholtz_add`), core-domain source-support equivalence (`satisfiesPMLHelmholtzPrelim_iff_of_coreSupport`), smooth standing-wave witness on $(0, 1)^2$ (`standingWave2D`), nontrivial complex-PML and two-source witness (`exists_pmlHelmholtz_nontrivialPML_witness`), and Dirac-delta receiver sampling operator (`continuousObsOp`).
  - Discrete multi-source block-diagonal Helmholtz system (`multiSourceMatrix`), real undamped discrete Helmholtz matrix (`discreteHelmholtzReal`), complex PML block (`helmholtzComplexBlock`), 2D five-point finite-difference specialization (`fdHelmholtz2DReal`) with oscillatory indefiniteness/invertibility and explicit left/right half-plane eigenvalue witnesses (`indefinite_and_isUnit_fdHelmholtz2DReal_two`, `exists_fdHelmholtz2DReal_two_left_right_halfPlane_eigs`), and exact Fréchet differentiation (`hasFDerivAt_discreteForwardOp`, `hasFDerivAt_multiSourceForwardOp`, and real-variable counterparts) of the nonlinear discrete forward map.
- [`Papers/arxiv_2204_06489/GaussNewtonKKT.lean`](Papers/arxiv_2204_06489/GaussNewtonKKT.lean) (Sections 3–4):
  - Reduced-space Gauss–Newton objective (`reducedObjective`), sensitivity Jacobian (`jacobianMatrix`), weighted observation Gram matrix (`weightedObsGram`), regularized Hessian (`reducedHessian`), repaired right-hand side (`reducedRhs`), global minimization equivalence (`isGlobalMin_reducedObjective_iff_normalSystem`), positive definiteness for $\varepsilon > 0$, and multi-source sum decompositions (`reducedHessian_multiSource_eq_sum`, `reducedRhs_multiSource_eq_sum`).
  - Full-space PDE-constrained quadratic objective (`fullSpaceObjective`), equivalence with reduced-space minimization (`isConstrainedMin_fullSpaceObjective_iff`), $3 \times 3$ block KKT matrix (`kktMatrix`), global Lagrangian saddle-point characterization (`isSaddlePoint_fullSpaceLagrangian_iff_kkt`), Schur-complement elimination (`kktMatrix_mulVec_vec3_iff_normalSystem`), control-update equality (`kkt_controlUpdate_eq_reducedNormal`), Hermitian indefiniteness (`kktMatrix_indefinite`), and weighting-discrepancy counterexamples (`erratum_weighted_reducedRhs_counterexample`, `erratum_weighted_kktElim_counterexample`).
- [`Papers/arxiv_2204_06489/PreconditionedKKT.lean`](Papers/arxiv_2204_06489/PreconditionedKKT.lean) (Section 5):
  - Sourcewise partitioned KKT equations (`partitionedKkt_mulVec_iff`), grid-node receiver sparsity/diagonality (`gridReceiverMatrix`, `weightedObsGram_gridReceiverMatrix_eq_diagonal`, `card_support_diag_weightedObsGram_gridReceiverMatrix`), and singularity of the unpermuted `(1,1)` and `(3,3)` blocks (`not_isUnit_weightedObsGram_of_card_lt`, `not_isUnit_kktMatrix_block33`).
  - Row/column permutation (`kktRowPerm`, `kktColPerm`) and exact block-LU factorization of the permuted KKT matrix (`permutedKktMatrix_eq_lu`), single-eigenvalue `{1}` spectrum and exact 3-step GMRES termination for both left and right preconditioning (`spectrum_permutedKktUBlock_inv_mul_permutedKktMatrix`, `gmresIterate_three_permutedKktUBlock_inv_mul`, `spectrum_permutedKktMatrix_mul_permutedKktUBlock_inv`, `gmresIterate_three_permutedKktMatrix_mul_permutedKktUBlock_inv`).
  - Exact block-triangular KKT preconditioner $\mathcal{P}$ (`kktPrecond`), three-solve explicit inverse and full three-stage parallel sourcewise decoupling (`kktPrecond_inv_mulVec_vec3`, `kktPrecond_multiSource_solve_decouples`), explicit formula and non-Hermitian structure of $\mathcal{P}^{-1} \mathcal{M}$ (`kktPrecond_inv_mul_kktMatrix`, `not_isHermitian_kktPrecond_inv_mul_kktMatrix`), eigenvalue equivalence with $L^{-1} H$ (`eigenvalue_kktPrecond_inv_mul_kktMatrix_iff`), and exact finite-step GMRES convergence (`gmresIterate_kktPrecond_eq_exact`).
  - Inexact preconditioner $\tilde{\mathcal{P}}$ (`approxKktPrecond`), finite-step GMRES convergence (`gmresIterate_approxKktPrecond_eq_exact`), invertibility via canonical `Matrix.IsNoFillILU` from `PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning` (`isUnit_approxKktPrecond_of_isNoFillILU`), and strictly inexact fill-in witness (`exists_strict_isNoFillILU_fin_three`).
- [`Papers/arxiv_2204_06489/IterativeInversion.lean`](Papers/arxiv_2204_06489/IterativeInversion.lean) (Section 6):
  - End-to-end discrete Helmholtz Gauss–Newton / KKT step (`helmholtzKktStepUpdate`, `helmholtzReducedStepUpdate`, `helmholtzKktStep_control_eq_reduced`), damped Helmholtz unconditional invertibility (`isUnit_helmholtzComplexBlock_of_posImDamping`), and multi-frequency continuation trajectories (`multiFrequencyContinuation`, `multiFrequencyContinuation_kkt_eq_reduced`, `exists_continuationAdmissible_twoFreq_witness`).
  - Solver residual norms $E_{\mathrm{cg}}$, relative CG residual $\|H \delta s_n - g\|_2 / \|g\|_2$, $E_{\mathrm{gmres}}$, relative data residual misfit (`cgNormalResidualNorm`, `relativeCgNormalResidualNorm`, `gmresKktResidualNorm`, `relativeResidualNorm`), block-residual elimination identity (`reducedNormalResidual_eq_kktResidual_blocks`), canonical `Matrix.cgIterate` / `Matrix.gmresIterate` convergence equivalence (`cgIterate_reducedNormalSystem_eq_exact`, `rsgnCg_controlUpdate_eq_fsgnGmres`), update-penalizing $-L s_n = 0$ KKT variant (`updatePenaltyKktRhs`, `isGlobalMin_updatePenaltyObjective_iff`), and an end-to-end two-source $2 \times 2$ discrete Helmholtz benchmark (`exists_fdHelmholtz2D_endToEnd_witness`).
