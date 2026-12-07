# Simplifying Deflation for Non-Convex Optimization (`arXiv:2201.11926v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, formulations, optimality conditions,
linear-system reductions, lemmas, and application models of Mohamed Tarek and Yijiang Huang,
*"Simplifying deflation for non-convex optimization with applications in Bayesian inference and
topology optimization"* (`arXiv:2201.11926v1`).

## Formalization Notes

The notes below record four statement and sign discrepancies in the compiled LaTeX source of Mohamed
Tarek and Yijiang Huang, *"Simplifying deflation for non-convex optimization with applications in
Bayesian inference and topology optimization"* (`arXiv:2201.11926v1`), together with the
corresponding Lean 4 counterexamples and amended formulations in `namespace
Papers.arxiv_2201_11926`.

### 1. Section 3.1, Second-Order Condition Eq. (4) (`arxiv_version.tex`, lines 182–186)

- **Compiled source (`arXiv:2201.11926v1`, `arxiv_version.tex`, lines 168–186)**: Equations (3)
  and (4) state that if $x$ is a regular local minimizer of Problem (1), then there exist
  $(\lambda, z_+, z_-)$ satisfying Eq. (3) and
  $$\nabla c(x)^T \nabla_{xx}^2 \mathcal{L}(x, \lambda, z_+, z_-) \nabla c(x) \succeq 0,$$
  and describe Eq. (3) together with Eq. (4) as second-order KKT sufficient conditions for
  optimality (citing Nocedal and Wright, *Numerical Optimization*, 2006).
- **Observation**: Contracting the Lagrangian Hessian with $\nabla c(x)$ tests curvature along the
  span of the equality-constraint gradients (the normal space to $c(x) = 0$) rather than along the
  linearized feasible tangent space / critical cone (see Nocedal and Wright, 2006, Theorem 12.5 for
  necessity and Theorem 12.6 for sufficiency).
- **Counterexamples (`BoxSecondOrder.lean`)**:
  - *Non-necessity*: `Papers.arxiv_2201_11926.exists_regular_isLocalMinOn_not_paperSecondOrder`
    constructs a smooth 2D box-constrained NLP ($n = 2$, $m = 1 \le n$, $f(x) = x_0^2 - x_1^2$,
    $c(x)_0 = x_1$, $l = (-1, -1)$, $u = (1, 1)$) whose strict local (and global) minimizer
    $x^* = (0, 0)$ satisfies LICQ and first-order KKT with unique multipliers, while the
    $1 \times 1$ matrix in Eq. (4) has entry $-2 < 0$
    (`¬ HasPaperSecondOrderCondition`).
  - *Non-sufficiency*: `Papers.arxiv_2201_11926.exists_regular_kkt_paperSecondOrder_not_isLocalMinOn`
    constructs a smooth 2D box-constrained NLP ($n = 2$, $m = 1 \le n$, $f(x) = -x_0^2 + x_1^2$,
    $c(x)_0 = x_1$, $l = (-1, -1)$, $u = (1, 1)$) where $x^* = (0, 0)$ satisfies LICQ, first-order
    KKT, and `HasPaperSecondOrderCondition` (entry $+2 > 0$), yet fails to be a local minimizer
    along the feasible direction $(t, 0)$.
- **Repair (`BoxSecondOrder.lean`)**: `Papers.arxiv_2201_11926.box_secondOrder_necessity_of_isLocalMinOn`
  establishes positive semidefiniteness of the Lagrangian Hessian on the active constraint kernel
  `activeKernel`, and `Papers.arxiv_2201_11926.box_strictLocalMinOn_of_ssosc` establishes strict
  local optimality under positive definiteness on `activeKernel` with strict complementarity.

### 2. Section 4.1, First Stationarity Display in Proof of Lemma 4.1 (`arxiv_version.tex`, line 272)

- **Compiled source (`arXiv:2201.11926v1`, `arxiv_version.tex`, lines 271–280)**: In the proof of
  Lemma 4.1, the first displayed stationarity equation (line 272) writes
  $$\nabla_x f(x) + \nabla_x c(x)^T \lambda + z_+ + z_- + \eta \nabla_x m(x; x_1) = 0$$
  with $+z_-$, before Eq. (10) (line 279) in the same proof writes the reduced stationarity equation
  with $-z_-$, matching Section 3.1 Eq. (3a) (line 171) and the proof of Lemma 4.2 (line 309).
- **Counterexample (`DeflationConstraints.lean`)**:
  `Papers.arxiv_2201_11926.exists_deflatedVarBoxNLP_kkt_not_plus_zMinus` exhibits a smooth 1D
  instance of Problem (8) in Lemma 4.1 ($f(x) = x_0$, $l = (0)$, $u = (2)$, $x_1 = (1)$,
  $m(x) = \Vert x - x_1 \Vert^{-2}$) at its regular local minimizer $(x^*, y^*) = ((0), 2)$, where
  `HasLICQ` and `IsDeflatedVarBoxKKTPoint` hold with $z_- = (1)$ and $\eta = 0$, whereas no
  nonnegative multipliers $(z_+, z_-)$ with $\eta = 0$ satisfy the $+z_-$ equation on line 272.
- **Repair (`DeflationConstraints.lean`)**: `Papers.arxiv_2201_11926.IsDeflatedVarBoxKKTPoint`
  uses the consistent $-z_-$ sign convention and is proved equivalent to
  `(deflatedVarBoxNLP f c l u mFun).IsKKTPoint` in
  `Papers.arxiv_2201_11926.isDeflatedVarBoxKKTPoint_iff_isKKTPoint`.

### 3. Appendix A.1 & A.2, Upper-Bound Log-Barrier Multiplier Sign (`appendix.tex`, lines 25, 44, 61, 64, 72, 89, 92, 100, 120, 136, 145, 157)

- **Compiled source (`arXiv:2201.11926v1`, `appendix.tex`, lines 11–34, 44, 60–76, 88–146, 156–160)**:
  For $\mathcal{B}_\mu(x, l, u) = -\mu(\sum_i \log(x_i - l_i) + \sum_i \log(u_i - x_i))$ with
  $z_{l_i} = \mu / (x_i - l_i)$ and $z_{u_i} = \mu / (u_i - x_i)$, lines 25 and 44 write the
  barrier stationarity condition as $\nabla f(x) + \nabla c(x)^T \lambda - z_l - z_u = 0$, and
  lines 61, 64, 72, 89, 92, 100, 120, 136, 145, and 157 propagate the $-z_u$ sign into the
  linearized Newton system and reduced residual $F(x, \lambda)$.
- **Observation**: By the chain rule on $x_i \mapsto -\mu \log(u_i - x_i)$, the partial derivative
  with respect to $x_i$ is $+\mu / (u_i - x_i) = +z_{u_i}$, whereas $x_i \mapsto -\mu \log(x_i -
  l_i)$ differentiates to $-\mu / (x_i - l_i) = -z_{l_i}$. Likewise, differentiating
  $(u_i - x_i) z_{u_i} - \mu = 0$ yields $-z_{u_i} d_i^x + (u_i - x_i) d_i^{z_u}$, which combines
  with $+d^{z_u}$ in the first block row to produce the same positive-definite diagonal barrier
  Hessian $\Sigma_k = X_l^{-1} Z_{l,k} + X_u^{-1} Z_{u,k}$ on line 126.
- **Counterexample (`BarrierSystem.lean`)**:
  `Papers.arxiv_2201_11926.exists_gradient_logBarrier_ne_paper_sign` shows that for $n = 1$,
  $\mu = 1$, $l = (0)$, $u = (2)$ at the box midpoint $x = (1)$, $\nabla \mathcal{B}_1(x) = 0 =
  -z_l + z_u$, whereas $-z_l - z_u = (-2) \ne \nabla \mathcal{B}_1(x)$.
- **Repair (`BarrierSystem.lean`, `DeflatedBarrier.lean`)**: `gradient_logBarrier`,
  `gradient_barrierObj`, `IsBarrierKKTPoint`, `IsBarrierNewtonStep`,
  `IsRescaledBarrierNewtonStep`, `IsEliminatedBarrierNewtonStep`, `isBarrierNewtonStep_iff_reduced`,
  and `barrierResidual` use $-z_l + z_u$ (and $(1, 4)$ block $+I$, $(4, 1)$ block $-Z_u$, step
  recovery $d_k^{z_u} = -z_{u,k} + \mu_j X_u^{-1}\mathbf{1} + X_u^{-1} Z_{u,k} d_k^x$), matching
  both `IsBarrierKKTPoint` (`isBarrierKKTPoint_iff_gradient_barrierObj`) and the reduced Jacobian
  $\begin{bmatrix} W + \Sigma \\ A^T \end{bmatrix}$ (`xJacobianMatrix_barrierResidual`).

### 4. Appendix A.1 & A.2, Equality-Constraint Jacobian Transpose in Stationarity Residual (`appendix.tex`, lines 72, 79, 100, 120, 136, 157)

- **Compiled source (`arXiv:2201.11926v1`, `appendix.tex`, lines 60–79, 100, 120, 136, 157)**:
  Line 79 defines $A_k := \nabla c(x_k)^T \in \mathbb{R}^{n \times m}$ (columns $\nabla c_j(x_k)$),
  matching the $(1, 2)$ block $A_k$ multiplying $d_k^\lambda \in \mathbb{R}^m$ and the $(2, 1)$
  block $A_k^T$ multiplying $d_k^x \in \mathbb{R}^n$, while the right-hand side stationarity vector
  on lines 72, 100, 120, 136, and 157 writes $A_k^T \lambda_k$.
- **Observation**: Since $\lambda_k \in \mathbb{R}^m$ and $A_k \in \mathbb{R}^{n \times m}$ has
  columns $\nabla c_j(x_k)$, the equality multiplier term $\nabla c(x_k)^T \lambda_k = \sum_{j=1}^m
  \lambda_{k,j} \nabla c_j(x_k) \in \mathbb{R}^n$ is $A_k \lambda_k$ (whereas $A_k^T \lambda_k$ has
  dimension mismatch when $m \ne n$ and differs whenever $A_k \ne A_k^T$ for $m = n$).
- **Counterexample (`BarrierSystem.lean`)**:
  `Papers.arxiv_2201_11926.exists_constraintJacobian_transpose_mulVec_ne` constructs a smooth
  regular 2D box-NLP ($n = m = 2$, $f = 0$, $c(y) = (y_1, 2 y_0)$, $l = (-1, -1)$, $u = (1, 1)$ at
  $x = (0, 0)$ with $\lambda = (1, 0)$) satisfying `(boxNLP f c l u).HasLICQ x`, strict box
  interiority, and $c(x) = 0$, for which $A *ᵥ \lambda = \sum_j \lambda_j \nabla c_j(x)$ while
  $A^T *ᵥ \lambda \ne A *ᵥ \lambda$.
- **Repair (`BarrierSystem.lean`, `DeflatedBarrier.lean`)**: `IsBarrierNewtonStep`,
  `IsRescaledBarrierNewtonStep`, `IsEliminatedBarrierNewtonStep`, `isBarrierNewtonStep_iff_reduced`,
  `toLp_jacobianTranspose_mulVec`, and `barrierResidual` use $A \lambda = \sum_j \lambda_j \nabla
  c_j(x)$.

## Source & Attribution

- **Title**: *Simplifying deflation for non-convex optimization with applications in Bayesian inference and topology optimization*
- **Author(s)**: Mohamed Tarek, Yijiang Huang
- **Copyright**: Copyright © 2022 Mohamed Tarek, Yijiang Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.11926 (`arXiv:2201.11926v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2201_11926` and are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
unproved conjecture hypotheses.

Every mathematical definition, formulation, optimality system, lemma, equivalence, Jacobian
derivation, and application problem in the compiled manuscript (`arxiv_version.tex` and
`appendix.tex` in `arXiv:2201.11926v1`) is formalized on canonical `Mathlib` and `PaperLib`
carriers (`Optimization.NonlinearProgram`, `EuclideanSpace ℝ (Fin n)`, `PiLp`, `Matrix`, `EReal`,
`ProbabilityTheory.gaussianReal`, and `InformationTheory.klDiv`). Empirical solver trajectory plots,
Pathfinder mixture-density experiments, and finite-element runtime benchmarks (Section 5.2,
Figures 1–5, and Table 1) are numerical illustrations rather than mathematical claims. Statement and
sign discrepancies encountered in the compiled LaTeX source are documented with compiling
counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Summary & Key Declarations |
|:--- |:--- |:--- |
| `BoxOptimality.lean` | Section 3.1 (lines 146–180) | Box-constrained NLP `boxNLP`, Lagrangian `boxLagrangian`, first-order KKT system `IsBoxKKTPoint`, bridge `isBoxKKTPoint_iff_isKKTPoint`, and KKT necessity/uniqueness under LICQ (`existsUnique_isBoxKKTPoint_of_isLocalMinOn_hasLICQ`). |
| `BoxSecondOrder.lean` | Section 3.1 (Eq. (4), lines 181–188) | Paper normal-space condition `HasPaperSecondOrderCondition`, 2D necessity/sufficiency counterexamples (`exists_regular_isLocalMinOn_not_paperSecondOrder`, `exists_regular_kkt_paperSecondOrder_not_isLocalMinOn`), and active-kernel/SSOSC repairs (`box_secondOrder_necessity_of_isLocalMinOn`, `box_strictLocalMinOn_of_ssosc`). |
| `DeflationWeights.lean` | Sections 3.2, 4.4, 4.5, 4.7 | Power-law deflation weights `powerDeflation`, `powerDeflationExt`, `sumPowerDeflation`, `sumPowerDeflationExt`, nonlinear-system operators `deflationMatrix`, `deflatedResidual`, `multiProdDeflatedResidual`, `multiSumDeflatedResidual`, minimum-distance equivalences `powerDeflationExt_le_iff_pow_ge`, and slack blow-up `tendsto_slack_atTop_of_tendsto_root`. |
| `DistanceMeasures.lean` | Section 4.6 (Items 1–4, 6) | $\ell_q$ deflation (`lpDeflationExt`, `lpDeflationExt_le_iff_dist_ge`), positive semidefinite quadratic-form deflation (`quadDist`, `quadDeflationExt`), smooth feature pullback deflation (`featDeflationExt`, `featDeflationExt_le_iff_dist_ge`), and offset hyper-ball deflation (`hyperballDeflation`, `hyperballDeflationExt`, `sumHyperballDeflationExt`). |
| `GeneralDeflation.lean` | Section 4 (lines 251–315) | Formulation-level slack-variable (`deflateVarNLP`), constant-bound (`deflateConstNLP`), and nonnegative-slack (`deflateNonnegVarNLP`) deflation on general `Optimization.NonlinearProgram` instances (`isKKTPoint_of_isKKTPoint_deflateVarNLP`, `hasLICQ_deflateVarNLP_iff`, `isKKTPoint_of_isKKTPoint_deflateConstNLP_strict`, `hasLICQ_deflateConstNLP_iff_of_strict`). |
| `DeflationConstraints.lean` | Sections 4.1, 4.2, 4.4, 4.6(4) | Box-NLP deflation formulations `deflatedVarBoxNLP` and `deflatedConstBoxNLP`, explicit KKT predicates `IsDeflatedVarBoxKKTPoint` and `IsDeflatedConstBoxKKTPoint`, Lemmas 4.1 & 4.2 (`lemma_deflatedVarBoxNLP`, `lemma_deflatedConstBoxNLP`), and power-law/hyper-ball specializations. |
| `DeflatedSystems.lean` | Sections 4.1–4.5 | Nonlinear system equality deflation `IsDeflatedSystemSol` (`isDeflatedSystemSol_ne_of_eq_top`, `isDeflatedSystemSol_powerDeflationExt_iff`), active-boundary sharpness for constant-bound deflation (`exists_deflatedConstBoxNLP_active_not_isBoxKKTPoint`), and 2D double-well witnesses (`exists_deflatedVarBoxNLP_witness_fin2`, `exists_deflatedConstBoxNLP_witness_fin2`, `exists_deflatedSystemSol_witness_fin2`). |
| `BarrierSystem.lean` | Appendix A.1 | Log-barrier `logBarrier`, barrier objective `barrierObj`, primal-dual barrier KKT predicate `IsBarrierKKTPoint`, 4-block Newton linearizations (`IsBarrierNewtonStep`, `IsRescaledBarrierNewtonStep`, `IsEliminatedBarrierNewtonStep`), and Schur-complement reduction to `reducedKKTMatrix` (`isBarrierNewtonStep_iff_reduced`). |
| `DeflatedBarrier.lean` | Section 3.2 & Appendix A.2 | Stacked barrier residual `barrierResidual`, deflated residual `deflatedBarrierResidual`, Jacobian product rule `xJacobianMatrix_deflatedBarrierResidual`, undeflated block symmetry `isSymm_topBlock_xJacobianMatrix_barrierResidual`, and 2D non-symmetry witnesses (`exists_deflatedBarrierGrad_jacobian_not_isSymm`, `exists_deflatedBarrierResidual_topBlock_not_isSymm`). |
| `VariationalInference.lean` | Sections 4.6(5) & 5.1 | 1D Gaussian variational map `gaussianParam` into `ProbabilityTheory.gaussianReal`, analytic KL formula `toReal_klDiv_gaussianParam` via `InformationTheory.klDiv`, KL hyper-ball deflation (`klGaussianDeflation`, `sumKlGaussianDeflation`, `deflatedVINLP`, `kkt_deflatedVINLP_implies_stationary_and_distinct`), and unconstrained log-barrier objective `viLogBarrierObj`. |
| `TopologyOptimization.lean` | Section 5.3 | Compliance objective `compliance`, reduced state map `equilibriumDisp`, reduced and coupled state-and-design NLPs (`topOptNLP`, `deflatedTopOptNLP`, `fullTopOptNLP`, `deflatedFullTopOptNLP`), hyper-ball deflation KKT/LICQ transfer (`kkt_deflatedTopOptNLP_transfer`, `kkt_deflatedFullTopOptNLP_transfer`), and 2D SIMP witness `witness_deflatedTopOpt_fin2`. |
