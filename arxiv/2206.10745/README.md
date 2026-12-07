# Derivative-Informed Neural Operator (`arXiv:2206.10745v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of derivative-informed neural operators (DINOs) from
`arXiv:2206.10745v4`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Thomas O'Leary-Roseberry, Peng Chen, Umberto Villa, and Omar Ghattas, *Derivative-Informed Neural
Operator: An Efficient Framework for High-Dimensional Parametric Derivative Learning*,
`arXiv:2206.10745v4` (`jcp_dino_rev2.tex`).

---

### 1. Cross-Term Factor of `2` in the Squared Frobenius Bound of Proposition 1

- **Source location (`arXiv:2206.10745v4`)**: Section 2.2, Proposition 1
  (`jcp_dino_rev2.tex`, lines 239–248) and Appendix C
  (`jcp_dino_rev2.tex`, lines 861–882).
- **Published preprint statement**: At every parameter sample $m$, Proposition 1 states the
  unscaled squared Frobenius inequality
  $$\|\nabla q - \nabla f_w\|_F^2 \le \|\Sigma_r - U_r^T \nabla f_w V_r\|_F^2
    + \sum_{i=r+1}^{\min\{d_Q, d_M\}} \sigma_i^2
    + \|(I_{d_Q} - U_r U_r^T) \nabla f_w (I_{d_M} - V_r V_r^T)\|_F^2
    + \|(I_{d_Q} - U_r U_r^T) \nabla f_w V_r\|_F^2
    + \|U_r^T \nabla f_w (I_{d_M} - V_r V_r^T)\|_F^2.$$
  In Appendix C (lines 861–865), the proof derives the exact four-way orthogonal decomposition
  (`eq:jac_error_decomposition`, lines 855–860) and then bounds the doubly complementary squared
  term $\|(I_{d_Q} - U_r U_r^T)(\nabla q - \nabla f_w)(I_{d_M} - V_r V_r^T)\|_F^2$ by
  $\|(I_{d_Q} - U_r U_r^T)\nabla q (I_{d_M} - V_r V_r^T)\|_F^2 + \|(I_{d_Q} - U_r U_r^T)\nabla f_w
  (I_{d_M} - V_r V_r^T)\|_F^2$ without the factor of $2$ from $(a + b)^2 \le 2a^2 + 2b^2$.
- **Discrepancy and counterexample**:
  - When all trailing singular values vanish ($\sigma_i = 0$ for $i > r$, the exact reduced-SVD
    regime), $(I_{d_Q} - U_r U_r^T)\nabla q (I_{d_M} - V_r V_r^T) = 0$ and the unscaled formula
    holds with exact equality (`Papers.arxiv_2206_10745.IsTruncatedSVD.frobenius_norm_sq_sub_eq_of_tail_zero`
    and `Papers.arxiv_2206_10745.paramJacobian_frobenius_norm_sq_sub_eq_of_tail_zero`).
  - When a truncated singular value is nonzero ($\sigma_i > 0$ for some $i > r$), the unscaled
    squared inequality need not hold. On $d_M = d_Q = 2$ at truncation rank $r = 1$ under the
    standard Gaussian measure $\nu = \mathcal{N}(0, I_2)$ (`ProbabilityTheory.stdGaussian
    (EuclideanSpace ℝ (Fin 2))`), consider the smooth maps
    $$q(m) = \mathrm{diag}(2, 1)\, m, \qquad f_w(m) = \mathrm{diag}(2, -1)\, m,$$
    which belong to $H^1_\nu(\mathbb{R}^2, \nu; \mathbb{R}^2)$ with rank-$1$ truncated SVD
    $U_1 = V_1 = (1, 0)^T$ and $\Sigma_1 = (2)$ ($\sigma_1 = 2$, $\sigma_2 = 1$). At every
    parameter sample $m \in \mathbb{R}^2$, $\|\nabla q(m) - \nabla f_w(m)\|_F^2 = \|\mathrm{diag}(0,
    2)\|_F^2 = 4$, whereas the unscaled right-hand side evaluates to $0 + 1^2 + 1^2 + 0 + 0 = 2 <
    4$. This counterexample is verified in
    `Papers.arxiv_2206_10745.exists_isTruncatedSVD_unscaled_bound_false_fin2`
    (`TruncatedSvdError.lean`) and lifted to smooth Gaussian $H^1_\nu$ parametric maps in
    `Papers.arxiv_2206_10745.exists_memBochnerH1_stdGaussian_unscaled_prop1_false`
    (`ReducedBasis.lean`).
- **Formalized statements**: Alongside the exact four-term identity
  (`paramJacobian_frobenius_norm_sq_sub_eq`) and the exact reduced-SVD equality
  (`paramJacobian_frobenius_norm_sq_sub_eq_of_tail_zero`), we prove both the sharp factor-of-$2$
  squared Frobenius bound (`paramJacobian_frobenius_norm_sq_sub_le`, attained with equality $4 = 4$
  on the counterexample above):
  $$\|\nabla q - \nabla f_w\|_F^2 \le \|\Sigma_r - U_r^T \nabla f_w V_r\|_F^2
    + 2 \sum_{i=r+1}^{\min\{d_Q, d_M\}} \sigma_i^2
    + 2 \|(I_{d_Q} - U_r U_r^T) \nabla f_w (I_{d_M} - V_r V_r^T)\|_F^2
    + \|(I_{d_Q} - U_r U_r^T) \nabla f_w V_r\|_F^2
    + \|U_r^T \nabla f_w (I_{d_M} - V_r V_r^T)\|_F^2,$$
  and the unsquared root-sum Frobenius triangle bound (`paramJacobian_frobenius_norm_sub_le`). The
  qualitative conclusion of Proposition 1 — that controlling the full Jacobian error requires
  controlling both the trailing singular values and the surrogate Jacobian on the complementary
  subspaces — is preserved unchanged.

## Source & Attribution

- **Title**: *Derivative-Informed Neural Operator: An Efficient Framework for High-Dimensional Parametric Derivative Learning*
- **Author(s)**: Thomas O'Leary-Roseberry, Peng Chen, Umberto Villa, Omar Ghattas
- **Copyright**: Copyright © 2022 Thomas O'Leary-Roseberry, Peng Chen, Umberto Villa, Omar Ghattas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10745 (`arXiv:2206.10745v4`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv-2206.10745/` reside inside `namespace Papers.arxiv_2206_10745`
and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero external literature axioms (`megatheorem`s) and zero unproved conjecture hypotheses:

- **Formalized mathematical content**:
  - **Section 1 & Section 2.1 (`eq:state`, `eq:implicit_jacobian`) and Appendix A (`alg:data_gen`)**:
    state-constrained implicit Jacobian differentiation
    $\nabla(Q \circ u)(m) = -\frac{dQ}{du}(u(m))\left[\frac{\partial R}{\partial u}(u(m), m)\right]^{-1}\frac{\partial R}{\partial m}(u(m), m)$
    and matrix-free linearized forward and adjoint reduced Jacobian identities.
  - **Section 2 (`h1_exp_risk`, `h1_emp_risk`)**: parametric Fréchet Jacobians on
    `EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)` equipped with the matrix Frobenius
    norm, discrete Bochner spaces $L^2_\nu$ and $H^1_\nu$ (`MemBochnerL2`, `MemBochnerH1`),
    inclusion $H^1_\nu \subseteq L^2_\nu$, Gaussian second-moment $H^1_\nu$ membership criteria,
    and expected/empirical DINO risk minimization including unbiasedness over i.i.d. product
    measures.
  - **Section 2.2 & Appendices B, C, D (`eq:qSVD`, `prop:decompose_h1_seminorm`,
    `prop:submatrix_svd_convergence`, `eq:dependent_samples`, `derivative_schematic`)**: Frobenius
    orthogonal projector and four-way Pythagorean decompositions, rank-`r` truncated and reduced
    SVDs (`IsTruncatedSVD`, unconditional existence, exact Frobenius tail error, left/right
    nullspace characterizations), Proposition 1 (exact four-term identity, sharp factor-of-$2$
    squared bound, unsquared root-sum bound, exact reduced-SVD equality, and smooth Gaussian
    $H^1_\nu$ counterexample for the unscaled inequality; see `## Formalization Notes`), Figure 1
    projected automatic-differentiation Jacobian extraction $\nabla(U_k^T f_w(m)) V_k = U_k^T
    \nabla f_w(m) V_k$, and Proposition 2 expectations under both independent and shared uniform
    $k$-subset column subsampling (`uniformSubsetMeasure`).
  - **Section 2.3 & Appendix B (`ridge_function`, `prop:jacobian_ridge_orthogonality`,
    `theorem:dim_independent_dino`, `eq:active_subspace`, `eq:derivative_output_basis`,
    `rb_dino_schematic`)**: reduced-basis neural operators
    $f_w^{\bar{r}}(m) = \Phi_{\bar{r}_Q}\phi_{\bar{r}}(\Psi_{\bar{r}_M}^T m, w) + b$, unconditional
    matrix chain rule, Proposition 3 left and right Jacobian orthogonality, Theorem 1 equivalence of
    reduced-space and ambient-space Jacobian optimization (`IsMinOn`, `IsLocalMin`, weight
    `fderiv` and `gradient`, plus empirical and expected full-$H^1_\nu$ reduced-space training
    equivalences of Figure 2 and Eq. 17b), and symmetry, positive semidefiniteness, trace, and
    kernel properties of the derivative-informed active-subspace and output-basis matrices.
  - **Section 3.2–3.4 (`eq:opt_formulations`, `gn_accuracy`, `rgn_accuracy`)**: $L^2_\nu$, full
    $H^1_\nu$, DIPNet full $H^1_\nu$, truncated $H^1_\nu$, and subsampled truncated $H^1_\nu$
    training losses, inverse-problem weighted data-misfit and Gaussian prior objectives, exact
    data-misfit Euclidean gradient (`hasGradientAt_dataMisfit`, `gradient_dataMisfit`), surrogate
    gradient error propagation, Gauss–Newton and reduced Gauss–Newton Hessians, nullspace corruption
    lower bounds, and generalization accuracy metrics.
  - **Intended-domain nonlinear PDE & softplus DIPNet synthesis (`PdeModel.lean`,
    `DipnetSynthesis.lean`)**: smooth multi-layer `Real.softplus` neural operators on canonical
    `NeuralNetwork.ANNChain` architectures (`softplusChainEval`, `dipnetEval`) paired with a coupled
    three-parameter, two-state lognormal cubic reaction-diffusion PDE system (`rdiffResidual`,
    `rdiffState`) under `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))`, jointly
    inhabiting all main theorem hypotheses (`rdiff_dipnet_joint_synthesis`).
- **Empirical numerical experiments outside formalization scope**: Section 3's two-dimensional
  continuum finite-element boundary-value discretizations ($64 \times 64$ FEniCS meshes for 2D
  reaction-diffusion, steady Navier–Stokes-driven convection-reaction-diffusion, and neo-Hookean
  hyperelasticity) and empirical Adam/TensorFlow training curves (Figures 3–9 and Table 1) are
  numerical benchmark studies rather than formal theorem statements.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2206.10745/BochnerRisk.lean` | Parametric Fréchet Jacobians, discrete Bochner spaces $L^2_\nu$ and $H^1_\nu$, expected and empirical DINO risks, implicit state Jacobian differentiation, and matrix-free forward/adjoint reduced solves. |
| `Papers/arxiv-2206.10745/TruncatedSvdError.lean` | Frobenius orthogonal decompositions, rank-`r` truncated and reduced SVDs, matrix-level Proposition 1 bounds and `Fin 2` counterexample, and uniform `k`-subset subsampling expectations (Proposition 2). |
| `Papers/arxiv-2206.10745/InverseMetrics.lean` | Training loss formulations, inverse-problem data-misfit gradients, Gauss–Newton and reduced Gauss–Newton Hessians, nullspace corruption bounds, and generalization accuracy metrics. |
| `Papers/arxiv-2206.10745/ReducedBasis.lean` | Gaussian $H^1_\nu$ criteria, parametric-Jacobian Propositions 1 & 2, Figure 1 AD extraction, smooth Gaussian Proposition 1 counterexample, reduced-basis neural operators, Proposition 3, Theorem 1, Figure 2 reduced training equivalence, and active/output subspace matrices. |
| `Papers/arxiv-2206.10745/PdeModel.lean` | Smooth multi-layer `Real.softplus` `ANNChain` operators, Cardano depressed-cubic solver, and coupled three-parameter lognormal cubic reaction-diffusion PDE (`d_M = 3, d_U = 2, d_Q = 2`) with full rank `2` everywhere. |
| `Papers/arxiv-2206.10745/DipnetSynthesis.lean` | Multi-layer `Real.softplus` DIPNet operators (`dipnetEval`) and joint intended-domain synthesis (`rdiff_dipnet_joint_synthesis`). |
| `Papers/arxiv-2206.10745.lean` | Umbrella module re-exporting all six modules of `Papers.arxiv_2206_10745`. |
