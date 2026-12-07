# Regularized Minimal-Norm Solution of an Overdetermined System of First Kind Integral Equations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patricia Díaz de Alba, Luisa Fermo, Federica Pes, and Giuseppe Rodriguez,
*"Regularized minimal-norm solution of an overdetermined system of first kind integral equations"*,
[`arXiv:2201.12054v2`](https://arxiv.org/abs/2201.12054)
(DOI: [`10.1007/s11075-022-01282-2`](https://doi.org/10.1007/s11075-022-01282-2),
*Numerical Algorithms* 92, 471–502 (2023)), compiled from
`paperarxiv2.tex`.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled source
`paperarxiv2.tex` (`arXiv:2201.12054v2`, DOI:
`10.1007/s11075-022-01282-2`) relative to the paper's standing assumptions, together with
compiling counterexamples and amended statements formalized under standard Lean axioms.

### 1. Remark 4.2 (`paperarxiv2.tex`, lines 1159–1169): Truncation index $\kappa_{\mathrm{d}} = N_m$ as $\delta \to 0$

- **Compiled statement (`arXiv:2201.12054v2`, Remark 4.2, lines 1166–1168)**:
  > *"Indeed, from (4.7) and (4.8), $\kappa_{\mathrm{d}}=N_m$ when $\delta\to 0$, and $f^{(N_m)}$ coincides with the minimal-norm solution $f^\dagger$."*
- **Note**: While Morozov discrepancy regularization $f^{(\kappa_{\mathrm{d}})}$ does
  converge unconditionally to $f^\dagger(\mathbf{g}_{\mathrm{exact}})$ as $\delta \to 0$ whenever
  the Gram matrix $\mathcal{G}$ is positive definite (formalized in
  `blockTeigSol_morozov_converges` and `tendsto_blockTeigSol_morozov_scaledNoise`), the identity
  $\kappa_{\mathrm{d}} = N_m$ for all sufficiently small noise levels does not hold unconditionally
  without a non-degeneracy hypothesis on the last mode. Specifically, if
  $\langle \mathbf{u}_{N_m}, \mathbf{g}_{\mathrm{exact}} \rangle_2 = 0$ and the perturbed vector
  $\mathbf{g} = \mathbf{g}_{\mathrm{exact}} + \mathbf{e}$ satisfies
  $\lvert \langle \mathbf{u}_{N_m}, \mathbf{g} \rangle_2 \rvert \le \tau \|\mathbf{e}\|_2$ (for
  example, when $\mathbf{g} = (1 + \delta)\mathbf{g}_{\mathrm{exact}}$ is proportional to
  $\mathbf{g}_{\mathrm{exact}}$), then the discrepancy condition (4.7) already
  holds at $\kappa = N_m - 1$, forcing $\kappa_{\mathrm{d}} \le N_m - 1 < N_m$ for every $\delta > 0$.
- **Compiling counterexample**:
  `Papers.arxiv_2201_12054.exists_posDef_collocation_morozovParam_lt_totalCount`
  (`Papers/arxiv_2201_12054/SpectralRegularization.lean`) constructs a two-equation collocation
  system on `DirichletCurvatureSpace 0 1 zero_lt_one` ($W([0, 1])$) with $N_m = 2$, kernels
  $k_0(x, t) = 1$ and $k_1(x, t) = 2t - 1$ at $x_{1,1} = x_{2,1} = 1/2$, strictly positive-definite
  `blockGramMatrix`, discrepancy multiplier $\tau = 2 > 1$, exact right-hand side
  $\mathbf{g}_{\mathrm{exact}} = \mathbf{u}_1 \neq 0$, and perturbed data
  $\mathbf{g}_\delta = (1 + \delta)\mathbf{g}_{\mathrm{exact}}$ ($\|\mathbf{g}_\delta - \mathbf{g}_{\mathrm{exact}}\|_2 = \delta$),
  for which `blockMorozovParam` equals $1 < 2 = N_m$ for every $\delta \in (0, 1)$ (and $\le 1$ for
  all $\delta > 0$), even as $\delta \to 0^+$. (See also the finite-dimensional spectral witness
  `ContinuousLinearMap.morozovTruncParam_lt_of_last_inner_eq_zero` in
  `PaperLib/Analysis/InnerProductSpace/MorozovDiscrepancy.lean`.)
- **Amended formalization**:
  - Unconditional convergence (Remark 4.2, [Engl–Hanke–Neubauer, Def. 3.1]):
    `Papers.arxiv_2201_12054.blockTeigSol_morozov_converges` and
    `Papers.arxiv_2201_12054.tendsto_blockTeigSol_morozov_scaledNoise`.
  - Threshold equality under the additional hypothesis
    `⟪gramEigvec (N_m - 1), gExact⟫_ℝ ≠ 0` (0-indexed last eigenvector):
    `Papers.arxiv_2201_12054.blockMorozovParam_eq_totalCount_of_last_inner_ne_zero` proves that
    `blockMorozovParam = totalCount n` and `blockTeigSol = minNormSol` for all sufficiently small
    noise bounds $\delta_e \ge 0$.

### 2. Section 6 (`paperarxiv2.tex`, line 1553): Printed coefficient in closed form for $\psi_2(h_i)$

- **Compiled statement (`arXiv:2201.12054v2`, Section 6, lines 1548–1554)**:
  $$\psi_2(h_i) = g_2(h_i) - \left[\frac{(\alpha-\beta)h_i}{2z_0}+\alpha\right]\theta(0,h_i)
    + \frac{\alpha-\beta}{2}\left[\frac{h_i}{z_0}+1\right]\theta(z_0,h_i) + 2\beta h_i - z_0(\alpha-\beta)
    - \frac{a-b}{4z_0}\left[\operatorname{arsinh}(2h_i) - \operatorname{arsinh}(2(z_0+h_i))\right].$$
- **Note**: The last coefficient is printed as $\frac{a - b}{4 z_0}$ using the generic
  interval symbols $a, b$ instead of the boundary conductivity values $\alpha, \beta$
  ($\sigma(0) = \alpha$, $\sigma(z_0) = \beta$). In Section 6 the finite interval is
  $[a, b] = [0, z_0]$, so the printed numerator $a - b = -z_0$ generally differs from
  $\alpha - \beta$.
- **Compiling counterexample**:
  `Papers.arxiv_2201_12054.fdemPsi2_ne_fdemPsi2Printed`
  (`Papers/arxiv_2201_12054/GeophysicalModel.lean`) proves that for $[a, b] = [0, 4]$ with
  $z_0 = 4$, $\alpha = \beta = 1/5$, and $h_1 = 1/10$, the defining homogenized integral
  `fdemPsi2` strictly disagrees with the verbatim printed formula `fdemPsi2Printed` for any $g_2$.
- **Amended formalization**:
  `Papers.arxiv_2201_12054.fdemPsi2_eq_closedForm` proves the exact closed-form identity for any
  $z_0 > 0$ and $\alpha, \beta, h \in \mathbb{R}$ with coefficient $\frac{\alpha - \beta}{4 z_0}$
  in place of $\frac{a - b}{4 z_0}$.

## Source & Attribution

- **Title**: *Regularized minimal-norm solution of an overdetermined system of first kind integral equations*
- **Author(s)**: Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez
- **Copyright**: Copyright © 2022 Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12054 (`arXiv:2201.12054v2`); DOI: https://doi.org/10.1007/s11075-022-01282-2; Numerical Algorithms 92, 471-502 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems and lemmas in this formalization are verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

- **Formalized in full**:
  - Sections 1–2 (Introduction and Mathematical Preliminaries): `L²([a, b])` Gram–Schmidt finite-data
    non-uniqueness, continuous and discrete overdetermined boundary-constrained systems, affine
    boundary homogenization (Remark 2.1), Holladay's natural cubic spline minimum-curvature theorem
    (Remark 2.2), the Dirichlet curvature Sobolev space `W([a, b])`, its reproducing kernel `G(x, y)`
    and RKHS structure, lexicographical block indexing, and Lemma 2.3 (`ker Kᗮ = range K* = span {η_{ℓ,i}}`).
  - Section 3 (Computing the Minimal-Norm Solution): minimal-norm least-squares optimality and uniqueness (homogeneous and
    inhomogeneous boundary values), Theorem 3.1 (`f† = ∑ c_j η_j`), Green second-derivative formula
    for Riesz representers, block Gram system `G c = g`, spectral factorization `G = U Λ Uᵀ`, and
    Examples 3.2 and 3.3 (exact integrals, closed-form Riesz representers, and positive definiteness
    of a concrete `W([0, 1])` collocation Gram matrix).
  - Section 4 (Regularized Minimal-Norm Solution): Theorem 4.1 (orthonormalized Riesz basis and singular system
    of `K`, including rank-deficient positive-prefix truncation), reduced matrix `Ĝ = U Λ^{1/2}`
    and condition-number square-root relation, TEIG regularization `f^{(κ)}`, constrained
    variational optimality, residual identity, Morozov discrepancy principle, L-curve coordinate
    tradeoff, `κ_best` equivalence in `W` and `L`-norm, convergence as noise vanishes (Remark 4.2),
    and a sharp non-degeneracy hypothesis/counterexample for `κ_d = N_m`.
  - Sections 5–6 (Numerical Tests and Geophysical Case Study): exact test-problem collocation grids (`test1Nodes`,
    `test2Nodes`), scaled noise vector `e = (δ / √N_m) ‖g_exact‖₂ w`, FDEM vertical and horizontal
    coil kernels, primitives, improper tail integrals, half-line reduction, homogenized right-hand
    sides `ψ₁, ψ₂`, closed-form FDEM Riesz representers, and exact regularity / `W`-non-membership
    theorems for the test conductivity profiles `σ₁, σ₂, σ₃`.
- **Outside scope (empirical / algorithmic benchmarks)**: Matlab floating-point experiments,
  computed matrix condition numbers, Gaussian / adaptive Gauss–Kronrod quadrature approximations,
  the heuristic L-curve corner-detection algorithm (Hansen–Jensen–Rodriguez), empirical plots/tables
  (Figures 2–8, Table 1), and empirical comparisons with Galerkin/TGSVD or linear-spline discretizations.
- **Source discrepancies**: Two statement discrepancies in `arXiv:2201.12054v2` (Remark 4.2 and
  the printed `(a - b) / (4 z₀)` coefficient in `ψ₂` at line 1553) are documented with compiling
  counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2201_12054/`)

All paper declarations live strictly inside `namespace Papers.arxiv_2201_12054`.

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2201_12054.lean`](Papers/arxiv_2201_12054/) | Umbrella export | Re-exports all five paper modules |
| [`Papers/arxiv_2201_12054/CollocationDefs.lean`](Papers/arxiv_2201_12054/CollocationDefs.lean) | Sections 1–2 (Remarks 2.1–2.2, Lemma 2.3) | `integralSliceOpL2`, `collocationOpL2`, `homogenizer`, `lexIndexEquiv`, `blockIntegralOp`, `blockRiesz`, `ker_orthogonal_eq_range_adjoint_and_span_blockRiesz` |
| [`Papers/arxiv_2201_12054/MinimalNormMethod.lean`](Papers/arxiv_2201_12054/MinimalNormMethod.lean) | Section 3 (Theorem 3.1) and inhomogeneous boundary-value extension of Remark 2.1 (Section 2.1) | `minNormSol`, `existsUnique_minCurvature_leastSquares_inhomogeneous`, `exists_minNormSol_eq_doubleSum_blockRiesz`, `blockRiesz_deriv2_and_apply_eq_of_bvp`, `blockGramMatrix`, `minNormSol_eq_sum_spectralCoeff` |
| [`Papers/arxiv_2201_12054/AnalyticExamples.lean`](Papers/arxiv_2201_12054/AnalyticExamples.lean) | Examples 3.2–3.3 & Section 5 setups | `example1Kernel`, `example1Eta1`, `example1Eta2`, `posDef_blockGramMatrix_example1_singleNode`, `baartKernel`, `baartEta2`, `testProblems_isDiscreteSystemSolution` |
| [`Papers/arxiv_2201_12054/SpectralRegularization.lean`](Papers/arxiv_2201_12054/SpectralRegularization.lean) | Section 4 (Theorem 4.1, Remark 4.2) & Section 5 noise | `blockOrthoRiesz`, `blockReducedMatrix`, `blockTeigSol`, `blockMorozovParam`, `minNormSol_eq_sum_blockOrthoRiesz_and_singularSystem`, `blockTeigSol_morozov_converges`, `exists_posDef_collocation_morozovParam_lt_totalCount` |
| [`Papers/arxiv_2201_12054/GeophysicalModel.lean`](Papers/arxiv_2201_12054/GeophysicalModel.lean) | Section 6 (Geophysical Case Study) | `fdemKernelV`, `fdemKernelH`, `integral_Ioi_fdemSystemKernel_zero`, `fdemPsi1_eq_closedForm`, `fdemPsi2_eq_closedForm`, `fdemPsi2_ne_fdemPsi2Printed`, `fdem_blockRiesz_zero_deriv2_and_apply`, `fdemProfile1`, `fdemProfile2`, `fdemProfile3` |

### Shared Reusable `PaperLib` Modules

| Module | Topic | Key Declarations |
|:--- |:--- |:--- |
| [`PaperLib/Analysis/Sobolev/DirichletCurvature/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/DirichletCurvature/Defs.lean) | Curvature Sobolev classes & Green kernel | `DirichletCurvature.HasCurvatureSobolev`, `HasDirichletCurvature`, `affineBoundaryInterp`, `greenSecondKernel`, `zeroExtend` |
| [`PaperLib/Analysis/Sobolev/DirichletCurvature/GreenIsometry.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/DirichletCurvature/GreenIsometry.lean) | `W([a, b])` Hilbert space, `RKHS`, & `L²` isometry | `DirichletCurvature.DirichletCurvatureSpace`, `instRKHS`, `greenSolve`, `secondDerivEquiv` |
| [`PaperLib/Analysis/Sobolev/DirichletCurvature/ReproducingKernel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/DirichletCurvature/ReproducingKernel.lean) | Cubic reproducing kernel & `kerFun` identity | `DirichletCurvature.reproducingKernel`, `DirichletCurvatureSpace.reproducingElem`, `kerFun_apply_one` |
| [`PaperLib/Analysis/Sobolev/DirichletCurvature/IntegralRiesz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/DirichletCurvature/IntegralRiesz.lean) | Weighted integral functionals & Riesz elements | `DirichletCurvatureSpace.weightedIntegralFunctional`, `greenWeightedSecondDeriv`, `weightedIntegralRiesz` |
| [`PaperLib/NumericalAnalysis/Approximation/NaturalCubicSpline.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/NaturalCubicSpline.lean) | Natural cubic splines & curvature orthogonality | `DirichletCurvature.IsNaturalCubicSpline`, `integral_deriv2_mul_eq_zero_of_isNaturalCubicSpline` |
| [`PaperLib/NumericalAnalysis/Approximation/HolladayMinimumCurvature.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/HolladayMinimumCurvature.lean) | Holladay's theorem & 3-knot benchmark | `integral_deriv2_sq_le_of_isNaturalCubicSpline`, `integral_deriv2_sq_threeKnotSpline_lt_sineInterp` |
| [`PaperLib/Analysis/InnerProductSpace/FiniteRieszSystem.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/FiniteRieszSystem.lean) | Finite Riesz systems, Gram & singular systems | `ContinuousLinearMap.rieszRepresenter`, `gramMatrix`, `eigMatrix`, `orthoRiesz`, `spectralCoeff` |
| [`PaperLib/Analysis/InnerProductSpace/TruncatedEigendecomposition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/TruncatedEigendecomposition.lean) | TEIG regularization & variational optimality | `ContinuousLinearMap.teigCoeff`, `truncDiagPinv`, `teigSol`, `norm_spectralSqrtFactor_teigCoeff_le` |
| [`PaperLib/Analysis/InnerProductSpace/MorozovDiscrepancy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/MorozovDiscrepancy.lean) | Morozov discrepancy principle & convergence | `ContinuousLinearMap.morozovTruncParam`, `teigSol_morozov_converges`, `morozovTruncParam_lt_of_last_inner_eq_zero` |
