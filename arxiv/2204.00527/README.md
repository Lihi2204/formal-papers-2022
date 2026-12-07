# Coupling and Selecting Constraints in Bayesian Optimization under Uncertainties

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
mathematical problem formulations, multi-output Gaussian process models, acquisition and uncertainty
sampling criteria, Schur-complement covariance updates, algorithmic state transitions, and
analytical test-case properties from `arXiv:2204.00527v2`.

## Source & Attribution

- **Title**: *Coupling and selecting constraints in Bayesian optimization under uncertainties*
- **Author(s)**: Julien Pelamatti, Rodolphe Le Riche, Céline Helbert, Christophette Blanchet-Scalliet
- **Copyright**: Copyright © 2022 Julien Pelamatti, Rodolphe Le Riche, Céline Helbert, Christophette Blanchet-Scalliet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.00527 (`arXiv:2204.00527v2`, submitted 2022-04-01); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All mathematical definitions, equations, analytical
  derivations, covariance/variance identities, dominance inequalities, algorithmic iterations
  (`REF`, `SMCS`, `MMCU`, `MMCS`), and analytical benchmark formulations (`eq:2danalytic`,
  `eq:4d_analytic`, and the 27-dimensional rotor chance-constrained problem) in Sections 3–7 and
  Appendices B–E of `arXiv:2204.00527v2`.
- **Empirical & software boundaries**: Numerical `R` implementation details (`DiceKriging`, `kergp`,
  COBYLA hyperparameter restarts, Latin Hypercube candidate generation in Section 6.2) and empirical
  convergence plots, boxplots, and proprietary NASA Rotor 37 CFD simulation counts (Figures 1–16 and
  Table 1 in Sections 4.3, 5, and 7) are empirical benchmark outputs rather than mathematical
  theorems. Statement and formula discrepancies in `arXiv:2204.00527v2` are documented with
  compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2204_00527`)

- [`Papers/arxiv_2204_00527.lean`](Papers/arxiv_2204_00527/): Top-level umbrella module re-exporting
  all paper modules.
- [`ProblemFormulation.lean`](Papers/arxiv_2204_00527/ProblemFormulation.lean): Section 3 (, Eqs.
  `\eqref{PBDef}` and `\eqref{newproblem}`), Section 4 independence product factorization vs.
  correlated failure, Section 7.2 2D analytical test case (`\eqref{eq:2danalytic}`: exact expected
  objective, strict monotonicity, deterministic constraint sum, negative covariance
  `-65750000 / 9`, feasible/infeasible witnesses, and strict sub-multiplicativity of joint
  feasibility), Sections 4.3 & 7.3 4D analytical test case (`\eqref{eq:4d_analytic}`: product
  uniform measure on `[-5, 5]^2`, affine constraint coupling, closed-form expected objective, and
  feasible/infeasible witnesses), and Section 7.4 27D rotor chance-constrained formulation.
- [`MultiOutputModel.lean`](Papers/arxiv_2204_00527/MultiOutputModel.lean): Section 4.1 (,
  Eqs. `\eqref{eq:K_G}`, `\eqref{eq:kernelTensorP}`, `\eqref{ZGP}`, and `C^{(t)}(x)`), Section 4.3
  PoF modeling error, Section 6.2.1 vanishing hypersphere angle derivatives (`m ≤ d` and boundary
  angles `sin(θ_{m,k}) = 0`), Appendix B transpose witness, and
  Appendix C (: multivariate Gaussian lower-orthant CDF
  `mvnLowerOrthantCDF`, diagonal product factorization, non-Gaussianity of `C^{(t)}(x)`, Fubini
  identity `integral_constraintMarginProcess_eq`, incumbent target `incumbentFeasibleTarget` for Eq.
  `\eqref{CurrFeasMin}`, and double-loop Monte Carlo feasibility estimator
  `mcTrajectoryFeasibleProb`).
- [`AcquisitionCriteria.lean`](Papers/arxiv_2204_00527/AcquisitionCriteria.lean): Shared definitions for Feasible
  Improvement and Expected Feasible Improvement (`objectiveImprovement`, `feasibleImprovement`,
  `expectedImprovementObj`, `expectedFeasibleImprovement`), enriched designs
  (`singleObjEnrichedDesign`, `blockEnrichedDesign`, `multiSampleEnrichedDesign`,
  `singleConstraintEnrichedDesign`), SUR and Kriging Believer objective improvement variances
  (`oneStepImprovementVarSUR`, `oneStepImprovementVarKB`), Bernoulli feasibility variances
  (`currentFeasVar`, `oneStepFeasVarBlock`, `oneStepFeasVarAll`, `oneStepFeasVarSingle`,
  `feasibilityVarReduction`), and unified sampling proxies (`samplingProxySUR`, `samplingProxyKB`).
- [`RobustAcquisition.lean`](Papers/arxiv_2204_00527/RobustAcquisition.lean): Section 4.2 EFI
  independence factorization (`integral_feasibleImprovement_eq_efi`), closed-form EI, finite
  candidate maximization (`exists_isMaxOn_expectedFeasibleImprovement`), multi-output Kriging
  Believer block mean invariance and Schur covariance update (`\eqref{MOUpdate}`), Loewner-order
  covariance reduction, Bernoulli lower-orthant indicator variance (`p(u)(1 - p(u))`), and Appendix D closed-form `Var(I^{(s)})`, predictive Gaussian law of
  `m_Z^{(t+1)}(x_targ)`, variance conservation, Law of Total Variance identity, and strict SUR
  variance reduction.
- [`ConstraintSelection.lean`](Papers/arxiv_2204_00527/ConstraintSelection.lean): Section 5.1 decoupled `(u_f, u_g)`
  optimality and strict dominance over common `u`, Section 5.2 multi-sample specialization, rank-1
  single-constraint Schur update (`K_G^{(t)} - k_new⁻¹ w wᵀ`), strict cross-constraint variance
  reduction (`singleConstraint_diag_lt_of_crossCov_ne_zero`), uncoupled `SMCS` diagonal product
  formula, equivalence of minimizing `S_g` and maximizing variance reduction, deterministic Dirac
  specialization, Section 6.1 & Appendix E state transitions and `k`-step runs for `REF`, `SMCS`,
  `MMCU`, and `MMCS` (Algorithms 1–5), equal `1 / l` isotopic evaluation shares, Gram dimension
  bound `t_init * l + k < (t_init + k) * l`, uncoupled hypersphere equivalences `MMCU = REF` and
  `MMCS = SMCS` at `θ = π / 2`, Kronecker isotopic posterior covariance factorization, and joint
  intended-domain non-vacuity on the 2D analytical test case (`analytic2d_mmcs_joint_nonvacuity`).

### Supporting `PaperLib` Modules

- `PaperLib.Optimization.ChanceConstrained.Basic`: Joint chance-constrained satisfaction events,
  measure-theoretic feasibility (`IsMeasureJCCFeasible`), and empirical sample feasibility rates.
- `PaperLib.Statistics.GaussianProcess.Posterior`: Finite-design GP Gram matrices, cross-covariance
  vectors, and posterior mean and covariance kernels (`gpGramMatrix`, `gpCrossCov`,
  `gpPosteriorMean`, `gpPosteriorCov`).
- `PaperLib.Statistics.Bayesian.ExpectedImprovement`: Univariate Gaussian expected improvement
  and closed-form normal CDF/PDF identities.
- `PaperLib.Statistics.Bayesian.HypersphereKernel`: Hypersphere Cholesky decomposition of
  finite-index covariance matrices (Zhou, Qian, and Zhou 2011), tensor-product covariance kernels,
  and real Kronecker positive definiteness.
- `PaperLib.Statistics.Bayesian.GaussianConditioning`: Noiseless (`σ = 0`) GP conditioning bridge
  to conditional multivariate Gaussian distributions, sequential block and rank-1 Schur updates,
  Kriging Believer mean invariance, and integrated mean/covariance updates.
- `PaperLib.Statistics.Bayesian.ImprovementVariance`: Closed-form Gaussian improvement second
  moment and variance, Markov-kernel Law of Total Variance, Gaussian location-mixture identity, and
  strict one-step-ahead variance reduction.

## Formalization Notes

### Statement & Formula Discrepancies (`arXiv:2204.00527v2`)

This document records mathematical statement and formula discrepancies noted while formalizing
Julien Pelamatti, Rodolphe Le Riche, Céline Helbert, and Christophette Blanchet-Scalliet,
*Coupling and selecting constraints in Bayesian optimization under uncertainties*
(`arXiv:2204.00527v2`, `article.tex`). Each item below is accompanied
by a compiling counterexample or witness on genuine carriers under the paper's standing assumptions,
together with the corresponding Lean 4 formulation.

---

### 1. Duplicate Density Factor in the Integrated Covariance `k_Z^{(t)}` (Section 4.1, Eq. `\eqref{ZGP}`, line 398)

- **Compiled source location**: `article.tex`, Section 4.1, Eq. `\eqref{ZGP}`, line 398 of `arXiv:2204.00527v2`.
- **Observation**: For the integrated objective Gaussian process
  $Z^{(t)}(\mathbf{x}) = \mathbb{E}_{\mathbf{U}}[F^{(t)}(\mathbf{x}, \mathbf{U})]$, line 398 writes
  $$
  k_Z^{(t)}(\mathbf{x}, \mathbf{x}') = \iint_{\mathbb{R}^m}
    k_F^{(t)}(\mathbf{x}, \mathbf{u}, \mathbf{x}', \mathbf{u}')\,
    \rho_{\mathbf{U}}(\mathbf{u}')\,\rho_{\mathbf{U}}(\mathbf{u}')\,d\mathbf{u}\,d\mathbf{u}',
  $$
  repeating $\rho_{\mathbf{U}}(\mathbf{u}')$ twice rather than pairing
  $\rho_{\mathbf{U}}(\mathbf{u})\,\rho_{\mathbf{U}}(\mathbf{u}')$. For a non-uniform density
  $\rho_{\mathbf{U}}$, the literal integral on line 398 does not equal the bilinear covariance of
  $\mathbb{E}_{\mathbf{U}}[F^{(t)}(\mathbf{x}, \mathbf{U})]$ (and fails to integrate over bounded
  vs. unbounded support with unit weight in $\mathbf{u}$).
- **Lean witness**: `Papers.arxiv_2204_00527.zgp_duplicate_density_ne_integratedObjCov` in
  `Papers/arxiv_2204_00527/MultiOutputModel.lean` verifies on $\mathcal{S}_U = [0, 1]$ with the
  probability density $\rho_U(u) = 2u$, unit covariance kernel $k_F \equiv 1$, and empty initial
  design that the genuine integrated variance equals $1$, whereas the literal integral with
  $\rho_U(u')\rho_U(u')$ equals $4 / 3 \neq 1$.
- **Formalization**: `Papers.arxiv_2204_00527.integratedObjCov` (`integratedObjCov_eq_double_integral`,
  `isCovarianceKernel_integratedObjCov`) integrates against $d\mu(\mathbf{u})\,d\mu(\mathbf{u}')$ via
  `ProbabilityTheory.integratedCov`.

---

### 2. `\arg\min` Written for Expected Feasible Improvement Maximization (Section 4.2, Eqs. `\eqref{eq:EFI2}`–`\eqref{eq:EFI3}`, and Algorithms 1–5)

- **Compiled source location**: `article.tex`, Section 4.2, Eqs. `\eqref{eq:EFI2}` (line 422) and `\eqref{eq:EFI3}` (line 427),
  Section 6.1 Algorithm 1 (, line 811), and Appendix E Algorithms 2–5
  (, , , , lines 1369,
  1399, 1434, 1467) of `arXiv:2204.00527v2`.
- **Observation**: The surrounding prose explicitly specifies that $\mathbf{x}_{\mathrm{targ}}$
  *maximizes* the Expected Feasible Improvement (lines 417, 420, 810, 852, 1368, 1398, 1433, 1466),
  whereas the displayed equations write $\mathbf{x}_{\mathrm{targ}} = \arg\min_{\mathbf{x}}
  \mathbb{E}[\mathrm{FI}^{(t)}(\mathbf{x})]$ and $\arg\min_{\mathbf{x}} \mathrm{EI}^{(t)}(\mathbf{x})
  \mathbb{P}(C^{(t)}(\mathbf{x}) \leq 0)$. Because $\mathrm{FI}^{(t)}(\mathbf{x}) \ge 0$ pointwise
  and $\mathrm{EFI}^{(t)}(\mathbf{x}) = 0$ at any point with zero feasibility probability,
  minimizing $\mathrm{EFI}^{(t)}$ selects infeasible zero-EFI points rather than promising feasible
  candidates. (In addition, line 1374 of Algorithm 2 writes the common-$\mathbf{u}$ design update
  with $(\mathbf{x}^{t+1}, \mathbf{u}_f^{t+1}, \mathbf{u}_g^{t+1})$ where lines 1373 and 1375–1376
  use the single pair $(\mathbf{x}^{t+1}, \mathbf{u}^{t+1})$.)
- **Lean witness**: `Papers.arxiv_2204_00527.efi_argmin_selects_infeasible_not_maximizer` in
  `Papers/arxiv_2204_00527/RobustAcquisition.lean` constructs a continuous instance on
  $\mathcal{S}_X = [-1, 1]$ under $U \sim \mathrm{Uniform}(0, 1)$ at $\alpha = 0.05$ where $x = -1$
  is chance-feasible, has strictly positive $\mathrm{EFI}$, and globally maximizes $\mathrm{EFI}$ on
  $[-1, 1]$, while $x = 1$ is chance-infeasible, has $\mathrm{EFI}(1) = 0$, and globally minimizes
  $\mathrm{EFI}$ on $[-1, 1]$.
- **Formalization**: Target selection maximizes `expectedFeasibleImprovement` via `IsMaxOn` in
  `Papers.arxiv_2204_00527.exists_isMaxOn_expectedFeasibleImprovement` and in
  `commonUTemplateStep` / `constraintSelTemplateStep` (`refStep`, `smcsStep`, `mmcuStep`,
  `mmcsStep`), with `refStep` enriching by the single pair `(xNext, uNext)`.

---

### 3. Gram Matrix Transpose Order in the Hypersphere Decomposition (Appendix B, line 1242)

- **Compiled source location**: `article.tex`, Appendix B, line 1242 vs. lines 1238 and 1246–1253 of `arXiv:2204.00527v2`.
- **Observation**: Line 1238 defines the discrete hypersphere covariance kernel as the inner product
  of the row feature vectors $k(z_m, z_{m'}) = \phi(z_m)^\top \phi(z_{m'})$, where row $m$ of the
  lower-triangular $l \times l$ factor $\mathbf{L}$ (lines 1246–1253; note line 1226 also lists an
  extra $b_{m, 0}$ component alongside $1, \dots, l$) lies on the sphere of radius $\sigma_z$. The
  matrix of row inner products is $(\mathbf{L}\mathbf{L}^\top)_{m, m'} = \sum_{d=1}^l L_{m, d}
  L_{m', d}$, which has constant diagonal $\sigma_z^2$. Line 1242 instead writes
  $\mathbf{T} = \mathbf{L}^\top \mathbf{L}$ (column inner products), whose diagonal entries vary
  with the angles $\theta_{m, d}$ and do not match $\phi(z_m)^\top \phi(z_{m'})$.
- **Lean witness**: `Papers.arxiv_2204_00527.hypersphereFactor_transpose_mul_self_ne_kernelMatrix`
  (and `hypersphereFactor_transpose_mul_self_zero_zero_pi_div_three`) in
  `Papers/arxiv_2204_00527/MultiOutputModel.lean` verifies for $l = 2$, $\sigma_z = 1$, and
  $\theta_{m, d} = \pi / 3 \in [-\pi, \pi]$ that $(\mathbf{L}^\top \mathbf{L})_{0, 0} = 5 / 4 \neq 1$,
  whereas $\mathbf{L}\mathbf{L}^\top$ is strictly positive definite with unit diagonal
  (`posDef_hypersphereKernelMatrix_pi_div_three`).
- **Formalization**: `ProbabilityTheory.hypersphereKernelMatrix` in
  `PaperLib/Statistics/Bayesian/HypersphereKernel.lean` and
  `Papers.arxiv_2204_00527.oaiHypersphereKernel` use $\mathbf{L}\mathbf{L}^\top$, matching
  `hypersphereKernelMatrix_apply_eq_inner`.

---

### 4. Interchanged Normal PDF `\phi` and CDF `\Phi` in Restated `EI` Formula (Appendix D, line 1304)

- **Compiled source location**: `article.tex`, Appendix D, line 1304 vs. Section 4.2 Eq. `\eqref{eq:EI}` (line 431) of
  `arXiv:2204.00527v2`.
- **Observation**: Section 4.2 Eq. `\eqref{eq:EI}` (line 431) states the standard Expected
  Improvement formula
  $$
  \mathrm{EI}^{(t)}(\mathbf{x}) = (z_{\min}^{\mathrm{feas}} - m_Z^{(t)}(\mathbf{x}))\,\Phi(w)
    + \sigma_Z^{(t)}(\mathbf{x})\,\phi(w),
  \qquad w = \frac{z_{\min}^{\mathrm{feas}} - m_Z^{(t)}(\mathbf{x})}{\sigma_Z^{(t)}(\mathbf{x})}.
  $$
  When recalling $\mathrm{EI}^{(s)}(\mathbf{x})$ in Appendix D (line 1304), $\phi$ and $\Phi$ are
  interchanged as $(z_{\min}^{\mathrm{feas}} - m_Z^{(s)}(\mathbf{x}))\,\phi(w) +
  \sigma_Z^{(s)}(\mathbf{x})\,\Phi(w)$, which can take strictly negative values even though
  $I^{(s)}(\mathbf{x}) = (z_{\min}^{\mathrm{feas}} - Z^{(s)}(\mathbf{x}))^+ \ge 0$.
- **Lean witnesses**: `Papers.arxiv_2204_00527.appendixD_swapped_ei_ne_expectedImprovement` and
  `Papers.arxiv_2204_00527.appendixD_swapped_ei_neg_witness` in
  `Papers/arxiv_2204_00527/RobustAcquisition.lean` prove that at $(z_{\min}, m, \sigma) = (0, 0, 1)$
  the interchanged formula evaluates to $1 / 2 \neq (2\pi)^{-1/2} = \mathrm{EI}(0, 0, 1)$, and at
  $(z_{\min}, m, \sigma) = (-2, 0, 1)$ it is strictly negative while `expectedImprovement (-2) 0 1 > 0`.
- **Formalization**: `Papers.arxiv_2204_00527.expectedImprovementObj` (`expectedImprovementObj_of_pos`,
  `integral_objectiveImprovement_eq`) uses the exact expectation formula of Eq. `\eqref{eq:EI}`.

---

### 5. Law of Total Variance Decomposition vs. Stepwise Uncertainty Reduction Criterion (Appendix D, lines 1328–1331)

- **Compiled source location**: `article.tex`, Appendix D, lines 1328–1331 vs. Section 5.1 Eq. `\eqref{eq:S1}` (lines 590–591)
  of `arXiv:2204.00527v2`.
- **Observation**: Conditioning on $F(\mathcal{D}_f^{(t)}) = \mathbf{f}^{(t)}$ alone (before
  observing $F(\tilde{\mathbf{x}}, \tilde{\mathbf{u}})$), lines 1328–1331 apply the Law of Total
  Variance with respect to $m_Z^{(t+1)}(\mathbf{x}_{\mathrm{targ}})$:
  $$
  \mathbb{E}\!\left[\psi_{\mathrm{VI}}(m_Z^{(t+1)}(\mathbf{x}_{\mathrm{targ}}),
    \sigma_Z^{(t+1)}(\mathbf{x}_{\mathrm{targ}}))\right]
  + \mathrm{Var}\!\left[\psi_{\mathrm{EI}}(m_Z^{(t+1)}(\mathbf{x}_{\mathrm{targ}}),
    \sigma_Z^{(t+1)}(\mathbf{x}_{\mathrm{targ}}))\right].
  $$
  Because $(\sigma_Z^{(t+1)}(\mathbf{x}_{\mathrm{targ}}))^2 +
  \mathrm{Var}(m_Z^{(t+1)}(\mathbf{x}_{\mathrm{targ}})) =
  (\sigma_Z^{(t)}(\mathbf{x}_{\mathrm{targ}}))^2$, the Gaussian location-mixture law of
  $Z(\mathbf{x}_{\mathrm{targ}})$ Marginalized over $m_Z^{(t+1)}(\mathbf{x}_{\mathrm{targ}})$ is
  simply $\mathcal{N}(m_Z^{(t)}(\mathbf{x}_{\mathrm{targ}}),
  (\sigma_Z^{(t)}(\mathbf{x}_{\mathrm{targ}}))^2)$. Consequently, the full two-term sum is
  identically equal to the current step-$t$ improvement variance
  $\psi_{\mathrm{VI}}(m_Z^{(t)}(\mathbf{x}_{\mathrm{targ}}),
  \sigma_Z^{(t)}(\mathbf{x}_{\mathrm{targ}}))$, independent of $(\tilde{\mathbf{x}},
  \tilde{\mathbf{u}})$. The sample-dependent Stepwise Uncertainty Reduction (SUR) criterion that
  measures the expected post-observation variance of Eq. `\eqref{eq:S1}` is the first term
  $\mathbb{E}[\psi_{\mathrm{VI}}(m_Z^{(t+1)}, \sigma_Z^{(t+1)})]$ (or, under Kriging Believer
  imputation, $\psi_{\mathrm{VI}}(m_Z^{(t)}, \sigma_Z^{(t+1)})$).
- **Lean witnesses**: `Papers.arxiv_2204_00527.appendixD_two_term_sum_eq_step_t_variance` and
  `Papers.arxiv_2204_00527.oneStepImprovementVarSUR_strict_reduction_witness` in
  `Papers/arxiv_2204_00527/RobustAcquisition.lean` prove both the exact $(\tilde{\mathbf{x}},
  \tilde{\mathbf{u}})$-invariance of the two-term sum and the strict inequality
  `oneStepImprovementVarSUR < improvementVariance` whenever `0 < oneStepObjPredVar`
  (`oneStepImprovementVarSUR_lt_step_t_variance`).
- **Formalization**: Both `Papers.arxiv_2204_00527.oneStepImprovementVarSUR` (expected conditional
  improvement variance $\mathbb{E}[\psi_{\mathrm{VI}}(m_Z^{(t+1)}, \sigma_Z^{(t+1)})]$, with unified
  proxy `samplingProxySUR`) and `Papers.arxiv_2204_00527.oneStepImprovementVarKB` (Kriging Believer
  variant, with unified proxy `samplingProxyKB`), together with the full Law of Total Variance
  identity `appendixD_two_term_sum_eq_step_t_variance`, are formalized.

---

### Algorithmic Modeling Notes (Section 6.1 & Appendix E, Algorithms 1–5)

- **EFI feasibility probability (`\eqref{eq:EFI3}` & Appendix C, lines 1260–1267)**:
  `commonUTemplateStep` and `constraintSelTemplateStep` (`refStep`, `smcsStep`, `mmcuStep`,
  `mmcsStep`, and their `k`-step runs `refRun`, `smcsRun`, `mmcuRun`, `mmcsRun`) compute the
  feasibility probability factor in EFI via
  `Papers.arxiv_2204_00527.posteriorTrajectoryFeasibleProb α mG kG Dg yg uSample`, the exact joint
  multi-output Gaussian posterior probability
  $\mathbb{P}\!\left(1 - \alpha - \frac{1}{M}\sum_{j=1}^M \mathbf{1}_{\mathbf{G}^{(t)}(\mathbf{x},
  \mathbf{u}_j) \le \mathbf{0}} \le 0\right)$ on an uncertainty sample grid `uSample : Fin M → U`.
  This is the exact $N \to \infty$ expectation of the Appendix C double-loop Monte Carlo estimator
  `mcTrajectoryFeasibleProb` (`integral_mcTrajectoryFeasibleProb_eq_posteriorTrajectoryFeasibleProb`),
  preserves monotonicity and threshold dependence in the risk tolerance $\alpha$
  (`posteriorTrajectoryFeasibleProb_mono_alpha`), collapses at $M = 1$ ($0 \le \alpha < 1$) to
  `mvnLowerOrthantCDF` (`posteriorTrajectoryFeasibleProb_fin_one`), and reduces under zero posterior
  constraint covariance to the exact $\{0, 1\}$ chance-feasibility indicator
  (`posteriorTrajectoryFeasibleProb_of_zero_cov`,
  `commonUTemplateStep_selects_chance_feasible_zero_cov`,
  `constraintSelTemplateStep_selects_chance_feasible_zero_cov`), rejecting chance-infeasible
  candidates even when they have arbitrarily large objective `EI`.
- **Fixed GP hyperparameters across iterations**: The algorithmic transitions hold the GP prior
  means and covariance kernels (`mF`, `kF`, `mG`, `kG`) fixed across iterations rather than
  re-estimating kernel hyperparameters by numerical MLE (`DiceKriging`/`kergp` and COBYLA restarts
  in Section 6.2).
- **Tie-breaking in finite candidate optimization**: Candidate maximizers and minimizers over finite
  nonempty candidate sets `candX` and `candU` (`argmaxFinset`, `argminFinset`) select an exact
  extremizer using `Classical.choose`.
