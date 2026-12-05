# Weak Collocation Regression Method (`arXiv:2209.02628`)

## Source & Attribution

- **Title**: *Weak Collocation Regression method: fast reveal hidden stochastic dynamics from high-dimensional aggregate data*
- **Author(s)**: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu, Pipi Hu
- **Copyright**: Copyright © 2022 Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu, Pipi Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02628 (`arXiv:2209.02628`); DOI: https://doi.org/10.1016/j.jcp.2024.112799; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled mathematical definitions, lemmas, examples, algorithms,
complexity bounds, and error analysis in `main.tex`
(`arXiv:2209.02628`). Every declaration lives in `namespace Papers.arxiv_2209_02628` and is
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
external axiomatizations (`megatheorem`s).

All numerical simulation sections (Section 3, `main.tex:554–1035`, and Appendix C numerical table,
`main.tex:1308–1342`) and the prose conclusion (Section 4, `main.tex:1036–1045`) are empirical
reporting with no additional mathematical theorem obligations beyond the diffusion symmetrization
step formalized from Appendix C (`main.tex:1329`).

Four mathematical discrepancies in the compiled source are documented with compiling counterexamples
and sharp repairs in [Formalization Notes](#formalization-notes):
1. **Theorem 1 (`thm:w`, `main.tex:490–493, 1246–1263`)**: Under Assumption 1 alone, the literal
   untruncated expectation $\mathbb{E}[\|\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star\|_\infty]$
   can be $+\infty$ for every $N \ge 1$ and $\Delta t > 0$ because the random empirical matrix
   $\mathbf{A}$ is not uniformly bounded in pseudoinverse norm
   (`Papers.arxiv_2209_02628.theorem_w_literal_counterexample`,
   `Papers.arxiv_2209_02628.theorem_w_no_finite_bound`). We prove two sharp repairs:
   - under Assumption 1 alone, high-probability concentration of the well-conditioned event
     $E_{\text{good}} = \{\mathbf{A} \text{ full column rank} \land \|\mathbf{A}^\dagger\|_\infty \le 2C_2\}$,
     the truncated expectation bound on $E_{\text{good}}$, and the resulting convergence-in-probability
     bound (`Papers.arxiv_2209_02628.theorem_w_good_event_and_prob`,
     `Papers.arxiv_2209_02628.theorem_w_good_event_and_prob_of_assumption1`);
   - under Assumption 1 plus an almost-sure uniform pseudoinverse bound on $\mathbf{A}^\dagger$, the
     full expectation bound (`Papers.arxiv_2209_02628.theorem_w_of_ae_pseudoinv_bound`,
     `Papers.arxiv_2209_02628.theorem_w_of_ae_pseudoinv_bound_of_assumption1`).
2. **Optimal step-size remark (`main.tex:1267`)**: The stated choice $\Delta t = N^{-1/(2(\alpha-1))}$
   does not achieve $\mathcal{O}(1/\sqrt{N})$ error (`Papers.arxiv_2209_02628.optimal_dt_paper_claim_false`).
   The exact minimizer of $\Delta t \mapsto (\sqrt{N}\Delta t)^{-1} + \Delta t^\alpha$ is
   $\Delta t^\star = (\alpha \sqrt{N})^{-1/(\alpha+1)}$, yielding minimum
   $(1+\alpha)\alpha^{-\alpha/(\alpha+1)} N^{-\alpha/(2(\alpha+1))}$
   (`Papers.arxiv_2209_02628.optimal_dt_minimizer`).
3. **Gaussian diagonal second partial derivative (`eq.gauss2`, `main.tex:1280`)**: The diagonal entry
   omits one power of $\gamma_i^2$ in the denominator (`Papers.arxiv_2209_02628.eq_gauss2_diag_counterexample`);
   the corrected formula is $\phi(\mathbf{x},\boldsymbol{\rho},\boldsymbol{\gamma})
   \left(\left(\frac{x_i-\rho_i}{\gamma_i^2}\right)^2 - \frac{1}{\gamma_i^2}\right)$
   (`Papers.arxiv_2209_02628.coordPartial_coordPartial_gaussianKernel_eq`).
4. **STRidge thresholding pseudocode (`alg:STRidge`, `main.tex:1356, 1359, 1361`)**: Line `1356`
   prints signed thresholding $S^+ = \{x > \eta\}$ instead of magnitude thresholding $|x_j| > \eta$
   (`main.tex:486`), which zeros out negative nonzero coefficients
   (`Papers.arxiv_2209_02628.stridge_literal_signed_threshold_counterexample`), and lines
   `1359, 1361` write $\bm{b}[:, S^+]$ for the column vector $\bm{b}$.

## Refuted Key Results

- `thm:w` (`main.tex:490, 1246`, `arXiv:2209.02628`): literal
  untruncated expectation bound refuted under Assumption 1 alone in
  `Papers.arxiv_2209_02628.theorem_w_literal_counterexample` and
  `Papers.arxiv_2209_02628.theorem_w_no_finite_bound` (with non-vacuity witness
  `Papers.arxiv_2209_02628.brownian_wcr_assumptions_hold`).

Downstream results not formalized (depend on refuted `thm:w`): None (sharp repairs
`Papers.arxiv_2209_02628.theorem_w_good_event_and_prob`,
`Papers.arxiv_2209_02628.theorem_w_good_event_and_prob_of_assumption1`,
`Papers.arxiv_2209_02628.theorem_w_of_ae_pseudoinv_bound`, and
`Papers.arxiv_2209_02628.theorem_w_of_ae_pseudoinv_bound_of_assumption1` formalize both
high-probability convergence and the uniform-bound expectation statement).

## Module Map

- [`Papers/arxiv_2209_02628.lean`](Papers/arxiv_2209_02628/): Root umbrella re-exporting all modules.
- [`Defs.lean`](Papers/arxiv_2209_02628/Defs.lean): Multivariate Gaussian kernel `gaussianKernel`, diffusion matrix
  `diffusionOfSigma`, backward generator `generatorAction`, continuous and discrete weak-form
  residuals (`weakResidual`, `discreteWeakResidual`, `empiricalDiscreteResidual`), LMM operators
  (`lmmLeftOp`, `lmmRightOp`) on `LinearMultistep`, dictionary flattening `CoeffIdx`, WCR matrix
  assembly (`snapshotMatrix`, `lmmBlockMatrix`, `stackedMatrix`, `popStackedMatrix`, `stackedRhs`),
  and algebraic growth `HasAlgebraicGrowth` (`ProbabilityTheory.HasPolynomialGrowth`), using
  Mathlib `Pi`/`Matrix.Norms.Operator` infinity norms and canonical `Matrix.pinv`
  (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`).
- [`ItoWeakForm.lean`](Papers/arxiv_2209_02628/ItoWeakForm.lean): Predictable $L^2$ localization (`itoIntegrandLp`,
  `itoIocPred`, `coeFn_itoIntegrandLp`, `coeFn_itoIocPred`), weighted martingale vanishing,
  weighted Itô isometry, cross-Brownian orthogonality, and fourth-moment Brownian tail bounds.
- [`GaussianKernel.lean`](Papers/arxiv_2209_02628/GaussianKernel.lean): Multivariate Gaussian test kernel positivity, unit
  $L^1$ norm, Schwartz membership (`gaussianSchwartz`), explicit first and second partial
  derivatives (`coordPartial_gaussianKernel`, `coordPartial_coordPartial_gaussianKernel_ne`,
  `coordPartial_coordPartial_gaussianKernel_eq`), counterexample + repair for `eq.gauss2`
  (`eq_gauss2_diag_counterexample`, `eq_gauss2_diag_repair`), and `generatorAction_gaussianKernel`.
- [`FokkerPlanckIBP.lean`](Papers/arxiv_2209_02628/FokkerPlanckIBP.lean): Spatial Fokker-Planck operator `fokkerPlanckRHS`,
  identification with canonical `ProbabilityTheory.fokkerPlanckOperator` at covariance
  $B = 2 D^T = \boldsymbol{\sigma}\boldsymbol{\sigma}^T$, twice integration by parts
  (`integral_fokkerPlanckRHS_mul_eq`, `weakResidual_eq_zero_of_fokkerPlanck_pde`,
  `weakResidual_eq_zero_of_fokkerPlanck_pde_nonvacuity`), measure-theoretic expectation identity
  (`weak_form_expectation_eq`), and $C^2$ boundedness/uniform continuity (`c2_bounded_uc_of_*`).
- [`ItoTaylorBridge.lean`](Papers/arxiv_2209_02628/ItoTaylorBridge.lean): SDE drift/diffusion increment $L^2$ bounds and
  Riemann-sum convergence (`tendsto_generator_riemann_sum`).
- [`ItoTaylorRemainder.lean`](Papers/arxiv_2209_02628/ItoTaylorRemainder.lean): Second-order multivariate Taylor remainder
  `taylorRem2` and uniform-continuity tail vanishing (`tendsto_taylorRem2_zero`).
- [`FokkerPlanck.lean`](Papers/arxiv_2209_02628/FokkerPlanck.lean): Lemma 1 (`lemma.fp`) integral and differentiated Itô/Dynkin
  weak forms (`lemma_fp_ito_integral_eq`, `lemma_fp_ito_weak_form`), density weak form
  (`lemma_fp_density_weak_form`), and pointwise strong Fokker-Planck PDE (`lemma_fp_strong_pde`,
  `lemma_fp_strong_pde_fokkerPlanckOperator`).
- [`FokkerPlanckWitness.lean`](Papers/arxiv_2209_02628/FokkerPlanckWitness.lean): Joint non-vacuity witnesses for Lemma 1
  (`lemma_fp_ito_integral_eq_nonvacuity`, `lemma_fp_strong_pde_nonvacuity`) on canonical 1D
  Lévy-Ciesielski Brownian motion.
- [`LinearMultistepWCR.lean`](Papers/arxiv_2209_02628/LinearMultistepWCR.lean): Section 2.3 schemes (trapezoidal `am2`,
  `adamsMoulton{2,3,4}`, `bdf{1,2,3}`, 4th-order Milne `milneMethod`, variable-step trapezoidal
  `varStepTrapDefect` and BDF2 `varStepBDF2Defect`), Section 2.4 polynomial basis cardinality
  `card_polyMultiIndices` ($\binom{p+d}{p}$), exact WCR assembly identities and trapezoidal example,
  Appendix B complexity bound `wcr_complexity_linear_in_dim` ($\mathcal{O}(LNMd)$), Appendix C
  diffusion symmetrization and Cholesky factorization (`existsUnique_cholesky_sigma_of_posDef`,
  `exists_cholesky_sigma_of_posSemidef`), and OLS/Tikhonov minimizer characterizations on
  `Matrix.IsLeastSquaresSol` and `Matrix.tikhonovMatrix`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`).
- [`STRidge.lean`](Papers/arxiv_2209_02628/STRidge.lean): Appendix D STRidge active-set algorithm (`alg:STRidge`) with
  OLS refit (`stridge`, `stridge_terminates_le_card`, `stridge_termination_invariant`,
  `stridge_final_ols_optimal`, `stridge_exact_recovery`), Algorithm 1 (`wcrAlgorithmGeneral`,
  `wcrAlgorithm`, `wcr_stridge_exact_recovery`), mixed-sign joint non-vacuity witness
  (`wcr_stridge_exact_recovery_nonvacuity`), and counterexample to literal signed
  thresholding (`stridge_literal_signed_threshold_counterexample`).
- [`ErrorAnalysis.lean`](Papers/arxiv_2209_02628/ErrorAnalysis.lean): Appendix A Step 1 LMM error bound
  (`abs_lmm_truncation_error_le`, `abs_lmm_truncation_error_le_nonvacuity`), density-expectation
  regularity (`densityExpectation_regularity_of_timeDeriv_of_Icc`), Step 2 Schwartz-algebraic
  boundedness (`schwartz_mul_algebraicGrowth_bdd`) and Monte Carlo $L^1$ error bound
  (`integral_abs_empiricalAvg_sub_expectation_le`, `integral_abs_monteCarlo_error_le`), combined
  stacked residual bound (`integral_norm_residual_le`), and OLS residual identity
  (`ols_error_eq_pseudoinv_mulVec_residual`).
- [`MainTheorem.lean`](Papers/arxiv_2209_02628/MainTheorem.lean): Pointwise and uniform matrix pseudoinverse perturbation
  (`exists_pseudoinv_perturbation_bound`, `exists_uniform_pseudoinv_perturbation_bound`),
  end-to-end sharp repairs of Theorem 1 wired directly to Assumption 1
  (`theorem_w_of_ae_pseudoinv_bound`, `theorem_w_good_event_and_prob`,
  `theorem_w_of_ae_pseudoinv_bound_of_assumption1`,
  `theorem_w_good_event_and_prob_of_assumption1`), and optimal step-size analysis with strict
  uniqueness (`optimal_dt_paper_claim_false`, `optimal_dt_minimizer`).
- [`Counterexample.lean`](Papers/arxiv_2209_02628/Counterexample.lean): Concrete 1D Brownian motion non-vacuity witness
  verifying all five conditions of Assumption 1 simultaneously (`brownian_wcr_assumptions_hold`),
  together with `theorem_w_literal_counterexample` and `theorem_w_no_finite_bound` proving that the
  literal untruncated expectation in Theorem 1 is $+\infty$ for every $N \ge 1$ and $\Delta t > 0$.
- [`Nonvacuity.lean`](Papers/arxiv_2209_02628/Nonvacuity.lean): Joint non-vacuity witnesses for all sharp Theorem 1 repairs
  (`theorem_w_good_event_and_prob_of_assumption1_nonvacuity`,
  `theorem_w_good_event_and_prob_nonvacuity`, `theorem_w_of_ae_pseudoinv_bound_nonvacuity`,
  `theorem_w_of_ae_pseudoinv_bound_of_assumption1_nonvacuity`).

## Formalization Notes

Source: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu, and Pipi Hu,
*Weak Collocation Regression method: fast reveal hidden stochastic dynamics from high-dimensional
aggregate data*, `arXiv:2209.02628` (DOI: `10.1016/j.jcp.2024.112799`), compiled file
`main.tex`.

All counterexample and repair theorems below are formalized strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 1 (`thm:w`, `main.tex:490–493, 1246–1263`): Random Pseudoinverse Bound

### Source Claim
Under Assumption 1 (`assump1`, `main.tex:1125–1138`), where only the deterministic population
matrix $\overline{\mathbf{A}}$ is assumed to have full column rank and bounded pseudoinverse norm
$\|\overline{\mathbf{A}}^\dagger\|_\infty \le C_2$, Theorem 1 states that the ordinary
least-squares estimator $\hat{\boldsymbol{\zeta}} = \mathbf{A}^\dagger \mathbf{b}$ built from the
random empirical matrix $\mathbf{A}$ satisfies
$$\mathbb{E}\left[\|\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star\|_\infty\right]
\le C\left(\frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha\right)$$
for a constant $C$ independent of $N$ and $\Delta t$. In the proof (`main.tex:1152, 1262`),
$\|\mathbf{A}^\dagger\|_\infty \le 2 C_2$ is treated as a deterministic bound and pulled outside
the expectation.

### Counterexample
Assumption 1 does not prevent the random empirical matrix $\mathbf{A}$ from approaching the
singular hypersurface $\{\det(\mathbf{A}) = 0\}$ with positive probability density. On the
concrete 1D Brownian motion $dX_t = \sqrt{2}\,dW_t$ with $X_0 \sim \mathcal{N}(0, 1)$, constant
library $\Lambda = \{1\}$, backward Euler (`LinearMultistep.bdf1`, order $\alpha = 1$), $L = 2$
snapshots at $t_0 = 0, t_1 = \Delta t$, and $M = 2$ Schwartz Gaussian test functions centered at
$0$ and $3$:
- All five conditions of Assumption 1 hold simultaneously
  (`Papers.arxiv_2209_02628.brownian_wcr_assumptions_hold`).
- Yet for every sample size $N \ge 1$ and every time step $\Delta t > 0$, the Lebesgue expectation
  $\int^- \|\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star\|_\infty \, d\mathbb{P}$ equals
  $\top$ (`Papers.arxiv_2209_02628.theorem_w_literal_counterexample`), so no finite constant $C$
  can satisfy the stated inequality (`Papers.arxiv_2209_02628.theorem_w_no_finite_bound`).

### Sharp Repairs
1. **High-probability good-event truncation and convergence in probability under Assumption 1 alone**
   (`Papers.arxiv_2209_02628.theorem_w_good_event_and_prob`):
   On the well-conditioned event
   $E_{\text{good}} = \{\omega \mid \mathbf{A}(\omega) \text{ has full column rank} \land
   \|\mathbf{A}(\omega)^\dagger\|_\infty \le 2 C_2\}$, there exist constants $C_0, C' \ge 0$
   independent of $N$, $\Delta t$, and the uniform observation grid $\{t_l\}$ such that
   $$\mathbb{P}(E_{\text{good}}^c) \le \frac{C_0}{N}, \qquad
   \mathbb{E}\left[\mathbf{1}_{E_{\text{good}}}
   \|\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star\|_\infty\right]
   \le 2 C_2 C'\left(\frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha\right),$$
   and hence for every $\varepsilon > 0$,
   $$\mathbb{P}\left(\|\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star\|_\infty \ge \varepsilon\right)
   \le \frac{C_0}{N} + \frac{2 C_2 C'}{\varepsilon}\left(\frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha\right).$$
2. **Full expectation bound under an almost-sure uniform pseudoinverse bound**
   (`Papers.arxiv_2209_02628.theorem_w_of_ae_pseudoinv_bound`):
   Adding the almost-sure hypothesis that $\mathbf{A}(\omega)$ has full column rank and
   $\|\mathbf{A}(\omega)^\dagger\|_\infty \le C_2'$ almost surely (matching the step used at
   `main.tex:1262`) yields a constant $C \ge 0$ independent of $N$ and $\Delta t$ such that
   $$\mathbb{E}\left[\|\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star\|_\infty\right]
   \le C\left(\frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha\right).$$

---

### 2. Optimal Step-Size Remark (`main.tex:1267`)

### Source Claim
Following Theorem 1, `main.tex:1267` states that for fixed sample size $N$, choosing
$\Delta t = N^{-\frac{1}{2(\alpha-1)}}$ achieves error $\mathcal{O}(1/\sqrt{N})$.

### Counterexample
The exponent $\frac{1}{2(\alpha-1)}$ has the wrong sign in the denominator and yields a larger
error; moreover, no positive choice of $\Delta t$ can make
$\frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha$ scale as $\mathcal{O}(1/\sqrt{N})$ for any
$\alpha \ge 1$. At $\alpha = 2$, $\Delta t = N^{-1/(2(2-1))} = N^{-1/2}$ gives
$\frac{1}{\sqrt{N}\Delta t} + \Delta t^2 = 1 + N^{-1} \ge 1$ for all $N \ge 1$
(`Papers.arxiv_2209_02628.optimal_dt_paper_claim_false`).

### Sharp Repair
Balancing the two terms via weighted AM-GM shows that the unique minimizer of
$\Delta t \mapsto \frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha$ on $(0, \infty)$ is
$$\Delta t^\star = (\alpha \sqrt{N})^{-\frac{1}{\alpha+1}}
= \alpha^{-\frac{1}{\alpha+1}} N^{-\frac{1}{2(\alpha+1)}},$$
attaining the minimum value
$(1 + \alpha)\alpha^{-\frac{\alpha}{\alpha+1}} N^{-\frac{\alpha}{2(\alpha+1)}}$
(`Papers.arxiv_2209_02628.optimal_dt_minimizer`).

---

### 3. Gaussian Diagonal Second Partial Derivative (`eq.gauss2`, `main.tex:1280`)

### Source Claim
In Appendix B (`eq.gauss2`, `main.tex:1280`), the $i = j$ case of the second partial derivative
of the Gaussian kernel $\phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma})$ is printed as
$$\frac{\partial^2}{\partial x_i^2} \phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma})
= \phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma})
\left(\left(\frac{x_i - \rho_i}{\gamma_i}\right)^2 - \frac{1}{\gamma_i^2}\right).$$

### Counterexample
The printed expression agrees with the true derivative when $\gamma_i = 1$ (the paper's default
experimental choice), but differs whenever $\gamma_i \ne 1$ and $x_i \ne \rho_i$. At
$d = 1, \rho = 0, \gamma = 2, x = 1$, the printed formula evaluates to $0$ whereas the true
second derivative is $-\frac{3}{16}\phi(1, 0, 2) \ne 0$
(`Papers.arxiv_2209_02628.eq_gauss2_diag_counterexample`).

### Sharp Repair
Differentiating `eq.gauss1` ($\partial_{x_i} \phi = -\phi \cdot \frac{x_i - \rho_i}{\gamma_i^2}$)
yields
$$\frac{\partial^2}{\partial x_i^2} \phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma})
= \phi(\mathbf{x}, \boldsymbol{\rho}, \boldsymbol{\gamma})
\left(\left(\frac{x_i - \rho_i}{\gamma_i^2}\right)^2 - \frac{1}{\gamma_i^2}\right)$$
(`Papers.arxiv_2209_02628.coordPartial_coordPartial_gaussianKernel_eq`), while the off-diagonal
case $i \ne j$ in `main.tex:1281` holds verbatim
(`Papers.arxiv_2209_02628.coordPartial_coordPartial_gaussianKernel_ne`).

---

### 4. STRidge Hard-Thresholding (`alg:STRidge`, `main.tex:1356, 1359, 1361`)

### Source Claim
In Appendix D (`alg:STRidge`, `main.tex:1348–1362`), the active-set thresholding step at line `1356`
is printed as
$$S^+ = \{x > \eta\}, \qquad S^- = \{x \le \eta\},$$
and lines `1359, 1361` write the right-hand side vector as $\bm{b}[:, S^+]$.

### Counterexample
Signed thresholding $x_j > \eta$ discards every negative component, even when $|\zeta^\star_j| > \eta$.
On a full-column-rank 1D noiseless WCR system with negative drift and positive diffusion
$\boldsymbol{\zeta}^\star = (-1, 4)$, the literal signed procedure zeroes out the drift entry and
returns $(0, 4) \ne \boldsymbol{\zeta}^\star$
(`Papers.arxiv_2209_02628.stridge_literal_signed_threshold_counterexample`). Moreover,
$\bm{b} \in \mathbb{R}^m$ is a column vector rather than an $m \times n$ matrix, so $\bm{b}[:, S^+]$
restricts equations via full $\bm{b}$ against active columns $\mathbf{A}[:, S^+]$.

### Sharp Repair
Matching the prose description at `main.tex:486` and standard STRidge, thresholding by magnitude
$S^+ = \{j \in S \mid |x_j| > \eta\}$ (`Papers.arxiv_2209_02628.stridgeNextSupport`) and
regressing against $\bm{b}$ recovers mixed-sign sparse coefficients $\boldsymbol{\zeta}^\star$
exactly (`Papers.arxiv_2209_02628.stridge_exact_recovery`,
`Papers.arxiv_2209_02628.wcr_stridge_exact_recovery_nonvacuity`).
