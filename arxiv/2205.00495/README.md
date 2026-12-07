# Finite Free Point Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adam W. Marcus, *Finite Free Point Processes* (`arXiv:2205.00495v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, differential-operator
identities, and root-evolution ODE reductions across Sections 1–5 of `arXiv:2205.00495v1`, together
with the $(k, n_1, n_2) = (4, 5, 10)$ matrix experiment of Section 6.1 and the theoretical
divergence of the evolved expected GSVD polynomials for all $\theta > 0$ in Section 6.2:

- **Section 1 (Introduction, Preliminaries, and Classical RMT Background)**: signed permutation
  matrices $\mathcal{SPM}_n$, $\mathcal{SPM}$-conjugation and $\mathcal{SPM}$-bi-invariance, the
  standing symmetric unit-variance random matrix ensemble with concrete Rademacher probability-space
  realizations, classical $\beta$-Hermite, $\beta$-Laguerre, and $\beta$-Jacobi drift vector fields,
  and the nodal logarithmic second-derivative identity (Eq. (6)).
- **Section 2 (Eigenvalues / Hermite Process)**: deterministic and probabilistic additive/subtractive
  Hermitian polynomial convolution (Theorem 2.1), Hermite noise expected characteristic polynomial
  (Lemma 2.2), perturbed Hermitian evolution (Eq. (5)), heat PDE, and matching root velocity to the
  $\beta = 4$ Dyson Brownian motion drift (Eq. (1)).
- **Section 3 (Singular Values / Laguerre Process)**: rectangular characteristic polynomials for
  general $(m, n)$, formal $\partial_x \partial_y$ power-series differential operators, deterministic
  and probabilistic rectangular convolution (Theorem 3.1, Eq. (7)), Laguerre noise and perturbation
  formulas (Lemma 3.2, Eq. (8)), bivariate Laguerre PDE and root velocity ODE (Eq. (9)), and
  matching root velocity to the $\beta = 1$ Wishart SDE drift (Eq. (2)).
- **Section 4 (Generalized Singular Values and Multivariate Convolutions)**: Van Loan and
  Paige–Saunders full-column-rank GSVDs, SVD recovery when $M_2 = I_k$, squared GSV matrix $W$
  (Eqs. (10)–(12)), trivariate generalized characteristic polynomial $p_{A,B}(x,y,z)$ (Eq. (13)),
  reversal operators $U^y_{n_1}, U^z_{n_2}$ (Eq. (17)), Cauchy–Binet stacked-minor expansion of
  $q_{A,B}$, multivariate $\mathcal{SPM}$ convolution (Theorem 4.1) with an independence-sharpness
  counterexample, multivariate polynomial central limit theorem (Lemma 4.2, Eq. (15)),
  quadratic-in-entries universality and perturbation formula (Corollary 4.3, Eq. (16)), reversal
  conjugation (Lemma 4.4) for $Q^\theta_{n_1,n_2}$ (Eq. (18)), and classical Laguerre and Jacobi
  decompositions (Section 4.3).
- **Section 5 (Brownian Motion PDEs and Matrix Jacobi Process)**: generator of $Q^\theta_{n_1,n_2}$
  at $\theta = 0$ (Lemma 5.1), homogeneous second-partial identity (Lemma 5.2), curve PDE
  (Eq. (19)), Jacobi substitution $h(x, u) = p(x, u - 1, u)$ and finite free Jacobi root ODE
  (Eq. (20)), equivalence between $W$ and the SVD upper-left corner matrix, isometric nodal
  derivative formula (Lemma 5.3), and reduction of Eq. (20) to the classical $\beta = 1$ Jacobi SDE
  drift (Eq. (3)).
- **Section 6 (Simulation Experiment)**: exact construction of the $(4, 5, 10)$ experimental
  matrices $A$ and $B$ with $\mathrm{Tr}(A^{\mathsf{T}} A) = \mathrm{Tr}(B^{\mathsf{T}} B) = 1$,
  proof that $A$ and $B$ share identical initial generalized singular values, and proof that for
  every $\theta > 0$ their evolved expected GSVD polynomials $\tilde{p}_A(0, w - 1, w, \theta)$ and
  $\tilde{p}_B(0, w - 1, w, \theta)$ are not scalar multiples of each other. The empirical
  500-trial Monte Carlo plots and histograms in Figures 6.1–6.3 of Section 6.2 are numerical
  illustrations and are not formalized as theorems.

Several minor typographical discrepancies and hypothesis clarifications in `arXiv:2205.00495v1` are
recorded alongside machine-checked witnesses and repaired statements in
[Formalization Notes](#formalization-notes).

## Formalization Notes

### Formula, Hypothesis, and Notation Notes (`arXiv:2205.00495v1`)

This section records minor typographical, numerical, and hypothesis-clarification notes encountered
while formalizing `arXiv:2205.00495v1`, together with the corresponding Lean 4 witnesses and
repaired theorems under standard Lean axioms.

### 1. Section 2, Displayed Equation (5)

- **Printed formula**:
  $$\mathbb{E}[\det(x I - (B + X_{n,n}) - (B + X_{n,n})^{\mathsf{T}})] = e^{-\theta \partial^2}\{p_{B + B^{\mathsf{T}}}(x)\}.$$
- **Note**: The variance scale factor $\sqrt{\theta}$ before $X_{n,n}$ on the left-hand side (used
  immediately above in Lemma 2.2) is omitted in the display. Without $\sqrt{\theta}$, the left-hand
  side is independent of $\theta$; at $n = 2$, $B = 0$, and $\theta = 0$ on `rademacherMeasure 2 2`,
  the unscaled expectation equals $x^2 - 2$ whereas the right-hand side equals $x^2$.
- **Lean declarations**:
  - Counterexample to unscaled display:
    `Papers.arxiv_2205_00495.counterexample_eq_hermite_without_sqrt_theta`
  - Repaired theorem (with $B + \sqrt{\theta} X_{n,n}$ for $\theta \ge 0$):
    `Papers.arxiv_2205_00495.expect_det_hermite_perturbation`

### 2. Section 3, Displayed Equation (8)

- **Printed formula**:
  $$y^{n-m} \mathbb{E}[\det(xyI - (B + X_{m,n})(B + X_{m,n})^{\mathsf{T}})] = e^{-\theta \partial^2}\{y^{n-m} p_{B B^{\mathsf{T}}}(xy)\}.$$
- **Note**: The display omits $\sqrt{\theta}$ before $X_{m,n}$ on the left-hand side (cf. Lemma 3.2)
  and writes the univariate operator $e^{-\theta \partial^2}$ instead of the bivariate operator
  $e^{-\theta \partial_x \partial_y}$ on the right-hand side. At $m = n = 1$ and $B = 0$ on
  `rademacherMeasure 1 1`, the unscaled left-hand side equals $xy - 1 \neq xy$ at $\theta = 0$, and
  lifting univariate $e^{-\partial^2}\{p_{B B^{\mathsf{T}}}\}$ at $\theta = 1$ yields $xy \neq xy - 1$.
- **Lean declarations**:
  - Counterexample to printed display:
    `Papers.arxiv_2205_00495.counterexample_eq_laguerre_printed`
  - Repaired theorems (with $B + \sqrt{\theta} X_{m,n}$ and $e^{-\theta \partial_x \partial_y}$):
    `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_perturbation`,
    `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_perturbation_of_le`

### 3. Section 4.1, SVD Recovery Display and Unshifted Van Loan GSVD Dimension Condition

- **Printed formula**: When $M_2 = I_k$ in $M_1 = U_1 C H$ and $M_2 = U_2 S H$,
  $$M_1 = U_1 C S^{-1} U_2.$$
- **Note**: Since $U_2 S H = I_k$ with orthogonal $U_2$, one has $H = S^{-1} U_2^{\mathsf{T}}$ and
  hence $M_1 = U_1 C S^{-1} U_2^{\mathsf{T}}$ rather than $U_1 C S^{-1} U_2$ whenever $U_2$ is a
  non-symmetric orthogonal matrix. In addition, the unshifted pseudo-diagonal Van Loan GSVD
  (`IsVanLoanGSVD`) requires $n_1, n_2 \ge k$ in general: for $(n_1, n_2, k) = (1, 1, 2)$ (where
  $n_1 + n_2 = k$ but $n_1, n_2 < k$), an unshifted pseudo-diagonal GSVD need not exist, whereas
  the Paige–Saunders full-column-rank GSVD covers all $n_1 + n_2 \ge k$.
- **Lean declarations**:
  - Counterexample without transpose ($2 \times 2$ rotation $U_2$):
    `Papers.arxiv_2205_00495.counterexample_vanLoanGSVD_svd_recovery_without_transpose`
  - Repaired SVD recovery theorem:
    `Papers.arxiv_2205_00495.vanLoanGSVD_svd_recovery`
  - Sharpness witness for unshifted Van Loan GSVD at $(n_1, n_2, k) = (1, 1, 2)$:
    `Papers.arxiv_2205_00495.not_exists_isVanLoanGSVD_fin_one_fin_one_fin_two`
  - General full-column-rank GSVD existence:
    `Papers.arxiv_2205_00495.exists_paigeSaundersFullColRankGSVD`

### 4. Section 4.2, Theorem 4.1 Independence Hypotheses

- **Printed statement**: Theorem 4.1 states that $A, C \in \mathcal{M}_{n_1, k}$ and
  $B, D \in \mathcal{M}_{n_2, k}$ are random matrices with $C$ and $D$ $\mathcal{SPM}$-bi-invariant,
  leaving implicit the independence of $(A, B)$ from $(C, D)$ and the joint
  $\mathcal{SPM}$-bi-invariance (or independence) of $C$ and $D$.
- **Note**: Without independence between $C$ and $D$, the convolution identity can fail: on
  `rademacherMeasure 1 2` with $C = D$, both $C$ and $D$ are individually
  $\mathcal{SPM}$-bi-invariant, yet the left- and right-hand sides of Theorem 4.1 disagree. Making
  `IndepFun (A, B) (C, D)` and either `IsJointSPMBiInvariant μ C D` or `IndepFun C D μ` explicit
  aligns with the independent-matrix setting of Section 4.2.
- **Lean declarations**:
  - Independence-sharpness witness:
    `Papers.arxiv_2205_00495.sharpness_thm_lg_without_indep`
  - Formalized Theorem 4.1:
    `Papers.arxiv_2205_00495.expect_transGenCharPoly_add_of_isJointSPMBiInvariant`,
    `Papers.arxiv_2205_00495.expect_transGenCharPoly_add_of_isSPMBiInvariant`

### 5. Section 4.3, GSVD–Jacobi Display

- **Printed formula**:
  $$\mathbb{E}[\det((z - 1) X_1^{\mathsf{T}} X_1 + z X_2^{\mathsf{T}} X_2)] = (1 + (z - 1)\partial_x)^{n_1}(1 + z\partial_x)^{n_2}\{x^k\} = P_k^{(n_2 - k, n_1 - k)}(2x - 1).$$
- **Note**: Specializing $\mathbb{E}[p_{X_1, X_2}(x, y, z)]$ at $(x, y, z) = (0, z - 1, z)$
  evaluates the intermediate differential expression at $x = 0$, expresses the resulting polynomial
  in the variable $2z - 1$ rather than $2x - 1$, and carries a leading factor $k!$ (analogous to
  $(-1)^k k!$ in the preceding SVD–Laguerre display). At $n_1 = n_2 = k = 2$ and $z = 1$ on
  `rademacherPairMeasure 2 2 2`, the expected determinant equals $2! = 2$ whereas
  $P_2^{(0, 0)}(1) = 1$.
- **Lean declarations**:
  - Counterexample without prefactor $k!$:
    `Papers.arxiv_2205_00495.counterexample_gsvd_jacobi_without_factorial`
  - Repaired theorems:
    `Papers.arxiv_2205_00495.expect_gsvdCharPoly_unit_noise_eq_jacobiPoly`,
    `Papers.arxiv_2205_00495.integral_det_gsvd_unit_noise_eq_jacobiPoly`

### 6. Section 6.1, Experimental Matrix Parameter and Initial Squared GSVs

- **Printed text**: Section 6.1 defines $D_1 = \mathrm{diag}(2, 2, 5, 5)$ and
  $D_2 = \mathrm{diag}(10, 10, 10, 10)$, and lists the shared initial squared generalized singular
  values of $A$ and $B$ as $(4/13, 4/13, 25/34, 25/34)$ (and writes the update rule
  $B^i \leftarrow A^{i-1} + Z_i$ for $B^i \leftarrow B^{i-1} + Z_i$).
- **Note**: For $D_2 = 10 I_4$, the initial squared generalized singular values of both $A$ and $B$
  are $2^2 / (2^2 + 10^2) = 1/26$ and $5^2 / (5^2 + 10^2) = 1/5$, i.e.
  $(1/26, 1/26, 1/5, 1/5)$; the tuple $(4/13, 4/13, 25/34, 25/34)$ corresponds to $D_2 = 3 I_4$
  ($2^2 / (2^2 + 3^2) = 4/13$ and $5^2 / (5^2 + 3^2) = 25/34$). Both parameterizations share the
  defining property that $A$ and $B$ have unit Frobenius norm and identical initial GSVs.
- **Lean declarations**:
  - Discrepancy witness for $D_2 = 10 I_4$:
    `Papers.arxiv_2205_00495.counterexample_sim_initial_gsv_printed`
  - Parametric and specialized GSVD characteristic polynomial identities:
    `Papers.arxiv_2205_00495.detSubCharPoly_gsvdMatrix_simAParam`,
    `Papers.arxiv_2205_00495.detSubCharPoly_gsvdMatrix_simBParam`,
    `Papers.arxiv_2205_00495.detSubCharPoly_gsvdMatrix_simA_eq_simB`,
    `Papers.arxiv_2205_00495.detSubCharPoly_gsvdMatrix_sim_three`

## Source & Attribution

- **Title**: Finite Free Point Processes
- **Author(s)**: Adam W. Marcus
- **Copyright**: Copyright © 2022 Adam W. Marcus (retained under the license below)
- **Source**: https://arxiv.org/abs/2205.00495 (`arXiv:2205.00495v1`, `math.PR`, 2022-05-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is"
  and "as-available" without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 formalization in `Papers/arxiv_2205_00495.lean`
  and `Papers/arxiv_2205_00495/*.lean` and the accompanying documentation (`README.md`)
  are an AI-generated adaptation of `arXiv:2205.00495v1` translating its mathematical definitions,
  statements, and proofs into Lean 4. No endorsement by or affiliation with the original author is
  implied.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2205_00495.Preliminaries` | §1.1–§1.3 | $\mathcal{SPM}_n$, invariance predicates, `IsSymmetricUnitVarMatrix`, Rademacher ensembles, `expectPoly`/`expectMvPoly`, classical SDE drifts, Eq. (6) |
| `Papers.arxiv_2205_00495.HermiteConvolution` | §2 | Formal derivative power series, Hermite polynomial identity, deterministic and probabilistic Hermitian free convolution (Theorem 2.1) |
| `Papers.arxiv_2205_00495.HermiteProcess` | §2 | Hermite noise expectation (Lemma 2.2), Eq. (5) + counterexample, `hermiteEvolve` PDE, Dyson drift comparison |
| `Papers.arxiv_2205_00495.LaguerreProcess` | §3 | `rectCharPoly`, $\partial_x \partial_y$ power-series operators, deterministic and probabilistic rectangular convolution (Theorem 3.1) |
| `Papers.arxiv_2205_00495.LaguerreEvolution` | §3 | Laguerre noise expectation (Lemma 3.2), Eq. (8) + counterexample, `laguerreEvolve` PDE, Eq. (9), Wishart drift comparison |
| `Papers.arxiv_2205_00495.GeneralizedCharPoly` | §4.2 | `genCharPoly` (Eq. (13)), reversal operators (Eq. (17)), `transGenCharPoly`, Cauchy–Binet stacked-minor expansion, `qThetaOper` (Eq. (18)) |
| `Papers.arxiv_2205_00495.SPMAveraging` | §4.2 | Deterministic averaging of squared stacked minors over $\mathcal{SPM}_{n_1} \times \mathcal{SPM}_{n_2} \times \mathcal{SPM}_k$ |
| `Papers.arxiv_2205_00495.BivariateDiffOperators` | §4.2 | Bivariate power-series operators $F(\partial_x \partial_y, \partial_x \partial_z)$ and exponential semigroup `expBivarSeries` |
| `Papers.arxiv_2205_00495.MultivariateConvolution` | §4.2 | Multivariate convolution (Theorem 4.1) and independence-sharpness counterexample |
| `Papers.arxiv_2205_00495.MultivariateCLT` | §4.2 | Multivariate polynomial central limit theorem (Lemma 4.2, Eq. (15)) |
| `Papers.arxiv_2205_00495.GaussianPerturbation` | §4.2 | Quadratic universality (Corollary 4.3), Eq. (16), reversal conjugation (Lemma 4.4), master evolution of $p_{A,B}$ |
| `Papers.arxiv_2205_00495.ClassicalDecompositions` | §4.3 | SVD–Laguerre and GSVD–Jacobi decompositions + prefactor counterexample |
| `Papers.arxiv_2205_00495.VanLoanGSVD` | §4.1 | Van Loan and Paige–Saunders GSVDs, SVD recovery + counterexample, `gsvdMatrix` (Eqs. (10)–(12)) |
| `Papers.arxiv_2205_00495.JacobiProcess` | §5.1–§5.2 | Brownian motion PDE (Eq. (19)), Jacobi root ODE (Eq. (20)), SVD corner equivalence, classical Jacobi drift reduction (Eq. (3)) |
| `Papers.arxiv_2205_00495.SimulationExperiment` | §6.1–§6.2 | $(4, 5, 10)$ matrices $A$ and $B$, unit Frobenius traces, shared initial GSVs, and divergence of `evolvedGSVDPoly` for all $\theta > 0$ |

## Source-to-Lean Correspondence

| Paper Item (`arXiv:2205.00495v1`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| §1.1 Conventions, $\mathcal{SPM}_n$, `IsSymmetricUnitVarMatrix` | `Papers.arxiv_2205_00495.spmSet`, `Papers.arxiv_2205_00495.mem_spmSet_iff`, `Papers.arxiv_2205_00495.IsSymmetricUnitVarMatrix`, `Papers.arxiv_2205_00495.isSymmetricUnitVarMatrix_rademacher` | Includes countable-sequence Rademacher realizations |
| §1.2 Eqs. (1), (2), (3) | `Papers.arxiv_2205_00495.hermiteDrift`, `Papers.arxiv_2205_00495.laguerreDrift`, `Papers.arxiv_2205_00495.jacobiDrift`, `Papers.arxiv_2205_00495.jacobiCornerMatrix` | Classical RMT drift vector fields and Jacobi corner matrix |
| §2 Eq. (6) | `Papers.arxiv_2205_00495.eval_second_derivative_div_derivative_nodalPoly` | Nodal logarithmic second-derivative identity |
| §2 Theorem 2.1 | `Papers.arxiv_2205_00495.avg_spmConj_detAddCharPoly`, `Papers.arxiv_2205_00495.expect_detAddCharPoly_add_of_isSPMConjInvariant`, `Papers.arxiv_2205_00495.expect_detSubCharPoly_add_of_isSPMConjInvariant` | Both deterministic $\mathcal{SPM}$ average and probabilistic forms |
| §2 Lemma 2.2 | `Papers.arxiv_2205_00495.expect_detSubCharPoly_smul_add_transpose`, `Papers.arxiv_2205_00495.expect_det_hermite_noise` | Proved unconditionally for all $n \in \mathbb{N}$ |
| §2 Eq. (5) & Hermite root ODE | `Papers.arxiv_2205_00495.expect_det_hermite_perturbation`, `Papers.arxiv_2205_00495.hermite_root_deriv_at_zero_eq_div`, `Papers.arxiv_2205_00495.hermite_nodal_root_deriv_at_zero` | Missing $\sqrt{\theta}$ in print noted in [Formalization Notes](#formalization-notes) |
| §3 Theorem 3.1 & Eq. (7) | `Papers.arxiv_2205_00495.avg_spm_rectCharPoly`, `Papers.arxiv_2205_00495.expect_rectCharPoly_add_of_isSPMBiInvariant`, `Papers.arxiv_2205_00495.expect_detSubCharPoly_add_of_isSPMBiInvariant` | Valid for arbitrary $(m, n)$ as well as $m \le n$ |
| §3 Lemma 3.2 | `Papers.arxiv_2205_00495.expect_rectCharPolyScaled_laguerre_noise`, `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_noise`, `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_noise_of_le` | Proved unconditionally for all $m, n \in \mathbb{N}$ |
| §3 Eqs. (8)–(9) & Wishart ODE | `Papers.arxiv_2205_00495.expect_rectCharPoly_laguerre_perturbation`, `Papers.arxiv_2205_00495.laguerre_root_deriv_at_zero_eq_div`, `Papers.arxiv_2205_00495.laguerre_nodal_root_deriv_at_zero` | Typographical omissions in Eq. (8) noted in [Formalization Notes](#formalization-notes) |
| §4.1 GSVD & Eqs. (10)–(12) | `Papers.arxiv_2205_00495.exists_isVanLoanGSVD`, `Papers.arxiv_2205_00495.exists_paigeSaundersFullColRankGSVD`, `Papers.arxiv_2205_00495.vanLoanGSVD_svd_recovery`, `Papers.arxiv_2205_00495.eval_detSubCharPoly_gsvdMatrix`, `Papers.arxiv_2205_00495.det_smul_gram_add_sub_eq_eval_genCharPoly` | Missing transpose on $U_2$ and $(1, 1, 2)$ unshifted GSVD sharpness noted in [Formalization Notes](#formalization-notes) |
| §4.2 Theorem 4.1 | `Papers.arxiv_2205_00495.avg_spm_transGenCharPoly`, `Papers.arxiv_2205_00495.expect_transGenCharPoly_add_of_isJointSPMBiInvariant`, `Papers.arxiv_2205_00495.expect_transGenCharPoly_add_of_isSPMBiInvariant` | Includes `sharpness_thm_lg_without_indep` |
| §4.2 Lemma 4.2 & Eq. (15) | `Papers.arxiv_2205_00495.tendsto_expect_transGenCharPoly_clt`, `Papers.arxiv_2205_00495.tendsto_eval_expect_transGenCharPoly_clt`, `Papers.arxiv_2205_00495.tendsto_expect_transGenCharPoly_clt_iid` | Coefficientwise and pointwise evaluation forms |
| §4.2 Corollary 4.3 & Eq. (16) | `Papers.arxiv_2205_00495.expect_transGenCharPoly_smul_of_indep_entries`, `Papers.arxiv_2205_00495.expect_transGenCharPoly_smul_noise`, `Papers.arxiv_2205_00495.expect_transGenCharPoly_perturbation` | Proved under general mean-$0$ unit-second-moment independent entries |
| §4.2 Lemma 4.4 & master evolution | `Papers.arxiv_2205_00495.uOperY_uOperZ_expBivarSeries_eq_qThetaOper`, `Papers.arxiv_2205_00495.expect_genCharPoly_perturbation` | Connects $q_{A,B}$ heat flow to $Q^\theta_{n_1,n_2}\{p_{A,B}\}$ |
| §4.3 Classical decompositions | `Papers.arxiv_2205_00495.one_sub_derivative_pow_X_pow_eq_genLaguerre`, `Papers.arxiv_2205_00495.expect_svdCharPoly_unit_noise_eq_genLaguerre`, `Papers.arxiv_2205_00495.expect_gsvdCharPoly_unit_noise_eq_jacobiPoly` | Missing $k!$, $|_{x=0}$, and $2z-1$ noted in [Formalization Notes](#formalization-notes) |
| §5 Lemmas 5.1–5.2 & Eq. (19) | `Papers.arxiv_2205_00495.hasDerivAt_eval_qThetaOper_zero`, `Papers.arxiv_2205_00495.homogeneous_pderiv_quad_identity`, `Papers.arxiv_2205_00495.qThetaOper_homogeneous_curve_pde_at_zero` | Infinitesimal generator and homogeneous curve PDE |
| §5.1 Eq. (20) | `Papers.arxiv_2205_00495.jacobi_root_ode_at_zero`, `Papers.arxiv_2205_00495.jacobi_genCharPoly_root_ode_at_zero` | Finite free Jacobi root ODE along $\tilde{x}(\theta) = 0$ |
| §5.2 Lemma 5.3 & Jacobi SDE drift reduction | `Papers.arxiv_2205_00495.gsvdMatrix_eq_conj_upperLeftCorner_of_isFullSVD`, `Papers.arxiv_2205_00495.isometric_jacobiSubstPoly_nodal_deriv`, `Papers.arxiv_2205_00495.isometric_jacobi_root_deriv_eq_jacobiDrift` | Includes $2 \times 2$ non-vacuity witness `exists_isometric_stackRows_distinct_roots` |
| §6.1–§6.2 Simulation matrices & polynomial divergence | `Papers.arxiv_2205_00495.trace_transpose_mul_self_simA`, `Papers.arxiv_2205_00495.detSubCharPoly_gsvdMatrix_simA_eq_simB`, `Papers.arxiv_2205_00495.detSubCharPoly_gsvdMatrix_sim_three`, `Papers.arxiv_2205_00495.evolvedGSVDPoly_simA_not_smul_simB` | Initial GSV parameter note documented in [Formalization Notes](#formalization-notes) |
