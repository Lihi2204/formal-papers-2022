# Outage Performance and Optimal Design of MIMO-NOMA Enhanced Small Cell Networks With Imperfect Channel-State Information

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, Shaodan Ma, and Xinrong Ye,
*Outage Performance and Optimal Design of MIMO-NOMA Enhanced Small Cell Networks With Imperfect
Channel-State Information*, `arXiv:2209.11390v1`.

All mathematical results from Sections II–V (including all six numbered theorems, Algorithm 1,
and all supporting integral-transform, stochastic-geometry, complex-Gaussian, and linear-algebraic
derivations) are formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero `sorry`s. Section VI
(`Numerical Analysis`) consists of numerical Monte-Carlo simulations and plots verifying the
analytical formulas from Sections III–V, and Section VII (`Conclusions`) is a prose summary.

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled LaTeX source
`mimo-noma.tex` of `arXiv:2209.11390v1` (Zheng Shi, Hong Wang,
Yaru Fu, Guanghua Yang, Shaodan Ma, and Xinrong Ye, *Outage Performance and Optimal Design of
MIMO-NOMA Enhanced Small Cell Networks With Imperfect Channel-State Information*).

### 1. Reversed Inequality Sign in Near-User Approximate Success Probabilities (`mimo-noma.tex:595,598`)

- **Location**: Section III.B.2, equations (52) (`eqn:pkhup_rew0`, `mimo-noma.tex:593-596`)
  and (53) (`eqn:pkhup_rew1`, `mimo-noma.tex:597-599`), `arXiv:2209.11390v1`.
- **Printed statement**: The conditional successful decoding probabilities
  $q_{k \to \tilde k | \mathcal{H}} = \Pr(\mathrm{SINR}_{k \to \tilde k} \ge 2^{R_{\tilde k}} - 1)$
  and $q_{k \to k | \mathcal{H}} = \Pr(\mathrm{SINR}_k \ge 2^{R_k} - 1)$ are rewritten with
  $\ge$ inside the probability events:
  $$(\boldsymbol{\chi} + \boldsymbol{\nu}_1)^{\mathrm{H}}(\boldsymbol{\chi} + \boldsymbol{\nu}_1)
    \ge \theta_{\tilde k} - \beta_k^2 \beta_{\tilde k}^2 |\mu_k|^2 - \frac{I_k}{P \ell(d_k)},$$
  $$(\boldsymbol{\chi} + \boldsymbol{\nu}_2)^{\mathrm{H}}(\boldsymbol{\chi} + \boldsymbol{\nu}_2)
    \ge \theta_k - \frac{I_k}{P \ell(d_k)}.$$
- **Note**: Because the channel-error quadratic form appears in the denominator of the
  SINR, successful decoding ($\mathrm{SINR} \ge 2^R - 1$) is equivalent to an *upper* bound
  ($\le$), matching equations (15) (`eqn:p_out_cnd_far_simp`, `mimo-noma.tex:228`) and
  (34) (`eqn:out_m_subs`, `mimo-noma.tex:460-463`). Under all standing assumptions of the
  paper, the literal $\ge$ inequalities do not match the success events.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2209_11390.not_sinrFarMessage_ge_iff_reversed`
    (`Papers/arxiv_2209_11390/GaussianLaplace.lean`)
  - `Papers.arxiv_2209_11390.not_sinrNearOwn_ge_iff_reversed`
    (`Papers/arxiv_2209_11390/GaussianLaplace.lean`)
- **Formalization**: Replace $\ge$ by $\le$ in both events; the exact equivalences are proved
  in `Papers.arxiv_2209_11390.sinrFarMessage_ge_iff_theta` and
  `Papers.arxiv_2209_11390.sinrNearOwn_ge_iff` (`Papers/arxiv_2209_11390/GaussianLaplace.lean`).
  All downstream statements in Sections III–V (including the Abate–Whitt evaluation note in
  Section III.B.2 and the outage bounds in Section IV.B, which already use the correct `>` sign
  for outage events) hold under this repair.

### 2. Conjugate-Transpose Typo in Algorithm 1 Step 4 (`mimo-noma.tex`, Algorithm 1)

- **Location**: Section V, Algorithm 1 Step 4 vs. equation (76).
- **Note**: Algorithm 1 Step 4 writes $\mathbf{G} = (\mathbf{g}_1, \dots, \mathbf{g}_K)^{\mathrm{H}}$,
  whereas equation (76) uses $\mathbf{G} = (\mathbf{g}_1, \dots, \mathbf{g}_K)$ so that the
  zero-forcing precoder $\mathbf{V} = \mathbf{L}\mathbf{G}^{-\mathrm{H}}\mathbf{D}$ cancels
  inter-pair interference ($\mathbf{G}^{\mathrm{H}}\mathbf{G}^{-\mathrm{H}} = \mathbf{I}_K$).
- **Formalization**: The formalization follows equation (76)'s convention
  (`alignedChannelMatrix` and `zfPrecoder` in `Papers/arxiv_2209_11390/OptimalDesign.lean`),
  under which `zfPrecoder_zero_interPair_interference` and `algorithm1Precoder_maximizes_minEffGain`
  hold.

## Source & Attribution

- **Title**: *Outage Performance and Optimal Design of MIMO-NOMA Enhanced Small Cell Networks With Imperfect Channel-State Information*
- **Author(s)**: Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, Shaodan Ma, Xinrong Ye
- **Copyright**: Copyright © 2022 Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, Shaodan Ma, Xinrong Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11390 (`arXiv:2209.11390v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2209_11390.lean` — Umbrella export module.
- `Papers/arxiv_2209_11390/Defs.lean` — System model definitions on canonical `Mathlib`,
  `TauCeti`, and `PaperLib` carriers: path loss, Voronoi Rayleigh distance law
  (`ProbabilityTheory.rayleighMeasure`), Kronecker imperfect CSI covariance, channel K-factor,
  planar Poisson shot-noise interference (`ProbabilityTheory.ennrealShotNoise`), received SINRs,
  outage thresholds, Laplace-domain integrands, Fox's H-function kernel (`Hypergeometric.foxH`),
  and conditional goodput.
- `Papers/arxiv_2209_11390/SystemModel.lean` — Section II derivations: Voronoi Rayleigh PDF/CDF,
  Kronecker error CSCG law (`TauCeti.Probability.properComplexGaussianMeasure`), expected
  Frobenius norm and channel K-factor identity (eq. (6)), projected error CSCG distribution, and
  planar homogeneous PPP shot-noise Laplace functional on both the positive real axis and the
  right half-plane (`TauCeti.Probability.IsPoissonRandomMeasure`).
- `Papers/arxiv_2209_11390/GaussianLaplace.lean` — Section III.A.1 & III.B.1–2 derivations:
  NOMA quadratic completion identity, SINR event equivalences, verified counterexamples and sharp
  repairs for the reversed inequality sign in eqs. (52)–(53) (`eqn:pkhup_rew0`, `eqn:pkhup_rew1`;
  see `## Formalization Notes`), complex Gaussian quadratic-form Laplace transforms and real MGFs, bivariate
  quadratic-form completion and spectral simplification, 1D Bromwich inversion via
  `bromwichHalfPlane`, and the 2D near-user Laplace transform identity.
- `Papers/arxiv_2209_11390/ConditionalOutage.lean` — End-to-end Section III.A.1 & III.B.1
  composition theorems wiring `SystemModel.lean` and `GaussianLaplace.lean` directly on the
  Kronecker CSCG channel error and planar PPP shot-noise interference carriers
  (`farSuccessProb_ppp_eq_bromwich`, `farOutageProb_ppp_eq_one_sub_bromwich`,
  `nearSuccessProb_ppp_eq_quadForm_event`, `nearSuccessProb_ppp_bivariate_laplace`).
- `Papers/arxiv_2209_11390/OrderStatisticsFoxH.lean` — Section III.A.2 & III.B.3 results:
  i.i.d. Rayleigh order-statistic densities via `TauCeti.orderStatistic`, the complex-argument
  Fox's H-function integral representation and interference-limited limit, and **Theorems 1–4**
  (random and distance-based NOMA grouping policies for far and near users, together with their
  $\lambda_b$-independent interference-limited limits as $\sigma^2/P \to 0^+$).
- `Papers/arxiv_2209_11390/AsymptoticOutage.lean` — Section IV results: far-user and near-user
  Chernoff bounds for $\lambda_b = 0$, **Theorem 5** and **Theorem 6** (asymptotic vanishing of
  conditional outage probabilities as $\sigma_h^2 \to 0^+$ and as $\mathcal{K}_{zk} \to \infty$),
  and the positive inter-cell interference outage floor remark for $\lambda_b > 0$.
- `Papers/arxiv_2209_11390/OptimalDesign.lean` — Section V results: antenna selection matrices
  and cardinality $M!/(M-K)!$, signal alignment nullspace existence for $K \le N$, zero-forcing
  precoder $\mathbf{V} = \mathbf{L} \mathbf{G}^{-\mathrm{H}} \mathbf{D}$ (unit column norms,
  zero inter-pair interference, and effective channel gains), **Algorithm 1** (max-min optimality
  and feasibility), decoupling of the goodput rate optimization problem into $K$ independent
  two-variable subproblems, and a joint non-vacuity witness at the exact Table 1 system
  parameters ($P = 20\text{ dBm} = 10^{-1}\text{ W}$, $\rho_I = 15\text{ dBm} = 10^{-3/2}\text{ W}$,
  $\sigma^2 = -99\text{ dBm} = 10^{-12.9}\text{ W}$, Toeplitz $\kappa^{|i-j|}$ with
  $\kappa = 0.9$, $\mathcal{K}_{zk} = 20\text{ dB} = 100$).

## Theorem Correspondence (`mimo-noma.tex` → `Papers.arxiv_2209_11390`)

| Paper Result (`mimo-noma.tex`) | Lean Declaration(s) |
|---|---|
| Eq. (1) Voronoi Rayleigh PDF/CDF | `voronoiRayleighPDFReal_eq`, `voronoiDistanceMeasure_cdf` |
| Eqs. (5)–(6) Kronecker CSI & K-factor | `kroneckerError_hasLaw_properComplexGaussian`, `channelKFactor_eq_ratio_expected_error` |
| Eqs. (19), (38) PPP shot-noise Laplace functional | `interCellInterference_laplaceFunctional_real`, `integral_cexp_neg_interCellInterference` |
| Eqs. (13)–(15), (18), (21) Far-user conditional outage & Bromwich inversion | `sinrFarMessage_ge_iff`, `complexGaussian_quadForm_laplace`, `farSuccessProb_eq_bromwich`, `farSuccessProb_ppp_eq_bromwich`, `farOutageProb_ppp_eq_one_sub_bromwich` |
| **Theorem 1** (`the:rand`, eqs. (26)–(29), random grouping, far user) | `theorem1_far_random`, `theorem1_far_random_interferenceLimited` |
| **Theorem 2** (`the:disb`, eqs. (30)–(32), distance-based grouping, far user) | `theorem2_far_distance`, `theorem2_far_distance_interferenceLimited` |
| Eqs. (33)–(47) Near-user conditional outage & 2D Laplace transform | `sinrNearOwn_ge_iff`, `phiQuad_eq_spectral_sum`, `nearSuccessProb_bivariate_laplace`, `nearSuccessProb_ppp_eq_quadForm_event`, `nearSuccessProb_ppp_bivariate_laplace` |
| Eqs. (52)–(53) (`eqn:pkhup_rew0`, `eqn:pkhup_rew1`) Reversed formalization note & repair | `not_sinrFarMessage_ge_iff_reversed`, `not_sinrNearOwn_ge_iff_reversed`, `sinrFarMessage_ge_iff_theta`, `sinrNearOwn_ge_iff` |
| **Theorem 3** (eqs. (57)–(59), random grouping, near user) | `theorem3_near_random`, `theorem3_near_random_interferenceLimited` |
| **Theorem 4** (`the:dis_k_t`, eq. (60), distance-based grouping, near user) | `theorem4_near_distance`, `theorem4_near_distance_interferenceLimited` |
| **Theorem 5** (`the:asyt`, eqs. (61)–(65), far-user asymptotic outage) | `theorem5_far_asymptotic_vanishing`, `theorem5_far_asymptotic_vanishing_channelKFactor` |
| Section IV.A remark ($\lambda_b > 0$ interference floor) | `farOutageProb_interference_floor_pos`, `farOutageProb_interference_floor_not_tendsto_zero` |
| **Theorem 6** (`the:upp2`, eqs. (66)–(71), near-user asymptotic outage) | `theorem6_near_asymptotic_vanishing`, `theorem6_near_asymptotic_vanishing_channelKFactor` |
| Section V eqs. (74)–(76) signal alignment, precoder $\mathbf{V}$, & **Algorithm 1** (`alg:rs`) | `exists_nonzero_aligned_filters`, `zfPrecoder_col_norm_sq`, `zfPrecoder_zero_interPair_interference`, `algorithm1Precoder_maximizes_minEffGain` |
| Section V eqs. (72), (77)–(78) rate-problem decoupling | `iSup_condGoodput_eq_sum_pair_iSup`, `isMaxOn_condGoodput_iff_forall_pair` |
| Table 1 joint non-vacuity witness (exact $P=20\text{ dBm}$, $\rho_I=15\text{ dBm}$, $\sigma^2=-99\text{ dBm}$, $\kappa=0.9$, $\mathcal{K}_{zk}=20\text{ dB}$) | `exists_mimoNoma_table1_witness` |
