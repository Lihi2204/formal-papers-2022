# Fundamental CRB-Rate Tradeoff in Multi-Antenna Multicast Channel with ISAC

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zixiang Ren, Xianxin Song, Yuan Fang, Ling Qiu, and Jie Xu**, *Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC* (`arXiv:2205.15615v2`).

## Formalization Notes

**Paper**: Zixiang Ren, Xianxin Song, Yuan Fang, Ling Qiu, and Jie Xu, *Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC*, `arXiv:2205.15615v2` (`MulticastISACConfFullVersion2.tex`).

The notes below record the four mathematical statements in `arXiv:2205.15615v2` that do not hold as printed under the paper's standing assumptions, together with their compiled locations, formal Lean 4 counterexamples, and amended theorems proved under standard Lean axioms.

---

### 1. Received SNR Quotient Expectation vs. Ratio of Expectations

- **Compiled location**: Section II, Equation (3) (, `MulticastISACConfFullVersion2.tex`, lines 274–276).
- **Printed statement**: With circularly symmetric complex Gaussian receiver noise $z_k[n] \sim \mathcal{CN}(0, \sigma^2)$ independent of the transmitted waveform $x_n$ ($\mathbb{E}[x_n x_n^H] = S_x$), Equation (3) writes
  $$\gamma_k = \mathbb{E}\!\left(\frac{|h_k^H x_n|^2}{|z_k[n]|^2}\right) = \frac{h_k^H S_x h_k}{\sigma^2}.$$
- **Note**: Under $z_k[n] \sim \mathcal{CN}(0, \sigma^2)$ with $\sigma^2 > 0$, the squared modulus $|z_k[n]|^2$ follows an exponential law $\mathrm{Exp}(1/\sigma^2)$, whose inverse moment $\mathbb{E}[|z_k[n]|^{-2}] = \int_0^\infty u^{-1} \sigma^{-2} e^{-u/\sigma^2}\,\mathrm{d}u = +\infty$ diverges near zero. Consequently, whenever $h_k^H S_x h_k > 0$, the expectation of the instantaneous power ratio equals $+\infty$ rather than $(h_k^H S_x h_k)/\sigma^2$.
- **Formal counterexample**: `Papers.arxiv_2205_15615.errata_eq3_snr_quotient_lintegral_top` in `Papers/arxiv_2205_15615/SystemModel.lean` proves on the well-posed channel `simChannel3` with isotropic transmit covariance $S_x = \frac{1}{4} I$ and user $k_0 = 0$ ($h_0^H S_x h_0 = 1/4 > 0$) that the instantaneous signal-to-noise power ratio $|h_0^H x|^2 / |z|^2$ is not integrable and has infinite Lebesgue expectation `⊤` under the independent proper complex Gaussian product measure.
- **Formalization**: `Papers.arxiv_2205_15615.MulticastISACChannel.snr_eq_expected_signal_div_expected_noise` in `Papers/arxiv_2205_15615/SystemModel.lean` proves that $(h_k^H S_x h_k)/\sigma^2$ equals the ratio of expected signal power $\mathbb{E}[|h_k^H x|^2]$ to expected noise power $\mathbb{E}[|z_k|^2]$.

---

### 2. Dual Objective Subgradient on the Boundary $\lambda_1 = 0$

- **Compiled location**: Section III-B.2, Dual Objective Subgradient Formula (`MulticastISACConfFullVersion2.tex`, lines 537–540).
- **Printed statement**: Section III-B.2 states a single subgradient vector of the convex objective $-g(\lambda_1, \lambda_2, \{\mu_k\})$ for every dual-feasible point $(\lambda_1, \lambda_2, \{\mu_k\}) \in \mathcal{D}$, including $\lambda_1 = 0$.
- **Note**: By Lemma 1, for $\lambda_1 > 0$ and $A(\lambda_2, \mu) \succeq 0$ with eigenvalues $\alpha_i \ge 0$, the negative dual function equals $-2\sqrt{\lambda_1}\sum_{i=1}^{N_t} \sqrt{\alpha_i} + \lambda_1 \Gamma + \lambda_2 P$. Whenever $A(\lambda_2, \mu) \ne 0$, $\sum_i \sqrt{\alpha_i} > 0$, so $-2\sqrt{\lambda_1}\sum_i \sqrt{\alpha_i}$ has right-hand derivative $-\infty$ at $\lambda_1 = 0^+$, and no linear functional can support $-g$ across $\mathcal{D}$ at $\lambda_1 = 0$.
- **Formal counterexample**: `Papers.arxiv_2205_15615.errata_sec3b2_subgradient_lam1_zero` in `Papers/arxiv_2205_15615/Simulations.lean` proves on the well-posed benchmark channel `simChannel3` at $(\mu_1, \mu_2) = (1/3, 1/3)$, $\lambda_1 = 0$, $\lambda_2 = 1$ that $A(\lambda_2, \mu) \succ 0$ while the `TauCeti.subdifferential` of the reduced dual objective across $\mathcal{D}$ is `∅`.
- **Formalization**: `Papers.arxiv_2205_15615.MulticastISACChannel.subgradient_negDualFun_of_posDef` in `Papers/arxiv_2205_15615/DualSubgradients.lean` proves the paper's subgradient formula across the full dual cone whenever $\lambda_1 > 0$ and $A(\lambda_2, \mu) \succ 0$ (which includes the optimum on the interior tradeoff regime by `lam1Star_pos_of_lt_crbCom` and `dualMatrix_posDef_of_d11Optimal`), and `Papers.arxiv_2205_15615.MulticastISACChannel.subgradient_negDualFun_of_lam1_zero_face` proves the subgradient formula restricted to the boundary face $\lambda_1' = 0$.

---

### 3. Definite Sign of $B = -\sum_{k=1}^K \mu_k^\star h_k h_k^H$ in Remark 1

- **Compiled location**: Section III-B.3, Remark 1 (`MulticastISACConfFullVersion2.tex`, lines 605–612).
- **Printed statement**: Remark 1 defines $B = -\sum_{k=1}^K \mu_k^\star h_k h_k^H \succeq 0$, while immediately writing $A(\lambda_2^\star, \mu^\star) = \lambda_2^\star I + B$ and stating that the nonzero eigenvalues of $B$ satisfy $0 > \delta_1 \ge \cdots \ge \delta_{N_{\mathrm{com}}}$.
- **Note**: Since $\mu_k^\star \ge 0$, $\sum_{k=1}^K \mu_k^\star = 1$, and each rank-one outer product $h_k h_k^H$ is positive semidefinite, $B$ is negative semidefinite ($-B \succeq 0$), and is strictly negative along every active user channel with $\mu_k^\star > 0$ and $h_k \ne 0$.
- **Formal counterexample**: `Papers.arxiv_2205_15615.errata_remark1_negWeightedChannelCov_counterexample` in `Papers/arxiv_2205_15615/Simulations.lean` proves on `simChannel3` at $\bar{\Gamma} = 1/2$ that there exists an optimal dual solution $(\lambda_1^\star, \lambda_2^\star, \mu^\star)$ of `(D1.1)` for which `¬ (simChannel3.negWeightedChannelCov muStar).PosSemidef`.
- **Formalization**: `Papers.arxiv_2205_15615.MulticastISACChannel.neg_negWeightedChannelCov_posSemidef` and `Papers.arxiv_2205_15615.MulticastISACChannel.remark1_optimalCov_subspace_decomposition_of_dual` in `Papers/arxiv_2205_15615/OptimalCovariance.lean` prove $-B \succeq 0$, $\delta_i \le 0 < \lambda_2^\star + \delta_i$, and the complete orthogonal sensing/ISAC subspace and rank decomposition of Proposition 1's optimal transmit covariance.

---

### 4. Direction of First-Order Taylor Surrogate Inequality in Section IV

- **Compiled location**: Section IV, Taylor Lower-Bound Display (, `MulticastISACConfFullVersion2.tex`, lines 723–725).
- **Printed statement**: At local reference beamforming vector $w^{(i)}$, Section IV prints
  $$|h_k^H w|^2 \le 2\,\mathrm{Re}\!\left(w^H h_k h_k^H w^{(i)}\right) - w^{(i)H} h_k h_k^H w^{(i)} \triangleq \psi_k^{(i)}(w).$$
- **Note**: Because $w \mapsto |h_k^H w|^2$ is convex, its first-order Taylor affine approximation $\psi_k^{(i)}(w)$ is a global lower bound rather than an upper bound: $|h_k^H w|^2 - \psi_k^{(i)}(w) = |h_k^H(w - w^{(i)})|^2 \ge 0$, which is the direction required by the paper's immediately following conservative SINR bound.
- **Formal counterexample**: `Papers.arxiv_2205_15615.errata_eq25_taylor_counterexample` in `Papers/arxiv_2205_15615/JointBeamforming.lean` exhibits two `(P2.1)`-feasible points $(w_{\mathrm{ref}}, S_x, 0)$ and $(w, S_x, 0)$ on `simChannel3` at $\bar{\Gamma} = 1/2$ satisfying $\psi_k(w; w_{\mathrm{ref}}) < |h_k^H w|^2$.
- **Formalization**: `Papers.arxiv_2205_15615.MulticastISACChannel.normSq_inner_sub_taylorPsi`, `Papers.arxiv_2205_15615.MulticastISACChannel.taylorPsi_le_normSq_inner`, and `Papers.arxiv_2205_15615.MulticastISACChannel.scaSinr_le_beamformingSinr` in `Papers/arxiv_2205_15615/JointBeamforming.lean` prove the exact remainder identity $|h_k^H w|^2 - \psi_k^{(i)}(w) = |h_k^H(w - w^{(i)})|^2$, the global lower bound $\psi_k^{(i)}(w) \le |h_k^H w|^2$, and the resulting conservative SINR lower bound.

## Source & Attribution

- **Title**: *Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC*
- **Author(s)**: Zixiang Ren, Xianxin Song, Yuan Fang, Ling Qiu, Jie Xu
- **Copyright**: Copyright © 2022 Zixiang Ren, Xianxin Song, Yuan Fang, Ling Qiu, Jie Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15615 (`arXiv:2205.15615v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All paper-specific types, definitions, and theorems reside inside `namespace Papers.arxiv_2205_15615` and are re-exported by `Papers/arxiv_2205_15615.lean`.
- **Scope**: Formalizes all mathematical definitions, optimization problems `(P1)`, `(P1.1)`, `(D1.1)`, `(P2)`, `(P2.1)`, `(P2.2.i)`, and `(P2.3.i)`, Lemmas 1–2, Appendix A's trace-inverse diagonal lemma, Proposition 1, Remark 1, bisection search and successive convex approximation (SCA) convergence, and analytical Section V benchmark channels (`K = 3` with infinite `CRB_com` and `K = 35` with finite `CRB_com`). Numerical solver plots (CVX/MOSEK Monte Carlo curves in Section V Figures 2–4) are represented through exact analytical channel benchmarks rather than floating-point plotting scripts. Four mathematical discrepancies in `arXiv:2205.15615v2` are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

### Shared Prerequisite (`PaperLib/`)

- `PaperLib/LinearAlgebra/Matrix/TraceInverse.lean`: Schur-complement inverse diagonal lower bound `(A⁻¹)_{ii} ≥ (A_{ii})^{-1}`, diagonal trace-inverse inequality $\sum_i (\mathrm{Re}\,A_{ii})^{-1} \le \mathrm{Re}\,\mathrm{tr}(A^{-1})$ with equality iff $A$ is diagonal, isotropic trace-inverse Cauchy--Schwarz bound $n^2 \le \mathrm{Re}\,\mathrm{tr}(A)\,\mathrm{Re}\,\mathrm{tr}(A^{-1})$ with equality iff $A = c I$, strict operator-convexity of $A \mapsto \mathrm{Re}\,\mathrm{tr}(A^{-1})$ on positive definite Hermitian matrices, Hermitian inverse square root `Matrix.IsHermitian.invSqrt`, and spectral variational identity $\inf_{S \succ 0}[\langle A, S\rangle + \lambda\,\mathrm{Re}\,\mathrm{tr}(S^{-1})] = 2\sqrt{\lambda}\sum_i \sqrt{\alpha_i}$.

### Paper Formalization (`Papers/arxiv_2205_15615/`)

- `SystemModel.lean` (Section II): `MulticastISACChannel`, proper complex Gaussian (`TauCeti.Probability.properComplexGaussianMeasure`) transmit and noise moments (`cov_properComplexGaussianMeasure`, `expected_power_eq_powerTrace`, `expected_signalPower_eq_channelQuad`, `expected_noisePower_eq_sigmaSq`, `snr_eq_expected_signal_div_expected_noise`), vectorized radar observation law via `Matrix.vec` and Kronecker product (`vec_receivedRadar_eq_kronecker_mulVec`, `map_vec_receivedRadar_properComplexGaussian`, `kronecker_linear_model_eq_crbMatrix`), matrix Cramér--Rao lower bound for linear unbiased target-response estimators (`linear_unbiased_cov_sub_crbMatrix_posSemidef`), extended trace CRB `crb : Matrix (Fin ch.nt) (Fin ch.nt) ℂ → WithTop ℝ`, and Equation (3) quotient-expectation divergence counterexample (`Papers.arxiv_2205_15615.errata_eq3_snr_quotient_lintegral_top`).
- `TradeoffRegion.lean` (Sections III-A & III-B setup): `feasibleCovs`, CRB-rate region `crRegion` and its convexity (`convex_crRegion`), extreme operating points `(crbCom, maxRate)` and `(crbMin, sensingRate)` (`exists_rateMaxCov_crb_eq_crbCom`, `crbMin_le_crb`, `crb_eq_crbMin_iff`, `crbMin_lt_crbCom_iff_sensingRate_lt_maxRate`), problems `(P1)` and `(P1.1)` (`IsP1Feasible`, `p1OptRate`, `IsP11Feasible`), Slater condition (`exists_p11Slater`), attainment and equivalence (`exists_p11Optimal`, `exists_p1Optimal`, `p1_equiv_p11`), strict Pareto monotonicity (`p1OptRate_strictMonoOn_crb`), and Pareto-boundary characterization (`isParetoOptimal_crRegion_iff`).
- `LagrangeDuality.lean` (Section III-B): Dual matrix `dualMatrix`, Lagrangian `lagrangian`, dual feasibility `IsDualFeasible`, Lagrangian boundedness (`bddBelow_lagrangian_iff`, `not_bddBelow_lagrangian_of_lam1_neg`), dual function `dualFun`, weak duality (`weak_duality_p11_d11`), Slater strong duality and dual attainment (`exists_d11Optimal`, `strong_duality_p11_d11`), and complementary slackness (`complementary_slackness_p11_d11`).
- `DualSubgradients.lean` (Sections III-B.1, III-B.2 & Appendix A): Appendix A lemma (`appendix_lemma_trace_inv_diag`), Lemma 1 closed-form dual function evaluation (`dualFun_eq_of_lam1_zero`, `dualFun_eq_of_lam1_pos`, `dualFun_attained_iff_of_posDef`, `not_attained_dualFun_of_not_posDef`), reduced simplex parameterization (`expandMu`, `negDualReduced`), dual objective and nonnegativity constraint subgradients in `TauCeti.subdifferential` (`subgradient_negDualFun_of_posDef`, `subgradient_negDualFun_of_lam1_zero_face`, `subgradient_nonneg_constraints`), minimum eigenvalue characterization (`dualMatrix_posSemidef_iff_minEigVec_nonneg`), and Lemma 2 eigenvector subgradients (`lemma2_subgradient_dualMatrix`, `lemma2_subgradient_of_eigenvector`).
- `OptimalCovariance.lean` (Section III-B.3): Positivity of optimal dual multipliers (`lam1Star_pos_of_lt_crbCom`, `lam2Star_pos_of_dualMatrix_posDef`), positive definiteness and full rank of $A(\lambda_2^\star, \mu^\star)$ (`dualMatrix_posDef_of_d11Optimal`, `dualMatrix_rank_eq_nt_of_d11Optimal`), Proposition 1 semi-closed-form optimal covariance $S_x^\star = \sqrt{\lambda_1^\star}\,A(\lambda_2^\star, \mu^\star)^{-1/2}$ and uniqueness (`p11Optimal_eq_of_d11Optimal`, `p11Optimal_unique_of_lt_crbCom`, `exists_p11Optimal_semiClosedForm`, `proposition1_optimal_primal_of_dual`), and Remark 1 negative weighted channel covariance $B = -\sum_k \mu_k^\star h_k h_k^H \preceq 0$ with orthogonal dedicated-sensing/ISAC subspace and rank decomposition (`optimalCov_subspace_decomposition`, `remark1_optimalCov_subspace_decomposition_of_dual`).
- `JointBeamforming.lean` (Section IV, part 1): Joint transmit covariance `jointCov`, proper complex Gaussian derivation of $S_x = w w^H + S_s$ (`cov_jointBeamforming_signal`), user SINR `beamformingSinr` and rate `beamformingRate`, equivalence of `(P2)` and `(P2.1)` (`p2_to_p21_feasible`, `p21_to_p2_feasible`), first-order Taylor convex surrogate `taylorPsi` (`normSq_inner_sub_taylorPsi`, `taylorPsi_le_normSq_inner`, `scaSinr_le_beamformingSinr`), and Taylor inequality counterexample (`errata_eq25_taylor_counterexample`).
- `BeamformingSCA.lean` (Section IV, part 2): Convex subproblems `(P2.2.i)` and `(P2.3.i)` (`IsP22Feasible`, `p23FeasibleSet`, `convex_p23FeasibleSet`, `isCompact_p23FeasibleSet`, `exists_p22Optimal`), bisection search convergence (`bisectionInterval_tendsto_tOpt`, `bisection_p22_tendsto`, `bisection_scaIterate_tendsto`), and SCA iteration feasibility, monotonicity, and subsequential convergence (`scaStep`, `scaIterate`, `scaIterate_feasible_p21`, `scaIterate_t_monotone`, `scaIterate_t_tendsto`, `scaIterate_exists_subseq_limit`, `scaIterate_converges`).
- `Simulations.lean` (Section V & formalization notes counterexamples): Formalization notes counterexamples (`errata_sec3b2_subgradient_lam1_zero`, `errata_remark1_negWeightedChannelCov_counterexample`), analytical `K = 3` rank-deficient benchmark `simChannel3` (`simChannel3_crbMin`, `simChannel3_sensingRate`, `simChannel3_maxRate`, `simChannel3_crbCom_eq_top`, `simChannel3_nondegenerate_subspace_split`, `simChannel3_exists_joint_beamforming`), and analytical `K = 35` full-rank benchmark `simChannel35` (`simChannel35_crbMin`, `simChannel35_sensingRate`, `simChannel35_maxRate`, `simChannel35_crbCom`, `simChannel35_crbCom_bounds`, `simChannel35_exists_p11Optimal`).
