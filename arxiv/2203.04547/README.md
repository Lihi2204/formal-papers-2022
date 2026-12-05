# Formalization of `arXiv:2203.04547v1`

Lean 4 formalization of Jiamin Li, Qijun Pan, Zhenggang Wu, Pengcheng Zhu, Dongming Wang, and Xiaohu You, *"Spectral Efficiency of Unicast and Multigroup Multicast Transmission in Cell-free Distributed Massive MIMO Systems"*, `arXiv:2203.04547v1` (`JUAM.tex`).

## Formalization Scope

* **Refuted claims and sharp replacements**: During formal verification against `JUAM.tex`, four quantitative claims in the preprint were found to be mathematically false under the paper's own standing assumptions (`Papers.arxiv_2203_04547.StandingHypotheses`, jointly inhabited by `Papers.arxiv_2203_04547.standingHypotheses_nonvacuous`): the ZF precoder norm and literal power normalization (Eqs. (11)–(12)), the MMSE precoder norm and literal power normalization (Eqs. (13)–(14)), the Theorem 1 closed-form SINR expressions (Eqs. (20)–(21)) across all three precoding schemes (MRT, ZF, MMSE), and the Section V pilot-length optimality claim $\tau^* = M + U$. Accordingly:
  * Each false literal claim is formally refuted by a `theorem` proved under standard Lean axioms and `StandingHypotheses` (listed in `## Refuted Key Results` below and detailed in [Formalization Notes](#formalization-notes)).
  * The exact finite-$(N, L)$ closed-form MRT SINRs (`unicastSINR_mrt_eq`, `multicastSINR_mrt_eq`), exact RAU-homogeneous ZF Wishart inverse norms and SINRs, and MMSE Tikhonov norm bounds and Eq. (8)-normalized powers are proved unconditionally under `StandingHypotheses`.
  * The Section V multi-objective optimization problem (MOOP) and Section VI unsupervised deep learning (DL) formulations are formalized directly on the **exact** UatF spectral efficiencies `unicastSE` and `multicastSE` rather than the refuted Theorem 1 approximations, with Section VI's fixed $\tau = M + U$ restriction carried as an explicit hypothesis (`hS : ∀ π ∈ S, ∀ ω, (π ω).tau = M + U`).
  * Section VII (`JUAM.tex:1140-1404`) and Section VIII (`JUAM.tex:1406-1427`) consist of Monte Carlo simulation curves/tables and narrative summaries with no mathematical theorems.

---

## Source & Attribution

- **Title**: *Spectral Efficiency of Unicast and Multigroup Multicast Transmission in Cell-free Distributed Massive MIMO Systems*
- **Author(s)**: Jiamin Li, Qijun Pan, Zhenggang Wu, Pengcheng Zhu, Dongming Wang, Xiaohu You
- **Copyright**: Copyright © 2022 Jiamin Li, Qijun Pan, Zhenggang Wu, Pengcheng Zhu, Dongming Wang, Xiaohu You (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04547 (`arXiv:2203.04547v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

All refutations below retain the full standing assumptions `Papers.arxiv_2203_04547.StandingHypotheses` (jointly inhabited via `Papers.arxiv_2203_04547.standingHypotheses_nonvacuous`) and are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); see [Formalization Notes](#formalization-notes) for mathematical causes, exact corrected formulas, and typographic notes.

- **Eqs. (11)–(12) — ZF precoder expected norm and literal normalization (`JUAM.tex:634-658`, `arXiv:2203.04547v1`)**: Disproved by `Papers.arxiv_2203_04547.disproof_eq11_zfNorm` and `Papers.arxiv_2203_04547.disproof_eq12_zfLiteralPower` (see [Formalization Notes](#formalization-notes)); replaced under homogeneous RAUs by `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous`, `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous`, `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastPrecode_zf_of_homogeneous`, and `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastPrecode_zf_of_homogeneous`. Downstream results not formalized (depend on refuted Eq. (12)): average transmit-power equality for the literal Eq. (12) ZF precoders when $N \ge 2$ (`JUAM.tex:594-595, 653-658, 702-703`).
- **Eqs. (13)–(14) — MMSE precoder expected norm and literal normalization (`JUAM.tex:660-693`, `arXiv:2203.04547v1`)**: Disproved (under the intended $(U+M) \times (U+M)$ Tikhonov regularization $\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}} + \sigma_{\mathrm{dl}}^2 \mathbf{I}_{U+M}$) by `Papers.arxiv_2203_04547.disproof_eq13_mmseNorm` and `Papers.arxiv_2203_04547.disproof_eq14_mmseLiteralPower` (see [Formalization Notes](#formalization-notes)); replaced by Eq. (8)-normalized MMSE power satisfaction `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastPrecode_mmse` and `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastPrecode_mmse`. Downstream results not formalized (depend on refuted Eq. (14)): average transmit-power equality for the literal Eq. (14) MMSE precoders (`JUAM.tex:594-595, 686-693, 702-703`).
- **Theorem 1 (Eqs. (20)–(21), `JUAM.tex:786-825`, Appendix A `JUAM.tex:1431-1729`, `arXiv:2203.04547v1`)**: Disproved across all three precoding schemes (under both Eq. (8) normalization and literal Eqs. (12)/(14)) by `Papers.arxiv_2203_04547.disproof_theorem1_eq20_mrt`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_mrt_missingL`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_mrt_inhomogeneous`, `Papers.arxiv_2203_04547.disproof_theorem1_eq20_zf`, `Papers.arxiv_2203_04547.disproof_theorem1_eq20_zfLit`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_zf`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_zfLit`, `Papers.arxiv_2203_04547.disproof_theorem1_eq20_mmse`, `Papers.arxiv_2203_04547.disproof_theorem1_eq20_mmseLit`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_mmse`, and `Papers.arxiv_2203_04547.disproof_theorem1_eq21_mmseLit` (see [Formalization Notes](#formalization-notes)); replaced by the exact finite-$(N, L)$ MRT SINRs (`Papers.arxiv_2203_04547.unicastSINR_mrt_eq`, `Papers.arxiv_2203_04547.multicastSINR_mrt_eq`) and exact RAU-homogeneous ZF SINRs (`Papers.arxiv_2203_04547.unicastSINR_zf_eq_of_homogeneous`, `Papers.arxiv_2203_04547.unicastSINRZFLit_eq_of_homogeneous`, `Papers.arxiv_2203_04547.multicastSINR_zf_eq_of_singleton_homogeneous`, `Papers.arxiv_2203_04547.multicastSINRZFLit_eq_of_singleton_homogeneous`). Downstream results not formalized (depend on refuted Eqs. (20)–(21)): Theorem 1's closed-form equality statements (`JUAM.tex:786-825`), Appendix A (`JUAM.tex:1431-1729`), the centralized $N = 1$ reduction in Remark 3 (`JUAM.tex:827-838`) applied to Theorem 1's mismatched expressions, and Section VII numerical curve assertions (`JUAM.tex:1205-1210`).
- **Optimal pilot sequence length under constraint `C5` (`JUAM.tex:907-909`, `arXiv:2203.04547v1`)**: Disproved under `Papers.arxiv_2203_04547.MoopStandingHypotheses` and `StandingHypotheses` by `Papers.arxiv_2203_04547.disproof_optimalPilotLength` (see [Formalization Notes](#formalization-notes)). Downstream results not formalized (depend on refuted `C5` claim $\tau^* = M + U$): global optimality of fixing $\tau = M + U$ over unrestricted `C5`-feasible allocations in Section V (`JUAM.tex:907-909`) and Section VI (`JUAM.tex:1035-1063`), where `Papers.arxiv_2203_04547.isMinOn_dlOriginalLoss_iff` explicitly conditions on policy classes satisfying $\tau = M + U$.

---

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2203_04547` and are re-exported by [Papers/arxiv_2203_04547.lean](Papers/arxiv_2203_04547/).

| Module | `JUAM.tex` Coverage | Key Verified Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2203_04547/Defs.lean) | Sec. II.A–C, Sec. III.A, Sec. IV | `PrecodingScheme`, `sqNorm₂`, `antennaCov`, `antennaSqrt`, `UplinkSampleSpace`, `uplinkMeasure`, `lambdaCoeff`, `xiCoeff`, `muCoeff`, `kappaCoeff`, `thetaSum`, `upsilonSum`, `zetaSum`, `StandingHypotheses`, `standingHypotheses_nonvacuous` |
| [ChannelEstimation.lean](Papers/arxiv_2203_04547/ChannelEstimation.lean) | Sec. II.B–C (Eqs. (1)–(6), Remark 1) | `unicastChannel`, `multicastChannel`, `multicastGroupChannel`, `uplinkReceivedPilotSignal`, `hasLaw_projectedNoise_cols`, `unicastChannelHat`, `multicastUserChannelHat`, `multicastGroupChannelHat`, `multicastGroupChannelHat_eq_sum` |
| [EstimationMoments.lean](Papers/arxiv_2203_04547/EstimationMoments.lean) | Sec. II.C block factorization | `BlockType`, `blockMeasure`, `blockProjection`, `hasLaw_blockProjection`, `iIndepFun_blockProjection`, `indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure`, `integral_sqNorm₂_of_hasLaw_antennaCov` |
| [LMMSEMoments.lean](Papers/arxiv_2203_04547/LMMSEMoments.lean) | Sec. II.C Eq. (4) LMMSE properties | `unicastChannelError`, `hasLaw_unicastChannelHat`, `hasLaw_unicastChannelError`, `integral_sqNorm₂_unicastChannelHat`, `integral_sqNorm₂_unicastChannelError`, `indepFun_unicastChannelError_of_hatChannels`, `integral_sqNorm₂_unicastChannel_sub_diag_ge` |
| [MulticastMoments.lean](Papers/arxiv_2203_04547/MulticastMoments.lean) | Sec. II.C Eqs. (5)–(6) LMMSE properties | `hasLaw_multicastUserChannelHat`, `hasLaw_multicastGroupChannelHat`, `hasLaw_multicastUserChannelError`, `integral_sqNorm₂_multicastGroupChannelHat`, `indepFun_multicastUserChannelError_of_hatChannels`, `integral_sqNorm₂_multicastUserChannel_sub_diag_ge` |
| [Precoding.lean](Papers/arxiv_2203_04547/Precoding.lean) | Sec. III.A (Eqs. (8)–(10), (12), (13)–(14)) | `hatQ`, `precodeDir`, `normalizedPrecoder`, `unicastPrecode`, `multicastPrecode`, `unicastPrecode_mrt_eq`, `multicastPrecode_mrt_eq`, `unicastPrecodeZFLit`, `unicastPrecodeMMSELit`, `sqNorm₂_precodeDirMMSE_le`, `integral_sqNorm₂_unicastPrecode_mmse`, `disproof_eq13_mmseNorm`, `disproof_eq14_mmseLiteralPower` |
| [ZFWishart.lean](Papers/arxiv_2203_04547/ZFWishart.lean) | Sec. III.A Eqs. (11)–(12) Wishart analysis | `homogeneousDiag`, `hasLaw_hatQ_of_homogeneous`, `hasLaw_hatQ_gram_of_homogeneous`, `ae_isUnit_det_hatQ_gram_of_homogeneous`, `integral_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous`, `integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous`, `disproof_eq11_zfNorm`, `disproof_eq12_zfLiteralPower` |
| [SpectralEfficiency.lean](Papers/arxiv_2203_04547/SpectralEfficiency.lean) | Sec. IV (Eqs. (17)–(19)) | `uatfUnicastSINR`, `uatfMulticastSINR`, `unicastSINR`, `multicastSINR`, `spectralEfficiency`, `unicastSE`, `multicastSE`, `claimedUnicastSINR`, `claimedMulticastSINR`, `uatfUnicastSINR_eq_variance_form`, `uatfUnicastSINR_le_cauchySchwarz`, `uatfMulticastSINR_le_cauchySchwarz` |
| [ExactMRTSINR.lean](Papers/arxiv_2203_04547/ExactMRTSINR.lean) | Exact finite-`(N, L)` MRT UatF SINRs | `exactUnicastSINR_mrt`, `unicastSINR_mrt_eq`, `exactMulticastSINR_mrt`, `multicastSINR_mrt_eq` |
| [Theorem1Disproof.lean](Papers/arxiv_2203_04547/Theorem1Disproof.lean) | Sec. IV Thm. 1 & App. A refutations | `exactUnicastSINR_zf_of_homogeneous`, `unicastSINR_zf_eq_of_homogeneous`, `multicastSINR_zf_eq_of_singleton_homogeneous`, and 11 Theorem 1 disproofs (`disproof_theorem1_eq20_*`, `disproof_theorem1_eq21_*`) |
| [MultiobjectiveOptimization.lean](Papers/arxiv_2203_04547/MultiobjectiveOptimization.lean) | Sec. V MOOP (Eqs. (22)–(30), `C1`–`C5`, Alg. 1 NSGA-II) | `ResourceAllocation`, `canonPilotMatrix`, `SatisfiesC1`–`SatisfiesC5`, `IsMoopFeasible`, `MoopStandingHypotheses`, `mmfObjective`, `aseObjective`, `moopLossVec`, MRT power monotonicity, `moop_objectives_conflicting`, `nsga2Select_moopPopulation`, `disproof_optimalPilotLength` |
| [DeepLearningAllocation.lean](Papers/arxiv_2203_04547/DeepLearningAllocation.lean) | Sec. VI (Eqs. (31)–(35), `loss`, `loss'`, Fig. 2 (labeled `fig10` in source) Softmax) | `dlSampleLoss`, `dlRateSumSampleLoss`, `dlOriginalLoss`, `dlTransformedLoss`, `isMinOn_dlOriginalLoss_iff`, `dlOriginalLoss_eq_zero_of_eq`, `DlIdx`, `UlIdx`, `OutIdx`, `dnnLinearPreAct`, `dnnOutputAlloc`, `sum_dl_dnnOutputAlloc`, `sum_ul_dnnOutputAlloc`, `satisfiesC2_dnnOutputAlloc_of_le`, `satisfiesC3_dnnOutputAlloc_of_le`, `not_satisfiesC2_dnnOutputAlloc_of_lt`, `not_satisfiesC3_dnnOutputAlloc_of_lt`, `standingHypotheses_dnnOutputAlloc` |

---

## Reused Canonical Carriers and Mathematical API

This formalization imports and builds directly upon canonical shared definitions from `TauCeti` and `PaperLib`:

* `TauCeti.Probability.properComplexGaussianMeasure` and the Gaussian independence, affine transformation, moment, and polynomial $L^p$ libraries (`TauCeti.Probability.Distributions.Gaussian.*`).
* `PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix` (`complexGaussianMatrix`, `stdComplexGaussianMatrix`, right multiplication laws).
* `PaperLib.Probability.RandomMatrix.ComplexWishartInverse` (a.s. invertibility and inverse diagonal expectation of central complex Wishart matrices).
* `PaperLib.Optimization.Multiobjective.Basic` (`IsEfficient`, `StronglyDominates`, `stronglyDominates_fin_two`) and `PaperLib.Optimization.Multiobjective.NonDominatedSorting` (`frontZero`, `nsga2Select`).
* `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp` (`Finset.softmax` positivity, normalization, and bounds).

In Section VI (`DeepLearningAllocation.lean`), `dnnOutputAlloc` enforces the aggregate power totals $p_{\mathrm{dl}}^{\mathrm{tot}}$ and $p_{\mathrm{ul}}^{\mathrm{tot}}$ (`sum_dl_dnnOutputAlloc`, `sum_ul_dnnOutputAlloc`), which implies `C2` and `C3` when $0 \le p_{\mathrm{ul}}^{\mathrm{tot}} \le \min(P_{\mathrm{ul},un}, P_{\mathrm{ul},mu})$ and $0 \le p_{\mathrm{dl}}^{\mathrm{tot}} \le \min(P_{\mathrm{dl},un}, P_{\mathrm{dl},mu}, P_{\mathrm{dl}})$ (`satisfiesC2_dnnOutputAlloc_of_le`, `satisfiesC3_dnnOutputAlloc_of_le`), and sharp counterexamples (`not_satisfiesC2_dnnOutputAlloc_of_lt`, `not_satisfiesC3_dnnOutputAlloc_of_lt`) show that exceeding those per-user or per-mode bounds can violate `C2` or `C3`.

---

## Verification

All checks pass on a single frozen commit with zero `sorry`s and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2203_04547
lake exe axioms --module Papers.arxiv_2203_04547
```

## Formalization Notes

### Formalization Errata and Statement Notes (`arXiv:2203.04547v1`)

All findings below concern compiled claims in `JUAM.tex` (`arXiv:2203.04547v1`) relative to the paper's own standing assumptions (`Papers.arxiv_2203_04547.StandingHypotheses`, whose joint non-vacuity on a concrete inhomogeneous distributed system is verified in `Papers.arxiv_2203_04547.standingHypotheses_nonvacuous`). Every refutation theorem below is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Zero-Forcing Precoder Expected Norm and Power Normalization (Eqs. (11)–(12), `JUAM.tex:634-658`)

* **Source claim**: `JUAM.tex:634-650` (Eq. (11)) evaluates the expected squared norm of the unnormalized multicast ZF precoding direction $\hat{\mathbf{a}}_m^{\mathrm{ZF}} = [\hat{\mathbf{Q}}(\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}})^{-1}]_{U+m}$ as $((NL - M - U)\upsilon_m)^{-1}$, and `JUAM.tex:652-657` (Eq. (12)) defines the normalized multicast ZF precoder with prefactor $\sqrt{A q_{\mathrm{dl},m} \upsilon_m}$ ($A = NL - M - U$), asserting average transmit power $\mathbb{E}[\|\mathbf{w}_m^{\mathrm{ZF}}\|^2] = q_{\mathrm{dl},m}$ (with the corresponding unicast formula substituting $p_{\mathrm{dl},u}$ and $\theta_u$).
* **Discrepancy**: Even in the RAU-homogeneous regime where $\lambda_{n,u} = \theta_u / N$ and $\mu_{n,m} = \upsilon_m / N$ are constant across the $N$ RAUs, the rows of $\hat{\mathbf{Q}} \in \mathbb{C}^{NL \times (U+M)}$ are i.i.d. $\mathcal{CN}(\mathbf{0}, \mathrm{diag}(\theta / N, \upsilon / N))$, not $\mathcal{CN}(\mathbf{0}, \mathrm{diag}(\theta, \upsilon))$. The derivation in `JUAM.tex:639-650` substitutes the total RAU sum $\upsilon_m = \sum_{n=1}^N \mu_{n,m}$ in place of the per-entry column variance $\upsilon_m / N$, omitting a factor of $N$ in the numerator (and `JUAM.tex:639-646` also writes a dimensionally transposed matrix trace $\mathrm{tr}(\hat{\mathbf{Q}}^{\mathrm{H}} ((\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}})^{-1})^{\mathrm{H}} (\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}})^{-1}\hat{\mathbf{Q}})$ instead of $\mathrm{tr}((\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}})^{-1}\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}}(\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}})^{-1})$). By the exact complex Wishart inverse diagonal expectation, the true expected squared norm is
  $$\mathbb{E}\!\left[\|\hat{\mathbf{a}}_m^{\mathrm{ZF}}\|_2^2\right] = \frac{N}{(NL - M - U)\upsilon_m}, \qquad \mathbb{E}\!\left[\|\hat{\mathbf{a}}_u^{\mathrm{ZF}}\|_2^2\right] = \frac{N}{(NL - M - U)\theta_u},$$
  so the literal Eq. (12) precoder delivers expected transmit power $N q_{\mathrm{dl},m} > q_{\mathrm{dl},m}$ whenever $N \ge 2$.
* **Verified refutations and sharp exact results**:
  * Refutation of Eq. (11): `Papers.arxiv_2203_04547.disproof_eq11_zfNorm` (`ZFWishart.lean`).
  * Refutation of literal Eq. (12) power constraint: `Papers.arxiv_2203_04547.disproof_eq12_zfLiteralPower` (`ZFWishart.lean`).
  * Exact RAU-homogeneous Wishart inverse norms and Eq. (8)-normalized power: `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastPrecodeDir_zf_of_homogeneous`, `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastPrecodeDir_zf_of_homogeneous`, `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastPrecode_zf_of_homogeneous`, and `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastPrecode_zf_of_homogeneous` (`ZFWishart.lean`).

---

### 2. MMSE Regularization Matrix, Expected Norm, and Power Normalization (Eqs. (13)–(14), `JUAM.tex:660-693`)

* **Source claim**: `JUAM.tex:660-683` (Eq. (13)) defines $\hat{\mathbf{a}}_m^{\mathrm{MMSE}} = [\hat{\mathbf{Q}}(\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}} + \sigma_{\mathrm{dl}}^2 \otimes \mathbf{I}_{NL})^{-1}]_{U+m}$, claims $\mathbb{E}[\|\hat{\mathbf{a}}_m^{\mathrm{MMSE}}\|_2^2] = (A \upsilon_m + \sigma_{\mathrm{dl}}^2)^{-2} A \upsilon_m$, and `JUAM.tex:685-693` (Eq. (14)) normalizes $\mathbf{w}_m^{\mathrm{MMSE}}$ by $\sqrt{q_{\mathrm{dl},m}(A\upsilon_m + \sigma_{\mathrm{dl}}^2)^2 / (A\upsilon_m)}$.
* **Discrepancy**:
  1. *Dimensional mismatch*: `JUAM.tex:663, 674, 677, 691, 1453, 1562` write $\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}} + \sigma_{\mathrm{dl}}^2 \otimes \mathbf{I}_{NL}$, adding an $(U+M)\times(U+M)$ Gram matrix to an $NL \times NL$ scaled identity (which is ill-typed whenever $NL \neq M + U$). The formalization uses the intended $(U+M)\times(U+M)$ Tikhonov regularization $\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}} + \sigma_{\mathrm{dl}}^2 \mathbf{I}_{U+M}$ (`Papers.arxiv_2203_04547.precodeDirMMSE`).
  2. *False closed-form norm and power*: Even under this well-typed $(U+M)\times(U+M)$ regularization, Eqs. (13) and (14) are mathematically false. `JUAM.tex:680-682` pulls out $(A\upsilon_m + \sigma_{\mathrm{dl}}^2)^{-2}$ as if $\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}} = A \operatorname{diag}(\theta, \upsilon)$ deterministically and then evaluates $\operatorname{tr}(\hat{\mathbf{Q}}^{\mathrm{H}}\hat{\mathbf{Q}})$ inconsistently. Using the exact positive-semidefinite bound $\|\hat{\mathbf{a}}_m^{\mathrm{MMSE}}\|_2^2 \le \sigma_{\mathrm{dl}}^{-4} \|\hat{\mathbf{t}}_m\|_2^2$ (`Papers.arxiv_2203_04547.sqNorm₂_precodeDirMMSE_le`), on a valid configuration with $N = 2$, $L = 3$, $U = 1$, $M = 1$, $A = 4$, $\sigma_{\mathrm{dl}}^2 = 100$, $\upsilon_0 = 1$, the true expectation $\mathbb{E}[\|\hat{\mathbf{a}}_0^{\mathrm{MMSE}}\|_2^2]$ is strictly smaller than $(A \upsilon_0 + \sigma_{\mathrm{dl}}^2)^{-2} A \upsilon_0$, and the literal Eq. (14) precoder transmits strictly less than $q_{\mathrm{dl},0}$ in expectation.
* **Verified refutations and Eq. (8) normalization**:
  * Refutation of Eq. (13): `Papers.arxiv_2203_04547.disproof_eq13_mmseNorm` (`Precoding.lean`).
  * Refutation of literal Eq. (14) power constraint: `Papers.arxiv_2203_04547.disproof_eq14_mmseLiteralPower` (`Precoding.lean`).
  * Exact Eq. (8)-normalized MMSE power satisfaction: `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastPrecode_mmse` and `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastPrecode_mmse` (`Precoding.lean`).

---

### 3. Theorem 1 Closed-Form SINR Expressions (Eqs. (20)–(21), `JUAM.tex:786-825`, Appendix A `JUAM.tex:1431-1729`)

* **Source claim**: Theorem 1 (`JUAM.tex:804-825`, Eqs. (20)–(21)) asserts that for all $\mathrm{pre} \in \{\mathrm{MRT}, \mathrm{ZF}, \mathrm{MMSE}\}$, the downlink UatF SINRs equal
  $$\mathrm{SINR}_{k,un}^{\mathrm{pre}} = \frac{J p_{\mathrm{dl},k}\theta_k}{\sigma_{\mathrm{dl}}^2 + \frac{1}{NL}\left(\sum_{u=1}^U p_{\mathrm{dl},u} + \sum_{r=1}^M q_{\mathrm{dl},r}\right)\sum_{n=1}^N \beta_{n,k}},$$
  $$\mathrm{SINR}_{m,k,mu}^{\mathrm{pre}} = \frac{J q_{\mathrm{dl},m}\zeta_{m,k}}{\sigma_{\mathrm{dl}}^2 + \frac{1}{NL}\left(\sum_{u=1}^U p_{\mathrm{dl},u} + \sum_{r=1}^M q_{\mathrm{dl},r}\right)\sum_{n=1}^N \eta_{n,m,k}},$$
  with $J = L$ (MRT), $J = NL - M - U$ (ZF), and $J = (NL)^2/(NL - M - U)$ (MMSE).
* **Discrepancy**: Theorem 1 is false for **all three precoding schemes** under both the Eq. (8) average-power normalization and the literal Eqs. (12)/(14) precoders:
  1. **MRT ($J = L$)**:
     * Even under RAU-homogeneous fading, the true exact finite-$(N, L)$ UatF SINR denominators contain $\frac{1}{N} p_{\mathrm{dl},u} \sum_n \beta_{n,k}$ rather than $\frac{1}{NL} p_{\mathrm{dl},u} \sum_n \beta_{n,k}$, missing a factor of $L$ in every multi-user and self-interference variance term whenever $L \ge 2$ (`disproof_theorem1_eq20_mrt`, `disproof_theorem1_eq21_mrt_missingL`). In general RAU-inhomogeneous systems, the interference terms are additionally weighted by $\lambda_{n,u}/\theta_u$ and $\mu_{n,r}/\upsilon_r$ rather than $\frac{1}{N}$.
     * For multicast MRT even when $L = 1$, Appendix A (`JUAM.tex:1714-1727`) evaluates $\left(\sum_{n=1}^N \sqrt{\xi_{n,m,k}\mu_{n,m}}\right)^2 / \upsilon_m$ as $\zeta_{m,k} = \sum_{n=1}^N \xi_{n,m,k}$, which holds only when $(\xi_{n,m,k})_n$ and $(\mu_{n,m})_n$ are proportional across RAUs $n$ and fails strictly by Cauchy–Schwarz otherwise (`disproof_theorem1_eq21_mrt_inhomogeneous`).
  2. **ZF ($J = NL - M - U$)**:
     * Under Eq. (8) average-power normalization (`unicastSINR .zf`, `multicastSINR .zf`), the exact RAU-homogeneous Wishart signal numerator carries a $1/N$ factor relative to Theorem 1 (`(NL - M - U)/N` instead of `NL - M - U`), and the residual estimation-error interference multiplies total power by $b_k - d_{U,k}$ rather than $b_k / L$ (corresponding to $N(\beta_{n,k} - \lambda_{n,k})$ vs $\beta_{n,k}/L$ when $b_k = \frac{1}{N}\sum_n \beta_{n,k}$). Under the literal Eq. (12) precoder (`unicastSINRZFLit`, `multicastSINRZFLit`), the signal numerator matches $NL - M - U$ only at the cost of transmitting $N$ times the stated downlink power, inflating the interference term by $N$ (`disproof_theorem1_eq20_zf`, `disproof_theorem1_eq20_zfLit`, `disproof_theorem1_eq21_zf`, `disproof_theorem1_eq21_zfLit`).
  3. **MMSE ($J = (NL)^2 / (NL - M - U)$)**:
     * By Cauchy–Schwarz (`uatfUnicastSINR_le_cauchySchwarz`, `uatfMulticastSINR_le_cauchySchwarz`), any Eq. (8)-normalized precoder satisfies $\mathrm{SINR}_{k,un} \le \frac{p_{\mathrm{dl},k}}{\sigma_{\mathrm{dl}}^2} \mathbb{E}[\|\mathbf{c}_k\|_2^2] = \frac{NL p_{\mathrm{dl},k}}{\sigma_{\mathrm{dl}}^2}\bar{\beta}_k$, whereas the claimed MMSE gain factor $(NL)^2/(NL - M - U)$ strictly exceeds $NL$ whenever $M + U > 0$. In the low-SNR / large-$\sigma_{\mathrm{dl}}^2$ regime, both Eq. (8)-normalized MMSE and literal Eq. (14) MMSE are strictly below Theorem 1's formulas (`disproof_theorem1_eq20_mmse`, `disproof_theorem1_eq20_mmseLit`, `disproof_theorem1_eq21_mmse`, `disproof_theorem1_eq21_mmseLit`). Appendix A (`JUAM.tex:1499, 1502-1520`) also attempts to apply an asymptotic $M \to \infty$ almost-sure trace limit (from the referenced random-matrix lemma in Appendix A) as an exact finite-$(N, L)$ identity.
* **Verified refutations and exact finite-`(N, L)` replacements**:
  * MRT refutations (`Theorem1Disproof.lean`): `Papers.arxiv_2203_04547.disproof_theorem1_eq20_mrt`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_mrt_missingL`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_mrt_inhomogeneous`.
  * ZF refutations (`Theorem1Disproof.lean`): `Papers.arxiv_2203_04547.disproof_theorem1_eq20_zf`, `Papers.arxiv_2203_04547.disproof_theorem1_eq20_zfLit`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_zf`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_zfLit`.
  * MMSE refutations (`Theorem1Disproof.lean`): `Papers.arxiv_2203_04547.disproof_theorem1_eq20_mmse`, `Papers.arxiv_2203_04547.disproof_theorem1_eq20_mmseLit`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_mmse`, `Papers.arxiv_2203_04547.disproof_theorem1_eq21_mmseLit`.
  * Exact finite-`(N, L)` MRT theorems (`ExactMRTSINR.lean`): `Papers.arxiv_2203_04547.unicastSINR_mrt_eq` and `Papers.arxiv_2203_04547.multicastSINR_mrt_eq`.
  * Exact RAU-homogeneous ZF theorems (`Theorem1Disproof.lean`): `Papers.arxiv_2203_04547.unicastSINR_zf_eq_of_homogeneous`, `Papers.arxiv_2203_04547.unicastSINRZFLit_eq_of_homogeneous`, `Papers.arxiv_2203_04547.multicastSINR_zf_eq_of_singleton_homogeneous`, `Papers.arxiv_2203_04547.multicastSINRZFLit_eq_of_singleton_homogeneous`.
* **Additional Appendix A typographic slips**:
  * `JUAM.tex:1607-1609` introduces undefined symbols $\mathcal{I}_{gj,m,k}$ and $\mathcal{I}_{gn,m,k}$.
  * `JUAM.tex:1636` writes $q_{\mathrm{dl}}$ without the multicast group index $r$ ($q_{\mathrm{dl},r}$).
  * `JUAM.tex:1661, 1672` writes $\sigma_{\mathrm{ul}}^2 \mathbf{I}_{NL}$ inside a scalar denominator.

---

### 4. Optimal Pilot Sequence Length Claim Under `C5` (`JUAM.tex:907-909` and `JUAM.tex:1035-1039`)

* **Source claim**: Under constraint `C5` ($\tau \in \{M + U, \dots, T\}$), `JUAM.tex:907-909` states: *"According to the discussion about the pilot sequence length in Section II, we can give the optimal value of C5 is $\tau^* = M + U$."* Section VI (`JUAM.tex:1035-1040`) similarly substitutes $\tau = M + U$ inside the pre-log factor $(1 - (M+U)/T^*)$.
* **Discrepancy**: Increasing $\tau$ reduces the pre-log factor $(1 - \tau / T)$ linearly, while increasing the effective pilot SNR $\tau p_{\mathrm{ul},u}$ and $\tau q_{\mathrm{ul},m,k}$ inside the LMMSE variance parameters $\lambda_{n,u}$, $\xi_{n,m,k}$, and $\mu_{n,m}$. Whenever $T$ is sufficiently large relative to $M + U$ and uplink pilot powers are below saturation, the resulting SINR gain strictly outweighs the pre-log penalty in **both** the multicast max-min objective $f_1$ (`mmfObjective`) and the unicast average SE objective $f_2$ (`aseObjective`). On a concrete valid MRT system ($N = 2$, $L = 2$, $U = 1$, $M = 1$, $T = 1000$, satisfying `Papers.arxiv_2203_04547.MoopStandingHypotheses` and `StandingHypotheses` for every feasible allocation, with feasible $\tau = M + U = 2$ allocations guaranteed to exist), replacing $\tau = 2$ by $\tau = 4$ in **every** feasible allocation with $\tau = M + U$ preserves feasibility under `C1`–`C5` and strictly increases both $f_1$ and $f_2$. Thus no $\tau = M + U$ allocation is Pareto efficient or optimal for either objective.
* **Verified refutation**: `Papers.arxiv_2203_04547.disproof_optimalPilotLength` (`MultiobjectiveOptimization.lean`).

---

### 5. Additional Notation and Figure Label Slips in `JUAM.tex`

* **`JUAM.tex:456`**: Writes $\mathbf{f}_u$ instead of $\mathbf{c}_u$ immediately before Eq. (4).
* **`JUAM.tex:524` (Eq. (6))**: In the denominator of $\mu_{n,m}$, writes $q_{\mathrm{ul},m,k}$ as a typographical slip for the summation dummy variable $q_{\mathrm{ul},m,j}$ (already written correctly on `JUAM.tex:513`). `Papers.arxiv_2203_04547.muCoeff` uses the intended summation index $j$.
* **`JUAM.tex:1031, 1043, 1058`**: Inside $\sum_{u=1}^U$, writes subscript $k$ ($\mathrm{SE}_{k,un}^{\mathrm{pre}}$, $\mathrm{SINR}_{k,un}^{\mathrm{pre}}$) instead of the summation dummy variable $u$. `dlSampleLoss` and `dlRateSumSampleLoss` (`DeepLearningAllocation.lean`) sum over `u : Fin U`.
* **`JUAM.tex:1076-1082` (`dl-eps-converted-to.pdf`, Fig. 2 (labeled `fig10` in source))**: The bottom logit node of the downlink block is drawn as $t_{U+1}$ instead of $t_{U+M}$ (`t_{M+U}`), whereas `JUAM.tex:1091-1115` explicitly splits the $K = 2U + M + \sum_{m=1}^M K_m$ logits into $1 \dots M + U$ (downlink) and $M + U + 1 \dots K$ (uplink).
