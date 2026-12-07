# Optimal Power Allocation for HARQ Schemes over Time-Correlated Nakagami-m Fading Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2209.14768v1` (`power_allocation.tex`), built on `Mathlib` and `TauCeti` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in *Optimal Power Allocation for HARQ Schemes over Time-Correlated Nakagami-m Fading Channels* (`arXiv:2209.14768v1`, `power_allocation.tex`) during formalization.

### 1. Implicit Positive-Integer Fading Order $m \in \mathbb{N}_+$ in Theorems 2 and 3

- **Location**: Section 2.2, Theorem 2 (Eq. (11)); Section 2.3, Theorem 3 (Eq. (15)); Appendix A (Eq. (31)).
- **Issue**: In Section 2 (Eq. (2)), the Nakagami-$m$ fading parameter $m > 0$ is introduced as a general positive real parameter (covering standard non-integer values such as $m = 3/2$). However, the closed-form outage formulas Eq. (11), Eq. (15), and Eq. (31) expand the combined-SNR CDF as a finite nested sum
  $$1 + \frac{m^{ml}\ell(l,\rho)}{\prod_{\iota=1}^l \Omega_\iota^m P_\iota^m} \sum_{\kappa=1}^{\mathcal{K}} \sum_{\varsigma=1}^{m q_\kappa} \frac{\Phi_{\kappa\varsigma}(-\lambda_\kappa)}{(m q_\kappa - \varsigma)!(\varsigma - 1)!} y^{m q_\kappa - \varsigma} e^{-\lambda_\kappa y}.$$
  When $m \notin \mathbb{N}_+$, the upper summation limit $m q_\kappa$ and the factorials $(m q_\kappa - \varsigma)!$ are not integers, and the exact CDF $F_{Y_l}(y)$ is an incomplete Gamma integral rather than a finite polynomial-exponential sum.
- **Counterexample and formalization**:
  - [`Errata.lean`](Papers/arxiv_2209_14768/Errata.lean) constructs `erratumChannel` with $m = 3/2$, $l = 1$, $\rho = 0$, $\delta = 1$, $\Omega_1 = 1$, $P_1 = 1$, and $R = \log_2(10/9)$ (so $2^R - 1 = 1/9$). It proves that $m q_1 = 3/2 \notin \mathbb{N}$ (`erratumChannel_m_not_nat`) and that the true outage probability $p_{out,1}^{CC} = p_{out,1}^{IR,lower} = F_{\mathrm{Gamma}(3/2, 3/2)}(1/9) < 1/9$ differs strictly from the unit-residue exponential expression $1 - e^{-(3/2)(1/9)} > 1/7$ (`erratumChannel_ccOutage_ne_trunc_residue`, `erratumChannel_irOutageLower_ne_trunc_residue`).
  - [`CCOutage.lean`](Papers/arxiv_2209_14768/CCOutage.lean) (`cdf_ccLaw_eq_residue_sum`, `ccOutage_eq_residue_sum`) and [`IROutage.lean`](Papers/arxiv_2209_14768/IROutage.lean) (`irOutageLower_eq_residue_sum`) state and prove the exact residue expansions under the explicit hypothesis `(hm : ch.m = (m : ℝ))` for $m \in \mathbb{N}_+$, while the high-SNR asymptotic formulas (`ccOutageAsym`, `irOutageLowerAsym`, and their convergence theorems) are proved for all real $m > 0$.

### 2. Finite Multi-Index Summation in Eq. (8)

- **Location**: Section 2.1, Eq. (8).
- **Issue**: In Eq. (8), the inner sum over tuples $(n_1, \dots, n_l) \in \mathbb{N}^l$ with $n_1 + \dots + n_l = t$ is printed with an $\infty$ superscript ($\sum_{n_1 + \dots + n_l = t}^\infty$), even though the summand set is finite (`natFunSumEq l t`).
- **Formalization**: Formalized cleanly over `(Fin l → ℕ)` and the finite slice `natFunSumEq l t` in [`TypeIOutage.lean`](Papers/arxiv_2209_14768/TypeIOutage.lean).

## Source & Attribution

- **Title**: *Optimal Power Allocation for HARQ Schemes over Time-Correlated Nakagami-m Fading Channels*
- **Author(s)**: Zheng Shi, Shaodan Ma, Fen Hou, Kam-Weng Tam, Yik-Chung Wu
- **Copyright**: Copyright © 2022 Zheng Shi, Shaodan Ma, Fen Hou, Kam-Weng Tam, Yik-Chung Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14768 (`arXiv:2209.14768v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live inside `namespace Papers.arxiv_2209_14768` and are re-exported by [`Papers/arxiv-2209.14768.lean`](Papers/arxiv_2209_14768/):

| Module | Mathematical Content |
|:--- |:--- |
| [`ChannelModel.lean`](Papers/arxiv_2209_14768/ChannelModel.lean) | Baseband received signal model (Eq. (1)), time-correlated Nakagami-$m$ fading parameters (`NakagamiChannel`), exponential correlation matrix ${\bf E}$ (`corrMatrix`, `posDef_corrMatrix`, `det_corrMatrix`), joint amplitude law (`jointMeasure`), and joint PDF (Eq. (2), `jointPDFReal`, `jointMeasure_eq_withDensity`). |
| [`TypeIOutage.lean`](Papers/arxiv_2209_14768/TypeIOutage.lean) | Joint CDF infinite-series expansion (Lemma 1, Eq. (4)–(6)), exact and finite-order truncated Type I HARQ outage probabilities with exponential error decay (Eq. (3), Eq. (7), Eq. (8)), and high-SNR asymptotic outage formula (Theorem 1, Eq. (9)). |
| [`CCLaw.lean`](Papers/arxiv_2209_14768/CCLaw.lean) | Combined SNR $Y_l = \sum_{\iota=1}^l P_\iota |h_\iota|^2$ (`ccSum`, `ccLaw`), spectral matrix ${\bf M} = {\bf F}^{1/2} {\bf E} {\bf F}^{1/2}$ (`ccCovMatrix`), moment generating function (Eq. (27)–(28), `mgf_ccSum`, `mgf_ccSum_eq_prod_poles`), independent-Gamma and hypoexponential spectral decompositions (`ccLaw_eq_map_sum_gamma`, `ccLaw_eq_hypoexponential`), and atomlessness (`nullSingletonClass_ccLaw`). |
| [`CCOutage.lean`](Papers/arxiv_2209_14768/CCOutage.lean) | Exact partial-fraction / residue expansion for $p_{out,l}^{CC}$ at integer fading orders $m \in \mathbb{N}_+$ (Theorem 2, Eq. (11), Eq. (31)) and high-SNR asymptotic outage formula for all real $m > 0$ (Eq. (12), Eq. (34)). |
| [`IROutage.lean`](Papers/arxiv_2209_14768/IROutage.lean) | HARQ-IR accumulated mutual information (Eq. (13)), Jensen lower bound $p_{out,l}^{IR,lower} \le p_{out,l}^{IR}$ (Eq. (14)), exact residue and high-SNR asymptotic formulas for $p_{out,l}^{IR,lower}$ (Theorem 3, Eq. (15), Eq. (16)), Section 2–3 asymptotic bridges, and Section 4 benchmark witness. |
| [`PowerAllocation.lean`](Papers/arxiv_2209_14768/PowerAllocation.lean) | Unified asymptotic outage model (Eq. (18)–(19)), outage-limited average power minimization (Eq. (17)), KKT conditions (Eq. (20)–(23)), closed-form optimal round powers $P_n^*$ and minimal average total power $\bar{P}^*$, and global optimality and uniqueness (Theorem 4, Eq. (24)–(26), Appendix B). |
| [`Errata.lean`](Papers/arxiv_2209_14768/Errata.lean) | Explicit non-integer fading order ($m = 3/2$) counterexample documenting the implicit $m \in \mathbb{N}_+$ requirement in Theorems 2 and 3 (`erratumChannel`, `erratumChannel_m_not_nat`, `erratumChannel_ccOutage_ne_trunc_residue`, `erratumChannel_irOutageLower_ne_trunc_residue`). |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2209.14768v1`) | Lean 4 Declarations (`Papers.arxiv_2209_14768`) |
|:--- |:--- |
| Section 2, Eq. (1) | `HarqScheme`, `receivedSignal`, `norm_sq_signal_component` |
| Section 2, Eq. (2) | `NakagamiChannel`, `NakagamiChannel.corrFactor`, `NakagamiChannel.corrMatrix`, `NakagamiChannel.jointMeasure`, `NakagamiChannel.jointPDFReal`, `NakagamiChannel.jointMeasure_eq_withDensity` |
| Section 2.1, Eq. (3) | `mutualInfo`, `mutualInfo_lt_iff`, `NakagamiChannel.typeIOutage`, `NakagamiChannel.typeIOutage_eq_jointCDF` |
| Section 2.1, Lemma 1, Eq. (4)–(6) | `NakagamiChannel.typeIWeight`, `NakagamiChannel.tsum_typeIWeight`, `NakagamiChannel.indepNakagamiJointCDF`, `NakagamiChannel.jointCDF_eq_tsum` |
| Section 2.1, Eq. (7)–(8) | `NakagamiChannel.typeIOutage_eq_tsum`, `NakagamiChannel.typeIOutageTrunc`, `NakagamiChannel.exists_exp_decay_typeIOutageTrunc` |
| Section 2.1, Theorem 1, Eq. (9) | `NakagamiChannel.typeIOutageAsym`, `NakagamiChannel.tendsto_typeIOutage_div_typeIOutageAsym`, `NakagamiChannel.isLittleO_typeIOutage_sub_typeIOutageAsym` |
| Section 2.2, Eq. (10) | `ccSum`, `NakagamiChannel.ccLaw`, `NakagamiChannel.ccOutage`, `NakagamiChannel.ccOutage_eq_cdf` |
| Section 2.2, Theorem 2, Eq. (11)–(12) & Appendix A | `NakagamiChannel.ccCovMatrix`, `NakagamiChannel.mgf_ccSum`, `NakagamiChannel.ccLaw_eq_hypoexponential`, `NakagamiChannel.ccPoleAuxPhi`, `NakagamiChannel.cdf_ccLaw_eq_residue_sum`, `NakagamiChannel.ccOutage_eq_residue_sum`, `NakagamiChannel.ccOutageAsym`, `NakagamiChannel.isLittleO_ccOutage_sub_ccOutageAsym`, `NakagamiChannel.tendsto_ccOutage_div_ccOutageAsym` |
| Section 2.3, Eq. (13)–(14) | `irMutualInfoSum`, `NakagamiChannel.irOutage`, `NakagamiChannel.irOutageLower`, `NakagamiChannel.irOutageLower_le_irOutage`, `NakagamiChannel.irOutageLower_eq_cdf_ccLaw` |
| Section 2.3, Theorem 3, Eq. (15)–(16) | `NakagamiChannel.irOutageLower_eq_residue_sum`, `NakagamiChannel.irOutageLowerAsym`, `NakagamiChannel.isLittleO_irOutageLower_sub_irOutageLowerAsym`, `NakagamiChannel.tendsto_irOutageLower_div_irOutageLowerAsym` |
| Section 3, Eq. (17)–(23) | `asymOutageCoeff`, `asymOutage`, `asymOutage_typeI_eq`, `asymOutage_cc_eq`, `asymOutage_ir_eq`, `avgTotalPower`, `avgTotalPower_def`, `powerLagrangian`, `hasDerivAt_powerLagrangian_optPower`, `kkt2_optPower`, `kkt3_optPower` |
| Section 3, Theorem 4, Eq. (24)–(26) & Appendix B | `optPowerLast`, `optPower`, `optAvgPower`, `optMultiplier`, `optPower_pos`, `optPower_last_eq`, `optPower_recur`, `optPower_outage_eq`, `optPower_feasible`, `avgTotalPower_optPower`, `optPower_optimal`, `optPower_unique` |
| Section 4, Fig. 1 | `benchmarkChannel`, `benchmark_joint_hypotheses` |

## Scope & Verification Notes

- Every definition, lemma, and theorem is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Section 4 presents Monte Carlo simulation curves (Fig. 1–Fig. 3); the analytical formulas plotted in Section 4 are instantiated and verified on the Section 4 system parameters ($L = 2, m = 2, \rho = 0.5, \Omega = 1, \delta = 1, R = 2, \varepsilon = 10^{-6}$) in `benchmarkChannel` and `benchmark_joint_hypotheses`.
- Theorems 2 and 3 (Eq. (11), Eq. (15)) require positive integer fading order $m \in \mathbb{N}_+$; see `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2209_14768/Errata.lean).
