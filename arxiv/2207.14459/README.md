# Formalization of `arXiv:2207.14459v1` (*Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus ML receivers*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus ML receivers*
- **Authors**: Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, Xuan-Nam Tran
- **arXiv Version**: [`arXiv:2207.14459v1`](https://arxiv.org/abs/2207.14459) (`cs.IT`, `eess.SP`, `math.IT`, `2022-07-28`; source file: `MCIK_SC.tex`)
- **Umbrella Module**: `Papers.arxiv_2207_14459` ([`Papers/arxiv_2207_14459.lean`](Papers/arxiv_2207_14459/))
- **Namespace**: `Papers.arxiv_2207_14459`

## Formalization Notes

Source file: `MCIK_SC.tex` (`arXiv:2207.14459v1`).

All three items below are minor, repairable misstatements in intermediate proof steps of Theorems 1
and 3; every theorem statement and asymptotic conclusion in the paper holds as stated.

1. **Monotonicity of $\beta_1(L)$ in the proof of Theorem 1** (`MCIK_SC.tex:597-598`,
   `arXiv:2207.14459v1`):
   - **Compiled claim**: In the proof of Theorem 1, the paper states that
     $\beta_1 = 3(\eta p_1 + m)(N - K)/(\xi \Omega)$ *"decreases when increasing $L$ due to
     $\Omega = 1 + 3^{L+1}/4^L$."*
   - **Note**: Because $\Omega(L) = 1 + 3 (3/4)^L$ is strictly *decreasing* in $L$ and
     appears in the denominator of $\beta_1(L)$, the prefactor $\beta_1(L)$ is strictly
     *increasing* in $L$ whenever $1 \le K < N$ and $M \ge 2$.
   - **Formalized counterexample**: `Papers.arxiv_2207_14459.beta1Param_strictMono` and concrete
     witness `Papers.arxiv_2207_14459.beta1Param_lt_succ_example`
     ($\beta_1(4, 2, 4, 1) < \beta_1(4, 2, 4, 2)$).
   - **Formalization**: Since $\Omega(L) \to 1$ as $L \to \infty$, $\beta_1(L)$ increases monotonically to
     the finite positive limit $3(\eta p_1 + m)(N - K)/\xi$ (and is therefore bounded above). All
     three conclusions of Theorem 1 follow without change (`theorem1_bpsk_coding_gain_tendsto`,
     `theorem1_ge_four_coding_gain_tendsto_zero`, `theorem1_ge_eight_eta1_tendsto_zero`).

2. **Lower bound $1 < \eta_1$ in the $M \ge 4$ case of the proof of Theorem 1**
   (`MCIK_SC.tex:604`, `arXiv:2207.14459v1`):
   - **Compiled claim**: In the proof of Theorem 1 for $M \ge 4$, the paper writes *"we obtain
     $\lambda_1 \le 1$, thus $1 < \eta_1 \le 1 + \beta_1$."*
   - **Note**: The inequality $1 < \eta_1$ does not hold in general for $M \ge 4$; indeed,
     for $M \ge 8$ Theorem 1 itself proves $\lim_{L \to \infty} \eta_1 = 0$, so $\eta_1 < 1$ for
     all sufficiently large $L$. The intended quantity bounded above $1$ is $1 + \eta_1$ (the
     argument of $\log_{10}(1 + \eta_1)$ in Eq. (22)).
   - **Formalized counterexample**: `Papers.arxiv_2207_14459.exists_eta1Param_lt_one_ge_four`
     ($\exists L \ge 1,\; \eta_1(4, 2, 8, L) < 1$).
   - **Formalization**: Using $\eta_1(L) / \lambda_1^L \to c > 0$ with $0 < \lambda_1 \le 1$, we have
     $1 < 1 + \eta_1(L) \le 1 + C$ for a constant $C > 0$, whence
     $\Delta_1(L) = \frac{10}{L}\log_{10}(1 + \eta_1(L)) \to 0$ as $L \to \infty$
     (`theorem1_ge_four_coding_gain_tendsto_zero`).

3. **Monotonicity of $\beta_2(L)$ in the proof of Theorem 3** (`MCIK_SC.tex:714-715`,
   `arXiv:2207.14459v1`):
   - **Compiled claim**: In the proof of Theorem 3, the paper states that
     $\beta_2 = 6(\eta p_1 + m)(N - K)/(\xi \Omega (2 + N/K))$ *"is a decreasing function of $L$."*
   - **Note**: As in item 1, $\Omega(L) = 1 + 3(3/4)^L$ is strictly decreasing in the
     denominator, so $\beta_2(L)$ is strictly *increasing* in $L$ whenever $1 \le K < N$ and
     $M \ge 2$.
   - **Formalized counterexample**: `Papers.arxiv_2207_14459.beta2Param_strictMono` and concrete
     witness `Papers.arxiv_2207_14459.beta2Param_lt_succ_example`
     ($\beta_2(4, 2, 4, 1) < \beta_2(4, 2, 4, 2)$).
   - **Formalization**: Because $\Omega(L) \to 1$, $\beta_2(L)$ converges to the finite positive limit
     $6(\eta p_1 + m)(N - K)/(\xi (2 + N/K))$ as $L \to \infty$, and all conclusions of Theorem 3
     hold unchanged (`theorem3_ge_four_eta2_tendsto_zero`, `theorem3_ge_four_delta2_tendsto_zero`,
     `theorem3_bpsk_coding_gain_tendsto`, `theorem3_bpsk_limit_lt_theorem1_limit`).

## Source & Attribution

- **Source Work**: Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, and Xuan-Nam Tran, *"Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus ML receivers"*, [`arXiv:2207.14459v1`](https://arxiv.org/abs/2207.14459) (`2022-07-28`, source files in the source archive).
- **Copyright**: Copyright © 2022 Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, and Xuan-Nam Tran (retained by the original authors/copyright holders under the source license; no separate copyright line appears in `MCIK_SC.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (full legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Both the source preprint and this adapted Lean 4 formalization are provided without warranties or representations of any kind (see Section 5 of the [`CC BY 4.0 legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2207_14459.lean` and `Papers/arxiv_2207_14459/*.lean`) and companion documentation (`README.md`) are an AI-generated adapted work created from the source preprint by translating its system model, probability distribution and moment generating function derivations, bit error rate expressions, and asymptotic theorems into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, Xuan-Nam Tran, or any copyright holder is implied.

## Scope

All probabilistic derivations in this formalization are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability carriers — specifically `ProbabilityTheory.mgf`, `ProbabilityTheory.expMeasure`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.cdf`, `TauCeti.Probability.properComplexGaussianMeasure`, `TauCeti.Probability.noncentralChiSquaredMeasure`, `TauCeti.orderStatistic`, and the paper-independent exponential-maximum leaf `PaperLib.Probability.Distributions.ExponentialMax`.

- **Section II (MCIK-OFDM-SC System Model & Post-Combining Detection)**: sub-carrier clustering, bit allocation ($p_1 = \lfloor \log_2 \binom{N}{K} \rfloor$, $p_2 = K \log_2 M$, $p = p_1 + p_2$), active index sets $\theta \subseteq \mathrm{Fin}\, N$ of cardinality $K$, $M$-PSK constellations in $\mathbb{C}$, frequency-domain SIMO received vectors $\mathbf{y}_l = \mathbf{H}_l \mathbf{x} + \mathbf{n}_l$ (Eq. (1)), imperfect CSI decomposition $\hat{h}_l(\alpha) = h_l(\alpha) - e_l(\alpha)$ (Eq. (2)), selection combining $l^* = \arg\max_l \lvert \hat{h}_l(\alpha) \rvert^2$ and post-combining output $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$ (Eq. (3)), post-combining ML and two-step GD detectors (Eq. (4)), and detector complexities $\mathcal{C}_{\mathrm{ML-SC}} = N + 2 C M^K$ and $\mathcal{C}_{\mathrm{GD-SC}} = 2N + 2KM$ (Section IV-A, Remark 3).
- **Section III & Appendices A–B (BER Framework, Order-Statistics Law, Lemma 1, Lemma 2, and Closed-Form BERs)**: the generalized BER framework (Eqs. (5)–(8), Remarks 1–2); order-statistics law `ProbabilityTheory.exponentialMaxMeasure` for the maximum of $L$ i.i.d. Rayleigh fading branch powers (Appendix A, Eqs. (32)–(33)), Lemma 1 (Section III, Eq. (9), proved from Eq. (31) in Appendix A) proved as an expectation on arbitrary probability spaces; Subsection III-A ML two-subcarrier sum MGF $\mathcal{M}_{\hat{\nu}_\Sigma}(s) = \mathcal{M}_{\hat{\nu}}(s)^2$, exact expectation of the instantaneous ML IEP (Eq. (10) → Eq. (11)), and average ML BER (Eq. (12)); Subsection III-B and Appendix B phase-rotation circular symmetry (Eq. (14)), noncentral $\chi_2^2(\lambda)$ law via `TauCeti.Probability.noncentralChiSquaredMeasure` (Appendix B, Eqs. (34)–(35)), Lemma 2 (Section III-B, Eq. (16)), iterated-expectation true-channel gain MGF (Eqs. (15) and (17)), SC branch error independence, exact average GD IEP (Eq. (13) → Eq. (18)), single-antenna invariance in $\epsilon^2$, high-SNR vanishing $\lim_{\bar{\gamma}\to\infty}\overline{P}_{I_2} = 0$ for all $\epsilon^2 \in [0, 1]$, and average GD BER (Eq. (19)), together with concrete probability-space non-vacuity witnesses.
- **Section IV & Section V (Asymptotic Analysis, Theorems 1–3, and Benchmarks)**: high-SNR diversity-order-$L$ asymptotics under perfect CSI (Section IV-A, Eqs. (20)–(21)), coding gain $\Delta_1 = \frac{10}{L}\log_{10}(1 + \eta_1)$ (Eq. (22)), large-$L$ dominance (Eq. (23)), and Theorem 1 ($M = 2$, $M \ge 4$, $M \ge 8$); fixed CSI uncertainty error floors (Section IV-B, Eqs. (24)–(25)), monotonicity in $L$ and $\epsilon^2$, and Theorem 2 (both at the floor and eventually at finite SNR); MMSE-based variable CSI uncertainty $\epsilon^2 = 1 / (1 + \gamma_0)$ (Section IV-C, Eq. (26)), high-SNR asymptotics (Eqs. (27)–(28)), strict degradation over perfect CSI, ML coding gain loss $10\log_{10}(1 + N/K)$ dB, coding gain $\Delta_2$ (Eq. (29)), large-$L$ approximation (Eq. (30)), and Theorem 3 ($M \ge 4$, $M = 2$, and $\lim_{L\to\infty}\Delta_2 < 10\log_{10}(3/2) < \lim_{L\to\infty}\Delta_1$); and Section V concrete benchmark parameter configurations (the empirical Monte Carlo curves in Figures 2–9 are numerical plots outside the formal proof scope).
- **Minor proof-step formalization notes**: Three minor repairable misstatements in intermediate steps of the proofs of Theorems 1 and 3 (`MCIK_SC.tex` lines 597–598, 604, and 714–715) are documented with formal counterexamples and repaired proofs in `## Formalization Notes`; all theorem statements hold unchanged. (Pure typographical label slips in the text, such as $\overline{P}_{I_1}$ for $\overline{P}_{I_2}$ in Eq. (18) and citing Eq. (18) instead of Eq. (12) in Section IV-B at line 621, are resolved silently.)

## Module Inventory

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers.arxiv_2207_14459`](Papers/arxiv_2207_14459/) | 143 | Umbrella module re-exporting all seven paper modules |
| [`SystemModel.lean`](Papers/arxiv_2207_14459/SystemModel.lean) | 645 | Section II MCIK-OFDM-SC system model, $M$-PSK constellations, imperfect CSI (Eq. (2)), SC branch selection (Eq. (3)), post-combining ML & GD detectors (Eq. (4)), and Section IV-A Remark 3 complexities |
| [`BerFramework.lean`](Papers/arxiv_2207_14459/BerFramework.lean) | 553 | Section III generalized BER framework (Eqs. (5)–(8), Remarks 1–2), closed-form SEP/IEP/BER definitions (Eqs. (9), (11), (12), (18), (19)), classical OFDM reduction, and $L$-monotonicity |
| [`SepMlAnalysis.lean`](Papers/arxiv_2207_14459/SepMlAnalysis.lean) | 736 | Appendix A SC order-statistics law & MGF via `PaperLib.Probability.Distributions.ExponentialMax` (Eqs. (32)–(33)), Section III Lemma 1 (Eqs. (9) and (31)), Section III-A ML sum MGF & average IEP (Eqs. (10)–(12)), and channel non-vacuity witness |
| [`GdAnalysis.lean`](Papers/arxiv_2207_14459/GdAnalysis.lean) | 798 | Section III-B & Appendix B phase rotation (Eq. (14)), noncentral $\chi_2^2(\lambda)$ law via `TauCeti.Probability.noncentralChiSquaredMeasure` (Eqs. (34)–(35)), Lemma 2 (Eq. (16)), iterated-expectation true-channel MGF (Eqs. (15) and (17)), SC error independence, average GD IEP (Eqs. (13) and (18)), $L=1$ invariance, high-SNR vanishing, and non-vacuity witness |
| [`AsymptoticPerfect.lean`](Papers/arxiv_2207_14459/AsymptoticPerfect.lean) | 1,094 | Section IV-A perfect-CSI ($\epsilon^2 = 0$) diversity-order-$L$ asymptotics (Eqs. (20)–(21)), coding gain $\Delta_1$ (Eqs. (22)–(23)), $\beta_1$ monotonicity counterexample, and Theorem 1 |
| [`AsymptoticFixed.lean`](Papers/arxiv_2207_14459/AsymptoticFixed.lean) | 504 | Section IV-B fixed CSI ($\epsilon^2 > 0$) high-SNR error floors (Eqs. (24)–(25)), $L$- and $\epsilon^2$-monotonicity, Theorem 2, and fixed-CSI benchmark |
| [`AsymptoticMmse.lean`](Papers/arxiv_2207_14459/AsymptoticMmse.lean) | 698 | Section IV-C MMSE variable CSI ($\epsilon^2 = 1/(1+\gamma_0)$, Eqs. (26)–(30)), coding gain loss, $\beta_2$ & $\eta_1$ formalization note witnesses, Theorem 3, and Section V benchmarks |
| [`PaperLib.Probability.Distributions.ExponentialMax`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/ExponentialMax.lean) | 729 | Reusable library leaf: density, CDF, order-statistic pushforward law, and exact MGF with sharp convergence threshold for $\max_{1 \le l \le L} X_l$ of i.i.d. $\mathrm{Exp}(r)$ variables |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2207_14459` unless prefixed with `ProbabilityTheory.` (from `PaperLib.Probability.Distributions.ExponentialMax`).

| Source Location (`MCIK_SC.tex`) | Mathematical Content | Lean Declarations |
|:--- |:--- |:--- |
| Section II-A (L224–275, Fig. 1, Eq. (1)) | Subcarrier clusters, bit allocation $p_1, p_2, m, p$, active index sets $\theta$, $M$-PSK constellation $\mathcal{S}$, transmit vector $\mathbf{x}$, multi-antenna channel $\mathbf{y}_l = \mathbf{H}_l\mathbf{x} + \mathbf{n}_l$, SNR $\bar{\gamma} = \varphi E_s / N_0$ | `totalSubcarriers`, `indexBits`, `modBits`, `symbolBits`, `totalBits`, `activePatternCount`, `IsActiveIndexSet`, `activeIndexSets`, `mpskSymbol`, `mpskConstellation`, `IsMcikTransmitVector`, `mcikTransmitVector`, `channelDiagMatrix`, `receivedAntennaSignal`, `powerAllocRatio`, `subCarrierSnr`, `activeSnr` |
| Section II-B (L279–348, Eqs. (2)–(4)) & Section IV-A, Remark 3 (L614–617) | Imperfect CSI $\hat{h}_l(\alpha) = h_l(\alpha) - e_l(\alpha)$, SC selection $l^* = \arg\max_l \lvert \hat{h}_l(\alpha) \rvert^2$, SC output $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$, post-combining ML and GD criteria, complexities $\mathcal{C}_{\mathrm{ML-SC}}$ and $\mathcal{C}_{\mathrm{GD-SC}}$ | `channelEstimate`, `trueChannel_eq_add_error`, `IsScSelectedBranch`, `scSelectedBranch`, `isScSelectedBranch_scSelectedBranch`, `normSq_scSelectedBranch_eq_sup'`, `scChannel`, `scChannelEstimate`, `scNoise`, `scOutputSignal`, `mlMetric`, `IsMlDetectorEstimate`, `exists_isMlDetectorEstimate`, `scSubcarrierEnergy`, `IsGdActiveIndexEstimate`, `exists_isGdActiveIndexEstimate`, `gdSymbolMetric`, `IsGdSymbolEstimate`, `exists_isGdSymbolEstimate`, `mlMetric_mcikTransmitVector_eq`, `mlScComplexity`, `gdScComplexity`, `gdScComplexity_lt_mlScComplexity` |
| Section III (L350–393, Eqs. (5)–(8); Remarks 1–2) | Generalized BER framework combining IBER and SBER, classical OFDM reduction at $K = N$, monotonicity of ML BER in $L$ | `etaParam`, `xiParam`, `rhoParam`, `psi1Param`, `psi1TildeParam`, `generalBer`, `iberApprox`, `sberBound`, `generalBerApprox`, `generalBer_eq_generalBerApprox`, `generalBer_le_generalBerApprox`, `generalBerApprox_self_zero_iep`, `berMl_self_eq_classical_ofdm`, `berGd_self_eq_classical_ofdm`, `berMl_succ_lt` |
| Section III, Lemma 1 (L394–406, Eq. (9)) & Appendix A (L898–922, Eqs. (31)–(33)) | SC estimated channel gain order-statistics law, PDF $f_{\hat{\nu}}(x)$, MGF $\mathcal{M}_{\hat{\nu}}(t)$, instantaneous & average $M$-PSK SEP $\overline{P}_M$ | `ProbabilityTheory.exponentialMaxMeasure`, `ProbabilityTheory.iIndepFun.hasLaw_sup'_expMeasure`, `ProbabilityTheory.mgf_id_exponentialMaxMeasure`, `estGainMeasure`, `cdfEstGain`, `pdfEstGain`, `mgfEstGain`, `cdf_estGainMeasure`, `exponentialMaxPDFReal_estGain_eq_pdfEstGain`, `mgf_id_estGainMeasure`, `hasLaw_scEstGain_of_iIndepFun_properComplexGaussian`, `hasLaw_normSq_scChannelEstimate_of_iIndepFun_properComplexGaussian`, `instSepMpsk`, `avgSepMpsk`, `avgSepMpsk_eq_mgfEstGain`, `lemma1_integral_instSepMpsk_eq_avgSepMpsk`, `integral_instSepMpsk_mul_pdfEstGain_Ioi` |
| Section III-A (L408–450, Eqs. (10)–(12)) | Instantaneous ML IEP $P_{I_1}$, sum MGF $\mathcal{M}_{\hat{\nu}_\Sigma}(s) = \mathcal{M}_{\hat{\nu}}^2(s)$, average ML IEP $\overline{P}_{I_1}$, ML BER $P_{b_1}$, $L = 1$ reduction | `instIepMlPair`, `instIepMl`, `mgfEstGainSum`, `IndepFun.mgf_add_estGainMeasure`, `avgIepMl`, `avgIepMl_eq_mgfEstGainSum`, `integral_instIepMlPair_eq`, `integral_instIepMl_eq_avgIepMl`, `avgIepMl_one_antenna`, `berMl`, `berMl_eq_generalBerApprox`, `berMl_eq_integral_generalBerApprox`, `exists_sepMl_channel_witness` |
| Section III-B, Lemma 2 (L452–536, Eqs. (13)–(19), Lemma 2 at Eq. (16)) & Appendix B (L924–948, Eqs. (34)–(35)) | Instantaneous GD IEP $P_{I_2}$, phase rotation & $\mathcal{CN}(0, \epsilon^2)$ circular symmetry, noncentral $\chi_2^2(\lambda)$ law & MGF $\mathcal{M}_{Z'}(t)$, Lemma 2 conditional MGF, unconditional MGF $\mathcal{M}_\nu(t)$, SC error independence, average GD IEP $\overline{P}_{I_2}$, $L = 1$ invariance, high-SNR decay, GD BER $P_{b_2}$ | `instIepGdTerm`, `instIepGd`, `normSq_rotated_channel_eq`, `complexGaussianScalarMeasure`, `complexGaussianScalarMeasure_rotation`, `noncentralGainZ`, `scaledNoncentralGainZ`, `noncentralityLambda`, `mgfScaledNoncentralZ`, `mgfCondTrueGain`, `hasLaw_scaledNoncentralGainZ`, `mgf_scaledNoncentralGainZ`, `lemma2_mgf_condTrueGain`, `mgfTrueGain`, `integral_exponentialMaxMeasure_mgfCondTrueGain`, `mgf_trueGain_of_indepFun`, `indepFun_scSelectedBranch_error`, `avgIepGd`, `avgIepGd_eq_sum_mgfTrueGain`, `integral_instIepGd_eq_avgIepGd`, `integral_instIepGd_channel_eq_avgIepGd`, `mgfTrueGain_one_antenna`, `avgIepGd_one_antenna_eq`, `avgIepGd_one_antenna_indep_epsSq`, `tendsto_avgIepGd_atTop_nhds_zero`, `berGd`, `berGd_eq_generalBerApprox`, `exists_gd_channel_witness` |
| Section IV-A, Theorem 1 (L553–618, Eqs. (20)–(23)) | Perfect CSI ($\epsilon^2 = 0$) diversity-order-$L$ asymptotics, coding gain $\Delta_1$, large-$L$ limits for $M = 2$, $M \ge 4$, $M \ge 8$, formalization note witnesses | `upsilonParam`, `omegaCapParam`, `omegaLowerParam`, `omegaLowerParam_pos`, `asympBerMlPerfect`, `asympBerGdPerfect`, `asympBerMlPerfect_lt_asympBerGdPerfect`, `tendsto_mul_pow_berMl_perfect_atTop`, `tendsto_mul_pow_berGd_perfect_atTop`, `eta1Param`, `delta1CodingGain`, `delta1CodingGain_eq_logb_rpow`, `beta1Param_strictMono`, `beta1Param_lt_succ_example`, `exists_eta1Param_lt_one_ge_four`, `tendsto_omegaLowerParam_div_omegaLowerApprox_atTop`, `tendsto_eta1Param_div_eta1Approx_atTop`, `theorem1_bpsk_coding_gain_tendsto`, `ten_mul_logb_two_bounds`, `theorem1_ge_four_coding_gain_tendsto_zero`, `theorem1_ge_eight_lambda1_bound`, `theorem1_ge_eight_eta1_tendsto_zero` |
| Section IV-B, Theorem 2 & Remark 4 (L619–657, Eqs. (24)–(25)) | Fixed CSI ($\epsilon^2 > 0$) high-SNR error floors $P_{b_1} = P_{b_2} + A_1 > P_{b_2}$, monotonicity in $L$ and $\epsilon^2$, GD superiority at high SNR | `mlIndexErrorFloorA1`, `berGdFixedFloor`, `berMlFixedFloor`, `tendsto_berMl_fixed_atTop`, `tendsto_berGd_fixed_atTop`, `berGdFixedFloor_succ_lt`, `berMlFixedFloor_succ_lt`, `berGdFixedFloor_strictMonoOn_epsSq`, `berMlFixedFloor_strictMonoOn_epsSq`, `mlIndexErrorFloorA1_pos`, `theorem2_fixed_csi_error_floor_gt`, `theorem2_eventually_berGd_lt_berMl_fixed` |
| Section IV-C, Theorem 3 & Remark 5 (L658–730, Eqs. (26)–(30)) | MMSE variable CSI ($\epsilon^2 = 1/(1 + \gamma_0)$) diversity-order-$L$ asymptotics, strict degradation vs. perfect CSI, ML coding gain loss $10\log_{10}(1 + N/K)$ dB, coding gain $\Delta_2$, large-$L$ limits for $M \ge 4$ and $M = 2$, formalization note witness | `mmseEpsSq`, `psiLowerParam`, `psiLowerParam_pos`, `asympBerMlMmse`, `asympBerGdMmse`, `asympBerMlPerfect_lt_asympBerMlMmse`, `asympBerGdPerfect_lt_asympBerGdMmse`, `tendsto_mul_pow_berMl_mmse_atTop`, `tendsto_mul_pow_berGd_mmse_atTop`, `mlMmseCodingGainLossDb`, `asympBerMlMmse_eq_mul_asympBerMlPerfect`, `mlMmseCodingGainLossDb_eq_logb_rpow`, `eta2Param`, `delta2CodingGain`, `delta2CodingGain_eq_logb_rpow`, `beta2Param_strictMono`, `beta2Param_lt_succ_example`, `tendsto_psiLowerParam_div_psiLowerApprox_atTop`, `tendsto_eta2Param_div_eta2Approx_atTop`, `theorem3_ge_four_lambda2_lt_one`, `theorem3_ge_four_eta2_tendsto_zero`, `theorem3_ge_four_delta2_tendsto_zero`, `theorem3_bpsk_coding_gain_tendsto`, `theorem3_bpsk_limit_lt_one_point_five`, `ten_mul_logb_three_halves_bounds`, `theorem3_bpsk_limit_lt_theorem1_limit` |
| Section V (L732–873) | Concrete MCIK-OFDM-SC benchmark configurations (`(4,1,4,2)`, `(4,2,4,3)`, `(2,1,2,8)`, `(4,3,4,8)`, `(4,2,8,4)`, `(4,2,2,4)` at $\epsilon^2 = 0.2$) | `benchmark_N4_K1_M4_L2`, `benchmark_N4_K2_M4_L3`, `benchmark_N2_K1_M2_L8`, `benchmark_N4_K3_M4_L8`, `benchmark_N4_K2_M8_L4`, `benchmark_N4_K2_M2_L4_fixed` |
