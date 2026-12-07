# State Amplification and Masking While Timely Updating (`arXiv:2202.11682v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the system model, renewal AoI limits, age-constrained channel capacity,
wait-and-transmit and zero-wait update policies, zero-battery and infinite-battery state
amplification and masking operational coding theorems, and analytical operating regimes from
Omur Ozel, Aylin Yener, and Sennur Ulukus,
*"State Amplification and Masking While Timely Updating"* (`arXiv:2202.11682v1`).

## Source & Attribution

- **Title**: State Amplification and Masking While Timely Updating
- **Authors**: Omur Ozel, Aylin Yener, Sennur Ulukus
- **Source**: https://arxiv.org/abs/2202.11682 (`arXiv:2202.11682v1`)
- **Copyright**: Copyright © 2022 Omur Ozel, Aylin Yener, Sennur Ulukus (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2202_11682/`,
  `Papers/arxiv_2202_11682.lean`, and the accompanying `README.md` files are an
  AI-generated formalization adapted and translated from the source preprint `arXiv:2202.11682v1`.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

1. **System Model & Renewal AoI (Section II, Figs. 1–2, Eqs. (1)–(7))**:
   - Canonical base-2 binary entropy `InformationTheory.realBinaryEntropyBits` and Bernoulli measure
     `InformationTheory.bernoulliPMF` bridges.
   - Discrete-time battery evolution $B_{t+1} = B_t + E_t - X_t$, zero-battery and
     infinite-battery energy causality, and finite-horizon energy conservation.
   - Instantaneous, peak, and time-average Age of Information (AoI), Fig. 2 cycle correspondence
     (`latestUpdateTime`, `channelInstAoI`), stationary inter-update distributions `InterUpdatePMF`
     on $\mathbb{N}_{\ge 1}$, renewal convergence of Eqs. (2)–(3) to Eq. (4) (`RenewalAoI`), and
     Hoeffding/Chernoff/strong-law concentration bounds.
   - Multi-letter Energy State Uncertainty (ESU) reduction $\Delta = \frac{1}{n} I(E^n; Y^n)$ and
     causal-state channel bridges (`PaperLib.InformationTheory.ChannelCapacity.CausalState*`).
2. **Infinite-Battery AoI, Capacity, Operational Coding, and Regions (Sections III-A–III-C,
   Theorems 1–2, Eqs. (8)–(12))**:
   - Minimum peak AoI $A_p^{\min,\infty} = 1 / q$ and minimum average AoI
     $A_a^{\min,\infty} = \frac{1}{2q} + \frac{q g_f (1 - g_f)}{2}$ achieved by
     `optimalPeriodicPMF`, global optimality, periodic rigidity, infinitely many distinct
     minimum-peak-AoI policies differing in average AoI, geometric distribution `geomInterUpdatePMF`,
     and the Gibbs maximum-entropy bound.
   - Single-letter age-constrained capacity $C(c_p, c_a, q)$, peak-only capacity
     $C(c_p, \infty, q) = H_b(\alpha)$ (with strict trade-off for $q > 1/2$ and $c_p < 2$),
     fixed-mean decomposition `fixedMeanCapacity` (vanishing for $K > 2 c_a$), and upper
     semicontinuity.
   - Complete operational save-and-transmit coding proofs for Theorem 1
     (`isInfBatteryRateAchievable_iff`), Theorem 2 (`isInfBatteryAmpAchievable_iff`), and perfect
     state masking (`isInfBatteryMaskAchievable_of_inInfBatteryMaskRegion`), with concrete joint
     non-vacuity witness `exists_infBatteryCoding_nonvacuity_witness`.
3. **Wait-and-Transmit and Zero-Wait Update Policies (Section III-D, Eqs. (13)–(16))**:
   - Shifted geometric wait-and-transmit distribution `waitAndTransmitPMF` ($\omega \ge 1$), exact
     moments, AoI, rate Eq. (14), strict monotonicity in $\omega$, zero-wait policy `zeroWaitPMF`
     ($\omega = 1$), constraint translations `zeroWaitFeasibleG`, closed-form optimal rate $H_b(q)$
     for $q \le 1/2$, and operational perfect masking (`waitAndTransmitPMF_maskAchievable`,
     `zeroWaitPMF_maskAchievable`).
4. **Zero-Battery Case $B_{\max} = 0$ (Section IV, Eqs. (17)–(19))**:
   - Canonical single-letter model (`zeroBatteryStatePMF`, `zeroBatteryStrategyPMF`,
     `zeroBatteryEncoder`, `zeroBatteryRandEncoder`, `noiselessBinaryChannel`).
   - Operational equivalence for Eq. (17) state amplification (`isZeroBatteryAmpAchievable_iff`,
     `isZeroBatteryDetAmpAchievable_iff`).
   - Operational deterministic equivalence for Eq. (18) state masking
     (`isZeroBatteryDetMaskAchievable_iff`, `isZeroBatteryDetPeakMaskAchievable_iff`), randomized
     causal masking achievability (`isZeroBatteryMaskAchievable_of_randParams`,
     `isZeroBatteryPeakMaskAchievable_of_randParams`), and strict stochastic-vs-deterministic
     separations (`eq18_stochastic_vs_det_peak_zero_rate`, `eq18_stochastic_vs_det_peak_pos_rate`,
     `eq18_stochastic_vs_det_unconstrained_pos_rate`).
   - Closed-form rate-maximizing probability $p^*(q) = \frac{1}{q(1 + 2^{H_b(q)/q})}$, peak and
     average AoI Eq. (19) with renewal limits, strict AoI suboptimality for positive rate, and joint
     non-vacuity witness `exists_zeroBatteryCoding_nonvacuity_witness`.
5. **Operating Regimes and Numerical Analysis (Section V, Figs. 3–4)**:
   - Loose average AoI regime ($q \le 1/2$, $1/q \le c_p$, $\frac{2-q}{2q} \le c_a$) with
     operational attainment, low-energy benchmark $q = 1/5$, infinite-battery dominance over zero
     battery, opposite rate-masking monotonicity branches, and numerical threshold verifications
     and sharp repairs (`isit_final.tex:253`).

## Section-to-Module Mapping

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (System Model, Eqs. (1)–(7)) | `Papers/arxiv_2202_11682/Model.lean` | `batteryStep`, `batteryTrajectory`, `IsZeroBatteryCausal`, `IsInfiniteBatteryCausal`, `instAoI`, `InterUpdatePMF`, `pureInterUpdatePMF`, `mixInterUpdatePMF`, `blockESUReduction`, `inCausalAmpRegion_bernoulliPMF_iff` |
| Section II (Renewal AoI & Concentration) | `Papers/arxiv_2202_11682/RenewalAoI.lean` | `latestUpdateTime`, `channelInstAoI`, `tendsto_integral_avgPeakAoI`, `ae_tendsto_sampleAvgAoI`, `tendsto_integral_sampleAvgAoI`, `measure_exists_prefix_sum_le_of_mem_Icc_pi_pmf` |
| Sections III-A–III-C (Min AoI & Gibbs Bound) | `Papers/arxiv_2202_11682/InfiniteBattery.lean` | `minPeakAoIInf`, `fracProb`, `minAvgAoIInf`, `optimalPeriodicPMF`, `minAvgAoIInf_le_avgAoI`, `eq_pureInterUpdatePMF_of_avgAoI_le`, `geomInterUpdatePMF`, `timingRate_le_realBinaryEntropyBits` |
| Sections III-A–III-C (Capacity & Truncation) | `Papers/arxiv_2202_11682/InfiniteBatteryCapacity.lean` | `IsAgeFeasible`, `ageFeasibleSet`, `ageConstrainedCapacity`, `peakOnlyCapacity`, `InInfBatteryAmpRegion`, `InInfBatteryMaskRegion`, `fixedMeanCapacity`, `ageConstrainedCapacity_eq_sSup_fixedMeanCapacity`, `ageConstrainedCapacity_upperSemicontinuous` |
| Sections III-A–III-B (Theorem 1 & Save-and-Transmit) | `Papers/arxiv_2202_11682/InfiniteBattery{CycleCode,Hamming,Concat,SaveAsymptotics,SaveTransmit,Coding}.lean` | `InfBatteryBlockCode`, `noiselessBinaryChannel`, `IsInfBatteryCausalCode`, `codePeakAoI`, `codeAvgAoI`, `IsInfBatteryRateAchievable`, `IsInfBatteryAmpAchievable`, `IsInfBatteryMaskAchievable` |
| Sections III-A–III-D (Theorem 2 & Perfect Masking) | `Papers/arxiv_2202_11682/InfiniteBattery{AmpHelpers,AmpAtN,Masking,AmpMask}.lean` | `isInfBatteryRateAchievable_iff`, `isInfBatteryMaskAchievable_of_inInfBatteryMaskRegion`, `waitAndTransmitPMF_maskAchievable`, `zeroWaitPMF_maskAchievable`, `isInfBatteryAmpAchievable_iff`, `exists_infBatteryCoding_nonvacuity_witness` |
| Section III-D (Wait-and-Transmit & Zero-Wait) | `Papers/arxiv_2202_11682/Policies.lean` | `waitAndTransmitPMF`, `timingRate_waitAndTransmitPMF`, `timingRate_waitAndTransmitPMF_lt_of_lt`, `zeroWaitPMF`, `zeroWaitFeasibleG`, `zeroWaitOptimalRate`, `zeroWaitOptimalRate_eq_realBinaryEntropyBits_of_le_half` |
| Section IV (Zero-Battery Coding & Converses) | `Papers/arxiv_2202_11682/NoBattery{Coding,RandCoding,MaskCoding}.lean` | `zeroBatteryStatePMF`, `zeroBatteryStrategyPMF`, `zeroBatteryEncoder`, `zeroBatteryRandEncoder`, `IsZeroBatteryCausalCode`, `exists_avgTxProb_det_converse`, `isZeroBatteryAmpAchievable_iff`, `isZeroBatteryDetAmpAchievable_iff`, `mkZeroBatteryRandCode`, `isZeroBatteryMaskAchievable_of_randParams`, `isZeroBatteryPeakMaskAchievable_of_randParams`, `isZeroBatteryDetMaskAchievable_iff`, `isZeroBatteryDetPeakMaskAchievable_iff` |
| Section IV (Zero-Battery Synthesis, Eq. (19)) | `Papers/arxiv_2202_11682/NoBattery.lean` | `inCausalMaskRegion_zeroBatteryRandEncoder_iff`, `zeroBatteryOptProb`, `strictMonoOn_zeroBatteryMaxRate`, `strictAntiOn_zeroBatteryMaxRate`, `zeroBatteryAvgAoI`, `minPeakAoIZero`, `minAvgAoIZero`, `minPeakAoIZero_lt_of_pos_rate`, `eq18_stochastic_vs_det_*`, `exists_zeroBatteryCoding_nonvacuity_witness` |
| Section V & Sections III-A/III-C (Operating Regimes) | `Papers/arxiv_2202_11682/Regimes.lean` | `ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI`, `zeroWaitOptimalRate_eq_ageConstrainedCapacity_of_loose_avgAoI`, `loose_avgAoI_operational_attainment`, `zeroBatteryAmp_operational_subset_infBatteryAmp`, `exists_infinitely_many_minPeakAoIInf_distinct_avgAoI`, `fixedMeanCapacity_eq_zero_of_two_mul_lt`, `loose_avgAoI_four_point_five_infeasible_at_one_fifth`, `threePoint_interUpdate_exceeds_point_zero_five_at_two_point_five_one`, `zeroBattery_point_eight_two_and_boundary_rate`, `zeroBattery_one_fifth_point_zero_five_sharp` |
| Umbrella Re-export | `Papers/arxiv_2202_11682.lean` | Publicly re-exports all 20 modules under `Papers/arxiv_2202_11682/` |

## Formalization Notes

All references below are to `isit_final.tex` of `arXiv:2202.11682v1`:

1. **Deterministic vs. randomized zero-battery state masking (Section IV, Eq. (18), `isit_final.tex:230–234`)**:
   Eq. (18) states the zero-battery masking region as
   $R \le H_b(pq) - p H_b(q)$, $\Delta_m \ge p H_b(q)$ (`InZeroBatteryMaskRegion`), derived from the
   two deterministic energy-causal mappings $(0,0)$ and $(0,1)$. In our formalization, Eq. (18) is
   proved exact for **deterministic** causal zero-battery block codes
   (`isZeroBatteryDetMaskAchievable_iff` and `isZeroBatteryDetPeakMaskAchievable_iff`). However,
   general randomized causal zero-battery encoders `zeroBatteryRandEncoder α₁` (transmitting with
   probability $\alpha_1 \in (0,1)$ when $U = S = 1$, which remains energy-causal) achieve strictly
   smaller conditional state leakage $p (H_b(q \alpha_1) - q H_b(\alpha_1))$, strictly outperforming
   Eq. (18) both single-letter and operationally with peak-AoI constraint (`q = 1/2, c_p = 3` at
   `R = 0` in `eq18_stochastic_vs_det_peak_zero_rate` and at `R > 0` in
   `eq18_stochastic_vs_det_peak_pos_rate`) and without AoI constraint (`q = 1/2, c_p = \infty` in
   `eq18_stochastic_vs_det_unconstrained_pos_rate`). By contrast, Eq. (17) is exact for both
   deterministic and general randomized zero-battery causal codes.
2. **Loose-regime peak-AoI threshold (Section V, `isit_final.tex:253`)**:
   The text writes that zero-wait optimality holds for *"any $q \le \frac{1}{2}$ and $c_p \ge 4.5$"*.
   At $q = 1/5 \le 1/2$ and $c_p = 4.5 = 9/2$, $c_p < 1/q = 5$ violates long-term energy causality,
   making all feasible policy sets empty and capacity zero
   (`loose_avgAoI_four_point_five_infeasible_at_one_fifth`). The sharp condition matching the
   Section III-D derivation is $c_p \ge 1/q$ and $c_a \ge \frac{2 - q}{2q}$
   (`ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI`).
3. **Infinite-battery rate threshold for $2.5 < c_a < 2.52$ at $q = 0.2$ (Section V, `isit_final.tex:253`)**:
   The text states that at $q = 0.2$ and $R \ge 0.05$, *"this rate is below the required level when
   $2.5 < c_a < 2.52$"*. At $c_p = 5$ and $c_a = 2.51 = 251/100 < 2.52$, the three-point distribution
   `V_threePoint` on $\{4, 5, 6\}$ with probabilities $(1/20, 9/10, 1/20)$ has $\mathbb{E}[V] = 5$,
   $A_a = 2.51$, and rate $R(V) > 1/20 = 0.05$, proving $0.05 < C(5, 2.51, 0.2)$ and operational
   achievability of $R = 0.05$ with positive state amplification
   (`threePoint_interUpdate_exceeds_point_zero_five_at_two_point_five_one`).
4. **Zero-battery numerical thresholds at $q = 0.2, p = 0.82$ (Section V, `isit_final.tex:253`)**:
   The text pairs $p = 0.82$ at $q = 0.2$ with $c_a \ge 5.54$ and $c_p \ge 6.04$. At $q = 1/5$,
   $p = 41/50 = 0.82$ yields $A_p = 250/41 \approx 6.098 > 6.04$ and $A_a = 459/82 \approx 5.598 > 5.54$,
   while $(c_p, c_a) = (6.04, 5.54)$ forces $p \ge 125/151 \approx 0.828 > p^*(1/5)$, where
   $R_{\max}^0(1/5, p) < 0.05$ (`zeroBattery_point_eight_two_and_boundary_rate`). The sharp
   thresholds guaranteeing $p = 0.82$ with $R = 0.05$ and $\Delta_a = 0.59$ are $c_p \ge 250/41$ and
   $c_a \ge 459/82$ (`zeroBattery_one_fifth_point_zero_five_sharp`).
5. **Minor notation notes**:
   - Eq. (3) (`isit_final.tex:89`) prints the denominator dummy index as
     $\sum_{j=1}^n V_i$; we formalize the intended sum $\sum_{i=1}^n V_i$ (`finset_avgAoI_offset_eq`).
   - Eq. (10) (`isit_final.tex:157`) omits the boundary $c_p = 2$, where $\min(q, 1/2)$ and $1/c_p$
     agree at $1/2$ for $q \ge 1/2$ (`peakOnlyAlpha`).
   - Eq. (12) (`isit_final.tex:183–185`) switches constraint symbols from
     $c_p, c_a$ to $a_p, a_a$; we keep uniform $c_p, c_a$.
   - Eq. (14) (`isit_final.tex:202`) prints the waiting threshold $\omega$ as $c$ in the denominator
     $c - 1 + 1/g$; we keep uniform $\omega$ (`timingRate_waitAndTransmitPMF`).
   - In Section III-C (`isit_final.tex:188`), fixed-mean slices `fixedMeanFeasibleSet K c_a` are
     convex and `timingRate` is concave on each slice, while as a function of $K$ the capacity
     vanishes for $K > 2 c_a$ and is bounded above by $H_b(1/K)$, which is strictly decreasing
     (quasiconcave) on $[2, \infty)$.
