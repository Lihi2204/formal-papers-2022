# Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical system model, coverage probability analysis, truncated Code Combining (CC) + Slotted ALOHA medium access control (MAC) analysis, UAV energy consumption model, and average-data-per-flight optimization from `arXiv:2208.06016v1`.

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source `SA_CC.tex` (`arXiv:2208.06016v1`). Every discrepancy has been repaired in the formalization and paired with compiling Lean counterexamples under standard Lean axioms.

---

### 1. Support Upper Limit of the Inverse-Squared Distance PDF (Section III-A, Eq. (17))

- **Source location**: `SA_CC.tex`, lines 283–285, Eq. (17), inside the proof of Proposition 1.
- **Note**: Because the sensor-UAV distance satisfies $d_1 \in [h, \sqrt{h^2 + R^2}]$ (Eq. (14)), the transformed variable $y = d_1^{-2}$ takes values in
  $$\left[\frac{1}{h^2 + R^2},\; \frac{1}{h^2}\right].$$
  In Eq. (17), the support interval of $f_{d_1^{-2}}(x)$ is printed as $\left[\frac{1}{h^2 + R^2}, \frac{1}{R^2}\right]$ with upper endpoint $1 / R^2$ instead of $1 / h^2$ (the authors immediately use the corrected upper limit $1 / h^2$ in the integral of Eq. (18)). Whenever $h > R$ (such as the Table II benchmark $h = 50\text{ m}$, $R = 20\text{ m}$), $(h^2 + R^2)^{-1} > (R^2)^{-1}$ is not an ordered subinterval of $\mathbb{R}$, and integrating $1 / (y R)^2$ from $(h^2 + R^2)^{-1}$ to $(R^2)^{-1}$ produces $h^2 / R^2 \neq 1$ whenever $h \neq R$.
- **Lean formalization & counterexample** ([ChannelModel.lean](Papers/arxiv_2208_06016/ChannelModel.lean)):
  - Amended definition and pushforward law: `invSqDistPDF` defines the density on $[(h^2 + R^2)^{-1}, (h^2)^{-1}]$, `map_invSq_sensorUavDist` proves that the pushforward of `TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R` under $p \mapsto (\mathrm{sensorUavDist}\; h\; p)^{-2}$ has density `invSqDistPDF R h`, and `isProbabilityMeasure_withDensity_invSqDistPDF` verifies total mass $1$.
  - Compiling counterexample: `integral_invSqDistPDF_paperTypo` proves
    $$\int_{(h^2 + R^2)^{-1}}^{(R^2)^{-1}} \frac{1}{(y R)^2}\,dy = \frac{h^2}{R^2},$$
    and `integral_invSqDistPDF_paperTypo_ne_one` proves this integral is strictly $\neq 1$ for all $0 < R$, $0 < h$ with $h \neq R$.

---

### 2. Lower Summation Indices in Eq. (26) at $l = 1$ and Index Typo in Remark 1 (Section III-C)

- **Source location**: `SA_CC.tex`, lines 337–348, Theorem 1, Eq. (26), and lines 383–385, Remark 1.
- **Note**: In Eq. (26), the first two sums are written starting at $j = 1$ and $i = 1$:
  $$\frac{\theta}{R^2 w}\sum_{j=1}^{\hat{k}_b - 1} \frac{\gamma\!\left(j+1,\frac{h^2+R^2}{\theta}w\right)-\gamma\!\left(j+1,\frac{h^2}{\theta}w\right)}{j!} - \frac{\theta}{R^2 w}\sum_{i=1}^{\hat{k}_a - 1} \frac{\gamma\!\left(i+1,\frac{h^2+R^2}{\theta}w\right)-\gamma\!\left(i+1,\frac{h^2}{\theta}w\right)}{i!},$$
  with $\hat{k}_b = \hat{k}$ and $\hat{k}_a = (l - 1)\hat{k}_b$ (the exponent of $\theta / w$ in the third term also omits the hat on $\hat{k}_b$). For $2 \le l \le L$ and $\hat{k} \ge 1$, both upper limits satisfy $\hat{k}_b \ge 1$ and $\hat{k}_a \ge 1$, so the $j = 0$ and $i = 0$ terms are equal and cancel identically. At $l = 1$, however, $\hat{k}_a = 0$, so the second sum is empty while the first sum drops the $j = 0$ summand
  $$\frac{\theta}{R^2 w}\left(\gamma\!\left(1,\frac{h^2+R^2}{\theta}w\right)-\gamma\!\left(1,\frac{h^2}{\theta}w\right)\right) > 0,$$
  making Eq. (26) strictly smaller than $\mathcal{P}_c$ at $l = 1$ (contrary to Remark 1, which states equality with $\mathcal{P}_c$ at $l = 1$ and also misprints $\mathcal{P}_{s,L}$ instead of $\mathcal{P}_{s,l}$).
- **Lean formalization & counterexample** ([CombinatorialIdentities.lean](Papers/arxiv_2208_06016/CombinatorialIdentities.lean), [CodeCombiningRound.lean](Papers/arxiv_2208_06016/CodeCombiningRound.lean)):
  - Exact Eq. (26) for $2 \le l \le L$: `ccRoundSuccessFormula_eq_sub` and `ccRoundSuccessProb_eq` prove that Eq. (26) equals $\mathcal{P}_{c,l} - \mathcal{P}_{c,l-1}$ and the exact $l$-th round decoding probability on `risChannelMeasure` for all $2 \le l \le L$ and $1 \le \hat{k}$.
  - Repaired unified formula for $1 \le l \le L$: `ccRoundSuccessFormulaRepaired` starts both initial sums at $0$, `ccRoundSuccessFormulaRepaired_eq_of_two_le` proves agreement with Eq. (26) for $2 \le l$, `ccRoundSuccessFormulaRepaired_one` proves exact reduction to `coverageProbFormula` at $l = 1$, and `ccRoundSuccessProb_repaired_eq` establishes the round-success probability identity for all $1 \le l \le L$.
  - Compiling counterexample: `ccRoundSuccessFormula_one_eq` and `ccRoundSuccessFormula_one_lt_coverageProbFormula` prove that for all positive parameters $R, h, \theta, w > 0$ and $1 \le \hat{k}$, `ccRoundSuccessFormula R h θ w 1 kHat < coverageProbFormula R h θ w kHat`.

---

### 3. Omitted $d_1^2$ Factor in Conditioned Round-Success Expression (Section III-C, Eq. (31))

- **Source location**: `SA_CC.tex`, lines 371–376, Eq. (31), inside the proof of Theorem 1.
- **Note**: In Eq. (31), the second line of the conditioned round-success expression $\mathcal{P}_{s,l \mid d_1}$ prints $w^{\hat{k}_b + \mu}$ in the numerator instead of $(w d_1^2)^{\hat{k}_b + \mu}$:
  $$\frac{e^{-\frac{w d_1^2}{\theta}}}{\Gamma(\hat{k}_b)\theta^{\hat{k}_b}} \sum_{\mu=0}^{\hat{k}_a - 1} \frac{1}{\mu!\theta^{\mu}} \sum_{\nu=0}^{\mu} \binom{\mu}{\nu} \frac{(-1)^{\mu - \nu} w^{\hat{k}_b + \mu}}{\hat{k}_b + \mu - \nu}.$$
  Because the inner integral $\int_0^{w d_1^2} y^{\hat{k}_b - 1} (w d_1^2 - y)^\mu \, dy$ scales with $(w d_1^2)^{\hat{k}_b + \mu}$, omitting $d_1^2$ causes Eq. (31) to disagree with the conditioned 2D Gamma integral (Eq. (29)) whenever $d_1 \neq 1$. (When deconditioning in Eq. (32), $d_1^2 = y^{-1}$ is restored so Eq. (26) is unaffected for $l \ge 2$.)
- **Lean formalization & counterexample** ([CodeCombiningRound.lean](Papers/arxiv_2208_06016/CodeCombiningRound.lean)):
  - Amended definition and proof: `conditionedRoundSuccessFormula` includes `(w * d1 ^ 2) ^ (kb + mu)`, and `conditionedRoundSuccess_eq_integral` proves that it equals the exact 2D Gamma integral for all $0 < d_1$, $1 \le k_a, k_b$, $0 < \theta$, $0 < w$.
  - Compiling counterexample: `paperConditionedRoundSuccessFormula` encodes Eq. (31) verbatim, and `conditionedRoundSuccess_paperTypo_ne` together with `paperConditionedRoundSuccessFormula_ne_integral` prove that `paperConditionedRoundSuccessFormula 1 1 2 1 1` differs from both `conditionedRoundSuccessFormula 1 1 2 1 1` and the conditioned 2D Gamma integral (evaluating to $e^{-4}$ versus $4 e^{-4}$).

---

### 4. Omitted Binomial Slot-Position Coefficients in Slotted ALOHA + Truncated CC MAC Formulas (Section III-C, Propositions 3–4, Eqs. (33)–(37))

- **Source location**: `SA_CC.tex`, lines 390–414 (Proposition 3 and proof, Eqs. (33)–(35)) and lines 421–438 (Proposition 4 and proof, Eqs. (36)–(37)).
- **Note**: In the Slotted ALOHA + truncated Code Combining MAC model with $S$ sensors and per-slot activation probability $\rho$, each slot is collision-free for a tagged active sensor independently with probability $q = (1 - \rho)^{S - 1}$.
  - For decoding to finish on slot $i \in \{1, \dots, L - 1\}$ after $j \in \{1, \dots, i\}$ collision-free transmissions, slot $i$ must be collision-free and any $j - 1$ of the first $i - 1$ slots must be collision-free, giving $\binom{i - 1}{j - 1}$ slot-position configurations and termination probability $\binom{i - 1}{j - 1} (1 - q)^{i - j} q^j \mathcal{P}_{s,j}$.
  - For termination at the truncation cap $L$ (covering both successful decoding on round $L$ and failure after $L$ slots), failure to decode across the first $L - 1$ slots with $m \in \{0, \dots, L - 1\}$ collision-free slots occurs in $\binom{L - 1}{m}$ ways, giving $\Pr(T_r = L) = \sum_{m=0}^{L-1} \binom{L - 1}{m} (1 - q)^{L - 1 - m} q^m (1 - \mathcal{P}_{c,m})$.
  - Similarly, successful packet decoding within $L$ rounds occurs if $m \in \{1, \dots, L\}$ slots are collision-free (in $\binom{L}{m}$ ways) and the combined SNR over $m$ rounds reaches $\gamma_{\mathrm{thr}}$, giving
    $$\mathcal{P}_{\mathrm{suc}} = \sum_{m=1}^L \binom{L}{m} (1 - q)^{L - m} q^m \mathcal{P}_{c,m} = \sum_{i=1}^L \sum_{j=1}^i \binom{i - 1}{j - 1} (1 - q)^{i - j} q^j \mathcal{P}_{s,j}.$$
  In Eqs. (33)–(37) of `arXiv:2208.06016v1`, the binomial coefficients $\binom{i - 1}{j - 1}$ and $\binom{L - 1}{m}$ are omitted (with the $m = 0$ term $(1 - q)^{L-1}$ written separately outside the sum starting at $i = 1$).
  - For $L \in \{1, 2\}$, every index satisfies $0 \le j - 1 \le i - 1 \le 1$ and $0 \le m \le L - 1 \le 1$, so all binomial coefficients equal $1$ and the printed formulas agree with the exact probabilistic expectations and probabilities.
  - For $L \ge 3$, however, $\binom{2}{1} = 2 \neq 1$ is dropped in the $i = 3, j = 2$ and $L = 3, m = 1$ summands. Consequently, the un-binomialed round-termination weights fail to sum to $1$ (missing $(1 - q) q (1 - \mathcal{P}_{c,1}) > 0$ when $0 < q < 1$ and $\mathcal{P}_{c,1} < 1$), and both $\bar{T}_r$ and $\mathcal{P}_{\mathrm{suc}}$ strictly underestimate the true expected number of transmissions and decoding probability on the joint Slotted ALOHA + Code Combining probability space (which also propagates into $\bar{R}$ in Proposition 4 and $\bar{D}_F$ in Proposition 5 for $L \ge 3$).
- **Lean formalization & counterexamples** ([CombinatorialIdentities.lean](Papers/arxiv_2208_06016/CombinatorialIdentities.lean), [SlottedAlohaMac.lean](Papers/arxiv_2208_06016/SlottedAlohaMac.lean)):
  - Amended definitions & exact measure-theoretic theorems: `roundTerminationProb`, `macAvgTransmissions`, and `macSuccessProb` include the exact binomial weights; `sum_roundTerminationProb_eq_one` and `macSuccessProb_add_allFail_eq_one` prove exact normalization for all $1 \le L$; `measureReal_transmissionRounds_eq`, `integral_transmissionRounds_eq`, `measureReal_packetDecoded_eq`, `avgThroughput_mac_eq`, `avgDataPerFlight_mac_eq`, and `avgDataPerFlightOfN_mac_eq` prove exact equality with the Lebesgue integral and measure on `macChannelMeasure`.
  - Agreement for $L \le 2$: `paperRoundTerminationProb_eq_of_le_two`, `paperMacAvgTransmissions_eq_of_le_two`, `paperMacSuccessProb_eq_of_le_two`, `paperAvgTransmissions_eq_integral_of_le_two`, and `paperSuccessProb_eq_measureReal_of_le_two`.
  - Compiling counterexamples at $L = 3$: `sum_paperRoundTerminationProb_three_lt_one`, `paperMacAvgTransmissions_three_lt`, `paperMacSuccessProb_three_lt`, `exists_counterexample_three`, and the full joint probability-space witness `exists_genuine_counterexample_propositions_3_4` on `macChannelMeasure`.

---

### Additional Conventions

- **Antenna gain parameter $G$ in Proposition 1 vs. Eq. (6)**: Section II, Eq. (6) includes the antenna gain product $G = G_t G_r$ in the instantaneous SNR $\gamma_r$, whereas Proposition 1 (Eq. (15), `w`) normalizes $G = 1$ (matching the simulation setup in Section IV). Both the general-$G$ formula (`snrThresholdParam`, `coverageProb_eq`) and the unit-gain specialization (`snrThresholdParamUnit`, `coverageProb_eq_unitGain`) are formalized and related via `snrThresholdParam_one`.
- **Conditioned vs. unconditioned single-slot decoding probability (Eq. (37) vs. Remark 3)**: At $L = 1$, Eq. (37) (Proposition 4) evaluates to $(1 - \rho)^{S - 1} \mathcal{P}_c$, which is the decoding probability conditioned on the tagged sensor transmitting (`packetDecoded_one_eq`). Remark 3 (`\mathcal{P}_{suc} = \rho (1 - \rho)^{S - 1} \mathcal{P}_c`) includes the tagged sensor's own activation probability $\rho$, corresponding to the unconditioned single-slot event (`unconditionedSlotMeasure`, `unconditionedSlotSuccess_eq`, `unconditionedSlotSuccess_lt_packetDecoded_one`).

## Source & Attribution

- **Title**: *Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection*
- **Author(s)**: Dimitrios Tyrovolas, Prodromos-Vasileios Mekikis, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Christos K. Liaskos, and George K. Karagiannidis
- **Copyright**: Copyright © 2022 Dimitrios Tyrovolas, Prodromos-Vasileios Mekikis, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Christos K. Liaskos, and George K. Karagiannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06016 (`arXiv:2208.06016v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

- **Namespace isolation**: All types, definitions, theorems, lemmas, and counterexamples are enclosed in `namespace Papers.arxiv_2208_06016`.
- **Canonical carriers & channel approximation scope**: Spatial sensor locations, circular phase errors, Nakagami fading amplitudes, Gamma fading powers, and Bernoulli slot processes are modeled on canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin 2)`, `TauCeti.Probability.uniformBallMeasure`, `TauCeti.Probability.nakagamiMeasure`, `TauCeti.Probability.vonMisesMeasure`, `ProbabilityTheory.gammaMeasure`, `ProbabilityTheory.bernoulliMeasure`, `TauCeti.lowerIncompleteGamma`, and `TauCeti.regularizedGamma`). In `arXiv:2208.06016v1` (Section II, Eqs. (3)–(6)), the normalized cascaded RIS channel amplitude $\lvert H\rvert / N$ is approximated in distribution by a Nakagami-$m$ random variable $\tilde{H}$ with shape $\tilde{m}$ and spread $\tilde{\Omega}$, and Proposition 1 rounds $\tilde{m}$ to a positive integer $\hat{k} \ge 1$ so that $\tilde{H}^2 \sim \mathrm{Gamma}(\hat{k}, \theta)$. This formalization proves exact moment-matching identities for $\tilde{\Omega}$ and $\tilde{m}$ on the $N$-element Nakagami–Von Mises product measure (`risElementMeasure`, `sq_integral_risNormalizedRealPart_eq_risSpreadParam`, `momentMatch_risNormalizedRealPart_eq_risShapeParam`), positivity of $\tilde{\Omega}$ and $\tilde{m}$ (`risSpreadParam_pos`, `risShapeParam_pos_of_le_one`), the general-$k$ outage integral (`cdf_invSqMulGamma_eq_integral`), exact mean, variance, moment-matching ratios, and Gamma sum law for the $l$-round channel sum (`integral_ccChannelSum_eq`, `variance_ccChannelSum_eq`, `momentMatchShape_eq`, `momentMatchScale_eq`, `hasLaw_ccChannelSum_real`, `hasLaw_ccChannelSum`), and exact measure-theoretic theorems on the integer-shape Gamma product spaces (`risChannelMeasure` and `macChannelMeasure`). Empirical Monte Carlo simulation curves in Section IV (`.dat` plot tables) are numerical illustrations outside the scope of theorem statements, while the underlying analytical monotonicity, asymptotic vanishing, global RIS size optimization, and Table I + Table II physical benchmark satisfiability are formalized in [EnergyModel.lean](Papers/arxiv_2208_06016/EnergyModel.lean) and [FlightDataOptimization.lean](Papers/arxiv_2208_06016/FlightDataOptimization.lean).
- **Compiled-source statement discrepancies**: Four statement/proof discrepancies present in `arXiv:2208.06016v1` are amended in the formalization and paired with compiling Lean counterexamples on genuine physical/probabilistic parameters (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section / Item (`arXiv:2208.06016v1`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Section II (Eqs. (1)–(7)) | [ChannelModel.lean](Papers/arxiv_2208_06016/ChannelModel.lean), [FlightDataOptimization.lean](Papers/arxiv_2208_06016/FlightDataOptimization.lean) | `pathLoss`, `risReceivedSymbol`, `risEffectiveChannel`, `risReceivedSymbol_eq_effective`, `integral_cos_vonMisesMeasure`, `integral_sq_cos_vonMisesMeasure`, `risSpreadParam`, `risShapeParam`, `risShapeParam_pos_of_le_one`, `risElementMeasure`, `risNormalizedRealPart`, `sq_integral_risNormalizedRealPart_eq_risSpreadParam`, `momentMatch_risNormalizedRealPart_eq_risShapeParam`, `instSNR`, `snrThreshold_le_iff`, `risScaleParam` |
| Section II-A (Slotted ALOHA MAC Model) | [CombinatorialIdentities.lean](Papers/arxiv_2208_06016/CombinatorialIdentities.lean), [SlottedAlohaMac.lean](Papers/arxiv_2208_06016/SlottedAlohaMac.lean) | `slotCleanMeasure`, `macNoCollisionProb`, `interferingSensorsMeasure`, `map_noCollision_interferingSensorsMeasure`, `map_slotNoCollision_pi_interferingSensorsMeasure`, `macChannelMeasure`, `map_fullSensors_eq_macChannelMeasure`, `decodedByRound`, `packetDecoded`, `transmissionRounds` |
| Section II-B (Eqs. (8)–(13)) | [EnergyModel.lean](Papers/arxiv_2208_06016/EnergyModel.lean) | `risWeight`, `speedExtraWeight`, `dragExtraWeight`, `totalUavWeight`, `thrustPower`, `totalUavPower`, `uavLifetime`, `totalUavWeightOfN`, `totalUavPowerOfN` |
| Section III-A (Eqs. (14)–(20); Proposition 1) | [ChannelModel.lean](Papers/arxiv_2208_06016/ChannelModel.lean), [CoverageProbability.lean](Papers/arxiv_2208_06016/CoverageProbability.lean), [FlightDataOptimization.lean](Papers/arxiv_2208_06016/FlightDataOptimization.lean) | `TauCeti.Probability.uniformBallMeasure`, `sensorUavDist`, `cdf_sensorUavDist`, `invSqDistPDF`, `map_invSq_sensorUavDist`, `cdf_invSqMulGamma_eq_integral`, `gammaDiskCoverage_eq`, `coverageProbFormula`, `coverageProb_eq`, `one_sub_outageProb_eq_coverageProb`, `coverageProb_eq_unitGain`, `roundedShapeParam` |
| Section III-B (Eqs. (21)–(25); Proposition 2) | [CoverageProbability.lean](Papers/arxiv_2208_06016/CoverageProbability.lean) | `momentMatchShape_eq`, `momentMatchScale_eq`, `integral_ccChannelSum_eq`, `variance_ccChannelSum_eq`, `hasLaw_ccChannelSum_real`, `hasLaw_ccChannelSum`, `ccCoverageProbFormula`, `ccCoverageProb_eq`, `one_sub_ccOutageProb_eq` |
| Section III-C (Eqs. (26)–(32); Theorem 1, Remark 1) | [CombinatorialIdentities.lean](Papers/arxiv_2208_06016/CombinatorialIdentities.lean), [CodeCombiningRound.lean](Papers/arxiv_2208_06016/CodeCombiningRound.lean) | `betaBinomialAltSum_eq`, `ccRoundTripleSum_eq_sub`, `ccRoundSuccessFormula`, `ccRoundSuccessFormulaRepaired`, `conditionedRoundSuccess_eq_integral`, `paperConditionedRoundSuccessFormula_ne_integral`, `deconditionedRoundSuccess_eq`, `ccRoundSuccessProb_eq`, `ccRoundSuccessProb_repaired_eq`, `ccRoundSuccessProb_one_repaired` |
| Section III-C (Eqs. (33)–(37); Propositions 3–4, Remarks 2–3) | [CombinatorialIdentities.lean](Papers/arxiv_2208_06016/CombinatorialIdentities.lean), [SlottedAlohaMac.lean](Papers/arxiv_2208_06016/SlottedAlohaMac.lean), [FlightDataOptimization.lean](Papers/arxiv_2208_06016/FlightDataOptimization.lean) | `roundTerminationProb`, `sum_roundTerminationProb_eq_one`, `macAvgTransmissions`, `macSuccessProb`, `measureReal_transmissionRounds_eq`, `integral_transmissionRounds_eq`, `avgTransmissions_one`, `measureReal_packetDecoded_eq`, `avgThroughput_mac_eq`, `packetDecoded_one_eq`, `unconditionedSlotSuccess_eq`, `unconditionedSlotSuccess_lt_packetDecoded_one` |
| Section III-D & Section IV (Proposition 5, Eqs. (38)–(40), Tables I–II) | [EnergyModel.lean](Papers/arxiv_2208_06016/EnergyModel.lean), [SlottedAlohaMac.lean](Papers/arxiv_2208_06016/SlottedAlohaMac.lean), [FlightDataOptimization.lean](Papers/arxiv_2208_06016/FlightDataOptimization.lean) | `avgDataPerFlight_eq`, `avgDataPerFlight_mac_eq`, `uavLifetime_strictAnti`, `tendsto_avgDataPerFlight_atTop`, `exists_optimal_ris_size_mac_varying`, `exists_optimal_ris_size_mac`, `exists_optimal_ris_size_risParams`, `tableI_*`, `intendedDomain_joint_witness` |
