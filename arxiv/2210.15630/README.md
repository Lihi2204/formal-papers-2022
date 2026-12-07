# In-stream Probabilistic Cardinality Estimation for Bloom Filters (`arXiv:2210.15630`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, derivations, and analytical results in *In-stream
Probabilistic Cardinality Estimation for Bloom Filters* (`arXiv:2210.15630`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and
`TauCeti`.

## Source & Attribution

- **Title**: *In-stream Probabilistic Cardinality Estimation for Bloom Filters*
- **Author(s)**: Remy Scholler, Jean-Francois Couchot, Oumaima Alaoui-Ismaili, Denis Renaud, Eric Ballot
- **Copyright**: Copyright © 2022 Remy Scholler, Jean-Francois Couchot, Oumaima Alaoui-Ismaili, Denis Renaud, Eric Ballot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15630 (`arXiv:2210.15630v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, deterministic invariants, combinatorial and
probabilistic derivations, optimization results, and analytical error bounds in Sections 2, 3, and
4.3 of `main.tex` (`arXiv:2210.15630`). Sections 4.1–4.2
(`main.tex:437-568`) report empirical simulation experiments on synthetic mobility data (violin
plots and Tables 1–2), and the Lindeberg/Lyapunov CLT observation (`main.tex:470`) is explicitly
left as future work by the authors; those empirical benchmarks and open remarks are outside
deductive formalization.

All public declarations live under `namespace Papers.arxiv_2210_15630` and are re-exported by
`Papers/arxiv_2210_15630.lean`.

## Structure & Main Results

### 1. Bloom Filter Basics & Literature Estimators (`Papers/arxiv_2210_15630/BloomFilter.lean`)

- **Bloom filter & streaming counter** (`main.tex:110-130,195,223,249,579`):
  - `BloomFilter`, `BloomFilter.empty`, `BloomFilter.insert`, `BloomFilter.check`,
    `BloomFilter.bitCount`, `CountingBloomFilter`, `CountingBloomFilter.step`,
    `CountingBloomFilter.processStream`, `CountingBloomFilter.processBatchThenStream`.
  - `BloomFilter.no_false_negatives`: every inserted element checks `true`.
  - `CountingBloomFilter.counter_le_distinct_card`: the incremental counter `s` never exceeds the
    exact number of distinct elements seen in the stream (`s ≤ n_s`).
  - `CountingBloomFilter.counter_le_bitCount` and `CountingBloomFilter.counter_le_size`: each
    counter increment sets at least one new bit (`s ≤ B ≤ m`).
  - `CountingBloomFilter.first_element_increments_counter`: starting from an empty filter (`s = 0`)
    with `k ≥ 1`, the first element always checks `false` and increments `s` to `1` (`X_0 = 0`,
    `S_1 = 0`).
- **Literature cardinality estimators** (Section 2.2, `main.tex:192-210`):
  - `swamidassEstimator` (`\eqref{UniqueSwamidass}`) and `papapetrouEstimator`
    (`\eqref{UniquePapapetrou}`), with inversion identities
    `swamidassEstimator_inv_approxBitFill`, `papapetrouEstimator_inv_exactBitFill`, ordering
    `papapetrouEstimator_le_swamidassEstimator`, and first-order asymptotic equivalence
    `swamidassEstimator_div_papapetrouEstimator_tendsto_one` as `m → ∞`.

### 2. False Positive Probabilities & Optimal Parameters (`Papers/arxiv_2210_15630/FalsePositive.lean`)

- **Formulas** (Section 2.1, `main.tex:131-178`):
  - `bitOneProb`, `approxFalsePositiveProbIndep`, `approxFalsePositiveProb` (`\eqref{FPProb}`),
    `approxFalsePositiveProbReal`, and `exactFalsePositiveProb` (`\eqref{ExactFPProb}`).
- **Combinatorial & analytic theorems**:
  - `stirlingSecond_eq_alternating_sum`: explicit alternating-sum formula for Stirling numbers of
    the second kind (`main.tex:166-173`).
  - `conditionalFalsePositiveProb_eq`: given a filter with `B` true bits, a fresh uniform `k`-hash
    query hits all true bits with probability `(B / m) ^ k` (`main.tex:177`).
  - `exactFalsePositiveProb_eq_uniform_prob`: first-principles combinatorial derivation of Equation
    `\eqref{ExactFPProb}` (`main.tex:153`) under independent uniform hashes.
  - `approxFalsePositiveProb_lt_exactFalsePositiveProb`: proof via Jensen's inequality that the
    exact false-positive probability strictly exceeds `t̃_n` for all `m ≥ 1, k ≥ 1, n ≥ 1`
    (`main.tex:175`).
  - `approxFalsePositiveProb_strictMono` and `exactFalsePositiveProb_mono`: monotonicity in `n`.
- **Optimal `k` and `m`** (Equations `\eqref{koptim}` and `\eqref{mopt}`, `main.tex:179-189`):
  - `optimalFillRatio_eq_half`: at `k = (m / n) * ln 2`, the bit-fill fraction equals `1 / 2`.
  - `approxFalsePositiveProbReal_le_of_optimalHashCount` and
    `approxFalsePositiveProbReal_lt_of_ne_optimalHashCount`: unique global minimality of
    `k = (m / n) * ln 2` over `k > 0`.
  - `optimalBitSize_iff_targetFalsePositiveProb`: exact equivalence with
    `m = -n * ln(t) / (ln 2)^2`.

### 3. In-Stream Counting Error Analysis (`Papers/arxiv_2210_15630/CountingError.lean`)

Built directly on `ProbabilityTheory.geometricMeasure`, `ProbabilityTheory.HasLaw`,
`ProbabilityTheory.iIndepFun`, `ProbabilityTheory.variance`,
`TauCeti.Probability.negativeBinomialWeightReal`, and `TauCeti.Probability` geometric/negative
binomial moment theorems:

- **Case 1 — Without True Positives** (Section 3.2.1, `main.tex:260-318`):
  - `waitingTimeMeasure`, `waitingTime_pmf_noTP`, `integral_waitingTime_noTP`,
    `variance_waitingTime_noTP`, `integral_countingError_noTP`, `variance_countingError_noTP`.
  - First-order small-`t` approximations (`main.tex:296`): `countingErrorMean_sub_self`,
    `countingErrorVar_sub_self`, `countingErrorMean_sub_self_isBigO`,
    `countingErrorVar_sub_self_isBigO`.
  - Total counting error `S_s` and corrected counter `N_s = s + S_s` (Equations
    `\eqref{NoTPTotalError}` and `\eqref{CorrectedCounter}`): `integral_totalCountingError`,
    `variance_totalCountingError`, `integral_correctedCounter`, `variance_correctedCounter`.
- **Case 2 — With True Positives** (Section 3.2.2, `main.tex:321-397`):
  - `jointErrorWaitingWeight` and genuine probability measure `jointErrorWaitingMeasure`
    (`isProbabilityMeasure_jointErrorWaitingMeasure`).
  - Waiting-time marginal (`main.tex:327-328`): `jointErrorWaitingMeasure_map_snd`,
    `waitingTime_pmf_withTP`.
  - Pascal / negative-binomial marginalization (`main.tex:336,350-358`):
    `pascalWeight_eq_negativeBinomialWeightReal`, `hasSum_pascal_eq_one`,
    `hasSum_jointErrorWaitingWeight_snd`, `jointErrorWaitingMeasure_map_fst`,
    `countingError_pmf_withTP`, `integral_countingError_withTP`, `variance_countingError_withTP`,
    confirming exact invariance of the counting-error distribution in `p_s ∈ (0, 1]`.
  - Expected true positives during a state change (`main.tex:374`): proved both by subtraction
    (`integral_truePositives_withTP`) and by direct geometric marginalization
    (`jointErrorWaitingMeasure_map_truePositives`).
  - Total error and corrected counter with true positives (Equations `\eqref{ 2}` and
    `\eqref{CorrectedCounter2}`): `integral_totalCountingError_withTP`,
    `variance_totalCountingError_withTP`, `integral_correctedCounter_withTP`,
    `variance_correctedCounter_withTP`.

### 4. Optimal Setting, Privacy Variant & Joint Witnesses (`Papers/arxiv_2210_15630/OptimalAndPrivate.lean`)

- **Optimal setting & upper bounds** (Section 3.2.3, `main.tex:399-427`):
  - `exists_optimalHashCount_approx` and `exists_optimalHashCount_exact`: existence of
    `k_opt ∈ [1, m]` minimizing mean counting error.
  - `totalCountingErrorMean_le_pred_mul_max`, `totalCountingErrorMean_le_mul_max`,
    `totalCountingErrorMean_approx_le_mul_max`, `totalCountingErrorMean_exact_le_mul_max`, and
    `inclusiveCountingErrorSum_le_mul_max`.
- **Private batch-initialization variant** (Section 4.3, `main.tex:570-588`):
  - `batchInitTotalCountingErrorMean`, `batchInitTotalCountingErrorVar`, `batchInitCountingGain`,
    `integral_batchInitTotalCountingError`, `variance_batchInitTotalCountingError`,
    `batchInitTotalCountingErrorMean_le`, `batchInitTotalCountingErrorVar_le`,
    `batchInitTotalCountingErrorMean_lt`, and `batchInitCountingGain_mono`.
- **Canonical product space & joint non-vacuity witnesses**:
  - `streamingJointMeasure`, `joint_nonvacuity_approx_bloom_witness`,
    `joint_nonvacuity_exact_bloom_witness`, and `bloomFilter_strict_underestimation_witness`
    (concrete `m = 8, k = 2` Bloom filters matching Figures 1–3).

## Formalization Notes

1. **Upper summation index in Section 3.2.3 (`main.tex:406,421`, `arXiv:2210.15630`)**: Sections
   3.2, 3.2.1, and 3.2.2 (`main.tex:246,302,380`) define $S_s = \sum_{r=0}^{s-1} X_r$ and obtain
   $\mathbf{E}(S_s) = \sum_{r=1}^{s-1} \frac{t_r}{1 - t_r}$, whereas Section 3.2.3
   (`main.tex:406,421`) writes the upper index as $s_{\max}$ ($\sum_{s=0}^{s_{\max}}
   \frac{t_s}{1 - t_s}$). When $t_0 = 0$ and $0 < t_{s_{\max}} < 1$, the inclusive sum exceeds
   $\mathbf{E}(S_{s_{\max}})$ by the extra term $\frac{t_{s_{\max}}}{1 - t_{s_{\max}}} > 0$
   (`inclusiveCountingErrorSum_sub_totalCountingErrorMean`,
   `inclusiveCountingErrorSum_ne_totalCountingErrorMean`, with concrete `m = 8, k = 2, s_max = 2`
   witness `inclusiveCountingErrorSum_ne_totalCountingErrorMean_approx_witness`). Because
   $t_0 = 0$ and $t_r$ is nondecreasing, the stated upper bound $\le s_{\max} \frac{t_{s_{\max}}}{1
   - t_{s_{\max}}}$ holds for **both** the exact expectation $\mathbf{E}(S_{s_{\max}})$
   (`totalCountingErrorMean_le_mul_max`, sharpened in `totalCountingErrorMean_le_pred_mul_max`) and
   the inclusive sum (`inclusiveCountingErrorSum_le_mul_max`).
2. **Geometric parameter convention in Section 3.2.2 (`main.tex:332`, `arXiv:2210.15630`)**:
   Section 3.2.1 (`main.tex:270-273`) parameterizes the 1-based geometric law $P(T_s = j) =
   (1 - q)^{j-1} q$ by its success probability $q = 1 - t_s$. In Section 3.2.2, the displayed PMF
   at `main.tex:328` is $P(T_s = j) = p_s(1 - t_s)[1 - p_s(1 - t_s)]^{j-1}$ (success probability
   $q = p_s(1 - t_s)$), while the prose at `main.tex:332` names the failure probability
   $1 - p_s(1 - t_s)$ as the geometric parameter. The formalization follows the displayed PMF
   (`jointErrorWaitingMeasure_map_snd`, `waitingTime_pmf_withTP`), and records the inequivalence of
   `waitingTimeMeasure q` and `waitingTimeMeasure (1 - q)` for `q ≠ 1 / 2` in
   `waitingTimeMeasure_param_ne_complement`.
