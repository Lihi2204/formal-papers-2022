# Optimization of a Reed–Solomon Code-Based Protocol Against Blockchain Data Availability Attacks (`arXiv:2201.08261v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Optimization of a Reed-Solomon code-based protocol against blockchain data availability attacks*
- **Author(s)**: Paolo Santini, Giulia Rafaiani, Massimo Battaglioni, Franco Chiaraluce, Marco Baldi
- **Copyright**: Copyright © 2022 Paolo Santini, Giulia Rafaiani, Massimo Battaglioni, Franco Chiaraluce, Marco Baldi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.08261 (`arXiv:2201.08261v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 development formalizes all mathematical definitions, exact coding-theoretic and
probabilistic results, simplified-model derivations (Proposition 1), asymptotic bounds, and
blockchain parameter identities from `arXiv:2201.08261v1` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- All paper declarations live inside `namespace Papers.arxiv_2201_08261` and build directly on
  canonical reusable theories of 2D Reed–Solomon product codes
  (`PaperLib.InformationTheory.Coding.ReedSolomonProduct`, extending
  `PaperLib.InformationTheory.TensorCode.Basic` and `PaperLib.InformationTheory.Coding.ReedSolomon`)
  and finite-population group-drawing coupon-collector distributions
  (`PaperLib.Probability.CoveringHittingTimes.GroupCouponMeasure`, extending
  `PaperLib.Probability.CoveringHittingTimes.GroupCouponCollector`).
- Two compiled statement discrepancies identified during formalization (`eq:mean_t` in
  `background.tex:24-27` and the strict-CDF threshold `(γ + β - 1)n - 1` in `buterin.tex:87`)
  are repaired and accompanied by explicit finite-carrier counterexamples under
  `## Formalization Notes` below.
- Empirical Monte Carlo simulations and numerical parameter-search grids (Figures 1–3 and the
  empirical optimal-rate search rows of Table 1 in `results.tex`) are outside the scope of
  symbolic theorem proving; the underlying analytical equations (`eq:epsilon`, `eq:s_lower_bound`,
  `eq:medium_s_approx`, `eq:s_approx`, `componentDim`, `blockHeaderBits`, `downloadedDataBits`),
  asymptotic convergence bounds, and exact Ethereum parameter checks (`q = 2^256`, `q = 2^2048`,
  component dimension `k'`, header size `31232` bits, and total download `88576` bits) are
  formally proved.

## Module Map

- [`Papers/arxiv_2201_08261.lean`](Papers/arxiv_2201_08261/): root public module importing the
  three paper modules below.
- [`Defs.lean`](Papers/arxiv_2201_08261/Defs.lean): definitions for `twoDRSMinRecoveryFrac`, `twoDRSAsympRecoveryFrac`,
  `revealedFraction`, `noDecThreshold`, `noDecThresholdPaper`, `prNoDec`, `prNoDecPaper` (via
  canonical `ProbabilityTheory.stadjeGroupProb`), `prDenyOfCount`, `adversarialSuccessProb`,
  `expectedDistinctSamples`, `realChoose`, `simplifiedSuccessProb`, `simplifiedSuccessProbReal`,
  `mediumSampleApprox`, `asympSampleApprox`, `componentDim`, `blockHeaderBits`, and
  `downloadedDataBits`, plus their definitional `_def` equations and `realChoose_natCast`.
- [`ProtocolAnalysis.lean`](Papers/arxiv_2201_08261/ProtocolAnalysis.lean): Sections II and III (`background.tex`,
  `buterin.tex`), covering:
  - exact group-coupon expectation `groupCoupon_expect_intersect`, full-universe case
    `groupCoupon_expect_univ`, necessary/sufficient equality characterization
    `erratum_mean_t_eq_iff`, counterexample `erratum_mean_t_counterexample`, and Stadje strict CDF
    identities (`groupCoupon_strictCDF_eq`, `groupCoupon_strictCDF_eq_sum`);
  - 1D and 2D Reed–Solomon dimension, Hamming distance, erasure recovery, sharpness, `O(1/n')`
    asymptotics, and `R' = 1/2` specialization (`oneDRS_erasure_recovery`, `twoDRS_code_params`,
    `twoDRS_sharp_erasure_limit`, `twoDRS_asymp_bound`, `twoDRS_halfRate_erasure_limit`);
  - Condition A/B equivalences (`revealedFraction_lt_gamma_iff`, `min_withheld_undecodable`),
    sharp CDF repair (`prNoDec_eq_zero_of_le`, `prNoDec_eq_measure_undecodable`,
    `prNoDec_eq_measure_undecodable_twoDRS`), counterexample `erratum_noDec_threshold_counterexample`,
    evasion probability `prDenyOfCount_eq_measure_exists_disjoint`, total-probability decomposition
    `adversarialSuccessProb_partition`, and `[9, 4, 4]_5` witness `asbk_zmod5_protocol_witness`.
- [`SimplifiedModel.lean`](Papers/arxiv_2201_08261/SimplifiedModel.lean): Sections IV and V (`implementation.tex`,
  `results.tex`), covering:
  - expected union size `simplified_expected_samples_eq`, monotonicity, and convergence `x* → n`
    (`tendsto_expectedDistinctSamples_atTop`);
  - Proposition 1 (`simplifiedSuccessProb_lt`, `prop_probability_case_ge`,
    `prop_probability_real`, `prop_probability_twoDRS`, `simplifiedSuccessProb_nonneg`,
    `simplifiedSuccessProb_le_one`);
  - asymptotic feasibility bounds and 2D-RS/asymptotic specializations
    (`product_ms_strict_bound`, `expected_gt_of_product_ms_ge`,
    `product_ms_strict_bound_twoDRS`, `expected_gt_of_product_ms_ge_twoDRS`,
    `product_ms_strict_bound_asymp`, `expected_gt_of_product_ms_ge_asymp`,
    `abs_mul_log_one_sub_div_add_le`), large-network `x* = n` inversion
    (`simplified_limit_inversion`), falling-ratio bounds (`choose_div_choose_ge_pow`,
    `choose_div_choose_le_pow_pred`), logarithmic `m`-scaling (`asympSampleApprox_mul_sub`), and
    `O(1/m + ε)` error bounds (`abs_mediumSampleApprox_sub_asympSampleApprox_le`);
  - blockchain bit-packing capacity (`capacity_packing_le`), download cost decomposition
    (`downloadedDataBits_eq_decomposition`), Ethereum numerical checks
    (`ethereum_componentDim_q256`, `ethereum_componentDim_q2048`,
    `ethereum_downloadedDataBits_q2048`), and `ZMod 5` benchmarks (`zmod5_twoDRS_benchmark`,
    `prop_probability_twoDRS_witness`).

### Supporting General Theory

- [`PaperLib/InformationTheory/Coding/ReedSolomonProduct.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ReedSolomonProduct.lean):
  tensor-product nontriviality (`CodingTheory.tensorProduct_ne_bot_iff`), erasure threshold and
  sharpness, iterative slice-peeling stalled-set bound and single-step uniqueness on
  `TauCeti.LinearCode.tensorProduct`, and `CodingTheory.reedSolomonProductCode`.
- [`PaperLib/Probability/CoveringHittingTimes/GroupCouponMeasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/CoveringHittingTimes/GroupCouponMeasure.lean):
  independent uniform fixed-size subset draws (`ProbabilityTheory.groupCouponMeasure`), product-PMF
  bridge (`groupCouponMeasure_eq_pmfToMeasure`), exact expectation (`integral_groupCouponCount`),
  exact PMF (`groupCouponMeasure_real_count_eq`), and Stadje's strict CDF derived from
  `ProbabilityTheory.stadjeGroupProb_eq_prob` (`groupCouponMeasure_real_count_lt`).

## Formalization Notes

During formalization of `arXiv:2201.08261v1`, two minor repairable statement discrepancies in the
compiled LaTeX source were identified and paired with compiling finite-carrier counterexamples and
sharp repairs in [`ProtocolAnalysis.lean`](Papers/arxiv_2201_08261/ProtocolAnalysis.lean):

1. **Group-drawing coupon collector mean prefactor (`background.tex:24-27`, )**:
   - *Compiled statement*: For a population set $V$ of size $v$, a target subset $W \subseteq V$ of
     size $w$, and $y$ independent uniform draws $J_1, \dots, J_y$ of $z$ distinct elements from
     $V$, the random variable $t = |W \cap \bigcup_{i=1}^y J_i|$ is stated to have expected value
     $\langle t \rangle = v(1 - (1 - z/v)^y)$.
   - *Discrepancy and sharp repair*: By linearity of expectation across the $w$ elements of $W$,
     the leading factor is $w = |W|$ rather than $v = |V|$, giving
     $\mathbb{E}[t] = w(1 - (1 - z/v)^y)$ (`Papers.arxiv_2201_08261.groupCoupon_expect_intersect`).
     As shown in `Papers.arxiv_2201_08261.erratum_mean_t_eq_iff`, the printed expression agrees
     with $\mathbb{E}[t]$ if and only if $W = V$, $y = 0$, or $z = 0$ (in `implementation.tex:33`,
     where $W = V$ and $w = v = n$, the two expressions coincide).
   - *Counterexample (`Papers.arxiv_2201_08261.erratum_mean_t_counterexample`)*: On
     $V = \{0, 1, 2, 3\}$ ($v = 4$), $W = \{0, 1\} \subseteq V$ ($w = 2$), $y = 1$, and $z = 2$,
     the expectation under `ProbabilityTheory.groupCouponMeasure V 1 2` is $1$, whereas the printed
     formula yields $4(1 - (1 - 2/4)^1) = 2 \neq 1$.

2. **Strict-CDF threshold for Condition A (`buterin.tex:87`)**:
   - *Compiled statement*: Condition A holds when $\varphi = 1 - \beta + t/n < \gamma$. To evaluate
     $\mathrm{Pr}[\textsf{NoDec}] = \mathrm{Pr}[\varphi < \gamma]$, `buterin.tex:87` instructs
     plugging $x = (\gamma + \beta - 1)n - 1$ into the strict CDF  for
     $\mathrm{Pr}[t < x]$.
   - *Discrepancy and sharp repair*: For integer $t$, $1 - \beta + t/n < \gamma$ is equivalent to
     $t < (\gamma + \beta - 1)n$, so subtracting $1$ from the strict cutoff $x$ drops the boundary
     value $t = (\gamma + \beta - 1)n - 1$ (where $\varphi = \gamma - 1/n < \gamma$ still holds).
     Setting `noDecThreshold gamma beta n = Nat.ceil ((gamma + beta - 1) * n)` gives the exact
     identity `Papers.arxiv_2201_08261.prNoDec_eq_measure_undecodable`.
   - *Counterexample (`Papers.arxiv_2201_08261.erratum_noDec_threshold_counterexample`)*: On the
     $[9, 4, 4]_5$ two-dimensional Reed–Solomon product code over $\mathbb{F}_5$ ($n' = 3$,
     $k' = 2$, $n = 9$, $\gamma = 2/3$) with $|E| = 5$ ($\beta = 5/9$), $m = 2$, and $s = 2$,
     Condition A holds iff $t < 2$ and has true probability $89 / 324$, whereas evaluating
      at $x = (\gamma + \beta - 1)n - 1 = 1$ (`prNoDecPaper`) yields
     $1 / 36 \neq 89 / 324$.

## Verification

Verified under Lean `v4.36.0` (`warningAsError = true`, standard Lean axioms only) via scoped
`lake build --no-ansi -q`, `runLinter --no-build`, and `module-system`.
