# Quantization for the Mixtures of Overlap Probability Distributions

Lean 4 formalization of *Quantization for the mixtures of overlap probability distributions* (`arXiv:2207.14152v2`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and missing hypotheses observed in `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`) during formalization, together with their compiling Lean 4 counterexamples and amended statements.

### 1. Propositions 2.3 and 2.5 (Section 2): Normalization and Endpoint Constraint

- **Statement discrepancies**:
  1. Both propositions state optimal quantization formulas for the normalized conditional probability measure $P(\cdot|_{[a, b]}) = P(\cdot \cap [a, b]) / P([a, b])$ where $P$ has constant density $t$ on $[a, b]$, while reporting the unnormalized distortion formulas $t(b - a)^3 / (12 n^2)$ and $\frac{t}{12 n^2}(b - a_1)^3 + \frac{t}{3}(a_1 - a)^3$. Normalization by $P([a, b]) = t(b - a)$ yields conditional quantization errors $(b - a)^2 / (12 n^2)$ and $(b - a)^2 / (3 (2n + 1)^2)$, which coincide with the displayed $t$-weighted formulas only when $t(b - a) = 1$.
  2. Proposition 2.5 considers an optimal $(n+1)$-means containing $b$ without stating the endpoint constraint $b \in \alpha$ in $V_{n+1}$; without requiring $b \in \alpha$, unconstrained $(n+1)$-means achieves strictly smaller distortion. Proposition 2.5 also leaves $a_1$ implicit inside its displayed error formula (uniquely fixed at $a_1 = a + (b - a)/(2n + 1)$).
- **Counterexample and formalization**:
  - `prop55_normalized_counterexample` (`IntervalQuantization.lean`): for `P = overlapUniformMeasure (1 / 2)` (`t = 1 / 2` on `[0, 1 / 2]`), the conditional `1`-st quantization error is `1 / 48`, whereas `(1 / 2 - 0)^3 * (1 / 2) / 12 = 1 / 192`.
  - `prop56_discrepancy_counterexample` (`LargeExamples.lean`): for the same conditional measure `[0, 1 / 2]` with `n = 1` (`2`-means), the endpoint-constrained distortion containing `1 / 2` is `1 / 108`, which differs from the unnormalized formula `1 / 432` and strictly exceeds the unconstrained `2`-nd quantization error `1 / 192`.
  - `prop55_unnormalized`, `prop55_normalized`, `prop56_unnormalized`, `prop56_normalized`, and `rightEndpointUniformCodebook_eq_parametric` (`IntervalQuantization.lean`) formalize both the unnormalized $t$-weighted and normalized conditional forms with explicit $b \in \alpha$.

### 2. Remark 3.1, Proposition 3.7 (Section 3), and Main Theorem 1.3: Breakdown of Global Symmetry at $n = 6$ and $n = 9$

- **Statement discrepancies**:
  - Remark 3.1 (and clause (i) of Main Theorem 1.3) claims that for $p = 1/2$, one may assume without loss of generality that every optimal set of $n$-means is symmetric about $3/4$ (containing $3/4$ for odd $n$ and placing equal numbers of points on both sides of $3/4$). Proposition 3.7 invokes Remark 3.1 to claim that $\{1/8, 3/8, 5/8, 7/8, 9/8, 11/8\}$ is globally optimal for $n = 6$ with $V_6 = 1/192$.
  - Global symmetry holds unconditionally for $n = 1, 2, 3, 4, 5$, but fails for $n = 6$ and $n = 9$: placing a cluster shifted slightly across the density jump at $1/2$ yields strictly smaller distortion than the optimal symmetric codebook.
- **Counterexample and formalization**:
  - `remark31_symmetry_counterexample` (`SmallN.lean`) and `prop6_six_means_not_globally_optimal` (`SixMeans.lean`) verify that `{3/20, 9/20, 27/40, 9/10, 23/20, 11/8}` is not symmetric about `3/4` and has distortion `7961 / 1536000 < 1 / 192`, so `symmetricSixCodebook` is not a globally optimal $6$-means (`quantizationError (overlapUniformMeasure (1 / 2)) 6 ≤ 7961 / 1536000 < 1 / 192`).
  - `asymNineCodebook_counterexample` and `example_nine_means_not_globally_optimal` (`AlgorithmOptimality.lean`) verify that the asymmetric $9$-point codebook `asymNineCodebook = {1/10, 3/10, 76/150, 65/100, 794/1000, 938/1000, 1098/1000, 1259/1000, 1420/1000}` has $2 \ne 3$ sites in $[0, 1/2]$ and achieves distortion `48694829 / 21600000000 < 409 / 178608`, so `optimalSymmetricNineCodebook` is not globally optimal (`quantizationError (overlapUniformMeasure (1 / 2)) 9 ≤ 48694829 / 21600000000 < 409 / 178608`).
  - `prop1_two_means`, `prop2_three_means` (`SmallN.lean`), `prop3_four_means`, and `prop4_five_means` (`FourFive.lean`) prove global optimality and uniqueness for $2 \le n \le 5$ without assuming symmetry; `prop6_six_means_symmetric` (`SixMeans.lean`) and Section 4 formalize optimality within the class of symmetric quantizers (`IsOptimalSymmetricQuantizer`).

### 3. Lemma 3.6 (Section 3): Proof Reliance on Remark 3.1 and Odd-$n$ Center Site

- **Note**: The proof of Lemma 3.6 invokes Remark 3.1 for $n \ge 6$ and claims that $\alpha_n \cap (1/2, 3/4) = \emptyset$ forces $V_n \ge 2 \int_{1/2}^{3/4} (x - 1/2)^2\,dx = 1/96$, overlooking that when $n$ is odd a symmetric codebook contains $3/4$, which changes the Voronoi boundary on $(1/2, 3/4)$.
- **Formalization**: The statement of Lemma 3.6 itself is true unconditionally without assuming symmetry. `lemma3_interval_membership` (`SixMeans.lean`) proves via Voronoi centroid bounds that every optimal $n$-means ($n \ge 4$) meets both $(0, 1/2)$ and $(1/2, 3/4)$, and `lemma3_symmetric_interval_membership` proves the analogous property for every optimal symmetric $n$-means ($n \ge 4$).

### 4. Lemmas 4.4 and 4.5 (Section 4): Symmetry Scope, Inductive Gap, and Typo

- **Statement & proof discrepancies**: Both lemmas rely implicitly on Remark 3.1 to restrict to symmetric quantizers and assert the inductive step from $N$ to $N + 2$ by stating that calculating $V(\ell, N + 4 - \ell)$ yields the claim without establishing the underlying discrete convexity/submodularity property (and the proof of Lemma 4.4 writes $\gamma_{N+2}$ in place of $\gamma_{N+4}$ in the second branch).
- **Formalization**: `lemma24_interlacing` and `lemma25_interlacing` (`MongeInterlacing.lean`) prove both interlacing statements rigorously for optimal symmetric $n$-means (`IsOptimalSymmetricQuantizer`) via the strict Monge quadrangle inequality for `overlapUniformDensity (1 / 2)` on $[0, 3/4]$, strict cut/centroid interlacing, and $(N, k)$-submodularity.

### 5. Definition 4.6 and Proposition 4.2 (Section 4): Exclusion of $(1, 1)$ and Empty Critical Sets

- **Statement discrepancies**:
  1. Definition 4.6 excludes $(1, 1)$ from the domain $\mathbb{N} \times \mathbb{N} \setminus \{(1, 1)\}$ of $F(k, m) = \min\{V1(k, m), V2(k, m)\}$, even though the Section 4 algorithm applies to $n = 5$ where $(k, m) = (1, 1)$ is optimal.
  2. Definition 4.6 defines $F(k, m)$ as a real-valued function everywhere on its domain, whereas for numerous $(k, m)$ pairs either one branch (`V2(1, m)` for all $m \ge 1$; `V1(1, m)` for all $m \ge 2$, leaving the `k = 1, m ≥ 2` case of Proposition 4.2 vacuous) or both critical systems (`(1, 3)`, `(2, 2)` for $n = 9$ and `(13, 12)`, `(14, 11)` for $n = 50$) admit no centroidal straddling solution.
- **Witnesses & repairs**:
  - `FEven` and `FOdd` (`SymmetricReduction.lean`) take values in `WithTop ℝ`, returning `⊤` when both solution sets are empty.
  - `FEven_one_one` and `FOdd_one_one` (`Algorithm.lean`) verify finite evaluations at $(1, 1)$ matching $V_4$ and $V_5$.
  - `V2EvenSet_one_eq_empty`, `V2OddSet_one_eq_empty` (`SymmetricStraddle.lean`), `V1EvenSet_one_ge_two_eq_empty`, `V1OddSet_one_ge_two_eq_empty` (`AlgorithmConvexity.lean`), `FEven_one_two_eq_top`, `FOdd_one_three_eq_top`, `FOdd_two_two_eq_top` (`Algorithm.lean`), `FEven_thirteen_twelve_eq_top`, and `FEven_fourteen_eleven_eq_top` (`LargeExamples.lean`) prove emptiness (`⊤`) of the unsolvable systems (showing in particular that `FEven 1 m = ⊤` and `FOdd 1 m = ⊤` for all $m \ge 2$).

### 6. Section 4 Algorithm (Subsection 4.9): Loop Target, $V_2$-Optimal Boundary Cases, and General Optimality

- **Algorithmic & proof gaps**:
  1. Steps `(ii)–(iii)` state "replace $k$ by $k - 1$ [resp. $k + 1$] and return" without specifying that execution returns to step `(ii)` rather than step `(i)`, and step `(ii)` for $n = 9$ evaluates $F(1, 3) < F(2, 2)$ where both critical sets are empty (`⊤`).
  2. Subsection 4.9 concludes for all $n \ge 5$ that the descent algorithm returns the unique optimal left count $(k, m)$ without proving that $a(n)$ lies in (or enters) the admissible `V1` locus, discrete convexity of $V1(k, \lfloor n/2 \rfloor - k)$, uniform domination over $V2$, or exact handling of boundary cases ($n = 9, 12$ where $L_1(n) = \lfloor n / 3 \rfloor$ and `V2` strictly beats `V1`, e.g., `FOdd_three_one_eq : FOdd 3 1 = 409 / 178608 < 1 / 432 = V1(3, 1)`).
- **Formalization & resolution**:
  - `algoStep` and `algoRun` (`Algorithm.lean`) iterate returning to step `(ii)` using `WithTop ℝ` ordering (so `⊤ < ⊤` evaluates to false at `n = 9`), and `algoStep_algoRun_eq` / `algoRun_local_min` prove termination within $\lfloor n / 2 \rfloor$ steps and local minimality for all $n \ge 4$.
  - `v1Cost_strict_midpoint_convex` (`AlgorithmConvexity.lean`), `algoCost_kStar_le_and_lt` (`AlgorithmBounds.lean`), `small_n_algo_spec` (`AlgorithmSmallBounds.lean`), `aSeq_le_kStar_large` and `kStar_upper_large` (`AlgorithmLargeBounds.lean`), and `not_both_sq_of_large` / `optimalSymmetric_left_card_eq_algoRun` / `section4_algorithm_exactness` (`AlgorithmOptimality.lean`) supply the missing global proof unconditionally for **all $n \ge 5$** within symmetric quantizers (`IsOptimalSymmetricQuantizer`): for every $n \ge 5$, `algoRun n = kStar n` finitely minimizes `algoCost n` globally, and every optimal symmetric $n$-means has `(distortionError : WithTop ℝ) = algoCost n (algoRun n)` and unique left/right site counts `k = algoRun n`, `m = n / 2 - algoRun n` (while concrete `n = 5, 6, 9, 50, 1001` are also verified explicitly in `Algorithm.lean` and `LargeExamples.lean`).

## Source & Attribution

- **Title**: *Quantization for the mixtures of overlap probability distributions*
- **Author(s)**: Asha Barua, Angelina Chavera, Ivan Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2207.14152 (`arXiv:2207.14152v2`); arXiv math.PR (2025); compiled source `08.02.2025.Overlap_mixed_distribution.tex`
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

All definitions, lemmas, propositions, remarks, and computational examples in Sections 1–4 of the compiled TeX source are formalized under standard Lean axioms without additional axioms or conjectured hypotheses:

- **Sections 1–2 (General quantization & overlap mixture)**: Quantization error and distortion (`ProbabilityTheory.binaryMixtureMeasure`, `minSqDist`, `distortionError`, `quantizationError`, `IsOptimalQuantizer`), the Wasserstein quantization bridge (`quantizationError_eq_wassersteinQuantizationError_sq`), Voronoi optimality conditions and exact cardinality $n$ on `EuclideanSpace ℝ (Fin d)` under `MemLp id 2 P` and `(Measure.support P).Infinite` (Proposition 1.1: `voronoi_measure_pos`, `voronoi_frontier_measure_zero`, `optimal_quantizer_centroid`, `card_eq_of_isOptimalQuantizer`), compact-interval existence (`exists_isOptimalQuantizer_of_support_Icc`), the overlap uniform mixture `overlapUniformMeasure p = ProbabilityTheory.binaryMixtureMeasure p (TauCeti.Probability.uniformMeasure 0 1) (TauCeti.Probability.uniformMeasure (1 / 2) (3 / 2))`, its mean and variance (Lemma 2.1), optimal $1$-mean (Note 2.2), and uniform-interval quantization (Propositions 2.3 and 2.5, formalized in both unnormalized constant-density and normalized `TauCeti.Probability.uniformMeasure` conditional-probability forms).
- **Section 3 ($p = 1/2$, small $n$)**: Reflection symmetry about $3/4$, unconditional global optimality and uniqueness for $n = 1, 2, 3, 4, 5$ (Propositions 3.2–3.5 without assuming Remark 3.1), unconditional interval membership in $(0, 1/2)$ and $(1/2, 3/4)$ for all optimal $n$-means with $n \ge 4$ (Lemma 3.6), explicit asymmetric counterexamples for $n = 6$ (`{3/20, 9/20, 27/40, 9/10, 23/20, 11/8}` achieving `7961/1536000 < 1/192`, `remark31_symmetry_counterexample`, `prop6_six_means_not_globally_optimal`) and $n = 9$ (`asymNineCodebook` achieving `48694829/21600000000 < 409/178608`, `asymNineCodebook_counterexample`, `example_nine_means_not_globally_optimal`), and unique symmetric $6$-means optimality (Proposition 3.7).
- **Section 4 ($p = 1/2$, $n \ge 5$)**: Because global reflection symmetry breaks at $n = 6$ and $n = 9$, all Section 4 theorems (and Main Theorem 1.3) are proved precisely for optimal symmetric quantizers (`IsOptimalSymmetricQuantizer`). Propositions 4.1–4.3, Lemmas 4.4–4.5 (proved via Monge submodularity and strict cut/centroid interlacing on $[0, 3/4]$), `FEven`/`FOdd` in `WithTop ℝ` (Definition 4.6, with Proposition 4.2 `k = 1, m ≥ 2` vacuity `V1EvenSet_one_ge_two_eq_empty` / `V1OddSet_one_ge_two_eq_empty`), the harmonic starting sequence `aSeq` (Definition 4.7), symmetric conjunction reconstruction (Remark 4.8), general termination and local minimality of the Section 4 local-descent algorithm (`algoRun`, for all $n \ge 4$), and **unconditional Section 4 Algorithm Exactness for all $n \ge 5$** (`section4_algorithm_exactness`: `algoRun n = kStar n`, finiteness and global `algoCost n` minimality, exact optimal symmetric distortion equality `distortionError = algoCost n (algoRun n)`, and unique left/right site counts `k = algoRun n, m = n / 2 - algoRun n`, alongside concrete reconstructions for `n = 5, 6, 9, 50, 1001`). (`Density.pdf` and `Figure2.pdf` referenced in the TeX are not present in the source bundle.)

See `## Formalization Notes` for full details and compiling counterexamples for all source discrepancies.

## Module Map

- `Papers/arxiv_2207_14152.lean`: Root export importing all modules below.
- `Basic.lean`: `minSqDist`, `distortionError`, `quantizationError`, `IsOptimalQuantizer`, and Wasserstein/Voronoi bridges (`ProbabilityTheory.binaryMixtureMeasure`, `Metric.voronoiCell`, `MeasureTheory.quantizationCoupling`, `quantizationError_eq_wassersteinQuantizationError_sq`).
- `VoronoiConditions.lean`: Proposition 1.1 (`voronoi_measure_pos`, `voronoi_frontier_measure_zero`, `optimal_quantizer_centroid`) and `card_eq_of_isOptimalQuantizer` on `EuclideanSpace ℝ (Fin d)` under `MemLp id 2 P` and `P.support.Infinite`, plus `exists_isOptimalQuantizer_of_support_Icc`.
- `OverlapMeasure.lean`: `overlapUniformDensity`, `overlapUniformMeasure`, `overlapUniformMeasure_eq_binaryMixtureMeasure` via `TauCeti.Probability.uniformMeasure`, `support_overlapUniformMeasure_infinite`, Lemma 2.1 (`overlapUniformMeasure_expectation`, `overlapUniformMeasure_variance`), Note 2.2 (`optimal_one_mean_overlapUniform`), and reflection invariance for $p = 1/2$.
- `IntervalQuantization.lean`: Propositions 2.3 and 2.5 (`uniformIntervalCodebook`, `prop55_unnormalized`, `prop55_normalized`, `prop55_normalized_counterexample`, `rightEndpointUniformCodebook`, `prop56_unnormalized`, `prop56_normalized`) reusing `TauCeti.Probability.uniformMeasure`.
- `SmallN.lean`: `IsSymmetricCodebook`, `IsOptimalSymmetricQuantizer`, `remark31_symmetry_counterexample`, `prop1_two_means` ($n = 2$), and `prop2_three_means` ($n = 3$).
- `FourFive.lean`: `optimalFourCodebook`, `prop3_four_means` ($n = 4$), `optimalFiveCodebook`, and `prop4_five_means` ($n = 5$).
- `SixMeans.lean`: `lemma3_interval_membership`, `lemma3_symmetric_interval_membership`, `symmetricSixCodebook`, `prop6_six_means_symmetric`, and `prop6_six_means_not_globally_optimal`.
- `GeneralN.lean`: `IsSymmSplitEven`, `IsSymmSplitOdd`, `V1Even`–`V2Odd`, and Propositions 4.1–4.3 (`prop71_even`/`_odd`, `prop72_even`/`_odd`, `prop73_even`/`_odd`).
- `MongeVariance.lean`: Interval-variance Monge cost on $[0, 3/4]$, strict Monge quadrangle inequality, strict cut/centroid interlacing, and discrete convexity/submodularity.
- `MongeInterlacing.lean`: Right-fixed endpoint partitions for odd $n$ and formal proofs of Lemmas 4.4–4.5 (`lemma24_interlacing`, `lemma25_interlacing`).
- `UniformPartitions.lean`: Closed-form partition costs on $[0, 1/2]$ and $[1/2, 3/4]$, plus universal $(p, D)$ straddling quadratic `straddleQuad` and `straddleHalfCost`.
- `SplitOptimality.lean`: Universal straddling-cell reduction for optimal $N$-partitions and right-fixed partitions (`optimalPartition_even_straddle`, `optimalRightFixed_odd_straddle`).
- `StraddleBounds.lean`: Constructive cut bounds (`mkStraddleCuts`), discrete convexity tail elimination, and certified rational/integer root brackets.
- `HarmonicSequence.lean`: Definition 4.7 (`aSeq`), general admissibility bounds `aSeq_bounds`, exact values `a(1)` through `a(50)` (`aSeq_values_one_to_fifty`), and `aSeq_1001` (`a(1001) = 304`).
- `SymmetricReduction.lean`: `IsCentroidalCodebook`, Definition 4.6 (`V1EvenSet`–`V2OddSet`, `FEven`, `FOdd` in `WithTop ℝ`), and cut-induced centroidal criteria.
- `SymmetricStraddle.lean`: Boundary exclusions, `(1, 1)` corner cases, emptiness of `V2(1, m)` (`V2EvenSet_one_eq_empty`, `V2OddSet_one_eq_empty`), and forward reductions from `V1`/`V2` to `straddleQuad` roots.
- `CutDistortion.lean`: Exact distortion formula `distortionError_cut_symmetric` and evaluation identities for `mkStraddleCuts`.
- `SymmetricRealization.lean`: Converse realization of symmetric centroidal codebooks from `straddleQuad` roots (`exists_symmSplitEven_of_straddleRoot`, `exists_symmSplitOdd_of_straddleRoot`).
- `SymmetricOptimality.lean`: Equivalence between optimal symmetric quantizers and `FEven`/`FOdd` minima, plus tail-elimination certificates (`lt_FEven_left_tail`–`lt_FOdd_right_tail`).
- `Algorithm.lean`: `FEven_one_one`, `FOdd_one_one`, Remark 4.8 (`rem90_reconstruction_even`, `rem90_reconstruction_odd`), `algoCost`, `algoStep`, `algoRun`, `algoStep_algoRun_eq`, `algoRun_local_min`, and Section 4 algorithm examples for `n = 5, 6, 9` (`optimalSymmetricNineCodebook`, `example_nine_means_symmetric`).
- `LargeExamples.lean`: Section 4 algorithm examples `n = 50` (`algoRun_fifty`, `example_fifty_left_card`, `example_fifty_reconstruction`) and `n = 1001` (`algoRun_1001`, `example_1001_left_card`, `example_1001_reconstruction`), plus `prop56_discrepancy_counterexample`.
- `AlgorithmConvexity.lean`: Exact `inV1Locus` characterization, Proposition 4.2 (`k = 1, m ≥ 2`) vacuity (`V1EvenSet_one_ge_two_eq_empty`, `V1OddSet_one_ge_two_eq_empty`), singleton `V1` sets, and strict discrete midpoint convexity (`v1Cost_strict_midpoint_convex`).
- `AlgorithmBounds.lean`: Lower endpoint `L1` (`L1_spec`), `algoCost_lt_top_iff`, uniform `V2` elimination (`v1Cost_lt_V2_of_gt_L1`, `algoCost_L1_eq_v1Cost_of_lt`), minimizer `kStar` (`kStar_spec`), and global `algoCost` optimality (`algoCost_kStar_le_and_lt`).
- `AlgorithmSmallBounds.lean`: Certified `5 ≤ n < 400` starting/minimality bounds (`small_n_algo_spec`) and rational `H_{200}` enclosure (`harmonicSqSumQ_200_bounds`).
- `AlgorithmLargeBounds.lean`: Large-`n` (`400 ≤ n`) 1D derivative bounds (`qNi`, `hasDerivAt_v1Irr_sqrt`), harmonic starting lower bound (`aSeq_large_interval_bounds`, `aSeq_le_kStar_large`), and positive bivariate cone upper bound (`kStar_upper_large`: `26 * kStar n < 8 * n + 13`).
- `AlgorithmOptimality.lean`: `v1DiscNat` irrationality/modulo-$3$ separation (`v1Cost_adj_ne_of_not_both_sq`, `not_both_sq_of_not_dvd_three`), large-`n` (`400 ≤ n`) non-simultaneous-square proof (`not_both_sq_of_large`), unconditional `∀ n ≥ 5` Section 4 Algorithm Exactness (`algoRun_eq_kStar`, `optimalSymmetric_distortion_eq_algoCost`, `optimalSymmetric_left_card_eq_algoRun`, `section4_algorithm_exactness`), and explicit $9$-point asymmetric counterexample (`asymNineCodebook`, `asymNineCodebook_counterexample`, `example_nine_means_not_globally_optimal`).
