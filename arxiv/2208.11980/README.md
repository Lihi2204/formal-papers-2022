# Mean-square consistency of the $f$-truncated $\mathrm{M}^2$-periodogram

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lucia Falconi, Augusto Ferrante, and Mattia Zorzi,
*Mean-square consistency of the $f$-truncated $\mathrm{M}^2$-periodogram*
(`arXiv:2208.11980`, 2022).

## Formalization Notes

In `consistency.tex` (`arXiv:2208.11980`), two analytical steps in
Section 3 do not hold in full generality under the stated assumptions and
are repaired in the Lean 4 formalization:

1. **Square-summability of autocovariance lags and $O(1 / N_{\mathbf{k}})$ variance bounds under
   finite-energy filters (Remark 4, `consistency.tex`, lines 595–612)**:
   - *Statement in source*: Remark 4 (lines 595–601) asserts that if the filter impulse response has
     finite energy, $\sum_{\sigma \in \mathbb{Z}^d} \|\mathbf{M}(\sigma)\|^2 < \infty$ (25),
     without assuming BIBO stability, then inequalities (21)
     ($\mathbb{E}\|\hat{\mathbf{R}}_{\mathbf{k}}\|^2 \le
     \|\mathbf{R}_{\mathbf{k}}\|^2 + C / N_{\mathbf{k}}$) and (22)
     ($\mathbb{E}\|\mathbf{R}_{\mathbf{k}} - \hat{\mathbf{R}}_{\mathbf{k}}\|^2 \le C / N_{\mathbf{k}}$)
     still hold and the autocovariance sequence satisfies
     $\mathbf{R}_{\mathbf{k}} \in \ell_2(\mathbb{Z}^d)$.
   - *Mathematical discrepancy*: Under $\mathbf{M} \in \ell^2(\mathbb{Z}^d)$ alone, Young's
     convolution inequality guarantees $\mathbf{R}_{\mathbf{k}} \in c_0(\mathbb{Z}^d)$
     (`IsFiniteEnergy.tendsto_cofinite_realCovLag` in `RealMultidimConsistency.lean`), whereas both
     $\mathbf{R}_{\mathbf{k}} \in \ell^2(\mathbb{Z}^d)$ and inequalities (21)–(22) can fail.
     Specifically, in dimension $d = 1$ with $m = p = 1$, taking $M(\sigma) = (\sigma + 1)^{-3/5}$
     for $\sigma \ge 0$ and $M(\sigma) = 0$ for $\sigma < 0$ satisfies
     $\sum_{\sigma \in \mathbb{Z}} \|M(\sigma)\|^2 < \infty$
     (`finiteEnergyCounterexampleM` and `isFiniteEnergy_finiteEnergyCounterexampleM` in
     `RealFiniteEnergy.lean`), while $R_u \gtrsim u^{-1/5}$ as $u \to \infty$
     (`realCovLag_sq_finiteEnergyCounterexampleM_ge`), so $\sum_{k \in \mathbb{Z}} \|R_k\|^2 = \infty$
     (`not_summable_realCovLag_sq_finiteEnergyCounterexampleM` in `RealFiniteEnergy.lean`) and at
     lag $k = 0$ the sample covariance mean-square error decays only at rate
     $\mathbb{E}\|R_0 - \hat{R}_0\|^2 = \mathbb{E}\|\hat{R}_0\|^2 - \|R_0\|^2 \gtrsim N_0^{-2/5} \gg 1 / N_0$,
     refuting (21)–(22) (`not_rhat_square_bound_finiteEnergyCounterexampleM` in
     `RealFiniteEnergy.lean`).
   - *Formalization repair*: Assuming both $\mathbf{M} \in \ell^2(\mathbb{Z}^d)$ (`IsFiniteEnergy M`)
     and $\mathbf{R}_{\mathbf{k}} \in \ell^2(\mathbb{Z}^d)$
     (`Summable fun k ↦ ‖realCovLag M k‖ ^ 2`), inequalities (21) and (22) hold
     (`integral_norm_sq_realUnbiasedSampleCov_realLinearFieldL2_le` and
     `integral_norm_sq_sub_realUnbiasedSampleCov_realLinearFieldL2_le` in
     `RealMultidimConsistency.lean`), and the unbiased $f$-truncated periodogram converges in
     $L^2(\mathbb{T}^d)$ mean square to the $L^2(\mathbb{T}^d)$ spectral density
     (`remark3_l2_consistency` in `RealMultidimConsistency.lean`; the Lean identifier retains the
     `remark3_` prefix while corresponding to compiled Remark 4 on lines 595–612).

2. **Lower summation index and cross-term factor in the binomial bias tail bound (Proof of
   Theorem 3, `consistency.tex`, lines 650–652 and 657–660)**:
   - *Statement in source*: In the proof of Theorem 3, the expansion of the squared sum over
     $\Lambda_n$ on lines 650–652 omits the cardinality factor $(2n+1)^d$ multiplying
     $2\sqrt{C / N_{\mathbf{0}}} \sum_{\mathbf{k} \in \Lambda_n} (1 - N_{\mathbf{k}} / N_{\mathbf{0}}) \|\mathbf{R}_{\mathbf{k}}\|$,
     and line 657 states
     $$\sum_{\mathbf{k} \in \Lambda_n} \left(1 - \frac{N_{\mathbf{k}}}{N_{\mathbf{0}}}\right) \|\mathbf{R}_{\mathbf{k}}\| \le \sum_{j=0}^{d} \binom{d}{j} \left(\frac{n}{N}\right)^j \sum_{\mathbf{k} \in \Lambda_n} \|\mathbf{R}_{\mathbf{k}}\|$$
     and concludes on lines 659–660 that this right-hand side converges to $0$ as $N \to \infty$.
   - *Mathematical discrepancy*: Because the binomial sum on line 657 begins at $j = 0$, the
     $j = 0$ summand is $\binom{d}{0}(n/N)^0 = 1$, so $\sum_{j=0}^{d} \binom{d}{j}(n/N)^j \ge 1$
     converges to $1$ as $N \to \infty$ (`tendsto_binomial_sum_from_zero` in
     `TruncationAndSets.lean`). Consequently, the displayed right-hand side converges to
     $\sum_{\mathbf{k} \in \mathbb{Z}^d} \|\mathbf{R}_{\mathbf{k}}\|$ rather than $0$ whenever
     $\sum_{\mathbf{k} \in \mathbb{Z}^d} \|\mathbf{R}_{\mathbf{k}}\| > 0$
     (`IsAdmissibleTruncation.tendsto_binomial_sum_from_zero_mul_lambdaBox_sum` in
     `TruncationAndSets.lean`).
   - *Formalization repair*: Expanding $1 - N_{\mathbf{k}} / N^d$ cancels the $j = 0$ term, so the
     valid binomial tail bound begins at $j = 1$ (`one_sub_lagCount_div_le_sum_choose` in
     `TruncationAndSets.lean`), which converges to $0$ when $f(N)/N \to 0$
     (`tendsto_binomial_tail_zero`), and bounding each square-root summand via
     $\sqrt{a^2 + b} \le a + \sqrt{b}$ yields the exact envelope convergence
     (`tendsto_biased_envelope_sq_of_lag_bound` in `SampleEstimators.lean` and `th_cons_bias` in
     `RealMultidimConsistency.lean`).

## Source & Attribution

- **Title**: *Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram*
- **Author(s)**: Lucia Falconi, Augusto Ferrante, Mattia Zorzi
- **Copyright**: Copyright © 2022 Lucia Falconi, Augusto Ferrante, Mattia Zorzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11980 (`arXiv:2208.11980v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, remarks, and analytical
application properties in `consistency.tex` (`arXiv:2208.11980`) are
formalized in Lean 4 under the namespace `Papers.arxiv_2208_11980` and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Two analytical statement discrepancies in
Section 3 (Remark 4 on lines 595–612 and the binomial bias summation index in Theorem 3's proof on
lines 650–660) are accompanied by compiling counterexamples and sharp repairs documented in
[Formalization Notes](#formalization-notes). Numerical Monte Carlo simulation experiments and plots in Subsections
2.1, 2.2, and 3.1 are empirical illustrations outside the scope of formal proof; every mathematical
statement, benchmark impulse response, inverse-spectrum $L^1([0, 2\pi))$ thresholding graph
recovery property, graphical model matrix, and spectral peak characterization in those subsections
is formalized and proved.

## Module Map

- [`Papers/arxiv-2208.11980.lean`](Papers/arxiv_2208_11980/Umbrella.lean): Umbrella module re-exporting all ten
  submodules below.
- [`Papers/arxiv-2208.11980/TruncationAndSets.lean`](Papers/arxiv_2208_11980/TruncationAndSets.lean): Lattice lag index
  sets $\Xi_{N,\mathbf{k}}$ (`xiSet`), lag sample counts $N_{\mathbf{k}}$ (`lagCount`),
  truncation boxes $\Lambda_n$ (`lambdaBox`), frequency cube $\mathbb{T}^d = [0, 2\pi)^d$
  (`torusCube`), asymptotic truncation admissibility (`IsAdmissibleTruncation`), binomial bias
  tail bounds, and benchmark truncation sequences ($\lfloor N^{1/3}\rfloor$,
  $\lfloor N^{1/4}\rfloor$, $\lfloor N^{0.48}\rfloor$ vs. $\lfloor cN\rfloor$ and constant
  $n = 10$).
- [`Papers/arxiv-2208.11980/NoiseAndModels.lean`](Papers/arxiv_2208_11980/NoiseAndModels.lean): Matrix Frobenius norm
  identities and submultiplicativity, real and circular complex normalized Gaussian white noise
  fields (`IsStdGaussianWhiteNoiseField`, `IsCircularGaussianWhiteNoiseField`), canonical
  product-measure constructions (`stdGaussianFieldMeasure`, `circularGaussianFieldMeasure`),
  BIBO stability (`IsBIBOStable`), finite-energy filters (`IsFiniteEnergy`), lag covariances,
  and power spectral densities.
- [`Papers/arxiv-2208.11980/SampleEstimators.lean`](Papers/arxiv_2208_11980/SampleEstimators.lean): Process autocovariances,
  unbiased and biased finite-sample autocovariances, real and complex $f$-truncated
  $\mathrm{M}^2$-periodograms, Hermitian symmetry, rank-one singularity of the unwindowed 1D
  biased periodogram, and uniform mean-square consistency reduction bounds.
- [`Papers/arxiv-2208.11980/RealMultidim.lean`](Papers/arxiv_2208_11980/RealMultidim.lean): Real-valued multidimensional
  linear random fields (`realLinearField`), $L^4(P)$/$L^2(P)$ moment regularity, zero mean, and
  second-order stationarity (equations (13), (15)).
- [`Papers/arxiv-2208.11980/RealFiniteEnergy.lean`](Papers/arxiv_2208_11980/RealFiniteEnergy.lean): Canonical
  $L^4(P)$/$L^2(P)$ limit realization `realLinearFieldL2` for finite-energy filters
  $\mathbf{M} \in \ell^2(\mathbb{Z}^d)$ (equation (25)), canonical $L^2(\mathbb{T}^d)$
  spectral density `realSpectrumL2`, and Remark 4 counterexamples (`finiteEnergyCounterexampleM`,
  `not_summable_realCovLag_sq_finiteEnergyCounterexampleM`,
  `not_rhat_square_bound_finiteEnergyCounterexampleM`).
- [`Papers/arxiv-2208.11980/RealMultidimConsistency.lean`](Papers/arxiv_2208_11980/RealMultidimConsistency.lean):
  Sample autocovariance expectations, fourth-moment real Isserlis–Wick variance bounds
  (equations (21), (22), (27)), uniform mean-square consistency over $\mathbb{T}^d$ for unbiased
  and biased estimators (Theorems 2 & 3), and $L^2(\mathbb{T}^d)$ spectral consistency (Remark 4,
  `remark3_l2_consistency`).
- [`Papers/arxiv-2208.11980/ComplexMultidim.lean`](Papers/arxiv_2208_11980/ComplexMultidim.lean): Complex multidimensional
  linear random fields (`complexLinearField`), circular complex fourth-moment Wick variance
  bounds, and uniform mean-square consistency over $\mathbb{T}^d$ for unbiased and biased
  $f$-truncated $\mathrm{M}^2$-periodograms (Theorem 4).
- [`Papers/arxiv-2208.11980/Applications.lean`](Papers/arxiv_2208_11980/Applications.lean): Smooth ETFE denominator
  nonvanishing in probability and Runge/low-pass benchmarks (Subsection 2.1), undirected
  graphical model conditional independence graph (`graphicalModelGraph`), $L^1([0, 2\pi))$
  thresholded inverse-spectrum graph (`spectralEntryL1Norm`, `thresholdedGraphicalModelGraph`),
  positive definiteness, matrix inversion perturbation bounds, and vanishing-threshold topology
  recovery in probability (`tendsto_prob_support_recovery_of_threshold`,
  `exists_threshold_tendsto_prob_support_recovery`, `polyTailBound`), 5-node rational Cholesky
  benchmark (Subsection 2.2), and 3D automotive radar rational spectrum unique global peak
  characterization (Subsection 3.1).
- [`Papers/arxiv-2208.11980/Unidimensional.lean`](Papers/arxiv_2208_11980/Unidimensional.lean): Causal and non-causal
  unidimensional specializations (Theorem 1 and Remark 1), stacked joint process cross-spectrum
  consistency (Remark 2, equation (9)), and intended-domain non-vacuity
  instantiations of Theorems 1–4.
- [`Papers/arxiv-2208.11980/GraphicalModelRecovery.lean`](Papers/arxiv_2208_11980/GraphicalModelRecovery.lean):
  End-to-end 1D Gaussian linear process specialization of Subsection 2.2's (Remark 3)
  vanishing-threshold inverse-spectrum topology recovery in probability
  (`remark4_graphicalModel_recovery_bias`, `remark4_graphicalModel_recovery_unbias`,
  `remark4_exists_threshold_graphicalModel_recovery_bias`) and 3-node non-vacuity witness
  (`remark4_graphicalModel_recovery_nondeg3Node`).

## Paper-to-Lean Correspondence

| Paper Reference (`consistency.tex`) | Lean Declaration (`Papers.arxiv_2208_11980`) | Module |
|---|---|---|
| Equation (1) (causal 1D process & BIBO stability) | `IsCausalBIBOStable1D`, `realCausalLinearProcess1D` | `Unidimensional` |
| Theorem 1 (unbiased & biased 1D consistency) | `th_cons_1d_unbias`, `th_cons_1d_bias` | `Unidimensional` |
| Remark 1 (non-causal 1D specialization) | `IsBIBOStable1D`, `realLinearProcess1D`, `remark1_noncausal_1d_unbias`, `remark1_noncausal_1d_bias` | `Unidimensional` |
| Remark 2 (equation (9), cross-spectrum consistency) | `stackProcesses1D`, `realCrossSpectrum1D`, `realCrossUnbiasedPeriodogram1D`, `realCrossBiasedPeriodogram1D`, `remark2_cross_spectrum_consistency_unbias`, `remark2_cross_spectrum_consistency_bias` | `Unidimensional` |
| Subsection 2.1 (equation (12) & benchmarks) | `sisoTransferFunction`, `smoothedETFE`, `tendsto_prob_smoothedETFE_denom_ne_zero`, `rungeImpulseResponse`, `lowPassTransferFunction` | `Applications` |
| Subsection 2.2 (Remark 3, lines 413–423, Fig. 4) | `graphicalModelGraph`, `spectralEntryL1Norm`, `thresholdedGraphicalModelGraph`, `tendsto_prob_posDef_of_mse_tendsto`, `frobenius_norm_inv_sub_inv_le_of_coercive`, `tendsto_prob_support_recovery_of_threshold`, `exists_threshold_tendsto_prob_support_recovery`, `polyTailBound`, `remark4_graphicalModel_recovery_bias`, `remark4_graphicalModel_recovery_unbias`, `remark4_exists_threshold_graphicalModel_recovery_bias`, `benchmarkWInv`, `benchmarkPhiInv`, `benchmarkPhiInv_adj_iff` | `Applications`, `GraphicalModelRecovery` |
| Equations (13)–(8) (multidimensional field & estimators) | `realLinearField`, `IsBIBOStable`, `realUnbiasedSampleCov`, `realBiasedSampleCov`, `realUnbiasedPeriodogram`, `realBiasedPeriodogram`, `IsAdmissibleTruncation` | `NoiseAndModels`, `SampleEstimators`, `RealMultidim`, `TruncationAndSets` |
| Theorem 2 (unbiased multidimensional consistency) | `th_cons_unbias` | `RealMultidimConsistency` |
| Remark 4 (equation (25), finite-energy $L^2(\mathbb{T}^d)$ consistency & counterexamples) | `realLinearFieldL2`, `realSpectrumL2`, `remark3_l2_consistency`, `finiteEnergyCounterexampleM`, `not_summable_realCovLag_sq_finiteEnergyCounterexampleM`, `not_rhat_square_bound_finiteEnergyCounterexampleM` | `RealFiniteEnergy`, `RealMultidimConsistency` |
| Theorem 3 (biased multidimensional consistency) | `th_cons_bias` | `RealMultidimConsistency` |
| Theorem 4 (equation (28), complex multidimensional consistency) | `th_cons_complex_unbias`, `th_cons_complex_bias` | `ComplexMultidim` |
| Subsection 3.1 (equation (29) peak location) | `radarSpectrum`, `radarSpectrum_le_peak`, `radarSpectrum_eq_peak_iff` | `Applications` |
