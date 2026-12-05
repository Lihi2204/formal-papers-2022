module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11980.Applications
public import Papers.arxiv_2208_11980.ComplexMultidim
public import Papers.arxiv_2208_11980.GraphicalModelRecovery
public import Papers.arxiv_2208_11980.NoiseAndModels
public import Papers.arxiv_2208_11980.RealFiniteEnergy
public import Papers.arxiv_2208_11980.RealMultidim
public import Papers.arxiv_2208_11980.RealMultidimConsistency
public import Papers.arxiv_2208_11980.SampleEstimators
public import Papers.arxiv_2208_11980.TruncationAndSets
public import Papers.arxiv_2208_11980.Unidimensional

/-!
# Mean-Square Consistency of the $f$-Truncated $\mathrm{M}^2$-Periodogram (`arXiv:2208.11980`)

Complete Lean 4 formalization of Lucia Falconi, Augusto Ferrante, and Mattia Zorzi,
*Mean-square consistency of the $f$-truncated $\mathrm{M}^2$-periodogram*
(`arXiv:2208.11980`, 2022), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module Map

- `Papers.«arxiv-2208.11980».TruncationAndSets`: lattice lag index sets `\Xi_{N,\mathbf{k}}`,
  lag sample counts `N_{\mathbf{k}}`, truncation boxes `\Lambda_n`, frequency torus
  `\mathbb{T}^d`, `IsAdmissibleTruncation`, binomial bias tail estimates, and benchmark
  truncation sequences (`\lfloor N^{1/3}\rfloor`, `\lfloor N^{1/4}\rfloor`,
  `\lfloor N^{0.48}\rfloor` vs. `\lfloor c N\rfloor` and constant `n = 10`).
- `Papers.«arxiv-2208.11980».NoiseAndModels`: matrix Frobenius norm API, real and circular
  complex Gaussian white noise fields (`IsStdGaussianWhiteNoiseField`,
  `IsCircularGaussianWhiteNoiseField`), canonical product-measure constructions
  (`stdGaussianFieldMeasure`, `circularGaussianFieldMeasure`), BIBO stability (`IsBIBOStable`),
  finite-energy filters (`IsFiniteEnergy`), lag covariances, and spectral densities.
- `Papers.«arxiv-2208.11980».SampleEstimators`: sample autocovariance estimators, real and complex
  $f$-truncated $\mathrm{M}^2$-periodograms, Hermitian symmetry, rank-one singularity of the
  unwindowed 1D biased periodogram, and uniform mean-square consistency reduction bounds.
- `Papers.«arxiv-2208.11980».RealMultidim`: multidimensional real linear random fields
  (`realLinearField`), `L^4(P)`/`L^2(P)` moment regularity, zero mean, and second-order
  stationarity (`\eqref{eq:model}`, `\eqref{eq:cov}`).
- `Papers.«arxiv-2208.11980».RealFiniteEnergy`: canonical `L^4(P)`/`L^2(P)` limit realization
  `realLinearFieldL2` for finite-energy filters `M \in \ell^2(\mathbb{Z}^d)` (`\eqref{eq:l2sys}`)
  and canonical `L^2(\mathbb{T}^d)` spectral density `realSpectrumL2`.
- `Papers.«arxiv-2208.11980».RealMultidimConsistency`: fourth-moment real Isserlis--Wick sample
  autocovariance variance bounds (`\eqref{eq:rhat_square}`, `\eqref{eq:cov_error}`,
  `\eqref{eq:cov_error_bias}`), uniform mean-square consistency over `\mathbb{T}^d` for
  unbiased and biased estimators (Theorems 2 & 3, `\label{th:cons_unbias}`, `\label{th:cons_bias}`),
  and `L^2(\mathbb{T}^d)` spectral consistency (Remark 3, `\eqref{eq:l2sys}`).
- `Papers.«arxiv-2208.11980».ComplexMultidim`: complex multidimensional linear random fields,
  circular complex fourth-moment Wick variance bounds, and uniform mean-square consistency for
  both unbiased and biased $f$-truncated $\mathrm{M}^2$-periodograms (Theorem 4,
  `\eqref{eq:unbACS_complex}`).
- `Papers.«arxiv-2208.11980».Applications`: SISO smoothed ETFE denominator nonvanishing in
  probability and Runge/low-pass benchmarks (`\label{sec:ETFE}`), graphical model conditional
  independence graph, positive definiteness and vanishing-threshold support recovery in
  probability, and 5-node rational Cholesky benchmark (`\label{sec:NET}`), and 3D automotive
  radar rational spectrum unique peak characterization (`\label{sec:RAD}`).
- `Papers.«arxiv-2208.11980».Unidimensional`: causal and non-causal 1D specializations
  (Theorem 1 `\label{th:cons_1d}` and Remark 1), stacked joint process cross-spectrum
  consistency (Remark 2 `\eqref{eq:joint_spectrum}`), and intended-domain non-vacuity witnesses
  for Theorems 1--4.
- `Papers.«arxiv-2208.11980».GraphicalModelRecovery`: end-to-end 1D Gaussian linear process
  specialization of Subsection 2.2's vanishing-threshold inverse-spectrum topology recovery in
  probability (`\label{sec:NET}` Remark) and 3-node non-vacuity witness.
-/

namespace Papers.arxiv_2208_11980

end Papers.arxiv_2208_11980
