# Limiting Spectral Distributions of Block-Rescaled Empirical Covariance Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Gilles Mordant, *"About limiting spectral distributions of block-rescaled empirical covariance matrices"*, `arXiv:2201.07621v1` (`LSD_blockCov.tex`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *About limiting spectral distributions of block-rescaled empirical covariance matrices*
- **Author(s)**: Gilles Mordant
- **Copyright**: Copyright © 2022 Gilles Mordant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07621 (`arXiv:2201.07621v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two finite-sample / parameter-relation discrepancies in `arXiv:2201.07621v1` (`LSD_blockCov.tex`) are resolved via machine-checked standard-Lean-axioms counterexamples and verified repairs in [`ErrataCounterexamples.lean`](Papers/arxiv_2201_07621/ErrataCounterexamples.lean) and downstream modules. Neither discrepancy affects Theorem 1 or the Section 1.2 conjecture once repaired:

1. **Trailing inverse factor in Equation (4) (`LSD_blockCov.tex:245`, `arXiv:2201.07621v1`)**:
   - **Compiled source claim (`LSD_blockCov.tex:243–247`)**: Equation (4) places $(\mathbb{Y}_{p,n} \mathbb{Y}_{p,n}^\top)^{-1}$ rather than $(\mathbb{X}_{p,n} \mathbb{X}_{p,n}^\top)^{-1}$ as the final factor on the left-hand side of $\cdots \overset{d}{=} \Psi_n \Sigma_{n,2}^{-1} \Psi_n^\top \Sigma_{n,1}^{-1}$.
   - **Discrepancy & counterexamples**: With $(\mathbb{Y}_{p,n} \mathbb{Y}_{p,n}^\top)^{-1}$ as the final factor, the identity fails both deterministically (`Papers.arxiv_2201_07621.erratum_eqM_deterministic_counterexample` at `p = q = m = 1`, where `X = 1` and `Y = (2 : ℝ) • 1` give traces `1 / 4` vs `1`) and in distribution (`Papers.arxiv_2201_07621.erratum_eqM_distributional_counterexample` under independent `matrixNormalMeasure 0 1 1` laws at `p = q = 1, m = 2`, where the RHS trace is always `≤ 1` while the printed LHS has trace `> 1` with strictly positive probability).
   - **Repair**: Using the corrected trailing factor `(X * Xᵀ)⁻¹` restores the exact algebraic and distributional identities (`trace_offDiagCorrBlock_pow_even`, `trace_blockCov_mul_inv_pow` in [`SpectralBoundAndMoments.lean`](Papers/arxiv_2201_07621/SpectralBoundAndMoments.lean), and `trace_cross_gram_pow_eq_trace_fisher_pow` in [`FisherContour.lean`](Papers/arxiv_2201_07621/FisherContour.lean)).

2. **Parameter relation `t = q / (n - 1 - p) = p / (p - 1)` (`LSD_blockCov.tex:364`, `arXiv:2201.07621v1`)**:
   - **Compiled source claim (`LSD_blockCov.tex:363–364`)**: Setting `s = q / p = 1` and `t = q / (n - 1 - p)` under `2p < n`, `2p / n ↗ 1`, line 364 states `t = q / (n - 1 - p) = p / (p - 1) → 1`.
   - **Discrepancy & counterexamples**: For `2 ≤ p` and `p + 1 < n`, `(p : ℝ) / (n - 1 - p) = p / (p - 1)` holds if and only if `n = 2 * p` (`Papers.arxiv_2201_07621.erratum_t_eq_p_div_p_sub_one`), which violates `2 * p < n`, forces `1 < t`, and makes `fisherLSDDensity 1 t` vanish identically on `ℝ` (`Papers.arxiv_2201_07621.erratum_t_eq_p_div_p_sub_one_violates_dim_and_fisher`).
   - **Repair**: Under `2 * p n < n` eventually and `(2 * p n : ℝ) / n → 1`, the actual parameter `t n = p n / (n - 1 - p n)` satisfies `t n ≤ 1` eventually (`t n < 1` whenever `2 * p n + 1 < n`) and `t n → 1` (`Papers.arxiv_2201_07621.t_fisher_eq_and_tendsto`), realized explicitly by `p n = n / 2 - 1` (`Papers.arxiv_2201_07621.t_fisher_witness`).

## Scope & Main Results

All declarations live strictly in `namespace Papers.arxiv_2201_07621` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Population standardization, RV coefficient & Bures–Wasserstein dependence (Introduction)**:
   - Standardized block correlation matrix $R = \Sigma_0^{-1/2} \Sigma \Sigma_0^{-1/2}$ (`standardizedBlockCorr`), adjusted RV trace identity (`trace_upsilonBlock_mul_transpose`), characteristic-polynomial similarity/congruence invariance (`charpoly_blockCov_mul_inv_eq_standardizedBlockCorr`, `charpoly_blockCov_mul_inv_congruence`), and scalar rescaling invariance (`standardizedBlockCorr_smul`).
   - Bures–Wasserstein distance `buresSqDist` (matching the factor-`1/2` normalization of `TauCeti.gaussianWassersteinSq`), extremal bound `sSup_buresSqDist_GammaBures = (2 - √2) * min(p, q)` attained at `extremalGammaBures`, and closed-form dependence coefficient (`buresDependenceCoeff_eq_closed_form`, `buresDependenceCoeff_standardizedBlockCorr`).
2. **Centered Gaussian Wishart bridge (§1)**:
   - Centered sample block covariance `centeredSampleBlockCov` (`Σ_n`) and `centeredSampleBlockDiagCov` (`Σ_{n,0}`), Helmert orthogonal sample-mean reduction (`hasLaw_centered_sample_scatter_wishart`), and exact distributional invariance of the real spectral and complex eigenvalue measures of `Σ_n Σ_{n,0}⁻¹` with respect to `(μ, Σ₁, Σ₂)` (`hasLaw_centered_sample_blockCorr_eigenvalueMeasure`, `hasLaw_centered_sample_blockCorr_spectralMeasure`).
3. **Theorem 1 — Shifted arcsine limit (`c = 1`) & §1.2 generalized Kesten–McKay conjecture (`c ∈ (0, 1)`)**:
   - **Generalized Kesten–McKay limit (`tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedKestenMcKay`)**: for two independent infinite standard Gaussian arrays `X, Y` (`IsTwoIndepStandardGaussianArrays P X Y`) and any schedule `p : ℕ → ℕ` with `(2 * p n : ℝ) / n → c ∈ (0, 1]`, the empirical spectral measure `sampleBlockCorrSpectralMeasure` converges almost surely weakly to `shiftedKestenMcKayProbMeasure c`.
   - **Theorem 1 (`tendsto_ae_sampleBlockCorrSpectralMeasure_shiftedArcsine`)**: specializing `c = 1` proves almost-sure weak convergence to `shiftedArcsineProbMeasure` on `[0, 2]` under `(2 * p n : ℝ) / n → 1` (covering `2p/n ↗ 1` as an immediate special case), together with complex `eigenvalueMeasure` counterparts for $\tilde{\Sigma}_n \tilde{\Sigma}_{n,0}^{-1}$ (`tendsto_ae_eigenvalueMeasure_tildeSigma_mul_inv_shiftedArcsine`, `tendsto_ae_eigenvalueMeasure_tildeSigma_mul_inv_shiftedKestenMcKay`).
   - **Resolution of the §1.2 conjecture (`generalRatioKestenMcKayConjecture_holds`)**: proves the Section 1.2 conjecture (`generalRatioKestenMcKayConjecture`) under standard Lean axioms.
   - **Canonical non-vacuity (`mainTheorem_canonical_witness`, `mainTheorem_eigenvalueMeasure_canonical_witness`, `kestenMcKay_canonical_witness`)**: instantiates Theorem 1 (`sampleBlockCorrSpectralMeasure` and complex `eigenvalueMeasure`) and the `c ∈ (0, 1)` Kesten–McKay limit on `(CanonicalGaussianPairSpace, canonicalGaussianPairMeasure)`.
4. **Method-of-moments / Fisher-contour derivation (§1.3) and source repairs**:
   - Spectral enclosure in `[0, 2]` (`eigenvalues_standardizedBlockCorr_mem_Icc`, `eigenvalues_tildeCorr_mem_Icc`), Bordenave's Hermitian moment-convergence criterion (`tendsto_spectralMeasure_of_tendsto_trace_pow`), binomial and alternating block-power trace reductions, Cochran orthogonal projection factorization, Fisher LSD Cauchy contour moments `I_k(s, t)` (`I₁`, `I₂`), exact `s = 1` multinomial-Pochhammer formula, `t → 1⁻` limit, and Mathematica binomial convolution identity (`sum_choose_two_mul_centralBinom`).
   - Compiling counterexamples and verified repairs for the two finite-sample/parameter discrepancies in `LSD_blockCov.tex` (see [Formalization Notes](#formalization-notes)).

## Module Map

- [Papers/arxiv_2201_07621.lean](Papers/arxiv_2201_07621/): root umbrella importing all modules below.
- [Defs.lean](Papers/arxiv_2201_07621/Defs.lean): block covariance matrices, standardized correlation `R`, invariance laws, spectral measures, and Bures–Wasserstein dependence definitions.
- [Distributions.lean](Papers/arxiv_2201_07621/Distributions.lean): shifted arcsine and shifted Kesten–McKay measures, moments, moment determinacy, `IsTwoIndepStandardGaussianArrays`, and `generalRatioKestenMcKayConjecture`.
- [SpectralBoundAndMoments.lean](Papers/arxiv_2201_07621/SpectralBoundAndMoments.lean): block sign involution, `[0, 2]` spectrum bound, Bures–Wasserstein supremum `(2 - √2) min(p, q)`, Bordenave criterion, and trace binomial identities.
- [CochranWishart.lean](Papers/arxiv_2201_07621/CochranWishart.lean): canonical Gaussian pair space, Wishart Gram laws, Cochran projection factorization, and Helmert centered scatter identity.
- [FisherContour.lean](Papers/arxiv_2201_07621/FisherContour.lean): Fisher matrix reduction (Equation (6)), Fisher LSD density/measure, Cauchy unit-circle contour moments `I_k(s, t)`, and closed forms `I₁`, `I₂`.
- [FisherMoments.lean](Papers/arxiv_2201_07621/FisherMoments.lean): exact `s = 1` multinomial-Pochhammer formula, `t → 1⁻` central-binomial limit, and shifted arcsine convolution identity.
- [DeterministicSilverstein.lean](Papers/arxiv_2201_07621/DeterministicSilverstein.lean): Stieltjes quadratic equation for `shiftedKestenMcKayMeasure c`, regularized Silverstein `δ → 0⁺` limit, and matrix-resolvent reductions.
- [ErrataCounterexamples.lean](Papers/arxiv_2201_07621/ErrataCounterexamples.lean): compiling deterministic and distributional counterexamples and verified repairs for source discrepancies.
- [GaussianConcentration.lean](Papers/arxiv_2201_07621/GaussianConcentration.lean): fourth-moment verification (`M₄ = 3`), product-space McDiarmid tail bound, and expected regularized Stieltjes convergence.
- [CenteredSampleBridge.lean](Papers/arxiv_2201_07621/CenteredSampleBridge.lean): finite-`n` distributional equivalence between centered sample `Σ_n Σ_{n,0}⁻¹` and `sampleBlockCorrSpectralMeasure`.
- [MainTheorem.lean](Papers/arxiv_2201_07621/MainTheorem.lean): almost-sure weak convergence theorems for `c ∈ (0, 1]` and `c = 1`, proof of `generalRatioKestenMcKayConjecture`, and canonical non-vacuous witness.
