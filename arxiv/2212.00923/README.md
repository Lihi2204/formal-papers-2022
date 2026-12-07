# A Tractable Probability Distribution with Applications in Three-Dimensional Statistics

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of `arXiv:2212.00923v6` (`AzimiPDF_arXiv.tex`) by
Seyed Mohammad Azimi-Abarghouyi, verified under standard Lean axioms (`propext`, `Classical.choice`,
and `Quot.sound`).

## Source & Attribution

- **Title**: *A Tractable Probability Distribution with Applications in Three-Dimensional Statistics*
- **Author(s)**: Seyed Mohammad Azimi-Abarghouyi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2212.00923 (`arXiv:2212.00923v6`); arXiv cs.IT (2022, updated 2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, closed-form statistical functional, asymptotic limit, theorem, application, and
proof derivation in `arXiv:2212.00923v6` is formalized inside `namespace Papers.arxiv_2212_00923`
under standard Lean axioms:

1. **Section II — The Abar Distribution and Closed-Form Statistical Measures**:
   - **Definition 1 (`AbarPDF.lean`)**: The Abar probability density function `abarPDFReal a σ y`,
     its `ℝ≥0∞`-valued counterpart `abarPDF a σ y`, and measure `abarMeasure a σ` on `ℝ`, together
     with the exponential-difference and hyperbolic-sine closed forms (Eq. (1)), pointwise
     nonnegativity and strict positivity on `(0, ∞)`, the `a = 0` specialization to the
     three-degree central chi (Maxwell–Boltzmann) density and its L'Hôpital limit as `a → 0`
     (Eq. (2)), and the `a → ∞` pointwise and uniform Gaussian limit toward `N(a, σ^2)` on
     `[0, ∞)` (Eq. (3)).
   - **Cumulative Distribution Function (`AbarCDF.lean`)**: The upper-tail integral representation
     `erfc x = (2 / √π) ∫_x^∞ exp (-t^2) dt`, the closed-form Abar CDF `abarCDFReal a σ y`
     (Eq. (4)), derivative `hasDerivAt_abarCDFReal`, boundary values `F_{a,σ}(0) = 0` and
     `lim_{y → ∞} F_{a,σ}(y) = 1`, total mass one (`integral_abarPDFReal_eq_one`,
     `isProbabilityMeasure_abarMeasure`), and agreement with `ProbabilityTheory.cdf`
     (`cdf_abarMeasure_eq`).
   - **Mean and Asymptotics (`AbarMean.lean`)**: The closed-form mean
     `abarMean a σ = (a + σ^2 / a) (1 - erfc (a / (√2 σ))) + √(2 / π) σ exp (-a^2 / (2 σ^2))`
     (Eq. (5)), its Gaussian substitution derivation `integral_mul_abarPDFReal_eq_sub_integral_Ioi`
     and `integral_id_abarMeasure`, the `a → 0` limit `2 √(2 / π) σ` with equal `√(2 / π) σ`
     contributions from each summand via L'Hôpital's rule (Eq. (6)), and the `a → ∞` asymptotic
     limits `abarMean a σ - (a + σ^2 / a) → 0` and `abarMean a σ / a → 1`.
   - **Second Moment, Variance, and Asymptotics (`AbarVariance.lean`)**: The second moment
     `E_{a,σ}[Y^2] = 3 σ^2 + a^2` (Eq. (7), `integral_sq_abarMeasure`) and its Gaussian
     substitution derivation `integral_sq_mul_abarPDFReal_eq_sub_integral_Ioi`, the closed-form
     variance `abarVariance a σ` (Eq. (8), `variance_id_abarMeasure`), and the asymptotic limits
     `abarVariance a σ → (3 - 8 / π) σ^2` as `a → 0` and `abarVariance a σ → σ^2` as `a → ∞`.
   - **Moment-Generating Function (`AbarMGF.lean`)**: Completing-the-square identities
     `mgf_exponent_sub_eq` and `mgf_exponent_add_eq`, the Gaussian substitution decomposition
     `integral_exp_mul_abarPDFReal_eq_sub_integral_Ioi`, exponential integrability on all of `ℝ`
     (`integrableExpSet_id_abarMeasure`), and the closed-form MGF `abarMGF a σ s`
     (Eq. (9), `mgf_id_abarMeasure`).
2. **Section III — Three-Dimensional Gaussian Norm Applications and the Abar+ Distribution**:
   - **The Abar+ Distribution (`AbarPlus.lean`)**: The Abar+ density `abarPlusPDFReal a σ y` and
     measure `abarPlusMeasure a σ` (Eq. (14)), its hyperbolic-sine and Jacobian representations,
     the `a = 0` specialization to `Gamma(3 / 2, 1 / (2 σ^2))` and L'Hôpital limit as `a → 0`
     (Eq. (16)), pointwise and uniform convergence to `0` on `ℝ` as `a → ∞`, the CDF
     `F_{a,σ}(√y)` (Eq. (15)) and its chain-rule derivative `hasDerivAt_abarCDFReal_sqrt`, the
     squaring/square-root pushforward identities `abarMeasure_map_sq` and
     `abarPlusMeasure_map_sqrt`, and the Abar+ MGF `mgf_id_abarPlusMeasure`.
   - **Theorem 1, Application 2, and Theorem 2 (`ThreeDimGaussian.lean`)**: Identification of
     `abarMeasure` and `abarPlusMeasure` with the three-degree noncentral chi and rescaled
     noncentral chi-squared distributions; the proof steps of Theorem 1 (Eqs. (10)–(13)), including
     the explicit triple-iterated-integral representation and rotational invariance of 3D spherical
     Gaussian open-ball probabilities (`multivariateGaussian_three_ball_eq_tripleIntegral`,
     `tripleIntegral_three_gaussian_eq_aligned`, `multivariateGaussian_three_ball_eq_aligned`), the
     semicircular integral identity
     `∫_{-√(y^2 - z₁^2)}^{√(y^2 - z₁^2)} 1 / √(y^2 - z₁^2 - z₂^2) dz₂ = π`
     (`intervalIntegral_inv_sqrt_sub_sq_sub_sq`), and the outer exponential integral
     (`abarPDFReal_eq_iteratedIntegral`); Theorem 1 (`hasLaw_sqrt_sum_sq_three_gaussianReal_abarMeasure`,
     `pdf_sqrt_sum_sq_three_gaussianReal_eq_abarPDF`) together with a joint non-vacuity witness on
     `Fin 3 → ℝ` (`nonvacuous_three_gaussianReal_hypotheses`); Application 2 on 3D Thomas cluster
     process offspring distance laws (`hasLaw_dist_thomasClusterOffspring_abarMeasure`); and
     Theorem 2 (`hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure`,
     `pdf_sum_sq_three_gaussianReal_eq_abarPlusPDF`).

## Section-to-Module Mapping

| Paper Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II, Definition 1, Eqs. (1)–(3) | `Papers/arxiv-2212.00923/AbarPDF.lean` | `abarPDFReal`, `abarPDF`, `abarMeasure`, `abarPDFReal_of_pos`, `abarPDFReal_eq_sinh`, `abarPDFReal_zero_left_eq_chiPDFReal`, `tendsto_lhopital_abarPDFReal_zero_left`, `tendsto_abarPDFReal_zero_left`, `tendsto_abarPDFReal_add_atTop`, `tendsto_abarPDFReal_sub_gaussianPDFReal_atTop`, `abs_abarPDFReal_sub_gaussianPDFReal_le`, `tendstoUniformlyOn_abarPDFReal_sub_gaussianPDFReal_atTop`, `abarPDFReal_nonneg` |
| Section II, Eq. (4) (CDF & Normalization) | `Papers/arxiv-2212.00923/AbarCDF.lean` | `erfc_eq_integral_Ioi`, `abarCDFReal`, `abarCDFReal_of_pos`, `hasDerivAt_abarCDFReal`, `abarCDFReal_zero`, `tendsto_abarCDFReal_atTop`, `integral_Ioi_abarPDFReal`, `integral_abarPDFReal_eq_one`, `isProbabilityMeasure_abarMeasure`, `cdf_abarMeasure_eq`, `abarMeasure_zero_left` |
| Section II, Eqs. (5)–(6) (Mean & Limits) | `Papers/arxiv-2212.00923/AbarMean.lean` | `abarMean`, `integral_mul_abarPDFReal_eq_sub_integral_Ioi`, `integral_mul_abarPDFReal`, `integrable_id_abarMeasure`, `integral_id_abarMeasure`, `tendsto_lhopital_abarMean_first_term_zero`, `tendsto_abarMean_first_term_zero`, `tendsto_abarMean_second_term_zero`, `tendsto_abarMean_zero`, `tendsto_abarMean_sub_add_div_atTop`, `tendsto_abarMean_div_atTop` |
| Section II, Eqs. (7)–(8) (Second Moment & Variance) | `Papers/arxiv-2212.00923/AbarVariance.lean` | `integral_sq_mul_abarPDFReal_eq_sub_integral_Ioi`, `integral_sq_mul_abarPDFReal`, `integrable_sq_abarMeasure`, `integral_sq_abarMeasure`, `integral_id_abarPlusMeasure`, `abarVariance`, `abarVariance_of_pos`, `variance_id_abarMeasure`, `tendsto_abarVariance_zero`, `three_mul_sq_add_sq_sub_add_div_sq`, `tendsto_abarVariance_sub_atTop`, `tendsto_abarVariance_atTop` |
| Section II, Eq. (9) (MGF) | `Papers/arxiv-2212.00923/AbarMGF.lean` | `mgf_exponent_sub_eq`, `mgf_exponent_add_eq`, `abarMGF`, `abarMGF_of_pos`, `integral_exp_mul_abarPDFReal_eq_sub_integral_Ioi`, `integrable_exp_mul_abarMeasure`, `integrableExpSet_id_abarMeasure`, `integral_exp_mul_abarPDFReal`, `mgf_id_abarMeasure` |
| Section III.C, Eqs. (14)–(16) (Abar+ Distribution) | `Papers/arxiv-2212.00923/AbarPlus.lean` | `abarPlusPDFReal`, `abarPlusPDF`, `abarPlusMeasure`, `abarPlusPDFReal_of_pos`, `abarPlusPDFReal_eq_sinh`, `abarPlusPDFReal_eq_abarPDFReal_div`, `tendsto_lhopital_abarPlusPDFReal_zero_left`, `tendsto_abarPlusPDFReal_zero_left`, `abarPlusPDFReal_zero_left_eq_gammaPDFReal`, `abarPlusMeasure_zero_left_eq_gammaMeasure`, `tendsto_abarPlusPDFReal_atTop`, `abarPlusPDFReal_le`, `tendstoUniformly_abarPlusPDFReal_atTop`, `hasDerivAt_abarCDFReal_sqrt`, `isProbabilityMeasure_abarPlusMeasure`, `cdf_abarPlusMeasure_eq`, `abarMeasure_map_sq`, `abarPlusMeasure_map_sqrt`, `mgf_id_abarPlusMeasure` |
| Section III.A–C, Theorems 1 & 2, Eqs. (10)–(13), Application 2 | `Papers/arxiv-2212.00923/ThreeDimGaussian.lean` | `abarPlusMeasure_eq_map_noncentralChiSquaredMeasure`, `abarMeasure_eq_noncentralChiMeasure`, `abarPDFReal_eq_noncentralChiPDFReal`, `intervalIntegral_inv_sqrt_sub_sq_sub_sq`, `abarPDFReal_eq_iteratedIntegral`, `multivariateGaussian_three_ball_eq_aligned`, `multivariateGaussian_three_ball_eq_tripleIntegral`, `tripleIntegral_three_gaussian_eq_aligned`, `hasLaw_sqrt_sum_sq_three_gaussianReal_abarMeasure`, `pdf_sqrt_sum_sq_three_gaussianReal_eq_abarPDF`, `nonvacuous_three_gaussianReal_hypotheses`, `hasLaw_dist_thomasClusterOffspring_abarMeasure`, `hasLaw_sum_sq_three_gaussianReal_abarPlusMeasure`, `pdf_sum_sq_three_gaussianReal_eq_abarPlusPDF` |
