# Power Series Expansions of Strictly Stable Laws in the Vicinity of Zero

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Viacheslav V. Saenko, *"The calculation of the probability density and distribution function of a strictly stable law in the vicinity of zero"*, `arXiv:2210.06920v1` (`SLAsymptotics_v3_eng.tex`).

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing Viacheslav V. Saenko, *"The calculation of the probability density and distribution function of a strictly stable law in the vicinity of zero"*, `arXiv:2210.06920v1` (`SLAsymptotics_v3_eng.tex`).

### 1. Degenerate Boundary `α = 1, θ = ±1` in Fourier Inversion, Cauchy Formulas, and Series Expansions

- **Source location**: Lemma 1 (Eq. (2), lines 41–50), Section 2 (Eq. (5), lines 62–65; Eq. (8), lines 77–80), Theorem 1 (lines 101–111), and Theorem 2 (lines 415–425).
- **Note**: Lemma 1 (Eq. (2)) is stated "for any admissible set of parameters `(α, θ)` and any `x`", and Section 2 states Eqs. (5) and (8) for `-1 ≤ θ ≤ 1`. (Theorems 1 and 2 exclude `α = 1, θ = ±1`, and Remarks 1 and 2 restrict to `-1 < θ < 1`.) At the admissible boundary points `α = 1, θ = ±1`, the scale parameter vanishes (`cParamScale 1 (±1) 1 = 0`), so `strictlyStableMeasure 1 (±1) 1` degenerates to the Dirac point mass `Measure.dirac (±1)` without a Lebesgue density: the half-line integral in Eq. (2) has integrand of constant modulus `1` on `(0, ∞)` and is not Lebesgue integrable, Eq. (8) has zero denominator `cos(±π/2) = 0`, and whereas `G(x, 1, ±1)` is the unit step function `1_{[±1, ∞)}(x)`, the `θ → 1⁻` limit of Eq. (8) agrees with `G(x, 1, 1)` for `x ≠ 1` and converges to `1 / 2 ≠ 1 = G(1, 1, 1)` at `x = 1`. Consequently `G(1, 1, 1) = 1 ≠ (1 - 1) / 2 + G_N^0(1, 1, 1) = 0`. By contrast, Eq. (9) (`G(0, α, θ) = (1 - θ) / 2`) holds for all admissible `(α, θ)`, including `α = 1, θ = ±1` (`G(0, 1, 1) = 0` and `G(0, 1, -1) = 1`).
- **Formal counterexamples & resolution**: Proved in `Papers/arxiv_2210_06920/ErrataWitnesses.lean` (`admissible_one_one`, `admissible_one_neg_one`, `strictlyStableMeasure_one_one`, `strictlyStableMeasure_one_neg_one`, `strictlyStableCDF_one_one`, `strictlyStableCDF_one_neg_one`, `not_integrableOn_halfline_one_one`, `strictlyStableCDF_one_one_ne_expansion`, `cauchy_cdf_denom_eq_zero_at_boundary`, `tendsto_strictlyStableCDF_one_nhdsLT_one_of_ne`, `tendsto_strictlyStableCDF_one_nhdsLT_one_at_one`). In `Papers/arxiv_2210_06920/InversionAndZeroCDF.lean`, `strictlyStableCDF_zero` is proved unconditionally for all `IsAdmissibleParam α θ`, while `strictlyStablePDF_eq_fourier_inversion`, `strictlyStablePDF_eq_halfline_neg_theta`, `strictlyStablePDF_eq_halfline_pos_theta`, and `strictlyStablePDF_zero` include `¬(α = 1 ∧ |θ| = 1)` (and `strictlyStablePDF_one` / `strictlyStableCDF_one` assume `-1 < θ < 1`).

### 2. Omitted `(cos (π / 2 * α * θ))^(-(N + 1) / α)` Factor in Remainder Bounds and Thresholds When `θ ≠ 0`

- **Source location**: Eq. (13) (in Theorem 1, line 109), Eq. (36) (line 375), Eq. (39) (in Theorem 2, line 423), and Eq. (49) (line 613).
- **Note**: In the proof of Theorem 1 (lines 176–179), substituting `t^α = τ` in the integral
  $$\int_0^\infty t^N \exp\left(-t^\alpha \cos\left(\tfrac{\pi}{2}\alpha\theta\right)\right)\,dt$$
  evaluates to $\alpha^{-1} \Gamma((N + 1)/\alpha) \left(\cos\left(\tfrac{\pi}{2}\alpha\theta\right)\right)^{-(N + 1)/\alpha}$. The factor $\left(\cos\left(\tfrac{\pi}{2}\alpha\theta\right)\right)^{-(N + 1)/\alpha}$ (which equals `1` when `θ = 0`, and is strictly greater than `1` when `θ ≠ 0`) was omitted from Eqs. (13) and (39), and the corresponding threshold coordinates Eqs. (36) and (49). Notably, the same factor appears explicitly in Zolotarev's parameterization `"B"` bound quoted in Section 6 (line 690). The omissions invalidate the bounds and thresholds not only at finite points, but also asymptotically as `x → 0` and `ε → 0`.
- **Formal counterexamples & resolution**:
  - For the density bound Eq. (13) and threshold Eq. (36):
    - Pointwise: at `α = 1, θ = 1 / 2, N = 0, x = sin(π / 4)`, `|R_0^0(x, 1, 1/2)| = (π cos(π / 4))⁻¹ > π⁻¹` (`counterexample_densityRemainder_unadjusted_bound`), and at `α = 1, θ = 3 / 4, N = 1, ε = sin(3π / 8) / π`, `x = x_ε^1 = sin(3π / 8)` satisfies `|x| ≤ x_ε^1` while `|R_1^0(x, 1, 3/4)| > ε` (`counterexample_densityThreshold_unadjusted`).
    - Asymptotic (`x → 0`, `ε → 0`): at `N = 1, α = 1, θ = 1 / 2`, the unadjusted bound Eq. (13) fails for every `x ∈ (0, √2 / 2)` (`counterexample_densityRemainder_unadjusted_bound_for_all_small`), and for every `ε ∈ (0, √2 / (2π))` the threshold point `x = densityThreshold 1 1 ε = π ε` satisfies `|x| ≤ x_ε^1` while `|R_1^0(x, 1, 1/2)| > ε` (`counterexample_densityThreshold_unadjusted_for_all_small`).
  - For the CDF bound Eq. (39) and threshold Eq. (49):
    - Pointwise: at `α = 1, θ = 3 / 4, N = 0, x = 1, ε = π⁻¹`, `|1| ≤ x_ε^0 = 1` holds while `|ℛ_0^0(1, 1, 3/4)| > 3 / 8 > π⁻¹` (`counterexample_cdfRemainder_and_threshold_unadjusted`).
    - Asymptotic (`x → 0`, `ε → 0`): at `N = 1, α = 1, θ = 1 / 2`, the unadjusted bound Eq. (39) fails for every `x ∈ (0, √2 / 2)` (`counterexample_cdfRemainder_unadjusted_bound_for_all_small`), and for every `ε ∈ (0, 1 / (4π))` the threshold point `x = cdfThreshold 1 1 ε = √(2π ε)` satisfies `|x| ≤ x_ε^1` while `|ℛ_1^0(x, 1, 1/2)| > ε` (`counterexample_cdfThreshold_unadjusted_for_all_small`).
  - The amended bounds and thresholds (`densityRemainder_abs_le_repaired`, `densityRemainder_abs_le_eps_repaired`, `cdfRemainder_abs_le_repaired`, `cdfRemainder_abs_le_eps_repaired`) include the exact cosine power factor, while `densityRemainder_abs_le_of_theta_zero`, `densityRemainder_abs_le_eps_of_theta_zero`, `cdfRemainder_abs_le_of_theta_zero`, and `cdfRemainder_abs_le_eps_of_theta_zero` record the exact printed expressions at `θ = 0`.

### 3. Boundary and Origin Convergence Exceptions in Corollaries 1 and 2

- **Source location**: Corollary 1 (lines 192–207) and Corollary 2 (lines 473–488).
- **Note**:
  1. For `α < 1`, Corollaries 1 and 2 state that `g_N^0(x, α, θ)` and `G_N^0(x, α, θ)` diverge as `N → ∞` for "any admissible `θ`" (and Corollary 2 explicitly writes "for all `x`"). In fact, divergence fails in two cases:
     - At the admissible boundary `θ = ±1`, every summand vanishes identically because `sin((π / 2)(n + 1)(1 - (±1))) = 0`, so both `g_N^0(x, α, ±1)` and `G_N^0(x, α, ±1)` are identically `0` for all `x` and `N`.
     - At `x = 0`, `G_N^0(0, α, θ) = 0` for all `N` (`cdfPartialSum_zero_x`), while `g_{N + 1}^0(0, α, θ) = g(0, α, θ)` for every `N : ℕ` (all `n ≥ 1` terms vanish and the `n = 0` term equals `g(0, α, θ)`), so `g_N^0(0, α, θ)` is eventually constant and converges to the nonzero limit `g(0, α, θ)` (for example `g(0, 1/2, 0) = 2 / π`).
  2. For `α = 1` and `-1 < θ < 1`, Corollary 2 states convergence only on `|x| < 1` (and p. 10, line 471 states that it diverges on `|x| ≥ 1`). By Abel summation against the bounded oscillating sums `∑ x^{n+1} sin((π / 2)(n + 1)(1 - θ))`, `(1 - θ) / 2 + G_N^0(x, 1, θ)` also converges on the boundary `|x| = 1` to `G(x, 1, θ)`, diverging only for `|x| > 1`.
- **Formal counterexamples & resolution**: Proved in `Papers/arxiv_2210_06920/ErrataWitnesses.lean` (`counterexample_corollary_lt_one_boundary`, `counterexample_corollary1_zero_x`, `counterexample_corollary1_lt_one_zero_x`, `counterexample_corollary2_one_boundary`), `DensityExpansion.lean` (`not_tendsto_densityPartialSum_of_lt_one`, `densityPartialSum_eq_zero_of_abs_theta_eq_one`), and `DistributionExpansion.lean` (`not_tendsto_cdfPartialSum_of_lt_one`, `cdfPartialSum_zero_x`, `tendsto_cdfPartialSum_one_of_abs_eq_one`, `not_tendsto_cdfPartialSum_one_of_one_lt`).

### 4. Lower Summation Index in the Chebyshev Sine Expansion (Eq. (35))

- **Source location**: Section 3, Eq. (35) (line 352).
- **Note**: The lower limit of summation is printed as `k = 1` (`∑_{k=1}^{[(n-1)/2]}`) instead of `k = 0`. At `n = 1, φ = π / 2`, the printed sum is empty (`0`) whereas `sin(1 · π / 2) = 1`, and the `k = 0` term is required in the derivation of `(d^n g(x, 1, θ) / dx^n)|_{x=0}` on lines 354–357.
- **Formal counterexample & resolution**: Proved in `Papers/arxiv_2210_06920/ErrataWitnesses.lean` (`counterexample_sin_na_lower_limit`); `GammaStirling.lean` (`sin_nat_mul_eq_sum`) proves the identity starting at `k = 0`.

### 5. Section 4 (`α = 1` Threshold) and Section 6 (Zolotarev Remainder Comparison)

- **Source location**: Section 4 (line 649) and Section 6 (Zolotarev parameterization `"B"` remainder bound, lines 688–696).
- **Note**:
  1. On line 649, substituting `α = 1` into Eq. (49) omits the factor `π` inside the parentheses, writing `(ε (N + 1))^{1 / (N + 1)}` rather than `(π ε (N + 1))^{1 / (N + 1)}`. The asymptotic limit `lim_{N → ∞} x_ε^N = 1` is unaffected and is proved in `tendsto_cdfThreshold_one`.
  2. In the Section 6 Zolotarev parameterization `"B"` remainder bound (line 690), the factor `|x|^N` is omitted on the right-hand side. Furthermore, because the cosine power factor `(cos (π / 2 * α * θ))^(-(N + 1) / α)` was omitted from Eq. (13), lines 693–696 claim `|R_N^0| ≤ |R_N|` with equality holding *only* when `β = 0`. Once both omitted factors (`(cos (π / 2 * α * θ))^(-(N + 1) / α)` in Eq. (13) and `|x|^N` in the Section 6 Zolotarev bound) are restored, both remainder bounds are identically equal for every `0 < α < 1` and every admissible `θ = β` (not merely `β = 0`).
- **Formal witnesses & resolution**: Proved in `DensityExpansion.lean` (`densityRemainder_repaired_eq_zolotarev`) and `ErrataWitnesses.lean` (`counterexample_zolotarev_equality_nonzero_beta` at `α = 1 / 2, β = θ = 1 / 2 ≠ 0`).

## Source & Attribution

- **Title**: *The calculation of the probability density and distribution function of a strictly stable law in the vicinity of zero*
- **Author(s)**: Viacheslav V. Saenko
- **Copyright**: Copyright © 2022 Viacheslav V. Saenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.06920 (`arXiv:2210.06920v1`); DOI: https://doi.org/10.3390/math10203861; arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all mathematical definitions, lemmas, theorems, corollaries, and remarks of `arXiv:2210.06920v1` (Sections 1–4 and the remainder comparison in Section 6), including the Zolotarev parameterization `"C"` characteristic function, Fourier inversion formulas, closed-form values at `x = 0`, power-series expansions and error bounds near `x = 0` for both the probability density and cumulative distribution function, the convergence/divergence classification across `0 < α < 1`, `α = 1`, and `1 < α ≤ 2`, and the higher-order derivative / Maclaurin series formulas at `α = 1`. Numerical quadrature plots (Figures 1–9) and empirical NGS gene-expression curve fitting in Appendix A are computational/empirical illustrations rather than mathematical theorems and are not formalized.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2210_06920.lean` | Top-level public export module importing all submodules. |
| `Papers/arxiv_2210_06920/Defs.lean` | Admissible parameters `(α, θ)`, characteristic function (Eq. (1)), bridge to `TauCeti.Probability.stableMeasure` (Cauchy, Gaussian, Lévy cases), series partial sums (Eqs. (12), (38)), remainders, and threshold coordinates (Eqs. (36), (49)). |
| `Papers/arxiv_2210_06920/GammaStirling.lean` | Bateman oscillatory Gamma integral (Eq. (10)), phase identity, complex exponential Taylor remainder bound, Chebyshev sine identity (Eq. (35)), and Stirling ratio asymptotics (Eq. (23)). |
| `Papers/arxiv_2210_06920/InversionAndZeroCDF.lean` | Two-sided and half-line Fourier inversion formulas (Lemma 1, Eq. (2)), asymmetric Cauchy density and CDF (Eqs. (5), (8)), density at zero `g(0, α, θ)`, and CDF at zero `G(0, α, θ) = (1 - θ) / 2` (Eq. (9)). |
| `Papers/arxiv_2210_06920/DensityExpansion.lean` | Theorem 1 (Eqs. (11)–(13), (36)), parameterization `"B"` comparison (Section 6), Corollary 1 (Eq. (22)), and Remark 1 (Eqs. (33)–(34)). |
| `Papers/arxiv_2210_06920/DistributionExpansion.lean` | Theorem 2 (Eqs. (37)–(39), (49)), Corollary 2 (Eq. (45)), and Remark 2 (Eq. (48)). |
| `Papers/arxiv_2210_06920/ErrataWitnesses.lean` | Concrete intended-domain non-vacuity witnesses and formal pointwise/asymptotic counterexamples for [Formalization Notes](#formalization-notes). |

## Key Source-to-Lean Correspondence

| Source Reference (`SLAsymptotics_v3_eng.tex`) | Lean Declaration(s) in `Papers.arxiv_2210_06920` |
|:--- |:--- |
| Eq. (1) (line 29) | `strictlyStableCF`, `charFun_strictlyStableMeasure` |
| Special cases (`α = 1`, `α = 2`, `α = 1/2, θ = 1`, line 15) | `strictlyStableMeasure_one`, `strictlyStableMeasure_two`, `strictlyStableMeasure_one_half_one` |
| Lemma 1, Eq. (2) (lines 41–50) | `strictlyStablePDF_eq_fourier_inversion`, `strictlyStablePDF_eq_halfline_neg_theta`, `strictlyStablePDF_eq_halfline_pos_theta` |
| Eqs. (5), (8), line 66 (lines 62–80) | `strictlyStablePDF_one`, `strictlyStableCDF_one`, `strictlyStablePDF_zero` |
| Eq. (9) (lines 81–84) | `strictlyStableCDF_zero` |
| Eq. (10) (lines 92–95) | `integral_rpow_mul_exp_neg_mul_exp_I_eq`, `re_mul_I_pow_integral_rpow_mul_exp_neg_mul_exp_I_eq` |
| Theorem 1, Eqs. (11)–(13) (lines 101–111) | `densityPartialSum_eq_integral`, `densityRemainder_eq_integral`, `densityRemainder_abs_le_repaired`, `densityRemainder_abs_le_of_theta_zero` |
| Corollary 1, Eq. (22) (lines 192–207) | `densityRemainder_isBigO_pow_zero`, `not_tendsto_densityPartialSum_of_lt_one`, `densityPartialSum_eq_zero_of_abs_theta_eq_one`, `tendsto_densityPartialSum_one`, `hasSum_densitySeries_one`, `not_tendsto_densityPartialSum_one_of_one_le`, `tendsto_densityPartialSum_of_one_lt_alpha`, `hasSum_densitySeries_of_one_lt_alpha` |
| Remark 1, Eqs. (33)–(34) (lines 283–367) | `iteratedDeriv_strictlyStablePDF_one_eq_sum`, `iteratedDeriv_strictlyStablePDF_one_zero_sum`, `iteratedDeriv_strictlyStablePDF_one_zero`, `hasSum_taylorSeries_strictlyStablePDF_one` |
| Eq. (36) (lines 374–380) | `densityRemainder_abs_le_eps_repaired`, `densityRemainder_abs_le_eps_of_theta_zero` |
| Theorem 2, Eqs. (37)–(39) (lines 415–425) | `cdfPartialSum_eq_integral`, `cdfRemainder_eq_integral`, `cdfRemainder_abs_le_repaired`, `cdfRemainder_abs_le_of_theta_zero` |
| Corollary 2, Eq. (45) (lines 473–488) | `cdfRemainder_isBigO_pow_zero`, `not_tendsto_cdfPartialSum_of_lt_one`, `cdfPartialSum_eq_zero_of_abs_theta_eq_one`, `cdfPartialSum_zero_x`, `tendsto_cdfPartialSum_one`, `hasSum_cdfSeries_one`, `tendsto_cdfPartialSum_one_of_abs_eq_one`, `not_tendsto_cdfPartialSum_one_of_one_lt`, `tendsto_cdfPartialSum_of_one_lt_alpha`, `hasSum_cdfSeries_of_one_lt_alpha` |
| Remark 2, Eq. (48) (lines 561–604) | `iteratedDeriv_strictlyStableCDF_one_eq_succ`, `iteratedDeriv_strictlyStableCDF_one_eq_sum`, `iteratedDeriv_strictlyStableCDF_one_zero`, `hasSum_taylorSeries_strictlyStableCDF_one` |
| Eqs. (49)–(50), line 649 (lines 612–650) | `cdfRemainder_abs_le_eps_repaired`, `cdfRemainder_abs_le_eps_of_theta_zero`, `tendsto_cdfThreshold_one` |
| Section 6 Zolotarev bound (lines 688–696) | `densityRemainder_repaired_eq_zolotarev`, `counterexample_zolotarev_equality_nonzero_beta` |
| Formalization notes & non-vacuity witnesses | `ErrataWitnesses.lean` (`strictlyStableCDF_one_one`, `counterexample_*_for_all_small`, `counterexample_corollary1_zero_x`, etc.) |
