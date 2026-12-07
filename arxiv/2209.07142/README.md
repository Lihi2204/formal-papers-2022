# Explicit Structure of Vanishing Viscosity Limits for Two-Delta Initial Data (`arXiv:2209.07142v1`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies occur in the compiled LaTeX source `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v2`, 2022-09-15). All three arise in Case 2 (`u_a > 0`, `u_b > 0`) as typographical substitutions of `d` or `b` in switching-time formulas.

### 1. Case 2 Upper Switching Time `t_{a,2}` in `γ_a`

- **Source location**: `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v2`), Section 2, Theorem statement (line 361) and Case 2 proof (line 1543).
- **Note**: The definition of `γ_a(t)` writes the second switching time as
  $$t_{a,2} := \frac{(d - a)^2}{2 \left(\sqrt{u_a + u_b} - \sqrt{u_b}\right)^2}.$$
  However, the contact line `(a + b)/2 + (u_a / (b - a)) t` meets the outer rarefaction parabola `a + √(2 (u_a + u_b) t)` at the triple-intersection point `(x*, t*)` (line 397), whose time coordinate is
  $$t^* = \frac{(b - a)^2}{2 \left(\sqrt{u_a + u_b} - \sqrt{u_b}\right)^2},$$
  matching `t_{b,2}` in `γ_{b,1}` (line 370). Since `b < d` and `a < b`, `(d - a)^2 > (b - a)^2`, so using `(d - a)^2` delays the switch past `t*` and makes `γ_a(t)` discontinuous at `t = t_{a,2}` as well as strictly larger than `γ_{b,2}(t)` on `(t*, t_{a,2})`.
- **Counterexample ([`Case2Errata.lean`](Papers/arxiv_2209_07142/Case2Errata.lean))**: For the valid Case 2 Subcase 3 parameters `(a, c, b, d, u_a, u_b) = (0, 1/2, 1, 10, 1, 1)` (`case2_errata_data_valid`), at `(x, t) = (5, 5)` (`t* < 5 < 100 / (2 (√2 - 1)^2)`), the unmodified curve `case2PaperGammaA 0 1 10 1 1 5 = 5.5 > 5` predicts a rarefaction velocity `(5 - 0)/5 = 1`, whereas `case2GammaA 0 1 1 1 5 = √20 < 5` and `viscousVelocity 0 1 1 1 ε 5 5 → 0` as `ε → 0⁺` (`case2_erratum_gammaA_counterexample`), and global Lebesgue a.e. convergence at `t = 5` also fails (`case2_erratum_gammaA_ae_counterexample`).
- **Amended declaration**: `Papers.arxiv_2209_07142.case2GammaA` in [`CurvesCase2.lean`](Papers/arxiv_2209_07142/CurvesCase2.lean).

### 2. Case 2 Third Switching Time `t_{c,3}` in `γ_c`

- **Source location**: `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v2`), Section 2, Theorem statement (line 388) and Case 2 proof (line 1570).
- **Note**: The definition of `γ_c(t)` writes the third switching time as
  $$t_{c,3} := \frac{(d - a)^2}{2 \left(\sqrt{u_a + u_b} - \sqrt{u_b}\right)^2}$$
  instead of `t* = (b - a)^2 / (2 (√(u_a + u_b) - √u_b)^2)`. After `t_{c,2} = (b - a)^2 / (2 u_a)`, the shock `γ_c(t)` coincides with `γ_a(t)` and `γ_{b,1}(t)` along the line `(a + b)/2 + (u_a / (b - a)) t` until meeting `γ_{b,2}(t)` at `(x*, t*)`, after which all three travel along `a + √(2 (u_a + u_b) t)`.
- **Counterexample ([`Case2Errata.lean`](Papers/arxiv_2209_07142/Case2Errata.lean))**: For `(a, c, b, d, u_a, u_b, ρ_c, ρ_d) = (0, 1/2, 1, 10, 1, 1, 1, 1)` at `(x, t) = (5, 5)`, `case2PaperGammaC 0 (1/2) 1 10 1 1 5 = 5.5 > 5` predicts a limiting density potential `0`, whereas `case2GammaC 0 (1/2) 1 1 1 5 = √20 < 5` and `viscousPotentialR 0 (1/2) 1 10 1 1 1 1 ε 5 5 → 1` as `ε → 0⁺` (`case2_erratum_gammaC_counterexample`), and spacetime distributional density convergence fails both against an explicit `C_c^∞` test function supported in `ℝ × (0, ∞)` (`case2_erratum_gammaC_dist_counterexample`) and in `𝓓'(upperHalfPlane, ℝ)` (`case2_erratum_gammaC_dist_upperHalfPlane_counterexample`).
- **Amended declaration**: `Papers.arxiv_2209_07142.case2GammaC` in [`CurvesCase2.lean`](Papers/arxiv_2209_07142/CurvesCase2.lean).

### 3. Case 2 Subcase 3 (`d > x*`) Switching Time `t_d` in `γ_d`

- **Source location**: `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v2`), Section 2, Theorem statement (line 432) and Case 2 proof (line 1657).
- **Note**: In Subcase 3 (`d > x*`), the shock curve `γ_d(t)` is defined with switching time
  $$t_d := \frac{(d - b)^2}{2 u_b}$$
  followed by `a + √(2 (u_a + u_b) t)` for `t ≥ t_d`. Because `d > x*`, the inner parabola `b + √(2 u_b t)` merges with the outer shock `a + √(2 (u_a + u_b) t)` at `t = t*` before reaching `x = d`; the stationary shock `x = d` is overtaken by `a + √(2 (u_a + u_b) t)` at
  $$t_d = \frac{(d - a)^2}{2 (u_a + u_b)} > t^*.$$
  Using `(d - b)^2 / (2 u_b)` makes `γ_d(t)` jump discontinuously at `t = t_d` (since `a + √(2 (u_a + u_b) t_d) ≠ d` when `d > x*`).
- **Counterexample ([`Case2Errata.lean`](Papers/arxiv_2209_07142/Case2Errata.lean))**: For `(a, c, b, d, u_a, u_b, ρ_c, ρ_d) = (0, 1/2, 1, 10, 1, 1, 1, 1)` at `(x, t) = (10.5, 30)`, `(10 - 1)^2 / (2 · 1) = 40.5 > 30`, so `case2PaperGammaDSub3 0 1 10 1 1 30 = 10 < 10.5` (which, together with `γ_c(30) < 10.5`, predicts potential `ρ_c + ρ_d = 2`), whereas the repaired switching time is `(10 - 0)^2 / (2 · 2) = 25 < 30`, giving `case2GammaDSub3 0 10 1 1 30 = √120 > 10.5` and `viscousPotentialR 0 (1/2) 1 10 1 1 1 1 ε 10.5 30 → 0` as `ε → 0⁺` (`case2_erratum_gammaDSub3_counterexample`), and spacetime distributional density convergence fails both against an explicit `C_c^∞` test function supported in `ℝ × (0, ∞)` (`case2_erratum_gammaDSub3_dist_counterexample`) and in `𝓓'(upperHalfPlane, ℝ)` (`case2_erratum_gammaDSub3_dist_upperHalfPlane_counterexample`).
- **Amended declaration**: `Papers.arxiv_2209_07142.case2GammaDSub3` in [`CurvesCase2.lean`](Papers/arxiv_2209_07142/CurvesCase2.lean).

### Minor Intermediate Display Notes (Unaffecting Theorem Statements)

- In Appendix Item 2 (`Interaction_between_two_delta_waves.tex`, lines 2936 and 2942), two intermediate steps for the limits involving `C_ε` and `D_ε` write `f(B_ε)` where `f(C_ε)` and `f(D_ε)` are intended; the resulting limit values `0` are unaffected and proved directly for every `p` with `|x - a| < |x - p|` in `tendsto_scaled_exp_mul_other_paperErfc_exp_abs_zero` ([`ErfcLimit.lean`](Papers/arxiv_2209_07142/ErfcLimit.lean)).
- In Case 5 (`Interaction_between_two_delta_waves.tex`, line 732), `γ_d(t) := d` is left implicit in the Case 5 curve block and made explicit as `case5GammaD d t = d` in [`CurvesCase56.lean`](Papers/arxiv_2209_07142/CurvesCase56.lean).

## Source & Attribution

- **Title**: *Explicit structure of the vanishing viscosity limits with initial data consisting of $\delta$-distributions starting from two point sources*
- **Author(s)**: Abhishek Das
- **Copyright**: Copyright © 2022 Abhishek Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07142 (`arXiv:2209.07142v2`, submitted 2022-09-15); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the mathematical results** in `arXiv:2209.07142v2` (`Interaction_between_two_delta_waves.tex`, Section 2 main theorem across all six velocity-sign cases and all subcases, together with the Appendix asymptotic lemmas), proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Exact viscous PDEs & generalized Hopf–Cole system**: linear heat equations `V^ε_t = (ε/2) V^ε_{xx}`, `S^ε_t = (ε/2) S^ε_{xx}`, generalized Hopf–Cole potentials `U^ε = -ε log V^ε` and `R^ε = S^ε / V^ε`, positivity, uniform `L^∞` bounds, `C^n` spatial smoothness, and exact verification of the viscous modified adhesion system `u^ε_t + ((u^ε)^2 / 2)_x = (ε / 2) u^ε_{xx}`, `ρ^ε_t + (ρ^ε u^ε)_x = (ε / 2) ρ^ε_{xx}` for `ε > 0`, `t > 0`.
- **Distributional initial traces (`t → 0⁺`)**: pointwise `t → 0⁺` limits of `V^ε`, `S^ε`, `U^ε`, `R^ε` off the jump points `a < c < b < d` and distributional convergence `∫ u^ε(x, t) ψ(x) dx → u_a ψ(a) + u_b ψ(b)`, `∫ ρ^ε(x, t) ψ(x) dx → ρ_c ψ(c) + ρ_d ψ(d)` against every compactly supported `C¹` test function `ψ`.
- **Vanishing-viscosity limits (`ε → 0⁺`) across all six cases (`u_a ≠ 0`, `u_b ≠ 0`)**:
  - Five-region pointwise limits on `(-∞, a)`, `(a, c)`, `(c, b)`, `(b, d)`, and `(d, ∞)` in every case (`Cases 1–6`).
  - Global Lebesgue almost-everywhere convergence `u^ε(x, t) → u(x, t)` and `R^ε(x, t) → R(x, t)` for every `t > 0`.
  - Spacetime distributional convergence `ρ^ε = R^ε_x → ρ_c δ_{x = γ_c(t)} + ρ_d δ_{x = γ_d(t)}` on `ℝ × (0, ∞)` both against compactly supported `C¹` test functions (`twoDeltaDensityPairing`) and in Mathlib's bundled distribution space `𝓓'(upperHalfPlane, ℝ)` (`twoDeltaDensityDist`).
- **Formalization notes**: Three switching-time formulas in Case 2 of `arXiv:2209.07142v2` contain typographical slips (`(d - a)^2` in place of `(b - a)^2` in `γ_a` and `γ_c`, and `(d - b)^2 / (2 u_b)` in place of `(d - a)^2 / (2 (u_a + u_b))` in Subcase 3 `γ_d`). Both the repaired curves and the source-verbatim curves with compiling counterexamples are formalized; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2209.07142v2`) | Lean Module (`Papers.arxiv_2209_07142.*`) | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`erfc` properties) & Appendix Item 1 | [`ErfcAsymp.lean`](Papers/arxiv_2209_07142/ErfcAsymp.lean) | `paperErfc`, `paperErfc_eq_sqrt_pi_div_two_mul_erfc`, `paperErfc_asymp_bound`, `paperErfc_isLittleO_expansion`, `erfcFactor`, `tendsto_erfcFactor_atTop` |
| Section 2 (`erfc(P_ε)/erfc(Q_ε)`) & Appendix Item 2 | [`ErfcLimit.lean`](Papers/arxiv_2209_07142/ErfcLimit.lean) | `tendsto_paperErfc_div_paperErfc_zero`, `tendsto_exp_mul_paperErfc_zero`, `tendsto_weighted_paperErfc_div_zero`, `tendsto_gauss_div_paperErfc_self` |
| Section 2 (Hopf–Lax exponents, Case 1 curves, `(x*, t*)`) | [`CurvesBasic.lean`](Papers/arxiv_2209_07142/CurvesBasic.lean) | `expLeft`, `expMid`, `expRight`, `twoJumpPotential`, `case1GammaA`–`D`, `case1Velocity`, `case34XStar`, `case34TStar` |
| Section 2 (Case 2 curves & switching times) | [`CurvesCase2.lean`](Papers/arxiv_2209_07142/CurvesCase2.lean) | `case2XStar`, `case2TStar`, `case2Ta1`, `case2GammaA`, `case2GammaB1`, `case2GammaB2`, `case2GammaC`, `case2GammaD`, `case2Velocity`, `case2PaperGamma*` |
| Section 2 (Cases 3 & 4 curves & switching times) | [`CurvesCase34.lean`](Papers/arxiv_2209_07142/CurvesCase34.lean) | `case3Ta2`, `case3Gamma*`, `case3Velocity`, `case4Ta2`, `case4Gamma*`, `case4Velocity` |
| Section 2 (Cases 5 & 6 curves & switching times) | [`CurvesCase56.lean`](Papers/arxiv_2209_07142/CurvesCase56.lean) | `case5Gamma*`, `case5Velocity`, `case6Ta1`, `case6Ta2`, `case6Gamma*`, `case6Velocity` |
| Section 2 (spacetime distributional pairing & FTC) | [`DistributionalLimit.lean`](Papers/arxiv_2209_07142/DistributionalLimit.lean) | `spacetimeDiracPairing`, `twoDeltaDensityPairing`, `spatialDerivPairing`, `tendsto_twoDeltaDensity_of_tendsto_potential` |
| Section 2 (Mathlib `𝓓'(Ω, ℝ)` distribution lift) | [`DistributionBridge.lean`](Papers/arxiv_2209_07142/DistributionBridge.lean) | `upperHalfPlane`, `curveDiracDist`, `twoDeltaDensityDist`, `lineDeriv_ofFun_eq_integral_deriv`, `tendsto_lineDeriv_ofFun_twoDeltaDensity` |
| Section 2 (`V^ε`, `S^ε`, `U^ε`, `R^ε`, bounds & smoothness) | [`ViscousSolution.lean`](Papers/arxiv_2209_07142/ViscousSolution.lean) | `viscousDenom`, `viscousNumS`, `heatV`, `heatS`, `viscousPotentialU`, `viscousPotentialR`, `viscousVelocity`, `viscousDensity` |
| Section 2 (heat equations, Hopf–Cole & viscous PDEs) | [`ViscousPDE.lean`](Papers/arxiv_2209_07142/ViscousPDE.lean) | `heatV_pde`, `heatS_pde`, `viscousVelocity_eq_hopfCole`, `viscousPotentialU_pde`, `viscousPotentialR_pde`, `viscousVelocity_pde`, `viscousDensity_pde` |
| Section 2 (`t → 0⁺` initial data traces) | [`ViscousInitialTrace.lean`](Papers/arxiv_2209_07142/ViscousInitialTrace.lean) | `tendsto_heatV_nhdsGT_zero_*`, `tendsto_viscousPotentialR_nhdsGT_zero_*`, `tendsto_viscousVelocity_integral_nhdsGT_zero`, `tendsto_viscousDensity_integral_nhdsGT_zero` |
| Section 2 (five-region `A_ε, B_ε, C_ε, D_ε` identities) | [`RegionRepresentations.lean`](Papers/arxiv_2209_07142/RegionRepresentations.lean) | `viscousDenom_region{1,23,45}`, `viscousNumS_region{12,3,4,5}`, `viscousVelocity_region{1,23,45}`, `viscousPotentialR_region{1..5}` |
| Section 2 (3-mode Hopf–Lax convergence) | [`HopfLaxLimits.lean`](Papers/arxiv_2209_07142/HopfLaxLimits.lean) | `finite_hopfLax_ties`, `expLeft_lt_expMid_of_lt`..`expRight_lt_expLeft_of_gt`, `tendsto_viscous_of_exp{Left,Mid,Right}_lt` |
| Section 2, Case 1 (`u_a < 0`, `u_b > 0`) | [`Case1Limit.lean`](Papers/arxiv_2209_07142/Case1Limit.lean) | `case1_limit_region{1..5}`, `case1_tendsto_velocity_ae`, `case1_tendsto_potentialR_ae`, `case1_tendsto_twoDeltaDensityPairing`, `case1_tendsto_twoDeltaDensityDist` |
| Section 2, Case 2 (`u_a > 0`, `u_b > 0`) | [`Case2Limit.lean`](Papers/arxiv_2209_07142/Case2Limit.lean) | `case2_limit_region{1..5}`, `case2_tendsto_velocity_ae`, `case2_tendsto_potentialR_ae`, `case2_tendsto_twoDeltaDensityPairing`, `case2_tendsto_twoDeltaDensityDist` |
| Section 2, Case 2 formalization notes counterexamples | [`Case2Errata.lean`](Papers/arxiv_2209_07142/Case2Errata.lean) | `case2PaperVelocity`, `case2_errata_data_valid`, `case2_erratum_gammaA_counterexample`, `case2_erratum_gammaA_ae_counterexample`, `case2_erratum_gammaC_counterexample`, `case2_erratum_gammaC_dist_counterexample`, `case2_erratum_gammaC_dist_upperHalfPlane_counterexample`, `case2_erratum_gammaDSub3_counterexample`, `case2_erratum_gammaDSub3_dist_counterexample`, `case2_erratum_gammaDSub3_dist_upperHalfPlane_counterexample` |
| Section 2, Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`) | [`Case3Limit.lean`](Papers/arxiv_2209_07142/Case3Limit.lean) | `case3_limit_region{1..5}`, `case3_tendsto_velocity_ae`, `case3_tendsto_potentialR_ae`, `case3_tendsto_twoDeltaDensity*` |
| Section 2, Case 4 (`u_a > 0`, `u_b < 0`, `u_a + u_b < 0`) | [`Case4Limit.lean`](Papers/arxiv_2209_07142/Case4Limit.lean) | `case4_limit_region{1..5}`, `case4_tendsto_velocity_ae`, `case4_tendsto_potentialR_ae`, `case4_tendsto_twoDeltaDensity*` |
| Section 2, Case 5 (`u_a > 0`, `u_b < 0`, `u_a + u_b = 0`) | [`Case5Limit.lean`](Papers/arxiv_2209_07142/Case5Limit.lean) | `case5_limit_region{1..5}`, `case5_tendsto_velocity_ae`, `case5_tendsto_potentialR_ae`, `case5_tendsto_twoDeltaDensity*` |
| Section 2, Case 6 (`u_a < 0`, `u_b < 0`) | [`Case6Limit.lean`](Papers/arxiv_2209_07142/Case6Limit.lean) | `case6_limit_region{1..5}`, `case6_tendsto_velocity_ae`, `case6_tendsto_potentialR_ae`, `case6_tendsto_twoDeltaDensity*` |
| Section 2 (unified main theorem & non-vacuity) | [`MainTheorem.lean`](Papers/arxiv_2209_07142/MainTheorem.lean) | `twoDeltaVelocity`, `twoDeltaDensityPairingUnified`, `twoDeltaDensityDistUnified`, `vanishing_viscosity_two_delta`, `case*_nonvacuous` |
| Umbrella re-export | [`../arxiv-2209.07142.lean`](Papers/arxiv_2209_07142/) | Public re-export of all modules in `Papers.arxiv_2209_07142` |
