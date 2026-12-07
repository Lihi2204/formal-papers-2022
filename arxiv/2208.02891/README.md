# Formalization of `arXiv:2208.02891`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA decomposition model* (`arXiv:2208.02891v1`, 2022-08-04) by Mohamed Jebalia and Abderrazek Karoui.

## Source & Attribution

- **Title**: *A Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA decomposition model*
- **Author(s)**: Mohamed Jebalia, Abderrazek Karoui
- **Copyright**: Copyright © 2022 Mohamed Jebalia, Abderrazek Karoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02891 (`arXiv:2208.02891`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verified mathematical results**: Every formal claim in Sections 2–6 (`Lemma 1`, `Lemma 2`, `Proposition 1`, `Corollary 1`, `Lemma 3`, `Proposition 2`, `Remark 1`, `Lemma 4`, `Theorem 1`, `Remark 2`, `Theorem 2`, `Definition 1`, `Lemma 5`, `Theorem 3`, and `Remark 3`) is proved in full, with sharp hypothesis/formulation repairs documented in [Formalization Notes](#formalization-notes) whenever the source statement or proof contains an inaccuracy.
- **Discrepancy witnesses & repairs**: Constructive counterexamples on genuine carriers for the discrepancies in `arXiv:2208.02891v1` (in `Lemma 1(2)`, `Lemma 1(3)`, `Proposition 2` branch 2, `Definition 1`, `Lemma 5` threshold and intermediate estimates, and `Theorem 3` proof steps) are proved under standard Lean axioms in [`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean) and detailed in [Formalization Notes](#formalization-notes).
- **Numerical simulation outputs (Section 7)**: `Table 1`, `Figure 1` (`Graph1.png`), `Table 2`, and `Table 3` report empirical Monte Carlo random-matrix spectra and regression MSE values. The formalization proves the exact polynomial-space dimensions `M_{N,2,4}` and `M_{N,2,6}` (`Example 1`), defines the Section 7 test regression functions `testFct1`, `testFct2` and `empiricalMSE` (`Examples 2–3`), and proves their uniform bounds and additive decomposition; the Monte Carlo table entries themselves are empirical simulation outputs rather than formal theorems.

## Supporting Reusable Library Modules (`PaperLib`)

Paper-independent analytic prerequisites developed for this formalization live under `PaperLib/`:

- `PaperLib.Analysis.SpecialFunctions.GammaBatir` — Batir's double-sided Gamma inequalities (`Gamma_lt_batir`, `Gamma_le_batir` for `x > -1/2`, `batir_le_Gamma` for `x ≥ 0`, and `exists_Gamma_lt_batir` sharpness on `(-1/2, 0)`).
- `PaperLib.Analysis.SpecialFunctions.SchlaefliIntegral` — Schläfli's integral representation for `Real.besselJ`, positivity/monotonicity on `(0, ν]`, and uniform oscillatory tail bounds.
- `PaperLib.Analysis.SpecialFunctions.BesselUniform` — `|J_μ(x)| ≤ |x|^μ / (2^μ Γ(μ+1))` for `μ ≥ -1/2`, Landau–Krasikov uniform `r^{-1/3}` turning-point bounds, and `(x^2 - r^2)^{-1/4}` tail bounds.
- `PaperLib.Analysis.OrthogonalPolynomials.JacobiFourierBessel` — Fourier–Bessel transform identities for symmetric orthonormal Jacobi polynomials against `(1 - y^2)^α`.

## Module Map (`Papers/arxiv_2208_02891/`)

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2208_02891/Defs.lean) | Shared canonical carriers: `wAlpha`, `hAlpha`, `pTilde`, `CAlpha`, `etaAlpha`, `DConst`, `symmJacobiProbMeasure`, `prodJacobiMeasure`, `prodJacobiProbMeasure`, `anovaProdPoly`, `anovaBasisVec`, `KNmdFinset`, `MDim`, `anovaPolySpace`, `designMatrix`, `gramMatrix`, `lsEstimator`, `truncEstimator`, `torusEmbed`, `sobolevWeight`, `sobolevNorm`, `wienerWeightNorm`, `torusAnovaTruncFun`, `jacobiCoeff`, `jacobiProj` |
| [`JacobiEstimates.lean`](Papers/arxiv_2208_02891/JacobiEstimates.lean) | Section 2: `Lemma 1` (`integral_exp_mul_pTilde_mul_wAlpha`, `abs_besselJ_le_abs_rpow_div_Gamma`, `Gamma_add_one_le_batir`, `batir_le_Gamma_add_one`), `Lemma 2` (`hAlpha_zero_bounds`), `Proposition 1` (`abs_pTilde_zero_le`, `abs_pTilde_neg_half_le`, `abs_pTilde_pos_le`), `Corollary 1` (`sum_abs_pTilde_le`) |
| [`AnovaSpace.lean`](Papers/arxiv_2208_02891/AnovaSpace.lean) | Section 3 & Example 1: `Lemma 3` (`weightedL2Inner_anovaProdPoly`, `anovaHilbertBasis`, `linearIndependent_anovaProdPoly`), `Proposition 2` (`finrank_anovaPolySpace`, `MDim_le_of_le_half_min`, `MDim_le_of_le_half_max`, `MDim_eq_add_choose_of_eq_min`, `MDim_le_of_eq_min`), `Remark 1`, `MDim_example1_d4`, `MDim_example1_d6` |
| [`Stability.lean`](Papers/arxiv_2208_02891/Stability.lean) | Section 4: `Lemma 4` (`abs_anovaProdPoly_zero`, `abs_anovaProdPoly_le`, `abs_anovaProdPoly_le_of_mem_KNmdFinset`), `Theorem 1` (`condNumber_gramMatrix_prob_ge`), `Remark 2` (`DConst_neg_half_lt`) |
| [`L2Risk.lean`](Papers/arxiv_2208_02891/L2Risk.lean) | Section 5: `Theorem 2` (`expected_weightedL2NormSq_sub_truncEstimator_le`) and supporting measurability/integrability infrastructure |
| [`WeightedSobolev.lean`](Papers/arxiv_2208_02891/WeightedSobolev.lean) | Section 6 & Examples 2–3: torus Parseval/Sobolev/Wiener embeddings, Potts Lemma 3.9 contractions and ANOVA truncation bounds (`torusL2Norm_sub_torusAnovaTruncFun_le`, `weightedL2NormComplex_sub_torusAnovaTruncFun_le`, `norm_sub_torusAnovaTruncFun_le_of_le`), `testFct1`, `testFct2`, `empiricalMSE` |
| [`BesselSobolev1D.lean`](Papers/arxiv_2208_02891/BesselSobolev1D.lean) | 1D Fourier–Jacobi transform `jacobiFourier1D` and Bessel–Sobolev inequality `tsum_sobolev_norm_sq_jacobiFourier1D_le` for all `α ≥ -1/2`, `r > 1/2` |
| [`JacobiDyadicSobolev.lean`](Papers/arxiv_2208_02891/JacobiDyadicSobolev.lean) | Dyadic-shell 1D weighted Sobolev-to-Jacobi decay `tsum_rpow_norm_sq_jacobi_le` for `α ≥ 0`, `r > 1/2` |
| [`JacobiSobolevDecay.lean`](Papers/arxiv_2208_02891/JacobiSobolevDecay.lean) | Multivariate Fourier–Jacobi factorization, threshold lemma `rpow_mul_rpow_le_rpow_of_div_log_ge`, and `Lemma 5` (`norm_jacobiCoeff_le_prod_rpow`, `norm_jacobiCoeff_torusAnovaTermFun_le`) |
| [`MultivariateBesselSobolev.lean`](Papers/arxiv_2208_02891/MultivariateBesselSobolev.lean) | Multivariate `L²` Bessel–Sobolev inequality `summable_tsum_prod_rpow_norm_sq_jacobiCoeff_le` for `α ≥ 0`, `r > 1/2` |
| [`JacobiProjectionAPI.lean`](Papers/arxiv_2208_02891/JacobiProjectionAPI.lean) | Complex `L²` Hilbert-projection identities and Weierstrass uniform expansion `norm_sub_jacobiProj_le_tsum_on_Icc` |
| [`MoebiusProjection.lean`](Papers/arxiv_2208_02891/MoebiusProjection.lean) | Coordinate marginal expectation `marginalProj` and `L^∞`-bounded Möbius ANOVA projection `moebiusProj` |
| [`QualityL2.lean`](Papers/arxiv_2208_02891/QualityL2.lean) | Section 6: `Theorem 3` weighted `L²` estimate (`weightedL2NormComplex_sub_jacobiProj_le`, `weightedL2Norm_sub_jacobiProjReal_le`) and `Remark 3` (`weightedL2NormComplex_sub_jacobiProj_remark3`, `weightedL2NormComplex_sub_jacobiProj_of_dom_le`, `weightedL2NormComplex_sub_jacobiProj_diag_le`, `remark3_hypothesis_nonvacuous`) |
| [`QualityLInf.lean`](Papers/arxiv_2208_02891/QualityLInf.lean) | Section 6: `Theorem 3` uniform `L^∞(I^d)` estimate (`norm_sub_jacobiProj_le`, `abs_sub_jacobiProjReal_le`) |
| [`SobolevRisk.lean`](Papers/arxiv_2208_02891/SobolevRisk.lean) | Combined `Remark 3` Sobolev `L²`-risk corollaries (`expected_weightedL2NormSq_sub_truncEstimator_sobolev_le`, `expected_weightedL2NormSq_sub_truncEstimator_sobolev_of_dom_le`, `expected_weightedL2NormSq_sub_truncEstimator_sobolev_remark3`) |
| [`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean) | Standard-axiom counterexamples for source discrepancies in `arXiv:2208.02891v1` |

## Source-to-Lean Correspondence

| Paper Reference (`Paper1_Jebalia_Karoui_2022.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Section 2, `Lemma 1` (Eqs. (6)–(8), lines 193–217) | `integral_exp_mul_pTilde_mul_wAlpha`, `_neg`, `_complex`, `_neg_half_zero`, `abs_besselJ_le_abs_rpow_div_Gamma`, `Gamma_add_one_le_batir`, `batir_le_Gamma_add_one` (`JacobiEstimates.lean`) | Repaired domains (`m ≥ 1 ∨ -1/2 < α` and `x ≠ 0` in Eq. (6); `μ ≥ -1/2` in Eq. (7); `x ≥ 0` for Batir lower bound in Eq. (8)); see [Formalization Notes](#formalization-notes) |
| Section 2, `Lemma 2` (Eq. (9), lines 223–233) | `inv_CAlpha_sq_le_hAlpha_zero`, `hAlpha_zero_le_two_pi`, `hAlpha_zero_bounds` (`JacobiEstimates.lean`) | Proved directly for all `α ≥ -1/2` |
| Section 2, `Proposition 1` (Eqs. (10)–(11), lines 295–316) | `abs_pTilde_zero_le`, `abs_pTilde_neg_half_le`, `abs_pTilde_pos_le` (`JacobiEstimates.lean`) | Direct proof across `α = -1/2` and `α > -1/2` |
| Section 2, `Corollary 1` (Eq. (12), lines 369–378) | `sum_abs_pTilde_le`, `sum_sSup_abs_pTilde_le` (`JacobiEstimates.lean`) | Faithful |
| Section 3, `Lemma 3` (lines 424–433) | `weightedL2Inner_anovaProdPoly`, `anovaHilbertBasis`, `orthonormal_anovaBasisVec`, `dense_span_anovaBasisVec`, `linearIndependent_anovaProdPoly` (`AnovaSpace.lean`) | Faithful |
| Section 3, `Proposition 2` (Eqs. (19)–(21), lines 512–537) | `card_KNpFinset`, `card_KNmdFinset`, `finrank_anovaPolySpace`, `finrank_anovaPolyLpSpace`, `MDim_le_of_le_half_min`, `MDim_le_of_le_half_max`, `MDim_eq_add_choose_of_eq_min`, `MDim_le_of_eq_min` (`AnovaSpace.lean`) | Branch 2 repaired with `2 * m ≤ max d N`; see [Formalization Notes](#formalization-notes) |
| Section 3, `Remark 1` (lines 606–610) | `mem_KNmdFinset_self_iff`, `MDim_self_eq_add_choose` (`AnovaSpace.lean`) | Faithful |
| Section 4, `Lemma 4` (lines 687–719) | `abs_anovaProdPoly_zero`, `abs_anovaProdPoly_le`, `abs_anovaProdPoly_le_of_mem_KNmdFinset` (`Stability.lean`) | Faithful |
| Section 4, `Theorem 1` (lines 805–815) | `condNumber_gramMatrix_prob_ge` (`Stability.lean`) | Faithful via Matrix Chernoff + Gershgorin disc bounds |
| Section 4, `Remark 2` (lines 884–886) | `DConst_neg_half_lt` (`Stability.lean`) | Proves strict minimality of `D(N, -1/2)` for `N ≥ 1` |
| Section 5, `Theorem 2` (lines 904–922) | `expected_weightedL2NormSq_sub_truncEstimator_le` (`L2Risk.lean`) | Faithful (with `hAlpha α 0` mass factor on the estimator norm in the paper's proof matched to `prodJacobiMeasure`) |
| Section 6, `Definition 1` (lines 1082–1093) | `sobolevWeight`, `sobolevNorm`, `MemWeightedSobolev`, `wienerWeightNorm`, `MemWeightedWiener` (`Defs.lean`) | Restores missing square root on `sobolevNorm`; see [Formalization Notes](#formalization-notes) |
| Section 6, `Lemma 5` (lines 1097–1111) | `norm_jacobiCoeff_torusAnovaTermFun_le`, `norm_jacobiCoeff_le_prod_rpow` (`JacobiSobolevDecay.lean`) | Proved unconditionally for all `α ≥ -1/2, k ≠ 0`; threshold typo and intermediate proof notes in [Formalization Notes](#formalization-notes) |
| Section 6, `Theorem 3` (lines 1288–1312) | `weightedL2NormComplex_sub_jacobiProj_le`, `weightedL2Norm_sub_jacobiProjReal_le` (`QualityL2.lean`); `norm_sub_jacobiProj_le`, `abs_sub_jacobiProjReal_le` (`QualityLInf.lean`) | `L²` bound proved across all `α ≥ -1/2` without the broken threshold or false `\Pi_{N,m}(T_m f) = \Pi_{N,m}(f)` / bounded-`w_α` assumptions; the `L^∞` bound (`QualityLInf.norm_sub_jacobiProj_le`, `abs_sub_jacobiProjReal_le`) explicitly adds `MemWeightedWiener d s f` (required for `d = 1`, where `H^{s+1/2}` does not embed into `\mathcal{A}^s`) and `Continuous f`; see [Formalization Notes](#formalization-notes) |
| Section 6, `Remark 3` (lines 1424–1428) | `weightedL2NormComplex_sub_jacobiProj_remark3`, `weightedL2NormComplex_sub_jacobiProj_of_dom_le`, `weightedL2NormComplex_sub_jacobiProj_diag_le` (`QualityL2.lean`); `expected_weightedL2NormSq_sub_truncEstimator_sobolev_le`, `expected_weightedL2NormSq_sub_truncEstimator_sobolev_of_dom_le`, `expected_weightedL2NormSq_sub_truncEstimator_sobolev_remark3` (`SobolevRisk.lean`) | Faithful under the stated dominance hypothesis `2^{(s+d/2)(m+1)} > 3^d γ_{m,N}^{m-d/2-s}` (equivalent to `2^{-(s+d/2)(m+1)} < 3^{-d} γ_{m,N}^{s+d/2-m}`), plus the relaxed `2^{-(s+d/2)(m+1)} ≤ γ_{m,N}^{s+d/2-m}` and `m = d` diagonal forms |
| Section 7, `Example 1` (`Table 1`, `Figure 1`, lines 1436–1473) | `MDim_example1_d4`, `MDim_example1_d6` (`AnovaSpace.lean`) | Exact dimensions verified; `Table 1` spectra / `Graph1.png` are empirical simulations |
| Section 7, `Example 2` (`Table 2`, lines 1475–1508) | `testFct1`, `abs_testFct1_le`, `testFct1_eq_sum_coord`, `empiricalMSE` (`WeightedSobolev.lean`) | Synthetic test function and empirical MSE formalized; `Table 2` values are simulation outputs |
| Section 7, `Example 3` (`Table 3`, lines 1510–1535) | `testFct2`, `testFct2_pos`, `testFct2_le_three`, `abs_testFct2_le_three`, `empiricalMSE` (`WeightedSobolev.lean`) | Synthetic test function and bounds formalized; `Table 3` values are simulation outputs |

## Build and Verification

Scoped verification targets (after building in the workspace):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2208_02891
```

## Formalization Notes

This section records mathematical statement and proof discrepancies identified in the source LaTeX (`Paper1_Jebalia_Karoui_2022.tex`, `arXiv:2208.02891v1`) during Lean 4 formalization, together with standard-Lean-axiom counterexamples in [`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean) and the sharp repairs verified across `Papers.arxiv_2208_02891` and `PaperLib`.

### 1. Lemma 1(1)–(2): Fourier–Bessel Identity Domain and Bessel Bound on `(-1, -1/2)` (Eqs. (6)–(7), `Paper1_Jebalia_Karoui_2022.tex:196-208`, `arXiv:2208.02891v1`)

- **Source statement (Lemma 1(2), Eq. (7), lines 204–208)**: Claims that for all `x ∈ ℝ` and all real `μ > -1`,
  `$|J_{\mu}(x)| \le \frac{|x|^{\mu}}{2^{\mu} \Gamma(\mu+1)}$`.
- **Discrepancy**: The inequality fails when `-1 < μ < -1/2`. For `μ = -3/4` and `x = 2`, alternating partial-sum bounds on the Bessel series give `|J_{-3/4}(2)| ≥ (7/5) / Γ(1/4) > 1 / Γ(1/4) = |2|^{-3/4} / (2^{-3/4} Γ(1/4))`. (In addition, at `x = 0` with `-1 < μ < 0`, `|x|^μ` diverges.)
- **Lean counterexample**: `Papers.arxiv_2208_02891.erratum_bessel2_lt_neg_half` ([`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean)).
- **Sharp repair**: The bound holds for all `μ ≥ -1/2` (and for nonnegative integers `μ ∈ ℕ`). It is proved in `PaperLib.Analysis.SpecialFunctions.BesselUniform` (`Real.abs_besselJ_le_div_Gamma_of_ge_neg_half`) and applied in `JacobiEstimates.lean` (`abs_besselJ_le_abs_rpow_div_Gamma`, `norm_complex_besselJ_le_abs_rpow_div_Gamma`).
- **Domain note on Lemma 1(1), Eq. (6) (lines 196–203)**: The identity involving `√(Γ(m + 2α + 1))` and `x^{-(α + 1/2)}` requires `m ≥ 1 ∨ -1/2 < α` (with `(m = 0, α = -1/2)` handled by `integral_exp_mul_pTilde_neg_half_zero` using `√π J_0(x)`) and `x ≠ 0` (using `|x|` with `(-1)^m` for `x < 0` in the real case, or `Complex.besselJ` and `(x : ℂ)^(α + 1/2)` in the complex case).

### 2. Lemma 1(3): Batir Gamma Lower Bound on `(-1/2, 0)` (Eq. (8), `Paper1_Jebalia_Karoui_2022.tex:209-215`, `arXiv:2208.02891v1`)

- **Source statement (lines 209–215)**: Claims that for all `x > -1/2`,
  `$\sqrt{2e}\left(\frac{x + 1/2}{e}\right)^{x + 1/2} \le \Gamma(x + 1) \le \sqrt{2\pi}\left(\frac{x + 1/2}{e}\right)^{x + 1/2}$`.
- **Discrepancy**: While the upper bound holds for all `x > -1/2`, the lower bound fails near `x = -1/2` because `Γ(1/2) = √π ≈ 1.772 < √(2e) ≈ 2.332`.
- **Lean counterexample**: `Papers.arxiv_2208_02891.erratum_batir_lower_neg` ([`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean)), re-exporting `Real.exists_Gamma_lt_batir` (`GammaBatir.lean`).
- **Sharp repair**: The upper bound is proved for `x > -1/2` (`Real.Gamma_le_batir`, `Gamma_add_one_le_batir`), and the lower bound holds for `x ≥ 0` (`Real.batir_le_Gamma`, `batir_le_Gamma_add_one`). Lemma 2 and Proposition 1 remain valid for all `α ≥ -1/2` and are proved directly in `JacobiEstimates.lean`.

### 3. Proposition 2: Missing `2m ≤ max(d, N)` Condition in Second Branch (Eq. (20), `Paper1_Jebalia_Karoui_2022.tex:526`, `arXiv:2208.02891v1`)

- **Source statement (Eq. (20), line 526)**: States that if `(1/2) min(d, N) ≤ m < min(d, N)`, then
  `$M_{N,m,d} \le 2^{\min(d, N)} \left(1 + \frac{m}{\max(d, N) - m}\right)^{\max(d, N) - m} \left(\frac{\max(d, N)}{m}\right)^m$`.
- **Discrepancy**: The proof applies the binary-entropy binomial-sum bound `∑_{k=0}^m C(n, k) ≤ n^n / (m^m (n - m)^{n - m})` with `n = max(d, N)`, which requires `m ≤ n / 2` (`2m ≤ max(d, N)`). When `min(d, N) / 2 ≤ m < min(d, N)` and `2m > max(d, N)`, the stated inequality fails; for `d = N = 7, m = 6`, `M_{7,6,7} = 3431` exceeds `2^7 · 7 · (7/6)^6 ≈ 2259.38`.
- **Lean counterexample**: `Papers.arxiv_2208_02891.erratum_prop2_branch2` ([`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean)).
- **Sharp repair**: Add the hypothesis `2 * m ≤ max d N` (`MDim_le_of_le_half_max` in `AnovaSpace.lean`).

### 4. Definition 1: Missing Square Root in Weighted Sobolev Norm (Section 6, `Paper1_Jebalia_Karoui_2022.tex:1087-1089`, `arXiv:2208.02891v1`)

- **Source statement (line 1088)**: Writes `$\|f\|_{H^s(I^d)} := \sum_{\mathbf{p} \in \mathbb{Z}^d} (w^{(s)}(\mathbf{p}))^2 |a_{\mathbf{p}}(f)|^2$` without a square root, while subsequent linear estimates (`Lemma 5`, `Theorem 3`) use the homogeneous `L²`-Sobolev norm.
- **Discrepancy**: For `d = 1, s = 1`, and constant `f ≡ 2`, the squared series evaluates to `4 ≠ 2 = √4`.
- **Lean counterexample**: `Papers.arxiv_2208_02891.erratum_def1_missing_sqrt` ([`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean)).
- **Sharp repair**: `sobolevNorm d s f := Real.sqrt (sobolevNormSq d s f)` (`Defs.lean`).

### 5. Lemma 5 and Theorem 3: Exponential-vs-Polynomial Threshold Inequality (Section 6, `Paper1_Jebalia_Karoui_2022.tex:1098-1101, 1292-1295`, `arXiv:2208.02891v1`)

- **Source statement (lines 1098–1101, 1292–1295)**: Assumes `$\frac{(N+1)/m}{\ln((N+1)/m)} \ge -\ln(\xi)(1 + s + d/2)$` (with `m = |u|` in `Lemma 5`, and omitting `N + 1 > e m` in `Lemma 5`) to ensure `‖k‖_∞^{(d+1)/2} ξ^{‖k‖_∞} ≤ ‖k‖_∞^{-(s + d/2)}`.
- **Discrepancies**:
  1. Without `N + 1 ≥ e m` (and because `x / ln x` is decreasing on `(1, e]`), the condition `((N+1)/m) / ln((N+1)/m) ≥ (-ln ξ)(1 + s + d/2)` can hold when `(N+1)/m < e`: for `ξ = 4/9, s = 1, N = m = d = 2`, `(3/2)/ln(3/2) ≥ -3 ln(4/9)` holds while `3/2 < e`.
  2. Comparing `‖k‖_∞^{(d+1)/2} ξ^{‖k‖_∞}` against `‖k‖_∞^{-(s + d/2)}` requires balancing exponent `s + d + 1/2` (not `1 + s + d/2`) and dividing by `-ln ξ` (not multiplying by `-ln ξ`).
- **Lean counterexample**: `Papers.arxiv_2208_02891.erratum_threshold_typo` ([`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean)).
- **Sharp repair**: `rpow_mul_rpow_le_rpow_of_div_log_ge` (`JacobiSobolevDecay.lean`) proves the sharp threshold under `e ≤ x ≤ y` and `(b + c) / (-log ξ) ≤ x / log x`, and `Lemma 5` (`norm_jacobiCoeff_torusAnovaTermFun_le`) is proved unconditionally for all `α ≥ -1/2, k ≠ 0` without any `(N, m, ξ)` threshold restriction via Bessel–Sobolev decay (`BesselSobolev1D.lean`, `JacobiSobolevDecay.lean`).

### 6. Section 6 Proofs: Sub-Order ANOVA Orthogonality and `\Pi_{N,m}(T_m f) = \Pi_{N,m}(f)` (`Paper1_Jebalia_Karoui_2022.tex:1126-1127, 1319, 1336-1340`, `arXiv:2208.02891v1`)

- **Source claim (lines 1126–1127, 1319, 1336–1340)**: Asserts `C_{k,v}(f_u) = 0` whenever `v ≠ u`, and consequently `\Pi_{N,m}(T_m f) = \Pi_{N,m}(f)`.
- **Discrepancy**: `⟨f_u, Φ_{k,v}^{(α)}⟩_α = 0` holds when `v ⊈ u` (because integrating against `P_{k_i}^{(α)}` for `i ∈ v \ u` vanishes when `f_u` is independent of `x_i`), but fails in general when `v ⊊ u` (since `f_u` is periodic-mean-zero rather than `w_α`-mean-zero). For `N = m = 1, d = 2, α = -1/2` and `f(x) = exp(2π i (x_0 + x_1))`, `T_1 f = 0` gives `\Pi_{1,1}(T_1 f) = 0`, whereas `\Pi_{1,1}(f)(0) = π (h_0^{(-1/2)})^{-1} J_0(2π)^2 ≠ 0`.
- **Lean counterexample**: `Papers.arxiv_2208_02891.erratum_proj_trunc_ne` ([`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean)).
- **Resolution**: `Theorem 3` remains valid: `QualityL2.lean` controls `\Pi_{N,m}(f - T_m f)` via orthogonal `L²(I^d, w_α)` contraction (`weightedL2NormComplex_jacobiProj_le`), and `QualityLInf.lean` bridges `f - T_m f` through the `L^∞`-bounded Möbius ANOVA projection (`MoebiusProjection.lean`).

### 7. Section 6 Proofs: Unbounded `‖w_α‖_∞` on `[-1/2, 0)` (`Paper1_Jebalia_Karoui_2022.tex:1230`, `arXiv:2208.02891v1`)

- **Source claim (line 1230)**: Estimates `‖Φ_{u,k}^{(α)} w^{(α)}‖_2^2 ≤ ‖Φ_{u,k}^{(α)}‖_α^2 ‖w^{(α)}‖_∞^2` for general `α ≥ -1/2`.
- **Discrepancy**: For `-1/2 ≤ α < 0`, `w_α(x) = (1 - x^2)^α` is unbounded as `x → ±1`.
- **Lean counterexamples**: `Papers.arxiv_2208_02891.erratum_wAlpha_unbounded_on_Ioo`, `Papers.arxiv_2208_02891.erratum_wAlpha_unbounded` ([`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean)).
- **Resolution**: `WeightedSobolev.lean` (`weightedL2NormComplex_sub_torusAnovaTruncFun_le`) bounds the weighted `L²(I^d, w_α)` norm via `(1 - x^2)^α ≤ (1 - x^2)^{-1/2}` and the trigonometric substitution `x = cos θ`, while `BesselSobolev1D.lean` and `JacobiSobolevDecay.lean` establish `Lemma 5` directly for all `α ≥ -1/2`.

### 8. Section 6 Proof: Claimed Bound `|d_{p_j, k_j}| ≤ 1` (`Paper1_Jebalia_Karoui_2022.tex:1179`, `arXiv:2208.02891v1`)

- **Source claim (line 1179)**: States `|d_{p_j, k_j}| ≤ 1` for all `k_j ∈ ℕ, p_j ∈ ℤ` from Cauchy–Schwarz.
- **Discrepancy**: Since `‖1‖_{L²(I, w_α)} = √(h_0^{(α)})`, Cauchy–Schwarz yields `|d_{p,k}| ≤ √(h_0^{(α)})` (`≤ √(2π)`), not `1`. For `α = -1/2, k = 0, p = 0`, `d_{0,0} = √π > 1`.
- **Lean counterexample**: `Papers.arxiv_2208_02891.erratum_d_00_gt_one` ([`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean)).
- **Resolution**: `norm_jacobiFourier1D_le` (`BesselSobolev1D.lean`) uses the sharp `√(h_0^{(α)})` bound.

### 9. Section 6 Proof: Intermediate `L^∞` ANOVA Truncation Bound (`Paper1_Jebalia_Karoui_2022.tex:1387`, `arXiv:2208.02891v1`)

- **Source claim (line 1387)**: Cites `$\|f - T_m f\|_{\infty} \le 2^{-(s + d/2)(m + 1)} \|f\|_{\mathcal{A}^s(I^d)}$`.
- **Discrepancy**: For `d = 2, m = 1, s = 1` and `f(x) = exp(2π i (x_0 + x_1))`, `‖f - T_1 f‖_∞ = 1`, whereas `2^{-(1+1)(1+1)} ‖f‖_{\mathcal{A}^1} = 2^{-4} · 4 = 1/4 < 1`. (With norm `‖f‖_{\mathcal{A}^s}`, the Potts bound gives `2^{-s(m+1)} ‖f‖_{\mathcal{A}^s}`; for `m ≤ d`, `2^{-(s+d/2)(m+1)}` holds up to the dimension factor `2^{d(d+1)/2}`.)
- **Lean counterexample**: `Papers.arxiv_2208_02891.erratum_linfty_trunc_intermediate` ([`ErrataWitnesses.lean`](Papers/arxiv_2208_02891/ErrataWitnesses.lean)).
- **Resolution**: `WeightedSobolev.lean` proves both `norm_sub_torusAnovaTruncFun_le` and `norm_sub_torusAnovaTruncFun_le_of_le` (`2^{d(d+1)/2}` factor), preserving the `≲_{α, d, s}` uniform estimate of `Theorem 3` (`QualityLInf.lean`).

### 10. Theorem 3 (`L^∞` Estimate): Explicit `MemWeightedWiener d s f` and `Continuous f` Hypotheses (`Paper1_Jebalia_Karoui_2022.tex:1288-1312`, `arXiv:2208.02891v1`)

- **Source statement (lines 1288–1312)**: States the uniform `L^∞(I^d)` approximation bound for `f ∈ H^{s + d/2}(I^d)`, while the proof (line 1387) invokes the weighted Wiener algebra norm `‖f‖_{\mathcal{A}^s(I^d)}`.
- **Adjustment**: For `d = 1`, `H^{s + 1/2}(I)` does not embed into `\mathcal{A}^s(I)` (since `∑_{p ∈ ℤ} (1 + |p|)^{-1}` diverges), so membership in `\mathcal{A}^s(I^d)` is not implied by `f ∈ H^{s + d/2}(I^d)` for all `d ≥ 1`. In addition, pointwise evaluation of `f` on `[-1, 1]^d` requires a continuous representative.
- **Lean formalization**: `Papers.arxiv_2208_02891.norm_sub_jacobiProj_le` and `Papers.arxiv_2208_02891.abs_sub_jacobiProjReal_le` ([`QualityLInf.lean`](Papers/arxiv_2208_02891/QualityLInf.lean)) explicitly add `MemWeightedWiener d s f` and `Continuous f`, while the weighted `L²` bound in [`QualityL2.lean`](Papers/arxiv_2208_02891/QualityL2.lean) requires only `MemWeightedSobolev d (s + d / 2) f`.
