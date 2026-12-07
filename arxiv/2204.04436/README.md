# Error Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Felix Bartel, *Error Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v3`, 2024-08-27).

## Source & Attribution

- **Title**: *Error Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation*
- **Author(s)**: Felix Bartel
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.04436 (`arXiv:2204.04436v3`); arXiv math.NA (2022, updated 2024-08-27)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration across all 24 submodules and the root umbrella [`Papers/arxiv_2204_04436.lean`](Papers/arxiv_2204_04436/) is proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or conjecture axioms.
- All compiled definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2204.04436v3` (Sections 1–4 and Appendix A) are formalized faithfully, using sharp repaired statements where 14 minor literal statement discrepancies appear in the preprint (each independently disproved and documented under `## Formalization Notes` below).
- The figure files in `gnuplot/{example_1d,experiment_1d,experiment_nd}.pdf` display empirical numerical simulation curves rather than mathematical theorem statements, and `gnuplot/coscosh.pdf` displays the theoretical curves `cos(t)` and `1 / cosh(t)` illustrating root bracketing for Lemma 3 (Appendix A); the theoretical `d = 3` hyperbolic cross cardinalities (`254`) from `gnuplot/hc.pdf` (Section 4.4) and all theoretical bounds in Subsections 4.1–4.5 and Appendix A are proved formally.

## Formalization Notes

All items below record minor literal statement discrepancies observed in Felix Bartel, *Error Guarantees for Least Squares Approximation with Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v3`). Every item is accompanied by a public, standard-Lean-axiom counterexample theorem in `namespace Papers.arxiv_2204_04436` satisfying all standing and local hypotheses of the source claim, together with a sharply repaired formalization and all downstream applications proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Unweighted `L_∞` discretization errors in Theorems 1, 2, and 5** (Section 1 and Section 3)
   - **Discrepancy**: In the printed inequalities, the `L_∞` discretization terms (`e(f, V_m, L_2)_{L_∞}` in Theorems 1 and 5, and `e(f, V_m, L_∞)_{L_∞}` in Theorem 2, where Theorem 2 also prints unweighted `√(t / n) e(f, V_m, L_∞)_{L_2}` instead of `‖f - P(f, V_m, L_∞)‖_{L_2} + √(t / n) e_{∞,ϱ}` and omits `2 e(f, V_m, L_∞)_{L_2}²` in the proof) appear without the `√β` (= `1 / √ϱ` in the Lean density convention `dϱ_S = ϱ dϱ_T`) sampling weight, allowing a target function concentrated where `ϱ = 1 / β` is small to violate all three error bounds on a two-point space `Bool`.
   - **Counterexamples**:
     - `Papers.arxiv_2204_04436.erratum_line156_theorem11_L2w` ([`ErrataBoolTheorems.lean`](Papers/arxiv_2204_04436/ErrataBoolTheorems.lean))
     - `Papers.arxiv_2204_04436.erratum_line465_theorem32_L2wo` ([`ErrataBoolTheorems.lean`](Papers/arxiv_2204_04436/ErrataBoolTheorems.lean))
     - `Papers.arxiv_2204_04436.erratum_lines608_619_theorem34_Linfw` ([`ErrataBoolTheorems.lean`](Papers/arxiv_2204_04436/ErrataBoolTheorems.lean))
   - **Sharp repair**: Weight the pointwise residual by `1 / √ϱ` (= `√β`) via `(eInfW : ℝ)` (`heInfW_ae : ∀ᵐ x ∂μ, ‖f x - evalSpan η c x‖ / Real.sqrt (ϱ x) ≤ eInfW`) and `Real.sqrt invSup * bestL2LInfError` / `Real.sqrt invSup * bestLInfError`, and use `√((10 / 3) N(V_m))` (`< √(5 N(V_m))`) in Theorem 2, proved in `weightedLS_L2_error_noiseless`, `weightedLS_L2_error_noiseless_of_memLp_top`, `weightedLS_L2_error_noisy`, `weightedLS_L2_error_noisy_of_memLp_top`, `weightedLS_LInf_error_noisy`, and `weightedLS_LInf_error_noisy_of_isBestLInfApprox` ([`WeightedLeastSquares.lean`](Papers/arxiv_2204_04436/WeightedLeastSquares.lean), [`WeightedLeastSquaresNoise.lean`](Papers/arxiv_2204_04436/WeightedLeastSquaresNoise.lean)).

2. **Section 1 uniform BOS oversampling formula missing exponent `2` on `B`** (Section 1, item (ii))
   - **Discrepancy**: Section 1, item (ii) prints `10 ϱ_T(D) B m (log m + t)` with linear `B` instead of `B²` (where `B = max_{k,x} |η_k(x)|`), which fails when `B > 1` or under arbitrary scaling of `ϱ_T(D)`.
   - **Counterexample**: `Papers.arxiv_2204_04436.erratum_line205_bos_oversampling_missing_sq` ([`ErrataCounterexamples.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples.lean)).
   - **Sharp repair**: `uniform_bos_oversampling_bound` (`10 * μ.real Set.univ * B ^ 2 * m * (Real.log m + t)` in [`WeightedLeastSquaresDefs.lean`](Papers/arxiv_2204_04436/WeightedLeastSquaresDefs.lean)) and `10 * R * (log m + t) ≤ n` in `weightedLS_L2_error_noisy` and `mixedH2_weightedLS_L2_error_noisy` ([`WeightedLeastSquaresNoise.lean`](Papers/arxiv_2204_04436/WeightedLeastSquaresNoise.lean), [`MixedSobolevExperiment.lean`](Papers/arxiv_2204_04436/MixedSobolevExperiment.lean)).

3. **Section 1 and Remark 2 (Section 4.2) Chebyshev sampling density normalization constants**
   - **Discrepancy**: Section 1 prints `β(x) = (π / 4) (1 - (2x - 1)²)^{-1/2}` (i.e., `1 / β(x) = (4 / π) √(1 - (2x - 1)²)`) for Chebyshev error measure `dϱ_T = (1 - (2x - 1)²)^{-1/2} dx` (whereas normalizing on `(0, 1)` gives `√(1 - (2x - 1)²)` relative to `shiftedChebyshevMeasure` and `2 / π` relative to the normalized Chebyshev probability measure), and Remark 2 (Section 4.2) prints `β(x) = π (1 - (2x - 1)²)^{1/2}` (i.e., sampling density `(1 / π) (1 - (2x - 1)²)^{-1/2}` on `(0, 1)`), which integrates to `1 / 2 ≠ 1` (probability normalization on `(0, 1)` requires `2 / π`).
   - **Counterexamples**:
     - `Papers.arxiv_2204_04436.erratum_line224_cheb_density_factor` ([`ErrataCounterexamples.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples.lean))
     - `Papers.arxiv_2204_04436.erratum_line851_cheb_prob_density` ([`ErrataCounterexamples.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples.lean))
   - **Sharp repair**: `chebSamplingDensity` and `chebUniformDensity` ([`PolynomialUnitInterval.lean`](Papers/arxiv_2204_04436/PolynomialUnitInterval.lean)), `chebConstDensity` and `remark46_legendre_chebSampling` ([`MixedSobolevCube.lean`](Papers/arxiv_2204_04436/MixedSobolevCube.lean)).

4. **Theorem 4 (Section 2) operator norm `‖A D_σ‖_{2→2}` vs `‖A‖_{2→2}` and missing `σ_i ≤ 2B` hypothesis**
   - **Discrepancy**: Theorem 4 writes `256 B² ‖A D_σ‖_{2→2} t + 8 √3 B ‖A D_σ‖_F √t` rather than `‖A‖_{2→2}`, which fails when `0 < σ_i ≪ B` (even when `σ_i ≤ 2 B`), and both `256 B² ‖A D_σ‖_{2→2} t + 8 √3 B ‖A D_σ‖_F √t` and `256 B² ‖A‖_{2→2} t + 8 √3 B ‖A D_σ‖_F √t` fail when `σ_i > 2 B`.
   - **Counterexamples**:
     - `Papers.arxiv_2204_04436.erratum_line284_theorem22_ADsigma` ([`ErrataCounterexamples.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples.lean))
     - `Papers.arxiv_2204_04436.erratum_line284_theorem22_sigma_gt_two_B` ([`ErrataCounterexamples.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples.lean))
   - **Sharp repair**: `hasTwoSidedSubGammaMGF_hanson_wright_bernstein`, `hanson_wright_bernstein_moment`, `hanson_wright_bernstein_moment_hermitian` (with `‖A‖` and explicit `∀ i, σ i ≤ 2 * B`), and `hanson_wright_norm_sq_complex` (unconditional Corollary 1 via internal `min |σ| B` clamping) ([`HansonWrightBernstein.lean`](Papers/arxiv_2204_04436/HansonWrightBernstein.lean)).

5. **Matrix SVD adjoint factor in Equation (3.2)** (Section 3)
   - **Discrepancy**: Equation (3.2) prints `V (Σᴴ Σ)⁻¹ Σ Uᴴ` instead of `V (Σᴴ Σ)⁻¹ Σᴴ Uᴴ` (`Σ` vs `Σᴴ`), which is ill-typed for rectangular `n ≠ m` and fails on nonsymmetric square `2 × 2` matrices.
   - **Counterexamples**:
     - `Papers.arxiv_2204_04436.erratum_line400_svd_nonsquare_shape` ([`ErrataCounterexamples.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples.lean))
     - `Papers.arxiv_2204_04436.erratum_line400_svd_two_by_two` ([`ErrataCounterexamples.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples.lean))
   - **Sharp repair**: `weightedLSHat_normal_eq`, `weightedLSSolve_svd_identity`, and `sq_l2_opNorm_inv_gram_mul_sqrt` ([`WeightedLeastSquaresDefs.lean`](Papers/arxiv_2204_04436/WeightedLeastSquaresDefs.lean)).

6. **`L_∞`-to-`L_2` Christoffel projection inequality outside `V_m`** (Section 3, Equation (3.6), and Section 4.5)
   - **Discrepancy**: While Equation (3.6) establishes `‖g‖_{L_∞} ≤ √(N(V_m)) ‖g‖_{L_2}` for `g ∈ V_m`, applying the same bound to general projection residuals `e(f, V_m, L₂)_{L_∞} ≤ √(N(V_m)) e(f, V_m, L₂)_{L_2}` (as used in the 5D experiment discussion in Section 4.5) fails whenever `f ∉ V_m` can spike on a set of small `μ`-measure (witnessed explicitly on a two-point `Bool` probability space).
   - **Counterexample**: `Papers.arxiv_2204_04436.erratum_line559_remark33_L2LInf` ([`ErrataCounterexamples2.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples2.lean)).
   - **Sharp repair**: Sharp `L_∞`-`L_2` Christoffel inequality holds for elements `g ∈ V_m` (`eLpNorm_evalSpan_top_le` in [`WeightedLeastSquaresDefs.lean`](Papers/arxiv_2204_04436/WeightedLeastSquaresDefs.lean), `remark33_in_subspace` in [`MixedSobolevCube.lean`](Papers/arxiv_2204_04436/MixedSobolevCube.lean)), and the general error guarantees keep the explicit `bestL2LInfError` / `eInfW` term (`weightedLS_L2_error_noisy` in [`WeightedLeastSquaresNoise.lean`](Papers/arxiv_2204_04436/WeightedLeastSquaresNoise.lean), `experiment_d5_b2CutTensor_noisy_L2_bound` in [`MixedSobolevExperiment.lean`](Papers/arxiv_2204_04436/MixedSobolevExperiment.lean)).

7. **Remark 1 (Section 4.2) Besov difference order and step-function regularity**
   - **Discrepancy**: Remark 1 writes `sup_{h ≠ 0} ‖Δ_h² f^{(s-1)}‖_{L_1} / |h| < ∞` (which admits `s = 1` functions whose distributional second difference fails to place `f'` in `L_1`), and infers `f^{(s)} ∈ L_1` / `f ∈ B^{s+1}_{1,∞}` from `Δ_h² f ∈ BV` for `f ∈ X^s`, which fails at `s = 0` (`step ∈ X⁰ \ X¹` satisfies `Δ_h² step ∈ BV` and `‖Δ_h² step‖_{L_1} ≤ 2 |h|` while failing continuity and `X¹`).
   - **Counterexample**: `Papers.arxiv_2204_04436.erratum_lines793_798_besov_diff` ([`ErrataCounterexamples2.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples2.lean)).
   - **Sharp repair**: Corrected `MemXSDeriv` / `MemXS` embedding into Besov and fractional Sobolev spaces ([`BoundedVariationSmoothness.lean`](Papers/arxiv_2204_04436/BoundedVariationSmoothness.lean), [`SplineAndBesovUnitInterval.lean`](Papers/arxiv_2204_04436/SplineAndBesovUnitInterval.lean)).

8. **Omitted absolute value `|·|` in `H^s` Fourier decay characterization** (Remark 1 in Section 4.2, and Section 4.3)
   - **Discrepancy**: Remark 1 and Section 4.3 write `⟨f, η_k⟩ ≤ C k^{-s}` without `|·|` (allowing arbitrarily slow negative decay `-(k + 1)^{-1}`).
   - **Counterexample**: `Papers.arxiv_2204_04436.erratum_line809_line878_missing_abs` ([`ErrataCounterexamples3.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples3.lean)).
   - **Sharp repair**: Absolute-value decay `|⟪η_k, f⟫| ≤ C (k + 1)^{-s}` in `MemFracSobolevH1` / `MemFracSobolevH2` ([`SplineAndBesovUnitInterval.lean`](Papers/arxiv_2204_04436/SplineAndBesovUnitInterval.lean)) and `sobolev_spectral_truncation_bound` ([`SobolevUnitInterval.lean`](Papers/arxiv_2204_04436/SobolevUnitInterval.lean)).

9. **Legendre projection `L₂` bound in Equation (4.2) missing square on `V`** (Section 4.2)
   - **Discrepancy**: Equation (4.2) prints linear `2 V / (π (s + 1/2) (m - s)^{2s + 1})` for the squared `L₂` error `‖f - P_m f‖_{L₂}^2`, whereas homogeneous scaling of `f` requires `V²`.
   - **Counterexample**: `Papers.arxiv_2204_04436.erratum_line822_legendre_missing_sq` ([`ErrataCounterexamples3.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples3.lean)).
   - **Sharp repair**: Quadratic-in-`V` bounds `integral_sub_legendreProj_sq_le_of_memXSDeriv` and `integral_sub_legendreProjComplex_sq_le_of_memXSDeriv` ([`PolynomialProjectionRates.lean`](Papers/arxiv_2204_04436/PolynomialProjectionRates.lean)).

10. **Regularity class of `B₂^cut`: `X² \ X³` rather than `X³`** (Section 4.3)
    - **Discrepancy**: Section 4.3 asserts `B₂^cut ∈ X³([0, 1])`; its second derivative has a jump from `-2` to `1` at `x = 1 / 2` (so `B₂^cut` belongs to `X²` and `H²(0, 1)`, not `X³`).
    - **Counterexample**: `Papers.arxiv_2204_04436.erratum_line877_b2Cut_not_XS3` ([`ErrataCounterexamples3.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples3.lean)).
    - **Sharp repair**: `b2Cut_memXS_two`, `b2Cut_mem_sobolevH2`, and `b2Cut_etaH2_coeff_decay` ([`SplineAndBesovUnitInterval.lean`](Papers/arxiv_2204_04436/SplineAndBesovUnitInterval.lean)).

11. **Hyperbolic cross truncation bound missing square on `e(f, V_m, L_2)`** (Section 4.4)
    - **Discrepancy**: Section 4.4 writes `e(f, V_m, L_2)_{L_2} ≤ R ‖f‖_{H^s_{mix}}²` without squaring the left-hand side.
    - **Counterexample**: `Papers.arxiv_2204_04436.erratum_line987_hc_missing_sq` ([`ErrataCounterexamples3.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples3.lean)).
    - **Sharp repair**: `h1Mix_hyperbolicCross_bestApprox_bound` and `h2Mix_hyperbolicCross_bestApprox_bound` bounding `bestApproxError² ≤ R ‖f‖²` ([`MixedSobolevHyperbolicCross.lean`](Papers/arxiv_2204_04436/MixedSobolevHyperbolicCross.lean)).

12. **5D tensorized `B₂^cut` oscillation value (`7775 / 32768` vs `5 / 8`)** (Section 4.5)
    - **Discrepancy**: Section 4.5 lists the 1D oscillation `5 / 8` for the 5D tensor product `f(x) = ∏_{j=1}^5 B₂^cut(x_j)` on `[0, 1]⁵`, whereas `max f - min f = (3/4)⁵ - (1/8)⁵ = 7775 / 32768`.
    - **Counterexample**: `Papers.arxiv_2204_04436.erratum_line1025_d5_oscillation` ([`ErrataCounterexamples3.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples3.lean)).
    - **Sharp repair**: `b2CutTensor_bounds_on_cube` and `b2CutTensor_five_oscillation` ([`MixedSobolevExperiment.lean`](Papers/arxiv_2204_04436/MixedSobolevExperiment.lean)).

13. **5D `H²_mix` Christoffel ratio (`6⁵` vs `6`) and oversampling condition at `m = 12250`** (Section 4.5)
    - **Discrepancy**: Section 4.5 writes `N(V_m) / m ≤ 6` (ignoring the dimension exponent `d = 5` in `(√6)^d`), and states `m ≤ 12250` satisfies the Theorem 1 oversampling condition at `n = 10⁶, t = 6`, whereas even `10 · 6 · 12250 · (log 12250 + 6) > 10⁶` and `10 · 6⁵ · m · (log m + 6) > 10⁶` for all `m ≥ 2`.
    - **Counterexample**: `Papers.arxiv_2204_04436.erratum_line1032_d5_oversampling_12250` ([`ErrataCounterexamples3.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples3.lean)).
    - **Sharp repair**: Dimension-aware bound `christoffel_etaH2MixUnit_le` (`≤ 6^d · m`) and `experiment_d5_b2CutTensor_noisy_L2_bound` + `experiment_d5_nonvacuous` ([`MixedSobolevExperiment.lean`](Papers/arxiv_2204_04436/MixedSobolevExperiment.lean)).

14. **Appendix A, Lemma 3 root index threshold and `k = 2` bound on `t_k`**
    - **Discrepancy**: Lemma 3 states `k ≥ (1 / π) log(π / ε)` and `|t̃_k - t_k| ≤ π exp(-2π)` for all `k ≥ 2` where `t̃_k = (2k - 1)π / 2 = (k - 1/2)π` (`t̃_2 = 3π/2`), whereas the proof uses `(k - 1)π ≥ log(π / ε)` (requiring `k ≥ log(π / ε) / π + 1`) and `t_2 ∈ (3π/2, 2π)` satisfies `|t̃_2 - t_2| > π exp(-2π)` (with `π exp(-π)` at `k = 2` and `π exp(-2π)` for `k ≥ 3`).
    - **Counterexample**: `Papers.arxiv_2204_04436.erratum_lines1904_1905_coszeros` ([`ErrataCounterexamples3.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples3.lean)).
    - **Sharp repair**: Root approximation bounds `abs_tH2Approx_sub_tH2_le_exp`, `abs_tH2Approx_sub_tH2_le_of_ge`, `abs_tH2Approx_sub_tH2_le_two`, and `abs_tH2Approx_sub_tH2_le_three` ([`SobolevH2Appendix.lean`](Papers/arxiv_2204_04436/SobolevH2Appendix.lean)) and asymptotic eigenfunction bounds `abs_etaH2_sub_etaH2Approx_le` and `abs_etaH2_sub_etaH2Approx_le_machine_eps` ([`SobolevH2Approximation.lean`](Papers/arxiv_2204_04436/SobolevH2Approximation.lean)).

## Module Map

- [`Papers/arxiv_2204_04436.lean`](Papers/arxiv_2204_04436/) — root umbrella exporting all 24 paper modules.
- [`ConcentrationTools.lean`](Papers/arxiv_2204_04436/ConcentrationTools.lean) — operator/Frobenius norm inequalities, Theorem 3 (Bernstein), complex Bernstein MGF, diagonal sub-gamma bounds, and Lemma 1 (Matrix Chernoff).
- [`HansonWrightBernstein.lean`](Papers/arxiv_2204_04436/HansonWrightBernstein.lean) — Theorem 4 and Corollary 1 complex Hanson–Wright–Bernstein tail bounds.
- [`WeightedLeastSquaresDefs.lean`](Papers/arxiv_2204_04436/WeightedLeastSquaresDefs.lean) — Christoffel function/supremum, best `L₂` and weighted `L_∞` errors, weighted least squares operator `S_m`, normal equations, SVD operator norm (Equation (3.2)), and `L_∞` Christoffel bound on `V_m` (Equation (3.6)).
- [`WeightedLeastSquares.lean`](Papers/arxiv_2204_04436/WeightedLeastSquares.lean) — Lemma 2, spectral stability tails, and Theorem 5 (noiseless `L₂` error bound).
- [`WeightedLeastSquaresNoise.lean`](Papers/arxiv_2204_04436/WeightedLeastSquaresNoise.lean) — noise concentration bounds, Theorem 1 (noisy `L₂` error bound), and Theorem 2 (noisy `L_∞` error bound).
- [`SobolevUnitInterval.lean`](Papers/arxiv_2204_04436/SobolevUnitInterval.lean) — `H¹(0, 1)` weak-derivative Hilbert space, Gram operator, Theorem 6 (`H¹` singular values and cosine basis), and spectral truncation bounds.
- [`SobolevH2Space.lean`](Papers/arxiv_2204_04436/SobolevH2Space.lean) — weak second-derivative Hilbert space `H²(0, 1)`, Gram operator, and `H²` continuous embeddings.
- [`SobolevH2Appendix.lean`](Papers/arxiv_2204_04436/SobolevH2Appendix.lean) — roots `t_k` of `cosh(t) cos(t) = 1`, Appendix A Lemmas 3–7, `L₂`-orthonormality, and `L_∞` bounds (`1, √3, √6`) for `η_k`.
- [`SobolevH2Approximation.lean`](Papers/arxiv_2204_04436/SobolevH2Approximation.lean) — asymptotic exponential-cosine approximation `etaH2Approx` and Theorem 8 (general `ε > 0` and machine precision `k ≥ 27`).
- [`SobolevH2Basis.lean`](Papers/arxiv_2204_04436/SobolevH2Basis.lean) — complete eigenpair classification for `sobolevH2GramOp`, `HilbertBasis` constructions, and Theorem 7 (`H²` singular values and eigenbasis).
- [`BoundedVariationSmoothness.lean`](Papers/arxiv_2204_04436/BoundedVariationSmoothness.lean) — spaces `X^s([0, 1])` of `s`-times differentiable functions with `f^{(s)} ∈ BV([0, 1])` and `X¹ ↪ H¹(0, 1)`.
- [`PolynomialUnitInterval.lean`](Papers/arxiv_2204_04436/PolynomialUnitInterval.lean) — shifted Legendre and Chebyshev orthonormal systems, Christoffel bounds, Remark 2 (Rauhut–Ward), and Chebyshev sampling densities.
- [`PolynomialProjectionRates.lean`](Papers/arxiv_2204_04436/PolynomialProjectionRates.lean) — Chebyshev coefficient decay and repaired quadratic-in-`V` Legendre projection bounds (Equation (4.2)).
- [`SplineAndBesovUnitInterval.lean`](Papers/arxiv_2204_04436/SplineAndBesovUnitInterval.lean) — Besov/Sobolev embeddings (Remark 1), quadratic B-spline cutout `B₂^cut`, `B₂^cut ∈ X² \ X³`, coefficient decay, and Parseval identities.
- [`MixedSobolevCube.lean`](Papers/arxiv_2204_04436/MixedSobolevCube.lean) — subspace `L_∞`-`L_2` Christoffel bound (Equation (3.6)), Remark 2 (Chebyshev sampling for Legendre polynomials), open unit cube `(0, 1)^d`, and weak mixed Sobolev spaces `H¹_mix` and `H²_mix`.
- [`MixedSobolevBasis.lean`](Papers/arxiv_2204_04436/MixedSobolevBasis.lean) — tensorized singular values `σH1MixSq`/`σH2MixSq`, `L₂((0, 1)^d)` Hilbert bases, coordinate splits, and slice adjoints.
- [`MixedSobolevBasis2.lean`](Papers/arxiv_2204_04436/MixedSobolevBasis2.lean) — mixed Sobolev Hilbert bases and complete Gram operator eigenpair classifications on `H¹_mix((0, 1)^d)` and `H²_mix((0, 1)^d)`.
- [`MixedSobolevHyperbolicCross.lean`](Papers/arxiv_2204_04436/MixedSobolevHyperbolicCross.lean) — hyperbolic crosses `I_R(H¹_mix)` and `I_R(H²_mix)`, repaired best-approximation rates, and exact `d = 3` cardinalities (`254`, Section 4.4).
- [`MixedSobolevExperiment.lean`](Papers/arxiv_2204_04436/MixedSobolevExperiment.lean) — tensor embedding into `H²_mix`, `b2CutTensor`, uniform BOS `L₂` specialization, and 5D numerical experiment (Section 4.5) with non-vacuity witness.
- [`ErrataBoolCounterexample.lean`](Papers/arxiv_2204_04436/ErrataBoolCounterexample.lean) & [`ErrataBoolTheorems.lean`](Papers/arxiv_2204_04436/ErrataBoolTheorems.lean) — two-point `Bool` counterexample refuting literal unweighted `L_∞` formulations of Theorems 1, 2, and 5.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples.lean), [`ErrataCounterexamples2.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples2.lean), & [`ErrataCounterexamples3.lean`](Papers/arxiv_2204_04436/ErrataCounterexamples3.lean) — standard-Lean-axiom counterexamples for the remaining preprint statement discrepancies listed under `## Formalization Notes`.
