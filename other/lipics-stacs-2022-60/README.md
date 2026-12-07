# Analyzing XOR-Forrelation Through Stochastic Calculus (`lipics-stacs-2022-60`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.STACS.2022.60`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Xinyu Wu's STACS 2022 paper *Analyzing XOR-Forrelation Through Stochastic Calculus*.

## Source & Attribution

- **Title**: *Analyzing XOR-Forrelation Through Stochastic Calculus*
- **Author(s)**: Xinyu Wu
- **Copyright**: Copyright © Xinyu Wu (retained under CC BY 4.0).
- **Source**: `lipics-stacs-2022-60`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2022.60; LIPIcs STACS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

The formalization is organized into five focused submodules re-exported by the umbrella module [`Papers/lipics_stacs_2022_60.lean`](Papers/lipics_stacs_2022_60/):

1. **[`Multilinear.lean`](Papers/lipics_stacs_2022_60/Multilinear.lean)** — Multilinear extensions of real-valued Boolean functions (`multilinearEval`), iterated partial derivatives (`multilinearPartialDeriv`), exact Fréchet derivatives and Hessians on `EuclideanSpace ℝ ι`, Fourier expansions of partial-assignment restrictions (`fourierCoeff_restrictFun`), the random-restriction derivative identity on `[-r, r]^ι` (`multilinearPartialDeriv_eq_expect_randomRestriction`) and its `r = 1/2` specialization (`lemma2_randomRestriction`), level-`m` Fourier `L₁` bounds (`sum_abs_multilinearPartialDeriv_le_of_levelL1`), and randomized rounding expectation invariance (`expect_roundingPMF_eq_multilinearEval`).
2. **[`Dynkin.lean`](Papers/lipics_stacs_2022_60/Dynkin.lean)** — Filtered multivariate Brownian motion with arbitrary PSD covariance (`IsFilteredBrownian`, with non-vacuity witness `isFilteredBrownian_zero`), linear image closure (`IsFilteredBrownian.map_matrix`), second-order Taylor remainder bounds, Dynkin's formula (`martingale_dynkin_of_hasCompactSupport`, `dynkin_formula_of_hasCompactSupport`, `dynkin_formula_of_bounded_stopped`, `dynkin_formula_multilinear_of_bounded_stopped`), and a compiling integrability counterexample (`not_integrable_exp_pow_four_gaussianReal`).
3. **[`ProductBound.lean`](Papers/lipics_stacs_2022_60/ProductBound.lean)** — Even/odd block mixtures (`evenSubsets`, `oddSubsets`, `expectBlock`, `expectEven`, `expectOdd`, `expectAlt`), Equation (1) (`expectEven_sub_expectOdd_eq_two_mul_expectAlt`), the iterated time-integral expansion of Equation (2) (`iteratedTimeIntegral`, `blockHessianSum`, `expectAlt_eq_iteratedTimeIntegral`) with prefactor verification (`eq2_prefactor_witness`), Lemma 3's iterated time-integral triangle inequality (`abs_iteratedTimeIntegral_le`), and Theorem 4 (`theorem4_general_box`, `theorem4_half_box`, `theorem4_literal_bound_of_small_box`).
4. **[`Forrelation.lean`](Papers/lipics_stacs_2022_60/Forrelation.lean)** — Sylvester–Hadamard matrices (`sylvesterHadamard`, symmetry, orthogonality, entry magnitude `1 / √(2^m)`), the coupled Forrelation covariance `Σ = [[I, H], [Hᵀ, I]]` (`forrelationCov`, `forrelationCov_posSemidef`), coupled Brownian pairs (`forrelationPair`, `isFilteredBrownian_forrelationPair`), randomized rounding concentration (Proposition 5: `proposition5_rounding_concentration`; Equation (8): `equation8_uniform_tail`), exponential-martingale Doob running-maximum bounds (`prob_exists_le_abs_ge_of_brownian`), the Forrelation exit stopping time `τ = min(ε, inf {t | max_i max(|X_t i|, |(H X_t) i|) ≥ 1/2})` (`forrelationExitTime`, `isStoppingTime_forrelationExitTime`, `prob_forrelationExitTime_lt`), chi-squared tails via `TauCeti` (`hasLaw_sum_sq_brownian`, `equation7_chi_squared_tail`), Lemma 6 (`lemma6_forrelation_lower_tail`), and the Equation (6) parameter check (`eq6_at_corrected_eps`, `eq6_literal_eps_disproof`).
5. **[`XorForrelation.lean`](Papers/lipics_stacs_2022_60/XorForrelation.lean)** — The partial Forrelation problem `F` (`forrelationPartial`) and `k`-XOR Forrelation `F^(k)` (`kXorForrelation`), the rounded distributions `D̃_S`, `D̃_{even, k}`, `D̃_{odd, k}` (`roundedBlockExpect`, `roundedEvenExpect`, `roundedOddExpect`), Proposition 7 (`proposition7_fixed_S`, `proposition7_even`, `proposition7_odd`), and the end-to-end Theorem 4 distinguishability bound on the rounded distributions (`roundedBlockExpect_eq_expectBlock`, `roundedEvenExpect_sub_roundedOddExpect`, `theorem4_rounded_forrelation_distinguishability`, `theorem4_rounded_sylvesterHadamard`).

## Paper-to-Lean Theorem Map

| Paper Result | Lean Declaration (`Papers.lipics_stacs_2022_60.*`) |
| --- | --- |
| Theorem 1 (Dynkin's formula) | `martingale_dynkin_of_hasCompactSupport`, `dynkin_formula_of_hasCompactSupport`, `dynkin_formula_of_bounded_stopped`, `dynkin_formula_multilinear_of_bounded_stopped` |
| Lemma 2 (Random-restriction derivative) | `multilinearPartialDeriv_eq_expect_randomRestriction`, `lemma2_randomRestriction`, `sum_abs_multilinearPartialDeriv_le_of_levelL1` |
| Equation (1) | `expectEven_sub_expectOdd_eq_two_mul_expectAlt` |
| Equation (2) | `expectAlt_eq_iteratedTimeIntegral` |
| Lemma 3 | `abs_iteratedTimeIntegral_le` (combined with `sum_abs_multilinearPartialDeriv_le_of_levelL1`) |
| Theorem 4 (General / half-box / small-box) | `theorem4_general_box`, `theorem4_half_box`, `theorem4_literal_bound_of_small_box` |
| Theorem 4 (End-to-end rounded Forrelation) | `theorem4_rounded_forrelation_distinguishability`, `theorem4_rounded_sylvesterHadamard` |
| Proposition 5 | `proposition5_rounding_concentration` |
| Equation (6) | `prob_forrelationExitTime_lt`, `eq6_at_corrected_eps` |
| Equation (7) | `prob_norm_sq_div_lt_three_fourths`, `prob_norm_sq_div_gt_five_fourths`, `equation7_chi_squared_tail` |
| Lemma 6 | `lemma6_forrelation_lower_tail` |
| Equation (8) | `equation8_uniform_tail` |
| Proposition 7 | `proposition7_fixed_S`, `proposition7_even`, `proposition7_odd` |

## Upstream Libraries Reused

- **Mathlib**: `MeasureTheory.Integral.Bochner`, `Probability.Martingale.Basic`, `Probability.Martingale.OptionalStopping`, `Probability.Distributions.Gaussian.Real`, `Probability.Moments.SubGaussian`, `Probability.StoppingTime`, `Analysis.Calculus.FDeriv`, `Analysis.InnerProductSpace.PiL2`, `LinearAlgebra.Matrix.PosDef`.
- **TauCeti**: `TauCeti.Probability.Distributions.ChiSquared.Basic` (`chiSquaredMeasure`, `hasLaw_sq_gaussianReal`, `mgf_id_chiSquaredMeasure`, `integrableExpSet_id_chiSquaredMeasure`).
- **CslibFrontier**: `CslibFrontier.Foundations.BooleanAnalysis.Fourier` (`Cslib.BitString.chi`, `fourierCoeff`, `signVal`, `sum_fourierCoeff_mul_chi`), `CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction` (`fourierCoeff_piecewise`).

## Formalization Notes

During formalization, four minor presentation discrepancies in the source paper were identified and resolved rigorously while preserving every downstream asymptotic and complexity-theoretic conclusion:

1. **Integrability/growth condition in Theorem 1 (Dynkin's formula)**: The paper states Theorem 1 for arbitrary `f ∈ C^2(ℝ^n)` without a compact-support, polynomial-growth, or bounded-stopped-path hypothesis. Without such a guard, the expectation `E[f(X_τ)]` need not exist even for deterministic `τ = 1` and smooth `f(x) = exp(x^4)` (witnessed by `not_integrable_exp_pow_four_gaussianReal`). We formalize Dynkin's formula in both textbook compactly supported form (`dynkin_formula_of_hasCompactSupport`) and the bounded-stopped-path form directly needed for multilinear extensions (`dynkin_formula_of_bounded_stopped`, `dynkin_formula_multilinear_of_bounded_stopped`).
2. **Prefactor in Equation (2) and constant in Theorem 4**: Applying Dynkin's formula `k` times to the alternating sum `E_{S ~ [k]}[(-1)^|S| f(X_τ^S)]` introduces a factor of `-1/4` per block (`-1/2` from the alternating average `1/2` and `1/2` from Itô's `1/2 Tr(Σ ∇²f)`), giving `(-1)^k / 2^(2k)` rather than the printed `(-1)^(k-1) / 2^(2k-1)` (off by `-2`; witnessed for `k = 1` by `eq2_prefactor_witness`). Similarly, because diagonal Hessian entries of a multilinear polynomial vanish while off-diagonal entries `∂_{i,j} f` are counted twice (`(i, j)` and `(j, i)`), combining the exact prefactor `1 / 2^(2k)` with Lemma 2 (`(1 - r)⁻¹^(2k)` on `[-r, r]`) yields `(ε γ / (2 (1 - r)^2))^k L` (`theorem4_general_box`). On the `[-1/2, 1/2]` box this evaluates to `(2 ε γ)^k L` (`theorem4_half_box`), and on any slightly smaller box `r ≤ 1 - 1 / √2` (e.g., `r = 1/4`) it recovers the literal `(ε γ)^k L` (`theorem4_literal_bound_of_small_box`).
3. **Parameter regime in Proposition 5**: The source proof bounds the rounding error probability by `4 exp(-N ε^2 / 256)` (`proposition5_rounding_concentration`, where `N = 2n`), which is negligible whenever `N ε^2` grows polynomially in `N`, whereas the inline remark printed `ε^2 N ≤ poly(N)` with a reversed inequality sign. In the paper's setting `ε = Θ(1 / (k^2 log N))`, the stated bound `k ≤ O(N^{1/5})` yields `N ε^2 = Ω(N^{1/5} / log^2 N)` (while achieving `N ε^2 = Ω(N^{1/4})` requires `k ≤ O(N^{3/16 - δ})`), and `proposition5_rounding_concentration` establishes the exact non-asymptotic `4 exp(-N ε^2 / 256)` bound.
4. **Factor of 2 in Equation (6) / Lemma 6**: In the Doob submartingale exit-time bound on `[0, ε]` for `|X_t| ≥ 1/2`, the Gaussian exponent with variance `ε` is `exp(-1 / (8 ε))`, giving `4 n exp(-1 / (8 ε))` (`prob_forrelationExitTime_lt`, where `N = 2n`). Evaluating at `ε = 1 / (28 k^2 ln N)` gives `2 N exp(-3.5 k^2 ln N) = 2 / N^(3.5 k^2 - 1)` rather than the printed `2 / N^(7 k^2 - 1)`, which arises from substituting `ε / 2` in place of `ε` (witnessed by `eq6_literal_eps_disproof`). Taking `ε = 1 / (56 k^2 ln N)` recovers the exact printed bound `2 / N^(7 k^2 - 1)` (`eq6_at_corrected_eps`) with the same asymptotic scaling `ε = Θ(1 / (k^2 log N))`.
