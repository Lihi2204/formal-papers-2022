# Anticoncentration and Berry–Esseen Bounds for Random Tensors (`arXiv:2205.00708v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

- **Title:** *Anticoncentration and Berry–Esseen bounds for random tensors*
- **Authors:** Pandelis Dodos and Konstantinos Tyros
- **Pinned Source:** `arXiv:2205.00708v3` (`Tensors-v3.tex`, superseding `v1` and `v2`)
- **Published Version:** *Probability Theory and Related Fields* (2023), DOI [`10.1007/s00440-023-01211-x`](https://doi.org/10.1007/s00440-023-01211-x)
- **URL:** https://arxiv.org/abs/2205.00708
- **Namespace:** `Papers.arxiv_2205_00708` (re-exported by `Papers/arxiv-2205.00708.lean`)

## Source & Attribution

- **Title:** *Anticoncentration and Berry–Esseen bounds for random tensors*
- **Authors:** Pandelis Dodos, Konstantinos Tyros
- **Copyright:** Copyright (c) 2023 Pandelis Dodos and Konstantinos Tyros
- **Source & Identifiers:** https://arxiv.org/abs/2205.00708 (`arXiv:2205.00708v3`), DOI https://doi.org/10.1007/s00440-023-01211-x
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer (CC BY 4.0 §5):** The original work and this Lean 4 adaptation are provided without warranties of any kind, express, implied, statutory, or otherwise, on an "as-is" and "as-available" basis, including warranties of title, merchantability, fitness for a particular purpose, non-infringement, or accuracy.
- **Modifications:** AI-generated translation and formalization of the mathematical definitions, theorem statements, and proofs from `arXiv:2205.00708v3` into Lean 4 (`Papers.arxiv_2205_00708`) together with supporting reusable probability modules in `PaperLib`, incorporating minor mathematical clarifications and repairs documented in `## Formalization Notes`.
- **Non-Endorsement:** The original authors (Pandelis Dodos and Konstantinos Tyros) and publisher are not affiliated with, have not reviewed, and do not endorse this adaptation.

## Formalization Notes

Every compiled definition, lemma, proposition, theorem, corollary, example, and remark in `Tensors-v3.tex` (`arXiv:2205.00708v3`) is formalized in `Papers.arxiv_2205_00708`, with minor source discrepancies resolved by proving explicit counterexamples to the verbatim slip alongside the sharp corrected statements:

1. **Proposition 9.4 (`(9.12)`, `Tensors-v3.tex:1849-1858`, `arXiv:2205.00708v3`):** The printed decomposition weight referencing `(9.7)` omits the `m = 0` inclusion-exclusion term. `Papers.arxiv_2205_00708.counterexample_paper_p94` (`ZToWDecomposition.lean`) exhibits a witness for any `n ≥ 2` where the literal `m ≥ 1` formula has discrepancy `2(n - 1)^2 / n > 0`, while `Papers.arxiv_2205_00708.permZStat_eq_sum_decompWeight_mul_permWStatTerm` proves the exact identity with the full inclusion-exclusion weight `decompWeight` (including `m = 0`).
2. **Remark 7.5 (`(7.29)`–`(7.30)`, `Tensors-v3.tex:1528-1550`, `arXiv:2205.00708v3`):** Equation `(7.29)` prints `g_s(\pi(i_1),\dots,\pi(i_d))` instead of `g_s(i_1,\dots,i_d)`, and `(7.30)` prints `1 / \sqrt{dn}` instead of `\sqrt{n / d}` in the first error term. `Papers.arxiv_2205_00708.counterexample_remark78_first_term` (`BarbourChenConcentration.lean`) constructs an explicit witness at `d = 2, n = 2 \cdot 10^9` refuting the `1 / \sqrt{dn}` bound, while `Papers.arxiv_2205_00708.finite_population_clt` proves the sharp bound with `\sqrt{n / d}`.
3. **Proposition 12.3 (`(12.3)`, `(12.6)`, `Tensors-v3.tex:2637-2675`, `arXiv:2205.00708v3`):** Bounding `\mathbb{E}[G_0 G_1] \le \mathbb{E}[X_0^2 X_1^2]` (where `G_i = X_i^2 \mathbf{1}_{|X_i| \le \lambda}` in `(12.6)`) requires `Integrable (fun ω ↦ X 0 ω ^ 2 * X 1 ω ^ 2) P` when `\mathbb{E}[X_0^2 X_1^2]` is finite (e.g. if `X_0 = \dots = X_{n-1} = Z \in L^3 \setminus L^4`, `\mathbb{E}[X_0^2 X_1^2] = \infty` and the Bochner integral totalizes to `0`). This integrability hypothesis is stated explicitly in `Papers.arxiv_2205_00708.tensorOsc_vec_le_of_third_moment` (`VectorOscillation.lean`).
4. **Proposition 12.7 (`(12.21)`–`(12.22)`, `Tensors-v3.tex:2820-2834`, `arXiv:2205.00708v3`):** The oscillation bound for dissociated/mixture tensors requires vanishing diagonal (`IsVanishingDiagTensor`) or a uniform `L^3` bound on diagonal entries. `Papers.arxiv_2205_00708.counterexample_p12_7_nonvanishing_diag` (`HighDimOscillation.lean`) refutes the literal inequality without diagonal control at `d = 2, n ≥ 8`, while `Papers.arxiv_2205_00708.tensorOsc_le_of_dissociated`, `Papers.arxiv_2205_00708.tensorOsc_le_of_dissociated_of_vanishingDiag` (`HighDimOscillation.lean`), `Papers.arxiv_2205_00708.tensorOsc_le_of_mixture`, and `Papers.arxiv_2205_00708.tensorOsc_le_of_kernel_mixture` (`HighDimMixture.lean`) formalize the sharp bounds under vanishing diagonal / uniform `L^3` control.
5. **Equations `(5.6)`, `(7.11)` (Lemma 7.2), `(10.19)` (Fact 10.6), & `(10.20)` (`Tensors-v3.tex:925, 1354, 2227, 2235`, `arXiv:2205.00708v3`):** Minor set-operator/index/factor misprints in these intermediate displays (`PartitionOrder.lean`, `PermHigherOrder.lean`, and `TensorSigmaApprox.lean`) are resolved cleanly without affecting any downstream statements.
6. **Theorem 3.2 (`(3.16)`–`(3.17)`, `Tensors-v3.tex:699-725`, `arXiv:2205.00708v3`):** The display equations print `\boldsymbol{\alpha}` for the coefficient family `\boldsymbol{a}` defined in `(3.13)`. In addition, `(3.17)` uses the paper's Footnote 8 convention (`1/0 = \infty`) when `\seminorm{\boldsymbol{a}}_1 = 0` or `\sigma = 0`: `Papers.arxiv_2205_00708.boolPoly_slice_levyConcentration_le_ennreal` (`BooleanAnticoncentration.lean`) formalizes `(3.17)` verbatim in `ℝ≥0∞`, while `Papers.arxiv_2205_00708.boolPoly_slice_levyConcentration_le` provides the real-valued inequality under `0 < \seminorm{\boldsymbol{a}}_1` and `0 < \sigma` (and `Papers.arxiv_2205_00708.counterexample_t3_2_zero_seminorm1_real` verifies the need for Footnote 8 / nonzero denominators in `ℝ`).

## Module Overview

### Paper Modules (`Papers/arxiv-2205.00708/`)

| Module | Paper Section(s) | Key Formalized Declarations (`Papers.arxiv_2205_00708`) |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2205_00708/Defs.lean) | §1, §4, §6 | `IsExchangeableFinTensor`, `IsDissociatedFinTensor`, `IsTensorA1`–`IsDoubleTensorA6`, `tensorSeminorm`, `tensorDelta`, `tensorSigma`, `tensorOsc`, `tensorB`, `tensorKappa`, `tensorPC`, `IsHoeffdingTensor` |
| [`PartitionOrder.lean`](Papers/arxiv_2205_00708/PartitionOrder.lean) | §5 | Pair partitions, merge partial order `PartitionLe`, coding bijection `tuplePairCode`, iterated Hoeffding reduction (Observation 5.2, Observation 5.3, Claim 5.4) |
| [`PartitionVariance.lean`](Papers/arxiv_2205_00708/PartitionVariance.lean) | §5 | `partitionPathCount_le_exp` (Fact 5.5), `abs_sum_hoeffding_quad_le`, `sum_hoeffding_quad_le` (Proposition 5.1) |
| [`VarianceFormula.lean`](Papers/arxiv_2205_00708/VarianceFormula.lean) | §1.2, §6, §8 | `variance_tensorInner_eq_of_corr`, `seminormSq_eq_mul_lambdaCoeff`, `bilinear_sum_eq_sum_sigma_seminorm` |
| [`ZToWDecomposition.lean`](Papers/arxiv_2205_00708/ZToWDecomposition.lean) | §9 | `permZStat_eq_sum_decompWeight_mul_permWStatTerm`, `abs_decompWeight_sub_choose_le` (Lemma 9.3), `counterexample_paper_p94` (Proposition 9.4) |
| [`TensorSigmaApprox.lean`](Papers/arxiv_2205_00708/TensorSigmaApprox.lean) | §1.2, §1.3, §10, §11 | `variance_tensorInner_eq` (Proposition 1.2), `neg_le_tensorSigma` (Fact 1.3), `tensorB_le_abs_tensorDelta_zero_add` ((11.35)), `Σ_s` approximation (Lemma 10.5, Fact 10.6) |
| [`PermExchangeablePair.lean`](Papers/arxiv_2205_00708/PermExchangeablePair.lean) | §7 | Exchangeable-pair construction on `Equiv.Perm (Fin n)` (Lemma 7.1) |
| [`PermHigherOrder.lean`](Papers/arxiv_2205_00708/PermHigherOrder.lean) | §7 | Second/third-moment estimates for permutation statistics (Lemma 7.2) |
| [`BarbourChenConcentration.lean`](Papers/arxiv_2205_00708/BarbourChenConcentration.lean) | §2, §7, App. A | `barbour_chen_perm_concentration` (Lemma 7.3), `high_dim_combinatorial_clt` (Theorem 2.2), `finite_population_clt`, `counterexample_remark78_first_term` (Remark 7.5) |
| [`PreliminaryBerryEsseen.lean`](Papers/arxiv_2205_00708/PreliminaryBerryEsseen.lean) | §11 | `preliminary_berry_esseen`, `preliminary_berry_esseen_tight` (Proposition 11.1, Claims 11.2–11.4) |
| [`BerryEsseenVarianceBridge.lean`](Papers/arxiv_2205_00708/BerryEsseenVarianceBridge.lean) | §1.3, §11 | Variance-comparison bridge between `∑ Σ_s ‖θ‖_s^2` and `d^2 δ_1 ‖θ‖_1^2` |
| [`MainBerryEsseen.lean`](Papers/arxiv_2205_00708/MainBerryEsseen.lean) | §1.3 | `main_berry_esseen` (Theorem 1.4), `main_berry_esseen_of_seminorm_pos` (Remark 1.6), `exists_main_berry_esseen_witness` |
| [`VectorOscillation.lean`](Papers/arxiv_2205_00708/VectorOscillation.lean) | §12.1 | `tensorOsc_vec_le_of_fourth_moment` (Fact 12.2), `tensorOsc_vec_le_of_third_moment` (Proposition 12.3) |
| [`VectorApplications.lean`](Papers/arxiv_2205_00708/VectorApplications.lean) | §3.1 | `exchangeable_vec_berry_esseen` (Corollary 3.1), `exchangeable_vec_partialSum_berry_esseen` ((3.3)), `isotropic_vec_berry_esseen` ((3.6)) |
| [`VectorOptimality.lean`](Papers/arxiv_2205_00708/VectorOptimality.lean) | §12.1 | `exists_oscillation_optimality_vec` (Example 12.4), `exists_linear_rate_optimality_vec` (Example 12.5) |
| [`HighDimOscillation.lean`](Papers/arxiv_2205_00708/HighDimOscillation.lean) | §3.2, §12.2 | `tensorOsc_le_of_fourth_moment` (Fact 12.6, (3.8)), `tensorOsc_le_of_dissociated`, `counterexample_p12_7_nonvanishing_diag` (Proposition 12.7) |
| [`HighDimMixture.lean`](Papers/arxiv_2205_00708/HighDimMixture.lean) | §3.2, §12.2 | `tensorOsc_le_of_kernel_mixture` (Proposition 12.7, Remark 12.8, (3.9), (3.10)) |
| [`InfinitelyExtendible.lean`](Papers/arxiv_2205_00708/InfinitelyExtendible.lean) | §3.3, §12.2 | `infinitely_extendible_berry_esseen` (Corollary 12.9, (12.37)–(12.42)), `exists_infinitely_extendible_witness` |
| [`BooleanSliceMoments.lean`](Papers/arxiv_2205_00708/BooleanSliceMoments.lean) | §3.4, §12.3 | `boolPolyEval` ((3.13)), `boolPolySeminorm` ((3.14)), `sliceTensor` ((12.45)), `boolPoly_tensorSeminorm_eq` ((12.52)), `boolPoly_variance_eq` ((12.54)), `boolPoly_tensorDelta_sub_le` ((12.46)), `boolPoly_tensorSigma_sub_le` ((12.47)), `boolPoly_tensorOsc_le` ((12.48)), `boolPoly_tensorB_eq_zero` ((12.49)) |
| [`BooleanSliceVariance.lean`](Papers/arxiv_2205_00708/BooleanSliceVariance.lean) | §3.4, §12.3 | `boolPoly_slice_variance_sub_le` (Theorem 3.2, (3.16)), slice regime bounds |
| [`BooleanPolynomials.lean`](Papers/arxiv_2205_00708/BooleanPolynomials.lean) | §3.4, §12.3 | `boolPoly_levy_main_regime`, `boolPoly_slice_variance_sub_bernoulli_eq` (Remark 3.3) |
| [`BooleanAnticoncentration.lean`](Papers/arxiv_2205_00708/BooleanAnticoncentration.lean) | §3.4, §12.3 | `boolPoly_slice_levyConcentration_le_ennreal` & `boolPoly_slice_levyConcentration_le` (Theorem 3.2, (3.17)), `counterexample_t3_2_zero_seminorm1_real`, `boolPoly_levyConcentration_linear_rate` ((3.19)), `exists_boolPoly_anticoncentration_witness` |

### Reusable `PaperLib` Modules

- `PaperLib/Probability/Cdf/KolmogorovGaussian.lean`
- `PaperLib/Probability/Exchangeability/TensorConditionalLaw.lean`
- `PaperLib/Probability/SteinMethod/CombinatorialCLT/ExchangeablePair.lean`
- `PaperLib/Probability/SteinMethod/CombinatorialCLT/ConditionalSwap.lean`
- `PaperLib/Probability/SteinMethod/CombinatorialCLT/SubmatrixConcentration.lean`
- `PaperLib/Probability/SteinMethod/CombinatorialCLT/BerryEsseen.lean`
