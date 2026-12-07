# Lean 4 Formalization of `arXiv:2203.14777`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical models, analytic regression equations, search algorithms, neural-network architectures, and synthetic benchmark distributions from Domenico Amato, Giosuè Lo Bosco, and Raffaele Giancarlo, *"On the Suitability of Neural Networks as Building Blocks for The Design of Efficient Learned Indexes"* (`arXiv:2203.14777`).

## Source & Attribution

- **Title**: *On the Suitability of Neural Networks as Building Blocks for The Design of Efficient Learned Indexes*
- **Author(s)**: Domenico Amato, Giosuè Lo Bosco, Raffaele Giancarlo
- **Copyright**: Copyright © 2022 Domenico Amato, Giosuè Lo Bosco, Raffaele Giancarlo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14777 (`arXiv:2203.14777v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

The source preprint (`arXiv:2203.14777`) is an experimental database-systems study evaluating Feed-Forward Neural Networks against closed-form polynomial regression as Atomic Models for Learned Indexes. Every mathematical model, analytic regression claim, search algorithm, architectural specification, and synthetic distribution in Sections 1–4 of `main.tex` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical definitions from `Mathlib`, `TauCeti`, and `CslibFrontier`. Sections 5–6 (Tables 1–4) report empirical CPU/GPU wall-clock timings and experimental reduction factors on hardware benchmarks and are outside the scope of formal proof.

## Modules & Source Correspondence

All declarations live in `namespace Papers.arxiv_2203_14777` and are re-exported by `Papers/arxiv_2203_14777.lean`.

| Source section / item (`main.tex`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| §1.2, §2 (`main.tex:76, 159`): Predecessor Search Problem | `LearnedIndex.lean` | `IsPredecessor`, `isPredecessor_unique_of_strictMono`, `exists_isPredecessor`, `isPredecessor_iff_greatest` (via `Cslib.DataStructure.OrderedSet.greatest`) |
| §2, Fig. 2 (`main.tex:162–188`): Learned search interval `[F(x) - ε, F(x) + ε]` and 10-key linear example | `LearnedIndex.lean`, `Regression.lean` | `searchInterval`, `intervalLength`, `fig2Keys`, `fig2Ranks`, `fig2OlsParam`, `fig2_olsClosedForm`, `fig2_max_floor_error_eq_three` |
| §3.1 (`main.tex:205–219`): Design matrix `Z`, MSE (Eq. 1), convexity, gradient, normal equations, and closed-form solution `y Z (Zᵀ Z)⁻¹` (Eq. 2) | `Regression.lean` | `designMatrix`, `augParam`, `linearModel`, `mse`, `olsClosedForm`, `convexOn_mse`, `strictConvexOn_mse_of_injective`, `hasFDerivAt_mse`, `fderiv_mse_eq_zero_iff`, `isMinOn_mse_iff_normalEq`, `olsClosedForm_eq_moorePenroseInverse`, `olsClosedForm_unique_minimizer` |
| §3.1 (`main.tex:221–227`): Polynomial regression (**L**, **Q**, **C**) as a special case of MLR & full-rank uniqueness on duplicate-free tables | `Regression.lean` | `polyFeatures`, `polyDesignMatrix`, `linearDesignMatrix`, `quadraticDesignMatrix`, `cubicDesignMatrix`, `linearModel_polyFeatures_eq_eval`, `polyDesignMatrix_mulVec_injective_of_card_image`, `polyRegression_unique_minimizer` |
| §3.2, §4.2 (`main.tex:238–269, 345`): ReLU perceptron, fully connected FNNs (**NN0**, **NN1**, **NN2**), 64-bit binary key representation, and stopping criterion | `NeuralModels.lean` | `relu`, `reluPerceptron`, `reluMLPSpec` (on `TauCeti.Neuromanifold.MLPSpec`), `nn0Spec`, `nn1Spec`, `nn2Spec`, `parameterCount_nn0`, `parameterCount_nn1`, `parameterCount_nn2`, `continuous_realize_reluMLPSpec`, `bitRepr64`, `bitRepr64_reconstruct`, `bitRepr64_injective`, `nn0_represents_linearModel`, `nn1_represents_linearModel`, `exists_stop_of_antitone_nonneg` |
| §3.3 (`main.tex:278–281`): Empirical Reduction Factor (**RF**) | `LearnedIndex.lean` | `queryReductionFactor`, `empiricalReductionFactor`, `empiricalReductionFactor_mem_Icc`, `empiricalReductionFactor_antitone_error`, `empiricalReductionFactor_ge_of_error` |
| §4.1 (`main.tex:291–310`): Synthetic `Uni` (Eq. 3) and `Logn` (Eq. 4) distributions | `Distributions.lean` | `uniA`, `uniB`, `uniPDF`, `uniPDF_eq_toReal_uniformPDF`, `integral_uniPDF_eq_one`, `uni_dataset_isProbability`, `logNormalLaw`, `repairedLogNormalPDF`, `integral_repairedLogNormalPDF_eq_one` (via `Mathlib.Probability`) |
| §4.2 (`main.tex:341–348`): Branchy (**BBS**) and Branch-Free (**BFS**) Binary Search & Atomic Learned Indexes | `LearnedIndex.lean` | `branchyPredSearch` (via `Cslib.Algorithms.Lean.lowerBound`), `branchyPredSearch_query_count` (via `Cslib.Query.lowerBoundQ`), `branchFreePredSearch`, `branchFreePredSearch_eq_branchyPredSearch`, `atomicIndexBBS`, `atomicIndexBFS`, `atomicIndex_exact_lookup`, `atomicIndex_predecessor_of_cdfError` |

## Formalization Notes

1. **Equation 4 log-normal normalization (`main.tex:307`, `arXiv:2203.14777`)**: The displayed denominator of Equation 4 is printed as `x \sqrt{2} \pi \sigma` rather than `x \sqrt{2\pi} \sigma`. As verified under standard Lean axioms by `Papers.arxiv_2203_14777.printedLogNormalPDF_eq_inv_sqrt_pi_mul` and `Papers.arxiv_2203_14777.integral_printedLogNormalPDF_ne_one`, the literal printed formula integrates to `(√π)⁻¹ ≠ 1` for every `σ > 0`. The canonical repaired density `Papers.arxiv_2203_14777.repairedLogNormalPDF` (backed by `ProbabilityTheory.gaussianPDFReal`) integrates to `1` (`Papers.arxiv_2203_14777.integral_repairedLogNormalPDF_eq_one`).
2. **Log-normal parameter description (`main.tex:309`, `arXiv:2203.14777`)**: Section 4.1 refers to `μ = 0` and `σ = 1` as the mean and variance of the `Logn` distribution, whereas they are the mean and standard deviation (variance `σ² = 1`) of the underlying normal variable `ln X`. `Papers.arxiv_2203_14777.logNormal_std_moments_ne_params` verifies via `Papers.arxiv_2203_14777.logNormalLaw 0 1` (`(gaussianReal 0 1).map Real.exp`) that the log-normal distribution itself has mean `e^{1/2} ≠ 0` and variance `(e - 1) e ≠ 1`.
3. **Full-column-rank hypothesis in Equation 2 (`main.tex:213–219`, `arXiv:2203.14777`)**: Uniqueness of the MSE minimizer and invertibility of `Zᵀ Z` in Equation 2 require `n > 0` and full column rank (`Function.Injective Z.mulVec`, equivalent to `IsUnit (Zᵀ * Z).det` by `isUnit_gram_det_iff_mulVec_injective`). For degree-`g` polynomial regression (`L`, `Q`, `C`), `polyRegression_unique_minimizer` proves this condition holds automatically whenever the dataset is duplicate-free with `n ≥ g + 1` (as assumed in Section 4.1, `main.tex:291`).
4. **Search-interval boundary for non-member predecessor queries (`main.tex:184`, `arXiv:2203.14777`)**: With maximum rank error `ε` measured on table keys `A[i]`, the interval `[F(x) - ε, F(x) + ε]` is exact for all table keys `x ∈ A` (`atomicIndex_exact_lookup`) and for all queries when `ε` bounds the CDF error globally (`atomicIndex_predecessor_of_cdfError`). For an arbitrary monotone predictor with table-only error bound `ε` queried on `x ∉ A`, the predecessor index lies within radius `ε + 1` (`atomicIndex_predecessor_of_monotone_tableError`), and `tableError_off_by_one_witness` demonstrates on `A = [0, 10]` that radius `ε = 0` alone can miss the predecessor of `x = 9`.
