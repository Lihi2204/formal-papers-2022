# `arxiv-2210.01443` — Over-Parametrized Deep Neural Network Gradient Descent Convergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> **Michael Kohler and Adam Krzyżak**, *"Analysis of the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by Gradient Descent"*, [`arXiv:2210.01443v1`](https://arxiv.org/abs/2210.01443v1) (2022 preprint; subsequently published in *IEEE Transactions on Information Theory*, 2025, DOI [`10.1109/tit.2025.3541181`](https://doi.org/10.1109/tit.2025.3541181)), licensed under [`CC BY 4.0`](https://creativecommons.org/licenses/by/4.0/).

## Source & Attribution

- **Title**: *Analysis of the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by Gradient Descent*
- **Author(s)**: Michael Kohler, Adam Krzyżak
- **Copyright**: Copyright © 2022 Michael Kohler, Adam Krzyżak (arXiv:2210.01443v1 preprint, retained under CC BY 4.0; published in *IEEE Transactions on Information Theory*, 2025).
- **Source**: https://arxiv.org/abs/2210.01443v1 (`arXiv:2210.01443v1`, 2022 preprint); Journal version: *IEEE Transactions on Information Theory* (2025), DOI: https://doi.org/10.1109/tit.2025.3541181
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 1–4 of `main.tex` faithfully under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms:

* **`(p, C)`-smoothness and architectures**: Definition 1 (`IsPCSmooth`), logistic activation bounds (`Real.sigmoid`), parallel and `d*`-interaction deep neural networks (`ParallelDNNWeights`, `parallelDNN`, `regEmpRisk`, `initWeightLaw`, `InteractionDNNWeights`, `interactionDNN`, `interactionRegEmpRisk`, `interactionInitWeightLaw`), and truncated gradient-descent estimators (`dnnEstimator`, `interactionEstimator`).
* **Main theorems (Theorems 1–3)**:
  * **Theorem 1** (`th1_general_convergence`) and its interaction-model counterpart (`interaction_general_convergence`): expected `L_2` convergence bounds for gradient-descent parallel and interaction DNNs.
  * **Theorem 2** (`th2_rate_of_convergence`): `O(n ^ (-1 / (1 + d) + ε))` convergence rate for `(p, C)`-smooth regression functions (`1/2 ≤ p ≤ 1`).
  * **Theorem 3** (`th3_interaction_rate_of_convergence`): intrinsic-dimension `O(n ^ (-1 / (1 + d*) + ε))` convergence rate for additive `d*`-interaction regression models.
* **Auxiliary lemmas (Lemmas 1–8) and proof steps (Section 4)**: full formal proofs of the local-ball trajectory bounds (Lemma 1), gradient norm and Lipschitz estimates (repaired Lemmas 2–3), Pollard–Haussler empirical `L_p` covering numbers (Lemmas 4 and 8), outer-weight ridge Polyak–Łojasiewicz inequality (Lemma 5), perturbation-robust indicator and multiscale smooth approximations (Lemmas 6 and 7), concentration steps, and Györfi excess-risk localization bounds.
* **Intended-domain non-vacuity and errata**: a concrete `d = 2, d* = 1` noisy uniform-`[0, 1]^2` model witnessing Theorems 1–3 simultaneously (`joint_main_theorems_nonvacuous`), plus Lean counterexamples and sharp repairs for four source discrepancies recorded in [Formalization Notes](#formalization-notes).

## Shared Upstream Foundations

General paper-independent probability and empirical-process results used by this formalization live in `PaperLib/Probability/EmpiricalProcess/`:

* [`EmpiricalLpCovering.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/EmpiricalProcess/EmpiricalLpCovering.lean): symmetric truncation `truncBeta`, empirical `L_p` pseudometrics and covering numbers `empLpCoveringNumber`, Dudley's linear-subspace pseudo-dimension theorem, and Pollard–Haussler empirical `L_p` covering bounds (Györfi et al., 2002, Theorems 9.4–9.5).
* [`OffsetSquaredLoss.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/EmpiricalProcess/OffsetSquaredLoss.lean): offset squared-loss excess functional, Bernstein variance self-bounding, localized empirical/population concentration inequalities (Györfi et al., 2002, Theorem 11.4), and integrated tail expectation bounds.

## Module Inventory

| Module | Paper Location | Main Declarations |
| --- | --- | --- |
| [`../arxiv_2210_01443.lean`](Papers/arxiv_2210_01443/) | Barrel export | Re-exports all 32 paper modules below |
| [`Defs.lean`](Papers/arxiv_2210_01443/Defs.lean) | Sec. 1.2 (Definition 1), Sec. 2 (Equations (3)–(7)) | `IsPCSmooth`, `contDiff_sigmoid_top`, `ParallelDNNWeights`, `parallelSubNet`, `parallelDNN`, `regEmpRisk`, `initWeightLaw` |
| [`InteractionDefs.lean`](Papers/arxiv_2210_01443/InteractionDefs.lean) | Sec. 3.3 | `coordSubspaceProj`, `InteractionDNNWeights`, `interactionSlice`, `interactionDNN`, `interactionRegEmpRisk`, `interactionInitWeightLaw` |
| [`LocalOptimization.lean`](Papers/arxiv_2210_01443/LocalOptimization.lean) | Sec. 2 (Equations (8)–(9)), Sec. 4.1 Lemma 1 | `gdStep`, `gdIter`, `gdIter_local_ball_le1`, `dnnEstimator`, `interactionEstimator` |
| [`OuterOptimization.lean`](Papers/arxiv_2210_01443/OuterOptimization.lean) | Sec. 3.1 Remark 2 (Equation (16)), Sec. 4.1 Lemma 5, Sec. 4.2 Step 5 | `ridgeLeastSquaresRisk_polyak_lojasiewicz`, `gdIter_outer_convex_telescope`, `gdIter_outer_pl_recursion`, `SatisfiesHyperparamCond`, Remark 2 witness & counterexample |
| [`GradientDescent.lean`](Papers/arxiv_2210_01443/GradientDescent.lean) | Sec. 4.1 Lemmas 2–3 | Repaired `exists_const_norm_gradient_regEmpRisk_le_of_norm_sq`, `exists_const_norm_gradient_regEmpRisk_sub_le` |
| [`Counterexamples.lean`](Papers/arxiv_2210_01443/Counterexamples.lean) | Sec. 4.1 Lemmas 2–3 | `not_literal_le2_without_input_bound`, `not_literal_le3_without_input_bound`, `not_literal_le3_abs_max` |
| [`InteractionGradient.lean`](Papers/arxiv_2210_01443/InteractionGradient.lean) | Sec. 3.3 | `exists_const_norm_gradient_interactionRegEmpRisk_le_of_norm_sq`, `exists_const_norm_gradient_interactionRegEmpRisk_sub_le` |
| [`OuterRidgeBridges.lean`](Papers/arxiv_2210_01443/OuterRidgeBridges.lean) | Sec. 4.2 Step 5 | `regEmpRisk_outer_polyak_lojasiewicz`, `regEmpRisk_outer_convex_le`, `interactionRegEmpRisk_outer_polyak_lojasiewicz`, `interactionRegEmpRisk_outer_convex_le` |
| [`Approximation.lean`](Papers/arxiv_2210_01443/Approximation.lean) | Sec. 4.3 Lemma 6, Equation (47) | `parallelSubNet_boxIndicator_le5`, `dyadicHalfOpenCell`, `exists_dyadicShift_border_measureReal_le` |
| [`MultiscaleApprox.lean`](Papers/arxiv_2210_01443/MultiscaleApprox.lean) | Sec. 4.3 Lemma 7 | `exists_multiscale_approx_weights_of_pow_le`, `exists_multiscale_approx_weights_le8` |
| [`ScaledMultiscaleApprox.lean`](Papers/arxiv_2210_01443/ScaledMultiscaleApprox.lean) | Sec. 4.4, Sec. 4.6 | `multiscaleKTilde`, `tendsto_kn_div_multiscaleKTilde`, `exists_scaled_multiscale_approx_weights` |
| [`Covering.lean`](Papers/arxiv_2210_01443/Covering.lean) | Sec. 4.1 Lemma 4, Sec. 4.2 Step 4 | `parallelDNNClass`, `empLpCoveringNumber_truncBetaFun_parallelDNN_le`, `hasCountablePointwiseDense_div_beta_truncBetaFun_parallelDNN` |
| [`InteractionCovering.lean`](Papers/arxiv_2210_01443/InteractionCovering.lean) | Sec. 4.5 Lemma 8, Sec. 4.6 | `interactionDNNClass`, `empLpCoveringNumber_truncBetaFun_interactionDNN_le`, `hasCountablePointwiseDense_div_beta_truncBetaFun_interactionDNN` |
| [`CoveringRateHelpers.lean`](Papers/arxiv_2210_01443/CoveringRateHelpers.lean) | Sec. 4.2, Sec. 4.6 | `sq_truncBeta_sub_le_sq_sub`, `sum_filter_embedding_sq`, `covering_rpow_bound_le`, `boost_eventually_to_all_pos` |
| [`EstimatorMeasurability.lean`](Papers/arxiv_2210_01443/EstimatorMeasurability.lean) | Sec. 2, Sec. 3.3 | Joint continuity, measurability, and Fubini `L_2` integrability of `dnnEstimator` and `interactionEstimator` |
| [`ErrorDecomposition.lean`](Papers/arxiv_2210_01443/ErrorDecomposition.lean) | Sec. 4.2 Steps 1–2 | `condExp_fst_ae_eq_iff_integral_sub_mul_eq_zero`, `truncRegFn`, `l2_error_eq_pop_excess`, truncation error bounds |
| [`ConcentrationTools.lean`](Papers/arxiv_2210_01443/ConcentrationTools.lean) | Sec. 4.2 Steps 3–5 (Equation (31)) | `XBox`, `prob_exists_abs_gt_le_exp_sq`, `prob_not_exists_good_injective_slice_initWeightLaw`, excess-risk expectation wrappers |
| [`GeneralConvergenceHelpers.lean`](Papers/arxiv_2210_01443/GeneralConvergenceHelpers.lean) | Sec. 4.2 Steps 1–2, Sec. 3.3 | Asymptotics, compact-support bounding box, `step1_pop_trunc_error_le`, `step2_emp_trunc_error_le` |
| [`Step3Concentration.lean`](Papers/arxiv_2210_01443/Step3Concentration.lean) | Sec. 4.2 Step 3, Sec. 4.6 | `prob_initSlice_ball_ge_rpow`, `step3_bad_event_prob_le_div_n`, `step3_interaction_bad_event_prob_le_div_n` |
| [`TrajectoryBounds.lean`](Papers/arxiv_2210_01443/TrajectoryBounds.lean) | Sec. 4.2 Step 5, Sec. 3.3 | `gdIter_good_event_bounds_parallel`, `gdIter_good_event_bounds_interaction` |
| [`ParallelStep4.lean`](Papers/arxiv_2210_01443/ParallelStep4.lean) | Sec. 4.2 Steps 3–4 | `clampedRegFn`, `goodSampleZ`, `goodParallelW0`, `parallel_good_compl_prob_le_div_n`, `parallel_step4_integral_le` |
| [`ParallelStep5Pointwise.lean`](Papers/arxiv_2210_01443/ParallelStep5Pointwise.lean) | Sec. 4.2 Step 5 | `step5AStar`, `step5WStep`, `parallel_step5_pt_good_le` |
| [`ParallelStep5.lean`](Papers/arxiv_2210_01443/ParallelStep5.lean) | Sec. 4.2 Step 5 | `parallel_step5_integral_le`, `integrable_dnnEstimator_l2_error_support` |
| [`ParallelGoodEvent.lean`](Papers/arxiv_2210_01443/ParallelGoodEvent.lean) | Sec. 4.2 Steps 1–5 | `th1_good_event_integral_le` |
| [`GeneralConvergence.lean`](Papers/arxiv_2210_01443/GeneralConvergence.lean) | Sec. 3.1 Theorem 1, Sec. 4.2 | `th1_general_convergence` |
| [`InteractionStep4.lean`](Papers/arxiv_2210_01443/InteractionStep4.lean) | Sec. 4.2 Steps 3–4, Sec. 4.6 | `goodInteractionW0`, `interaction_good_compl_prob_le_div_n`, `interaction_step4_integral_le` |
| [`InteractionStep5Pointwise.lean`](Papers/arxiv_2210_01443/InteractionStep5Pointwise.lean) | Sec. 4.2 Step 5, Sec. 4.6 | `interStep5AStar`, `interStep5WStep`, `interaction_step5_pt_good_le` |
| [`InteractionStep5.lean`](Papers/arxiv_2210_01443/InteractionStep5.lean) | Sec. 4.2 Step 5, Sec. 4.6 | `interaction_step5_integral_le`, `integrable_interactionEstimator_l2_error_support` |
| [`InteractionGoodEvent.lean`](Papers/arxiv_2210_01443/InteractionGoodEvent.lean) | Sec. 4.2 Steps 1–5, Sec. 4.6 | `th3_good_event_integral_le` |
| [`InteractionConvergence.lean`](Papers/arxiv_2210_01443/InteractionConvergence.lean) | Sec. 3.3, Sec. 4.2, Sec. 4.6 | `interaction_general_convergence` |
| [`RateCorollaries.lean`](Papers/arxiv_2210_01443/RateCorollaries.lean) | Sec. 3.2 Theorem 2, Sec. 3.3 Theorem 3 | `th2_rate_of_convergence`, `th3_interaction_rate_of_convergence` |
| [`MainWitnessAndErrata.lean`](Papers/arxiv_2210_01443/MainWitnessAndErrata.lean) | Sec. 3 Theorems 1–3, Sec. 4.2, Sec. 4.6 | `joint_main_theorems_nonvacuous`, `not_step3_sqrt_beta_bound_le_div_n`, `not_literal_th3_ktilde_overparam_div` |
| [Formalization Notes](#formalization-notes) | — | Detailed documentation of the four source discrepancies, counterexamples, and repairs |

## Formalization Notes

Formalization notes for Michael Kohler and Adam Krzyżak, *"Analysis of the Rate of Convergence of
an Over-Parametrized Deep Neural Network Estimate Learned by Gradient Descent"*
(`arXiv:2210.01443v1`, 2022 preprint; published in *IEEE Transactions on Information Theory*, 2025,
`main.tex`).

Four statements or proof steps in `main.tex` do not hold literally as
printed under the paper's standing assumptions. Each item below cites the exact compiled source
location, summarizes the discrepancy, gives a compiling Lean 4 counterexample on genuine carriers,
and points to the sharp repaired Lean 4 formalization.

---

### 1. Hyperparameter example in Remark 2

* **Source location**: Section 3.1, Remark 2 (`main.tex`, lines
  716–722), illustrating Equation (16) (`2 c_3 c_6 ≥ 1`, `c_4 c_5 ≥ 1`,
  `4 c_4 c_6 ≤ 1`, lines 646–652).
* **Discrepancy**: Remark 2 writes `c_4 = 1 / c_5`, `c_6 = c_5 / 4`, and `c_3 = 1 / (8 c_5)`. For
  any `c_5 ≠ 0`, `2 c_3 c_6 = 2 · (1 / (8 c_5)) · (c_5 / 4) = 1 / 16 < 1`, which violates
  `2 c_3 c_6 ≥ 1` in Equation (16).
* **Lean counterexample**: `Papers.arxiv_2210_01443.not_satisfiesHyperparamCond_literal_remark2`
  in [`OuterOptimization.lean`](Papers/arxiv_2210_01443/OuterOptimization.lean).
* **Repaired statement**: Replacing `c_3 = 1 / (8 c_5)` by `c_3 = 2 / c_5` satisfies all three
  inequalities of `SatisfiesHyperparamCond` with equality (`2 c_3 c_6 = 1`, `c_4 c_5 = 1`,
  `4 c_4 c_6 = 1`) for every `c_5 ≠ 0`:
  `Papers.arxiv_2210_01443.satisfiesHyperparamCond_repaired_remark2` in
  [`OuterOptimization.lean`](Papers/arxiv_2210_01443/OuterOptimization.lean).

---

### 2. Omitted input bound in Lemmas 2–3 and `|max{·,·}|` in Lemma 3

* **Source location**: Section 4.1, Lemma 2 (lines 1037–1064) and Lemma 3
  (Equations (23)–(24), lines 1075–1108).
* **Discrepancies**:
  1. **Omitted input-domain hypothesis**: Both Lemma 2 and Lemma 3 include the factor `α_n ≥ 1` in
     their upper bounds (`α_n^2` and `α_n^3`, respectively), but neither statement includes the
     bound `|X_i^{(j)}| ≤ α_n` (`i ∈ {1, …, n}`, `j ∈ {1, …, d}`). Allowing arbitrarily large
     `X_1` makes both the gradient norm in Lemma 2 and the gradient difference norm in Lemma 3
     exceed the stated bounds for any constants `c_{10}` and `c_{11}`.
  2. **Absolute value vs. maximum in Equations (23)–(24)**: Equations (23)–(24)
     (lines 1084–1087 and 1090–1094) print
     `|max{(w_1)_{1,1,k}^{(L)}, (w_2)_{1,1,k}^{(L)}}| ≤ γ_n^*` and
     `|max{(w_1)_{k,i,j}^{(l)}, (w_2)_{k,i,j}^{(l)}}| ≤ B_n` rather than
     `max{|(w_1)_{1,1,k}^{(L)}|, |(w_2)_{1,1,k}^{(L)}|} ≤ γ_n^*` and
     `max{|(w_1)_{k,i,j}^{(l)}|, |(w_2)_{k,i,j}^{(l)}|} ≤ B_n`. Even when `X_1 = 0`, choosing
     `(w_1)_{1,1,1}^{(L)} = -M` and `w_2 = 0` satisfies `|max{-M, 0}| = 0 ≤ 1`, while the gradient
     difference norm grows quadratically in `M` against a linear right-hand side.
* **Lean counterexamples**:
  * `Papers.arxiv_2210_01443.not_literal_le2_without_input_bound` (`Counterexamples.lean`)
  * `Papers.arxiv_2210_01443.not_literal_le3_without_input_bound` (`Counterexamples.lean`)
  * `Papers.arxiv_2210_01443.not_literal_le3_abs_max` (`Counterexamples.lean`)
* **Repaired statements**: Including `∀ i j, |X i j| ≤ α_n` and `max |w₁ idx| |w₂ idx| ≤ γ_n^*, B_n`
  restores both bounds for parallel and interaction-model networks:
  `exists_const_norm_gradient_regEmpRisk_le`, `exists_const_norm_gradient_regEmpRisk_le_of_norm_sq`,
  and `exists_const_norm_gradient_regEmpRisk_sub_le` in
  [`GradientDescent.lean`](Papers/arxiv_2210_01443/GradientDescent.lean), and their interaction counterparts in
  [`InteractionGradient.lean`](Papers/arxiv_2210_01443/InteractionGradient.lean).

---

### 3. Threshold `√β_n` vs. `β_n` in Section 4.2, Step 3

* **Source location**: Section 4.2, Step 3 (`main.tex`, event `A_n`
  on line 1288 and display on lines 1485–1502).
* **Discrepancy**: The good event `A_n` requires `max_{i=1,…,n} |Y_i| ≤ √β_n` (`β_n = c_4 log n`),
  and Step 3 bounds `n P(|Y| > √β_n) ≤ n E[exp(c_5 Y^2)] / exp(c_5 β_n) ≤ c_{19} / n` using
  `c_4 c_5 ≥ 1`. When `c_4 c_5 = 1` (permitted by Equation (16) and attained by the Remark 2
  choice `c_4 = 1 / c_5`), `exp(c_5 β_n) = n`, so `n E[exp(c_5 Y^2)] / exp(c_5 β_n)` simplifies
  to the constant `E[exp(c_5 Y^2)] ≥ 1`, which cannot be bounded by `c_{19} / n` for large `n`.
* **Lean counterexample**: `Papers.arxiv_2210_01443.not_step3_sqrt_beta_bound_le_div_n` in
  [`MainWitnessAndErrata.lean`](Papers/arxiv_2210_01443/MainWitnessAndErrata.lean).
* **Repaired statement**: Defining the sample good event `goodSampleZ` with `|Y_i| ≤ β_n` (together
  with `(1 / n) ∑_{i=1}^n Y_i^2 ≤ β_n`) yields the Markov factor
  `n E[exp(c_5 Y^2)] exp(-c_5 c_4^2 (log n)^2) = O(1 / n)` for all `c_4, c_5 > 0`, formalized in
  `step3_bad_event_prob_le_div_n` and `step3_interaction_bad_event_prob_le_div_n` in
  [`Step3Concentration.lean`](Papers/arxiv_2210_01443/Step3Concentration.lean).

---

### 4. Ambient vs. intrinsic dimension in the Theorem 3 width `K̃_n`

* **Source location**: Section 4.6, Proof of Theorem 3 (lines 2736–2743).
* **Discrepancy**: In the proof of Theorem 3, the approximation network width is printed as
  `l = ⌊log n / (1 + d*)⌋` and `K̃_n = (l (2^l + 1)^{2d} + 1)^3` using the ambient
  dimension `d` rather than the intrinsic interaction dimension `d*`. Theorem 3 specifies
  `K_n = n^{6 d* + r + 2}` and requires `K_n / (K̃_n n^{r (d* + 1) τ + 1}) → ∞`
  (Equation (13) with `τ = 1 / (1 + d*)`). For `d = 10, d* = 1, r = 2` (satisfying `1 ≤ d* < d`
  and `2 d* ≤ r`), `K_n = n^{10}` whereas `K̃_n` grows faster than `n^{15}`, so the ratio
  stays `≤ 1` for all large `n` and does not diverge to `+∞`.
* **Lean counterexample**: `Papers.arxiv_2210_01443.literalTh3KTilde` and
  `Papers.arxiv_2210_01443.not_literal_th3_ktilde_overparam_div` in
  [`MainWitnessAndErrata.lean`](Papers/arxiv_2210_01443/MainWitnessAndErrata.lean).
* **Repaired statement**: Using the intrinsic interaction dimension `d*` in `multiscaleKTilde dStar
  c2 n` restores `tendsto_kn_div_multiscaleKTilde` in
  [`ScaledMultiscaleApprox.lean`](Papers/arxiv_2210_01443/ScaledMultiscaleApprox.lean) and proves
  `th3_interaction_rate_of_convergence` in [`RateCorollaries.lean`](Papers/arxiv_2210_01443/RateCorollaries.lean).
