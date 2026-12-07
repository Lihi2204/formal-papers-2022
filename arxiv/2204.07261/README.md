# Convergence and Regularization Properties of Gradient Descent for Deep Residual Networks

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Rama Cont, Alain Rossier, and Renyuan Xu, *"Convergence and Regularization Properties of Gradient Descent for Deep Residual Networks"* (`arXiv:2204.07261v4`), carried out completely inside `namespace Papers.arxiv_2204_07261` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual Networks*
- **Author(s)**: Rama Cont, Alain Rossier, RenYuan Xu
- **Copyright**: Copyright © 2022 Rama Cont, Alain Rossier, RenYuan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07261 (`arXiv:2204.07261v4`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancies

- **Mathematical coverage**: All compiled mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, and proofs from Sections 1–3 (`sec/1_introduction.tex`, `sec/2_setting.tex`, `sec/3_results.tex`) and Appendices A–G (`sec/appendix.tex`) of `arXiv:2204.07261v4` are formalized on canonical Euclidean/matrix carriers (`EuclideanSpace ℝ`, `Matrix`, `Matrix.Norms.Frobenius`, `Matrix.Norms.L2Operator`, and `HasFinitePVariationOn` from `PaperLib.Analysis.BoundedVariation.PVariation.Basic`).
- **Numerical section**: Section 4 (`sec/4_experiments.tex`) reports numerical simulation plots (`figs/*.png`) rather than mathematical theorems or proofs and has no theorem statements to formalize.
- **Discrepancies & repairs**: Mathematical discrepancies identified in `arXiv:2204.07261v4` are documented in [Formalization Notes](#formalization-notes), proved false on genuine carriers in [`Errata.lean`](Papers/arxiv_2204_07261/Errata.lean) and [`LearningRates.lean`](Papers/arxiv_2204_07261/LearningRates.lean), and repaired faithfully in the main development.

## Module Map

Root entry point: [`Papers/arxiv_2204_07261.lean`](Papers/arxiv_2204_07261/).

| Module | Source Coverage | Key Formalized Declarations |
| --- | --- | --- |
| [`Basic.lean`](Papers/arxiv_2204_07261/Basic.lean) | Section 2 (ResNet forward pass, MSE loss, GD dynamics, Assumption 2.1), Eq. (3.5), Lemmas G.1–G.4 | `ParamSpace`, `weightLayer`, `weightMaxFrobNorm`, `hiddenState`, `resnetOutput`, `mseLoss`, `gradStep`, `gdTrajectory`, `IsSmoothActivation`, `tanh_isSmoothActivation`, `IsSeparatedUnitData`, `HasSmallInitWeights`, `HasSmallInitialLoss`, `frobenius_norm_mul_le_l2_opNorm_mul`, `norm_prod_one_add_mulVec_ge`, `abs_sub_sub_inner_gradient_le_of_hessian_bound`, `gronwall_linear`, `gronwall_sqrt` |
| [`Calculus.lean`](Papers/arxiv_2204_07261/Calculus.lean) | Eq. (3.1), Section 3.2 (backpropagated sensitivity `G_k`), Eqs. (A.1)–(A.2) | `l2OpNorm`, `layerJac`, `jacobianMat`, `backpropSens`, `tailState`, `contDiff_hiddenState`, `contDiff_mseLoss`, `hasFDerivAt_tailState_top`, `hasGradientAt_tailState_sampleLoss`, `hasGradientAt_mseLoss`, `gradient_mseLoss_apply`, `norm_gradient_mseLoss_layer_sq_eq` |
| [`ForwardBackward.lean`](Papers/arxiv_2204_07261/ForwardBackward.lean) | Lemma B.1, Corollary B.2, Lemma C.1 | `norm_hiddenState_le`, `norm_hiddenState_ge`, `l2OpNorm_jacobianMat_le`, `norm_jacobianMat_mulVec_single_le`, `norm_backpropSens_le`, `mseLoss_le_of_bounded`, `norm_grad_layer_mseLoss_sq_le_two_exp`, `norm_grad_mseLoss_sq_le_two_exp`, `norm_grad_mseLoss_sq_le` |
| [`Hessian.lean`](Papers/arxiv_2204_07261/Hessian.lean) | Lemma C.2 | `hessian_mseLoss_opNorm_le_general`, `hessian_mseLoss_opNorm_le_sharp`, `hessian_mseLoss_opNorm_le` |
| [`GradientBounds.lean`](Papers/arxiv_2204_07261/GradientBounds.lean) | Lemma 3.1, Lemma 3.2 | `norm_backpropSens_ge`, `norm_grad_firstLayer_mseLoss_sq_ge`, `linearForwardMat`, `norm_linearForwardMat_mulVec_ge`, `norm_hiddenState_sub_linearForwardMat_le`, `norm_grad_mseLoss_sq_ge` |
| [`NormDynamics.lean`](Papers/arxiv_2204_07261/NormDynamics.lean) | Eq. (3.2), Lemma 3.3, Lemma 3.4, Lemma D.1, Lemma F.1 | `weightFNorm`, `weightGNorm`, `rowWeightFNorm`, `layerDiffGNorm`, `sqrt_rowWeightFNorm_gradStep_le_of_bounded`, `neighbourXi`, `gradient_mseLoss_sub_succ_eq`, `norm_grad_layer_sub_succ_le`, `sqrt_layerDiffGNorm_gradStep_le`, `mseLoss_gdTrajectory_le`, `mseLoss_gdTrajectory_le_of_segment_bound` |
| [`Errata.lean`](Papers/arxiv_2204_07261/Errata.lean) | Disproofs of unguarded/erroneous statements in Appendices B, C, D, F, G and Lemma 3.4 | `counterexample_bound_loss_fct_without_unit_data`, `counterexample_gradient_upper_without_unit_data`, `counterexample_hessian_without_unit_data`, `counterexample_bound_loss_function_without_unit_data`, `counterexample_neighbour_grad`, `counterexample_lemma_g`, `counterexample_hessian_lemma_without_ball`, `abs_sub_sub_inner_gradient_right_le_of_hessian_bound`, `counterexample_gronwall_sqrt_typo` |
| [`Convergence.lean`](Papers/arxiv_2204_07261/Convergence.lean) | Theorem 3.5 (including Eq. (3.7) step-size bounds) | `trajectory_bounds`, `global_convergence` |
| [`LearningRates.lean`](Papers/arxiv_2204_07261/LearningRates.lean) | Remark 3.6, Section 1/3 `L = Ω(1/ε)` discussion, non-vacuity witness | `learning_rates_const`, `learning_rates_const_lt_eps`, `learning_rates_const_complexity`, `learning_rates_decay`, `learning_rates_decay_lt_eps`, `learning_rates_decay_complexity`, `theorem_rhs_gt_eps_of_le_div_eps`, `convergence_witness_nonvacuous` |
| [`ScalingLimit.lean`](Papers/arxiv_2204_07261/ScalingLimit.lean) | Proposition 3.7 (including its uniform scaling-limit hypothesis), non-vacuity witness | `scaledLayerIdx`, `scaling_limit_finite_two_variation_of_bigO`, `scaling_limit_finite_two_variation`, `scaling_limit_witness_nonvacuous` |

## Formalization Notes

This section records mathematical discrepancies found in Rama Cont, Alain Rossier, and Renyuan Xu, *"Convergence and Regularization Properties of Gradient Descent for Deep Residual Networks"* (`arXiv:2204.07261v4`). Every numbered discrepancy below has a compiling counterexample or disproof in [`Errata.lean`](Papers/arxiv_2204_07261/Errata.lean) or [`LearningRates.lean`](Papers/arxiv_2204_07261/LearningRates.lean), together with a verified repair in the formalization.

### 1. Missing Unit-Norm Data Hypotheses in Appendices B, C, and F

- **Locations (`arXiv:2204.07261v4`, `sec/appendix.tex`)**:
  - Corollary B.2 (lines 73–77) states only the hypotheses of Lemma B.1 (Assumption 2.1 `(i)`–`(ii)`), claiming `J_L(α^(L)) ≤ 1 + e^{2.2 c_α}` without bounding `‖x_i‖₂` or `‖y_i‖₂`.
  - Lemma C.1 (lines 89–95) assumes only Assumption 2.1 `(i)`–`(ii)` while using `‖x_i‖₂ ≤ 1` via Lemma B.1.
  - Lemma C.2 (lines 112–116) assumes only Assumption 2.1 `(i)`–`(ii)` while invoking Corollary B.2.
  - Lemma F.1 (lines 351–368) assumes only Assumption 2.1 `(i)`–`(ii)` while invoking Lemmas C.1 and C.2.
- **Counterexamples (`Errata.lean`)**:
  - `counterexample_bound_loss_fct_without_unit_data`,
  - `counterexample_gradient_upper_without_unit_data`,
  - `counterexample_hessian_without_unit_data`, and
  - `counterexample_bound_loss_function_without_unit_data`
  construct explicit `Real.tanh` instances satisfying Assumption 2.1 `(i)`–`(ii)` (and `α = 0` or small weights) where larger `x_i` or `y_i` violate each printed inequality.
- **Repair**: [`ForwardBackward.lean`](Papers/arxiv_2204_07261/ForwardBackward.lean), [`Hessian.lean`](Papers/arxiv_2204_07261/Hessian.lean), and [`NormDynamics.lean`](Papers/arxiv_2204_07261/NormDynamics.lean) add the unit-norm data hypotheses `∀ i, ‖x i‖ ≤ 1` and `∀ i, ‖y i‖ ≤ 1` from Assumption 2.1 `(iii)` (and note that the factor `d` in Lemma C.1 is unnecessary: `norm_grad_layer_mseLoss_sq_le_two_exp` and `norm_grad_mseLoss_sq_le_two_exp` prove the sharper dimension-free bounds).

### 2. Dropped Cross-Term in Neighbouring-Layer Gradient Difference (Lemma D.1)

- **Location (`arXiv:2204.07261v4`, `sec/appendix.tex`, lines 161–190)**: Lemma D.1 writes `M_k^{x_i} = M_{k+1}^{x_i} (I_d + δ_L diag(σ'_{k+1, x_i}) α_{k+1})` and decomposes `∂J_L/∂α_{k,mn} - ∂J_L/∂α_{k+1,mn}` with remainder `ξ_{k,mn}^{x_i}` claimed to satisfy
  `‖ξ_{k,mn}^x‖₂² ≤ 2 (h_{k-1,n}^x)² ‖α_{k+1} - α_k‖_F² + 2 ‖α_{k,n}‖₂⁴ ‖h_{k-1}^x‖₂⁴`.
  Comparing lines 176–179 shows that the cross-term between the first-order increment `δ_L diag(σ'_{k+1,x}) α_{k+1}` in `M_k^{x}` and the `(δ_L² / N)` factor from `h_k = h_{k-1} + δ_L σ(α_k h_{k-1})` is omitted, and the column norms of `α_{k+1}` (as well as the difference `‖α_{k+1} - α_k‖_F` inside `α_{k,n} h_{k-1} - ...`) are not captured when row `n` of `α_k` is zero.
- **Counterexample (`Errata.lean`)**: `counterexample_neighbour_grad` exhibits a 5-layer, width-2 `Real.tanh` network satisfying all standing assumptions (`IsSeparatedUnitData`, `HasSmallInitWeights`, `HasSmallInitialLoss`) with `α_{k+1} = α_k` diagonal and row `n` of `α_k` equal to `0` (`ξ = 0` under the printed bound), for which the printed identity fails.
- **Repair (`NormDynamics.lean`)**: `neighbourXi` defines the exact residual matrix/vector identity `gradient_mseLoss_sub_succ_eq`, and `norm_neighbourXi_sq_le` and `norm_grad_layer_sub_succ_le` establish the sharp dimension-free bound needed downstream.

### 3. Omitted Pure `O(δ_L²)` Residual in Lemma 3.4

- **Location (`arXiv:2204.07261v4`, `sec/3_results.tex`, lines 173–180)**: Lemma 3.4 bounds `g_k(α̃)` by `g_k(α) (1 + ...)^2 + O(... g_k(α)^{1/2} J_L(α)^{1/2})`, omitting the pure `O(δ_L²)` quadratic term `(1/2) L² η_L² ‖∇_{α_{k+1}} J_L(α) - ∇_{α_k} J_L(α)‖_F²` that remains nonzero even when `g_k(α) = 0`.
- **Counterexample (`Errata.lean`)**: `counterexample_lemma_g` shows that for the same 5-layer network with `α_{k+1} = α_k` (`g_k(α) = 0`), a single gradient step yields `g_k(α̃) > 0`, contradicting the printed inequality for every big-O constant `C_O`.
- **Repair (`NormDynamics.lean`)**: `sqrt_layerDiffGNorm_gradStep_le` and `layerDiffGNorm_gradStep_le` include the exact `O(L⁻¹ + L^{-1/2})` additive term `c_α e^{2 c_α} (c_α L⁻¹ + 2 L^{-1/2}) η J_L(α)^{1/2}` (independent of `d`).

### 4. Missing Open-Ball Containment and Gradient Endpoint Typo in Lemma G.3

- **Location (`arXiv:2204.07261v4`, `sec/appendix.tex`, lines 444–449)**: Lemma G.3 bounds `‖∇² f(z)‖₂ ≤ H_∞` only on `{‖z‖₂ < R}` while assuming only `‖x - x₀‖₂ < R` (not `‖x₀‖₂ < R` and `‖x‖₂ < R`), and states `|f(x) - f(x₀) - ⟨∇_x f(x), x - x₀⟩| ≤ (H_∞ / 2) ‖x - x₀‖₂²` (with `∇_x f(x)` in the statement versus `∇_x f(x₀)` in the proof).
- **Counterexample (`Errata.lean`)**: `counterexample_hessian_lemma_without_ball` takes `f(v) = v₀³⁰`, `R = 1`, `H_∞ = 870`, `x₀ = 1/2`, `x = 5/4` (`‖x₀‖ = 1/2 < 1` and `‖x - x₀‖ = 3/4 < 1`, with `‖x‖ = 5/4 ≥ 1`), violating the bound for both `∇f(x)` and `∇f(x₀)`.
- **Repair (`Basic.lean`, `Errata.lean`)**: Adding `‖x₀‖ < R` and `‖x‖ < R` ensures the segment lies inside `{‖z‖ < R}` by convexity, validating both the left-endpoint theorem `abs_sub_sub_inner_gradient_le_of_hessian_bound` (`Basic.lean`) and the right-endpoint theorem `abs_sub_sub_inner_gradient_right_le_of_hessian_bound` (`Errata.lean`).
- **Related proof issue in Lemma F.1 (`sec/appendix.tex`, lines 377–390)**: The proof sets `R = c_α(t)` while only knowing `‖α(t)‖_F ≤ c_α(t)` (closed ball, not open) and `‖η_L(t) ∇J_L(α(t))‖_F ≤ c_α(t)`, so the updated point `α(t+1)` only satisfies `‖α(t+1)‖_F ≤ 2 c_α(t)`, not `< c_α(t)`. In [`NormDynamics.lean`](Papers/arxiv_2204_07261/NormDynamics.lean), `mseLoss_gdTrajectory_le_of_segment_bound` proves the bound directly on `{‖z‖_F < 2 c_α + 1}` via `hessian_mseLoss_opNorm_le_general` (`Hessian.lean`), and also permits `c_bar ≥ 0` rather than requiring `c_bar > 0`.

### 5. Index Typo in Discrete Square-Root Grönwall Inequality (Lemma G.4)

- **Location (`arXiv:2204.07261v4`, `sec/appendix.tex`, lines 469–471)**: Lemma G.4 `(ii)` prints `(∏_{n'=0}^{n-1} u_n^{1/2}) g₀^{1/2}` with constant index `u_n` instead of `u_{n'}` in the product over `n' < n`.
- **Counterexample (`Errata.lean`)**: `counterexample_gronwall_sqrt_typo` gives an explicit positive sequence with `u₀ = 4`, `u₁ = 1`, `w_k = 1`, `g₀ = 1`, `g₁ = 4`, where the printed inequality fails at `n = 1` (`2 > 1 * 1 + 1/2 * 1/2`).
- **Repair (`Basic.lean`)**: `gronwall_sqrt` proves the corrected statement with `∏_{i < n} √u_i` (also allowing `g_n ≥ 0`, `w_n ≥ 0`).

### 6. Proof Gaps in Theorem 3.5

- **Locations (`arXiv:2204.07261v4`, `sec/3_results.tex`, lines 214–311)**:
  1. Line 246 claims `η_L(t) < (1/160) N⁻¹ d⁻¹ e^{-10.5 c₀} < (1/2) c₀ e^{-3.2 c₀}`, which is false for small `c₀ > 0` (e.g., at `c₀ = 10⁻⁴`, `N = d = 1`).
  2. Line 291 claims the depth threshold condition in the proof implies `L^{1/2} ≥ c₀ e^{1.1 c₀}` (`L⁻¹ < c₀ L^{-1/2}` at line 228), which likewise requires `L > c₀⁻²`.
  3. Lines 222 and 300–306 claim `max_k ‖A_{k+1}(t) - A_k(t)‖_F ≤ 2^{-7/2} N^{-1/2} e^{-4.2 c₀} L⁻¹`, omit a factor `√2` in `g_k(0)^{1/2} ≤ 2^{-9/2} ...` (actually `2^{-4} N^{-1/2} e^{-4.2 c₀}`), and pull `g_k(0)^{1/2}` out of an additive `O(L^{-1/2})` error term (which is invalid when `g_k(0) = 0`).
- **Repair (`GradientBounds.lean`, `Convergence.lean`)**:
  1. [`GradientBounds.lean`](Papers/arxiv_2204_07261/GradientBounds.lean) (`norm_grad_mseLoss_sq_ge`) proves Lemma 3.2 without requiring any `‖A_{k+1} - A_k‖_F` bound.
  2. [`Convergence.lean`](Papers/arxiv_2204_07261/Convergence.lean) (`trajectory_bounds` and `global_convergence`) chooses `L₀(c₀)` enforcing `1 ≤ c₀² L` and `c₀⁴ ≤ L`, verifies the step-size segment bound directly via `mseLoss_gdTrajectory_le_of_segment_bound`, and bounds `L ‖A_{k+1}(t) - A_k(t)‖_F ≤ 8 √2` directly from `gronwall_linear` without assuming `g_k(0) > 0`.

### 7. Depth and Horizon Scaling in Remark 3.6

- **Locations (`arXiv:2204.07261v4`, `sec/1_introduction.tex`, `sec/3_results.tex` lines 20 and 316–329)**:
  - Remark 3.6 omits the learning-rate cap `η₀ ≤ (160 N d)⁻¹ e^{-10.5 c₀}` from Eq. (3.7).
  - It states that `L = Ω(1 / ε)` suffices to obtain `J_L(A^{(L)}(T_L)) < ε` in `Θ(η₀⁻¹ log(1 / ε))` constant-step iterations or `Θ(exp(η₀⁻¹ log(1 / ε)))` decaying-step iterations. However, the theorem's exponent is `-(32 N)⁻¹ e^{-2 c₀} ∑ η_L(t)` with `∑ η_L(t) ≤ d⁻¹ log L`, so the theorem's RHS decays only as `L^{-(32 N d e^{2 c₀})⁻¹} J₀`.
- **Disproof (`LearningRates.lean`)**: `theorem_rhs_gt_eps_of_le_div_eps` proves that for any positive `C` and initial loss `J₀ > 0`, taking `L ≤ C / ε` forces the upper bound in Theorem 3.5 to remain strictly larger than `ε` as `ε → 0⁺`.
- **Repair (`LearningRates.lean`)**: `learning_rates_const`, `learning_rates_const_lt_eps`, `learning_rates_const_complexity`, `learning_rates_decay`, `learning_rates_decay_lt_eps`, and `learning_rates_decay_complexity` prove `J_L(A(T_L)) < ε` under the sharp depth requirement `L = Θ(ε^{-32 N d e^{2 c₀}})` and explicit `η₀ ≤ (160 N d)⁻¹ e^{-10.5 c₀}` cap (with two-sided `Θ(η₀⁻¹ log(1 / ε))` and `Θ(exp(η₀⁻¹ log(1 / ε)))` iteration bounds).

### 8. Layer Indexing, Scaling Factor, and Uniform Rate in Proposition 3.7

- **Locations (`arXiv:2204.07261v4`, `sec/3_results.tex`, lines 26–29 and 336–364)**:
  1. Eq. (3.4) writes `A^*_s = lim_{L→∞} A^{(L)}_{⌊Ls⌋}(T_L)` without the `L^{1/2}` rescaling factor, whereas the uniform scaling-limit hypothesis and the proof of Proposition 3.7 use `L^{1/2} A^{(L)}_{⌊Ls⌋}(T_L)`.
  2. The uniform scaling-limit hypothesis of Proposition 3.7 indexes layers `1, …, L` while writing `⌊Ls⌋` (which evaluates to `0` on `s < 1 / L`), and assumes `o(L^{-1/2})` uniform convergence while the proof uses only `O(L^{-1/2})` uniform error and partitions with small mesh `‖π‖`.
- **Repair (`ScalingLimit.lean`)**: Using `scaledLayerIdx` (`min ⌊L s⌋ (L - 1)` in `Fin L`) and the `L^{1/2}` scaling, `scaling_limit_finite_two_variation_of_bigO` proves finite `2`-variation under the weaker `O(L^{-1/2})` uniform error rate without any small-mesh restriction on partitions, and `scaling_limit_finite_two_variation` deduces Proposition 3.7 under its uniform scaling-limit hypothesis.
