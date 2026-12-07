# On the Benefits of Large Learning Rates for Kernel Methods

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gaspard Beugnot, Julien Mairal, and Alessandro Rudi,
*"On the Benefits of Large Learning Rates for Kernel Methods"*, `arXiv:2202.13733v2` (2022),
proved under standard Lean axioms.

## Formalization Notes

All notes below refer to the compiled LaTeX source of Gaspard Beugnot, Julien Mairal, and
Alessandro Rudi, *"On the Benefits of Large Learning Rates for Kernel Methods"*,
`arXiv:2202.13733v2`. Each item records a minor algebraic or boundary adjustment together with its
compiling counterexample and amended theorem in `namespace Papers.arxiv_2202_13733`.

1. **Ridge regression operator scaling (`main.tex` Example 1, line 71, `arXiv:2202.13733v2`)**
   - **Source display**: Rewrites `F(θ) = (1 / (2 n)) ‖X θ - y‖² + (λ / 2) ‖θ‖²` (line 61) using
     `T = (1 / n) (Xᵀ X + λ I_d)`, which multiplies the regularization term `λ I_d` by `1 / n`.
   - **Counterexample**: `counterexample_ridge_operator_factor`
     ([`ModelCounterexamples.lean`](Papers/arxiv_2202_13733/ModelCounterexamples.lean)) shows on `EuclideanSpace ℝ (Fin 1)`
     for `n = 2`, `X = 0`, `y = 0`, `λ = 1` that no `(θ⋆, cst)` matches `ridgeEmpiricalRisk` under
     `(1 / n) (Xᵀ X + λ I_d)`.
   - **Formalized statement**: `ridgeOperator` (`(1 / n) Xᵀ X + λ I_d`) and
     `ridgeEmpiricalRisk_eq_empiricalLoss` ([`Defs.lean`](Papers/arxiv_2202_13733/Defs.lean)).

2. **Logarithmic denominator in complexity display (`main.tex` Lemma 6, line 360, `arXiv:2202.13733v2`)**
   - **Source display**: Writes `t_s ≥ O(log((1 - η_s σ_n) / (1 - η_s σ_{n-1})))` and
     `t_b ≥ O(log(|η_b σ_1 - 1| / max{η_b σ_2 - 1, 1 - η_b σ_n}))` with `log(...)` in the
     numerator rather than in the denominator `1 / log(...)` established in Appendix A
     (the lower-bound displays for `t_b` and `t_s`) and needed for the
     `1 / s` gap scaling stated immediately after on line 364 (and when `n = 2`, the denominator
     `barAs` or `barAb` vanishes at the single deadbeat step size `η_s = 1 / σ_1` or
     `η_b = 1 / σ_2`, whereas `barAs > 0` and `barAb > 0` hold automatically for all `n ≥ 3`).
   - **Counterexamples**: `counterexample_complexity_log_numerator`
     ([`ModelCounterexamples.lean`](Papers/arxiv_2202_13733/ModelCounterexamples.lean)) shows that for every `C > 0`,
     sufficiently small spectral gaps give `C * log(...) < t_s` and `C * log(...) < t_b` (refuting
     `t ≤ C * log(...)`); `counterexample_complexity_log_lower_bound`
     ([`ModelCounterexamples.lean`](Papers/arxiv_2202_13733/ModelCounterexamples.lean)) shows that for every `c > 0`, step
     sizes near `1 / σ_1` and `1 / σ_2` at `n = 2` give first-hitting stopping times `t_s = t_b = 1`
     while `t_s < c * log(...)` and `t_b < c * log(...)` (counterexample to `t ≥ c * log(...)`).
   - **Amended statements**: `computational_complexity_bounds`, `barAb_eq_max_sub`,
     `barAb_pos_of_three_le`, `barAs_pos_of_three_le`, `small_step_complexity_inv_gap`, and
     `big_step_complexity_inv_gap` ([`StepSizeBounds.lean`](Papers/arxiv_2202_13733/StepSizeBounds.lean)).

3. **Single-mode level-set displays in the proof sketch (`main.tex` §3.4, lines 409 and 413, `arXiv:2202.13733v2`)**
   - **Source displays**: From `F(θ_b) = (1 / 2) σ_1 x² ≤ α`, line 409 writes
     `R(θ_b) ≤ (α / 2) (ς_1 / σ_1)` instead of `α (ς_1 / σ_1)`; from
     `α / 2 ≤ F(θ_s) = (1 / 2) σ_n y²`, line 413 writes `R(θ_s) ≥ α (σ_n / ς_n)` instead of
     `(α / 2) (ς_n / σ_n)`. The two amended bounds combine directly to the stated ratio
     `R(θ_b) ≤ 2 (κ_U / κ_T) R(θ_s)` on line 415.
   - **Counterexample**: `counterexample_sketch_level_set_displays`
     ([`ModelCounterexamples.lean`](Papers/arxiv_2202_13733/ModelCounterexamples.lean)) exhibits single-mode vectors in the
     `[α / 2, α]` level set on `EuclideanSpace ℝ (Fin 2)` violating both intermediate displays.
   - **Amended statements**: `sketch_big_lr_bound`, `sketch_small_lr_bound`, and
     `sketch_main_bound` ([`MainTheorem.lean`](Papers/arxiv_2202_13733/MainTheorem.lean)).

4. **Regularized RKHS quadratic operator (`main.tex` §4.2, line 479, `arXiv:2202.13733v2`)**
   - **Source display**: Writes `F(θ) = (1 / 2) ‖θ - θ⋆‖_T² + cst` with unregularized empirical
     covariance `T = (1 / n) ∑_i φ(x_i) ⊗ φ(x_i)` while `cst` depends on `λ` via
     `(K / n + λ I_n)⁻¹`. When `λ > 0`, the quadratic form of `rkhsEmpiricalRisk` has operator
     `T + λ I_H` (reducing to `T` with `cst = 0` when `λ = 0`).
   - **Counterexample**: `counterexample_rkhs_reg_empirical_loss`
     ([`KernelCounterexamples.lean`](Papers/arxiv_2202_13733/KernelCounterexamples.lean)) shows on a 1D RKHS at `λ = 1` that
     no `(θ⋆, cst)` equates `rkhsEmpiricalRisk` with `empiricalLoss T θ⋆ cst`.
   - **Amended statements**: `rkhsEmpiricalRisk_eq_empiricalLoss` (`λ > 0`) and
     `rkhsEmpiricalRisk_zero_eq_empiricalLoss` (`λ = 0`)
     ([`SamplingOperators.lean`](Papers/arxiv_2202_13733/SamplingOperators.lean)).

5. **Small-step second-largest attenuation `Ā_s` (`sections/new_proof.tex` Definition 9 line 42 and lines 72 & 196, `arXiv:2202.13733v2`)**
   - **Source definition**: Defines `Ā_s = 1 - η_s σ_{n-1}` (`paperBarAs`), omitting absolute
     values and the leading-mode factor `|1 - η_s σ_1|`. When `η_s` lies in
     `(1 / σ_1, 2 / (σ_1 + σ_n))` (allowed by Assumption 2), `1 - η_s σ_1 < 0` and
     `|1 - η_s σ_1|` can exceed `1 - η_s σ_{n-1}`.
   - **Counterexample**: `counterexample_paperAlpha1_main_thm`
     ([`ThresholdCounterexamples.lean`](Papers/arxiv_2202_13733/ThresholdCounterexamples.lean)) constructs a 3D diagonal
     instance satisfying Assumption 2 with `paperBarAs < barAs`.
   - **Amended statements**: `barAs = max |1 - η_s σ_1| |1 - η_s σ_{n-1}|`,
     `attenuation_le_barAs`, `barAs_lt_attenuation_last` ([`Defs.lean`](Papers/arxiv_2202_13733/Defs.lean)), and
     `barAs_eq_of_mul_first_le_one` ([`StepSizeBounds.lean`](Papers/arxiv_2202_13733/StepSizeBounds.lean), showing
     `barAs = 1 - η_s σ_{n-1}` whenever `η_s σ_1 ≤ 1`).

6. **Target accuracy threshold `α_1` (`sections/new_proof.tex` Definition 10 lines 63–81, Lemmas 11–12 lines 88–104 & 177–193; `main.tex` Theorem 5 line 323 and Corollary 7 line 486, `arXiv:2202.13733v2`)**
   - **Source formula**: `paperAlpha1` uses the trailing prefactor `(1 / 2) σ_n ι_n²` for both
     regimes and adds `1 / (1 - η_s σ_n) + 1 / (η_b σ_1 - 1)` inside `log(...)` rather than
     multiplying the log ratio by `log(1 / A_*) / log(A_* / Ā_*)` as required to ensure `t_2 ≥ t_1`
     in the proofs of Lemmas 11 and 12.
   - **Counterexamples**: `counterexample_paperAlpha1_big_lr`,
     `counterexample_paperAlpha1_main_thm`, and `counterexample_paperAlpha1_hilbert_norm_cor`
     ([`ThresholdCounterexamples.lean`](Papers/arxiv_2202_13733/ThresholdCounterexamples.lean)) exhibit genuine SPD
     trajectories with `0 < α < paperAlpha1` and first-hitting stopping times in `[α / 2, α]`
     where Lemma 11, Theorem 5, and Corollary 7 fail under `paperAlpha1`.
   - **Amended statements**: `alpha1Big`, `alpha1Small`, `alpha1 = min alpha1Big alpha1Small`
     ([`Defs.lean`](Papers/arxiv_2202_13733/Defs.lean)), `hilbert_technical_bound_big_lr`,
     `hilbert_technical_bound_small_lr` ([`StepSizeBounds.lean`](Papers/arxiv_2202_13733/StepSizeBounds.lean)),
     `benefits_of_large_learning_rates`, and `benefit_big_step_hilbert_norm`
     ([`MainTheorem.lean`](Papers/arxiv_2202_13733/MainTheorem.lean)).

7. **Appendix A theorem display and `c_α` bound (`sections/new_proof.tex` Theorem 13 lines 261, 263, and 353–357, `arXiv:2202.13733v2`)**
   - **Source displays**: Line 261 writes `R(θ_b) ≤ c_α R(θ_s)`, omitting the factor
     `17 (κ_U / κ_T)` derived on line 350; lines 263 and 357 deduce `c_α ≤ 2` from numerator
     `≤ 3 / 2` and denominator `≥ 1 / 2`, whose quotient is `(3 / 2) / (1 / 2) = 3` (also scaling
     `R(θ⋆) / α` by `σ_1 / ς_1` when `σ_1, ς_1` are not normalized to `1`). Using the sharper
     `(5 / 2)` large-step constant (`populationLoss_big_lr_le_sharp`) yields factor
     `(25 / 3) c_α ≤ 25 ≤ 34`, preserving the main constant `34` in Theorem 5.
   - **Counterexamples**: `counterexample_appendix_missing_condNum_factor` and
     `counterexample_appendix_c_alpha_gt_two`
     ([`ModelCounterexamples.lean`](Papers/arxiv_2202_13733/ModelCounterexamples.lean)).
   - **Amended statements**: `TargetAccuracyBound`, `cAlpha_le_three`,
     `appendix_main_bound_cAlpha`, `populationLoss_big_lr_le_sharp`, and
     `benefits_of_large_learning_rates` ([`MainTheorem.lean`](Papers/arxiv_2202_13733/MainTheorem.lean)).

8. **Boundary case in low-noise RKHS classification (`sections/appendix.tex` Lemma 8, line 74, `arXiv:2202.13733v2`)**
   - **Source statement**: Assumes weak proximity `‖θ - ν⋆‖_H ≤ δ / (2 C_K)`. At boundary equality
     `‖θ - ν⋆‖_H = δ / (2 C_K)` when `ν⋆(x) = δ / 2` and `‖φ(x)‖_H = C_K`, the predictor can vanish
     (`θ(x) = 0`, `Sign(0) = 0 ∉ {-1, 1}`), giving positive excess classification error.
   - **Counterexample**: `counterexample_rkhs_low_noise_boundary`
     ([`KernelCounterexamples.lean`](Papers/arxiv_2202_13733/KernelCounterexamples.lean)) constructs a 1D RKHS and Dirac
     probability measure satisfying all margin and norm bounds at equality with excess binary error
     `1`.
   - **Amended statements**: `sign_eq_of_norm_sub_lt`, `small_hilbert_norm_zero_test_error`, and
     `small_hilbert_norm_statistically_optimal` ([`KernelClassification.lean`](Papers/arxiv_2202_13733/KernelClassification.lean)),
     using strict proximity `‖θ - ν⋆‖_H < δ / (2 C_K)` (and generalizing the one-sided margin
     `g⋆(x) ≥ δ` in the strong margin assumption to two-sided `|g⋆(x)| ≥ δ` in
     `StrongMarginCondition` via `strongMarginCondition_of_ge`).

## Source & Attribution

- **Title**: *On the Benefits of Large Learning Rates for Kernel Methods*
- **Author(s)**: Gaspard Beugnot, Julien Mairal, Alessandro Rudi
- **Copyright**: Copyright © 2022 Gaspard Beugnot, Julien Mairal, Alessandro Rudi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13733 (`arXiv:2202.13733v2`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, intermediate lemmas, propositions, theorems, corollaries, and
worked examples from the compiled text of `arXiv:2202.13733v2` (Sections 1, 3, and 4 and
Appendices A–D; Section 2 is a literature review and Section 5 with Appendix E reports empirical
experiments on CKN-MNIST) are formalized inside `namespace Papers.arxiv_2202_13733` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero conditional conjecture assumptions:

1. **Quadratic losses and finite-rank spectral dynamics**: real Hilbert-space quadratic forms
   induced by positive and symmetric positive definite continuous linear operators, Fréchet
   gradients, global minimizers, finite-dimensional ridge regression square completion, constant
   step-size gradient descent recurrences, invariant-subspace spectral diagonalization, condition
   numbers, and per-step attenuation ordering across small (`0 < η_s < 2 / (σ_1 + σ_n)`) and large
   (`2 / (σ_1 + σ_n) < η_b < 2 / σ_1`) step-size regimes.
2. **Directional concentration, early stopping, and complexity**: spectral coordinate recurrences,
   leading-mode sign alternation when `η > 1 / σ_1`, geometric convergence of empirical loss to
   zero, first-hitting early-stopping times, directional residual bounds on `(α / 2, α)` empirical
   level sets, and `1 / gap` iteration lower bounds.
3. **Population risk comparison for large vs. small learning rates**: idealized single-mode
   level-set bounds (`2 * (κ_U / κ_T)`), scale-invariant target accuracy and model-error bounds,
   large- and small-step population risk inequalities, the general `17 * (κ_U / κ_T) * c_α` bound,
   and the main early-stopping theorem proving
   `R(θ_b) - R(ν⋆) ≤ 34 * (κ_U / κ_T) * (R(θ_s) - R(ν⋆))` both for arbitrary `(α / 2, α)`
   level-set iterates and directly for first-hitting early-stopped estimators, instantiated on a
   concrete intended-domain witness with nonzero model error achieving `R(θ_b) < R(θ_s)`.
4. **Kernel ridge regression, binary classification, and dual gradient dynamics**: reproducing
   kernel Hilbert space feature maps, Gram matrices, sampling and empirical covariance operators,
   primal-dual factorizations and `ℝ^n` gradient descent recurrences on training loss and Hilbert
   norm, spectral filter residual identities, Bochner-integrated population covariance operators,
   excess square-loss risk decomposition, Hilbert-norm classification and RKHS regression excess
   risk corollaries, and Bayes-risk statistical optimality under low-noise margin conditions.

Minor statement adjustments relative to the compiled displays of `arXiv:2202.13733v2` are
documented in `## Formalization Notes` alongside compiling counterexamples on canonical carriers.

## Section-to-Module Mapping

| Source section (`arXiv:2202.13733v2`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| §1 Introduction (`eq:intro_model`, Example 1) & §3.1 (`eq:gradient_descent_update`, `asmpt:notation_operator`, `eq:gradient_descent_update_eigen`, `asmpt:lr`) & App. A.1 (`def:alpha_1`) | [`Defs.lean`](Papers/arxiv_2202_13733/Defs.lean) | `opNormSq`, `empiricalLoss`, `empiricalQuadLoss`, `populationLoss`, `hasGradientAt_empiricalLoss`, `isMinOn_empiricalLoss_iff`, `ridgeEmpiricalRisk_eq_empiricalLoss`, `gdStep`, `gdIter`, `gdIter_sub_eq`, `subspaceEigenvalues`, `ambientEigenvec`, `inner_gdIter_sub_ambientEigenvec`, `condNum`, `attenuation`, `StepSizeRange`, `barAb`, `barAs`, `alpha1` |
| §4.1–§4.2 (`eq:def_empirical_risk`, `eq:def_empirical_covariance`, `eq:def_empirical_risk_quadratic`), App. C (spectral filters), & App. D (`sec:appendix_operators`, `eq:relation_alpha_theta`, `eq:in_practice_gradient_updates_train_loss`, `eq:in_practice_gradient_updates_hilbert`) | [`SamplingOperators.lean`](Papers/arxiv_2202_13733/SamplingOperators.lean) | `rkhsFeature`, `kernelMatrix`, `rkhsEmpiricalRisk`, `empiricalCovOp`, `sampleSpan`, `samplingOp`, `samplingOp_adjoint_comp_samplingOp`, `samplingOp_comp_samplingOp_adjoint`, `empiricalCovOp_samplingOp_adjoint_inv`, `eigenvector_kernelMatrix_of_empiricalCovOp`, `eq_sqrt_smul_samplingOp_adjoint_iff`, `rkhsEmpiricalRisk_eq_empiricalLoss`, `rkhsEmpiricalRisk_zero_eq_empiricalLoss`, `dualTrainGdStep_iterate_sub_eq`, `dualHilbertGdStep_iterate_sub_eq`, `inner_spectralFilterOp_sub_ambientEigenvec` |
| §3.1 (Remark 4), §3.3 (`lem:computational_complexity_ts_tb`), §3.4, & App. A.1–A.3 (`def:notation_estimator`, `lem:technical_bound_big_lr`, `lem:technical_bound_small_lr`) | [`StepSizeBounds.lean`](Papers/arxiv_2202_13733/StepSizeBounds.lean) | `gdCoord`, `inner_gdIter_succ_mul_lt_zero`, `epsBigSq`, `epsSmallSq`, `tendsto_empiricalQuadLoss_gdIter_zero`, `stoppingTime`, `stoppedEstimator`, `hilbert_technical_bound_big_lr`, `hilbert_technical_bound_small_lr`, `computational_complexity_bounds`, `barAb_eq_max_sub`, `barAb_pos_of_three_le`, `barAs_pos_of_three_le`, `small_step_complexity_inv_gap`, `big_step_complexity_inv_gap` |
| §1 (`ex:intro_classif`), §4.1 (`eq:def_test_error`, `eq:def_pop_loss`), App. B (`asmpt:strong_margin_condition_a1`, `asmpt:statistical_optimality_empirical_loss_a4`, `lem:small_hilbert_norm_statistically_optimal`), & App. C (`eq:def_population_covariance`) | [`KernelClassification.lean`](Papers/arxiv_2202_13733/KernelClassification.lean) | `binaryClassifierError`, `binaryTestError`, `rkhsPopLoss`, `rkhsRegPopLoss`, `hilbertPopLoss`, `omegaPos`, `omegaNeg`, `StrongMarginCondition`, `PopOptimumMargin`, `sign_eq_of_norm_sub_lt`, `small_hilbert_norm_zero_test_error`, `small_hilbert_norm_statistically_optimal`, `popCovOp`, `rkhsPopLoss_sub_sInf_eq_populationLoss`, `exists_noisy_two_class_rkhs_witness` |
| §1 (`thm:informal_intro`), §3.1–§3.2 (`asmpt:target`, `thm:main_body`), §3.4 (`eq:sketch_proof_big_lr`, `eq:sketch_proof_small_lr`), §4.2 (`cor:numerical_bound_hilbert_norm`), App. A.4, & App. C (`eq:bound_regression`) | [`MainTheorem.lean`](Papers/arxiv_2202_13733/MainTheorem.lean) | `sketch_big_lr_bound`, `sketch_small_lr_bound`, `sketch_main_bound`, `TargetAccuracyBound`, `cAlpha`, `cAlpha_le_three`, `populationLoss_big_lr_le_sharp`, `populationLoss_big_lr_le`, `populationLoss_small_lr_ge`, `appendix_main_bound_cAlpha`, `benefits_of_large_learning_rates`, `benefits_of_large_learning_rates_stopped`, `benefit_big_step_subspace_id`, `benefit_big_step_hilbert_norm`, `rkhs_excess_risk_big_step_bound`, `exists_intended_domain_main_theorem_witness` |
| Statement-note counterexamples on canonical Hilbert-space, RKHS, and probability-measure carriers | [`ThresholdCounterexamples.lean`](Papers/arxiv_2202_13733/ThresholdCounterexamples.lean), [`ModelCounterexamples.lean`](Papers/arxiv_2202_13733/ModelCounterexamples.lean), [`KernelCounterexamples.lean`](Papers/arxiv_2202_13733/KernelCounterexamples.lean) | `counterexample_paperAlpha1_big_lr`, `counterexample_paperAlpha1_main_thm`, `counterexample_paperAlpha1_hilbert_norm_cor`, `counterexample_ridge_operator_factor`, `counterexample_sketch_level_set_displays`, `counterexample_complexity_log_numerator`, `counterexample_complexity_log_lower_bound`, `counterexample_appendix_c_alpha_gt_two`, `counterexample_appendix_missing_condNum_factor`, `counterexample_rkhs_reg_empirical_loss`, `counterexample_rkhs_low_noise_boundary` |
