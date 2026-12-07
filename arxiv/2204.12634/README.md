# Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners (`arXiv:2204.12634`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Peter A. Fisher and Anuradha M. Annaswamy, *Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners* (`arXiv:2204.12634`, math.OC, submitted 2022-04-26).

All declarations live in `namespace Papers.arxiv_2204_12634` and are verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

## Source & Attribution

- **Title**: *Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners*
- **Author(s)**: Peter A. Fisher, Anuradha M. Annaswamy
- **Copyright**: Copyright © 2022 Peter A. Fisher, Anuradha M. Annaswamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12634 (`arXiv:2204.12634v3`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Formalized claims**: Every mathematical definition, assumption, algorithm, lemma, proposition, and theorem in Sections 2–5 and Appendices A–E of the compiled source (`main.tex`):
  - Problem setting and error models (`asn:plant_assumptions`, `asn:matching_condition`, `alg:adaptive_control`, `eqn:plant_rearranged`, `eqn:error_model_2`, `eqn:error_model_1`, `eqn:error_model_2_1`).
  - Discrete Lyapunov characterization (`pro:dlyap`) and quadratic regressor bound (`lem:phi_O_x`).
  - Convexity and `1`-smoothness of the normalized loss `f̄_k` (`4_gd_adaptive_control.tex`).
  - Normalized gradient descent stability (`pro:gd_Lyapunov`, `thm:gd_error_bounded`, Appendices A–B).
  - High-Order Tuner adaptive law (`alg:high_order_tuner`), Nesterov reduction (`eqn:nesterov`), Lyapunov descent (`pro:ht_Lyapunov`), and closed-loop tracking (`thm:ht_error_bounded`, Appendices C–D).
  - Extended allowable hyperparameter region (`e_appendix.tex`, `eqn:ht_Lyapunov_increment_2`), strictly enlarging the Proposition 3 region as shown in Figure 1 (`fig:ht_allowable_hyperparameters`).
- **Empirical / prose sections**: Section 6 (`6_simulations.tex`) reports Monte Carlo numerical experiments on short-period longitudinal aircraft dynamics (`2000` trials) and Section 7 (`7_conclusions_future_works.tex`) gives conclusions and open directions; neither contains mathematical theorems.
- **Errata & repairs**: Two minor discrepancies in the compiled source (the missing normalization factor in `eqn:nesterov` at `5_ht_adaptive_control.tex:59` and the incomplete sequence dichotomy at `b_appendix.tex:65` / `d_appendix.tex:27`, plus a notation note on `c_appendix.tex:184`) are documented with constructive Lean counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| File | Contents | Key Declarations |
| :--- | :--- | :--- |
| [../arxiv-2204.12634.lean](Papers/arxiv_2204_12634/) | Root export module | Imports all six submodules |
| [Defs.lean](Papers/arxiv_2204_12634/Defs.lean) | Plant/reference maps, control laws, Algorithms 1 & 2 | `plantStep`, `refStep`, `regressor`, `thetaParam`, `predictionError`, `adaptiveControlLoop`, `gdAdaptStep`, `htAdaptStep`, `htAlpha` |
| [ErrorModels.lean](Papers/arxiv_2204_12634/ErrorModels.lean) | Standing assumptions, error models, `pro:dlyap`, `lem:phi_O_x`, loss smoothness | `PlantAssumptions`, `adaptivePredictionError_eq_thetaTilde_mulVec`, `pro_dlyap`, `lem_phi_O_x`, `convexOn_normLossFn`, `isLipschitzGrad_normLossFn` |
| [ClosedLoopStability.lean](Papers/arxiv_2204_12634/ClosedLoopStability.lean) | Shared quadratic Lyapunov state boundedness and convergence engine | `lyapStateV`, `lyapStateV_quadratic_threshold`, `bounded_xp_of_normalized_predictionError_tendsto_zero`, `closedLoop_bounded_and_tendsto_zero`, `b_appendix_disjunction_counterexample`, `concretePlant_assumptions_witness` |
| [GradientDescent.lean](Papers/arxiv_2204_12634/GradientDescent.lean) | Gradient descent Lyapunov and closed-loop tracking proofs | `gdLyapunov`, `gdLyapunov_step_le`, `pro_gd_Lyapunov`, `thm_gd_error_bounded`, `gd_adaptive_control_witness` |
| [HighOrderTuner.lean](Papers/arxiv_2204_12634/HighOrderTuner.lean) | High-Order Tuner Nesterov reduction, `pro:ht_Lyapunov`, `thm:ht_error_bounded` | `ht_nesterov_reduction_normLoss`, `ht_nesterov_unnormalized_counterexample`, `htLyapunov_step_le`, `pro_ht_Lyapunov`, `thm_ht_error_bounded`, `ht_adaptive_control_witness` |
| [Hyperparameters.lean](Papers/arxiv_2204_12634/Hyperparameters.lean) | Appendix E extended hyperparameter region and witness | `htLambda`, `htCoeffA`, `htCoeffB`, `htCoeffC`, `htCoeffD`, `htCoeffCMin`, `htCoeffDMin`, `htLyapunov_step_le_extended`, `thm_ht_error_bounded_extended`, `ht_extended_hyperparameters_witness` |

## Formalization Notes

Formalization notes on Peter A. Fisher and Anuradha M. Annaswamy, *Discrete-Time Adaptive Control of a Class of Nonlinear Systems Using High-Order Tuners* (`arXiv:2204.12634`).

### 1. Normalized Gradient Factor in Nesterov's Algorithm Reduction (`5_ht_adaptive_control.tex:59`)

- **Source passage**: Under constant regressors (`φ_k = φ`), `5_ht_adaptive_control.tex:57-64` states that the High-Order Tuner updates (`eqn:ht_Xi`–`eqn:ht_Theta`) reduce to
  $$\hat{\Theta}_{k+1} = \hat{\Theta}_k + \bar{\beta}(\hat{\Theta}_k - \hat{\Theta}_{k-1}) - \bar{\gamma} \nabla L(\hat{\Theta}_k + \bar{\beta}(\hat{\Theta}_k - \hat{\Theta}_{k-1})) \qquad (\text{eqn:nesterov})$$
  with `β̄ = 1 - β` and `γ̄ = γ β` (`eqn:nesterov_gains`).
- **Discrepancy**: Equations `eqn:ht_Xi`–`eqn:ht_Theta` actually step along the *normalized* gradient `∇f̄ = (1 / N) ∇L`, where `N = max {μ, ‖φ‖²}`. Whenever `N ≠ 1`, using the unnormalized gradient `∇L` with `γ̄ = γ β` does not match `Θ̂_{k+1}`.
- **Counterexample (`HighOrderTuner.lean`)**: `Papers.arxiv_2204_12634.ht_nesterov_unnormalized_counterexample` exhibits a 1-dimensional controllable plant with `p = 1` nonzero nonlinearity (`a₀ ≠ 0`) satisfying Assumption 1 (`asn:plant_assumptions`), nonzero Schur-stable `A_m = [1/2]`, the matching condition (`asn:matching_condition`), bounded reference input, and all Theorem 2 hyperparameter bounds (`μ = 1`, `β = 2/3`, `γ = 1/2`, `α = 1 > 0`) with constant regressor `φ₀ = φ₁ = [2, 0]ᵀ` (`N = 4 ≠ 1`), where `Θ̂₂` has `(0, inl 0)` entry `19/54`, disagreeing with the unnormalized `eqn:nesterov` value `-25/27`.
- **Sharp repair**: Replacing `∇L` by the normalized gradient `∇f̄` (equivalently taking `γ̄ = γ β / N`) yields the exact identity for arbitrary constant regressors in `Papers.arxiv_2204_12634.ht_nesterov_reduction_normLoss`.

### 2. Sequence Dichotomy in Asymptotic Boundedness Proofs (`b_appendix.tex:65`, `d_appendix.tex:27`)

- **Source passage**: In the proofs of Theorem 1 (`b_appendix.tex:61-65`) and Theorem 2 (`d_appendix.tex:27`), the source deduces from
  $$\lim_{k \to \infty} \frac{\|\varepsilon_{k+1}\|^2}{\max\{\mu, C \|x_{pk}\|^2\}} = 0$$
  that either (1) `lim_{k → ∞} ‖ε_k‖ = 0` or (2) `lim_{k → ∞} ‖ε_{k+1}‖ / ‖x_{pk}‖ = 0`.
- **Discrepancy**: For general nonnegative sequences `(‖x_{pk}‖, ‖ε_{k+1}‖)`, this limit-of-quotient hypothesis does not imply that either alternative holds along the full sequence `k → ∞`: `‖x_{pk}‖` can be large on even steps (keeping `‖ε_{k+1}‖ = 1` non-vanishing) and small on odd steps (keeping `‖ε_{k+1}‖ / ‖x_{pk}‖ = 1` non-vanishing).
- **Counterexample (`ClosedLoopStability.lean`)**: `Papers.arxiv_2204_12634.b_appendix_disjunction_counterexample` constructs explicit sequences `xpNorm k` and `epsNorm k` with `μ = C = 1` satisfying `epsNorm k ^ 2 / max μ (C * xpNorm k ^ 2) → 0` while neither `epsNorm k → 0` nor `epsNorm k / xpNorm k → 0`.
- **Repair**: Both Theorem 1 (`thm:gd_error_bounded`) and Theorem 2 (`thm:ht_error_bounded`) hold as stated. Rather than branching on the sequence dichotomy, `Papers.arxiv_2204_12634.bounded_xp_of_normalized_predictionError_tendsto_zero` derives from the same limit a uniform tail bound `‖ε_{k+1}‖ ≤ δ √(μ / C) + δ ‖x_{pk}‖` for sufficiently small `δ > 0`, which yields geometric outer-shell Lyapunov descent for `V_k^x`, uniform boundedness of `‖x_{pk}‖`, and hence `‖ε_{k+1}‖ → 0` and `‖e_k‖ → 0`. (The original `d₁`/`d₂` quadratic threshold derivation from `b_appendix.tex:86-120` is also formalized in `Papers.arxiv_2204_12634.lyapStateV_quadratic_threshold`.)

### 3. Notation Note in Appendix C (`c_appendix.tex:184`)

- **Source passage**: In the intermediate completed-square display at `c_appendix.tex:184`, the second term inside the norm is written as `β (Θ̄_k - Ξ̂_k)ᵀ φ_k`.
- **Formalization note**: Dimensionally, `(Θ̄_k - Ξ̂_k) φ_k ∈ ℝ^m` matches `ε_{k+1} ∈ ℝ^m` and the cross term `φ_kᵀ (Θ̄_k - Ξ̂_k)ᵀ ε_{k+1}` at `c_appendix.tex:177`. Using `(Θ̄_k - Ξ̂_k) φ_k`, every step of the derivation holds verbatim and establishes `eqn:ht_Lyapunov_increment` (`c_appendix.tex:192`) as proved in `Papers.arxiv_2204_12634.htLyapunov_step_le`.
