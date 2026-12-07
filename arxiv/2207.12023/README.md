# Formalization of `arXiv:2207.12023`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All locations below refer to the compiled LaTeX source `Fast_continuous_time_approaches_for_nonsmooth_convex_optimisation_with_time_scaling_and_Tikhonov_regularisation.tex` (`arXiv:2207.12023`, dated 2022-07-25). None of the main convergence theorems are refuted; every discrepancy below is either a minor proof/parameter-domain adjustment or an incomplete sufficiency summary in Section 5 whose missing side conditions are proved sharp by explicit counterexamples and repaired in Lean 4.

### 1. Domain of `β` (`β > 0` in Section 1 vs. `β = 0` in Section 5)

- **Location**: Section 1 (`line 89`), compared with Section 2 (`lines 279–286`) and Sections 5.2–5.3 (`lines 1258, 1335`).
- **Issue**: Section 1 states `α, β and t₀ > 0`, whereas Section 2 explicitly treats the `β = 0` first-order system (`lines 279–286`) and the polynomial summaries in Sections 5.2–5.3 (`max{1, β ε / 2} ≤ d`) permit `d = 1`, which forces `β = 0` in `\eqref{A_5}` and `\eqref{A_5_5}`.
- **Formalization**: All definitions and main theorems in `Papers.arxiv_2207_12023` (`Defs.lean`, `WellPosedness.lean`, `FastRates.lean`, `FastRatesLittleO.lean`, `StrongConvergence.lean`, `ParameterSettings.lean`) assume the sharp hypothesis `0 ≤ β`.

### 2. Non-strict positivity in the proof of `\eqref{Energy_Pre}`

- **Location**: Section 3, `line 372`.
- **Issue**: The proof states *"By `\eqref{tbt}` one has `b(t) - β/t > 0` for all `t ≥ t₀`"*, whereas `\eqref{tbt}` (`line 318`) only assumes `b(t₀) ≥ β / t₀`. When `b(t₀) = β / t₀`, `b(t₀) - β / t₀ = 0` at `t = t₀`.
- **Formalization**: The convex gradient inequality in `EnergyQLyapunov.lean` (`energyQ_ac_and_ae_deriv_le`) requires only `0 ≤ b(t) - β / t`, which holds on `[t₀, ∞)` under `b(t₀) ≥ β / t₀` and monotonicity of `b`. Strict positivity `0 < b(t) - β / t` holds for `t ≥ max t₀ (2 β / b(t₀))` (and is only needed in the later `Energy_FF_0` estimates).

### 3. Omitted derivation of `\eqref{tbt}` in Theorems `Str_conv` and `Str_conv_1`

- **Location**: Section 4, Theorem `Str_conv` (`line 699`) and Theorem `Str_conv_1` (`line 1049`).
- **Issue**: Both proofs invoke the auxiliary theorems `Str_conv_aux_th` (`line 630`) and `Str_conv_aux_th_0` (`line 962`) without verifying condition `\eqref{tbt}` (`∃ a ≥ 1, b(t₀) ≥ β / t₀ ∧ b(t₀) > 1 / a`) for a parameter `a ≥ 1` simultaneously satisfying `\eqref{A_9}`.
- **Formalization**: When `β = 0`, `\eqref{A_9}` is independent of `a`, so `a' = max a 3` yields `b(t₀) ≥ 1 / 2 > 1 / a'`. When `β > 0`, boundedness of `λ` together with `\eqref{A_3}` (for `α > 3`) or `\eqref{A_3_3}` (for `α = 3`) forces `b` to exceed `1` on a tail `[T, ∞)` (`exists_tail_condTbt_of_condA3` in `StrongConvergenceEnergy.lean` and the tail argument in `strongConv_alpha_eq_three` in `StrongConvergence.lean`).

### 4. Incomplete parameter summaries in Section 5.1 (fast rates)

- **Location**: Section 5.1, `lines 1167–1179`.
- **Issue**: The paper summarizes that `α - 3 > n ≥ 0`, `d > 2`, and `d ≥ β ε / 2` suffice once
  `t₀ ≥ max((β / b)^{1/(n+1)}, (β (α - 2) / (b (α - 3 - n)))^{1/(n+1)})` and `t₀ > 1 / b^{1/n}`.
  Three boundary conditions are omitted:
  1. `1 ≤ t₀` is required when reducing `a β ε² / t^{2d} ≤ 2 d ε / t^{d+1}` (`d > 2`) down to `d ≥ β ε / 2`.
  2. The threshold inequality `t₀ ≥ (β (α - 2) / (b (α - 3 - n)))^{1/(n+1)}` must be strict when `β > 0` to yield `δ > 0` in `\eqref{A_6}`.
  3. The condition `t₀ > 1 / b^{1/n}` is written for `n > 0`; when `n = 0`, `\eqref{tbt}` requires `b > 1 / a` (e.g., `b > 1` for `a = 1`).
- **Counterexamples**:
  - `Papers.arxiv_2207_12023.counterexample_sec51_small_t0` (`ParameterSettings.lean`): `(α, β, b₀, n, ε₀, d, t₀) = (5, 6, 100, 1, 1, 3, 1/2)` satisfies all stated inequalities yet violates `condA9` for every `a ≥ 1`.
  - `Papers.arxiv_2207_12023.counterexample_sec51_boundary_t0` (`ParameterSettings.lean`): `(α, β, b₀, n, ε₀, d, t₀) = (5, 2, 6, 1, 1, 3, 1)` satisfies all stated inequalities (with equality at `t₀ = 1`) yet violates `condA6`.
- **Formalization**: `polynomial_fastRates_explicit_t0` and `polynomial_fastRates_exists_t0` (`ParameterSettings.lean`).

### 5. Incomplete parameter summary in Section 5.2 (`α > 3` strong convergence)

- **Location**: Section 5.2, `lines 1252–1262`.
- **Issue**: For `b(t) = b₀ t^n` and `ε(t) = ε₀ / t^d` (written `b t^n` and `ε / t^d` in Section 5, with `b₀, ε₀ > 0`), the summary claims that bounded `λ`, `0 ≤ n ≤ (α - 3) / 3` with `α > 3`, and `max{1, β ε / 2} ≤ d ≤ 2` suffice for an appropriate choice of `t₀`. Regardless of `t₀ > 0`, three side conditions are missing:
  1. When `d = 1`, `β = 0` is mandatory (otherwise `\eqref{A_5}` fails).
  2. When `d = 2`, `\eqref{A_2}` becomes `2 α (α - 3) - 9 ε₀ + 6 α β ≤ 0`, independent of `t₀`.
  3. When `n = 0` (`b(t) ≡ b₀`), `1 / 2 ≤ b₀` (and `1 < b₀` if `β > 0`) is required independently of `t₀`.
- **Counterexamples**:
  - `Papers.arxiv_2207_12023.counterexample_sec52_d_eq_one` (`ParameterSettings.lean`): `(α, β, n, ε₀, d) = (6, 1, 0, 1, 1)` violates `condA5` for every `t₀ > 0`.
  - `Papers.arxiv_2207_12023.counterexample_sec52_d_eq_two_small_eps` (`ParameterSettings.lean`): `(α, β, ε₀, d) = (6, 1, 2, 2)` violates `condA2` for every `t₀ > 0`.
  - `Papers.arxiv_2207_12023.counterexample_sec52_n_eq_zero_small_b` (`ParameterSettings.lean`): `(α, β, b₀, n, ε₀, d) = (4, 0, 1 / 4, 0, 1, 2)` satisfies all stated inequalities and `d = 2` compatibility yet violates `1 / 2 + β / t₀ ≤ b(t₀)` for every `t₀ > 0`.
  - `Papers.arxiv_2207_12023.counterexample_sec52_n_eq_zero_b_le_one` (`ParameterSettings.lean`): `(α, β, b₀, n, ε₀, d) = (4, 1 / 2, 1, 0, 3, 2)` with `λ(t) ≡ 1` satisfies all stated inequalities, `1 / 2 ≤ b₀`, and `d = 2` compatibility yet violates `condA3` for every `t₀ > 0`.
- **Formalization**: `polynomial_strongConv_exists_t0` (`ParameterSettings.lean`).

### 6. Incomplete parameter summary in Section 5.3 (`α = 3` strong convergence)

- **Location**: Section 5.3, `lines 1329–1339`.
- **Issue**: The summary states `b ≥ 1`, bounded `λ`, and `max{1, β ε / 2} ≤ d < 2` suffice for an appropriate `t₀`. Regardless of `t₀ > 0`, two side conditions are missing:
  1. When `d = 1`, `β = 0` is mandatory (otherwise `\eqref{A_5_5}` fails).
  2. When `β > 0`, `b > 1` is mandatory (at `b = 1` with constant `λ`, `\eqref{A_3_3}` simplifies to `2 β² + β ≤ 0`, which is false).
- **Counterexamples**:
  - `Papers.arxiv_2207_12023.counterexample_sec53_d_eq_one` (`ParameterSettings.lean`): `(β, bVal, ε₀, d) = (1, 2, 1, 1)` violates `condA5_5` for every `t₀ > 0`.
  - `Papers.arxiv_2207_12023.counterexample_sec53_b_eq_one` (`ParameterSettings.lean`): `(β, bVal) = (1, 1)` with `λ(t) ≡ 1` violates `condA3_3` for every `t₀ > 0`.
- **Formalization**: `polynomial_strongConv_alpha_eq_three_exists_t0` (`ParameterSettings.lean`).

## Source & Attribution

- **Title**: *A fast continuous time approach for non-smooth convex optimization with time scaling and Tikhonov regularization*
- **Author(s)**: Robert Ernö Csetnek, Mikhail A. Karapetyants
- **Copyright**: Copyright © 2022 Robert Ernö Csetnek, Mikhail A. Karapetyants (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12023 (`arXiv:2207.12023v3`, dated 2022-07-25); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all mathematical definitions, constructions, lemmas, theorems, parameter analyses, and Section 6 example objectives** from the compiled TeX source (`arXiv:2207.12023`) inside `namespace Papers.arxiv_2207_12023`, built directly on canonical real Hilbert-space, Moreau–Yosida, weak-topology, and Carathéodory ODE carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

- **Section 6 plots**: Figures 1–6 in Section 6 (`FV*.jpg`, `Gradient*.jpg`, `No_tikhonov*.jpg`, `Tikhonov*.jpg`, `Several_Tikhonov_s.jpg`) are illustrative numerical plots rather than theorem claims; their underlying objective functionals and parameter regimes are formalized in `Examples.lean`, alongside an explicit infinite-dimensional witness on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`.
- **Formalization notes & adjusted formulations**: Eight concrete boundary/parameter counterexamples and three minor proof/statement discrepancies verified against the compiled paper are documented in `## Formalization Notes` and formalized with adjusted formulations in `ParameterSettings.lean` and the main convergence modules.

## Module Map

Root entry module: [`Papers/arxiv_2207_12023.lean`](Papers/arxiv_2207_12023/)

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2207_12023/Defs.lean) | Sections 1–4 | `argminSet`, `optimalValue`, `minNormMinimizer`, `moreauGrad`, `tikhonovPhi`, `tikhonovMinimizer`, `IsStrongGlobalSolution`, `energyQ`, `psiQ`, `energyPQ`, `condA0`, `condA6_0`, `condA9`, `condIntT`, `condTbt`, `condA6`, `condIntT0`, `condA10`, `condA2`, `condA3`, `condA5`, `condA2_2`, `condA3_3`, `condA5_5` |
| [`MoreauTikhonov.lean`](Papers/arxiv_2207_12023/MoreauTikhonov.lean) | Section 1 (`\eqref{Moreau_lambda_deriv}`), Section 2 (`L_0`, `\eqref{FOOC}`, `\eqref{T_0}`, `\eqref{T_1}`), Appendix (`L_1`–`L_3`) | `exists_tendsto_of_ae_deriv_le_integrableOn`, `tendsto_of_add_div_mul_deriv_tendsto`, `tendsto_div_mul_integral_mul_zero`, `proximalMap_moreauEnvelope`, `moreauEnvelope_moreauEnvelope`, `hasFDerivAt_moreauEnvelope_uncurry`, `hasDerivAt_moreauEnvelope_comp`, `moreauGrad_tikhonovMinimizer_add_smul_eq_zero`, `norm_tikhonovMinimizer_le`, `tendsto_tikhonovMinimizer` |
| [`WellPosedness.lean`](Papers/arxiv_2207_12023/WellPosedness.lean) | Section 2 (first-order systems & well-posedness) | `hilbert_ae_hasDerivAt_of_norm_sub_le_integral`, `moreauGrad_comp_absolutelyContinuous_and_ae_hasDerivAt`, `IsFirstOrderSolutionZ`, `IsFirstOrderSolutionY`, `IsFirstOrderSolutionZero`, `isStrongGlobalSolution_iff_firstOrderZ`, `isStrongGlobalSolution_iff_firstOrderY`, `isStrongGlobalSolution_iff_firstOrderZero`, `existsUnique_strongGlobalSolution` |
| [`EnergyQLyapunov.lean`](Papers/arxiv_2207_12023/EnergyQLyapunov.lean) | Section 3 (`\eqref{Energy_0}`, `\eqref{Energy_Pre}`) | `isStrongGlobalSolution_derivWithin`, `isStrongGlobalSolution_mono_start`, `energyQ_ac_and_ae_deriv_le`, `energyQ_bddBelow_on`, `condA6_imp_condA6_0` |
| [`FastRates.lean`](Papers/arxiv_2207_12023/FastRates.lean) | Section 3 (`Th_0`) | `tendsto_t_mul_moreauEnvelope_sub_zero`, `fastRates_bigO_and_integrability`, `exists_tendsto_energyQ`, `fastRates_extra_integrability` |
| [`FastRatesLittleO.lean`](Papers/arxiv_2207_12023/FastRatesLittleO.lean) | Section 3 (`Th_1`, `\eqref{3}`, `\eqref{Rates}`) | `exists_tendsto_norm_sub_and_inner`, `fastRates_littleO` |
| [`StrongConvergenceEnergy.lean`](Papers/arxiv_2207_12023/StrongConvergenceEnergy.lean) | Section 4 (`Str_conv_aux_th`, `\eqref{Energy}`, Cases I–III) | `strongConv_aux_gt_three`, `exists_tail_condTbt_of_condA3`, `energyPQ_ac_and_ae_deriv_le`, `energyPQ_lower_bound`, `strongConv_caseI_of_energyPQ`, `strongConv_of_prox_and_caseI` |
| [`StrongConvergence.lean`](Papers/arxiv_2207_12023/StrongConvergence.lean) | Section 4 (`Str_conv`, `Str_conv_aux_th_0`, `Str_conv_1`) | `tendsto_zero_of_antitoneOn_integrableOn_div`, `strongConv_gt_three`, `strongConv_aux_alpha_eq_three`, `strongConv_alpha_eq_three` |
| [`ParameterSettings.lean`](Papers/arxiv_2207_12023/ParameterSettings.lean) | Section 4 (Remark 2), Sections 5.1–5.3 | `not_condIntT_and_condA2`, `not_condIntT_and_condA2_2`, `polynomial_fastRates_explicit_t0`, `polynomial_fastRates_exists_t0`, `polynomial_strongConv_exists_t0`, `polynomial_strongConv_alpha_eq_three_exists_t0`, `counterexample_sec51_small_t0`, `counterexample_sec51_boundary_t0`, `counterexample_sec52_d_eq_one`, `counterexample_sec52_d_eq_two_small_eps`, `counterexample_sec52_n_eq_zero_small_b`, `counterexample_sec52_n_eq_zero_b_le_one`, `counterexample_sec53_d_eq_one`, `counterexample_sec53_b_eq_one` |
| [`Examples.lean`](Papers/arxiv_2207_12023/Examples.lean) | Sections 6.1–6.2 & infinite-dimensional witness | `phiEx1`, `sec6_1_fastRates_witness`, `normExcess`, `phiEx2`, `sec6_2_strongConv_gt_three_witness`, `sec6_2_strongConv_alpha_eq_three_witness`, `not_finiteDimensional_l2`, `l2_normExcess_joint_witness` |
