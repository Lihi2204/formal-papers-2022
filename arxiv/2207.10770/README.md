# Quantum search in sets with prior knowledge (`arXiv:2207.10770`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quantum search in sets with prior knowledge*
- **Author(s)**: Umut Çalıkyılmaz, Sadi Turgut
- **Copyright**: Copyright © 2022 Umut Çalıkyılmaz, Sadi Turgut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.10770 (`arXiv:2207.10770v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0) for the Lean 4 formalization code.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the analytical framework and theorems of Umut Çalıkyılmaz and Sadi Turgut, *"Quantum search in sets with prior knowledge"* (`arXiv:2207.10770v1`, `main.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2207_10770`.

- **Analytical coverage**: Every analytical definition, derivation, constraint equation, Lagrange-multiplier optimality condition, transcendental inversion property, distribution discretization, variance formula, permutation-invariance statement, and qualitative improvement claim from Sections I–V (`main.tex:80-365`) is formalized and proved with zero `sorry`.
- **Numerical simulation scope**: Table I, Eq. (23) (`E ≈ 1.267 √σ`), and Figure 1 in Section IV.2 (`main.tex:271-356`) report Newton–Raphson numerical estimates at `N = 10⁶`, `n = 10` (deferring the numerical solver details to Ref. [13]). Those empirical numerical tables and plot fits are not analytical theorems in the source and are therefore not claimed as formal numerical certificates; instead, we prove the underlying analytical results: exact discretization Eq. (22), exact closed forms and normalizations for all three distribution families, exact continuous power-law and discrete uniform variances, exact permutation invariance, unique transcendental `sin(2θ)/(2θ)` inversion, the exact global 2-step uniform optimum (`uniformTwoStepFactor * √N`), the exact `(K + 1)`-step and infinite-horizon uniform repeated-Grover optimum (`uniformLimitFactor * √N ∈ (0.690 √N, 0.6901 √N)` matching Ref. [11] and Table I `0.690`), and strict analytical improvement for every non-uniform prior distribution over exact Grover, every `(K + 1)`-step uniform optimum, and the infinite-horizon uniform repeated-Grover bound.

## Module Structure & Upstream Reuse

The formalization builds on canonical upstream Hilbert-space, quantum-measurement, Grover, and calculus libraries:
- `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.measure`)
- `CslibFrontier.Computability.QueryComplexity.Quantum.Grover` (`Cslib.Quantum.groverAngle`, `Cslib.Quantum.regProb_run_grover`, `Cslib.Quantum.grover_success`)
- `Mathlib.Analysis.InnerProductSpace.Projection.Reflection` (`Submodule.reflection`)
- `Mathlib.Analysis.Calculus.LagrangeMultipliers` (`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`)

| Module | Source section (`main.tex`) | Key contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2207_10770/Defs.lean` | §§II–III (`L117-252`) | `initialState`, `nonSolutionState`, `oracleOp`, `reflectionOp`, `groverIterate`, `stepSuccessProb`, `expectedIters`, `modExpectedIters`, `constraintDefect`, `literalLagrangian`, `repairedLagrangian`, `SatisfiesOptimalityConditions` |
| `Papers/arxiv_2207_10770/QuantumStep.lean` | §II.1 (`L110-168`) | Non-solution decomposition, Footnote 1 unitary conjugation, 2D invariant plane rotation, Eqs. (5)–(9) Born probabilities (`sin² θ_i`, `cos² θ_i`), and `Cslib.Quantum.grover_success` bridge |
| `Papers/arxiv_2207_10770/ExpectedIterations.lean` | §§II.2–II.4 (`L169-218`) | Finite- and infinite-horizon stopping-time expectations (Eqs. (10)–(13)), step-budget monotonicity, linearized constraint Eq. (15), and exact trigonometric lower bound |
| `Papers/arxiv_2207_10770/Optimality.lean` | §III, §IV.1 (`L219-262`) | Fréchet derivatives, LICQ + Mathlib Lagrange-multiplier theorem (`localExtr_satisfiesOptimalityConditions`), partial-derivative characterizations, compiling counterexamples for Eqs. (16) and (19), and unique `sin(2θ)/(2θ)` inversion |
| `Papers/arxiv_2207_10770/DistributionsAndImprovement.lean` | §IV, Abstract, §V (`L81,256-365`) | Permutation invariance, Eq. (22) discretization and power-law / exponential / half-normal normalizations, exact variances, exact 2-step uniform global minimum (`uniform_twoStep_global_min`), Section III non-vacuity witness, and 2-step strict improvement theorems (`exists_feasible_lt_grover`, `exists_feasible_lt_uniform_opt_of_nonuniform`) |
| `Papers/arxiv_2207_10770/UniformOptimumAndImprovement.lean` | §I, §IV, Abstract, §V (`L81,100,285,304-306,362`) | Transcendental fixed point (`uniformLimitAngle`, `uniformLimitFactor ∈ (0.690, 0.6901)`), recursive `(K + 1)`-step uniform optimum (`uniformOptFactor`, `tendsto_uniformOptFactor`), finite- and infinite-horizon uniform global bounds (`uniform_kStep_uniformInit_min`, `uniform_infHorizon_uniformInit_min`, `uniform_infHorizon_uniformInit_achievable`), and strict improvement for every non-uniform prior over every `(K + 1)`-step uniform optimum (`exists_feasible_lt_uniformOptFactor_of_nonuniform`) and over the infinite-horizon Ref. [11] bound (`exists_feasible_lt_uniformLimit_of_nonuniform`) |

## Statement Mapping to the Source Paper (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2207_10770` |
| :--- | :--- |
| Eq. (1) (`L117`) | `initialState`, `norm_initialState_eq_one` |
| Eq. (2) (`L124`) | `nonSolutionState`, `norm_nonSolutionState_eq_one`, `initialState_eq_decomp` |
| Eqs. (3)–(4) & Footnote 1 (`L129-135`) | `oracleOp`, `reflectionOp`, `oracleOp_apply`, `reflectionOp_apply`, `reflectionOp_conj_of_prepare` |
| 2D plane rotation & Eqs. (5)–(7) (`L137-150,167`) | `initialAngle_eq_arcsin_norm_inner`, `groverIterate_apply_plane`, `groverIterate_pow_initialState`, `amplitude_eq_sin_finalAngle_div` |
| Eqs. (8)–(9) (`L153-166`) | `stepSuccessProb_eq_sin_sq`, `stepFailProb_eq_cos_sq`, `measure_groverIterate_pow_apply`, `uniform_grover_success_baseline` |
| Eqs. (10)–(12) (`L173-190`) | `failPrefixProb_zero`, `sum_cumulativeIters_mul_hitProb`, `hasSum_cumulativeIters_mul_hitProb_eq_expectedItersAt`, `sum_prior_cumulative_eq_expectedIters` |
| Eq. (13) (`L196-202,260`) | `sum_modCumulativeIters_mul_modHitProb_eq_modExpectedItersAt`, `expected_modStoppingCost_eq_modExpectedIters`, `modExpectedIters_embed`, `isFeasibleConfig_embed` |
| Eqs. (14)–(15) (`L209-216`) | `sum_sq_eq_four_mul_sq_of_linearized`, `isFeasibleConfig_of_linearized`, `sum_sin_sq_finalAngle_div_eq_one`, `four_mul_sq_le_sum_finalAngle_sq` |
| Eqs. (16)–(21) (`L224-252`) | `localExtr_satisfiesOptimalityConditions`, `repairedLagrangian_stationary_iff_optimalityConditions`, `literalLagrangian_stationary_iff_neg_optimalityConditions`, `optimality_nonvacuity_witness` |
| Transcendental inversion (`L262`) | `sum_modFailPrefixProbWithout_eq_mul_remainingCost`, `opt_theta_sinc_eq`, `strictAntiOn_sinc`, `existsUnique_angle_of_sinc` |
| Eq. (22) & densities (`L266-273`) | `sum_discretizeDensity_eq_one`, `discretizeDensity_powerLaw`, `discretizeDensity_exp`, `integral_halfNormalDensity_eq_one`, `variance_powerLawDensity`, `discreteVariance_uniform`, `discretizeDensity_symm_rev` |
| Permutation invariance (`L269,358,362`) | `isFeasibleConfig_comp_perm`, `modExpectedIters_comp_perm`, `expectedIters_comp_perm`, `achievableModExpectedIters_comp_perm`, `sInf_achievableModExpectedIters_comp_perm` |
| Uniform repeated Grover bound (`L100,285,304`) | `uniform_twoStep_global_min`, `uniformLimitAngle`, `uniformLimitFactor_bounds`, `uniformOptFactor`, `tendsto_uniformOptFactor`, `uniform_kStep_uniformInit_min`, `uniform_infHorizon_uniformInit_min`, `uniform_infHorizon_uniformInit_achievable` |
| Improvement over Grover & uniform search (`L81,304-306,362`) | `exists_feasible_lt_grover`, `exists_feasible_lt_uniform_opt_of_nonuniform`, `exists_feasible_lt_uniformOptFactor_of_nonuniform`, `exists_feasible_lt_uniformLimit_of_nonuniform` |

## Formalization Notes

During formalization of `arXiv:2207.10770v1` (`main.tex`), minor statement discrepancies were identified and resolved under standard Lean axioms:

1. **Upper summation limit in Eq. (1) (`main.tex:117`)**:
   Eq. (1) prints `∑_{i=0}^N c_i^{(j)} |i⟩`, whereas the surrounding text (`main.tex:120`) specifies that `N` is the number of elements in the search space and all subsequent sums (`main.tex:189,200,214,266`) index `i = 0, ..., N - 1`. In accordance with the `N`-element Hilbert space `EuclideanSpace ℂ (Fin N)`, `initialState` sums over `Fin N` (`0 ≤ i < N`).

2. **Sign convention between the Lagrangian Eq. (16) (`main.tex:224`) and optimality Eqs. (19) & (21) (`main.tex:242,250`)**:
   With the literal sign in Eq. (16), `L_lit = E - ∑_{j=1}^{n-1} λ^{(j)} Γ^{(j)}` where `Γ^{(j)} = ∑_i (θ_i^{(j)})² - 4 (m^{(j)})²` (`main.tex:230`), differentiation yields `∂L_lit / ∂m^{(j)} = ∑_i p_i ∏_{k<j} cos² θ_i^{(k)} + 8 λ^{(j)} m^{(j)}` and `∂L_lit / ∂θ_i^{(ℓ)} = -2 p_i cos θ_i^{(ℓ)} sin θ_i^{(ℓ)} ∑_{j>ℓ} m^{(j)} ∏_{k<j, k≠ℓ} cos² θ_i^{(k)} - 2 λ^{(ℓ)} θ_i^{(ℓ)}`. Setting these to zero gives `-8 λ^{(j)*} m^{(j)*}` and `-λ^{(ℓ)*} θ_i^{(ℓ)*}` rather than `+8 λ^{(j)*} m^{(j)*}` and `+λ^{(ℓ)*} θ_i^{(ℓ)*}`. In particular, at the first step `j = 1`, any stationary point of `L_lit` for a probability distribution `p` satisfies `8 λ^{(1)*} m^{(1)*} = -1 ≠ 1` (`Papers.arxiv_2207_10770.literalLagrangian_stationarity_refutes_opt1_sign`, with an explicit `N = 2, n = 2` stationary witness in `Papers.arxiv_2207_10770.literalLagrangian_sign_counterexample_concrete`). Replacing the minus sign in Eq. (16) by a plus sign (`repairedLagrangian`, equivalently replacing `λ^{(j)}` by `-λ^{(j)}`) restores exact equivalence with Eqs. (19)–(21) with positive multipliers (`repairedLagrangian_stationary_iff_optimalityConditions`, `localExtr_satisfiesOptimalityConditions`).

3. **Product-index typo in Eq. (19) (`main.tex:242`)**:
   Eq. (19) prints `∑_{i=0}^{N-1} p_i ∏_{k=1}^{j-1} cos² θ_i^{(j)*} = 8 λ^{(j)*} m^{(j)*}`, using superscript `(j)*` instead of `(k)*` inside the product (unlike Eq. (13) at `main.tex:200` and Eq. (16) at `main.tex:224`). The theorem `Papers.arxiv_2207_10770.stationary_point_refutes_literal_opt1_index` exhibits an explicit non-degenerate stationary point of `repairedLagrangian` for `N = 2, n = 3` (`m^{(3)} = (π/4)√2`, uniform `p`) with strictly positive `m*, θ*, λ*` satisfying all three repaired optimality conditions (`SatisfiesOptimalityConditions`) for which `cos² θ_i^{(2)*} < cos² θ_i^{(1)*}`, so the literal formula `SatisfiesLiteralOpt1` fails. Replacing `θ_i^{(j)*}` by `θ_i^{(k)*}` yields the exact necessary condition `opt_m` proved in `localExtr_satisfiesOptimalityConditions`.
