# Formalization of `arXiv:2204.11525`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Argyrios Deligkas, Michail Fasoulakis, and Evangelos Markakis, *"A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in Bimatrix Games"* (`arXiv:2204.11525v2`), proving every mathematical result and genuine multi-tape Turing-machine polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in Bimatrix Games*
- **Author(s)**: Argyrios Deligkas, Michail Fasoulakis, Evangelos Markakis
- **Copyright**: Copyright © 2022 Argyrios Deligkas, Michail Fasoulakis, Evangelos Markakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11525v2 (`arXiv:2204.11525v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

The formalization builds directly on canonical upstream game-theoretic and complexity-theoretic carriers:

- `CslibFrontier.GameTheory.Bimatrix.Basic` (`Cslib.GameTheory.BimatrixGame`, `IsMixedStrategy`, `payoff₁`, `payoff₂`, `IsBestResponse₁`, `IsBestResponse₂`, `IsPureBestResponse₁`, `IsPureBestResponse₂`, `swap`, `IsNash`)
- `CslibFrontier.GameTheory.Bimatrix.FNP` (`Cslib.GameTheory.BimatrixCode`, `StrategyPair`, `encBimatrix`, `encWitness`, `clearScale`, `scaledEntry`, `toGame`, `strategyVec`)
- `CslibFrontier.Computability.Machines.Turing.MultiTape.*` and `CslibFrontier.Computability.PolyTime.Int.*` (`Turing.MultiTapeTM.ComputableInPolyTime`, `encUnary`, `encIntBin`, `encRat`, `encList`, `encPair`, `encIntTable`, `rowEntry`, `tabulateTable`, `ListMatrix.dotProduct`)

All formalization declarations live inside `namespace Papers.arxiv_2204_11525` across the modules under `Papers/arxiv_2204_11525/`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2204_11525/Defs.lean` | `[0, 1]`-normalization (`IsNormalized`), regrets (`rowRegret`, `colRegret`, `maxRegret`), `IsApproxNash`, primal/dual Tsaknakis–Spirakis LPs (`PrimalFeasibleOn`, `DualFeasibleOn`, `IsPrimalOptimal`, `IsDualOptimal`), `IsDeltaStationary`, `StationaryDualData` (with `.swap` and `.mono`), and auxiliary parameters (`lambdaParam`, `muParam`, `tRow`, `vRow`, `muHat`, `tCol`, `vCol`, `lambdaHat`). |
| `Papers/arxiv_2204_11525/TsaknakisSpirakis.lean` | `exists_regretEqualization`, LP strong duality (`exists_primal_dual_optimal`), `fact_lambda_mu_bounds`, `stationary_bound_of_dualOptimal`, `maxRegret_le_min_mul_add`, `lemma_TS_lambda_mu_bound`, `corollary_lambda_mu`, `lemma_TS_good_cases`, `ts_strategy_construction_case4`, `ts_strategy_construction_case5`, `repaired_descent_step_decrease`, and formal counterexamples (`exact_descent_step_can_increase_regret`, `counterexample_TS_lambda_mu_bound_neg`, `ts_constant_gt_03393`). |
| `Papers/arxiv_2204_11525/ImprovedStrategy.lean` | Section 4 lemmas (`lemma_rwz_bound`, `corollary_vvar_rvar_bounds`, `lemma_stationary_bounds`, `lemma_stationary_hatm_1`, `lemma_stationary_hatm2`, `lemma_case4_1_payoffs`, `lemma_case4_1_approx_nash`, `lemma_regrets_w_yHat`, `lemma_bound_w_mix_yHat_z`, `lemma_4_2_approx`, `lemma_4_2`, `improved_strategy_construction_approx`, `improved_strategy_construction_exact`), non-vacuity witness (`nonvacuity_stationaryDualData`), and genuine-game Lemma 3 counterexample (`counterexample_TS_lambda_mu_bound_game`). |
| `Papers/arxiv_2204_11525/IntMatrix.lean` | `IsNormalizedCode`, `isNormalizedB`, integer denominator clearing (`clearMatA`, `clearMatB`), integer matrix operations, and real-cast bridges. |
| `Papers/arxiv_2204_11525/SaddleSolver.lean` | Masked integer-grid Rounded Regret Matching solver (`solveSaddleInt`), quadratic potential invariant (`solveSaddleInt_iter_inv`), and regret bound (`solveSaddleInt_regret_bound`). |
| `Papers/arxiv_2204_11525/SaddleBridge.lean` | Parameter construction (`mkSaddleParam`), integer regret numerator (`gridMaxRegretInt`), and real primal/dual transfer (`solveSaddleInt_primal_dual`). |
| `Papers/arxiv_2204_11525/Descent.lean` | Executable rounded outer descent (`runDescent`), grid rounding (`roundStep`), `ℓ¹`-perturbation bound (`maxRegret_l1_perturb`), reachable-prefix invariant (`descent_iter_inv`), and stationary dual certification (`runDescent_spec`). |
| `Papers/arxiv_2204_11525/Algorithm.lean` | Exact integer-scaled rational Improved Strategy-construction Phase (`improvedStrategyScaled`, `computeApproxNash`, `computeApproxNashFor`), full correctness (`computeApproxNash_correct`, `computeApproxNashFor_correct`), and normalized code witness (`nonvacuity_isNormalizedCode`). |
| `Papers/arxiv_2204_11525/BitSizeBounds.lean` | Arithmetic bit-length invariants (`saddleDualDist_size_le`, `saddleStep_size_invariant`, `bimatrix_rows_le_enc`, `bimatrix_cols_le_enc`, `natAbs_size_descentGridL_le`, `natAbs_size_TK_le`) supporting the polynomial-time loop proofs. |
| `Papers/arxiv_2204_11525/Complexity.lean` | Multi-tape Turing-machine `ComputableInPolyTime` proofs for `solveSaddleInt`, `runDescent`, `runDescentPairs` (`theorem_descent_phase`, `theorem_descent_phase_for`), `computeApproxNash` (`theorem_main_uniform`), `computeApproxNashFor` (`theorem_main` for real `δ > 0`), and `theorem_TS08` (for real `δ > 0`). |

## Claim-by-Claim Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2204_11525` |
| :--- | :--- |
| Preliminaries: normalized bimatrix games, mixed strategies, payoffs, pure BRs, regrets, `ε`-NE (`main.tex:140–156`) | `IsNormalized`, `IsMixedStrategy`, `maxRowPayoff`, `maxColPayoff`, `rowRegret`, `colRegret`, `maxRegret`, `IsApproxNash`, `isApproxNash_zero_iff` |
| `RegretEqualization` box (`main.tex:172–185`) | `exists_regretEqualization` |
| `Primal(x, y)` and `Dual(x, y)` LPs (`main.tex:190–197`, `228–243`) | `PrimalFeasibleOn`, `PrimalFeasible`, `DualFeasibleOn`, `DualFeasible`, `IsPrimalOptimal`, `IsDualOptimal`, `primal_weak_duality`, `exists_primal_dual_optimal` |
| Lemma 1 — Descent Phase (`main.tex:206–208`) & Descent box (`main.tex:210–223`) | `runDescent`, `runDescent_spec`, `runDescentPairs`, `theorem_descent_phase`, `theorem_descent_phase_for`, `repaired_descent_step_decrease`, `exact_descent_step_can_increase_regret` (see Formalization Notes) |
| Dual strategies `w, z` and parameters `λ, μ` (`main.tex:246–259`) | `dualRowStrategy`, `dualColStrategy`, `lambdaParam`, `muParam`, `extractRowDual`, `extractColDual` |
| Fact: `λ ≤ 1`, `μ ≤ 1`, `R(w, z) ≥ λ`, `C(w, z) ≥ μ` (`main.tex:260–261`) | `fact_lambda_mu_bounds` |
| Theorem 1 / TS08: poly-time `(0.3393 + δ)`-NE (`main.tex:278–280`) & TS Strategy-construction box (`main.tex:265–276`) | `ts_case4_algebraic_bound`, `ts_strategy_construction_case4`, `ts_strategy_construction_case5`, `ts_constant_gt_03393`, `theorem_TS08` |
| Lemma 2 (`main.tex:290–298`) | `stationary_bound_of_dualOptimal`, `StationaryDualData.ofDualOptimal` |
| Lemma 3 (`main.tex:323–326`) | `maxRegret_le_min_mul_add`, `lemma_TS_lambda_mu_bound`, `counterexample_TS_lambda_mu_bound_neg`, `counterexample_TS_lambda_mu_bound_game` (see Formalization Notes) |
| Corollary 1 (`main.tex:340–343`) | `corollary_lambda_mu` |
| Lemma 4 (`main.tex:353–356`) | `lemma_TS_good_cases` |
| Improved Strategy-construction Phase (`main.tex:379–414`) & Theorem 2 (`main.tex:425–427`) | `improvedStrategyConstruction`, `improved_strategy_construction_approx`, `improved_strategy_construction_exact`, `computeApproxNash`, `computeApproxNash_correct`, `computeApproxNashFor`, `computeApproxNashFor_correct`, `theorem_main_uniform`, `theorem_main` |
| Lemma 5 (`main.tex:437–440`) | `lemma_rwz_bound` |
| Corollary 2 (`main.tex:449–452`) | `corollary_vvar_rvar_bounds` |
| Lemma 6 (`main.tex:462–465`) | `lemma_stationary_bounds` |
| Lemma 7 (`main.tex:471–474`) | `lemma_stationary_hatm_1` |
| Lemma 8 (`main.tex:481–484`) | `lemma_stationary_hatm2` |
| Lemma 9 — Case 4.1 payoffs (`main.tex:495–497`) | `lemma_case4_1_payoffs` |
| Lemma 10 — Case 4.1 equilibrium guarantee (`main.tex:519–521`) | `lemma_case4_1_approx_nash` |
| Lemma 11 (`main.tex:530–533`) | `lemma_regrets_w_yHat` |
| Lemma 12 (`main.tex:541–544`) | `lemma_bound_w_mix_yHat_z` |
| Lemma 13 — Subcases 4.2(i)–(iii) (`main.tex:574–577`) | `lemma_4_2_approx`, `lemma_4_2` |

## Formalization Notes

During formalization of `arXiv:2204.11525v2`, three minor presentation discrepancies in `main.tex` were identified, formally witnessed under standard Lean axioms, and repaired without weakening any downstream result:

1. **Exact-BR fixed-step Descent Phase (`main.tex:210–223`, Lemma 1)**: The summarized Descent Phase box updates `(x, y)` toward a solution `(x', y')` of the exact best-response primal LP `Primal(x, y)` using the fixed step size `ε = δ / (δ + 2)`. Because a pure strategy that is nearly (but not strictly) a best response at `(x, y)` is absent from `B_r(y)` and `B_c(x)`, moving by a fixed step `ε` can increase its regret above the starting value `g(x, y)`. The theorem `Papers.arxiv_2204_11525.exact_descent_step_can_increase_regret` gives an explicit `3 × 3` normalized bimatrix game, an equalized starting profile `(x, y)`, and a feasible primal solution `(x', y', γ)` with `γ - g(x, y) < -δ` where the exact-BR fixed step strictly increases `maxRegret`. Following the `ρ`-active-set variant of Tsaknakis–Spirakis (2008), `repaired_descent_step_decrease`, `runDescent`, `theorem_descent_phase`, and `theorem_descent_phase_for` include all `ρ`-approximate best responses (`ρ = 1 / (12 * s)`) in the active set and bound the step size accordingly. Every Section 4 lemma is proved in full generality for `ρ ∈ [0, 1/12]` (`improved_strategy_construction_approx`), yielding the exact `(1/3 + δ)`-NE polynomial-time guarantee for every real `δ > 0` in `theorem_main`.

2. **Positivity hypotheses in Lemma 3 (`main.tex:323–326`)**: The statement of Lemma 3 omits `λ > 0` and `μ > 0` before writing `min {P * λ, (1 - P) * μ} ≤ (λ * μ) / (λ + μ) ≤ (λ + μ) / 4`. When `λ` or `μ` is negative (with `λ + μ > 0`), both the intermediate inequality `min {P * λ, (1 - P) * μ} ≤ (λ * μ) / (λ + μ)` and the overall bound `g(x_s, y_s) ≤ (λ * μ) / (λ + μ) + δ` can fail even on genuine `δ`-stationary profiles of normalized bimatrix games. `Papers.arxiv_2204_11525.counterexample_TS_lambda_mu_bound_game` constructs an explicit `2 × 2` normalized game with equalized regrets, a `δ`-stationary profile (`δ = 1/5 < 1/3`), and an optimal dual solution (`λ = -1/10`, `μ = 1/5`, `λ + μ > 0`) violating both bounds, complementing the scalar counterexample `counterexample_TS_lambda_mu_bound_neg`. Immediately afterward, Corollary 1 (`corollary_lambda_mu`) handles the `λ ≤ 0 ∨ μ ≤ 0` branch directly from the unconditional first inequality `g(x_s, y_s) ≤ min {P * λ, (1 - P) * μ} + δ` (`maxRegret_le_min_mul_add`). Accordingly, `maxRegret_le_min_mul_add` proves the first inequality unconditionally, while `lemma_TS_lambda_mu_bound` states the second and third inequalities under `0 < λ` and `0 < μ`.

3. **Rounding of the TS08 constant (`main.tex:278–280`, Theorem 1)**: In Theorem 1 (`main.tex:278–280`), the Tsaknakis–Spirakis approximation constant is quoted to four decimal places as `0.3393`. For the original TS Case 4/5 expression `min {λ μ / (λ + μ), (1 - μ) / (1 + λ - μ)}`, the exact worst-case constant is `≈ 0.339325 > 0.3393`, witnessed at `(λ, μ) = (808/1000, 585/1000)` by `Papers.arxiv_2204_11525.ts_constant_gt_03393`. For the original TS construction, `ts_strategy_construction_case4` and `ts_strategy_construction_case5` prove the bound with `3394 / 10000`, while `theorem_TS08` proves the literal `(3393 / 10000 + δ)`-NE polynomial-time theorem for every real `δ > 0` directly from `theorem_main` since `1/3 < 0.3393`.
