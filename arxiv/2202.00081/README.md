# On solutions of the distributional Bellman equation (`arXiv:2202.00081v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source `on_solutions_to_distributional_bellmann_equations_arxiv.tex` (`arXiv:2202.00081v3`), together with their Lean 4 repairs and compiling counterexamples.

### 1. Reducible Markov Chain Reduction in the Proof of Proposition 1 (Section 3.1)

- **Source location**: `on_solutions_to_distributional_bellmann_equations_arxiv.tex`, Section 3.1, proof of Proposition 1 (`prop:distribution_almost_sure`).
- **Note**: In the proof of `(i) ⇒ (iii)` (distributional convergence of the partial sums `S_n = ∑_{t=0}^{n-1} γ^t X_{K_t, t}` as `n → ∞` implies `E[log^+ |X_{l,t}|] < ∞` for every accessible essential state `l`), the proof states that one may assume without loss of generality that the Markov chain `(K_t)_t` is irreducible, arguing that every finite-state Markov chain eventually takes values in one of its irreducible components. For a reducible chain whose initial distribution charges multiple closed essential classes, passing to a single irreducible component does not preserve the unconditional law: if an accessible essential state `l` has `E[log^+ |X_{l,t}|] = ∞` while another closed essential class has `X ≡ 0`, then `|γ^t X_{K_t,t}|^{1/t}` fails to exceed `1` infinitely often on paths entering the second class (so the unconditional `limsup` event does not have probability `1`, even though `S_n` diverges almost surely on the positive-probability event of hitting `l`).
- **Counterexample and formalization**:
  - `not_ae_exists_lt_mul_abs_reducible_witness` (`Papers/arxiv_2202_00081/MarkovPrelims.lean`) constructs a 2-state reducible identity Markov chain on `Bool` (`true → true` and `false → false`, with uniform initial distribution `ν₀ = (1/2) δ_true + (1/2) δ_false`), where `true` is accessible and essential with a dyadic heavy-tailed reward distribution satisfying `E[log^+ |X_{true,t}|] = ∞`, while `X_{false,t} ≡ 0`. On the event `{K_0 = false}` of probability `1/2`, all terms vanish and `1 < (1/2)^t |X_{K_t,t}|` fails for all `t`.
  - In `Papers/arxiv_2202_00081/MarkovSeries.lean` (`tfae_modulatedPartialSum`, `ae_summable_norm_modulatedPartialSum_iff`), Proposition 1 is proved directly for general finite-state Markov chains by conditioning on the positive-probability event of hitting the accessible essential state `l` and applying the return-time law of large numbers and root test on excursions from `l`.

### 2. Continuity-Set Condition in Multivariate Tail Transfer (Section 3.3, Theorem 5)

- **Source location**: `on_solutions_to_distributional_bellmann_equations_arxiv.tex`, Section 3.3, Theorem 5 (`thm:regulary_varying_tails_multivariate_general`), equation `(3.5)`.
- **Note**: Equation `(3.5)` states that for every measurable set `C ⊆ ℝ^d \ {0}` bounded away from `0` that is a continuity set of the input limit measure `μ_R` (`μ_R(∂C) = 0`),
  `P(x⁻¹ G ∈ C) / P(‖R‖ > x) → ∑_{t=0}^∞ E[μ_R({z : J^(1) ⋯ J^(t) z ∈ C})]`.
  Because the random matrices `J^(s)` have rows equal to `γ e_{J_i}^T`, they are singular whenever `d ≥ 2` and two coordinates jump to the same index, mapping coordinate axes onto diagonal subspaces `{z : z_1 = z_2}` of `ℝ^d`. A set `C` bounded away from `0` can have `μ_R(∂C) = 0` (when `μ_R` is supported on the coordinate axes) while its boundary `∂C` intersects a diagonal line `{z : z_1 = z_2}` charged by `J^(1) ⋯ J^(t) z` under `μ_R` (i.e., `μ_G(∂C) > 0`). On such sets `C`, both the left-hand limit and the right-hand expectation depend on whether `∂C` is included in `C` and fail to match in general.
- **Counterexample and formalization**:
  - `counterexample_formula_for_mrv_continuity_set` (`Papers/arxiv_2202_00081/ContinuityCounterexample.lean`) and `counterexample_fixedPoint_mrv_continuity_set` (`Papers/arxiv_2202_00081/MultivariateRV.lean`) exhibit an explicit `d = 2` stationary Bellman equation with `γ = 1/2`, deterministic constant index `J = (0, 0)`, and one-sided `(Pareto(1, 2), 0)` rewards (`R_0 ~ Pareto(1, 2)`, `R_1 = 0`), together with the compact closed trapezoid `K = {(z_0, z_1) : 1 ≤ z_0 ≤ 2, z_0 ≤ z_1 ≤ 3}` bounded away from `0` satisfying `μ_R(∂K) = 0`, for which the left-hand ratio converges to `0` while the right-hand series evaluates to `1/4` (and `μ_G(∂K) > 0`).
  - `tendsto_bellmanSeries_div_of_continuity` (`Papers/arxiv_2202_00081/BellmanSeriesMRV.lean`) and `tendsto_fixedPoint_continuity_set_div` (`Papers/arxiv_2202_00081/MultivariateRV.lean`) establish the exact formula for every measurable set `C` bounded away from `0` that is a continuity set of the output limit measure `μ_G` (`μ_G(∂C) = 0`, equivalently `E[μ_R({z : J^(1) ⋯ J^(t) z ∈ ∂C})] = 0` for all `t ≥ 0`).

### 3. Induced Euclidean Operator Norm of `J` and `∏_{s=1}^t J^(s)` (Sections 2.1 and 3.3)

- **Source location**: `on_solutions_to_distributional_bellmann_equations_arxiv.tex`, Sections 2.1 and 3.3.
- **Note**: The manuscript states `|J| = γ` and `|∏_{s=1}^t J^(s)| = γ^t` for the spectral (induced Euclidean `ℓ^2`) matrix norm `|A| = sup_{‖x‖_2 = 1} ‖A x‖_2`. Because each row of `J` has Euclidean norm `γ`, the Frobenius norm is `√d · γ` and the induced `ℓ^2` operator norm satisfies `γ ≤ ‖J‖_2 ≤ √d · γ` (with equality `‖J‖_2 = √d · γ` when all rows select the same column, and `‖∏_{s=1}^t J^(s)‖_2 ∈ [γ^t, √d · γ^t]`).
- **Counterexample and formalization**:
  - `bellmanMatrix_const_l2_opNorm` and `lt_bellmanMatrix_const_l2_opNorm` (`Papers/arxiv_2202_00081/CouplingAndMultivariate.lean`) prove that for `d = 2`, `γ > 0`, and `J = (0, 0)`, the induced Euclidean operator norm of `J` equals `√2 · γ > γ`.
  - Using the sharp bounds `γ^t ≤ ‖∏_{s < t} J^(s)‖_2 ≤ √d · γ^t` (`norm_prod_bellmanMatrix_mulVec_le` in `BellmanMatrixSeries.lean` and `hasNegativeTopLyapunov_bellmanMatrix` in `CouplingAndMultivariate.lean`), the top Lyapunov exponent still satisfies `lim_{t → ∞} t⁻¹ E[log ‖∏_{s < t} J^(s)‖_2] = log γ < 0`, so all downstream existence and regular-variation conclusions hold unchanged.

### 4. Reachability Requirement in Pareto-Like Component Tail Example (Section 2, Example 3)

- **Source location**: `on_solutions_to_distributional_bellmann_equations_arxiv.tex`, Section 2, Example 3 (`ex:regvar`).
- **Note**: Example 3 considers a nonempty subset `J ⊆ {1, …, d}` of states whose reward distributions `R_j` (`j ∈ J`) have Pareto-like tails with common index `α > 0`, while `P(|R_j| > x) = o(x^{-α})` for `j ∉ J`, and concludes that the fixed-point coordinate `G_i` has a Pareto-like tail with positive scale `c_{G_i} > 0`. If no state `j ∈ J` is reachable from `i` (`w_{ij} = 0` for all `j ∈ J`), then `c_{G_i} = 0` and `G_i` can be identically `0` (hence not Pareto-like with positive scale).
- **Counterexample and formalization**:
  - `not_isParetoLike_of_unreachable_subset` (`Papers/arxiv_2202_00081/BellmanTailRV.lean`) constructs an explicit 2-state system with `R_0 = 0`, `J_0 = 0` (absorbing), `R_1 ~ Pareto(1, 2)`, `J = {1}`, and `i = 0`, where `G_0 = δ_0` is not Pareto-like.
  - `isParetoLike_bellmanOp_fixedPoint` (`Papers/arxiv_2202_00081/BellmanTailRV.lean`) proves Example 3 under the exact necessary and sufficient reachability condition `∃ j ∈ J, Reaches (bellmanTransition pairLaw) i j`.

## Source & Attribution

- **Title**: *On solutions of the distributional Bellman equation*
- **Author(s)**: Julian Gerstenberg, Ralph Neininger, Denis Spiegel
- **Copyright**: Copyright © 2022 Julian Gerstenberg, Ralph Neininger, Denis Spiegel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00081 (`arXiv:2202.00081v3`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, constructions, propositions, theorems, corollaries, and examples in the compiled manuscript `on_solutions_to_distributional_bellmann_equations_arxiv.tex` (`arXiv:2202.00081v3`). All results are proved in Lean 4 inside `namespace Papers.arxiv_2202_00081` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

Where the source manuscript contains minor mathematical inaccuracies in intermediate or boundary conditions (see `## Formalization Notes`), both the sharpened/amended theorems and explicit compiling counterexamples on genuine carriers are included.

## Module Map

- **`Papers/arxiv_2202_00081.lean`**: Root umbrella module re-exporting all 15 modules below.
- **`Papers/arxiv_2202_00081/Operator.lean`**: Finite MDPs and policies, affine pushforwards, state and state-action distributional Bellman operators (`stateBellmanOp`, `stateActionBellmanOp`), equivalence of state and state-action fixed-point systems, and the general distributional Bellman operator `bellmanOp` with distributional and CDF fixed-point systems.
- **`Papers/arxiv_2202_00081/MDPAndMean.lean`**: Reduction of MDP state and state-action distributional Bellman operators to `bellmanOp` via state-return and state-action-return pairs, scalar (`d = 1`) reduction, and ordinary scalar Bellman equations for finite-expectation fixed points.
- **`Papers/arxiv_2202_00081/MarkovPrelims.lean`**: Finite-state Markov transition kernels, reachability, accessibility, essential classes (equivalence with recurrence), Markov-modulated random series, Lévy symmetrization, and a counterexample to reducible-chain reduction (`not_ae_exists_lt_mul_abs_reducible_witness`).
- **`Papers/arxiv_2202_00081/MarkovSeries.lean`**: Proposition 1 (`tfae_modulatedPartialSum`, `ae_summable_norm_modulatedPartialSum_iff`): almost-sure convergence vs. logarithmic moment integrability on accessible essential states.
- **`Papers/arxiv_2202_00081/Existence.lean`**: Canonical Markov process construction for `bellmanOp`, iteration composition law, and Theorem 2 (`tfae_bellmanOp_existence`, `tendsto_iterate_bellmanOp_of_fixedPoint`, `unique_fixedPoint_bellmanOp`, `hasLaw_bellmanSeriesRV_of_fixedPoint`).
- **`Papers/arxiv_2202_00081/MDPExistence.lean`**: Canonical Markov reward process construction, Dirac/mixture conditioning identities, Theorem 1 (`tfae_stateBellmanOp_existence`, `unique_fixedPoint_stateBellmanOp`, `tendsto_iterate_stateBellmanOp_of_fixedPoint`, `hasLaw_mrpReturn_of_fixedPoint`) and its state-action counterpart, plus finite-expectation existence (`exists_unique_finiteMean_returnDistributions_of_integrable_reward`).
- **`Papers/arxiv_2202_00081/PropertyTransfer.lean`**: Moment hierarchy (boundedness, exponential moments, `p`-th moments, `logPlus`), Proposition 2 (`integrable_exp_abs_tsum_modulated_of_isAccessible`), Theorem 3 (`bellmanOp_fixedPoint_ae_abs_le_of_reaches`, `bellmanOp_fixedPoint_integrable_exp_abs_of_reaches`, `bellmanOp_fixedPoint_integrable_rpow_abs_of_reaches`), and finite-expectation corollaries.
- **`Papers/arxiv_2202_00081/UnivariateRV.lean`**: Univariate regular variation (`IsUnivariateRegularlyVarying`), Pareto-like distributions (`IsParetoLike`), tail-balance characterization, and multivariate regular variation limit measures `mrvLimitMeasure` on `ℝ^d \ {0}` with uniqueness of the spectral measure.
- **`Papers/arxiv_2202_00081/IndependentCoordMRV.lean`**: Axis spectral measure construction and multivariate regular variation (`isMultivariateRegularlyVarying_of_indep`) for independent-coordinate random vectors with regularly varying, tail-equivalent coordinates.
- **`Papers/arxiv_2202_00081/BellmanMatrixSeries.lean`**: Random matrices `bellmanMatrix`, backward products `bellmanMatrixProd`, discounted random-matrix series `bellmanSeries`, almost-sure summability, tail bounds, and single-big-jump asymptotics.
- **`Papers/arxiv_2202_00081/BellmanSeriesMRV.lean`**: Multivariate regular variation of the discounted random-matrix series (`isMultivariateRegularlyVarying_bellmanSeries`), radial tail ratio limit (`tendsto_norm_bellmanSeries_div`), and repaired continuity-set tail transfer formula (`tendsto_bellmanSeries_div_of_continuity`).
- **`Papers/arxiv_2202_00081/ContinuityCounterexample.lean`**: Compiling counterexample (`counterexample_formula_for_mrv_continuity_set`) showing that the continuity-set tail transfer formula requires `μ_G (frontier C) = 0` rather than `μ_R (frontier C) = 0` when random transition matrices are singular.
- **`Papers/arxiv_2202_00081/CouplingAndMultivariate.lean`**: General joint couplings and the multivariate distributional Bellman operator `multivariateBellmanOp`, marginal projection consistency, Corollary 1 (`tfae_multivariateBellmanOp_existence`, `unique_fixedPoint_multivariateBellmanOp`), top Lyapunov exponent bound (`hasNegativeTopLyapunov_bellmanMatrix`), and Euclidean operator norm identities (`bellmanMatrix_const_l2_opNorm`).
- **`Papers/arxiv_2202_00081/MultivariateRV.lean`**: Logarithmic moment integrability under regular variation (`integrable_logPlus_norm_of_isRegularlyVarying_neg`) and Theorem 5 (`exists_unique_fixedPoint_isMultivariateRegularlyVarying`, `tendsto_fixedPoint_continuity_set_div`, `isEquivalent_fixedPoint_norm_tail`).
- **`Papers/arxiv_2202_00081/BellmanTailRV.lean`**: Reachability reduction (`reachablePairLaw`), geometric-time Markov occupation weights (`geomMarkovWeight`), Theorem 4 (`bellmanOp_fixedPoint_tail_asymptotics_of_reaches`), Remark 6 (`stateBellmanOp_fixedPoint_tail_asymptotics`), and Example 3 (`isParetoLike_bellmanOp_fixedPoint`, `not_isParetoLike_of_unreachable_subset`).
