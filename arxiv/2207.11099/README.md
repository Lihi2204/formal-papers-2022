# Efficient Emission Reduction Through Dynamic Supply Mode Selection

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, stochastic steady-state analysis, Dantzig–Wolfe column generation decomposition, and benchmark dominance theorems from Melvin Drent, Poulad Moradi, and Joachim Arts, *"Efficient Emission Reduction Through Dynamic Supply Mode Selection"* (`arXiv:2207.11099`, *European Journal of Operational Research*, 2023).

## Source & Attribution

- **Title**: *Efficient Emission Reduction Through Dynamic Supply Mode Selection*
- **Author(s)**: Melvin Drent, Poulad Moradi, Joachim Arts
- **Copyright**: Copyright © 2022 Melvin Drent, Poulad Moradi, Joachim Arts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11099 (`arXiv:2207.11099v2`); DOI: https://doi.org/10.1016/j.ejor.2023.06.004; *European Journal of Operational Research* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, identities, lemmas, and optimization/dominance theorems in Sections 3–5 and Appendices A–C of `main.tex` (`arXiv:2207.11099`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The empirical Monte Carlo simulation experiments and runtime measurements in Section 5 are numerical case studies outside formal theorem scope, while all analytical formulas, performance indices, ranking criteria, Gaussian copula covariance identities, and benchmark cost inequalities are formally proved.

## Modules

- [`Model.lean`](Papers/arxiv_2207_11099/Model.lean): multi-item dual-mode inventory parameters, NTM carbon emission structure (Equation (1) and Equations (5)–(7)), discrete-time dual-index control recursion, overshoot-pipeline conservation (Equation (4)), lead-time net inventory decomposition (Equation (3)), sample-path invariance with respect to `S_{j,f}`, finite-horizon Cesàro order identities, and general information-state slow-mode policies.
- [`SteadyState.lean`](Papers/arxiv_2207_11099/SteadyState.lean): compact convex reduced-pipeline state simplex, Krylov–Bogolyubov existence of stationary invariant measures and Cesàro empirical cluster points, distributional separability in `Δ_j` (Lemma 1), steady-state order rate identities, Newsvendor cost decomposition (Equation (2)), critical-fractile optimal fast base-stock levels `S_{j,f}^*(Δ_j)` (Lemma 2), and product-wise decomposition of the carbon-priced problem `(P̃)`.
- [`ColumnGeneration.lean`](Papers/arxiv_2207_11099/ColumnGeneration.lean): multi-item assortment decision problem `(P)`, multiple-choice master linear program `(MP)` relaxation lower bound `C_P^{LB} ≤ C_P`, restricted master `(RMP)` pricing equivalence with subproblem `(SP(j))`, 1D pricing search reduction, column-generation optimality and improvement certificates, integer upper bound `C_P ≤ C_P^{UB}`, and the extreme-point bound of at most one fractional product.
- [`Benchmarks.lean`](Papers/arxiv_2207_11099/Benchmarks.lean): optimality gap and benchmark comparison metrics (`%GAP`, `%SMS`, `%BMS`, `%F`), emission-reduction-to-cost-premium ranking ratio, Gaussian copula Cholesky factorization (`A Aᵀ = Σ_ρ`), asymptotic realization of static slow-mode order rates and emissions (`Δ_j → +∞`), dominance of dynamic mode selection over blanket `(BMS)` and static `(SMS)` benchmarks (`C_P ≤ C_P^{BMS}` and `C_P ≤ C_P^{SMS}`), and a joint non-degenerate multi-product domain witness.

## Formalization Notes

- **Strict lead-time separation (`l_{j,f} < l_{j,s}`)**: `ProductSpec` (`Model.lean`) requires `leadFast < leadSlow` so that the lead-time difference `l_j = l_{j,s} - l_{j,f} ≥ 1` is strictly positive, as implicitly required by division by `l_j` in the steady-state slow-mode order rate identity `E[Q_{j,s}] = (Δ_j - E[O_j]) / l_j` (Section 4.2) and the distinction between fast and slow transport modes (Section 3.1).
- **Single-mode selection in `(SMS)`**: The displayed integer program for Problem `(SMS)` in Appendix C omits the single-mode constraint `x_{j,s} + x_{j,f} = 1` (without which `x_{j,s} = x_{j,f} = 0` would be feasible with zero cost and emissions), whereas the surrounding prose (Section 5.1 and Appendix C) specifies selecting one transport mode per product. `Benchmarks.lean` enforces `x_{j,s} + x_{j,f} = 1` directly via `useFast : J → Bool` (`smsBinaryIndicator_sum_eq_one`).
- **General slow-mode rules for `l_j = 1`**: For the remark on general information-state slow-mode rules in Section 4.2 (`GeneralSlowRule` in `Model.lean`), when `l = 1` the state vector contains only `O^t_j` with no lagged slow orders, so `GeneralSlowRule.step` and `GeneralSlowRule.fastOrderSeq` route the arriving slow order at period `t + 1` from `rule.slowOrder x` rather than `x (lastStateIdx l)`.
- **Static benchmark realization and `(SMS)` dominance**: In `Benchmarks.lean`, `staticFastPolicy_realized` derives `overshootSeq = 0`, `slowOrderSeq = 0`, and the pure-fast net inventory trajectory from empty initial slow pipeline and initial fast inventory position at most `S_{j,f}`. For unbounded demand distributions (such as Section 5's Negative Binomial), pure slow mode is realized only asymptotically as `S_{j,f} → -∞, Δ_j → +∞` (`stationary_fastOrder_tendsto_zero`, `stationary_slowOrder_tendsto_mean`, `productEmission_tendsto_staticSlow`), so `assortmentCost_le_smsCost` is stated via approximating policy sequences under strict emission slack, paired with `assortmentCost_le_smsCost_eps` (within any `ε > 0` cap relaxation) and `assortmentCost_le_smsCost_of_exact` (exact finite-policy realization for bounded demand).
