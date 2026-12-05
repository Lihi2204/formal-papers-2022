# Efficient Emission Reduction Through Dynamic Supply Mode Selection

Lean 4 formalization of the mathematical model, stochastic steady-state analysis, Dantzig–Wolfe column generation decomposition, and benchmark dominance theorems from Melvin Drent, Poulad Moradi, and Joachim Arts, *"Efficient Emission Reduction Through Dynamic Supply Mode Selection"* (`arXiv:2207.11099`, *European Journal of Operational Research*, 2023).

## Source & Attribution

- **Title**: *Efficient Emission Reduction Through Dynamic Supply Mode Selection*
- **Author(s)**: Melvin Drent, Poulad Moradi, Joachim Arts
- **Copyright**: Copyright © 2022 Melvin Drent, Poulad Moradi, Joachim Arts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11099 (`arXiv:2207.11099`); DOI: https://doi.org/10.1016/j.ejor.2023.06.004; European Journal of Operational Research 2023 (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, identities, lemmas, and optimization/dominance theorems in Sections 3–5 and Appendices A–C of `main.tex` (`arXiv:2207.11099`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The empirical Monte Carlo simulation experiments and runtime measurements in Section 5 are numerical case studies outside formal theorem scope, while all analytical formulas, performance indices, ranking criteria, Gaussian copula covariance identities, and benchmark cost inequalities are formally proved.

## Modules

- [`Papers/arxiv_2207_11099.lean`](Papers/arxiv_2207_11099/): top-level umbrella re-exporting all modules in `Papers.arxiv_2207_11099`.
- [`Model.lean`](Papers/arxiv_2207_11099/Model.lean): multi-item dual-mode inventory parameters, NTM carbon emission structure (`eq:emission`, `eq:seaCo`, `eq:airCo`, `eq:roadCo`), discrete-time dual-index control recursion, overshoot-pipeline conservation (`eq:totalOrders`), lead-time net inventory decomposition (`eq:netInventory`), sample-path invariance with respect to `S_{j,f}`, finite-horizon Cesàro order identities, and general information-state slow-mode policies.
- [`SteadyState.lean`](Papers/arxiv_2207_11099/SteadyState.lean): compact convex reduced-pipeline state simplex, Krylov–Bogolyubov existence of stationary invariant measures and Cesàro empirical cluster points, distributional separability in `Δ_j` (Lemma 1), steady-state order rate identities, Newsvendor cost decomposition (`eq:cost`), critical-fractile optimal fast base-stock levels `S_{j,f}^*(Δ_j)` (Lemma 2), and product-wise decomposition of the carbon-priced problem `(P̃)`.
- [`ColumnGeneration.lean`](Papers/arxiv_2207_11099/ColumnGeneration.lean): multi-item assortment decision problem `(P)`, multiple-choice master linear program `(MP)` relaxation lower bound `C_P^{LB} ≤ C_P`, restricted master `(RMP)` pricing equivalence with subproblem `(SP(j))`, 1D pricing search reduction, column-generation optimality and improvement certificates, integer upper bound `C_P ≤ C_P^{UB}`, and the extreme-point bound of at most one fractional product.
- [`Benchmarks.lean`](Papers/arxiv_2207_11099/Benchmarks.lean): optimality gap and benchmark comparison metrics (`%GAP`, `%SMS`, `%BMS`, `%F`), emission-reduction-to-cost-premium ranking ratio, Gaussian copula Cholesky factorization (`A Aᵀ = Σ_ρ`), dominance of dynamic mode selection over blanket `(BMS)` and static `(SMS)` benchmarks (`C_P ≤ C_P^{BMS}` and `C_P ≤ C_P^{SMS}`), and a joint non-degenerate multi-product domain witness.
