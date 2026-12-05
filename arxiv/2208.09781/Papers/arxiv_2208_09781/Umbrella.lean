module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, Qing Zhao,
"Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering",
arXiv:2208.09781 (v1), https://arxiv.org/abs/2208.09781 (DOI: 10.1109/TSTE.2024.3417249).
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2208_09781.Formulation
public import Papers.arxiv_2208_09781.Bellman
public import Papers.arxiv_2208_09781.PolicyVerification
public import Papers.arxiv_2208_09781.Prosumer
public import Papers.arxiv_2208_09781.Myopic
public import Papers.arxiv_2208_09781.ClairvoyantGap
public import Papers.arxiv_2208_09781.RelaxedSalvage
public import Papers.arxiv_2208_09781.RelaxedSalvageMDP
public import Papers.arxiv_2208_09781.Degradation
public import Papers.arxiv_2208_09781.PowerwallBenchmark

/-!
# Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy Metering

Lean 4 formalization of the mathematical theory, theorems, propositions, and algorithms of:

- **Authors**: Ahmed S. Alahmed, Lang Tong, and Qing Zhao
- **Title**: *Co-Optimizing Distributed Energy Resources in Linear Complexity under Net Energy
  Metering*
- **Source**: `arXiv:2208.09781v1` (<https://arxiv.org/abs/2208.09781>); DOI:
  `10.1109/TSTE.2024.3417249` (*IEEE Transactions on Sustainable Energy*, 2024)

## Scope

All analytical definitions, intermediate propositions, main theorems, algorithmic guarantees, and
appendix extensions of `arXiv:2208.09781v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Empirical Monte Carlo simulations and historical utility-dataset
plots in Section V and Appendix D are represented through their analytical models: the saturating
quadratic concave utility, the non-causal clairvoyant upper bound and percentage gap analysis,
analytical comparisons of net-zero consumption zones, reverse power flows, and utility net costs,
and concrete multi-stage residential battery-and-PV benchmarks. Minor statement discrepancies in
compiled equations and boundary conditions are documented with counterexamples and repaired
statements in `Papers/arxiv-2208.09781/README.md` (`## Formalization Notes`).

## Module Overview

- `Papers.«arxiv-2208.09781».Formulation` — Section II battery state-of-charge (SoC) dynamics,
  flexible demand consumption bundles, additive concave utility, NEM X tariff payment and prosumer
  surplus, stage Lagrangian decomposition, clipped and aggregated inverse marginal utilities,
  Appendix A.A Theorem 3 (optimal prosumer consumption without storage), and Section V saturating
  quadratic concave utility.
- `Papers.«arxiv-2208.09781».Bellman` — Section II-C and Section III-A finite-horizon stochastic
  Markov decision process (MDP) on `ProbabilityTheory.Kernel ℝ ℝ`, SoC-constrained and non-binding
  SoC (NSL) Bellman optimality equations, and Proposition 1 (marginal value of storage $\gamma$ and
  state monotonicity under `ProbabilityTheory.IsStochasticallyMonotoneKernel`).
- `Papers.«arxiv-2208.09781».PolicyVerification` — Finite-horizon stochastic MDP policy evaluation
  (`policyValue`) and multi-stage Bellman verification theorems for both `bellmanValue` and
  `socConstrainedBellmanValue`.
- `Papers.«arxiv-2208.09781».Prosumer` — Section III and Appendix A: sandwiched salvage value
  assumption (A1), six ordered renewable decision thresholds and comparative statics (including
  charging/discharging efficiency $\tau, \rho$ monotonicity), Theorem 1 (three-zone optimal net
  consumption and monotonicity), Theorem 2 (closed-form five-zone storage and seven-zone individual
  device schedules, stagewise and multi-stage MDP optimality, and strict uniqueness), Proposition 2
  (storage-consumption complementarity), Proposition 3 (optimal storage given optimal total
  consumption), and Proposition 4 (passive prosumer storage policy).
- `Papers.«arxiv-2208.09781».Myopic` — Section IV: SoC-clipped charging and discharging limits,
  single-stage myopic co-optimization program $\mathcal{P}_t$, sequential $T$-stage Myopic
  Co-Optimization (MCO, Algorithm 1) rollout and $[0, B]$ SoC invariance without Assumption A2, and
  stochastic MDP optimality of MCO under non-binding SoC limits.
- `Papers.«arxiv-2208.09781».ClairvoyantGap` — Section V-A: non-causal clairvoyant one-shot convex
  relaxation upper bound $R_{\mu^\sharp}$ retaining $[0, B]$ SoC capacity bounds, percentage
  solution gap $G_\mu$, exact sample-path optimality of MCO when SoC limits do not bind, and a
  4-stage midnight-start empty-battery ($s_0 = 0$) benchmark achieving zero gap while violating A2.
- `Papers.«arxiv-2208.09781».RelaxedSalvage` — Appendix B Propositions 5, 6, and 7: optimal
  storage, device consumption, and net consumption policies across all five salvage-value regimes
  outside Assumption A1, together with exhaustive six-regime parameter classification.
- `Papers.«arxiv-2208.09781».RelaxedSalvageMDP` — Multi-stage stochastic Bellman MDP optimality of
  the Appendix B Propositions 5, 6, and 7 threshold policies.
- `Papers.«arxiv-2208.09781».Degradation` — Appendix C linearized battery degradation cost,
  telescoping horizon objective reformulation, optimal degradation-aware threshold policy, and
  multi-stage degradation MDP Bellman optimality; Appendix D net-zero zone inclusion, pointwise
  reverse power flow reduction, and utility net cost analysis.
- `Papers.«arxiv-2208.09781».PowerwallBenchmark` — Section V 24-hour time-of-use residential
  Tesla Powerwall 2 intended-domain joint non-vacuity benchmark.
-/

public section

namespace Papers.arxiv_2208_09781

end Papers.arxiv_2208_09781

end
