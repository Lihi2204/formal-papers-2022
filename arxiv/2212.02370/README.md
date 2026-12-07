# Two 6-approximation Algorithms for the Stochastic Score Classification Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Naifeng Liu,
*Two 6-approximation Algorithms for the Stochastic Score Classification Problem*
(`arXiv:2212.02370`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Two 6-approximation Algorithms for the Stochastic Score Classification Problem*
- **Author(s)**: Naifeng Liu
- **Copyright**: Copyright © 2022 Naifeng Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02370 (`arXiv:2212.02370v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In the unweighted arbitrary-cost Stochastic Score Classification (SSClass) problem, an initially
unknown Boolean assignment `a : BitString n` is drawn from independent Bernoulli coordinates with
probabilities `p_i ∈ [0, 1]`, each variable `x_i` can be revealed at positive testing cost
`c_i > 0`, and scoring intervals `0 = α₀ < α₁ < ⋯ < α_B = n + 1` define a symmetric
Pseudo-Boolean function `f : BitString n → Fin B` with `f(a) = j` iff `α_j ≤ N₁(a) < α_{j+1}`
(equivalently `N₁(a) ≥ α_j` and `N₀(a) ≥ β_j := n + 1 - α_{j+1}`).

Adaptive strategies are formalized directly on `Cslib.DecisionTree (Fin n) β` (from
`CslibFrontier.Computability.DecisionTree.Basic`), bitstrings and Hamming weights via
`Cslib.BitString` and `Cslib.BitString.weight`, and the independent product Bernoulli distribution
`p(a) = ∏ i, (if a i then p_i else 1 - p_i)`. The formalization establishes
attainment of optimal adaptive verification and evaluation strategies (`OPT_j` and `OPT`) via
decision-tree pruning (`Cslib.DecisionTree.prune`), proves the self-contained optimality of
`c_i / p_i` ordering for `k`-of-`m` verification under arbitrary `p_i ∈ [0, 1]`, and proves both
6-approximation theorems (`RR` and `RR2`) as well as the adaptivity gap upper bound of `6`.

To handle boundary probabilities `p_i ∈ {0, 1}` without division by zero, the orderings `P₀` and
`P₁` are defined by non-increasing `(1 - p_i) / c_i` and `p_i / c_i`, which are proved equivalent
to non-decreasing `c_i / (1 - p_i)` (for `p_i < 1`) and `c_i / p_i` (for `p_i > 0`) in
`relP0_iff_div` and `relP1_iff_div`.

## Module Structure

- `Papers/arxiv_2212_02370.lean`: Root export module re-exporting all submodules.
- `Papers/arxiv_2212_02370/Defs.lean`: `SSClassInstance`, `scoreClass`, `blockSet`,
  `realizationProb`, `treeCost`, `verifyCost`, `evalCost`,
  `IsVerifyingStrategy`, `IsEvaluationStrategy`, `IsNonAdaptive`, `TestsAllFirst`, optimal cost
  attainment (`exists_optVerifyStrategy`, `exists_optEvalStrategy`), sorted orderings
  (`permP0`, `permP1`, `permPc`), and non-adaptive evaluation trees (`nonAdaptiveEvalTree`).
- `Papers/arxiv_2212_02370/KOfN.lean`: self-contained inductive proof of optimality of `c_i / p_i`
  (and `c_i / (1 - p_i)`) ordering for `k`-of-`m` verification on a coordinate subset.
- `Papers/arxiv_2212_02370/Verification.lean`: Algorithm 1 (`strategyV`), Lemmas 1–4, and the
  generalized phase-1/phase-2 optimality framework (`strategyVForList`).
- `Papers/arxiv_2212_02370/ThreeWayRR.lean`: Algorithm 2 (`strategyRR`), the 3-way round-robin
  balance invariant, Lemma 5, Theorem 1, and the adaptivity gap corollary.
- `Papers/arxiv_2212_02370/TwoWayRR.lean`: Algorithm 3 (`strategyRR2`), the 2-way round-robin
  balance invariant, greedy prefix `Π'`, Lemmas 6–7, Corollary 1, Theorem 2, and a concrete
  non-degenerate `SSClassInstance 4 3` non-vacuity witness (`main_theorems_nonvacuous`).

## Main Results

All declarations live in `namespace Papers.arxiv_2212_02370`.

| Paper item (`main.tex`) | Lean declaration | Statement |
| :--- | :--- | :--- |
| Algorithm 1 (`alg:V`) | `strategyV`, `isVerifyingStrategy_strategyV` | Two-phase verifying strategy `V_j` for block `j` |
| Lemma 1 (`lemma:2-approx-verification`) | `verifyCost_strategyV_le_two_mul_opt` | `E_j(V_j) ≤ 2 E_j(OPT_j)` |
| Lemma 2 (`lemma:0-cost`) | `optVerifyCost_zeroedCost_le` | `E_j'(OPT_j') ≤ E_j(OPT_j)` |
| Lemma 3 (`lemma:testing-0-cost`) | `exists_optVerifyStrategy_testsAllFirst` | Optimal strategy for `c'` testing all `0`-cost variables first |
| Lemma 4 (`lemma:vi-optimal`) | `isOptimalVerifyStrategy_strategyV_zeroedCost` | `V_j` is optimal for the modified cost vector `c'` |
| Algorithm 2 (`alg:RR`) | `strategyRR`, `isNonAdaptive_strategyRR`, `isEvaluationStrategy_strategyRR` | 3-way modified round-robin evaluation strategy `RR` |
| Lemma 5 (`lemma:6-approx-verification`) | `treeCost_strategyRR_le_three_mul_strategyV`, `verifyCost_strategyRR_le_six_mul_opt` | `C_j(RR, a) ≤ 3 C_j(V_j, a)` and `E_j(RR) ≤ 6 E_j(OPT_j)` |
| Theorem 1 (`theorem:1`) | `evalCost_strategyRR_le_six_mul_opt`, `evalCost_strategyRR_le_six_mul` | `RR` is a non-adaptive 6-approximation (`E(RR) ≤ 6 E(OPT)`) |
| Section 1 (adaptivity gap) | `exists_nonAdaptive_six_approx` | Adaptivity gap of unweighted SSClass is at most `6` |
| Algorithm 3 (`alg:RR2`) | `strategyRR2`, `isNonAdaptive_strategyRR2`, `isEvaluationStrategy_strategyRR2` | 2-way modified round-robin evaluation strategy `RR2` |
| Lemma 6 (`lemma:6`) | `sum_cost_greedyPrefix_le_two_mul_cheapestPrefix` | `∑_{i ∈ Π'} c_i ≤ 2 ∑_{i ∈ Π} c_i` |
| Lemma 7 (`lemma:7`) | `rr2State_costs_le_greedyPrefix`, `sum_cost_rr2Prefix_le_two_mul_greedyPrefix` | `∑_{i ∈ Π''} c_i ≤ 2 ∑_{i ∈ Π'} c_i` (with per-queue bounds) |
| Corollary 1 (`4times`) | `sum_cost_rr2Prefix_le_four_mul_cheapestPrefix` | `∑_{i ∈ Π''} c_i ≤ 4 ∑_{i ∈ Π} c_i` |
| Theorem 2 (`thm:2`, aux. `V'`) | `strategyVPrime`, `isVerifyingStrategy_strategyVPrime`, `verifyCost_strategyVPrime_le_five_mul_opt` | Auxiliary verification strategy `V'` is a 5-approximation (`E_j(V') ≤ 5 E_j(OPT_j)`) |
| Theorem 2 (`thm:2`) | `verifyCost_strategyRR2_le_six_mul_opt`, `evalCost_strategyRR2_le_six_mul_opt`, `evalCost_strategyRR2_le_six_mul` | `RR2` is a non-adaptive 6-approximation (`E(RR2) ≤ 6 E(OPT)`) |

## Verification

Build and check axioms, module-system compliance, and linters on the paper target:

```bash
lake build
lake exe module-system Papers.arxiv_2212_02370
lake exe axioms --module Papers.arxiv_2212_02370
lake exe runLinter --no-build
```
