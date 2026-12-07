# Optimally Tracking Labels on an Evolving Tree (`arXiv:2203.16264`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Optimally Tracking Labels on an Evolving Tree*
- **Author(s)**: Aditya Acharya, David M. Mount
- **Copyright**: Copyright © 2022 Aditya Acharya, David M. Mount (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16264 (`arXiv:2203.16264v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, theorems, corollaries, and remarks of Aditya Acharya and David M. Mount, *Optimally Tracking Labels on an Evolving Tree* (`arXiv:2203.16264`), in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2203_16264`. All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Module Structure

- `Papers/arxiv_2203_16264.lean` — root umbrella exporting all submodules.
- `Papers/arxiv_2203_16264/Defs.lean` — tree distance `overallDist`, edge swaps (`swapSym2`, `swapLabels`), directional tree oracle (`treeOracle`), class-`C` algorithms (`ClassCAlgorithm`), adversarial/oblivious evolvers (`AdversarialEvolver`), and discrete execution dynamics (`runExec`, `evolverSteps`).
- `Papers/arxiv_2203_16264/ProbTools.lean` — multiplicative Chernoff lower tail (`lem:ch`) and balls-and-bins Poisson approximation (`lem:poisson`).
- `Papers/arxiv_2203_16264/Algorithm.lean` — Algorithm 1 (`trackingAlg`, `alg:cap`), iteration-length identities and bounds (`lem:t1`, `lem:t2`), and steady-state `O(n)` distance against an adversarial evolver at speedup `c > 2` (`thm:fin2`).
- `Papers/arxiv_2203_16264/RandomChunk.lean` — line-graph edge neighborhoods (`closedEdgeNhd`), stopping-time chunk conditioning (`uniformOfFintype_stopping_chunk_bound`), and non-increasing swap concentration helpers.
- `Papers/arxiv_2203_16264/RandomEvolver.lean` — non-increasing steps bound (`lem:const`), steady-state `O(n)` distance against a uniform random evolver at speedup `c = 2` (`thm:fin1`), and the intra-iteration distance remark (`main.tex:347-348`).
- `Papers/arxiv_2203_16264/MaxVertexLabels.lean` — `O(√n)` bound on the maximum number of labels at any vertex (`cor:max`) and the deterministic quadratic bound for max-degree-`2` trees (paths).
- `Papers/arxiv_2203_16264/AdaptiveTools.lean` — exact adaptive inspection decision-tree symmetry (`AdaptiveTree`, `adaptiveTree_hits_tail`) and McDiarmid lower-tail concentration for vertex-disjoint isolated swaps (`isolatedSwaps_lower_tail`).
- `Papers/arxiv_2203_16264/DistanceLowerBound.lean` — universal `Ω(n)` distance lower bound for arbitrary adaptive class-`C` algorithms at any speedup `c ≥ 1` (`thm:lower_bound`).
- `Papers/arxiv_2203_16264/SpeedupLowerBound.lean` — self-contained formalization of the Biniaz et al. winged-tree construction (`WingedVertex`, `wingedTree`, `wingedTarget`, `cyclicShiftSwaps`) and `Ω(n^2)` distance lower bound at speedup `c = 2 - δ` (`thm:twominus`).
- `Papers/arxiv_2203_16264/Witnesses.lean` — compiling counterexamples (`lem_t2_unaligned_counterexample`, `cor_max_distance_layer_counterexample`) and joint non-vacuity witnesses on non-degenerate finite trees (`n ≥ 2`).

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2203_16264.*`) | Module |
| :--- | :--- | :--- |
| Section 2 (`sec:formulation`, lines 108–139) | `overallDist`, `overallDist_pathGraph_rev`, `swapLabels`, `treeOracle`, `ClassCAlgorithm`, `AdversarialEvolver`, `runExec` | `Defs.lean` |
| Lemma 1 (`lem:ch`, lines 148–150) | `chernoff_lower_half`, `chernoff_lower_half_indicator`, `chernoff_lower_half_of_le` | `ProbTools.lean` |
| Lemma 2 (`lem:poisson`, lines 158–160) | `binLoads`, `poissonProd`, `poisson_approximation` | `ProbTools.lean` |
| Theorem 1 (`thm:lower_bound`, lines 169–199) | `distance_lower_bound` | `DistanceLowerBound.lean` |
| Algorithm 1 (`alg:cap`, lines 210–229) | `trackingAlg`, `trackingPhase`, `iterTime`, `iterLen`, `iterStartDist` | `Algorithm.lean` |
| Lemma 3 (`lem:t1`, lines 244–252) | `iterLen_eq_add_algMoves` | `Algorithm.lean` |
| Lemma 4 (`lem:t2`, lines 258–270) | `iterStartDist_le_algMoves_add_two_mul_swaps`, `iterLen_ge_of_swaps_le`, `iterLen_ge_periodic`, `two_mul_iterLen_ge_at_two` | `Algorithm.lean` |
| Lemma 5 (`lem:const`, lines 283–320) | `random_evolver_nonincreasing_steps` | `RandomEvolver.lean` |
| Theorem 2 (`thm:fin1`, lines 326–343) | `random_evolver_steady_state_dist` | `RandomEvolver.lean` |
| Intra-iteration remark (lines 347–348) | `random_evolver_intra_iteration_dist` | `RandomEvolver.lean` |
| Corollary 1 (`cor:max`, lines 355–369) | `max_labels_at_vertex_bound`, `max_labels_at_vertex_path_bound` | `MaxVertexLabels.lean` |
| Theorem 3 (`thm:fin2`, lines 379–403) | `adversarial_evolver_steady_state_dist` | `Algorithm.lean` |
| Theorem 4 (`thm:twominus`, lines 409–437) | `speedup_lower_bound_of_exact_at_t0`, `speedup_lower_bound` | `SpeedupLowerBound.lean` |

## Upstream Declarations Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.dist`, `SimpleGraph.pathGraph`, `SimpleGraph.Connected.dist_triangle`, `SimpleGraph.isTree_iff_connected_and_card`, `MeasureTheory.Measure`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.poissonMeasure`, `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`.
- **Cslib**: `Cslib.Probability.PMF.uniformOfFintype`.
- **CslibFrontier**: `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal`, `Cslib.Probability.PMF.pi_uniformOfFintype`, `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`, `Cslib.Probability.HasBoundedDifferences`, `Cslib.Probability.HasBoundedDifferences.pi_le_mean_sub`.

## Formalization Notes

1. **Boundary-rounding alignment in Lemma `lem:t2` (`main.tex:258-260`, `arXiv:2203.16264`)**:
   In the discrete-tick model where the evolver performs swaps at `evolverSteps c t = ⌊t / c⌋`, an iteration spanning `[t_j, t_{j+1})` of length `Δt_j = t_{j+1} - t_j` can experience up to `⌊Δt_j / c⌋ + 1` swaps rather than `Δt_j / c` whenever `t_j` is not aligned to a multiple of `c`. When the swap count satisfies `iterSwaps ≤ Δt_j / c`, the paper's literal inequality `Δt_j ≥ (c / (c + 2)) * (D_j + n)` holds verbatim (`Papers.arxiv_2203_16264.iterLen_ge_of_swaps_le`). Without boundary alignment, the unaligned literal bound can fail by at most a constant offset, as witnessed under standard Lean axioms by `Papers.arxiv_2203_16264.lem_t2_unaligned_counterexample` (on `pathGraph 5` at speedup `c = 6`, iteration `j = 1` runs over `[11, 16)` with `D_1 = 2`, `n = 5`, and `Δt_1 = 5 < (6 / 8) * (2 + 5) = 21 / 4`, with non-vacuity of the standing hypotheses witnessed by `Papers.arxiv_2203_16264.nonvacuity_adversarial_steady_state`). The sharp unconditional discrete inequality `Δt_j ≥ (c / (c + 2)) * (D_j + n - 2)` is proved in `Papers.arxiv_2203_16264.iterLen_ge_periodic` (and `2 * Δt_j ≥ D_j + n - 1` at `c = 2` in `Papers.arxiv_2203_16264.two_mul_iterLen_ge_at_two`), and all downstream theorems (`thm:fin1`, `cor:max`, `thm:fin2`) hold unconditionally as stated.

2. **Proof of Corollary `cor:max` for degree bound `k ≥ 3` (`main.tex:355-369`, `arXiv:2203.16264`)**:
   The statement of Corollary `cor:max` — that at the end of any steady-state iteration `j > z(n)` on a bounded-degree tree `T`, every vertex `v` holds `O(√n)` labels in Algorithm 1's hypothesis with high probability — holds unconditionally and is proved in `Papers.arxiv_2203_16264.max_labels_at_vertex_bound` (joint non-vacuity witnessed by `Papers.arxiv_2203_16264.nonvacuity_random_evolver_and_cor_max`) via a deterministic visit bound (`card_hypLabeling_eq_at_iterTime_succ_le`: any vertex holds at most `1` plus the number of swaps incident to `v` during iteration `j`), the steady-state iteration-length bound (`random_evolver_steady_state_and_iterLen`), and a multiplicative Chernoff tail. By contrast, the distance-layer counting step in `main.tex:362-367` (deducing `w = O(√D)` directly from `D = O(n)` using the ball-size sum `∑ d · |S_d|`) holds verbatim on paths (`k = 2`, formalized in `Papers.arxiv_2203_16264.max_labels_at_vertex_path_bound`), whereas for `k ≥ 3` exponential tree growth allows `overallDist T M_T M_H ≤ 2 * n` simultaneously with `|{l | M_H l = v}| > C * √n` for any constant `C`, as witnessed under standard Lean axioms by `Papers.arxiv_2203_16264.cor_max_distance_layer_counterexample` on complete binary trees.
