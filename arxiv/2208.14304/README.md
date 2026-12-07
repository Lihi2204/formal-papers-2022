# Approximation Algorithms for Drone Delivery Packing Problem (`arXiv:2208.14304`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Saswata Jana and Partha Sarathi Mandal, *Approximation Algorithms for Drone Delivery Packing Problem* (`arXiv:2208.14304v1`).

## Source & Attribution

- **Title:** *Approximation Algorithms for Drone Delivery Packing Problem*
- **Author(s):** Saswata Jana, Partha Sarathi Mandal
- **Copyright:** Copyright © 2022 Saswata Jana, Partha Sarathi Mandal (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2208.14304 (`arXiv:2208.14304`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2208_14304` and are re-exported by `Papers/arxiv_2208_14304.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2208_14304/Defs.lean` | Section 2 model and Definition 1 (`Delivery`, `DDPInstance`, `intervalGraph`, `maxDegree`, `edgeCount`, `cliqueNum`, `IsCompatibleSet`, `IsFeasibleSet`, `IsFeasibleSchedule`, `IsUsedSchedule`, `opt`) and structural lower bounds (`ω ≤ Δ + 1`, `ω ≤ OPT`, `∑ c_j ≤ OPT · B`). |
| `Papers/arxiv_2208_14304/Hardness.lean` | Section 3 NP-hardness (`ddp_npHard`, Theorem 1) via polynomial-time reductions `Partition ≤_P BP ≤_P DDP`, and Section 3.1 binary ILP formulation (`IsILPFeasible`, `ilpObjective`, `ilpOpt_eq_ddpOpt`). |
| `Papers/arxiv_2208_14304/GreedyApprox.lean` | Section 4.1 Algorithms 1–3 (`greedyAlgoForDDP`, `findNode`, `checkNode`), Lemma 1 (`lemma1_factor`), Lemma 2 (`lemma1_compl`, `lemma1_compl_bigO`), and Theorem 2 (`theorem2_greedy_approx`). |
| `Papers/arxiv_2208_14304/IntervalColouring.lean` | Optimal sweep-line `ω(G)`-colouring (`colourIntervalGraph`) of the interval graph in `O(n log n)` time (`colourIntervalGraph_correct`) and proof of weak perfection (`intervalGraph_chromaticNumber_eq_cliqueNum`, `χ(G) = ω(G)`). |
| `Papers/arxiv_2208_14304/ColouringApprox.lean` | Section 4.2 Algorithms 4–6 (`greedyAlgoModified`, `findModified`, `apprxAlgoWithColouring`), Lemma 3 (`lemma3_color_weight`), Lemma 4 (`lemma4_colouring_compl`, `lemma4_colouring_compl_bigO`), Theorem 3 (`theorem3_colouring_approx`), and Conclusion corollaries (`colouring_bound_le_greedy_bound`, `colouring_three_approx`). |
| `Papers/arxiv_2208_14304/Witnesses.lean` | Concrete non-degenerate witnesses (`sampleDDP`, `sampleSchedule`, `sampleBPYes`, `sampleBPNo`) establishing joint non-vacuity across all models, decision problems, ILP, and approximation theorems. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2208_14304` |
| :--- | :--- |
| Section 2 & Definition 1 (, L180–204) | `Delivery`, `DDPInstance`, `DDPInstance.intervalGraph`, `DDPInstance.maxDegree`, `DDPInstance.edgeCount`, `DDPInstance.cliqueNum`, `DDPInstance.IsFeasibleSchedule`, `DDPInstance.IsUsedSchedule`, `DDPInstance.opt` |
| Theorem 1 (, L208–222) | `BinPackingDecision`, `DDPDecision`, `bpToDDP`, `bpToDDP_mem_iff`, `polyTimeReducible_BP_DDP`, `ddp_npHard` |
| Section 3.1 ILP Formulation (Eqs. (3)–(7), L223–257) | `IsILPFeasible`, `ilpObjective`, `exists_ilp_of_hasFeasibleSchedule`, `hasFeasibleSchedule_of_ilp`, `ilpOpt_eq_ddpOpt` |
| Algorithm 1 (, L285–311) | `greedyAlgoForDDP`, `greedyAlgoForDDP_used` |
| Algorithm 2 (, L313–348) | `findNode`, `findNode_time_le`, `findNode_spec` |
| Algorithm 3 (, L373–392) | `checkNode` |
| Lemma 1 (, L394–407) | `lemma1_factor` |
| Lemma 2 (, L408–420) | `lemma1_compl`, `lemma1_compl_bigO` |
| Theorem 2 (, L421–437) | `theorem2_greedy_approx` |
| Interval-graph `ω`-colouring & `χ(G) = ω(G)` (L191–193, L446–448) | `colourIntervalGraph`, `colourIntervalGraph_correct`, `intervalGraph_colorable_cliqueNum`, `intervalGraph_chromaticNumber_eq_cliqueNum` |
| Algorithm 4 (, L460–483) | `greedyAlgoModified` |
| Algorithm 5 (, L485–504) | `findModified`, `findModified_time_le`, `findModified_spec` |
| Lemma 3 (, L506–518) | `lemma3_color_weight` |
| Algorithm 6 (, L523–533) | `apprxAlgoWithColouring`, `apprxAlgoWithColouring_used` |
| Lemma 4 (, L535–546) | `lemma4_colouring_compl`, `lemma4_colouring_compl_bigO` |
| Theorem 3 (, L548–568) | `theorem3_colouring_approx` |
| Conclusion bounds (`2 OPT + ω ≤ 2 OPT + (Δ + 1)`, `3`-approx, L573–574) | `DDPInstance.cliqueNum_le_maxDegree_add_one`, `DDPInstance.cliqueNum_le_opt`, `colouring_bound_le_greedy_bound`, `colouring_three_approx` |

## Upstream Libraries Reused

- **Mathlib:** `SimpleGraph` (`Clique`, `Coloring.Vertex`, `Finite`), `Finset` / `Fintype`, `Nat.log` / `Nat.clog`, `Set.Icc`.
- **CSLib:** `Cslib.Algorithms.Lean.TimeM` (`TimeM ℕ` cost monad), `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`TimeM.mergeSort`, permutation, sortedness, and `n * Nat.clog 2 n` time bound).
- **CSLib Frontier:** `CslibFrontier.DataStructure.AVLTree.Erase` (`AVLTree`, balanced height `≤ 2 * Nat.log 2 (n + 1)`, `insert`, `erase`, `minimum`, exact visit bounds), `CslibFrontier.Algorithms.Lean.BinPacking.Basic` (`IsPacking`), and `CslibFrontier.Computability.Complexity` (`Partition`, `Partition_npHard`, `PolyTimeReducible`, `NPHard`, `Turing.MultiTapeTM.ComputableInPolyTime`).
