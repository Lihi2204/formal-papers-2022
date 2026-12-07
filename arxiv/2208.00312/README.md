# An Improved A* Search Algorithm for Road Networks Using New Heuristic Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and geographic heuristic estimator in
Kevin Y. Chen, *"An Improved A\* Search Algorithm for Road Networks Using New Heuristic
Estimation"* (`arXiv:2208.00312v1`).

Sections 1–3 and 5–7 of the paper consist of background discussion and empirical Python/OSMnx
benchmarks on urban road networks (Downtown Brooklyn, Jersey City, New York City); the mathematical
definitions, algorithms, and claims reside in Section 4 (`main.tex:147-291`) and Section 5.2
(`main.tex:334-346`, Haversine formula). All sound results in Sections 4.1–4.4 and 5.2 are
formally proved, and the unqualified admissibility, consistency, and Algorithm 2 optimality claims
for the look-ahead heuristic in Section 4.4 (`main.tex:242, 255-288, 290`) are formally refuted by
concrete 2D Euclidean counterexamples accompanied by sharp repaired theorems.

## Source & Attribution

- **Title**: *An Improved A* Search Algorithm for Road Networks Using New Heuristic Estimation*
- **Author(s)**: Kevin Y. Chen
- **Copyright**: Copyright © 2022 Kevin Y. Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00312v1 (`arXiv:2208.00312v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of Section 4.4 (`main.tex:238-291`, `arXiv:2208.00312v1`), four mathematical
discrepancies emerged in the definition and claimed optimality of the `k`-step look-ahead heuristic
`hₖ(n)` under all standing hypotheses of Section 4 (finite, connected, undirected graphs with
strictly positive edge weights and Euclidean embeddings in `EuclideanSpace ℝ (Fin 2)`). Each
literal claim is formally refuted under standard Lean axioms and accompanied by a sharp repaired
theorem (no downstream theorems in Sections 5–7 are affected, as those sections present empirical
Python/OSMnx road-network benchmarks rather than mathematical proofs):

1. **Exact path length `|P| = k` vs. early termination at target `t` (`main.tex:242` vs. `main.tex:263-273`):**
   The display formula at `main.tex:242` takes the minimum over acyclic paths `P` starting at `n`
   of exact length `|P| = k`, then applies the cutting operator `C(P, t)`. When no acyclic path of
   length `k` starts at `n` (even on a single edge `n—t` with `k = 2`), the index set is empty and
   the literal formula evaluates to `+∞`, failing admissibility
   (`Papers.arxiv_2208_00312.literalLookAhead_not_admissible`). Algorithm 3 (`main.tex:255-288`)
   instead terminates early upon reaching `t` at depth `≤ 2`. We formalize both definitions
   (`literalLookAhead` and target-terminating `lookAhead`) and prove Algorithm 3 equals
   `lookAhead` at `k = 2` (`Papers.arxiv_2208_00312.twoStepLookAhead_eq_lookAhead_two`).
2. **Visited-set exclusion `X` breaks admissibility (`main.tex:242, 255-288, 290`):**
   Excluding already-visited nodes `X` from look-ahead paths can prune every continuation from a
   frontier node, making `hₖ(n) = +∞ > d*(n, t)`
   (`Papers.arxiv_2208_00312.lookAhead_visited_not_admissible`). Dropping the exclusion set
   (`X = ∅`) with early target termination restores full admissibility for every `k ∈ ℕ`
   (`Papers.arxiv_2208_00312.isAdmissible_lookAhead_empty` and
   `Papers.arxiv_2208_00312.isAdmissible_lookAhead_empty_euclidean`).
3. **Failure of consistency for `k ≥ 2` and non-reopening Algorithm 2 (`main.tex:218-220, 290`):**
   Even when `X = ∅` (so `h₂` is admissible), `2`-step look-ahead is not consistent on Euclidean
   road networks (`Papers.arxiv_2208_00312.lookAhead_two_empty_not_consistent`). Because
   Algorithm 2 (`main.tex:218-220`) never reopens visited nodes (`continue` when `v ∈ visited`),
   pairing Algorithm 2 with Algorithm 3 produces suboptimal shortest paths on both general
   Euclidean road networks (`Papers.arxiv_2208_00312.astar_twoStepLookAhead_suboptimal_road_network`,
   `Papers.arxiv_2208_00312.astar_twoStepLookAhead_static_suboptimal_road_network`) and exact
   straight-line Euclidean graphs
   (`Papers.arxiv_2208_00312.astar_twoStepLookAhead_suboptimal_exact_euclidean`).
4. **Sharp repaired optimality theorems:**
   We prove both sharp conditions under which optimality is recovered:
   - **Repair A (`k = 1, X = ∅`, no reopening needed):** `1`-step look-ahead with `X = ∅` is
     consistent (`Papers.arxiv_2208_00312.isConsistent_lookAhead_one_empty`), so unmodified
     Algorithm 2 terminates and finds the exact shortest path
     (`Papers.arxiv_2208_00312.astar_lookAhead_one_empty_optimal`,
     `Papers.arxiv_2208_00312.astar_lookAhead_one_empty_terminates`).
   - **Repair B (arbitrary `k ∈ ℕ`, `X = ∅`, with node reopening):** Removing the visited-skip
     guard of `main.tex:218-220` (`AStarReopenStep` / `AStarReopenTrace`) yields termination and
     exact shortest-path optimality on every finite positive-weight Euclidean network for all
     `k ∈ ℕ` (`Papers.arxiv_2208_00312.astarReopen_optimal_at_target`,
     `Papers.arxiv_2208_00312.astarReopen_terminates`,
     `Papers.arxiv_2208_00312.astarReopen_lookAhead_empty_optimal`).

## Formalized Results & Module Map

| Source Reference | Module | Key Declarations |
| --- | --- | --- |
| §4.1 Graphs, paths, shortest distance (`main.tex:149-165`) | `Defs.lean` | `WeightedDigraph`, `optDist`, `IsShortestPath`, `exists_shortest_acyclic_path` |
| §4.2–4.3 Dijkstra & A* (Alg. 1–2, `main.tex:167-236`) | `DijkstraAndAStar.lean` | `dijkstra_client_correct`, `dijkstra_binary_heap_logLinear`, `AStarTrace`, `astar_consistent_optimal_at_target`, `astar_consistent_terminates`, `dijkstra_optimal_at_target`, `isAdmissible_of_isConsistent`, `exists_admissible_not_consistent`, `card_paths_of_length_le_pow` |
| §4.4 Look-ahead & Alg. 3 (`main.tex:238-291`) | `Defs.lean`, `LookAhead.lean` | `cutPath`, `literalLookAhead`, `lookAhead`, `twoStepLookAhead`, `twoStepLookAhead_eq_lookAhead_two`, `le_lookAhead_of_isConsistent`, `lookAhead_empty_mono_steps`, `isAdmissible_lookAhead_empty`, `isConsistent_lookAhead_one_empty`, `astar_lookAhead_one_empty_optimal`, `astarReopen_lookAhead_empty_optimal` |
| §4.4 Disproofs & witness (`main.tex:242, 255-290`) | `Counterexamples.lean`, `ExactEuclideanCounterexample.lean` | `literalLookAhead_not_admissible`, `lookAhead_visited_not_admissible`, `lookAhead_two_empty_not_consistent`, `astar_twoStepLookAhead_suboptimal_road_network`, `astar_twoStepLookAhead_static_suboptimal_road_network`, `astar_twoStepLookAhead_suboptimal_exact_euclidean`, `nonvacuity_euclidean_road_network` |
| §5.2 Haversine formula (`main.tex:334-346`) | `Haversine.lean` | `haversineArg`, `haversineDist`, `unitSpherePoint`, `haversineArg_mem_Icc`, `haversineDist_eq_mul_angle`, `haversineDist_triangle`, `chordDist_le_haversineDist`, `isConsistent_haversine`, `isAdmissible_haversine` |

## Upstream Reuse

This formalization builds directly on canonical `Mathlib` and `CslibFrontier` components:

- **`Mathlib`**: `Digraph`, `Quiver.Path`, `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`,
  `InnerProductGeometry.angle` and `InnerProductGeometry.angle_le_angle_add_angle`, `ENNReal`/`NNReal`.
- **`CslibFrontier`**:
  - `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct` (`CslibFrontier.Algorithms.Lean.Dijkstra.Client`),
    recalled by `Papers.arxiv_2208_00312.dijkstra_client_correct` and bridged via
    `Papers.arxiv_2208_00312.ofCslibInstance` and `Papers.arxiv_2208_00312.optDist_ofCslibInstance`.
  - `Cslib.Algorithms.WordRAM.Dijkstra.logLinearStatement` (`CslibFrontier.Algorithms.WordRAM.Dijkstra.LogLinear`),
    recalled by `Papers.arxiv_2208_00312.dijkstra_binary_heap_logLinear`.
