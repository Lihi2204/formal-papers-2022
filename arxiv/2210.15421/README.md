# AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties (`arXiv:2210.15421`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Diego Ulisse Pizzagalli and Rolf Krause, *"AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties"* (`arXiv:2210.15421`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2210_15421` and are re-exported by [`Papers/arxiv_2210_15421.lean`](Papers/arxiv_2210_15421/).

## Source & Attribution

- **Title**: *AnyDijkstra, an algorithm to compute shortest paths on images with anytime properties*
- **Author(s)**: Diego Ulisse Pizzagalli, Rolf Krause
- **Copyright**: Copyright © 2022 Diego Ulisse Pizzagalli, Rolf Krause (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15421 (`arXiv:2210.15421v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Lattice.lean`](Papers/arxiv_2210_15421/Lattice.lean) | 4-connected lattice `L₄ = pathGraph H □ pathGraph W`, two-matrix and image-gradient edge weights, column-major indexing `S = j * H + i`, straight segment walks/costs (`colDist`, `rowDist`), turn counting (`walkTurns`), **Lemma 1**, and **Corollary 1**. |
| [`Algorithm.lean`](Papers/arxiv_2210_15421/Algorithm.lean) | Pure vertical/horizontal relaxation operators (`verticalRelax`, `horizontalRelax`, `anyDijkstraHalfStep`, `anyDijkstraDist`), transpose duality, idempotence, column-wise locality, anytime monotonicity and finite initialization, full `(BED, PRED, UPD)` state machine (`AnyDijkstraState`, `anyDijkstraState`) with exact `UPD`-pruning equivalence, and the $O(k \cdot n \cdot \sqrt{n})$ work bound. |
| [`Correctness.lean`](Papers/arxiv_2210_15421/Correctness.lean) | Soundness, sharp turn bounds (`2 * K - 2` arbitrary, `2 * K - 1` vertical-first), **Lemma 2**, fixed-point & stopping-criterion optimality, finite convergence (`K ≥ max 1 ((H * W + 1) / 2)`), acyclic `PRED` tree invariant & path reconstruction (for arbitrary nonnegative weights including zero-weight edges), uniqueness of reconstructed shortest paths, uniform-image 1-iteration convergence, and exact equivalence with `CslibFrontier` Dijkstra SSSP. |
| [`Hyperlattice.lean`](Papers/arxiv_2210_15421/Hyperlattice.lean) | $d$-dimensional orthogonal hyperlattice (`hyperLatticeGraph`), per-axis and full-cycle relaxation (`axisRelax`, `hyperCycleRelax`, `hyperAnyDijkstra`), anytime monotonicity, soundness, fixed-point optimality, and finite convergence. |
| [`Examples.lean`](Papers/arxiv_2210_15421/Examples.lean) | Worked 4-node lattice example (`paper.md:123`), strict anytime improvement & `K = 1` sharpness on `HV` L-shapes, `3 × 3` 3-turn corridor sharpness at `K = 2` & joint non-vacuity witness, and concrete `2 × 2 × 2` 3D hyperlattice witness. |

## Paper-to-Lean Mapping

Every mathematical definition, lemma, corollary, proof step, algorithmic property, and generalization in `paper.md` is formalized under `namespace Papers.arxiv_2210_15421`:

| Paper Item (`paper.md`) | Lean Declaration(s) |
| :--- | :--- |
| 4-connected lattice $L_4 = (V, E, w)$ (`paper.md:66, 103`) | `latticeGraph`, `latticeGraph_adj_iff`, `IsNonnegWeight`, `latticeGraph_reachable` |
| Two-matrix storage `(H-1, W)` & `(H, W-1)` (`paper.md:33`) | `twoMatrixWeight`, `twoMatrixWeight_vertical`, `twoMatrixWeight_horizontal`, `isNonnegWeight_twoMatrixWeight` |
| Image brightness-difference edge costs (`paper.md:67-68`) | `imageEdgeWeight`, `imageEdgeWeight_apply`, `isNonnegWeight_imageEdgeWeight` |
| Column-major linear indexing `S = (sj-1)*H + si` (`paper.md:43`) | `colMajorEquiv` (0-indexed `j * H + i`) |
| Lattice transposition (`paper.md:59, 76`) | `transposeCoord`, `transposeLatticeIso`, `transposeWeight`, `horizontalRelax_eq_transpose_verticalRelax` |
| Additive path cost $\xi(\Gamma) = \sum_{(i,j)\in\Gamma} w_{i,j}$ (`paper.md:105`) | `SimpleGraph.walkLength`, `SimpleGraph.vertexDist` (`CslibFrontier`), `IsShortestWalk` |
| `(BED, PRED, UPD)` state machine & `U[]` pruning (`paper.md:39-60`) | `AnyDijkstraState`, `initState`, `stepColToward`, `relaxColFrom`, `verticalSweepState`, `transposeState`, `horizontalSweepState`, `anyDijkstraHalfStepState`, `anyDijkstraState`, `anyDijkstraHalfStepState_bed_eq`, `anyDijkstraState_bed_eq` |
| Column-wise independence / communication-free parallelism (`paper.md:33, 76-77`) | `verticalRelax_col_locality`, `horizontalRelax_row_locality`, `verticalSweepState_col_locality` |
| Anytime monotonicity & finite initialization after 2 sweeps / 1 full iteration (`paper.md:33, 72`) | `anyDijkstraHalfStep_antitone`, `anyDijkstraDist_antitone`, `anyDijkstraHalfStep_lt_top_of_two_le`, `anyDijkstraDist_lt_top_of_pos`, `reconstructWalk_isPath_and_weight_le` |
| Computational complexity $O(k \cdot n \cdot \sqrt{n})$ (`paper.md:62, 128`) | `verticalSweepWork`, `horizontalSweepWork`, `anyDijkstraHalfStepWork`, `anyDijkstra_square_work_bound` |
| Uniform-color / constant-weight 1-iteration (2-sweep) convergence (`paper.md:68`) | `anyDijkstraDist_const_weight_eq_vertexDist_at_one`, `anyDijkstraDist_const_image_eq_zero_at_one` |
| **Lemma 1**: Every sub-path of a shortest path is a shortest path (`paper.md:107`) | `lemma_1_subpath_of_shortest`, `lemma_1_takeUntil_dropUntil_of_shortest` |
| **Corollary 1**: Straight sub-paths of shortest paths are shortest; straight-segment decomposition (`paper.md:111-112`) | `corollary_1_straight_subpath_of_shortest`, `StraightDecomp`, `corollary_1_shortest_path_decomposition` |
| **Lemma 2**: At iteration $K$, finds all shortest paths with at most $K - 1$ turns (`paper.md:114-119`) | `lemma_2_shortest_path_of_turns_le`, `straight_shortest_path_found_at_one`, `vh_L_shape_found_at_one`, `anyDijkstraHalfStep_le_walkLength_of_turns`, `anyDijkstraDist_le_walkLength_of_turns_le_two_mul_sub_two`, `anyDijkstraDist_le_walkLength_of_vertical_first` |
| **Worked 4-node lattice example** (`paper.md:123`) | `fourNodeImage`, `fourNodePathABD`, `fourNodePathACD`, `fourNode_example_correctness` |
| **Main Correctness & Convergence Proof**: stopping criterion, finite convergence, path reconstruction, uniqueness, & equivalence with classical Dijkstra (`paper.md:62, 71-72, 102, 121-125`) | `fixedPoint_eq_vertexDist`, `anyDijkstraDist_eq_vertexDist_of_fixed`, `anyDijkstraHalfStepState_converged_of_no_update`, `anyDijkstraDist_eq_vertexDist_of_ge`, `anyDijkstra_reconstructWalk_isShortest`, `anyDijkstra_reconstructWalk_eq_unique_shortest`, `latticeDijkstraInstance`, `anyDijkstra_eq_cslib_dijkstra_dist` |
| **N-dimensional hyperlattice generalization** (`paper.md:130`) | `HyperCoord`, `hyperLatticeGraph`, `axisSegmentWalk`, `axisDist`, `axisRelax`, `hyperCycleRelax`, `hyperAnyDijkstra`, `hyperAnyDijkstra_antitone`, `vertexDist_le_hyperAnyDijkstra`, `hyperAnyDijkstra_fixedPoint_eq_vertexDist`, `hyperAnyDijkstra_converges` |
| Sharpness & non-degenerate witnesses | `hv_anytime_strict_improvement`, `snake_three_turn_sharpness_and_nonvacuity`, `hyper3d_nonvacuity_witness` |

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph.pathGraph`, `SimpleGraph.boxProd` (`□`), `SimpleGraph.Walk` (`append`, `takeUntil`, `dropUntil`, `IsPath`), `Finset.inf'`, `WithTop ℝ`, `Prod.Lex`.
- **CslibFrontier**:
  - `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`: `SimpleGraph.walkLength`, `SimpleGraph.vertexDist`, `SimpleGraph.vertexDist_le`, `SimpleGraph.vertexDist_triangle`, `SimpleGraph.exists_isPath_walkLength_eq_vertexDist`.
  - `CslibFrontier.Algorithms.Dijkstra.Defs`: `Cslib.Algorithms.Dijkstra.Instance`, `Cslib.Algorithms.Dijkstra.Instance.dist`.
