# Dynamic Time Warping Under Translation: Approximation Guided by Space-Filling Curves

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Karl Bringmann, Sándor Kisfaludi-Bak, Marvin Künnemann, Dániel Marx,
and André Nusser, *"Dynamic Time Warping Under Translation: Approximation Guided by Space-Filling
Curves"* (`arXiv:2203.07898`).

## Scope

Every core mathematical definition, lemma, observation, proposition, and theorem in
`arXiv:2203.07898` is proved with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero megatheorem or conjecture axioms.

- The main reduction (`thm:main`), exact `L_1` / `L_∞` algorithms (`Theorem 1`, Appendix B),
  fixed-translation lower-bound reduction (`prop:LB`, Appendix C), dense-box discretization
  (`obs:dense_box`, `lem:dense_cell`, `lem:correctness`), deterministic `O_d(n m^2 / ε^d)`
  decider, volume-packing update bounds (`lem:few_updates`, `lem:explicit_updates`), and
  simultaneous parallel DFS are formalized unconditionally.
- **Parameterized external data-structure corollaries:** Corollary 1 (`Õ(n m^{3/2} / ε^2)` in
  `ℝ^2`), Corollary 2 (`Õ(n m^{3/2} / ε^d)` in `ℝ^d`), and Introduction Theorem 2
  (`Õ(n^{5/2} / ε^2)` in `(ℝ^2, L_2)`) are proved conditionally on an explicit operational
  interface `Papers.arxiv_2203_07898.OfflineGridSPTradeoff` modeling the offline exact directed
  planar shortest-path trade-off `U(N) = Õ(N^r)`, `Q(N) = Õ(N^{1 - r})` (`r ∈ [0, 1/2]`) of
  Das et al. (`[DPGWN22]`). The underlying `DynamicGridSPSolver` interface is unconditionally
  inhabited by `Papers.arxiv_2203_07898.dpGridSPSolver` (matching the `r = 0` endpoint), and
  `Papers.arxiv_2203_07898.nonvacuity_witness_dtwt` witnesses joint satisfiability on concrete
  non-degenerate curves (`n = 3, m = 2` in `ℝ^2`, `d_DTW^T ≥ 3`).
- Approximation algorithms are stated for standard `0 < ε ≤ 1` (larger `ε > 1` reduces to
  `ε = 1`).

## Source & Attribution

- **Title**: *Dynamic Time Warping Under Translation: Approximation Guided by Space-Filling Curves*
- **Author(s)**: Karl Bringmann, Sándor Kisfaludi-Bak, Marvin Künnemann, Dániel Marx, André Nusser
- **Copyright**: Copyright © 2022 Karl Bringmann, Sándor Kisfaludi-Bak, Marvin Künnemann, Dániel Marx, André Nusser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07898 (`arXiv:2203.07898v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2203_07898` and are re-exported by
`Papers/arxiv_2203_07898.lean`. The formalization reuses `Mathlib` (`PiLp`, Lebesgue volume
theory, real analysis), `Cslib` (`Cslib.Algorithms.Lean.TimeM`, `Cslib.FreeM`), and
`CslibFrontier` (`Nat.Morton.column`/`Nat.Morton.row` in `DyadicZCurve.lean`;
`Cslib.Algorithms.Lean.lowerBound` and `Cslib.Query.lowerBoundQ` in `MainAlgorithm.lean`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Polygonal curves, `LpPoint d p`, `Traversal`, `dtw`, `dtwt`, `lem:lipschitz`, `lem:2n-approx`, node- and edge-weighted grid graphs `G_DTW`/`G_DTW^E`, and exact `O(nm)` DP (`dtwDP`, `gridEdgeDP`). |
| `ExactL1.lean` | `lem:l1_structure`, exact `O((nm)^{d+1})` / `O(n^{2(d+1)})` / `O(|C|^{2d} nm)` `L_1` algorithm, and `O((nm)^3)` / `O(n^6)` `L_∞` algorithm in `ℝ^2`. |
| `LowerBound.lean` | Curve concatenation gadget `prependGadget` and `prop:LB` reduction from fixed-translation DTW to DTW under translation. |
| `DenseBoxes.lean` | Grid rounding, bounding-box decomposition, `obs:dense_box`, `lem:dense_cell`, candidate set `Q`, `lem:correctness`, and deterministic `O_d(n m^2 / ε^d)` approximate decider. |
| `DyadicZCurve.lean` | `d`-dimensional dyadic tree, z-curve ordering (`DyadicCell.zCurve_eq_morton_two`), exact `O(d)` cell min/max `L_p` distance, and DFS shell partition. |
| `SpaceFillingUpdates.lean` | Open-cube Lebesgue volume packing (`card_shell_cells_le`), `lem:few_updates`, and `lem:explicit_updates`. |
| `ParallelDFS.lean` | Simultaneous multi-node DFS (`parallelDFS`, `parallelDFSActive`), global z-order sorting, work/update bounds, and weight-approximation soundness. |
| `DynamicDecider.lean` | `DynamicGridSPSolver`, exact DP inhabitant `dpGridSPSolver`, `mergeUpdatesAndQueries`, and `dynamicApproxDecider`. |
| `MainAlgorithm.lean` | Fuzzy `lowerBound` invariant, real-valued `lowerBoundQ` cost bound, `approxDTWT`, `thm:main`, `OfflineGridSPTradeoff`, Corollaries 1 & 2, Intro Theorem 2, and `nonvacuity_witness_dtwt`. |

## Results Map

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2203_07898.*`) |
| :--- | :--- |
| Intro Theorem 1 (`main.tex:154-156`) | `exactL1DTWT_time_le_equal` |
| Intro / App. B `L_∞` in `ℝ^2` (`main.tex:157, 549`) | `linfToL1Map`, `norm_linfToL1Map`, `exactLinf2DDTWT_correct`, `exactLinf2DDTWT_time_le_equal` |
| Intro Theorem 2 (`main.tex:169-171`) | `intro_thm2_l2_approx_dtwt` (given `OfflineGridSPTradeoff`) |
| Lemma `lem:lipschitz` (`main.tex:255-257, 506-514`) | `dtw_lipschitzWith`, `abs_dtw_translate_sub_le` |
| Lemma `lem:2n-approx` (`main.tex:260-262, 516-518`) | `dtw_tauStart_le` |
| `O(nm)` DTW grid-graph DP (`main.tex:265-273`) | `gridGraphDist_eq_dtw`, `dtwDP_eq_dtw`, `gridEdgeDist_eq_gridGraphDist`, `gridEdgeDP_eq_gridEdgeDist` |
| Observation `obs:dense_box` (`main.tex:332-334`) | `card_denseBoxes_le`, `card_denseBoxes_le_two` |
| Lemma `lem:dense_cell` (`main.tex:339-341, 521-523`) | `exists_denseBox_neighbor_of_dtwt_le` |
| Lemma `lem:correctness` (`main.tex:354-356, 525-532`) | `dtwt_gt_of_forall_candidate_gt`, `dtwt_gt_of_forall_candidate_gt_two` |
| Deterministic `O(n m^2 / ε^2)` decider (`main.tex:353-358`) | `cubicApproxDecider_spec`, `cubicApproxDecider_time_le` |
| Lemma `lem:few_updates` (`main.tex:385-431`) | `dfsPartition_approx`, `dfsPartition_length_le`, `DyadicCell.zCurve_eq_morton_two` |
| Lemma `lem:explicit_updates` & parallel DFS (`main.tex:434-451`) | `dfsUpdatesTimed_time_le`, `parallelDFS_sorted`, `parallelDFS_time_le`, `parallelDFSActive_maintains_approx` |
| Theorem `thm:main` (`main.tex:458-460, 534-544`) | `dynamicApproxDecider_spec`, `dynamicApproxDecider_time_le`, `main_approx_dtwt`, `main_approx_dtwt_two` |
| Corollary 1 (`main.tex:471-474`) | `corollary_two_dim_approx_dtwt` (given `OfflineGridSPTradeoff`) |
| Corollary 2 (`main.tex:478-481`) | `corollary_d_dim_approx_dtwt` (given `OfflineGridSPTradeoff`) |
| Appendix B Lemma `lem:l1_structure` (`main.tex:556-562`) | `exists_l1_corner_minimizer` |
| Appendix B `O((nm)^{d+1})` & Sec. B.2 (`main.tex:577-589`) | `exactL1DTWT_correct`, `exactL1DTWT_time_le`, `exactL1DTWT_time_le_constCoords` |
| Appendix C Proposition `prop:LB` (`main.tex:603-625`) | `dtwt_prependGadget_eq_dtw`, `dtwt_prependGadget_eq_dtw_lp`, `approx_dtw_of_approx_dtwt` |

## Formalization Notes

- **Rotation angle for the `L_∞`-to-`L_1` reduction in `ℝ^2` (`main.tex:157, 549`, `arXiv:2203.07898`):**
  The source text remarks that in `ℝ^2` one transforms an `L_∞` instance into an `L_1` instance by
  "rotating by `π/2` and scaling by `1/√2`". Rotating `(1, 0)` by `π/2` and scaling by `1/√2`
  yields `(0, 1/√2)`, whose `L_1` norm is `1/√2 ≠ 1 = ‖(1, 0)‖_∞`, as verified by
  `Papers.arxiv_2203_07898.rotHalfPiScale_ne_linf_norm`. The intended transformation is rotation
  by `π/4` scaled by `1/√2` (equivalently `(x, y) ↦ ((x + y)/2, (x - y)/2)`), formalized as
  `Papers.arxiv_2203_07898.linfToL1Map`, which is an exact linear isometry from `(ℝ^2, L_∞)` to
  `(ℝ^2, L_1)` (`Papers.arxiv_2203_07898.norm_linfToL1Map`) and establishes the claimed
  `O((nm)^3)` (`O(n^6)`) exact algorithm (`Papers.arxiv_2203_07898.exactLinf2DDTWT_correct`,
  `Papers.arxiv_2203_07898.exactLinf2DDTWT_time_le_equal`).
