# Distance Measures for Geometric Graphs (`arXiv:2209.12869`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sushovan Majhi and Carola Wenk, *Distance Measures for Geometric Graphs* (`arXiv:2209.12869`).

All 21 compiled definitions, lemmas, and propositions of the preprint—together with the unattained-infimum wiggle example (`fig:wiggle`) and a self-contained proof of strong `NP`-hardness of `3-PARTITION`—are proved unconditionally under standard Lean axioms with zero megatheorem axioms. One minor typographical omission in the second sentence of Lemma 2 (`lem:edge`, `main.tex:412`, omitting the factor `C_E` on deleted edges) is witnessed by a compiling counterexample and repaired in full; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Distance Measures for Geometric Graphs*
- **Author(s)**: Sushovan Majhi, Carola Wenk
- **Copyright**: Copyright © 2022 Sushovan Majhi, Carola Wenk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.12869 (`arXiv:2209.12869v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

Entrypoint: `Papers/arxiv_2209_12869.lean` (`Papers.arxiv_2209_12869`), exporting 11 submodules in `namespace Papers.arxiv_2209_12869`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `Point`, `edgeLen`, `edgeSegment`, `EmbeddedGraph`, `GeometricGraph` (`def:graph`), `GeometricGraphNoIsolated`, `EditOp`, `EditPath` (`def:path`), `EditPath.cost` (`def:edit-cost`), `ged` (`def:ged`), vertex/edge orbits & orbit costs. |
| `GED.lean` | Orbit cost lower bounds (`lem:vertex`, `lem:edge` with counterexample & repair), edit-path cost lower bound (`lem:part-1`), and `MetricSpace` structure for `GED` on `𝒢₀(ℝ^d)` (`prop:ged-metric`). |
| `GGD.lean` | `InexactMatching` (`def:pi`), `InexactMatching.cost` (`eqn:split-ggd`), `ggd` (`def:ggd`), volume-difference lower bound (`lem:vol`), `GGD` volume bounds (`prop:vol`), and `MetricSpace` structure for `GGD` on `𝒢₀(ℝ^d)` (`prop:ggd-metric`). |
| `Tightness.lean` | 1D/2D point constructors (`pt1`, `pt2`), `singleEdgeGraph`, wiggle example (`fig:wiggle`: `wiggle_ggd_eq`, `wiggle_ged_not_attained`, `wiggle_ged_eq`), and tightness of `GGD` vs `GED` in `ℝ¹` (`prop:tight`). |
| `Compare.lean` | Bi-Lipschitz comparison `GGD(G, H) ≤ GED(G, H) ≤ (1 + Δ (C_E / C_V)) GGD(G, H)` (`prop:compare`). |
| `ThreeDM.lean` | Strong `NP`-hardness of unary `ThreeDM` reduced from `Cslib.Complexity.PositiveOneInExactThreeSATThree_npHard`. |
| `ThreePartition.lean` | `3-PARTITION` (`def:3-part`), unary encoding `encThreePartitionUnary`, carry-free mixed-radix reduction `threeDMToThreePartition`, validity, and polynomial-time computability. |
| `ThreePartitionHardness.lean` | Soundness, completeness, and strong `NP`-hardness `threePartition_unary_npHard` of `3-PARTITION`. |
| `BlobGraph.lean` | `ProblemGGD` (Definition 10), strengthened volume-difference lower bound, and non-crossing planar 2D blob collections `blobCollectionGraph` (`fig:blob`, `fig:reduction`). |
| `BlobReduction.lean` | Master planar blob-graph reduction equivalence (`blobReduction_iff`) and general real-parameter reduction (`prop_hard_2D_reduction_real`). |
| `Complexity.lean` | Rational 2D graph input `GraphInput2D`, binary Turing-machine encoding `encGGDInstance2D` (via `Turing.MultiTapeTM.encRat` and `encNat`), polynomial-time reduction `threePartitionToGGD2D`, `NP`-hardness `problemGGD2D_npHard` (`prop:hard-2D`), and concrete YES/NO non-vacuity witnesses. |

## Paper Coverage

Every compiled definition, lemma, proposition, and worked example in `main.tex` (1,191 lines) is formalized in `namespace Papers.arxiv_2209_12869`:

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`def:graph`, L155–160) — Geometric Graph | `GeometricGraph`, `GeometricGraph.HasNoIsolatedVertex`, `GeometricGraphNoIsolated` | Faithful |
| Definition 2 (`def:path`, L204–212) — Edit Path | `EditOp`, `EditPath` | Faithful |
| Definition 3 (`def:edit-cost`, L222–226) — Cost of Edit Paths | `EditOp.cost`, `EditPath.cost` | Faithful |
| Definition 4 (`def:ged`, L229–235) — Geometric Edit Distance | `ged`, `ged_eq_sInf` | Faithful |
| Wiggle Example (`fig:wiggle`, L242–293) — Unattained GED Infimum | `wiggleG`, `wiggleH`, `wiggle_ggd_eq`, `wiggle_ged_not_attained`, `wiggle_ged_eq` | Faithful |
| Definition 5 (L318–326) — Orbit of a Vertex | `EditPath.vertexOrbit`, `EditPath.vertexEnd`, `EditPath.vertexOrbitCost` | Faithful |
| Lemma 1 (`lem:vertex`, L387–392) — Cost of Vertex Orbit | `vertexOrbitCost_ge` | Faithful |
| Definition 6 (L394–402) — Orbit of an Edge | `EditPath.edgeOrbit`, `EditPath.edgeEnd`, `EditPath.edgeOrbitCost` | Faithful |
| Lemma 2 (`lem:edge`, L407–414) — Cost of Edge Orbit | `edgeOrbitCost_ge`, `edgeOrbitCost_ge_of_deleted`, `edgeOrbitCost_literal_counterexample` | Repaired (see Notes) |
| Lemma 3 (`lem:part-1`, L454–462) — Edit Path Cost Lower Bound | `editPath_cost_ge_orbit_sum`, `editPath_cost_ge_lower_bound` | Faithful |
| Proposition 1 (`prop:ged-metric`, L464–467) — `GED` is a Metric | `ged_nonneg`, `ged_self`, `ged_symm`, `ged_triangle`, `ged_eq_zero_iff`, `gedMetricSpace` | Faithful |
| Definition 7 (`def:pi`, L545–551) — Inexact Matching | `InexactMatching`, `InexactMatching.toRel_spec` | Faithful |
| Definition 8 (`eqn:split-ggd`, L574–588) — Cost of a Matching | `InexactMatching.cost`, `InexactMatching.cost_eq_sums` | Faithful |
| Definition 9 (`def:ggd`, L590–594) — Geometric Graph Distance | `ggd`, `exists_matching_cost_eq_ggd` | Faithful |
| Lemma 4 (`lem:vol`, L598–607) — Matching Cost Volume Bound | `matchingCost_ge_vol_diff`, `matchingCost_ge_vol_diff_add_two_deleted` | Faithful |
| Proposition 2 (`prop:vol`, L668–673) — Bounding the `GGD` | `ggd_bounds_vol` | Faithful |
| Proposition 3 (`prop:ggd-metric`, L688–691) — `GGD` is a Metric | `ggd_nonneg`, `ggd_self`, `ggd_symm`, `ggd_triangle`, `ggd_eq_zero_iff`, `ggdMetricSpace` | Faithful |
| Proposition 4 (`prop:tight`, L742–746) — Tightness of `GGD` vs `GED` | `exists_graphs_ggd_and_ged_eq` | Faithful |
| Proposition 5 (`prop:compare`, L808–814) — Comparing `GED` and `GGD` | `ggd_le_ged`, `ged_le_mul_ggd`, `ggd_le_ged_and_ged_le_mul_ggd` | Faithful |
| Definition 10 (L920–923) — `PROBLEM GGD` | `ProblemGGD`, `problemGGD_iff_ggd_le`, `ProblemGGD2D` | Faithful |
| Definition 11 (`def:3-part`, L931–937) — Problem `3-PARTITION` | `ThreePartitionInstance`, `ThreePartition`, `threePartition_unary_npHard` | Faithful |
| Proposition 6 (`prop:hard-2D`, L941–947) — Hardness of `PROBLEM GGD` | `blobReduction_iff`, `prop_hard_2D_reduction_real`, `problemGGD2D_npHard` | Faithful |

## Upstream Dependencies

- **`Mathlib`**: `EuclideanSpace ℝ (Fin d)` for ambient points in `ℝ^d`, `Sym2` for undirected edges, `segment ℝ` / `openSegment ℝ` for straight-line embeddings, `MetricSpace` for Propositions 1 and 3, `Finset` / `Multiset` / `Real.sInf` / `Real.sqrt`.
- **`Cslib` & `CslibFrontier`**: `Cslib.Complexity.NPHard`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.PositiveOneInExactThreeSATThree_npHard` (base strong `NP`-hardness anchor), `Turing.MultiTapeTM.ComputableInPolyTime`, and standard binary/unary Turing-machine encodings (`encUnary`, `encNat`, `encIntBin`, `encRat`, `encPair`, `encList`).

## Formalization Notes

1. **Lemma 2 (`lem:edge`, `main.tex:407–414`, `arXiv:2209.12869`) — Missing `C_E` factor in deleted-edge specialization**:
   The display inequality of Lemma 2 (`main.tex:410`),
   $$\mathrm{Cost}_P(e) \ge C_E \big\lvert \lvert e \rvert - \lvert P(e) \rvert \big\rvert,$$
   holds unconditionally for all $C_E \ge 0$ (`Papers.arxiv_2209_12869.edgeOrbitCost_ge`). However, the follow-up sentence (`main.tex:412`) writes *"In particular, $\mathrm{Cost}_P(e) \ge \lvert e \rvert$ if $P$ eventually deletes $e$, i.e., $P(e) = \epsilon_E$"*, omitting the edge-cost coefficient $C_E$. When $0 < C_E < 1$, deleting a unit-length edge incurs orbit cost $C_E < 1 = \lvert e \rvert$; this is formally witnessed under standard Lean axioms by `Papers.arxiv_2209_12869.edgeOrbitCost_literal_counterexample` (with $C_V = 1$, $C_E = 1/2$, and a unit-length edge in $\mathbb{R}^1$). Restoring the coefficient gives the sharp specialization $\mathrm{Cost}_P(e) \ge C_E \lvert e \rvert$ (`Papers.arxiv_2209_12869.edgeOrbitCost_ge_of_deleted`), which is what Lemma 3 (`lem:part-1`) and Proposition 1 (`prop:ged-metric`) use downstream.

2. **Proposition 6 (`prop:hard-2D`, `main.tex:941–947`, `arXiv:2209.12869`) — Real-parameter reduction and Turing-machine `NP`-hardness**:
   Because Turing-machine inputs must be finitely encodable bitstrings, we formalize Proposition 6 at both levels:
   - `Papers.arxiv_2209_12869.prop_hard_2D_reduction_real` establishes the exact real-parameter planar blob-graph equivalence `I.HasPartition ↔ ProblemGGD C_V C_E G H τ` for arbitrary positive reals `C_V, C_E, τ : ℝ` using the exact formulas $x = \tau / (2 C_V (N+1) N B)$ and $L = \tau / (2 C_E (N+1))$ from `main.tex:1017`.
   - `Papers.arxiv_2209_12869.problemGGD2D_npHard` proves formal Turing-machine `NPHard encGGDInstance2D (ProblemGGD2D (C_V : ℝ) (C_E : ℝ))` for arbitrary positive rational cost coefficients `C_V, C_E : ℚ`, using standard binary encodings (`Turing.MultiTapeTM.encRat` and `encNat`) and a self-contained polynomial-time reduction chain from `PositiveOneInExactThreeSATThree_npHard` through unary `ThreeDM` and strongly `NP`-hard unary `3-PARTITION`.
   - `Papers.arxiv_2209_12869.threePartition_nonempty_witness`, `problemGGD2D_yes_witness`, and `problemGGD2D_no_witness` exhibit concrete non-degenerate YES and NO instances realized by 60-vertex and 84-vertex planar geometric graphs without isolated vertices.
