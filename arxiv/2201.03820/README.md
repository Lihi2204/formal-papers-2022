# Eternal Vertex Cover on Bipartite and Co-Bipartite Graphs (`arXiv:2201.03820v1`)

Lean 4 (`v4.36.0`) formalization of Neeldhara Misra and Saraswati Girish Nanoti, *"Eternal Vertex
Cover on Bipartite and Co-Bipartite Graphs"* (`arXiv:2201.03820v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `megatheorem`
axioms.

### Scope Summary

- **Formalized faithfully**: All definitions, structural claims, hardness/incompressibility
  results for bipartite graphs of diameter six (**Theorem 1**, bipartite part; Propositions 1–2;
  Lemma 1; Claims 1–3), and the polynomial-time algorithm and full structural characterization of
  `evc(G)` on co-bipartite graphs (**Theorem 2**; Claim 4; Lemmas 2–6).
- **Refuted key results (omitted broken claims)**: The split-graph reduction (`main.tex:1868`) and
  the split-graph part of **Theorem 1** (`main.tex:434–436`, `1872–1874`) are unconditionally
  refuted under standard Lean axioms. Eternal Vertex Cover (`SplitEVC`) and Eternal Connected
  Vertex Cover (`SplitECVC`) on finite split graphs admit exact closed-form characterizations,
  polynomial-time algorithms (`∈ P`), and polynomial kernels/compressions. Accordingly, the false
  split-graph `NP`-hardness and no-polynomial-compression claims are omitted (see
  `## Refuted Key Results` and `## Formalization Notes`).

## Source & Attribution

- **Title**: *Eternal Vertex Cover on Bipartite and Co-Bipartite Graphs*
- **Author(s)**: Neeldhara Misra, Saraswati Girish Nanoti
- **Copyright**: © 2022 N. Misra and S. Nanoti
- **Source**: https://arxiv.org/abs/2201.03820v1 (`arXiv:2201.03820v1`, submitted 2022-01-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2201_03820.lean` — Root module re-exporting all submodules under
  `namespace Papers.arxiv_2201_03820`.
- `Papers/arxiv_2201_03820/Defs.lean` — Eternal Vertex Cover (`EVC`) and Eternal Connected Vertex
  Cover (`ECVC`) defender strategies, invariant-family characterizations, `evc` and `mvc`,
  co-bipartite graphs (`IsCobipartite`), path-shifting guard reconfiguration, and encoded decision
  problems on `Cslib.Complexity.Graph`.
- `Papers/arxiv_2201_03820/Parameterized.lean` — Polynomial parameter transformations
  (`IsPolyParamTransformation`, `PolyParamReducible`, Proposition 1), Red-Blue Dominating Set
  (`RBDS`), OR-cross-composition from `SAT`, and Proposition 2.
- `Papers/arxiv_2201_03820/BipartiteConstruction.lean` — Literal Section 3 bipartite graph gadget
  `bipartiteConstruction`, Claims 1–3, forward/backward guard reconfiguration, diameter-6 bounds,
  and polynomial-time computability.
- `Papers/arxiv_2201_03820/BipartiteHardness.lean` — Padded exact-diameter-6 polynomial parameter
  transformation `rbdsToEVC` (Lemma 1) and **Theorem 1 (bipartite graphs of diameter six)** for
  both `EVC` and `ECVC`.
- `Papers/arxiv_2201_03820/SplitGraphs.lean` — Literal split-graph construction `splitConstruction`,
  counterexample `rbdsCycle6`, disproof `splitReduction_not_equivalent`, and exact structural
  characterizations `hasEternalVertexCover_splitGraph_iff` and
  `hasEternalConnectedVertexCover_splitGraph_iff`.
- `Papers/arxiv_2201_03820/SplitPolyTime.lean` — Polynomial-time deciders `splitDeciderEVC` and
  `splitDeciderECVC`, proving `splitEVC_mem_P`, `splitECVC_mem_P`, polynomial
  kernels/compressions, and unconditional disproofs of the split-graph part of Theorem 1.
- `Papers/arxiv_2201_03820/Cobipartite.lean` — Normalized co-bipartitions
  (`IsNormalizedCobipartition`), Claim 4, Lemmas 2–6, and the unified formula `evc_cobipartite_eq`.
- `Papers/arxiv_2201_03820/CobipartitePolyTime.lean` — Polynomial-time complement 2-coloring,
  normalization, and decider `cobipDeciderEVC`, proving **Theorem 2** (`cobipartiteEVC_mem_P`),
  together with non-degenerate joint-hypothesis witnesses (`cobipartite_nonvacuity_witness`).

## Theorem Correspondence

All Lean declarations live in `namespace Papers.arxiv_2201_03820` (prefix omitted in the table for
brevity).

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Definitions: EVC / ECVC (`main.tex:120–145`) | `IsGuardMove`, `DefenderStrategy`, `ConnectedDefenderStrategy`, `HasEternalVertexCover`, `HasEternalConnectedVertexCover`, `evc`, `mvc` | Faithful |
| Definitions: Poly kernel, poly compression, PPT (`main.tex:496–513`) | `Cslib.Complexity.HasPolyKernel`, `Cslib.Complexity.HasPolyCompression`, `IsPolyParamTransformation`, `PolyParamReducible` | Faithful |
| Proposition 1 (`main.tex:514–518`) | `hasPolyCompression_of_polyParamReducible` | Faithful |
| Proposition 2 (`main.tex:520–524`) | `RBDS_npHard`, `coNP_subset_NPPoly_of_hasPolyCompression_RBDS`, `NP_subset_coNPPoly_of_hasPolyCompression_RBDS`, `not_hasPolyCompression_RBDS` | Faithful |
| Lemma 1 (`main.tex:532–535`, `1860–1866`) | `lem_bipartite_evc`, `lem_bipartite_ecvc`, `lem_bipartite_general_evc`, `lem_bipartite_general_ecvc` | Faithful (padded for exact diameter 6; see notes) |
| Claim 1 (`main.tex:587–593`) | `claim_mvc_bipartiteConstruction` | Faithful |
| Claim 2 (`main.tex:595–615`) | `claim_invariant_bipartiteConstruction` | Faithful |
| Claim 3 & Forward/Backward (`main.tex:877–1848`) | `bipartiteConstruction_forward`, `bipartiteConstruction_backward` | Faithful |
| Theorem 1, bipartite diameter-6 part (`main.tex:434–436`, `1872–1874`) | `bipartiteDiamSixEVC_npHard`, `bipartiteDiamSixECVC_npHard`, `coNP_subset_NPPoly_of_hasPolyCompression_bipartiteDiamSixEVC`, `NP_subset_coNPPoly_of_hasPolyCompression_bipartiteDiamSixEVC`, `not_hasPolyCompression_bipartiteDiamSixEVC`, `not_hasPolyKernel_bipartiteDiamSixEVC`, and `ECVC` counterparts | Faithful |
| Split-graph reduction (`main.tex:1868`) | `splitConstruction_hasECVC_add_two`, `splitConstruction_always_yes`, `rbdsCycle6_valid`, `rbdsCycle6_notMem_RBDS`, `splitReduction_not_equivalent` | **Refuted** (see `## Refuted Key Results`) |
| Theorem 1, split-graph part (`main.tex:434–436`, `1872–1874`) | `hasEternalVertexCover_splitGraph_iff`, `hasEternalConnectedVertexCover_splitGraph_iff`, `splitEVC_mem_P`, `splitECVC_mem_P`, `splitEVC_hasPolyKernel`, `splitEVC_hasPolyCompression`, `splitECVC_hasPolyKernel`, `splitECVC_hasPolyCompression`, `NP_subset_P_of_splitEVC_npHard`, `NP_subset_P_of_splitECVC_npHard` | **Refuted** (see `## Refuted Key Results`) |
| Claim 4 (`main.tex:1916–1970`) | `claim_vc_cobipartite` | Faithful |
| Lemma 2 (`main.tex:1972–3223`) | `lemma_cobipartite_big` | Faithful |
| Lemma 3 (`main.tex:3225–3229`) | `lemma_cobipartite_p_eq_zero` | Faithful |
| Lemma 4 (`main.tex:3231–3240`) | `lemma_cobipartite_p_eq_one` | Faithful |
| Lemma 5 (`main.tex:3242–3435`) | `lemma_cobipartite_p_eq_two_q_eq_two` | Faithful |
| Lemma 6 (`main.tex:3437–3688`) | `lemma_cobipartite_p_eq_two_q_gt_two` | Faithful |
| Theorem 2 (`main.tex:440–442`, `1905–1907`, `3690`) | `evc_cobipartite_eq`, `cobipartiteEVC_mem_P`, `cobipartite_nonvacuity_witness` | Faithful |

## Refuted Key Results

1. **Section 3 split-graph reduction (`main.tex:1868`, `arXiv:2201.03820v1`)** — disproved by
   `Papers.arxiv_2201_03820.splitReduction_not_equivalent`,
   `Papers.arxiv_2201_03820.splitConstruction_hasECVC_add_two`, and
   `Papers.arxiv_2201_03820.splitConstruction_always_yes` (standing-hypothesis witness
   `Papers.arxiv_2201_03820.rbdsCycle6_valid`, NO-instance proof
   `Papers.arxiv_2201_03820.rbdsCycle6_notMem_RBDS`). Making `B ∪ {★}` a clique makes
   `B ∪ {★, †}` a connected eternal vertex cover of size `|B| + 2` for *every* `RBDSInstance`, so
   the connected 6-cycle NO-instance `rbdsCycle6` (`|B| = 3`, `k = 1`, all standing hypotheses
   satisfied) maps to a split YES-instance of both `EVC` and `ECVC` at budget `|B| + k + 2 = 6`.
2. **Theorem 1, split-graph part (`main.tex:434–436`, `1872–1874`, `arXiv:2201.03820v1`)** —
   disproved by `Papers.arxiv_2201_03820.splitEVC_mem_P`,
   `Papers.arxiv_2201_03820.splitECVC_mem_P`, `Papers.arxiv_2201_03820.splitEVC_hasPolyKernel`,
   `Papers.arxiv_2201_03820.splitEVC_hasPolyCompression`,
   `Papers.arxiv_2201_03820.splitECVC_hasPolyKernel`,
   `Papers.arxiv_2201_03820.splitECVC_hasPolyCompression`,
   `Papers.arxiv_2201_03820.NP_subset_P_of_splitEVC_npHard`, and
   `Papers.arxiv_2201_03820.NP_subset_P_of_splitECVC_npHard` (via the exact closed-form
   characterizations `Papers.arxiv_2201_03820.hasEternalVertexCover_splitGraph_iff` and
   `Papers.arxiv_2201_03820.hasEternalConnectedVertexCover_splitGraph_iff`). Both `SplitEVC` and
   `SplitECVC` belong to `P`, unconditionally admit polynomial kernels and compressions
   parameterized by `k`, and `NP`-hardness of either implies `NP ⊆ P`.

Downstream results not formalized (depend on refuted Theorem 1 split-graph claim and Section 3 split-graph reduction): the split-graph `NP`-hardness and no-polynomial-compression assertions of Theorem 1 (`main.tex:434–436`, `1872–1874`) for `SplitEVC` and `SplitECVC`.

## Formalization Notes

1. **Split-graph reduction and Theorem 1 split-graph claim (`main.tex:434–436`, `1868`, `1872–1874`, `arXiv:2201.03820v1`)**:
   In Section 3 (`main.tex:1868`), making `B ∪ {★}` a clique turns the bipartite gadget into a
   split graph whose independent set is `R ∪ {†} ∪ D_★ ∪ D_B` (where every `v ∈ R ∪ D_★ ∪ D_B`
   has neighborhood contained in `B ∪ {★, †}`). Because every edge of `splitConstruction x` is
   incident to `B ∪ {★, †}` and every two vertices of `B ∪ {★}` are adjacent, any attack on an
   edge incident to `D_B` or `R` can be absorbed by shifting guards along a short path through
   `B ∪ {★}` without moving off `B ∪ {★, †}`. Thus `|B| + 2` guards always suffice for both `EVC`
   and `ECVC` (`splitConstruction_hasECVC_add_two`, `splitConstruction_always_yes`), yielding the
   concrete connected 6-cycle counterexample `rbdsCycle6` (`rbdsCycle6_valid`,
   `rbdsCycle6_notMem_RBDS`, `splitReduction_not_equivalent`). More generally, on any finite split
   graph `G = (K ∪ I, E)` with `K` a maximal clique, if no vertex of `I` has a neighbor in `K` then
   `evc(G) = |K| - 1`; otherwise `evc(G) = |K|` iff `SplitTight G K I` holds (some vertex of `K`
   has no neighbor in `I`, or every non-isolated vertex of `I` has at least two neighbors in `K`
   together with a private clique neighbor in `K`), and `evc(G) = |K| + 1` otherwise
   (`hasEternalVertexCover_splitGraph_iff`), with the matching characterization for `ECVC`
   (`hasEternalConnectedVertexCover_splitGraph_iff`). Testing these conditions via degree-sorted
   candidate cliques runs in polynomial time (`splitEVC_mem_P`, `splitECVC_mem_P`), immediately
   yielding polynomial kernels and compressions (`splitEVC_hasPolyKernel`,
   `splitEVC_hasPolyCompression`, `splitECVC_hasPolyKernel`, `splitECVC_hasPolyCompression`) and
   showing that `NP`-hardness implies `NP ⊆ P` (`NP_subset_P_of_splitEVC_npHard`,
   `NP_subset_P_of_splitECVC_npHard`), refuting the split-graph part of Theorem 1.

2. **Exact diameter six in Section 3 (`main.tex:532–535`, `1849–1859`, `arXiv:2201.03820v1`)**:
   For the literal Section 3 construction `bipartiteConstruction`, every pair of vertices has
   distance at most `6` (`bipartiteConstruction_ediam_le_six`), and exact diameter `6` holds
   whenever two distinct blue vertices share no common red neighbor
   (`bipartiteConstruction_ediam_eq_six_of_no_common_neighbor`). If every pair of blue vertices
   shares a common red neighbor (for example, when a single red vertex dominates all of `B`), then
   the distance between any two pendant vertices in `D_B` is `4`, so the literal gadget has
   diameter `5` rather than `6`. To satisfy the exact-diameter-6 predicate `G.ediam = 6` for *all*
   `RBDS` inputs (including degenerate inputs with `|B| = 0`, `k = 0`, `k ≥ |B|`, or an undominated
   blue vertex), `rbdsToEVC` applies `padRBDS` (adjoining one isolated red-blue edge `(f, f)` and
   incrementing `k` by `1`, which preserves `RBDS` membership, increases `|B|` and `k` by `1`, and
   guarantees that the dummy blue vertex shares no red neighbor with any original blue vertex) on
   non-degenerate inputs (`0 < k < |B|`) and outputs the 7-vertex path `path7Graph` (with guard
   budget `6` or `1`) on degenerate inputs. This yields a genuine polynomial parameter
   transformation (`lem_bipartite_evc`, `lem_bipartite_ecvc`) with overall parameter bound
   `(rbdsToEVC x).k ≤ |B| + k + 6` (`rbdsToEVC_param_le`).

3. **Minor local exposition adjustments in Section 4 proofs (`main.tex:2532`, `2538`, `3446`, `arXiv:2201.03820v1`)**:
   Every Section 4 lemma and theorem statement (`claim_vc_cobipartite`, `lemma_cobipartite_p_eq_zero`,
   `lemma_cobipartite_p_eq_one`, `lemma_cobipartite_p_eq_two_q_eq_two`,
   `lemma_cobipartite_p_eq_two_q_gt_two`, `lemma_cobipartite_big`, and `cobipartiteEVC_mem_P`)
   holds verbatim as stated. In three local proof steps, the formal proofs in `Cobipartite.lean`
   adjust minor typographical slips in the informal text:
   - `main.tex:2532` (Lemma 2, Case 3b, item 4): the guard at `b_{k+1}` moves across the attacked
     edge to `b_j` while the guard at `a_r` refills `b_{k+1}` (preserving a cover in `S_{r,j}`).
   - `main.tex:2538` (Lemma 2, Case 3b, item 6): the middle subcase lands in `S_{i,t}` rather than
     `S_{i,s}`.
   - `main.tex:3446` (Lemma 6, Case 2): from a configuration in `S_{2,i}`, the attacking edge
     forcing a move into `S_{1,i}` is `a_1 a_2` rather than `b_1 b_2`.

## Upstream Reuse

This formalization builds directly on canonical upstream definitions and theorems:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsBipartite`, `SimpleGraph.vertexCoverNum`,
  `SimpleGraph.IsVertexCover`, `SimpleGraph.IsClique`, `SimpleGraph.IsIndepSet`,
  `SimpleGraph.ediam`, `SimpleGraph.edist`, `SimpleGraph.Connected`.
- **PaperLib**: `PaperLib.SimpleGraph.IsSplit` (`PaperLib.Combinatorics.StructuralDecomposition.Split`).
- **Cslib & CslibFrontier**: `Cslib.Complexity.Graph`, `Cslib.Complexity.P`, `Cslib.Complexity.NP`,
  `Cslib.Complexity.NPHard`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.CNF`,
  `Cslib.Complexity.SAT`, `Cslib.Complexity.SAT_npComplete`, `Cslib.Complexity.HasPolyKernel`,
  `Cslib.Complexity.HasPolyCompression`, `Cslib.Complexity.ORCrossComposition`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_orCrossComposition_polyCompression`,
  `Cslib.Complexity.NP_subset_coNPPoly_of_orCrossComposition_polyCompression`, and
  `Turing.MultiTapeTM.ComputableInPolyTime`.
