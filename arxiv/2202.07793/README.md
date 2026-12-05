# Formalization of "Heuristic computation of exact treewidth" (`arXiv:2202.07793`)

A complete, `sorry`-free Lean 4 formalization of the mathematical definitions, propositions,
observations, and exact-certification invariants from Hisao Tamaki, *Heuristic computation of
exact treewidth* (`arXiv:2202.07793`). All proofs depend strictly on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and build directly on canonical `SimpleGraph`
tree-decomposition, treewidth, chordal-graph, junction-tree, clique-sum, and graph-minor
carriers from `Mathlib` and `PaperLib`.

## Source & Attribution

- **Title**: *Heuristic computation of exact treewidth*
- **Author(s)**: Hisao Tamaki
- **Copyright**: © 2022 Hisao Tamaki
- **Source**: https://arxiv.org/abs/2202.07793 (`arXiv:2202.07793`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2202_07793` and are re-exported by the root
module [`Papers/arxiv_2202_07793.lean`](Papers/arxiv_2202_07793/).

| Module | Role |
| --- | --- |
| `Defs.lean` | Core graph-theoretic definitions (§1–§4) and full-component separator characterizations |
| `TreeSeparation.lean` | Tree edge-splitting (`treeSide`), adhesion separation, torso walk-compression, and TD gluing (`glueTree`) |
| `AlmostCliqueDecomp.lean` | Proposition 1 (`proposition_acs_dec`) and Bodlaender–Koster almost-clique safety |
| `TriangulationPMC.lean` | Optimal minimal triangulations, Bouchitté–Todinca optimality, Parra–Scheffler, and PMC structure |
| `SolutionMerge.lean` | Section 3 non-crossing PMCs, maximal-clique dichotomy on `torso G (N[C] ∩ N[D])`, and merged TD |
| `ContractionLattice.lean` | Contraction lattice `2^F`, Proposition 2 (`proposition_critical`), Observations 1–2 on `ncs`, `BreakFill`/`Lift`, min-cut criterion, and §5 exact certification |
| `Witnesses.lean` | Concrete non-degenerate joint-hypothesis witnesses and the §4.4 min-cut sharpness witness |

## Correspondence with Source Paper

Every mathematical claim in the source paper (`main.tex`, Sections 1–5; Section 6
contains empirical Java benchmarks with no mathematical claims) is formalized as follows:

| Source reference (`main.tex`) | Mathematical statement | Lean declaration (`Papers.arxiv_2202_07793.*`) |
| --- | --- | --- |
| §1–§2 (`154–166`, `314–347`) | Optimal minimal triangulations, `tw_{Π(G)}(G) = tw(G)`, and `tw(G) ≤ k ↔ tw_{Π_{k+1}(G)}(G) ≤ k` | `exists_isMinimalTriangulation_treewidth_eq`, `admitsTreeDecompositionOfWidthLe_potentialMaximalCliques`, `treewidthWRT_potentialMaximalCliques_eq`, `treewidth_le_iff_treewidthWRT_potentialMaximalCliquesLe` |
| §2 (`361–370`) | Forest contractions `G / F` are minors with `tw(G / F) ≤ tw(G)` | `isMinor_contractForest`, `treewidth_contractForest_le` |
| §2 (`401–406`) | Every almost-clique minimal separator is safe for `tw(G)` (Bodlaender–Koster) | `isSafeSeparator_of_isAlmostClique_isMinimalSep` |
| **Proposition 1** (§2, `415–424`) | For an almost-clique separator decomposition `A`, `tw(G) = max_i tw(G_i)` with combined TD, and each torso `G_i` is a minor of `G` | `proposition_acs_dec`, `treewidth_eq_sup_torso_of_isAlmostCliqueSepDecomp`, `exists_combined_treeDecomposition_of_isAlmostCliqueSepDecomp`, `torso_isMinor_of_isAlmostCliqueSepDecomp` |
| §3 (`462–465`, `494–497`) | Distinct non-crossing PMCs `X, Y` have unique separating components `C` (`Y ⊆ N[C]`) and `D` (`X ⊆ N[D]`) | `NonCrossingPMCs.symm`, `existsUnique_component_of_nonCrossingPMCs` |
| §3 (`476–478`) | Every maximal clique of a minimal triangulation `Ĥ` of `torso G (N[C] ∩ N[D])` is a PMC or minimal separator of `G` | `maximalClique_torso_merge_pmc_or_minSep` |
| §3 (`478–486`) | Merging `H_X`, `H_Y`, and PMC maximal cliques of `Ĥ` admits a merged TD of width `≤ max(tw(H_X), tw(H_Y), tw(Ĥ))` | `exists_merged_treeDecomposition_of_triangulations`, `treewidthWRT_merge_le`, `admitsTreeDecompositionOfWidthLe_iff_exists_isMinimalTriangulation` |
| §4.1 (`580–608`) | Contraction lattice `Λ(G, F)` order-isomorphic to `2^F` (`F` a forest), existence of `ML(G, F)`, and `H_∅ ∈ COV(G, F)` when `tw(G / F) < tw(G)` | `isMinor_contractForest_of_le`, `treewidth_contractForest_anti`, `contractionSetoid_antitone_iff_subset_of_isAcyclic`, `contractionSetoid_injOn_of_isAcyclic`, `exists_minimalLifted_of_lt`, `isCovered_empty_of_lt` |
| **Proposition 2** (§4.3, `650–664`) | If `e` is critical for `F` and `H_A` is unlifted, then `e` is critical for `F \ A` | `proposition_critical` |
| **Observations 1 & 2** (`673–685`) | `ncs_k(A, e) > 0` iff `H_A` is unlifted; `ncs_k(A, e) = 0` iff `H_A` is lifted | `ncs_pos_of_isUnlifted`, `ncs_eq_zero_of_isLifted`, `ncs_pos_iff_isUnlifted` |
| §4.3 (`694–707`) | Theoretical termination and correctness of `BreakFill` | `breakFill_terminates_lifted` |
| §4.4 (`721–724`) | Step 2 criticality invariant of `Lift` | `isCriticalFill_of_lift_step` |
| §4.4 (`736–738`) | Sharp min-cut criterion for lifting `H_∅` (see Formalization Notes) | `hasTreewidthLe_addFill_iff_of_minCut_gt`, `treewidth_gt_of_minCut_gt_of_addFill_gt`, `exists_sharpness_minCut_eq_k_diamond_fin4` |
| §5 (`750–788`) | Overall lower-bound minor certificate, upper-bound combined TD, and exact treewidth when bounds match | `overall_minor_certificate`, `overall_lower_bound_le_treewidth`, `overall_treewidth_le_upper_bound`, `overall_exact_treewidth_of_bounds_eq` |

## Upstream Reuse

The formalization directly reuses canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and
theorems rather than re-implementing them:

- **`PaperLib.Combinatorics.GraphMinor.Treewidth`**: `SimpleGraph.IsTreeDecomposition`,
  `SimpleGraph.IsTreeDecompositionOfWidthLe`, `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth`,
  `SimpleGraph.IsMinor.treewidth_le`, `SimpleGraph.treewidth_le_iff_exists_isChordal_supergraph`,
  `SimpleGraph.IsChordal.treewidth_eq_cliqueNum_sub_one`,
  `SimpleGraph.IsTreeDecomposition.exists_subset_bag_of_isClique`,
  `SimpleGraph.HasTreewidthLe.card_le_of_isClique`, `SimpleGraph.treewidth_top`.
- **`PaperLib.Combinatorics.GraphMinor.Contraction`** and
  **`PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor`**: `SimpleGraph.IsConnectedSetoid`,
  `SimpleGraph.quotientGraph`, `SimpleGraph.IsConnectedSetoid.isMinor_quotientGraph`,
  `SimpleGraph.IsMinor`, `SimpleGraph.IsMinor.of_le`, `SimpleGraph.isMinor_induce`.
- **`PaperLib.Combinatorics.SimpleGraph.Chordal.{Defs,Elimination,JunctionTree}`**:
  `SimpleGraph.IsChordal`, `SimpleGraph.IsVertexSep`, `SimpleGraph.IsMinVertexSep`,
  `SimpleGraph.IsChordal.isClique_of_isMinVertexSep`, `SimpleGraph.IsJunctionTree`,
  `SimpleGraph.IsChordal.exists_isJunctionTree`,
  `SimpleGraph.IsTreeDecomposition.isChordal_of_forall_isClique`.
- **`PaperLib.Combinatorics.GraphMinor.CliqueSum`**: `SimpleGraph.cliqueSum`,
  `SimpleGraph.IsChordal.cliqueSum`, `SimpleGraph.treewidth_cliqueSum`.
- **`Mathlib.Combinatorics.SimpleGraph.{Acyclic,DeleteEdges,Operations}`**:
  `SimpleGraph.IsAcyclic`, `SimpleGraph.isAcyclic_iff_forall_adj_isBridge`,
  `SimpleGraph.isBridge_iff`, `SimpleGraph.deleteEdges`, `SimpleGraph.edge`.

## Formalization Notes

- **Min-cut threshold in Section 4.4 (`arXiv:2202.07793`, `main.tex` lines 736–738)**:
  In the heuristic discussion of `Lift`, the source text writes: *"Indeed, if the size of this
  cut is as large as $k$, then no separator of cardinality at most $k$ crosses $e$ and therefore we
  have $\mathrm{tw}(H_\emptyset) > 0$."* Two slight imprecisions occur in this remark:
  1. For a separator of cardinality at most $k$ to be excluded, the minimum $u''$–$v''$ vertex cut
     must be **strictly greater than $k$** (`k < S.ncard`, i.e., at least $k + 1$), rather than
     merely at least $k$ (`k ≤ S.ncard`). At minimum cut equal to $k$, a size-$k$ separator can
     still cross $e$ and appear as a bag adhesion in a width-$k$ tree-decomposition (whose bags
     have size at most $k + 1$).
  2. The intended conclusion when $e$ lifts $G + e$ above $k$ is $\mathrm{tw}(H_\emptyset) > k$
     rather than $\mathrm{tw}(H_\emptyset) > 0$.

  Both points are verified in Lean under standard Lean axioms:
  - **Counterexample at minimum cut $= k$**: `Papers.arxiv_2202_07793.exists_sharpness_minCut_eq_k_diamond_fin4`
    exhibits the 4-vertex diamond graph $G = K_4 - \{0, 2\}$ with $u = 0$, $v = 2$, $F = \bot$, and
    $k = 2$: every $0$–$2$ vertex separator has cardinality at least $2 = k$, adding $\{0, 2\}$
    yields $K_4$ of treewidth $3 > 2$ (so $\{0, 2\}$ is critical), yet $\{1, 3\}$ is a crossing
    separator of cardinality $2 \le k$ and $\mathrm{tw}(G) = 2$ (not $> 2$).
  - **Sharp repaired theorem**: `Papers.arxiv_2202_07793.hasTreewidthLe_addFill_iff_of_minCut_gt`
    and `Papers.arxiv_2202_07793.treewidth_gt_of_minCut_gt_of_addFill_gt` establish that when
    every $u''$–$v''$ vertex separator has cardinality strictly greater than $k$,
    `H.HasTreewidthLe k ↔ (addFill H u'' v'').HasTreewidthLe k`, and consequently
    `k < (addFill H u'' v'').treewidth` implies `k < H.treewidth`.
