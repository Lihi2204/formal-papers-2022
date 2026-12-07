# On The Diameter of Pancake Graphs (`arXiv:2204.08184v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source
`Harigovind.tex` (`arXiv:2204.08184v1`, `arXiv:2204.08184`), with all
counterexamples and repairs verified under standard Lean axioms.

### Note 1: Proposition 1 (Automorphism Orbit of a Hamiltonian Path)

- **Source location**: `Harigovind.tex`, Observations, Proposition 1
  (lines 68–86), `arXiv:2204.08184v1`.
- **Source statement**: Given any Hamiltonian graph `G`, the orbit of a Hamiltonian path `H` under
  the graph automorphism group `Aut(G)` forms a path-covering collection of spanning trees.
- **Note**: Every automorphism image of a Hamiltonian path is indeed a spanning
  tree (`isSpanningTree_autOrbit_hamiltonianPath`), and the automorphism orbit of a Hamiltonian path
  is path covering on cycle graphs `cycleGraph (m + 3)` (`isPathCovering_autOrbit_cycleGraph`) and
  on `P_3` (`exists_hamiltonian_pathCovering_pancakeGraph_three`). However, the path-covering claim
  does not hold in general—neither for arbitrary Hamiltonian graphs nor even for the pancake
  graph `P_4` itself. In step 2 of the source proof, attempting to map an arbitrary path
  `(v_1, ..., v_{k+1})` onto `(h_1, ..., h_{k+1})` by inductive selection of automorphisms need not
  succeed when `Aut(G)` acts insufficiently transitively on paths:
  1. **Minimal rigid Hamiltonian counterexample**: The `6`-vertex graph `rigHamSix` (`C_6` augmented
     with chords `{0, 2}` and `{0, 3}`) is Hamiltonian (`isHamiltonian_rigHamSix`, via the cycle
     `0-1-2-3-4-5-0`) with trivial automorphism group (`subsingleton_rigHamSix_iso`). Consequently,
     for *every* Hamiltonian path `p` in `rigHamSix`, the orbit `autOrbit rigHamSix p.toSubgraph`
     equals `{p.toSubgraph}` and cannot contain all three edges of the triangle `0-1-2-0`, so it
     fails to be path covering (`not_isPathCovering_autOrbit_rigHamSix`,
     `forall_not_isPathCovering_autOrbit_rigHamSix`, `not_proposition1_general`) and evaluating
     Proposition 2 on that orbit fails to recover graph distance
     (`not_min_dist_autOrbit_rigHamSix`, `forall_not_min_dist_autOrbit_rigHamSix`).
  2. **Obstruction on `P_4` (`24` vertices)**: In `pancakeGraph 4`, no `6`-cycle contains the
     edge `s(1, prefixRev 4 4)` (`not_exists_isCycle_six_one_four`), whereas both `s(1, prefixRev 4 2)`
     and `s(1, prefixRev 4 3)` lie in a `6`-cycle (`exists_isCycle_six_one_two_and_three`). Hence
     every automorphism of `pancakeGraph 4` commutes with right multiplication by `prefixRev 4 4`
     (`aut_mul_prefixRev_four`), which forces `Nat.card (pancakeGraph 4 ≃g pancakeGraph 4) ≤ 48`
     (`card_pancakeGraph_four_iso_le`). Rotating three explicit `24`-vertex Hamiltonian cycles in
     `pancakeGraph 4` produces `72` pairwise distinct Hamiltonian path subgraphs (`4`, `10`, and
     `12` occurrences of `4`-flips, exceeding `48`), showing unconditionally that `pancakeGraph 4`
     is Hamiltonian and admits a Hamiltonian path yet for *every* Hamiltonian path `p` in
     `pancakeGraph 4`, `autOrbit (pancakeGraph 4) p.toSubgraph` fails to be path covering
     (`not_isPathCovering_autOrbit_pancakeGraph_four`, `not_proposition1_pancakeGraph_four`).
- **Amended statement & Lean witnesses**:
  - For every connected graph `G`, the collection `{T : G.Subgraph | IsSpanningTree T}` of all
    spanning trees is path covering (`isPathCovering_allSpanningTrees`), and Proposition 2 and
    Equation (7) hold unconditionally for `{T | IsSpanningTree T}` and for the shortest-path tree
    family `shortestPathTreeFamily n` (`iInf_dist_eq_dist_of_isPathCoveringOn`,
    `iInf_dist_shortestPathTreeFamily_eq`, `diam_pancakeGraph_le_add_farSetDiam`).
  - Disproofs: `Papers.arxiv_2204_08184.isHamiltonian_rigHamSix`,
    `Papers.arxiv_2204_08184.not_isPathCovering_autOrbit_rigHamSix`,
    `Papers.arxiv_2204_08184.forall_not_isPathCovering_autOrbit_rigHamSix`,
    `Papers.arxiv_2204_08184.not_min_dist_autOrbit_rigHamSix`,
    `Papers.arxiv_2204_08184.forall_not_min_dist_autOrbit_rigHamSix`,
    `Papers.arxiv_2204_08184.not_proposition1_general`,
    `Papers.arxiv_2204_08184.not_isPathCovering_autOrbit_pancakeGraph_four`, and
    `Papers.arxiv_2204_08184.not_proposition1_pancakeGraph_four`.

### Note 2: Construction of `M` (`S_n \ B₁ ∪ C₁`)

- **Source location**: `Harigovind.tex`, Proposed Method /
  Construction of `M`, Steps 1–12 (lines 133–148), `arXiv:2204.08184v1`.
- **Source statement**: Using `q = ⌊diam(P_{n-1}) / 5⌋` and `r = diam(P_{n-1}) mod 5`, Steps 2–12
  enumerate non-backtracking length-`5` flip words `F`, collect intermediate vertices `B` and
  endpoints `C`, form `S¹ = S_n \ B₁ ∪ C₁`, intersect across `q` stages, and finally repeat Step 3
  for length `r` on `C_q` to obtain `M = {u ∈ S_n | dist(1, u) ≥ diam(P_{n-1})}`.
- **Note**: Already for `n = 6` (`diam(P_5) = 5`, so `q = 1` and `r = 0`), both
  parenthesizations of `S_n \ B₁ ∪ C₁` disagree with `farVertexSet 6`
  (`erratum2_construction_ne_farVertexSet_six`):
  1. Under `(S_n \ B₁) ∪ C₁` (`constructedMethodSetUnion 6`), the non-backtracking length-`5` flip
     word `[2, 3, 2, 3, 2]` multiplies to `prefixRev 6 3` (since `prefixRev 6 2` and
     `prefixRev 6 3` alternate around a `6`-cycle). This vertex has distance `1 < 5` from `1`, so
     it does not belong to `farVertexSet 6`, yet it lies in `C₁` and survives the `r = 0` stage,
     placing it inside `constructedMethodSetUnion 6`.
  2. Under `S_n \ (B₁ ∪ C₁)` (`constructedMethodSetCompl 6`), the non-backtracking length-`5` flip
     word `[2, 3, 5, 3, 2]` multiplies to a permutation with `5` linear breakpoints, hence distance
     at least `5 = diam(P_5)` from `1` (`∈ farVertexSet 6`), yet it lies in `C₁` and is therefore
     removed from `constructedMethodSetCompl 6`.
- **Amended statement & Lean witnesses**:
  - For every `n : ℕ`, `farVertexSet n` equals the complement of the open graph ball of radius
    `diam(P_{n-1})` centered at `1` (`farVertexSet_eq_compl_ball`) and equivalently the complement
    of the set of permutations reached from `1` by non-backtracking flip words of length strictly
    less than `diam(P_{n-1})` (`farVertexSet_eq_compl_nonbacktrackWords`).
  - Disproofs: `Papers.arxiv_2204_08184.erratum2_union_witness`,
    `Papers.arxiv_2204_08184.erratum2_compl_witness`, and
    `Papers.arxiv_2204_08184.erratum2_construction_ne_farVertexSet_six`.

## Source & Attribution

- **Title**: *On The Diameter of Pancake Graphs*
- **Author(s)**: Harigovind V R, Pramod P Nair
- **Copyright**: Copyright © 2022 Harigovind V R, Pramod P Nair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08184 (`arXiv:2204.08184v1`, `arXiv:2204.08184`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

This formalization covers the definitions, propositions, algorithmic steps, and theoretical
validity results in `Harigovind.tex` (`arXiv:2204.08184v1`) under
standard Lean axioms, building on the reusable pancake graph leaf modules
`PaperLib.Combinatorics.SimpleGraph.Pancake.Basic`,
`PaperLib.Combinatorics.SimpleGraph.Pancake.PancyclicFour`, and
`PaperLib.Combinatorics.SimpleGraph.Pancake.Pancyclic`.

Two compiled claims in `Harigovind.tex` (`arXiv:2204.08184v1`) do not hold as stated and are paired
with compiling disproofs and adjusted formulations in `## Formalization Notes` (all downstream
theorems—Propositions 2–4, Proposed Method Steps 1–6, Theoretical Validity, and Equation (7)—are
proved unconditionally via the adjusted formulations):
- **Proposition 1 (`Harigovind.tex:68–86`, Note 1)**: disproved for every Hamiltonian path on the
  rigid Hamiltonian `6`-vertex graph `rigHamSix`
  (`Papers.arxiv_2204_08184.isHamiltonian_rigHamSix`,
  `Papers.arxiv_2204_08184.forall_not_isPathCovering_autOrbit_rigHamSix`,
  `Papers.arxiv_2204_08184.forall_not_min_dist_autOrbit_rigHamSix`,
  `Papers.arxiv_2204_08184.not_proposition1_general`) and on `pancakeGraph 4`
  (`Papers.arxiv_2204_08184.not_isPathCovering_autOrbit_pancakeGraph_four`,
  `Papers.arxiv_2204_08184.not_proposition1_pancakeGraph_four`); repaired via all spanning trees
  (`isPathCovering_allSpanningTrees`) and shortest-path spanning trees (`shortestPathTreeFamily`).
- **Construction of `M` (`Harigovind.tex:133–148`, Note 2)**: both parenthesizations of
  `S_n \ B₁ ∪ C₁` fail at `n = 6` (`Papers.arxiv_2204_08184.erratum2_union_witness`,
  `Papers.arxiv_2204_08184.erratum2_compl_witness`,
  `Papers.arxiv_2204_08184.erratum2_construction_ne_farVertexSet_six`); repaired globally for all
  `n : ℕ` by `farVertexSet_eq_compl_ball` and `farVertexSet_eq_compl_nonbacktrackWords`.

- **Formalized results**:
  - Prefix-reversal right action (Equation (1)), shortest-flip-word characterizations of distance and
    diameter, looplessness, `(n - 1)`-regularity, connectivity, vertex-transitivity, hierarchical
    copy decomposition into `n` copies of `P_{n-1}`, `P_3 ≃g C_6`, Hamiltonicity (`n ≥ 3`), and
    pancyclicity (`n ≥ 3`, cycle lengths `6 ≤ L ≤ n!`).
  - Gates–Papadimitriou adjacency, block, and free-position predicates (`IsAdjPair`, `IsBlock`,
    `IsFreePos`) with positive block, free-position, and wrap-around adjacency witnesses
    (`isBlock_one_fin5`, `isFreePos_and_wrapAdj_fin5`), linear breakpoint lower bounds, and exact
    diameters `diam(P_n)` for `n = 2, 3, 4, 5` from Table 1.
  - Path-covering spanning trees (`IsSpanningTree`, `IsPathCoveringOn`, `IsPathCovering`),
    Proposition 1's spanning-tree property under automorphisms, positive path-covering orbit
    witnesses (`C_n`, `P_3`), sharp replacement via all spanning trees, universal counterexamples on
    the rigid Hamiltonian `6`-vertex graph `rigHamSix` and on `P_4` (`Erratum 1`), and
    Propositions 2–4.
  - Proposed Method (`farVertexSet n`, `farInducedMaxPathLen n`, `shortestPathTree`,
    `shortestPathTreeFamily n`, `farSetDiam n`), Equation (7), Theoretical Validity theorems of
    `Harigovind.tex` line 149, `n = 6` refutation of both parenthesizations of `Construction of M`
    (`Erratum 2`), exact global repairs valid for all `n : ℕ`, and small-order non-vacuity checks
    for `n = 2..6` (`nonvacuity_small_orders`, `one_le_farInducedMaxPathLen_four`).
- **Historical literature survey context**:
  - Background inequalities quoted in Equations (2)–(5) from Gates–Papadimitriou (`1979`),
    Heydari–Sudborough (`1997`), and Chitturi et al. (`2009`), together with supercomputer-tabulated
    Table 1 values for `6 ≤ n ≤ 19` (`Heydari1997`, `Kounoike2005`, `Asai2006`, `Cibulka2011`), are
    surveyed in the Literary Review as external context and are not used in the paper's proofs.

## Section-to-Module Mapping

| Source section (`Harigovind.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Abstract & Introduction (lines 14–24), Eq. (1) | `Papers.arxiv_2204_08184.Basic` | `IsFlipWord`, `prefixRev_mul_action_eq`, `dist_pancakeGraph_eq_sInf_flipWord`, `diam_pancakeGraph_eq_sSup_flipWord`, `pancakeGraph_basic_properties`, `pancakeGraph_hierarchical_and_cycle_properties` |
| Literary Review (`Gates1979`, lines 27–30) & Table 1 (`n = 2..5`) | `Papers.arxiv_2204_08184.Basic` | `IsAdjPair`, `IsBlock`, `IsFreePos`, `isBlock_one_fin5`, `isFreePos_and_wrapAdj_fin5`, `linearBreakpoints_le_dist_one`, `diam_pancakeGraph_two`, `diam_pancakeGraph_three`, `diam_pancakeGraph_four`, `diam_pancakeGraph_five` |
| Observations & Propositions 1–4 (lines 65–119) | `Papers.arxiv_2204_08184.SpanningTrees` | `IsSpanningTree`, `IsPathCoveringOn`, `IsPathCovering`, `autOrbit`, `isSpanningTree_autOrbit_hamiltonianPath`, `isPathCovering_allSpanningTrees`, `isPathCovering_autOrbit_cycleGraph`, `exists_hamiltonian_pathCovering_pancakeGraph_three`, `rigHamSix`, `isHamiltonian_rigHamSix`, `not_isPathCovering_autOrbit_rigHamSix`, `forall_not_isPathCovering_autOrbit_rigHamSix`, `not_min_dist_autOrbit_rigHamSix`, `forall_not_min_dist_autOrbit_rigHamSix`, `not_proposition1_general`, `iInf_dist_eq_dist_of_isPathCoveringOn`, `exists_dist_one_eq_diam_pancakeGraph`, `diam_pancakeGraph_pred_le` |
| Proposition 1 refutation on `P_4` (lines 68–86) | `Papers.arxiv_2204_08184.FourObstruction` | `not_exists_isCycle_six_one_four`, `exists_isCycle_six_one_two_and_three`, `aut_mul_prefixRev_four`, `card_pancakeGraph_four_iso_le`, `not_isPathCovering_autOrbit_pancakeGraph_four`, `not_proposition1_pancakeGraph_four` |
| Proposed Method, `Construction of M`, Validity & Eq. (7) (lines 121–152) | `Papers.arxiv_2204_08184.DiameterMethod` | `farVertexSet`, `shortestPathTree`, `shortestPathTreeFamily`, `farSetDiam`, `farInducedMaxPathLen`, `farSetDiam_eq_sSup_of_isPathCoveringOn`, `diam_pancakeGraph_le_add_farSetDiam`, `diam_pancakeGraph_eq_pred_of_induce_eq_bot`, `diam_pancakeGraph_le_add_of_forall_induce_path_length_le`, `diam_pancakeGraph_le_add_farInducedMaxPathLen`, `erratum2_construction_ne_farVertexSet_six`, `farVertexSet_eq_compl_ball`, `farVertexSet_eq_compl_nonbacktrackWords`, `nonvacuity_small_orders`, `one_le_farInducedMaxPathLen_four` |

## Statement Fidelity Summary

| Source item (`Harigovind.tex`) | Lean declaration(s) | Status | Notes |
|:--- |:--- |:--- |:--- |
| Eq. (1) & structural properties (lines 20–24) | `prefixRev_mul_action_eq`, `pancakeGraph_basic_properties`, `pancakeGraph_hierarchical_and_cycle_properties` | Formalized | Built directly on `Equiv.Perm (Fin n)` and `SimpleGraph.pancakeGraph` |
| `Gates1979` adjacency/blocks/free & Table 1 (`n = 2..5`) | `IsAdjPair`, `IsBlock`, `IsFreePos`, `isBlock_one_fin5`, `isFreePos_and_wrapAdj_fin5`, `diam_pancakeGraph_two`, `diam_pancakeGraph_three`, `diam_pancakeGraph_four`, `diam_pancakeGraph_five` | Formalized | Table 1 verified for `n = 2, 3, 4, 5`; `n = 6..19` cited outside scope |
| Proposition 1 (lines 68–86) | `isSpanningTree_autOrbit_hamiltonianPath`, `isPathCovering_allSpanningTrees`, `isHamiltonian_rigHamSix`, `forall_not_isPathCovering_autOrbit_rigHamSix`, `not_proposition1_general`, `not_isPathCovering_autOrbit_pancakeGraph_four`, `not_proposition1_pancakeGraph_four` | Statement discrepancy documented & repaired | See `## Formalization Notes` (Note 1); positive orbits shown for `C_n` and `P_3` |
| Proposition 2 (lines 88–100) | `exists_dist_eq_of_isPathCoveringOn`, `iInf_dist_eq_dist_of_isPathCoveringOn`, `iInf_dist_eq_dist_of_isPathCovering` | Formalized | Exact `sInf` distance identity for any path-covering tree family |
| Proposition 3 (lines 102–112) | `exists_dist_one_eq_diam_pancakeGraph` | Formalized | Translation invariance via left multiplication in `S_n` |
| Proposition 4 (lines 114–119) | `diam_pancakeGraph_pred_le`, `diam_pancakeGraph_mono` | Formalized | Proved via 1-Lipschitz `deleteLast` retraction |
| Proposed Method Steps 1–6 & Eq. (7) (lines 121–130) | `farVertexSet`, `shortestPathTreeFamily`, `farSetDiam`, `diam_pancakeGraph_le_add_farSetDiam` | Formalized | Uses BFS/Dijkstra `shortestPathTree` and `Proposition 2` |
| `Construction of M` Steps 1–12 (lines 133–148) | `erratum2_construction_ne_farVertexSet_six`, `farVertexSet_eq_compl_ball`, `farVertexSet_eq_compl_nonbacktrackWords` | Statement discrepancy documented & repaired | See `## Formalization Notes` (Note 2); global repairs hold for all `n : ℕ` |
| Theoretical Validity (line 149) | `diam_pancakeGraph_eq_pred_of_induce_eq_bot`, `diam_pancakeGraph_le_add_of_forall_induce_path_length_le`, `diam_pancakeGraph_le_add_farInducedMaxPathLen`, `one_le_farInducedMaxPathLen_four` | Formalized | Valid for disconnected and non-disconnected `farVertexSet n` |
