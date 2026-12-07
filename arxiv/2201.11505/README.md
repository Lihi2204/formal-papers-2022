# Formalization of *Proof of a conjecture of Plummer and Zha* (`arXiv:2201.11505`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Maria Chudnovsky and Paul Seymour, *Proof of a conjecture of Plummer and Zha* (`arXiv:2201.11505v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on two minor discrepancies identified in the compiled source text (`main.tex`, `arXiv:2201.11505v2`) during formalization. Neither affects the truth of any theorem in the paper.

### 1. Set difference typo in the first two bullets of Theorem 2.1

- **Location**: `arXiv:2201.11505v2`, `main.tex`, Section 2, Theorem 2.1, lines 231 and 234.
- **Note**: The first two bullets print $v \in V(G) \setminus V(G)$ (the empty set) where $v \in V(G) \setminus V(H)$ is intended (and used throughout the proof at lines 243–249). Read literally, the first two bullets are vacuous, forcing the third bullet ("no vertex in $V(G) \setminus V(H)$ has more than one neighbour in $V(H)$") for every proper induced subgraph $H$ of size at least $3$.
- **Counterexample**: Taking $G = \mathcal{P}$ (the Petersen graph) and $H = \mathcal{P}^1 = \mathcal{P} \setminus \{v_0\}$ (deleting `((0 : Fin 5), true)`), $G$ is a finite pentagraph with no clique cutset, $H \neq G$, and $|V(H)| = 9 \ge 3$, yet $v_0 \in V(G) \setminus V(H)$ has three neighbours in $V(H)$. Verified in `Papers.arxiv_2201_11505.erratum_growing_literal_false` (`Papers/arxiv_2201_11505/Errata.lean`).
- **Resolution**: Replacing $V(G) \setminus V(G)$ with $V(G) \setminus V(H)$ restores the intended statement, proved in `Papers.arxiv_2201_11505.IsPentagraph.growing` (`Papers/arxiv_2201_11505/Growing.lean`).

### 2. Uniqueness of the distance-$>2$ pair in the proof of Theorem 2.3

- **Location**: `arXiv:2201.11505v2`, `main.tex`, Section 2, proof of Theorem 2.3, line 345.
- **Note**: Referring to $\mathcal{P}^0$ as numbered in Figure 1 (obtained from the girth-$5$ Petersen graph $\mathcal{P}$ by deleting the edge $(9, 10)$), the proof writes: *"$(9, 10)$ is the only pair of vertices of $H$ that have distance more than two in $H$."* In fact, vertex $9$ has neighbours $\{1, 5\}$, distance-$2$ vertices $\{2, 4, 6, 8\}$, distance-$3$ vertices $\{3, 7\}$, and distance-$4$ vertex $10$; symmetrically, vertex $10$ has distance $3$ to $\{1, 5\}$ and distance $4$ to $9$. Thus $\mathcal{P}^0$ has five unordered vertex pairs at distance greater than $2$—four pairs at distance $3$ ($\{9, 3\}$, $\{9, 7\}$, $\{10, 1\}$, $\{10, 5\}$) and one pair at distance $4$ ($\{9, 10\}$)—not one.
- **Counterexample**: Verified on `Papers.arxiv_2201_11505.petersenZero` in `Papers.arxiv_2201_11505.erratum_petersenZero_not_unique_far_pair` (`Papers/arxiv_2201_11505/Errata.lean`), with the full classification of distance-$>2$ pairs proved in `Papers.arxiv_2201_11505.two_lt_edist_petersenZero_iff` (`Papers/arxiv_2201_11505/PetersenModels.lean`).
- **Resolution**: Because every pair at distance greater than $2$ in $\mathcal{P}^0$ is incident with $\{9, 10\}$ and is odd-linked in $\mathcal{P}^0$, the subsequent deductions in the proof still hold: no three vertices pairwise have distance at least $3$ (`not_three_pairwise_far_petersenZero`), every pair at distance at least $3$ is odd-linked (`isOddLinked_of_two_lt_edist_petersenZero`), and every nonadjacent pair is linked (`isLinked_petersenZero`). Theorem 2.3 itself is proved unmodified in `Papers.arxiv_2201_11505.IsPentagraph.iso_petersenZero_or_hasCliqueCutset` (`Papers/arxiv_2201_11505/Growing.lean`).

## Source & Attribution

- **Title**: *Proof of a conjecture of Plummer and Zha*
- **Author(s)**: Maria Chudnovsky, Paul Seymour
- **Copyright**: Copyright © 2022 Maria Chudnovsky, Paul Seymour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.11505 (`arXiv:2201.11505v2`, 2022); DOI: https://doi.org/10.1002/jgt.22926; Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

A simple graph $G$ is a **pentagraph** if every cycle of $G$ has length at least $5$ and every induced cycle of odd length has length $5$. All theorems of `arXiv:2201.11505v2` (Sections 1–4, including the Section 4 prose theorem on reversibility of parity star-cutsets) are formalized on canonical `SimpleGraph` carriers (`SimpleGraph`, `SimpleGraph.petersenGraph`, `SimpleGraph.cycleGraph 5`, `SimpleGraph.pathGraph 3`, `SimpleGraph.Colorable`, `SimpleGraph.IsBipartite`, `SimpleGraph.IsVertexConnected`) under standard Lean axioms:

- **Section 1 (Introduction)**:
  - Theorem 1.1: every pentagraph is $3$-colorable (`IsPentagraph.colorable_three_of_finite`, extended to arbitrary vertex types via De Bruijn–Erdős compactness in `IsPentagraph.colorable_three`, and `IsPentagraph.chromaticNumber_le_three`).
  - Theorem 1.2 (Xu–Yu–Zha): every pentagraph is $4$-colorable (`IsPentagraph.colorable_four` and `IsPentagraph.chromaticNumber_le_four`, proved directly for arbitrary vertex types via distance layers).
  - Theorem 1.3 (restated as Theorem 3.3): every finite pentagraph is bipartite, isomorphic to the Petersen graph, has a vertex of degree at most $2$, or admits a $P_3$-cutset or a strong parity star-cutset (`IsPentagraph.decomp` and `IsPentagraph.decomp_degree`).
- **Section 2 (Pentagraphs that contain large parts of the Petersen graph)**:
  - Theorem 2.1: subgraph growth dichotomy for proper induced subgraphs of size at least $3$ in finite pentagraphs without clique cutsets (`IsPentagraph.growing`).
  - Theorems 2.2, 2.3, 2.4, and 2.5: classification of finite pentagraphs containing induced copies of $\mathcal{P}$, $\mathcal{P}^0$, $\mathcal{P}^1$, or $\mathcal{P}^2$ (`IsPentagraph.iso_petersenGraph_or_hasCliqueCutset`, `IsPentagraph.iso_petersenZero_or_hasCliqueCutset`, `IsPentagraph.iso_petersen_le_one_or_hasCliqueCutset`, and `IsPentagraph.iso_petersen_le_two_or_cutset`).
- **Section 3 (Jumps across a pentagon)**:
  - Theorem 3.1: two local jumps over a $5$-hole in a $\mathcal{P}^2$-free pentagraph sharing a unique common end produce a short jump across that end (`IsPentagraph.exists_shortJumpAcross_of_localJumps`).
  - Theorem 3.2: every $5$-hole in a finite $\mathcal{P}^2$-free pentagraph either has a vertex of degree $2$ or yields a $P_3$-cutset or strong parity star-cutset (`IsPentagraph.exists_degree_two_or_cutset_of_fiveHole`).
- **Section 4 (Construction?)**:
  - Theorem 4.1 (Nelson–Plummer–Robertson–Zha): the Petersen graph is the unique finite cubic non-bipartite $3$-connected pentagraph (`IsPentagraph.iso_petersenGraph_of_cubic_threeConnected`, `IsPentagraph.iso_petersenGraph_of_isRegularOfDegree_three`, and the biconditional `isPentagraph_cubic_threeConnected_nonBipartite_iff_iso_petersenGraph`).
  - Reversibility of parity star-cutsets: gluing pentagraph pieces along a parity star-cutset whose cross-paths have even length yields a pentagraph (`isPentagraph_of_parityStarCutset_pieces`, proved without finiteness hypotheses).

## Module Layout

All declarations live in `namespace Papers.arxiv_2201_11505` and are re-exported by `Papers/arxiv_2201_11505.lean`:

| Module | Contents | Source (`main.tex`) |
| --- | --- | --- |
| `Defs.lean` | `IsPentagraph`, `IsInducedPath`, `IsInducedCycle`, `IsFiveHole`, `interiorVerts`, `IsAnticomplete`, `IsLinked`, `IsOddLinked`, `petersenZero`, `petersenOne`, `petersenTwo`, and pentagon jump predicates | Lines 69–87, 217–222, 334–337, 752–758 |
| `Cutsets.lean` | Clique cutsets, $P_3$-cutsets, parity star-cutsets, strong parity star-cutsets, and `IsPentagraph.hasStrongParityStarCutset_of_hasCliqueCutset` | Lines 122–130, 215–217 |
| `WalkPaths.lean` | Induced-path extraction, cycle gluing, $5$-hole existence & ordering, jump properties, component anticompleteness, and degree-$\le 2$ $3$-coloring extension | Lines 143–144, 752–764, 1003–1004 |
| `FourColoring.lean` | Distance-layer proof of Theorem 1.2 (`IsPentagraph.colorable_four`) | Lines 89–114 |
| `PetersenModels.lean` | Verified properties of $\mathcal{P}, \mathcal{P}^0, \mathcal{P}^1, \mathcal{P}^2$ (`petersenTwoModel`, $3$-connectivity, distances, linkage, odd-linkage, extension embeddings) | Figures 1–2, lines 268–446, 851–852 |
| `Growing.lean` | Theorems 2.1, 2.2, 2.3, and 2.4 | Lines 226–275, 339–349, 421–432 |
| `PetersenTwoHandles.lean` | $D_4$ symmetries of $\mathcal{P}^2$, $1$-$3$ handle analysis, Step (4), and the nine elimination cases for Theorem 2.5 | Lines 599–747 |
| `PetersenTwo.lean` | Minimal attachment $F$, Steps (1)–(3), and Theorem 2.5 (`IsPentagraph.iso_petersen_le_two_or_cutset`) | Lines 434–597 |
| `LocalJumps.lean` | Jump reversal API and Theorem 3.1 (`IsPentagraph.exists_shortJumpAcross_of_localJumps`) | Lines 767–857 |
| `PentagonJumps.lean` | Good numbering (Step (1)), attachment sets $X_i$, Step (2), and Theorem 3.2 (`IsPentagraph.exists_degree_two_or_cutset_of_fiveHole`) | Lines 860–990 |
| `Decomp.lean` | Theorems 1.3 / 3.3 (`IsPentagraph.decomp`, `IsPentagraph.decomp_degree`) | Lines 132–140, 993–1004 |
| `ThreeColoring.lean` | Theorem 1.1 (`IsPentagraph.colorable_three_of_finite`, `IsPentagraph.colorable_three`, `IsPentagraph.chromaticNumber_le_three`) | Lines 80–82, 141–210 |
| `CubicAndReversible.lean` | Theorem 4.1 (`IsPentagraph.iso_petersenGraph_of_cubic_threeConnected`, biconditional characterization, Petersen witness) and parity star-cutset reversibility (`isPentagraph_of_parityStarCutset_pieces`) | Lines 1012–1032 |
| `Errata.lean` | Compiling counterexamples for the two discrepancies recorded in `## Formalization Notes` | Lines 231, 234, 345 |

## Verification

```bash
lake build
```
