# On the Connectivity and Diameter of Geodetic Graphs (`arXiv:2208.06324`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Asaf Etgar and Nati Linial, *On the Connectivity and Diameter of Geodetic Graphs* (`arXiv:2208.06324`, DOI `10.1016/j.ejc.2023.103886`).

## Formalization Notes

The notes below record statement discrepancies found while formalizing Asaf Etgar and Nati Linial, *On the Connectivity and Diameter of Geodetic Graphs* (`arXiv:2208.06324`), verified directly against `main.tex`.

### 1. Missing `2`-Connectivity Hypothesis in Section 1, Claim 3 (`main.tex:70-72`)

- **Source location**: `main.tex`, Section 1, lines 70–72 (`arXiv:2208.06324`, citing Stemple and Watkins, *On planar geodetic graphs*, 1968).
- **Source text**:
  > Let $G$ be a geodetic graph, and let $P = v_1,\ldots, v_k$ be a path with $\deg(v_1),\deg(v_k)\ge 3$ and $\forall i\ne 1,k\; \deg(v_i) = 2$. Then $P$ is the $v_1,v_k$ geodesic.
- **Note**: In the preceding paragraph (`main.tex:68-69`), the authors remark informally that *"There is clearly no loss in generality if we restrict our attention to $2$-connected graphs"* and that *"it suffices to assume all vertices have degree no less than $2$"*. However, the stated hypotheses of Claim 3 omit $2$-connectivity and assume only that $G$ is geodetic. Without $2$-connectivity—even for a finite, connected, geodetic graph satisfying $\delta(G) \ge 2$—two cut vertices $v_1$ and $v_k$ of degree at least $3$ can belong to a common triangular block $\{v_1, v_2, v_k\}$ with $\deg(v_2) = 2$. Then $P = (v_1, v_2, v_k)$ is a simple path of length $2$ whose endpoints have degree at least $3$ and whose sole internal vertex has degree $2$, yet $d_G(v_1, v_k) = 1 < 2 = |P|$ because the edge $v_1 v_k$ is present.
- **Lean counterexample (`Papers/arxiv_2208_06324/Basic.lean`)**:
  - `Papers.arxiv_2208_06324.finSevenCounterexample`: the $7$-vertex graph on `Fin 7` formed by gluing three triangles $\{0, 1, 2\}$, $\{2, 3, 4\}$, and $\{4, 5, 6\}$ at the cut vertices $2$ and $4$.
  - `finSevenCounterexample_connected`: `finSevenCounterexample` is connected.
  - `finSevenCounterexample_isGeodetic`: `finSevenCounterexample` is geodetic (each block is a triangle $K_3$).
  - `finSevenCounterexample_minDegree`: every vertex has degree at least $2$, with $\deg(2) = \deg(4) = 4 \ge 3$ and $\deg(3) = 2$.
  - `finSevenCounterexample_path_not_isGeodesic`: the path $2 \to 3 \to 4$ is a simple path of length $2$ whose sole internal vertex $3$ has degree $2$, yet it is not a geodesic because $2 \sim 4$ is an edge.
- **Amended statement (`Papers/arxiv_2208_06324/Basic.lean`)**:
  - `Papers.arxiv_2208_06324.isGeodetic_of_isVertexConnected_two_of_deg_two` (and its locally finite `degree` corollary `isGeodetic_of_isVertexConnected_two_of_degree_eq_two`): assuming $G$ is `2`-vertex-connected (`G.IsVertexConnected 2`) and geodetic, any simple path $p$ from $u$ to $v$ whose internal vertices all have degree $2$ and with $3 \le \deg(u)$ is indeed a geodesic (even without assuming $3 \le \deg(v)$ or finiteness of $G$).

## Source & Attribution

- **Title**: *On the connectivity and diameter of geodetic graphs*
- **Author(s)**: Asaf Etgar, Nati Linial
- **Copyright**: Copyright © 2024 Asaf Etgar, Nati Linial (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06324 (`arXiv:2208.06324v2`); DOI: https://doi.org/10.1016/j.ejc.2023.103886; European Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, and examples formalized under [`Papers.arxiv_2208_06324`](Papers/arxiv_2208_06324/) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.

- **Generalizations beyond finite graphs**: The block characterization (`isGeodetic_iff_forall_isBlock`), the `3`-connectivity theorem (`isVertexConnected_three_of_isVertexConnected_two`), the Levi-to-flag `2`-connectivity transfer (`isVertexConnected_two_flagGraph_of_leviGraph`), and the geodeticity and diameter results for affine and projective plane flag graphs (`isGeodetic_flagGraph_affinePlane`, `diam_flagGraph_affinePlane`, `isGeodetic_flagGraph_projectivePlane`, `diam_flagGraph_projectivePlane`) hold for arbitrary (possibly infinite) graphs and incidence planes, alongside finite-graph `degree`/`minDegree` and prime-power specializations.
- **Claim 3 (`main.tex:70-72`)**: As written, Claim 3 omits `2`-connectivity. `Papers.arxiv_2208_06324.finSevenCounterexample` gives a connected geodetic graph on `7` vertices with minimum degree `2` refuting the unguarded literal statement, and `isGeodetic_of_isVertexConnected_two_of_deg_two` establishes the amended theorem under `2`-vertex-connectivity (see `## Formalization Notes`).
- **Open questions in the paper**: The open research problems stated in Section 1 (Problem 1: existence of diameter-`3` geodetic blocks with $\delta(G) \ge 3$; Problem 2: largest possible diameter of a geodetic block with $\delta(G) \ge 3$) and Section 4 (arbitrarily large diameter or girth, whether $\{K_4, GP(5,2), \mathrm{Flag}(PG_2(2))\}$ exhausts all cubic geodetic blocks, and structural connections to even-hole-free graphs) remain open questions in the source and are not asserted as theorems.

## Module Structure & Source Correspondence

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2208_06324`](Papers/arxiv_2208_06324/) | Umbrella exports | Re-exports all six modules below |
| [`Basic.lean`](Papers/arxiv_2208_06324/Basic.lean) | Sec. 1 (Claims 1–3), Sec. 3 (Prop.), Sec. 4 remarks | `not_isGeodetic_iff_exists_evenCycle`, `isGeodetic_iff_forall_isBlock`, `finSevenCounterexample`, `isGeodetic_of_isVertexConnected_two_of_deg_two`, `verticalGraph`, `isGeodetic_iff_forall_verticalGraph_isTree`, `girth_div_two_le_diam`, `antipodal_geodesic_not_subsubgraph_evenCycle` |
| [`FlagGraph.lean`](Papers/arxiv_2208_06324/FlagGraph.lean) | Sec. 3 (`Levi`, `Flag`, Cor. `levi:cohen`), Sec. 3.1–3.2 (counts & `2`-connectivity) | `Flag`, `FlagVertex`, `flagGraph`, `natCard_flagVertex_affinePlane`, `natCard_flagVertex_projectivePlane`, `isVertexConnected_two_flagGraph_of_leviGraph`, `isVertexConnected_two_flagGraph_affinePlane`, `isVertexConnected_two_flagGraph_projectivePlane` |
| [`Components.lean`](Papers/arxiv_2208_06324/Components.lean) | Sec. 2 (Lemmas , ) | `componentSet`, `geodeticComponents`, `exists_two_components`, `two_components`, `two_components_encard` |
| [`Connectivity.lean`](Papers/arxiv_2208_06324/Connectivity.lean) | Sec. 1 (Thm. ), Sec. 2 (`φ`, slices, `findSquare`) | `linfGridGraph`, `phiMap`, `diagSlice`, `rightDiagSlice`, `leftDiagSlice`, `neighborsInPhi`, `exists_adj_diagSlice`, `noAntipodalDistanceDiff`, `findSquare`, `findSquare_neg`, `isVertexConnected_three_of_isVertexConnected_two`, `isVertexConnected_three_of_isVertexConnected_two_of_minDegree` |
| [`PlaneFlags.lean`](Papers/arxiv_2208_06324/PlaneFlags.lean) | Sec. 3.1 (Thm. ), Sec. 3.2 | `isGeodetic_flagGraph_affinePlane`, `diam_flagGraph_affinePlane`, `isGeodetic_flagGraph_projectivePlane`, `diam_flagGraph_projectivePlane`, `exists_flagGraph_affinePlane_of_isPrimePow`, `exists_flagGraph_projectivePlane_of_isPrimePow`, `zmodTwoAffine_flagGraph_geodetic_and_diam`, `fanoCyclic_flagGraph_cubic_geodetic_and_diam` |
| [`Petersen.lean`](Papers/arxiv_2208_06324/Petersen.lean) | Sec. 1 (Thm.  tightness, odd cycles), Sec. 4 | `cycleGraph_odd_geodetic_not_threeConnected`, `petersenGraph_tightness`, `isVertexConnected_three_flagGraph_affinePlane`, `isVertexConnected_three_flagGraph_projectivePlane`, `exists_flagGraph_affinePlane_threeConnected_minDegree_ge`, `exists_flagGraph_projectivePlane_threeConnected_minDegree_ge`, `three_known_cubic_geodetic_blocks` |

## Verification

Build and inspect all modules with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2208_06324
```
