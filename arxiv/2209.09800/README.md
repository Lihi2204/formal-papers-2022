# A Tight Bound for the Number of Edges of Matchstick Graphs (`arXiv:2209.09800`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jérémy Lavollée and Konrad Swanepoel, *A tight bound for the
number of edges of matchstick graphs* (`arXiv:2209.09800`), proving Harborth's conjecture that
every matchstick graph on $n \ge 1$ vertices has at most $3n - \sqrt{12n - 3}$ (equivalently
$\lfloor 3n - \sqrt{12n - 3} \rfloor$) edges, verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Tight Bound for the Number of Edges of Matchstick Graphs*
- **Author(s)**: Jérémy Lavollée, Konrad Swanepoel
- **Copyright**: Copyright © 2022–2023 Jérémy Lavollée, Konrad Swanepoel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.09800 (`arXiv:2209.09800v2`, originally posted 2022); published in *Discrete & Computational Geometry* (2023), DOI: https://doi.org/10.1007/s00454-023-00530-z
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, lemmas, claims, and main theorems of
  `main.tex`:
  - Planar matchstick and penny graph definitions (`IsMatchstickDrawing`, `IsMatchstickGraph`,
    `IsPennyDrawing`, `IsPennyGraph`) and planar-drawing equivalence.
  - Harborth's penny graph bound (Theorem 1), strict polygonal isoperimetric
    inequality (Lemma 1), hexagon-constrained L'Huilier-type isoperimetric
    inequality (Lemma 2), triangular-lattice common-neighbor lemma
    (Lemma 3), and concave helper inequality (Lemma 4).
  - Base cases ($1 \le n \le 4$) and all twelve inductive claims (Claims 1–12),
    closing the proof of Harborth's conjecture (Theorem 2 and
    the floor bound $\lfloor 3n - \sqrt{12n - 3}\rfloor$) together with tightness witnesses at
    $n = 3$ ($K_3$, $3$ edges) and $n = 7$ ($W_6$, $12$ edges).

## Module Architecture

### Reusable Geometric Foundations (`PaperLib`)

- `PaperLib/Geometry/Polygon/Isoperimetric.lean` — total variation of polygonal boundary
  parametrizations and the strict planar polygonal isoperimetric inequality $4 \pi A < b^2$ via
  extreme-point non-circularity and the Fourier-analytic rectifiable isoperimetric theorem (reusing
  upstream `PaperLib/Geometry/Polygon/SimplePick.lean` for general simple lattice Pick's
  theorem).

### Paper Modules (`Papers.arxiv_2209_09800`)

- `Papers/arxiv_2209_09800.lean` — top-level re-export umbrella for the paper formalization.
- `Papers/arxiv_2209_09800/Defs.lean` — affine structure of planar isometries, matchstick/penny
  drawings, segment-intersection equivalence, planar-drawing bridge, $K_4$-freeness, concave
  helper `matchstickPhi` (Lemma 4), and base cases $1 \le n \le 4$.
- `Papers/arxiv_2209_09800/AnalyticBounds.lean` — small-shift $\phi$ inequalities, Claim 6
  quadratic/radical bounds, compact simplex optimization for Claim 9, Claims 10 & 12 bounds,
  and the Section 2.7 contradiction.
- `Papers/arxiv_2209_09800/TriangularLattice.lean` — unit triangular lattices, hexagon-side
  parallelism, Lemma 3 (`mem_of_isTriangularLattice_of_dist_eq_one`), lattice uniqueness on unit
  edges, penny bridges, and the $K_3$ witness.
- `Papers/arxiv_2209_09800/PlaneFaces.lean` — `cyclePolygon`, `MatchstickFaceDecomp`, Euler's
  formula, edge-face double counting, $e = 3n - 3 - b - F$, area additivity, equilateral lower
  bound, and vertex-face incidence counts.
- `Papers/arxiv_2209_09800/PlaneFaceExistence.lean` — construction of `MatchstickFaceDecomp` for
  every finite $2$-connected matchstick drawing via outer-cycle extraction and open-ear Jordan
  crosscuts, plus non-vacuity witness on $K_3$.
- `Papers/arxiv_2209_09800/HexagonIsoperimetric.lean` — Lemma 1 (`four_mul_pi_mul_area_lt_perimeter_sq`)
  and Lemma 2 (`eight_sqrt_three_mul_area_le`).
- `Papers/arxiv_2209_09800/PennyGraph.lean` — Theorem 1 (Harborth's bound for penny graphs) and
  the $7$-vertex $2$-connected tightness witness `unitWheelSixGraph` ($W_6$).
- `Papers/arxiv_2209_09800/PlanarGeometry.lean` — vertex-deletion bound, cut-vertex cover split,
  disconnected matchstick augmentation, $2$-connectivity closure under two-vertex overlap, and
  $F = 0$ triangular-lattice rigidity.
- `Papers/arxiv_2209_09800/QuadGeometry.lean` — interior-vertex $2\pi$ face-angle sum and rhombus
  diagonal augmentation (`F = 1`).
- `Papers/arxiv_2209_09800/QuadCrosscut.lean` — chord crosscut decomposition when all vertices of
  a unique quadrilateral inner face lie on the outer boundary (`b ≥ 5`).
- `Papers/arxiv_2209_09800/LatticeBoundary.lean` — outside non-lattice inner face along subgraph
  outer edges and Claim 7 boundary lower bound (`matchstickPhi_le_outerLength_of_liesOnTriangularLattice`).
- `Papers/arxiv_2209_09800/BasicClaims.lean` — inductive setup (`n > 4`) and Claims 1–6.
- `Papers/arxiv_2209_09800/LatticeComponents.lean` — maximal $2$-connected lattice components and
  Claims 7–9.
- `Papers/arxiv_2209_09800/MainTheorem.lean` — Claims 10–12, conclusion, Theorem 2,
  Harborth's floor bound, and tightness witnesses at $n = 3$ and $n = 7$.

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2209_09800.*`) |
|:--- |:--- |
| Abstract / Sec. 1 matchstick & penny graphs (`main.tex:41, 48, 54`) | `IsMatchstickDrawing`, `IsMatchstickGraph`, `IsPennyDrawing`, `IsPennyGraph` |
| Theorem 1 / Harborth penny bound (`main.tex:56`) | `IsPennyDrawing.natCard_edgeSet_le`, `IsPennyGraph.natCard_edgeSet_le`, `IsPennyGraph.card_edgeFinset_le`, `IsPennyGraph.card_edgeFinset_le_floor` |
| Theorem 2 / Harborth bound (`main.tex:64, 42`) | `IsMatchstickDrawing.natCard_edgeSet_le`, `IsMatchstickGraph.natCard_edgeSet_le`, `IsMatchstickGraph.card_edgeFinset_le`, `IsMatchstickGraph.card_edgeFinset_le_floor` |
| Lemma 1 / Isoperimetric inequality (`main.tex:69`) | `four_mul_pi_mul_area_lt_perimeter_sq` |
| Lemma 2 / Hexagon isoperimetric inequality (`main.tex:77`) | `eight_sqrt_three_mul_area_le` |
| Lemma 3 / Triangular-lattice closure (`main.tex:118`) | `mem_of_isTriangularLattice_of_dist_eq_one` |
| Lemma 4 / Concave $\phi$ inequality (`main.tex:127`) | `matchstickPhi_add_lt` |
| Claim 1 (`main.tex:147`) | `claim1_min_degree` |
| Claim 2 (`main.tex:162`) | `claim2_isVertexConnected_two` |
| Claim 3 (`main.tex:197`) | `claim3_outerLength_lt` |
| Claim 4 (`main.tex:204`) | `claim4_faceCount_three_gt` |
| Claim 5 (`main.tex:216`) | `claim5_two_le_faceExcess` |
| Claim 6 (`main.tex:299`) | `claim6_card_ge_147_and_faceExcess_lt` |
| Claim 7 (`main.tex:338`) | `claim7_matchstickPhi_le_outerLength` |
| Claim 8 (`main.tex:351`) | `claim8_lower_card_verts`, `claim8_upper_card_verts` |
| Claim 9 (`main.tex:376`) | `claim9_exists_largest_latticeComponent` |
| Claim 10 (`main.tex:427`) | `claim10_remainder_sqrt_bound` |
| Claim 11 (`main.tex:514`) | `claim11_nonLatticeBoundary_lt` |
| Claim 12 (`main.tex:651`) | `claim12_faceExcess_lt` |
| Tightness witnesses (`main.tex:60`) | `exists_matchstickGraph_tight_three`, `exists_matchstickGraph_tight_seven` |
