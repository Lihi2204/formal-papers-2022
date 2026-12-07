# Formalization of `arXiv:2207.07865`: *A new perspective on taxicab conic sections*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of every theorem, lemma, construction, and special-case classification in *A new perspective on taxicab conic sections* by Emily Frost, Dylan Helliwell, and Suki Shergill (`arXiv:2207.07865v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A new perspective on taxicab conic sections*
- **Author(s)**: Emily Frost, Dylan Helliwell, Suki Shergill
- **Copyright**: Copyright © 2022 Emily Frost, Dylan Helliwell, Suki Shergill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07865v1 (`arXiv:2207.07865v1`, submitted 2022-07-16); arXiv math.MG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Conventions

- **Canonical carriers**: Taxicab space $(\mathbb{R}^n, d)$ is formalized on Mathlib's `PiLp 1 (fun _ : Fin n ↦ ℝ)` using `Metric.infDist`, `Metric.sphere`, `segment ℝ`, and `openSegment ℝ`. In Section 6.2, the Euclidean parameter region $U_\kappa \subseteq \mathbb{R}^2$ is formalized on `EuclideanSpace ℝ (Fin 2)` using `Metric.ball`, `closure`, and `frontier`.
- **Indexing**: Lean's `Fin 3` coordinates `(0, 1, 2)` correspond to the paper's `(1, 2, 3)`.
- **Conic section types**: In `ActiveWedges.lean`, conic sections $T = C(\ell_a, P_A, \kappa) \cap S$ are classified topologically as:
  - `IsEllipseSection T := Bornology.IsBounded T`,
  - `IsParabolaSection T := ¬ Bornology.IsBounded T ∧ IsConnected T`,
  - `IsHyperbolaSection T := ¬ Bornology.IsBounded T ∧ Nonempty (ConnectedComponents T ≃ Fin 2)`.
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2207_07865` and are exported via `Papers/arxiv_2207_07865.lean`.

## Module Map

| Module | Paper Section(s) | Main Formalized Results |
|---|---|---|
| `Metric.lean` | §2.1–2.3 | Taxicab metric on `PiLp 1`, partial distances `partialDist1`/`partialDist2`, circles/spheres, great circles, signed-permutation isometries, coordinate planes |
| `ObliqueSubspaces.lean` | §2.3 | Induced metrics on one-axis planes (isometric to `ℝ²`, no ambient isometry to a coordinate plane) and general no-axis oblique planes (hexagonal spheres, non-isometric to `ℝ²`) |
| `SumAbs.lean` | §3.4.1 | `Dominates`, `TransitionallyDominates`, term merging, global minimization of $\sum_i \|m_i t - b_i\|$ (Lemma 3.2) |
| `ConeAndPlane.lean` | §3.1–3.3, §3.5 | `taxicabCone`, `slicingPlane`, `infDist_taxicabPlane_eq` (Theorem 3.1), parameter spaces `𝒫`/`𝒫'`, cube contact faces/edges, gnomonic bijection, slice line `P^S` |
| `LineDistance.lean` | §3.4.2–3.4.3, §3.5 | Double-wedges `W^i`, reference planes `P^i`, Lemma 3.3, `infDist_taxicabLine_of_*` (Theorem 3.4), reference lines `ρ^i` |
| `LineParamSpace.lean` | §3.4.4 | Cuboctahedron parameter space `ℒ`, alternative space `ℒ'`, gnomonic bijection, and region images |
| `Vertices.lean` | §4.1 | `nonhorizontalVertex` ($v^{i\pm}$), `vertexDenom`, explicit and alternative formulas (Theorem 4.1, Eqs. (3)–(8)) |
| `ActiveWedges.lean` | §3.5.1, §4.2, §4.4 | Active rays, active wedges, adjacency/anti-adjacency, `closedRay`, `complementaryRays`, `IsEllipseSection`, `IsParabolaSection`, `IsHyperbolaSection` |
| `SectionConstruction.lean` | §4.2 | Connect-the-dots construction of $C(\ell_a, P_A, \kappa) \cap S$ for non-horizontal $\ell_a$ (Theorem 4.2) |
| `AuxiliaryPoints.lean` | §4.3 | Six auxiliary points `ω^{i,j±}` on `P^S` (Theorem 4.3), $\kappa$-independence, and active counts (2 or 3) |
| `AuxiliaryConstruction.lean` | §4.3 | Ray-based construction from active auxiliary points (Theorem 4.4, finite and infinite auxiliary-point cases) |
| `VertexPositions.lean` | §4.4 | Vertex positioning relative to $a$ and $P^S$ (Lemma 4.5) |
| `SectionTopology.lean` | §4.4 | Exact topological criteria characterizing ellipses, parabolas, and hyperbolas via finite/infinite vertices and sides of $P^S$ |
| `SectionClassification.lean` | §4.4 | Characterizing strip `Q_{A,\kappa}`, its 2D closure/frontier, unit circle `σ_1(0)`, Lemma 4.6, and Theorem 4.7 |
| `HorizontalLine.lean` | §5 | Horizontal defining lines: vertices (Theorem 5.1), horizontal auxiliary points $w^{I\pm}, w^{I\!I\pm}$ (Theorem 5.2, plus line 1066 counterexample/repair), ray construction (Theorem 4.4, horizontal case), hyperbola theorem (Theorem 5.3), and limit realization (§5.3.1) |
| `PerpendicularCone.lean` | §6.1–6.2 | Horizontal defining plane (Theorem 6.1 + circle/parallelogram/rhombus/hexagon shapes) and perpendicular cones $A = a$ classified by $U_\kappa$, $\partial U_\kappa$, $\overline{U_\kappa}^c$ (Theorem 6.2, plus line 1252 origin-disk counterexample/repair) |
| `RedundancyAndTraditional.lean` | §6.3–6.4 | Similarity redundancies for steep lines (Theorem 6.3) and parallel slice planes (Theorem 6.4), focus-directrix realization, and the near-miss parabola ($A = (1,4,1)$, $a = (2,0,1)$) |
| `TraditionalConics.lean` | §6.4 | Unrestricted focus-directrix similarity realization (`exists_areSimilarSections_focusDirectrixConic`), translation sharpness, and general non-realizability of non-circle two-foci taxicab ellipses (`twoFociEllipse_ne_taxicabCone`) |
| `TraditionalHyperbolaAsymptotes.lean` | §6.4 | Asymptotic ray and quadrant obstructions for non-horizontal nondegenerate taxicab cones |
| `TraditionalHyperbolas.lean` | §6.4 | General non-realizability of two-foci taxicab hyperbolas (`twoFociHyperbola_ne_taxicabCone`) |
| `NearMissParabolas.lean` | §6.4.1 | Line 1494 non-steep parabola slope-difference counterexample and sharp general repairs for shallow and intermediate lines |

## Formalization Notes

All 18 numbered theorems and lemmas in `arXiv:2207.07865v1` (`taxicab-conic-sections.tex`) hold as stated and are proved in full generality under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor prose remarks in the preprint admit counterexamples in their literal phrasing and are formalized with both explicit counterexamples and sharp repairs:

1. **Sign pairing of horizontal auxiliary points when $|a_1| = |a_2|$ (`taxicab-conic-sections.tex:1066`, `arXiv:2207.07865v1`, Section 5.2.1):**
   - *Source remark*: *"Note that if $|a_1| = |a_2|$ then $w^{I \pm} = w^{I\!I \mp}$."*
   - *Clarification & formalization*: Comparing the formulas at lines 1056–1063 for $a = (a_1, a_2, 0)$ with $A_1 a_1 + A_2 a_2 \ne 0$, one has $w^{I s} = w^{I\!I (!s)}$ when $a_1 = a_2$ (`Papers.arxiv_2207_07865.horizAuxPointI_eq_horizAuxPointII_not_of_eq`), whereas when $a_1 = -a_2$ the sign does not invert: $w^{I s} = w^{I\!I s}$ (`Papers.arxiv_2207_07865.horizAuxPointI_eq_horizAuxPointII_of_eq_neg`), while $w^{I+} \ne w^{I\!I-}$ (`Papers.arxiv_2207_07865.horizAuxPointI_ne_horizAuxPointII_not_counterexample`, `Papers.arxiv_2207_07865.not_forall_horizAuxPointI_eq_horizAuxPointII_not` for $a = (1, -1, 0)$, $A = (1, 0, 1)$, $\kappa = 1$). In both cases the unordered pairs coincide (`Papers.arxiv_2207_07865.horizAuxPointI_pair_eq_horizAuxPointII_pair`), leaving all downstream Section 5 constructions unaffected.

2. **Origin point in $U_\kappa$ when $0 < \kappa < \tfrac{1}{2}$ (`taxicab-conic-sections.tex:1252`, `arXiv:2207.07865v1`, Section 6.2):**
   - *Source remark*: *"Note that when $0 < \kappa < \frac{1}{2}$, the disk at the origin is a subset of the others and so does not add anything to the union or contribute to the boundary."*
   - *Clarification & formalization*: Because $B^E_r(x)$ is defined at line 1239 as the *open* Euclidean ball, $(0, 0)$ lies on the boundary of each off-center open disk $B^E_{1/(2\kappa)}(\pm \tfrac{1}{2\kappa}, 0)$ and $B^E_{1/(2\kappa)}(0, \pm \tfrac{1}{2\kappa})$ and hence outside their union $F_\kappa$, while $(0, 0) \in B^E_{1/\sqrt{\kappa}}(0, 0)$ (`Papers.arxiv_2207_07865.not_perpOriginDisk_subset_perpFourDisks`, `Papers.arxiv_2207_07865.not_perpOriginDisk_subset_perpFourDisks_quarter`). Thus for $0 < \kappa \le \tfrac{1}{2}$ every *nonzero* point of $B^E_{1/\sqrt{\kappa}}(0, 0)$ lies in $F_\kappa$ (`Papers.arxiv_2207_07865.perpOriginDisk_diff_zero_subset_perpFourDisks`), $U_\kappa = \{(0, 0)\} \cup F_\kappa$ (`Papers.arxiv_2207_07865.perpEllipseRegion_eq_insert_zero_perpFourDisks`), and $\partial U_\kappa = \partial F_\kappa \setminus \{(0, 0)\}$ (`Papers.arxiv_2207_07865.frontier_perpEllipseRegion_eq_diff_zero`), so the origin disk contributes $(0, 0)$ to $U_\kappa$ (matching $A = (0, 0, 1) \in U_\kappa$) while its boundary circle remains disjoint from $\partial U_\kappa$ (`Papers.arxiv_2207_07865.disjoint_frontier_perpOriginDisk_perpEllipseRegion`). The complementary $\kappa > 2$ remark is confirmed in `Papers.arxiv_2207_07865.perpOpenSquare_subset_perpOriginDisk` and `Papers.arxiv_2207_07865.disjoint_frontier_perpOriginDisk_perpEllipseRegion_of_two_lt`.

3. **Edge-slope difference of non-steep cone-slice parabolas (`taxicab-conic-sections.tex:1494`, `arXiv:2207.07865v1`, Section 6.4.1):**
   - *Source remark*: *"In the example here, and in general if $\ell$ is not steep, the corresponding parabolas have slopes of corresponding edges that do not differ by 1."*
   - *Clarification & formalization*: While the specific near-miss example $A = (1, 4, 1)$, $a = (2, 0, 1)$, $\kappa = 1$ is indeed not a focus-directrix conic for any focus or directrix (`Papers.arxiv_2207_07865.nearMissSection_ne_focusDirectrixConic`), a *transitionally steep* line ($|a_1| + |a_2| = 1$, which is not steep) can yield a focus-directrix parabola whose non-vertical edges have slopes differing by $1$: for $A = (1, 4, 1)$, $a = (1, 0, 1)$, $\kappa = 1$, $C \cap S$ is a focus-directrix parabola with vertical upward rays and non-vertical edge slopes $-\tfrac{5}{8}$ and $\tfrac{3}{8}$ satisfying $\tfrac{3}{8} - (-\tfrac{5}{8}) = 1$ (`Papers.arxiv_2207_07865.transSteepParabola_counterexample`, `Papers.arxiv_2207_07865.not_forall_not_steep_parabola_slope_diff_ne_one`). Sharply repairing "not steep" to genuinely *shallow* or *intermediate* defining lines restores the non-focus-directrix obstruction: for $0$-dominant shallow lines ($1 + |a_2| < |a_1|$) the two non-vertical edge slopes satisfy $|m_2 - m_1| = 1/|a_1| < 1$ (`Papers.arxiv_2207_07865.shallow_parabola_slope_diff_eq_inv`), for axis-aligned $1$-dominant shallow lines ($a_1 = 0, |a_2| > 1$) they satisfy $|m_2 - m_1| = |a_2| > 1$ (`Papers.arxiv_2207_07865.axis_shallow_parabola_slope_diff_eq_abs`), and for intermediate lines any nondegenerate parabola has $4$ or $5$ finite vertices rather than $2$ or $3$ (`Papers.arxiv_2207_07865.intermediate_parabola_vertex_counts`, `Papers.arxiv_2207_07865.intermediate_parabola_five_vertices`).
