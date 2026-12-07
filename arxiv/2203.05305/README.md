# How to Decide Whether Two Convex Octahedra Are Affinely Equivalent Using Their Natural Developments Only (`arXiv:2203.05305v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Alexandrov's paper *How to decide whether two convex octahedra are affinely equivalent using their natural developments only* (`arXiv:2203.05305v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

## Formalization Notes

The notes below record two typographical discrepancies observed in `alex_hs80.tex` (`arXiv:2203.05305v1`, submitted 2022-03-10; *J. Geom. Graph.* 26, No. 1, 29–38, 2022) along with the implicit dimension guard in Menger's theorem, together with the corresponding Lean 4 statements and counterexamples in `namespace Papers.arxiv_2203_05305`.

---

### 1. Simplex Volume Formula in Eq. (1) (`alex_hs80.tex:122-127`, echoed at `:340`)

- **Printed statement**: Equation (1) (`alex_hs80.tex:122-127`, citing Blumenthal [Bl70, §40, p. 98]) writes the squared Euclidean volume of an $n$-simplex $\{x_0, \dots, x_n\} \subset \mathbb{R}^n$ as
  $$[\mathrm{vol}(x_0, x_1, \dots, x_n)]^2 = \frac{(-1)^{n+1}}{2^n n!} \mathrm{cm}(x_0, x_1, \dots, x_n),$$
  with $n!$ rather than $(n!)^2$ in the denominator (and similarly $A = 2^2 2! [\mathrm{vol}(x_0, x_1, x_4)]^2$ instead of $2^2 (2!)^2 [\mathrm{vol}(x_0, x_1, x_4)]^2$ for $n = 2$ at `alex_hs80.tex:340`).
- **Mathematical note**: Since $\mathrm{cm}(x_0, \dots, x_n) = (-1)^{n+1} 2^n \det G$ where $G_{ij} = \langle x_i - x_0, x_j - x_0 \rangle$ and $\mathrm{vol}(x_0, \dots, x_n) = \frac{1}{n!} \sqrt{\det G}$, squaring introduces $(n!)^2$ in the denominator. For $n = 1$ the two expressions coincide ($1! = (1!)^2 = 1$), whereas for every $n \ge 2$ they differ by a factor of $n! \ge 2$ on every nondegenerate $n$-simplex (for instance, on the standard orthogonal $n$-simplex $\{0, e_1, \dots, e_n\}$, $\mathrm{vol}^2 = 1/(n!)^2$ while the printed right-hand side equals $1/n!$). Because Eq. (1) is used downstream in the paper only to infer strict positivity of leading signs and to cancel common dimensional factors in Eq. (13), this constant factor does not affect the qualitative structure of Section 3 or Section 4.
- **Formalization**:
  - Counterexample for all $n \ge 2$: `Papers.arxiv_2203_05305.eq1_printed_counterexample` (`Papers/arxiv_2203_05305/CayleyMenger.lean`).
  - Amended identity with $(n!)^2$: `Papers.arxiv_2203_05305.simplex_volume_sq_eq_cayleyMengerDet` (`Papers/arxiv_2203_05305/CayleyMenger.lean`).

---

### 2. Entry Substitution in Matrix (11) and Inequality (12) (`alex_hs80.tex:311-376`)

- **Printed statement**: In deriving the second group of necessary conditions for the tetrahedra $T_3 = \langle x_0, x_1, x_2, x_3 \rangle$ and $T_4 = \langle x_0, x_1, x_2, x_4 \rangle$ sharing the face $\langle x_0, x_1, x_2 \rangle$, line 311 instructs: *"In (8), substitute $t$ instead of $d_{34}^2$ (the other $d_{ij}$'s and $\delta_{14}$ are assumed to be fixed numbers borrowed from $P$)."* However, in the displayed $6 \times 6$ matrix (11) (`alex_hs80.tex:315-325`), $t$ is placed at the $(x_2, x_3)$ positions (replacing $\delta_{23}^2$, which was not fixed in the prose list) while $d_{34}^2$ at the $(x_3, x_4)$ positions is left unchanged. Expanding that displayed matrix yields $A = -\mathrm{cm}(x_0, x_1, x_4)$ (`alex_hs80.tex:331-338`) and the printed inequality (12) (`alex_hs80.tex:356-376`), where the $(x_2, x_3)$ entries are set to $0$ and the right-hand side is $-d_{34}^4 \mathrm{cm}(x_0, x_1, x_4)$.
- **Mathematical note**: On the standard regular convex octahedron with vertices $\pm e_1, \pm e_2, \pm e_3$ ($d_{ij}^2 = 2$ on all 12 edges and $\delta_{05}^2 = \delta_{14}^2 = \delta_{23}^2 = 4$ on all 3 diagonals), setting the $(x_2, x_3)$ entry to $0$ makes the $x_2$-row $(1, 2, 2, 0, 0, 2)$ and the $x_3$-row $(1, 2, 2, 0, 0, 2)$ of the $6 \times 6$ matrix identical, so the printed left-hand side of (12) equals $0$, whereas $-d_{34}^4 \mathrm{cm}(x_0, x_1, x_4) = -4 \cdot (-16) = 64$, reducing printed (12) to the false inequality $0 > 64$. Following the author's prose instruction at line 311 — substituting $t$ at the $(x_3, x_4)$ entry ($d_{34}^2$) while keeping $\delta_{23}^2$ at $(x_2, x_3)$ — gives $A = -\mathrm{cm}(x_0, x_1, x_2) > 0$, sets the $(x_3, x_4)$ entry to $0$ in $C$, and yields the exact Schur-complement identity
  $$C - A d_{34}^4 = \mathrm{cm}_{34 \mapsto 0}(x_0, x_1, x_2, x_3, x_4) + d_{34}^4 \mathrm{cm}(x_0, x_1, x_2) = 16\, d_{34}^2 \det[x_1 - x_0, x_2 - x_0, x_3 - x_0] \det[x_1 - x_0, x_2 - x_0, x_4 - x_0],$$
  which is strictly positive if and only if $x_3$ and $x_4$ lie in the same open halfspace bounded by $\mathrm{aff}(x_0, x_1, x_2)$ (evaluating on the regular octahedron to $176 > 48$, with difference $C - A d_{34}^4 = 128 > 0$). Notice also that in each of the 24 inequalities of Group 2 (and Group 4), the vertex pairs $\{x_{i_1}, x_{i_4}\}$ and $\{x_{i_2}, x_{i_3}\}$ are two diagonals of $P$, while $\{x_{i_3}, x_{i_4}\}$ is an edge, so each amended inequality depends on two diagonal variables rather than one (`alex_hs80.tex:380-382`), leaving Theorem 2 (`alex_hs80.tex:475-484`) intact since Theorem 2 quantifies jointly over all diagonal lengths.
- **Formalization**:
  - Counterexample to printed (12) on `regularOctahedron`: `Papers.arxiv_2203_05305.printedEq12_regularOctahedron_counterexample` (`Papers/arxiv_2203_05305/NecessaryConditions.lean`).
  - Repaired zero-pair determinant, exact Schur identity, and Group 2/Group 4 conditions: `Papers.arxiv_2203_05305.cayleyMengerDetZeroPair`, `Papers.arxiv_2203_05305.cayleyMengerDetZeroPair_add_eq`, `Papers.arxiv_2203_05305.GroupTwoConditions`, and `Papers.arxiv_2203_05305.GroupFourConditions` (`Papers/arxiv_2203_05305/NecessaryConditions.lean`).

---

### 3. Implicit Dimension Guard `1 ≤ n` in Menger's Theorem (`alex_hs80.tex:136-156`)

- **Statement context**: Theorem 1 (`alex_hs80.tex:136-156`) characterizes semimetric spaces embedding isometrically in $\mathbb{R}^n$ but not in $\mathbb{R}^{n-1}$ via conditions (2)–(5) for $k = 1, 2, \dots, n$, implicitly assuming $n \ge 1$.
- **Formalization**: `Papers.arxiv_2203_05305.menger_embedding_theorem` (`Papers/arxiv_2203_05305/Menger.lean`) carries the explicit hypothesis `(hn : 1 ≤ n)` matching this implicit domain and guarding Lean's $\mathbb{N}$-subtraction `n - 1` (since `0 - 1 = 0` would otherwise make the left-hand side false on a one-point space while the right-hand side holds vacuously, verified by `Papers.arxiv_2203_05305.menger_embedding_theorem_zero_counterexample`).

## Source & Attribution

- **Title**: *How to decide whether two convex octahedra are affinely equivalent using their natural developments only*
- **Author(s)**: Victor Alexandrov
- **Copyright**: Copyright © 2022 Victor Alexandrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05305 (`arXiv:2203.05305` / `arXiv:2203.05305v1`, submitted 2022-03-10); *J. Geom. Graph.* 26, No. 1, 29–38 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate geometric lemmas, cited classical prerequisites (including Menger's 1928 isometric embedding theorem for semimetric spaces and Cauchy's rigidity theorem for convex octahedra), and the main characterization theorem are proved inside `namespace Papers.arxiv_2203_05305` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor typographical discrepancies in Eq. (1) and Matrix (11)/Inequality (12) of `alex_hs80.tex` and the implicit `1 ≤ n` guard in Menger's theorem are documented in `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2203_05305/Defs.lean` | Special vertex enumeration (`opp`, `isOctEdge`, `isOctDiagonal`, `isOctFace`, `octEdges`, `octFaces`) built on `SimpleGraph.octahedronGraph`, geometric and convex octahedra (`IsOctahedron`, `IsConvexOctahedron`, `octahedronSurface`) in `ℝ³`, planar natural developments (`NaturalDevelopment`, `SameNaturalDevelopment`, `IsNaturalDevelopmentOf`), and labeled/unlabeled affine equivalence (`AffinelyEquivalentOctahedra`, `AffinelyEquivalentOctahedraSurface`). |
| `Papers/arxiv_2203_05305/CayleyMenger.lean` | Cayley–Menger matrices and determinants (`cayleyMengerMatrix`, `cayleyMengerDet`), Schur-complement reduction to Gram matrices (`cayleyMengerDet_eq_gramDet`, `transpose_mul_invOf_gram_mul`), bridge to `Affine.Simplex.cayleyMengerDet`, repaired simplex volume identity (`simplex_volume_sq_eq_cayleyMengerDet`), and counterexample (`eq1_printed_counterexample`) to printed Eq. (1) for $n \ge 2$. |
| `Papers/arxiv_2203_05305/Octahedron.lean` | Combinatorics of the 12 edges and 8 faces, `det3` basis/linear-independence characterizations, convex-body properties (`isCompact_convexHull_range`, `diagonal_segment_subset_convexHull`, `IsOctahedron.interior_convexHull_nonempty`), concrete `regularOctahedron`, canonical planar face triangles (`naturalDevelopmentOf`), and side-side-side congruence (`sameNaturalDevelopment_iff_edgeLength_eq`). |
| `Papers/arxiv_2203_05305/Menger.lean` | Isometric embedding predicate (`EmbedsIsometricallyIn`), complete proof of Menger's 1928 isometric embedding theorem (`menger_embedding_theorem`) for general semimetric spaces (`Metric.IsSemimetric`), and the `n = 0` guard counterexample (`menger_embedding_theorem_zero_counterexample`). |
| `Papers/arxiv_2203_05305/CauchyRigidity.lean` | Positive four-ray linear relation at vertices (`vertex_four_ray_relation`), polyhedral surface boundary theorem (`octahedronSurface_eq_frontier_convexHull`), congruence extension, and Cauchy's rigidity theorem for convex octahedra (`cauchy_rigidity_convexOctahedron`, `cauchy_rigidity_affinelyEquivalent`). |
| `Papers/arxiv_2203_05305/NecessaryConditions.lean` | Development semimetric (`devDist`, `isSemimetric_devDist`), Group 1 conditions (`GroupOneConditions`, `groupOne_eq6_of_naturalDevelopment`), exact Schur-complement halfspace identity (`cayleyMengerDetZeroPair_add_eq`), Group 2–5 conditions (`GroupTwoConditions`–`GroupFiveConditions`), `NecessaryConditions`, counterexample to printed Eq. (12) (`printedEq12_regularOctahedron_counterexample`), and necessity (`necessaryConditions_of_affinelyEquivalent`). |
| `Papers/arxiv_2203_05305/MainResult.lean` | Menger realization (`exists_embedding_of_groupOne`), convexity recovery (`isConvexOctahedron_of_groupTwo`), Alexandrov's main theorem (`alexandrov_theorem_2`, `alexandrov_theorem_2_devs`), unlabeled surface decision criterion (`problem_1_surface_iff`), and concrete positive/negative convex-octahedron witnesses (`stretchedRegularOctahedron`, `asymmetricConvexOctahedron`). |

## Verification

```bash
lake build --no-ansi -q
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2203_05305.MainResult' 'Papers.arxiv_2203_05305.Menger'
lake exe axioms --module 'Papers.arxiv_2203_05305.MainResult'
```
