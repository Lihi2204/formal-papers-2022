# Formalization of `arXiv:2202.04004`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gabriele Bianchi, Richard J. Gardner, and Paolo Gronchi,
*Full rotational symmetry from reflections or rotational symmetries in finitely many subspaces*
(`arXiv:2202.04004v2`, Indiana Univ. Math. J. 71 (2022), 767–784).

## Formalization Notes

Source: Gabriele Bianchi, Richard J. Gardner, and Paolo Gronchi, *Full rotational symmetry from
reflections or rotational symmetries in finitely many subspaces* (`arXiv:2202.04004v2`,
`Reflections9.tex`, published in Indiana Univ. Math. J. 71 (2022),
767–784).

Two minor statement discrepancies were encountered in the compiled LaTeX source. Neither affects
any of the main theorems or corollaries in Sections 3 and 4; both are witnessed and repaired
formally under standard Lean axioms.

### 1. Codimension-1 scope of `SO(n)_H` invariance (Section 2, `Reflections9.tex:145`)

- **Compiled source statement**: In Section 2 (`Reflections9.tex`, line 145, under the standing
  assumption $n \ge 2$), the paper defines a set $X \subset \mathbb{R}^n$ to be rotationally
  symmetric with respect to an $i$-dimensional subspace $H$ if for all $x \in H$,
  $X \cap (H^\perp + x)$ is a union of $(n - i - 1)$-dimensional spheres centered at $x$, and
  states: *"These are precisely the sets that are invariant under each element of $O(n)_H$ or of
  $SO(n)_H$. If $\dim H = n-1$, then $X$ is rotationally symmetric with respect to $H$ if and only
  if it is $H$-symmetric."*
- **Note**: While rotational symmetry with respect to $H$ is equivalent to $O(n)_H$
  invariance for every subspace $H$, it is equivalent to $SO(n)_H$ invariance only when
  $\dim H \le n - 2$. When $\dim H = n - 1$, the orthogonal complement $H^\perp$ is
  $1$-dimensional, so any isometry fixing $H$ acts on $H^\perp$ as $\pm \mathrm{Id}$; the
  determinant-$1$ condition forces $SO(n)_H = \{\mathrm{Id}\}$, making $SO(n)_H$-invariance
  vacuous for every set $X \subset \mathbb{R}^n$.
- **Formal witness and repair**:
  - `Papers.arxiv_2202_04004.specialOrthogonalStabilizer_eq_bot_of_finrank_eq_sub_one` proves
    $SO(E)_H = \{\mathrm{Id}\}$ whenever $\dim H + 1 = \dim E$.
  - `Papers.arxiv_2202_04004.not_isRotationallySymmetric_of_invariant_specialOrthogonalStabilizer_fin_two`
    constructs $H = \mathbb{R} e_0 \subset \mathbb{R}^2$ ($\dim H = 1 = 2 - 1$) and the closed
    upper half-disk $K \in \mathcal{K}^2_2$ (a convex body with nonempty interior) that is
    invariant under $SO(2)_H$ yet neither $H$-symmetric nor rotationally symmetric with respect
    to $H$.
  - `Papers.arxiv_2202_04004.isRotationallySymmetric_iff_isGroupInvariantSet_orthogonalStabilizer`
    proves the $O(n)_H$ equivalence in full generality,
    `Papers.arxiv_2202_04004.isRotationallySymmetric_iff_isGroupInvariantSet_specialOrthogonalStabilizer`
    proves the $SO(n)_H$ equivalence under the sharp condition $\dim H + 2 \le \dim E$ (which is
    satisfied by all subspaces in Section 4, where $1 \le \dim H_j \le n - 2$), and
    `Papers.arxiv_2202_04004.isRotationallySymmetric_iff_reflection_invariant_of_finrank_eq_sub_one`
    proves the equivalence with $H$-symmetry when $\dim H = n - 1$.

### 2. Number of opposite-edge midpoint axes of a regular tetrahedron (Section 5, `Reflections9.tex:528`)

- **Compiled source statement**: In the concluding example of Section 5 (`Reflections9.tex`,
  line 528), the paper writes: *"For example, if $E$ is the set of vertices of a regular simplex
  $T$ inscribed in $S^2$, and $H_j \in \mathcal{G}(n,1)$, $j=1,\dots,4$, are the lines through the
  midpoints of opposite pairs of edges of $T$, then $R_{H_j} E = E$, $j=1,\dots,4$, but
  $R_{H_j^\perp} E \neq E$, $j=1,\dots,4$."*
- **Note**: A regular simplex $T$ inscribed in $S^2 \subset \mathbb{R}^3$ (so $n = 3$) is
  a regular tetrahedron, which has $4$ vertices and $\binom{4}{2} = 6$ edges, partitioned into
  $3$ pairs of opposite edges rather than $4$. Thus there are $3$ lines $H_1, H_2, H_3$ through
  the midpoints of opposite pairs of edges.
- **Formal witness and repair**:
  - `Papers.arxiv_2202_04004.regular_tetrahedron_three_opposite_edge_axes` proves that any
    $4$-element vertex set admits exactly $3$ unordered partitions into disjoint pairs of edges.
  - `Papers.arxiv_2202_04004.regular_tetrahedron_edge_midpoint_reflections` constructs the
    regular tetrahedron vertex set $E \subset S^2$ together with the $3$ lines
    $H_1, H_2, H_3 \in \mathcal{G}(3,1)$ through midpoints of opposite pairs of edges and proves
    $R_{H_j} E = E$ and $R_{H_j^\perp} E \neq E$ for $j = 1, 2, 3$.

## Source & Attribution

- **Title**: *Full rotational symmetry from reflections or rotational symmetries in finitely many subspaces*
- **Author(s)**: Gabriele Bianchi, Richard J. Gardner, Paolo Gronchi
- **Copyright**: Copyright © 2022 Gabriele Bianchi, Richard J. Gardner, Paolo Gronchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04004v2 (`arXiv:2202.04004v2`); DOI: https://doi.org/10.1512/iumj.2022.71.9818; Indiana Univ. Math. J. 71 (2022), 767-784
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, main theorems, corollaries, remarks, and section examples in
`Reflections9.tex` (Sections 2–5; Section 5's Problems 5.1–5.2 are
open questions) are formalized and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems. All declarations
live inside `namespace Papers.arxiv_2202_04004` and are exported via `Papers/arxiv_2202_04004.lean`.

Two minor statement discrepancies in `Reflections9.tex` (the codimension-1 scope of $SO(n)_H$
invariance in Section 2, line 145, and the count of opposite-edge midpoint axes of a regular
tetrahedron in Section 5, line 528) are witnessed by formal counterexamples and repaired cleanly in
`## Formalization Notes`.

## Module Map & Source Correspondence

| Module | Source items (`Reflections9.tex`) | Key declarations (`Papers.arxiv_2202_04004.*`) |
|:--- |:--- |:--- |
| `Defs.lean` | §2 (`L130–150`), eq. (4) (`L224`), eq. (10) (`L285`) | `specialOrthogonalGroup`, `orthogonalStabilizer`, `specialOrthogonalStabilizer`, `orbit_orthogonalStabilizer`, `HasOrthogonalPartition`, `reflection_orthogonal_eq_neg_mul`, `reflection_orthogonal_mul_reflection_orthogonal` |
| `RotationalSymmetry.lean` | §2 (`L145`, `L149`) | `IsRotationallySymmetric`, `isRotationallySymmetric_iff_isGroupInvariantSet_orthogonalStabilizer`, `isRotationallySymmetric_iff_isGroupInvariantSet_specialOrthogonalStabilizer`, `isRotationallySymmetric_iff_reflection_invariant_of_finrank_eq_sub_one`, `not_isRotationallySymmetric_of_invariant_specialOrthogonalStabilizer_fin_two`, `IsUnionOfOriginSpheres`, `IsOriginBall`, `radialSlice` |
| `PrincipalAngles.lean` | §3 eq. (5) (`L229–235`), eq. (6) (`L236–240`), Lemma 3.4 (`L241–281`) | `exists_strictMono_linearIndependent_pi`, `exists_principal_angles_basis_general`, `exists_principal_angles_basis`, `exists_principal_angles_representation`, `pr_two_i_reflections` |
| `KroneckerPlanes.lean` | §3 Lemma 3.5 (`L290–307`), Lemma 3.6 (`L309–347`) | `pr_kronecker`, `choicePlane1`, `choicePlane2`, `choicePlane3`, `pr_sh1sh2sh3`, `pr_sh1sh2sh3_invariant` |
| `LinesAndHyperplanes.lean` | §3 Lemma 3.1 (`L158–173`), Theorem 3.2 (`L184–216`), BCD Prop. 4.2 (`L218–219`), Remark 3.3 (`L221–227`) | `lemma_MS`, `IrrationalAngleLines`, `teo_sphericalsym_lines`, `burchard_chambers_dranovski_prop42`, `remoct16_osymmetric_iff` |
| `SymmetryExtension.lean` | §3 Lemma 3.7 (`L351–409`, symmetry extension lemma) | `extension_lemma`, `extension_lemma_orthogonal` |
| `ReflectionMain.lean` | §3 Theorem 3.8 (`L413–433`), Corollary 3.9 (`L435–454`) | `SatisfiesFinthmConditions`, `finthm_le_half`, `finthm_gt_half`, `finthm`, `reflectionCount`, `cor21June` |
| `RotationalMain.lean` | §4 Theorem 4.1 (`L460–486`), Corollary 4.2 (`L488–497`), Corollary 4.3 (`L501–513`), §5 example (`L528`) | `thm_rotational_symmetry`, `cor22June`, `corSep26_lines`, `corSep26_no_finite_k`, `regular_tetrahedron_edge_midpoint_reflections`, `regular_tetrahedron_three_opposite_edge_axes` |

## Proof Highlights

- **Ambient carriers**: All results use canonical `EuclideanSpace ℝ (Fin n)` (and arbitrary
  finite-dimensional real inner product spaces `E` where natural), `E ≃ₗᵢ[ℝ] E` with closed
  subgroups and invariant sets from `PaperLib.Geometry.Convex.OrthogonalGroup`, sphere actions
  from `PaperLib.Geometry.Sphere.LinearIsometry`, `Submodule.reflection`, `ConvexBody E` with
  nonempty interior, and Kronecker's approximation theorem from
  `TauCeti.NumberTheory.DiophantineApproximation.Kronecker`.
- **Symmetry extension lemma (`SymmetryExtension.lean`)**: Proved directly in Lean under standard
  Lean axioms by combining the elementary matrix/operator exponential (`NormedSpace.exp`) of
  skew-adjoint generators of `O(E)_{Lᗮ}` and `R_H O(E)_{Lᗮ} R_H` with the surjective strict
  derivative open-mapping theorem (`HasStrictFDerivAt.map_nhds_eq_of_surj`) on the
  connected spherical slice `S_x = S^{n-1} ∩ (M + x)`.
- **Burchard–Chambers–Dranovski Proposition 4.2 (`LinesAndHyperplanes.lean`)**: Proved directly
  alongside Theorem 3.2 from the shared pairwise-reflection-product engine
  `eq_sphere_of_pairwise_reflection_invariant` and eq. (10).
