# Polytopes, polyhedra, and the Farkas lemma (`arXiv:2212.00221`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Melvyn B. Nathanson, *"Polytopes, polyhedra, and the Farkas lemma"* (`arXiv:2212.00221`).

## Formalization Notes

Source paper: Melvyn B. Nathanson, *"Polytopes, polyhedra, and the Farkas lemma"*, `arXiv:2212.00221` (`main.tex`, header date January 15, 2023; initial arXiv submission 2022-11-30).

### 1. Empty-Polyhedron Boundary Case in Theorem 8 under $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$

- **Source location**:
  - Section 2 (`main.tex`, line 253): defines $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$.
  - Section 2 (`main.tex`, lines 272 and 274–284): notes $H(\mathbf{0}, b) = \emptyset$ for $b < 0$ and defines a polyhedron in $\mathbb{R}^n$ as a finite intersection of closed half-spaces, so $\emptyset = H(\mathbf{0}, -1)$ is a polyhedron.
  - Section 4 (`main.tex`, lines 437–440): defines a cone $C \subseteq \mathbb{R}^n$ as a nonempty set closed under nonnegative scalar multiplication, so $\mathbf{0} \in C$.
  - Section 6 (`main.tex`, line 885 and lines 989–992, Theorem 8 `\label{Farkas:theorem:PQC}`): defines a polytope as the convex hull of a finite set of points and states that a subset $P \subseteq \mathbb{R}^n$ is a polyhedron if and only if $P = Q + C$ for some polytope $Q$ and finitely generated convex cone $C$.
  - Proof of Theorem 8 (`main.tex`, lines 1176 and 1200–1215): when $k = 0$ (i.e., $\{\mathbf{w}_j : \varepsilon_j = 1\} = \emptyset$, which is the case when $P = \emptyset$), line 1176 sets $Q = \{\mathbf{0}\}$, and lines 1200–1208 represent any $\mathbf{x}_Q \in Q$ as $\sum_{j=1}^k \lambda_j \mathbf{w}_j$ with $\sum_{j=1}^k \lambda_j = 1$.

- **Note**:
  Under the Section 2 convention $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$, every polytope $Q$ is nonempty, and every finitely generated convex cone $C$ contains $\mathbf{0}$, so every Minkowski sum $Q + C$ is nonempty (specifically, for $k = 0$ and $Q = \{\mathbf{0}\}$, $Q + C = C \ni \mathbf{0}$, and the empty sum $\sum_{j=1}^0 \lambda_j$ equals $0$ rather than $1$). Consequently, the empty polyhedron $P = H(\mathbf{0}, -1) = \emptyset \subseteq \mathbb{R}^n$ cannot be written as $Q + C$ under $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$. Under the standard convex-geometry convention $\mathrm{conv}(\emptyset) = \emptyset$, $k = 0$ yields $Q = \emptyset$ and $\emptyset + C = \emptyset$, so Theorem 8 holds without restriction for all subsets $P \subseteq \mathbb{R}^n$.

- **Lean formalization (`Papers/arxiv_2212_00221/StructureOfPolyhedra.lean`)**:
  - **Canonical unconditional theorem (`Convex.IsPolytope`, where $\mathrm{conv}(\emptyset) = \emptyset$)**: `Papers.arxiv_2212_00221.isConvexPolyhedron_iff_exists_isPolytope_add_fgCone` (and `isConvexPolyhedron_iff_exists_fgCone_add_isPolytope`) proves Theorem 8 for all $P \subseteq \mathbb{R}^n$.
  - **Counterexample under $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$ (`IsNathansonPolytope`)**: `Papers.arxiv_2212_00221.empty_closedHalfSpace_counterexample_nathansonPolytope` proves that $P = H(\mathbf{0}, -1) = \emptyset$ satisfies `TauCeti.IsConvexPolyhedron P`, while no `Q, C` satisfying `IsNathansonPolytope Q` and `IsFinitelyGeneratedCone C` satisfy $P = Q + C$.
  - **Sharp nonempty characterization under $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$**: `Papers.arxiv_2212_00221.isConvexPolyhedron_and_nonempty_iff_exists_nathansonPolytope_add_fgCone` proves that $P = Q + C$ with `IsNathansonPolytope Q` and `IsFinitelyGeneratedCone C` holds if and only if $P$ is a nonempty polyhedron (`TauCeti.IsConvexPolyhedron P ∧ P.Nonempty`).

## Source & Attribution

- **Title**: *Polytopes, polyhedra, and the Farkas lemma*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2022 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00221 (`arXiv:2212.00221v2`); arXiv math.CO (2022). Formalized from `main.tex` (header date January 15, 2023; `SOURCE_LICENSE.txt` initial submission date 2022-11-30; staged without version-pinned `arxiv_metadata.json`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All definitions, worked examples, lemmas, and theorems in Sections 1–6 of `main.tex` (compiled lines 1–1252) are formalized inside `namespace Papers.arxiv_2212_00221` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved hypotheses.

Results are stated on canonical upstream carriers across Mathlib, TauCeti, and PaperLib:
- Euclidean coordinate vectors `Fin n → ℝ` with pointwise order `≤`, inner product `dotProduct` (`⬝ᵥ`), and matrices `Matrix (Fin m) (Fin n) ℝ` (`mulVec`, `vecMul`, `transpose`).
- `Convex ℝ`, `convexHull ℝ`, `Convexity.StdSimplex ℝ (Fin k)`, `PointedCone ℝ`, `PointedCone.hull ℝ`, `Submodule.FG`, and pointwise Minkowski addition `+` on `Set (Fin n → ℝ)`.
- `TauCeti.IsConvexPolyhedron` (`TauCeti.Analysis.Convex.Polyhedron.Basic`), `Matrix.halfspacePolyhedron` (`PaperLib.Optimization.IntegerProgramming.Basic`), and `Convex.IsPolytope` (`PaperLib.Geometry.Convex.Zonotope`).

One empty-polyhedron boundary note regarding the empty-set convex-hull convention $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$ in Section 2 (`main.tex`, line 253) and the proof of Theorem 8 (`main.tex`, line 1176) is documented in `## Formalization Notes`: on canonical `Convex.IsPolytope` (where $\mathrm{conv}(\emptyset) = \emptyset$), Theorem 8 holds for all subsets $P \subseteq \mathbb{R}^n$, whereas under $\mathrm{conv}(\emptyset) = \{\mathbf{0}\}$ (`IsNathansonPolytope`), $P = Q + C$ characterizes nonempty polyhedra.

## Module Structure

- `Papers/arxiv_2212_00221/Defs.lean` — **Sections 1–2 & shared definitions**: entrywise nonnegative/nonpositive matrices (`IsNonnegMatrix`, `IsNonposMatrix`), standard simplex (`simplexSet`, bridged to `Convexity.StdSimplex` and `convexHull`), finite convex-combination characterizations (`convex_iff_forall_simplexSet_sum_mem`, `mem_convexHull_iff_exists_simplexSet`), closed half-spaces (`closedHalfSpace`), equivalence between `TauCeti.IsConvexPolyhedron` and `Matrix.halfspacePolyhedron`, mixed `≤`/`≥`/`=` constraint polyhedra (`isConvexPolyhedron_mixed_constraints`), coordinate projections (`coordProj`), cones (`IsCone`, `IsConvexCone`, `conicHull`, `IsFinitelyGeneratedCone`, `matrixCone`, `conicalPolyhedron`, `IsPolyhedralCone`), and `nathansonConv` / `IsNathansonPolytope`.
- `Papers/arxiv_2212_00221/Projections.lean` — **Section 3 (*Projections*)**: single-step and $k$-fold projection factorizations (`coordProj_step`, `coordProj_eq_iterCoordProjOne`, `coordProj_example_five_two`), convexity of linear images and projections (`convex_linearMap_image`, `convex_coordProj_image`, Lemma 1), Fourier–Motzkin row partition and variable elimination (`exists_fourierMotzkin_halfspacePolyhedron`), and Theorem 1 (`isConvexPolyhedron_coordProj_image`).
- `Papers/arxiv_2212_00221/ConvexCones.lean` — **Section 4 (*Convex cones*)**: elementary cone properties (`IsCone.zero_mem`, `isBounded_iff_eq_singleton_zero_of_isCone`, `convex_iff_add_mem_of_isCone`, `IsCone.union`, `union_distinct_lines_isCone_and_not_convex`, `union_two_axes_isCone_and_not_convex`, `isConvexCone_quadraticNonnegMatrices`), Theorem 2 (`isConvexCone_conicHull`, `convex_conicHull`), Theorem 3 (`matrixCone_eq_conicHull_cols`, `isConvexCone_matrixCone`), Lemma 2 (`isPolyhedralCone_conicalPolyhedron`, `halfspacePolyhedron_eq_conicalPolyhedron_of_isCone`, `exists_pos_conicalPolyhedron_of_isPolyhedralCone`), Lemma 3 (`IsCone.linearMap_image`, `IsCone.coordProj_image`), Theorem 4 / Weyl's theorem (`weyl_isPolyhedralCone_of_isFinitelyGeneratedCone`), and Theorem 5 / the Farkas lemma (`exists_nonneg_mulVec_eq_iff_not_exists_separating`, `farkas_lemma`).
- `Papers/arxiv_2212_00221/Duality.lean` — **Section 5 (*A duality*)**: worked planar duality example (`dualityExampleA₁`, `dualityExampleB₁`, `conicalPolyhedron_dualityExampleB₁_eq_matrixCone_transpose_A₁`, `conicalPolyhedron_dualityExampleA₁_eq_matrixCone_transpose_B₁`), Theorem 6 (`conicalPolyhedron_transpose_eq_matrixCone_transpose`, `conicalPolyhedron_eq_matrixCone_iff_transpose`), and Theorem 7 / Minkowski's theorem (`minkowski_isFinitelyGeneratedCone_of_isPolyhedralCone`, `isPolyhedralCone_iff_isFinitelyGeneratedCone`).
- `Papers/arxiv_2212_00221/PolytopeExamples.lean` — **Section 6 (*Structure of polyhedra*, examples)**: simplices and non-collinear triangles as polytopes (`isPolytope_simplexSet`, `IsTriangle`), planar triangle `triangleT` with its three convex generating sets (`convexHull_three_vertices_eq_triangleT`, `convexHull_five_points_eq_triangleT`, `convexHull_segment_union_apex_eq_triangleT`), Minkowski sum characterization (`minkowskiSum_eq`), and worked decompositions $P_1 = Q_1 + C_1$ (`structureExampleP₁_eq_add`) and $P_2 = Q_2 + C_2$ (`structureExampleP₂_eq_add`).
- `Papers/arxiv_2212_00221/StructureOfPolyhedra.lean` — **Section 6 (*Structure of polyhedra*, Theorem 8)**: augmented matrices (`augmentMatrix`, `existsUnique_augmentMatrix_eq`, `augmentMatrix_mulVec_snoc_nonpos_iff`), horizontal block concatenation (`concatMatrices`, `concatMatrices_col_colOffset`), homogenization (`homogenizeMatrix`, `mem_conicalPolyhedron_homogenizeMatrix_iff`), Theorem 8 / Minkowski–Weyl decomposition (`isConvexPolyhedron_iff_exists_isPolytope_add_fgCone`), empty-polyhedron counterexample (`empty_closedHalfSpace_counterexample_nathansonPolytope`), and sharp nonempty characterization (`isConvexPolyhedron_and_nonempty_iff_exists_nathansonPolytope_add_fgCone`).
- `Papers/arxiv_2212_00221.lean` — Umbrella module re-exporting all modules above.
