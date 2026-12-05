/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Merlini, Clément Henry, Davide
   Consoli, Lyes Rahmouni, Alexandre Dély, Francesco P. Andriulli, "Laplacian Filtered Loop-Star
   Decompositions and Quasi-Helmholtz Laplacian Filters: Definitions, Analysis, and Efficient
   Algorithms", arXiv:2211.07704 (v1), https://arxiv.org/abs/2211.07704v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Notation, Oriented 3D Surface Meshes, Basis Functions, and Loop–Star Matrices

This module formalizes the geometric, finite-element, and graph-theoretic foundations of Section
II of `arXiv:2211.07704v1` in Lean with standard axioms:

1. **Oriented closed 3D triangular surface meshes (`OrientedSurfaceMesh`)**: built directly on
   `AbstractSimplicialComplex (Fin N_L)` satisfying `IsClosedSurfaceTriangulation` and
   `IsCombinatoriallyOrientable`, with indexed edges, cyclically oriented triangular cells,
   coherent adjacent-cell orientations, and 3D Euclidean vertex embeddings in
   `EuclideanSpace ℝ (Fin 3)` with strictly positive triangle areas.
2. **Boundary-element basis functions, exact $L^2$ Gram matrices, and discretized EFIE**:
   the 3D outgoing Helmholtz Green kernel (`helmholtzGreenKernel`), discretized EFIE impedance and
   scalar-potential operators (`efieImpedance`, `efieScalarPotential`), Rao–Wilton–Glisson vector
   basis (`rwgBasis`), piecewise constant patch basis (`patchBasis`), affine barycentric pyramid
   basis (`pyramidBasis`), and their exact assembled positive-definite $L^2$ Gram matrices
   (`patchGramMatrix`, `pyramidGramMatrix`, `rwgGramMatrix`).
3. **Loop (`Λ`) and Star (`Σ`) transformation matrices**: `loopMatrix` and `starMatrix`, mutual
   orthogonality `Σᵀ * Λ = 0`, constant-vector kernels `Λ *ᵥ 1 = 0` and `Σ *ᵥ 1 = 0`, primal
   vertex and dual cell graph-Laplacian identities `Λᵀ * Λ = oneSkeleton.lapMatrix ℝ` and
   `Σᵀ * Σ = dualGraph.lapMatrix ℝ`, connectedness of `dualGraph`, exact rank formulas
   `Λ.rank = N_L - 1` and `Σ.rank = N_S - 1`, and the sphere-triangulation rank sum
   `Λ.rank + Σ.rank = N`.

Standard quasi-Helmholtz projectors, the three-way discrete Helmholtz–Hodge decomposition, and
concrete 3D surface-mesh benchmarks (`tetrahedronMesh`, `octahedronMesh`, `torusMesh`) are
developed in `Papers.arxiv_2211_07704.Projectors`.

## Main declarations

- `Papers.arxiv_2211_07704.OrientedSurfaceMesh`, `Papers.arxiv_2211_07704.rwgBasis`,
  `Papers.arxiv_2211_07704.patchBasis`, `Papers.arxiv_2211_07704.pyramidBasis`.
- `Papers.arxiv_2211_07704.patchGramMatrix`, `Papers.arxiv_2211_07704.pyramidGramMatrix`,
  `Papers.arxiv_2211_07704.rwgGramMatrix`, `Papers.arxiv_2211_07704.helmholtzGreenKernel`,
  `Papers.arxiv_2211_07704.efieImpedance`, `Papers.arxiv_2211_07704.efieScalarPotential`.
- `Papers.arxiv_2211_07704.OrientedSurfaceMesh.loopMatrix`,
  `Papers.arxiv_2211_07704.OrientedSurfaceMesh.starMatrix`,
  `Papers.arxiv_2211_07704.OrientedSurfaceMesh.starMatrix_transpose_mul_loopMatrix`,
  `Papers.arxiv_2211_07704.OrientedSurfaceMesh.loopMatrix_transpose_mul_self_eq_lapMatrix`,
  `Papers.arxiv_2211_07704.OrientedSurfaceMesh.starMatrix_transpose_mul_self_eq_dual_lapMatrix`,
  `Papers.arxiv_2211_07704.OrientedSurfaceMesh.rank_loopMatrix`,
  `Papers.arxiv_2211_07704.OrientedSurfaceMesh.rank_starMatrix`,
  `Papers.arxiv_2211_07704.OrientedSurfaceMesh.rank_loopMatrix_add_rank_starMatrix_eq`.

## Source correspondence

- `\label{sec:background}` (`LapFiltersTAP.tex`, lines 568–655):
  - `\label{eq:EFIE}`: `helmholtzGreenKernel`.
  - `\label{eq:rwg_def}` and `\label{fig:RWGconv}`: `OrientedSurfaceMesh`, `rwgBasis`,
    `patchBasis`, `pyramidBasis`, `patchGramMatrix`, `pyramidGramMatrix`, `rwgGramMatrix`.
  - `\label{eq:disc_EFIE}` (and line 1101): `efieImpedance`, `efieScalarPotential`.
  - `\label{eq:loopmat}` and `\label{eq:starmat}`: `OrientedSurfaceMesh.loopMatrix`,
    `OrientedSurfaceMesh.starMatrix`, `loopMatrix_transpose_mul_self_eq_lapMatrix`,
    `starMatrix_transpose_mul_self_eq_dual_lapMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2211_07704

/-! ### 1. 3D Euclidean triangle geometry and oriented closed surface meshes -/

section TriangleGeometry

/-- Gram determinant `‖r₁ - r₀‖² ‖r₂ - r₀‖² - ⟪r₁ - r₀, r₂ - r₀⟫²` of a 3D triangle `(r₀, r₁, r₂)`,
equal to the squared Euclidean norm of `(r₁ - r₀) × (r₂ - r₀)`, i.e. four times the squared area. -/
noncomputable def triangleGramDet3D (r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖r₁ - r₀‖ ^ 2 * ‖r₂ - r₀‖ ^ 2 - ⟪r₁ - r₀, r₂ - r₀⟫_ℝ ^ 2

theorem triangleGramDet3D_def (r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    triangleGramDet3D r₀ r₁ r₂ = ‖r₁ - r₀‖ ^ 2 * ‖r₂ - r₀‖ ^ 2 - ⟪r₁ - r₀, r₂ - r₀⟫_ℝ ^ 2 := rfl

@[simp, grind =] theorem triangleGramDet3D_apply (r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    triangleGramDet3D r₀ r₁ r₂ = ‖r₁ - r₀‖ ^ 2 * ‖r₂ - r₀‖ ^ 2 - ⟪r₁ - r₀, r₂ - r₀⟫_ℝ ^ 2 := rfl

/-- Euclidean area `1/2 * √(‖r₁ - r₀‖² ‖r₂ - r₀‖² - ⟪r₁ - r₀, r₂ - r₀⟫²)` of a 3D triangle with
vertices `r₀, r₁, r₂`. Returns `0` when the vertices are collinear. -/
noncomputable def triangleArea3D (r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2⁻¹ * Real.sqrt (triangleGramDet3D r₀ r₁ r₂)

theorem triangleArea3D_def (r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    triangleArea3D r₀ r₁ r₂ = 2⁻¹ * Real.sqrt (triangleGramDet3D r₀ r₁ r₂) := rfl

@[simp, grind =] theorem triangleArea3D_apply (r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    triangleArea3D r₀ r₁ r₂ = 2⁻¹ * Real.sqrt (triangleGramDet3D r₀ r₁ r₂) := rfl

/-- Three-dimensional Lagrange cross-product identity expressing `triangleGramDet3D r₀ r₁ r₂` as
the sum of squares of the three 2×2 minors of `r₁ - r₀` and `r₂ - r₀`. -/
theorem triangleGramDet3D_eq_sum_sq (r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    triangleGramDet3D r₀ r₁ r₂ =
      ((r₁ 1 - r₀ 1) * (r₂ 2 - r₀ 2) - (r₁ 2 - r₀ 2) * (r₂ 1 - r₀ 1)) ^ 2 +
      ((r₁ 2 - r₀ 2) * (r₂ 0 - r₀ 0) - (r₁ 0 - r₀ 0) * (r₂ 2 - r₀ 2)) ^ 2 +
      ((r₁ 0 - r₀ 0) * (r₂ 1 - r₀ 1) - (r₁ 1 - r₀ 1) * (r₂ 0 - r₀ 0)) ^ 2 := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hi : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  rw [triangleGramDet3D_def, hn, hn, hi]; simp only [PiLp.sub_apply]; ring

/-- Nonnegativity of the 3D triangle Gram determinant for all triples of points in `ℝ³`. -/
theorem triangleGramDet3D_nonneg (r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ triangleGramDet3D r₀ r₁ r₂ := by
  rw [triangleGramDet3D_eq_sum_sq]; positivity

/-- Four times the squared 3D triangle area recovers `triangleGramDet3D`. -/
theorem four_mul_triangleArea3D_sq (r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    4 * triangleArea3D r₀ r₁ r₂ ^ 2 = triangleGramDet3D r₀ r₁ r₂ := by
  rw [triangleArea3D_def, mul_pow, Real.sq_sqrt (triangleGramDet3D_nonneg r₀ r₁ r₂)]; ring

private lemma eq_zero_of_smul_add_smul_eq_zero_of_gramDet_pos
    {r₀ r₁ r₂ : EuclideanSpace ℝ (Fin 3)} (hdet : 0 < triangleGramDet3D r₀ r₁ r₂)
    {a b : ℝ} (hab : a • (r₁ - r₀) + b • (r₂ - r₀) = 0) : a = 0 ∧ b = 0 := by
  let u := r₁ - r₀; let v := r₂ - r₀
  have hu0 : ⟪a • u + b • v, u⟫_ℝ = 0 := by rw [hab, inner_zero_left]
  have hv0 : ⟪a • u + b • v, v⟫_ℝ = 0 := by rw [hab, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm u v] at hu0
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hv0
  have hd : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := hdet
  have ha : a * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) = 0 := by
    linear_combination ‖v‖ ^ 2 * hu0 - ⟪u, v⟫_ℝ * hv0
  have hb : b * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) = 0 := by
    linear_combination ‖u‖ ^ 2 * hv0 - ⟪u, v⟫_ℝ * hu0
  exact ⟨(mul_eq_zero.mp ha).resolve_right hd.ne', (mul_eq_zero.mp hb).resolve_right hd.ne'⟩

end TriangleGeometry

/-- An oriented closed 3D triangular surface mesh with `N_L` vertices, `N` oriented edges, and
`N_S` oriented triangular cells, built on a genuine closed orientable combinatorial surface
triangulation `complex : AbstractSimplicialComplex (Fin N_L)` embedded in `EuclideanSpace ℝ (Fin 3)`
with strictly positive triangle areas and RWG edge/cell orientation conventions. -/
structure OrientedSurfaceMesh (N_L N N_S : ℕ) where
  /-- Underlying abstract simplicial complex on `Fin N_L`. -/
  complex : AbstractSimplicialComplex (Fin N_L)
  /-- `complex` is a closed combinatorial surface triangulation. -/
  isClosedSurface_complex : by exact complex.IsClosedSurfaceTriangulation
  /-- `complex` is combinatorially orientable in dimension `2`. -/
  isOrientable_complex : by exact complex.IsCombinatoriallyOrientable
  /-- Positive endpoint vertex $v_m^+$ of oriented edge `m : Fin N`. -/
  edgePlusVertex : Fin N → Fin N_L
  /-- Negative endpoint vertex $v_m^-$ of oriented edge `m : Fin N`. -/
  edgeMinusVertex : Fin N → Fin N_L
  /-- Distinctness $v_m^+ \ne v_m^-$ of endpoints of every edge `m`. -/
  edgeVertex_ne : by exact ∀ m : Fin N, edgePlusVertex m ≠ edgeMinusVertex m
  /-- Every indexed edge `{v_m^+, v_m^-}` is a `1`-simplex of `complex`. -/
  edge_mem : by
    exact ∀ m : Fin N, ({edgePlusVertex m, edgeMinusVertex m} : Finset (Fin N_L)) ∈ complex
  /-- Distinct edge indices determine distinct `1`-simplices of `complex`. -/
  edgeSimplex_injective : by
    exact Function.Injective fun m : Fin N ↦
      ({edgePlusVertex m, edgeMinusVertex m} : Finset (Fin N_L))
  /-- Every `1`-simplex of `complex` is indexed by some `m : Fin N`. -/
  edgeSimplex_surjective : by
    exact ∀ e ∈ complex, e.card = 2 →
      ∃ m : Fin N, ({edgePlusVertex m, edgeMinusVertex m} : Finset (Fin N_L)) = e
  /-- Cyclically ordered vertices `(u₀, u₁, u₂)` of triangular cell `p : Fin N_S`. -/
  cellVertex : Fin N_S → Fin 3 → Fin N_L
  /-- The three vertices of each cell `p : Fin N_S` are pairwise distinct. -/
  cellVertex_injective : by exact ∀ p : Fin N_S, Function.Injective (cellVertex p)
  /-- Every indexed cell is a `2`-simplex of `complex`. -/
  cell_mem : by
    exact ∀ p : Fin N_S,
      ({cellVertex p 0, cellVertex p 1, cellVertex p 2} : Finset (Fin N_L)) ∈ complex
  /-- Distinct cell indices determine distinct `2`-simplices of `complex`. -/
  cellSimplex_injective : by
    exact Function.Injective fun p : Fin N_S ↦
      ({cellVertex p 0, cellVertex p 1, cellVertex p 2} : Finset (Fin N_L))
  /-- Every `2`-simplex of `complex` is indexed by some `p : Fin N_S`. -/
  cellSimplex_surjective : by
    exact ∀ t ∈ complex, t.card = 3 → ∃ p : Fin N_S,
      ({cellVertex p 0, cellVertex p 1, cellVertex p 2} : Finset (Fin N_L)) = t
  /-- Positive adjacent triangle $c_m^+$ of oriented edge `m : Fin N`. -/
  edgePlusCell : Fin N → Fin N_S
  /-- Negative adjacent triangle $c_m^-$ of oriented edge `m : Fin N`. -/
  edgeMinusCell : Fin N → Fin N_S
  /-- Distinctness $c_m^+ \ne c_m^-$ of the two cells sharing interior edge `m`. -/
  edgeCell_ne : by exact ∀ m : Fin N, edgePlusCell m ≠ edgeMinusCell m
  /-- Vertex of $c_m^+$ opposite to edge `m` ($\mathbf{r}_m^+$ in the RWG convention). -/
  oppPlusVertex : Fin N → Fin N_L
  /-- Vertex of $c_m^-$ opposite to edge `m` ($\mathbf{r}_m^-$ in the RWG convention). -/
  oppMinusVertex : Fin N → Fin N_L
  /-- Coherent positive-cell boundary compatibility: in $c_m^+$, the cyclic boundary traverses
  `v_m^- → v_m^+` with opposite vertex `oppPlusVertex m`. -/
  plusCell_compat : by
    exact ∀ m : Fin N, ∃ i : Fin 3,
      cellVertex (edgePlusCell m) i = edgeMinusVertex m ∧
      cellVertex (edgePlusCell m) (i + 1) = edgePlusVertex m ∧
      cellVertex (edgePlusCell m) (i + 2) = oppPlusVertex m
  /-- Coherent negative-cell boundary compatibility: in $c_m^-$, the cyclic boundary traverses
  `v_m^+ → v_m^-` with opposite vertex `oppMinusVertex m`. -/
  minusCell_compat : by
    exact ∀ m : Fin N, ∃ i : Fin 3,
      cellVertex (edgeMinusCell m) i = edgePlusVertex m ∧
      cellVertex (edgeMinusCell m) (i + 1) = edgeMinusVertex m ∧
      cellVertex (edgeMinusCell m) (i + 2) = oppMinusVertex m
  /-- Three-dimensional Euclidean coordinates of each mesh vertex `v : Fin N_L`. -/
  vertexPos : Fin N_L → EuclideanSpace ℝ (Fin 3)
  /-- Non-degeneracy of every 3D mesh triangle: strictly positive Gram determinant on each cell. -/
  gramDet_pos : by
    exact ∀ p : Fin N_S, 0 < triangleGramDet3D (vertexPos (cellVertex p 0))
      (vertexPos (cellVertex p 1)) (vertexPos (cellVertex p 2))

namespace OrientedSurfaceMesh

section MeshAPI

variable {N_L N N_S : ℕ} (M : OrientedSurfaceMesh N_L N N_S)

/-- The `1`-skeleton graph `SimpleGraph (Fin N_L)` of `M.complex`. -/
abbrev oneSkeleton : SimpleGraph (Fin N_L) := M.complex.oneSkeleton

/-- Dual cell adjacency graph `SimpleGraph (Fin N_S)` in which two distinct cells are adjacent iff
they are the two cells `c_m^+` and `c_m^-` sharing some mesh edge `m : Fin N`. -/
def dualGraph : SimpleGraph (Fin N_S) where
  Adj p q := ∃ m : Fin N, ({M.edgePlusCell m, M.edgeMinusCell m} : Finset (Fin N_S)) = {p, q}
  symm := ⟨fun _ _ ⟨m, hm⟩ ↦ ⟨m, hm.trans (Finset.pair_comm _ _)⟩⟩
  loopless := ⟨fun p ⟨m, hm⟩ ↦ by
    have hc := congrArg Finset.card hm
    rw [Finset.card_pair (M.edgeCell_ne m), Finset.pair_eq_singleton, Finset.card_singleton] at hc
    omega⟩

/-- Canonical decidability of cell adjacency in `M.dualGraph`. -/
instance decidableAdj_dualGraph : DecidableRel M.dualGraph.Adj := fun p q ↦
  inferInstanceAs (Decidable (∃ m : Fin N,
    ({M.edgePlusCell m, M.edgeMinusCell m} : Finset (Fin N_S)) = {p, q}))

theorem dualGraph_adj_iff {p q : Fin N_S} :
    M.dualGraph.Adj p q ↔
      ∃ m : Fin N, ({M.edgePlusCell m, M.edgeMinusCell m} : Finset (Fin N_S)) = {p, q} := Iff.rfl

/-- Underlying `1`-simplex `{v_m^+, v_m^-}` of edge `m : Fin N`. -/
def edgeSimplex (m : Fin N) : Finset (Fin N_L) := {M.edgePlusVertex m, M.edgeMinusVertex m}

theorem edgeSimplex_def (m : Fin N) :
    M.edgeSimplex m = {M.edgePlusVertex m, M.edgeMinusVertex m} := rfl

@[simp, grind =] theorem edgeSimplex_apply (m : Fin N) :
    M.edgeSimplex m = {M.edgePlusVertex m, M.edgeMinusVertex m} := rfl

/-- Canonical decidability of vertex adjacency in `M.oneSkeleton`, decided by whether some edge
`m : Fin N` has `{v_m^+, v_m^-} = {u, v}`. -/
instance decidableAdj_oneSkeleton : DecidableRel M.oneSkeleton.Adj := fun u v ↦
  decidable_of_iff (∃ m : Fin N, M.edgeSimplex m = {u, v}) (by
    refine ⟨fun ⟨m, hm⟩ ↦
      AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨fun h ↦ ?_, hm ▸ M.edge_mem m⟩,
      fun hadj ↦ ?_⟩
    · subst h; have hc := congrArg Finset.card hm
      rw [edgeSimplex_def, Finset.card_pair (M.edgeVertex_ne m), Finset.pair_eq_singleton,
        Finset.card_singleton] at hc; omega
    · obtain ⟨huv, hmem⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hadj
      exact M.edgeSimplex_surjective {u, v} hmem (Finset.card_pair huv))

/-- Underlying `2`-simplex `{u₀, u₁, u₂}` of triangular cell `p : Fin N_S`. -/
def cellSimplex (p : Fin N_S) : Finset (Fin N_L) :=
  {M.cellVertex p 0, M.cellVertex p 1, M.cellVertex p 2}

theorem cellSimplex_def (p : Fin N_S) :
    M.cellSimplex p = {M.cellVertex p 0, M.cellVertex p 1, M.cellVertex p 2} := rfl

@[simp, grind =] theorem cellSimplex_apply (p : Fin N_S) :
    M.cellSimplex p = {M.cellVertex p 0, M.cellVertex p 1, M.cellVertex p 2} := rfl

private lemma card_cellSimplex (p : Fin N_S) : (M.cellSimplex p).card = 3 := by
  have hi := M.cellVertex_injective p
  have h01 : M.cellVertex p 0 ≠ M.cellVertex p 1 := hi.ne (by decide)
  have h02 : M.cellVertex p 0 ≠ M.cellVertex p 2 := hi.ne (by decide)
  have h12 : M.cellVertex p 1 ≠ M.cellVertex p 2 := hi.ne (by decide)
  rw [cellSimplex_def, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

/-- Canonical bijection between edge indices `Fin N` and `1`-cells of `M.complex`. -/
noncomputable def edgeEquiv : Fin N ≃ M.complex.RealizationCell 1 :=
  Equiv.ofBijective
    (fun m ↦ ⟨⟨M.edgeSimplex m, by exact M.edge_mem m⟩, by
      exact Finset.card_pair (M.edgeVertex_ne m)⟩)
    (by
      refine ⟨fun _ _ h ↦ M.edgeSimplex_injective (congrArg (fun c ↦ c.1.1) h), fun c ↦ ?_⟩
      obtain ⟨m, hm⟩ := M.edgeSimplex_surjective c.1.1 c.1.2 c.2
      exact ⟨m, AbstractSimplicialComplex.RealizationCell.ext hm⟩)

@[simp, grind =]
theorem edgeEquiv_val (m : Fin N) : (M.edgeEquiv m).1.1 = M.edgeSimplex m := rfl

/-- Canonical bijection between cell indices `Fin N_S` and `2`-cells of `M.complex`. -/
noncomputable def cellEquiv : Fin N_S ≃ M.complex.RealizationCell 2 :=
  Equiv.ofBijective
    (fun p ↦ ⟨⟨M.cellSimplex p, by exact M.cell_mem p⟩, by exact card_cellSimplex M p⟩)
    (by
      refine ⟨fun _ _ h ↦ M.cellSimplex_injective (congrArg (fun c ↦ c.1.1) h), fun c ↦ ?_⟩
      obtain ⟨p, hp⟩ := M.cellSimplex_surjective c.1.1 c.1.2 c.2
      exact ⟨p, AbstractSimplicialComplex.RealizationCell.ext hp⟩)

@[simp, grind =]
theorem cellEquiv_val (p : Fin N_S) : (M.cellEquiv p).1.1 = M.cellSimplex p := rfl

/-- Euclidean area $A_p > 0$ of triangular cell `p : Fin N_S`, computed from its 3D vertex
positions via `triangleArea3D`. -/
noncomputable def cellArea (p : Fin N_S) : ℝ :=
  triangleArea3D (M.vertexPos (M.cellVertex p 0))
    (M.vertexPos (M.cellVertex p 1)) (M.vertexPos (M.cellVertex p 2))

theorem cellArea_def (p : Fin N_S) :
    M.cellArea p = triangleArea3D (M.vertexPos (M.cellVertex p 0))
      (M.vertexPos (M.cellVertex p 1)) (M.vertexPos (M.cellVertex p 2)) := rfl

@[simp, grind =]
theorem cellArea_apply (p : Fin N_S) :
    M.cellArea p = 2⁻¹ * Real.sqrt
      (triangleGramDet3D (M.vertexPos (M.cellVertex p 0))
        (M.vertexPos (M.cellVertex p 1)) (M.vertexPos (M.cellVertex p 2))) := rfl

/-- Every triangular cell of an `OrientedSurfaceMesh` has strictly positive Euclidean area. -/
theorem cellArea_pos (p : Fin N_S) : 0 < M.cellArea p :=
  cellArea_apply M p ▸ mul_pos (by norm_num) (Real.sqrt_pos.mpr (M.gramDet_pos p))

include M in
/-- Every closed surface triangulation has at least `4` vertices (`4 ≤ N_L`). -/
theorem four_le_vertices : 4 ≤ N_L := by simpa using M.isClosedSurface_complex.four_le_natCard

/-- Face count `f₀(M.complex) = N_L`. -/
theorem faceCount_zero_eq : M.complex.faceCount 0 = N_L := by
  rw [M.complex.faceCount_zero_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Face count `f₁(M.complex) = N`. -/
theorem faceCount_one_eq : M.complex.faceCount 1 = N := by
  rw [← M.complex.natCard_realizationCell_eq_faceCount,
    Nat.card_congr M.edgeEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Face count `f₂(M.complex) = N_S`. -/
theorem faceCount_two_eq : M.complex.faceCount 2 = N_S := by
  rw [← M.complex.natCard_realizationCell_eq_faceCount,
    Nat.card_congr M.cellEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

include M in
/-- Closed-surface edge-triangle handshaking identity `2 * N = 3 * N_S`. -/
theorem two_mul_edges_eq_three_mul_cells : 2 * N = 3 * N_S := by
  have h := M.isClosedSurface_complex.two_mul_faceCount_one_eq_three_mul_faceCount_two
  rwa [M.faceCount_one_eq, M.faceCount_two_eq] at h

include M in
/-- Every closed surface mesh has at least `4` triangular cells (`4 ≤ N_S`). -/
theorem four_le_cells : 4 ≤ N_S := by
  have h4 := M.four_le_vertices; have hle2 := M.isClosedSurface_complex.eulerChar_le_two
  have hf2 := M.isClosedSurface_complex.faceCount_two_eq
  rw [M.faceCount_zero_eq, M.faceCount_two_eq] at hf2; omega

include M in
/-- Every closed surface mesh has at least `6` edges (`6 ≤ N`). -/
theorem six_le_edges : 6 ≤ N := by
  have := M.two_mul_edges_eq_three_mul_cells; have := M.four_le_cells; omega

/-- Combinatorial Euler characteristic formula `χ(M.complex) = N_L - N + N_S`. -/
theorem eulerChar_eq : M.complex.eulerChar = (N_L : ℤ) - (N : ℤ) + (N_S : ℤ) := by
  rw [M.isClosedSurface_complex.isSurfaceTriangulation.eulerChar_eq,
    M.faceCount_zero_eq, M.faceCount_one_eq, M.faceCount_two_eq]

include M in
/-- Every closed surface mesh has `N_S ≤ N` (`3 * N_S = 2 * N`). -/
theorem cells_le_edges : N_S ≤ N := by
  have := M.two_mul_edges_eq_three_mul_cells; omega

include M in
/-- Every closed surface mesh has `N_L ≤ N` (`χ ≤ 2` and `3 * N_S = 2 * N ≥ 12`). -/
theorem vertices_le_edges : N_L ≤ N := by
  have h1 := M.two_mul_edges_eq_three_mul_cells; have h2 := M.six_le_edges
  have h3 := M.isClosedSurface_complex.eulerChar_le_two; rw [M.eulerChar_eq] at h3; omega

end MeshAPI
end OrientedSurfaceMesh

/-! ### 2. RWG, patch, and pyramid basis functions, exact $L^2$ Gram matrices, and EFIE -/

section BasisAndGram

variable {N_L N N_S : ℕ}

/-- Outgoing 3D time-harmonic Helmholtz Green kernel
`exp(i k ‖r - r'‖) / (4 π ‖r - r'‖)`. At the diagonal singularity `r = r'`, division by zero
returns `0` (`helmholtzGreenKernel_self`). -/
noncomputable def helmholtzGreenKernel (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ)) /
    (4 * (Real.pi : ℂ) * (‖r - r'‖ : ℂ))

theorem helmholtzGreenKernel_def (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreenKernel k r r' =
      Complex.exp (Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖r - r'‖ : ℂ)) := rfl

@[simp, grind =] theorem helmholtzGreenKernel_self (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreenKernel k r r = 0 := by simp [helmholtzGreenKernel_def]

/-- Reciprocity symmetry $G_k(\mathbf{r}, \mathbf{r}') = G_k(\mathbf{r}', \mathbf{r})$ of the 3D
Helmholtz Green kernel. -/
theorem helmholtzGreenKernel_symm (k : ℝ) (r r' : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreenKernel k r r' = helmholtzGreenKernel k r' r := by
  simp only [helmholtzGreenKernel_def, norm_sub_rev]

/-- Total discretized EFIE impedance matrix `T = Ts + Th` decomposing into its vector-potential
matrix `Ts` and scalar-potential (hypersingular) matrix `Th` on `N` RWG degrees of freedom. -/
def efieImpedance {N : ℕ} (Ts Th : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := Ts + Th

theorem efieImpedance_def {N : ℕ} (Ts Th : Matrix (Fin N) (Fin N) ℂ) :
    efieImpedance Ts Th = Ts + Th := rfl

@[simp, grind =] theorem efieImpedance_apply {N : ℕ} (Ts Th : Matrix (Fin N) (Fin N) ℂ)
    (m n : Fin N) : efieImpedance Ts Th m n = Ts m n + Th m n := rfl

/-- Action `(Ts + Th) *ᵥ j` of the discretized EFIE impedance matrix on a current vector `j`. -/
@[simp] theorem efieImpedance_mulVec {N : ℕ} (Ts Th : Matrix (Fin N) (Fin N) ℂ) (j : Fin N → ℂ) :
    efieImpedance Ts Th *ᵥ j = Ts *ᵥ j + Th *ᵥ j := Matrix.add_mulVec Ts Th j

/-- Discretized RWG scalar-potential matrix `T_h = Σ * R * Σᵀ` factored through the Star
transformation matrix `Smat : Matrix (Fin N) (Fin N_S) ℝ` and the patch-discretized single-layer
matrix `R : Matrix (Fin N_S) (Fin N_S) ℂ`. -/
noncomputable def efieScalarPotential (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (R : Matrix (Fin N_S) (Fin N_S) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Smat.map Complex.ofReal * R * (Smat.map Complex.ofReal)ᵀ

theorem efieScalarPotential_def (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (R : Matrix (Fin N_S) (Fin N_S) ℂ) :
    efieScalarPotential Smat R = Smat.map Complex.ofReal * R * (Smat.map Complex.ofReal)ᵀ := rfl

@[simp, grind =] theorem efieScalarPotential_zero (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    efieScalarPotential Smat 0 = 0 := by
  rw [efieScalarPotential_def, Matrix.mul_zero, Matrix.zero_mul]

/-- Rao–Wilton–Glisson (RWG) divergence-conforming vector basis function $\mathbf{f}_n$ evaluated
on cell `c : Fin N_S` at `r ∈ ℝ³`:
`+(r - r_n^+) / (2 A_n^+)` on `c_n^+`, `-(r - r_n^-) / (2 A_n^-)` on `c_n^-`, and `0` on all other
cells. -/
noncomputable def rwgBasis (M : OrientedSurfaceMesh N_L N N_S) (n : Fin N) (c : Fin N_S)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if c = M.edgePlusCell n then
    (2 * M.cellArea (M.edgePlusCell n))⁻¹ • (r - M.vertexPos (M.oppPlusVertex n))
  else if c = M.edgeMinusCell n then
    -((2 * M.cellArea (M.edgeMinusCell n))⁻¹ • (r - M.vertexPos (M.oppMinusVertex n)))
  else 0

theorem rwgBasis_def (M : OrientedSurfaceMesh N_L N N_S) (n : Fin N) (c : Fin N_S)
    (r : EuclideanSpace ℝ (Fin 3)) :
    rwgBasis M n c r =
      if c = M.edgePlusCell n then
        (2 * M.cellArea (M.edgePlusCell n))⁻¹ • (r - M.vertexPos (M.oppPlusVertex n))
      else if c = M.edgeMinusCell n then
        -((2 * M.cellArea (M.edgeMinusCell n))⁻¹ • (r - M.vertexPos (M.oppMinusVertex n)))
      else 0 := rfl

@[simp, grind =]
theorem rwgBasis_edgePlusCell (M : OrientedSurfaceMesh N_L N N_S) (n : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) :
    rwgBasis M n (M.edgePlusCell n) r =
      (2 * M.cellArea (M.edgePlusCell n))⁻¹ • (r - M.vertexPos (M.oppPlusVertex n)) := by
  simp [rwgBasis_def]

@[simp, grind =]
theorem rwgBasis_edgeMinusCell (M : OrientedSurfaceMesh N_L N N_S) (n : Fin N)
    (r : EuclideanSpace ℝ (Fin 3)) :
    rwgBasis M n (M.edgeMinusCell n) r =
      -((2 * M.cellArea (M.edgeMinusCell n))⁻¹ • (r - M.vertexPos (M.oppMinusVertex n))) := by
  rw [rwgBasis_def, ite_eq_right (M.edgeCell_ne n).symm, ite_eq_left rfl]

@[simp, grind =]
theorem rwgBasis_of_ne (M : OrientedSurfaceMesh N_L N N_S) (n : Fin N) {c : Fin N_S}
    (hplus : c ≠ M.edgePlusCell n) (hminus : c ≠ M.edgeMinusCell n)
    (r : EuclideanSpace ℝ (Fin 3)) : rwgBasis M n c r = 0 := by
  rw [rwgBasis_def, ite_eq_right hplus, ite_eq_right hminus]

/-- Piecewise-constant scalar patch basis function $p_m$ evaluated on cell `c : Fin N_S`, equal to
`A_m⁻¹` on cell `m` and `0` elsewhere. -/
noncomputable def patchBasis (M : OrientedSurfaceMesh N_L N N_S) (m c : Fin N_S) :
    EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ if c = m then (M.cellArea m)⁻¹ else 0

theorem patchBasis_def (M : OrientedSurfaceMesh N_L N N_S) (m c : Fin N_S)
    (r : EuclideanSpace ℝ (Fin 3)) :
    patchBasis M m c r = if c = m then (M.cellArea m)⁻¹ else 0 := rfl

@[simp, grind =] theorem patchBasis_apply (M : OrientedSurfaceMesh N_L N N_S) (m c : Fin N_S)
    (r : EuclideanSpace ℝ (Fin 3)) :
    patchBasis M m c r = if c = m then (M.cellArea m)⁻¹ else 0 := rfl

/-- Affine barycentric coordinate $\lambda_{c, i}(\mathbf{r})$ (`i : Fin 3`) on the affine plane of
cell `c : Fin N_S`, defined for all `r ∈ ℝ³` via orthogonal Gram projection onto cell `c`. -/
noncomputable def barycentricCoord (M : OrientedSurfaceMesh N_L N N_S) (c : Fin N_S)
    (i : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let r₀ := M.vertexPos (M.cellVertex c 0)
  let u := M.vertexPos (M.cellVertex c 1) - r₀; let v := M.vertexPos (M.cellVertex c 2) - r₀
  let w := r - r₀
  let Δ := triangleGramDet3D r₀ (M.vertexPos (M.cellVertex c 1)) (M.vertexPos (M.cellVertex c 2))
  let lam1 := (‖v‖ ^ 2 * ⟪w, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ) / Δ
  let lam2 := (‖u‖ ^ 2 * ⟪w, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪w, u⟫_ℝ) / Δ
  if i = 0 then 1 - lam1 - lam2 else if i = 1 then lam1 else lam2

theorem barycentricCoord_def (M : OrientedSurfaceMesh N_L N N_S) (c : Fin N_S)
    (i : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) :
    barycentricCoord M c i r =
      let r₀ := M.vertexPos (M.cellVertex c 0)
      let u := M.vertexPos (M.cellVertex c 1) - r₀; let v := M.vertexPos (M.cellVertex c 2) - r₀
      let w := r - r₀
      let Δ := triangleGramDet3D r₀
        (M.vertexPos (M.cellVertex c 1)) (M.vertexPos (M.cellVertex c 2))
      let lam1 := (‖v‖ ^ 2 * ⟪w, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪w, v⟫_ℝ) / Δ
      let lam2 := (‖u‖ ^ 2 * ⟪w, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪w, u⟫_ℝ) / Δ
      if i = 0 then 1 - lam1 - lam2 else if i = 1 then lam1 else lam2 := rfl

/-- Kronecker-delta property of `barycentricCoord` at the three vertices of cell `c`. -/
@[simp, grind =]
theorem barycentricCoord_vertexPos (M : OrientedSurfaceMesh N_L N N_S) (c : Fin N_S)
    (i j : Fin 3) :
    barycentricCoord M c i (M.vertexPos (M.cellVertex c j)) = if i = j then 1 else 0 := by
  let r₀ := M.vertexPos (M.cellVertex c 0)
  let u := M.vertexPos (M.cellVertex c 1) - r₀; let v := M.vertexPos (M.cellVertex c 2) - r₀
  let Δ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2; have hΔ : Δ ≠ 0 := (M.gramDet_pos c).ne'
  have hcomm : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm u v
  have h1 : ‖v‖ ^ 2 * ‖u‖ ^ 2 - ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ = Δ := by dsimp [Δ]; ring
  have h2 : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ = Δ := by dsimp [Δ]; ring
  have hz1 : ‖u‖ ^ 2 * ⟪u, v⟫_ℝ - ⟪u, v⟫_ℝ * ‖u‖ ^ 2 = 0 := by ring
  have hz2 : ‖v‖ ^ 2 * ⟪u, v⟫_ℝ - ⟪u, v⟫_ℝ * ‖v‖ ^ 2 = 0 := by ring
  fin_cases i <;> fin_cases j <;> simp only [barycentricCoord_def,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · change 1 - (‖v‖ ^ 2 * ⟪r₀ - r₀, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪r₀ - r₀, v⟫_ℝ) / Δ -
        (‖u‖ ^ 2 * ⟪r₀ - r₀, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪r₀ - r₀, u⟫_ℝ) / Δ = 1; simp [sub_self]
  · change 1 - (‖v‖ ^ 2 * ⟪u, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ) / Δ -
        (‖u‖ ^ 2 * ⟪u, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, u⟫_ℝ) / Δ = 0
    rw [real_inner_self_eq_norm_sq, h1, hz1, div_self hΔ, zero_div]; ring
  · change 1 - (‖v‖ ^ 2 * ⟪v, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪v, v⟫_ℝ) / Δ -
        (‖u‖ ^ 2 * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪v, u⟫_ℝ) / Δ = 0
    rw [real_inner_self_eq_norm_sq, hcomm, hz2, h2, zero_div, div_self hΔ]; ring
  · change (‖v‖ ^ 2 * ⟪r₀ - r₀, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪r₀ - r₀, v⟫_ℝ) / Δ = 0; simp [sub_self]
  · change (‖v‖ ^ 2 * ⟪u, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ) / Δ = 1
    rw [real_inner_self_eq_norm_sq, h1, div_self hΔ]
  · change (‖v‖ ^ 2 * ⟪v, u⟫_ℝ - ⟪u, v⟫_ℝ * ⟪v, v⟫_ℝ) / Δ = 0
    rw [real_inner_self_eq_norm_sq, hcomm, hz2, zero_div]
  · change (‖u‖ ^ 2 * ⟪r₀ - r₀, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪r₀ - r₀, u⟫_ℝ) / Δ = 0; simp [sub_self]
  · change (‖u‖ ^ 2 * ⟪u, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, u⟫_ℝ) / Δ = 0
    rw [real_inner_self_eq_norm_sq, hz1, zero_div]
  · change (‖u‖ ^ 2 * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪v, u⟫_ℝ) / Δ = 1
    rw [real_inner_self_eq_norm_sq, hcomm, h2, div_self hΔ]

/-- Partition-of-unity identity `∑ i : Fin 3, barycentricCoord M c i r = 1` on every cell `c`. -/
@[simp]
theorem sum_barycentricCoord (M : OrientedSurfaceMesh N_L N N_S) (c : Fin N_S)
    (r : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, barycentricCoord M c i r = 1 := by
  rw [Fin.sum_univ_three]
  simp only [barycentricCoord_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

/-- Piecewise-affine scalar pyramid (hat) basis function $\lambda_m$ associated with vertex
`m : Fin N_L`, taking value `1` at `vertexPos m`, `0` at all other cell vertices, and varying
affinely in barycentric coordinates on each incident cell `c`. -/
noncomputable def pyramidBasis (M : OrientedSurfaceMesh N_L N N_S) (m : Fin N_L) (c : Fin N_S)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, if M.cellVertex c i = m then barycentricCoord M c i r else 0

theorem pyramidBasis_def (M : OrientedSurfaceMesh N_L N N_S) (m : Fin N_L) (c : Fin N_S)
    (r : EuclideanSpace ℝ (Fin 3)) :
    pyramidBasis M m c r =
      ∑ i : Fin 3, if M.cellVertex c i = m then barycentricCoord M c i r else 0 := rfl

@[grind =]
theorem pyramidBasis_apply (M : OrientedSurfaceMesh N_L N N_S) (m : Fin N_L) (c : Fin N_S)
    (r : EuclideanSpace ℝ (Fin 3)) :
    pyramidBasis M m c r =
      ∑ i : Fin 3, if M.cellVertex c i = m then barycentricCoord M c i r else 0 := rfl

/-- Nodal Kronecker property of `pyramidBasis` at each vertex `cellVertex c j` of cell `c`:
`1` when `cellVertex c j = m` and `0` when `cellVertex c j ≠ m`. -/
@[simp, grind =]
theorem pyramidBasis_vertexPos (M : OrientedSurfaceMesh N_L N N_S) (m : Fin N_L) (c : Fin N_S)
    (j : Fin 3) :
    pyramidBasis M m c (M.vertexPos (M.cellVertex c j)) =
      if M.cellVertex c j = m then 1 else 0 := by
  rw [pyramidBasis_def]; simp only [barycentricCoord_vertexPos]
  rw [Finset.sum_eq_single j] <;> [simp; (intro i _ hij; simp [hij]); simp]

/-- Assembled scalar patch $L^2(\Gamma)$ Gram matrix
$\mathbf{G}_p = \mathrm{diag}(A_0^{-1}, \dots, A_{N_S-1}^{-1})$, with entries
$\langle p_m, p_n \rangle = \int_{c_m} A_m^{-2} \, \mathrm{d}S = \delta_{mn} A_m^{-1}$. -/
noncomputable def patchGramMatrix (M : OrientedSurfaceMesh N_L N N_S) :
    Matrix (Fin N_S) (Fin N_S) ℝ :=
  Matrix.diagonal fun p ↦ (M.cellArea p)⁻¹

theorem patchGramMatrix_def (M : OrientedSurfaceMesh N_L N N_S) :
    patchGramMatrix M = Matrix.diagonal fun p ↦ (M.cellArea p)⁻¹ := rfl

@[simp, grind =] theorem patchGramMatrix_apply (M : OrientedSurfaceMesh N_L N N_S)
    (m n : Fin N_S) : patchGramMatrix M m n = if m = n then (M.cellArea m)⁻¹ else 0 := by
  simp [patchGramMatrix_def, Matrix.diagonal_apply]

/-- The assembled patch Gram matrix $\mathbf{G}_p$ is strictly positive definite. -/
theorem patchGramMatrix_posDef (M : OrientedSurfaceMesh N_L N N_S) : (patchGramMatrix M).PosDef :=
  Matrix.PosDef.diagonal fun p ↦ inv_pos.mpr (M.cellArea_pos p)

/-- Assembled scalar pyramid (piecewise-linear finite element) $L^2(\Gamma)$ mass matrix
$\mathbf{G}_\lambda \in \mathbb{R}^{N_L \times N_L}$, summing the exact local mass contribution
$\frac{A_p}{12} (1 + \delta_{ab})$ over the three vertices $a, b \in \mathrm{Fin}\, 3$ of each
triangle `p : Fin N_S`. -/
noncomputable def pyramidGramMatrix (M : OrientedSurfaceMesh N_L N N_S) :
    Matrix (Fin N_L) (Fin N_L) ℝ :=
  ∑ p : Fin N_S, (M.cellArea p / 12) •
    Matrix.of fun m n ↦ ∑ a : Fin 3, ∑ b : Fin 3,
      if M.cellVertex p a = m ∧ M.cellVertex p b = n then (if a = b then (2 : ℝ) else 1) else 0

theorem pyramidGramMatrix_def (M : OrientedSurfaceMesh N_L N N_S) :
    pyramidGramMatrix M = ∑ p : Fin N_S, (M.cellArea p / 12) •
      Matrix.of fun m n ↦ ∑ a : Fin 3, ∑ b : Fin 3,
        if M.cellVertex p a = m ∧ M.cellVertex p b = n then
          (if a = b then (2 : ℝ) else 1) else 0 := rfl

@[simp, grind =]
theorem pyramidGramMatrix_apply (M : OrientedSurfaceMesh N_L N N_S) (m n : Fin N_L) :
    pyramidGramMatrix M m n = ∑ p : Fin N_S, (M.cellArea p / 12) *
      ∑ a : Fin 3, ∑ b : Fin 3,
        if M.cellVertex p a = m ∧ M.cellVertex p b = n then
          (if a = b then (2 : ℝ) else 1) else 0 := by
  simp [pyramidGramMatrix_def, Matrix.sum_apply]

private lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

private lemma sum3_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  have h1 : (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1, Finset.sum_comm]

private lemma pyramidGramMatrix_quadForm (M : OrientedSurfaceMesh N_L N N_S) (x : Fin N_L → ℝ) :
    x ⬝ᵥ (pyramidGramMatrix M *ᵥ x) =
      ∑ p : Fin N_S, (M.cellArea p / 12) *
        ((x (M.cellVertex p 0) + x (M.cellVertex p 1) + x (M.cellVertex p 2)) ^ 2 +
          x (M.cellVertex p 0) ^ 2 + x (M.cellVertex p 1) ^ 2 + x (M.cellVertex p 2) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, pyramidGramMatrix_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [sum3_swap fun m n p ↦ ∑ a : Fin 3, ∑ b : Fin 3, x m * (M.cellArea p / 12 *
    (if M.cellVertex p a = m ∧ M.cellVertex p b = n then
      if a = b then (2 : ℝ) else 1 else 0) * x n)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum4_swap fun m n a b ↦ x m * (M.cellArea p / 12 *
    (if M.cellVertex p a = m ∧ M.cellVertex p b = n then
      if a = b then (2 : ℝ) else 1 else 0) * x n)]
  have heval : ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin N_L, ∑ n : Fin N_L,
        x m * (M.cellArea p / 12 *
          (if M.cellVertex p a = m ∧ M.cellVertex p b = n then
              if a = b then (2 : ℝ) else 1 else 0) * x n) =
      (M.cellArea p / 12) * ∑ a : Fin 3, ∑ b : Fin 3,
        (if a = b then (2 : ℝ) else 1) * x (M.cellVertex p a) * x (M.cellVertex p b) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (M.cellVertex p a)]
    · rw [Finset.sum_eq_single (M.cellVertex p b)]
      · simp only [and_self, ↓reduceIte]; ring
      · intro n _ hnb; simp [hnb.symm]
      · simp
    · intro m _ hma; exact Finset.sum_eq_zero fun n _ ↦ by simp [hma.symm]
    · simp
  rw [heval]; refine congrArg ((M.cellArea p / 12) * ·) ?_
  simp only [Fin.sum_univ_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, h01, h02, h10, h12, h20, h21]; ring

/-- The assembled pyramid $L^2(\Gamma)$ Gram matrix $\mathbf{G}_\lambda$ is strictly positive
definite on every closed surface triangulation. -/
theorem pyramidGramMatrix_posDef (M : OrientedSurfaceMesh N_L N N_S) :
    (pyramidGramMatrix M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · refine Matrix.IsHermitian.ext fun m n ↦ ?_
    simp only [star_trivial, pyramidGramMatrix_apply]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg ((M.cellArea p / 12) * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab; simp [and_comm]
    · simp [hab, Ne.symm hab, and_comm]
  · simp only [star_trivial, pyramidGramMatrix_quadForm]
    obtain ⟨v, hv⟩ : ∃ v : Fin N_L, x v ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨t, htK, hvt, htcard⟩ :=
      M.isClosedSurface_complex.isSurfaceTriangulation.isPure_two.exists_coface
        (M.complex.singleton_mem v)
    obtain ⟨p, hp⟩ := M.cellSimplex_surjective t htK htcard
    have hvp : v ∈ ({M.cellVertex p 0, M.cellVertex p 1, M.cellVertex p 2} : Finset (Fin N_L)) :=
      hp ▸ hvt (Finset.mem_singleton_self v)
    refine Finset.sum_pos' (fun q _ ↦ by have := M.cellArea_pos q; positivity)
      ⟨p, Finset.mem_univ p, ?_⟩
    have hp_pos : 0 < M.cellArea p / 12 := div_pos (M.cellArea_pos p) (by norm_num)
    have hv2 : 0 < x v ^ 2 := sq_pos_of_ne_zero hv
    have hs0 := sq_nonneg (x (M.cellVertex p 0) + x (M.cellVertex p 1) + x (M.cellVertex p 2))
    have hs1 := sq_nonneg (x (M.cellVertex p 0))
    have hs2 := sq_nonneg (x (M.cellVertex p 1))
    have hs3 := sq_nonneg (x (M.cellVertex p 2))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
    rcases hvp with rfl | rfl | rfl <;> exact mul_pos hp_pos (by linarith)

/-- Midpoint of side opposite to local vertex `k : Fin 3` on cell `p : Fin N_S`, used in the
degree-2-exact 3-edge-midpoint surface quadrature rule on triangle `p`. -/
noncomputable def cellEdgeMidpoint (M : OrientedSurfaceMesh N_L N N_S) (p : Fin N_S)
    (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ)⁻¹ • (M.vertexPos (M.cellVertex p (k + 1)) + M.vertexPos (M.cellVertex p (k + 2)))

theorem cellEdgeMidpoint_def (M : OrientedSurfaceMesh N_L N N_S) (p : Fin N_S) (k : Fin 3) :
    cellEdgeMidpoint M p k =
      (2 : ℝ)⁻¹ • (M.vertexPos (M.cellVertex p (k + 1)) +
        M.vertexPos (M.cellVertex p (k + 2))) := rfl

/-- Exact assembled Rao–Wilton–Glisson $L^2(\Gamma)$ Gram matrix
$\mathbf{G} \in \mathbb{R}^{N \times N}$ with entries $\langle \mathbf{f}_m, \mathbf{f}_n \rangle =
\int_\Gamma \mathbf{f}_m(\mathbf{r}) \cdot \mathbf{f}_n(\mathbf{r}) \, \mathrm{d}S(\mathbf{r})$,
evaluated via the degree-2-exact 3-edge-midpoint rule on each cell `p : Fin N_S`. -/
noncomputable def rwgGramMatrix (M : OrientedSurfaceMesh N_L N N_S) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦ ∑ p : Fin N_S, (M.cellArea p / 3) *
    ∑ k : Fin 3, ⟪rwgBasis M m p (cellEdgeMidpoint M p k),
      rwgBasis M n p (cellEdgeMidpoint M p k)⟫_ℝ

theorem rwgGramMatrix_def (M : OrientedSurfaceMesh N_L N N_S) :
    rwgGramMatrix M = Matrix.of fun m n ↦ ∑ p : Fin N_S, (M.cellArea p / 3) *
      ∑ k : Fin 3, ⟪rwgBasis M m p (cellEdgeMidpoint M p k),
        rwgBasis M n p (cellEdgeMidpoint M p k)⟫_ℝ := rfl

@[simp, grind =]
theorem rwgGramMatrix_apply (M : OrientedSurfaceMesh N_L N N_S) (m n : Fin N) :
    rwgGramMatrix M m n = ∑ p : Fin N_S, (M.cellArea p / 3) *
      ∑ k : Fin 3, ⟪rwgBasis M m p (cellEdgeMidpoint M p k),
        rwgBasis M n p (cellEdgeMidpoint M p k)⟫_ℝ := rfl

private lemma rwgBasis_affine_vertex_recover (M : OrientedSurfaceMesh N_L N N_S)
    (n : Fin N) (p : Fin N_S) (i : Fin 3) :
    rwgBasis M n p (cellEdgeMidpoint M p (i + 1)) +
      rwgBasis M n p (cellEdgeMidpoint M p (i + 2)) -
      rwgBasis M n p (cellEdgeMidpoint M p i) =
      rwgBasis M n p (M.vertexPos (M.cellVertex p i)) := by
  have hpt : cellEdgeMidpoint M p (i + 1) + cellEdgeMidpoint M p (i + 2) -
      cellEdgeMidpoint M p i = M.vertexPos (M.cellVertex p i) := by
    have h11 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    have h12 : i + 1 + 2 = i := by fin_cases i <;> decide
    have h21 : i + 2 + 1 = i := by fin_cases i <;> decide
    have h22 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
    rw [cellEdgeMidpoint_def, cellEdgeMidpoint_def, cellEdgeMidpoint_def, h11, h12, h21, h22]
    ext d; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  by_cases hp : p = M.edgePlusCell n
  · subst hp; simp only [rwgBasis_edgePlusCell]; rw [← hpt]
    ext d; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · by_cases hm : p = M.edgeMinusCell n
    · subst hm; simp only [rwgBasis_edgeMinusCell]; rw [← hpt]
      ext d
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp [rwgBasis_of_ne M n hp hm]

private lemma rwgGramMatrix_quadForm (M : OrientedSurfaceMesh N_L N N_S) (x : Fin N → ℝ) :
    x ⬝ᵥ (rwgGramMatrix M *ᵥ x) =
      ∑ p : Fin N_S, (M.cellArea p / 3) *
        ∑ k : Fin 3, ‖∑ m : Fin N, x m • rwgBasis M m p (cellEdgeMidpoint M p k)‖ ^ 2 := by
  have hlhs : x ⬝ᵥ (rwgGramMatrix M *ᵥ x) =
      ∑ p : Fin N_S, ∑ m : Fin N, ∑ n : Fin N, ∑ k : Fin 3,
        x m * (M.cellArea p / 3 *
          ⟪rwgBasis M m p (cellEdgeMidpoint M p k),
            rwgBasis M n p (cellEdgeMidpoint M p k)⟫_ℝ * x n) := by
    simp only [dotProduct, Matrix.mulVec, rwgGramMatrix_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact sum3_swap fun m n p ↦ ∑ k : Fin 3, x m * (M.cellArea p / 3 *
      ⟪rwgBasis M m p (cellEdgeMidpoint M p k),
        rwgBasis M n p (cellEdgeMidpoint M p k)⟫_ℝ * x n)
  rw [hlhs]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, sum3_swap fun m n k ↦ x m * (M.cellArea p / 3 *
    ⟪rwgBasis M m p (cellEdgeMidpoint M p k),
      rwgBasis M n p (cellEdgeMidpoint M p k)⟫_ℝ * x n)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

private lemma cell_incident_edges_subset (M : OrientedSurfaceMesh N_L N N_S) (p : Fin N_S)
    {m : Fin N} (hm : p = M.edgePlusCell m ∨ p = M.edgeMinusCell m) :
    M.edgeSimplex m ⊆ M.cellSimplex p := by
  rcases hm with rfl | rfl
  · obtain ⟨i, hi0, hi1, -⟩ := M.plusCell_compat m
    intro v hv
    simp only [OrientedSurfaceMesh.edgeSimplex_def, Finset.mem_insert,
      Finset.mem_singleton] at hv
    simp only [OrientedSurfaceMesh.cellSimplex_def, Finset.mem_insert, Finset.mem_singleton]
    rcases hv with rfl | rfl
    · rw [← hi1]; fin_cases i <;> simp
    · rw [← hi0]; fin_cases i <;> simp
  · obtain ⟨i, hi0, hi1, -⟩ := M.minusCell_compat m
    intro v hv
    simp only [OrientedSurfaceMesh.edgeSimplex_def, Finset.mem_insert,
      Finset.mem_singleton] at hv
    simp only [OrientedSurfaceMesh.cellSimplex_def, Finset.mem_insert, Finset.mem_singleton]
    rcases hv with rfl | rfl
    · rw [← hi0]; fin_cases i <;> simp
    · rw [← hi1]; fin_cases i <;> simp

private lemma oppVertex_eq_of_incident (M : OrientedSurfaceMesh N_L N N_S) (p : Fin N_S)
    (i : Fin 3) {m : Fin N}
    (hedg : M.edgeSimplex m = {M.cellVertex p i, M.cellVertex p (i + 1)}) :
    (p = M.edgePlusCell m → M.oppPlusVertex m = M.cellVertex p (i + 2)) ∧
      (p = M.edgeMinusCell m → M.oppMinusVertex m = M.cellVertex p (i + 2)) := by
  have hinj := M.cellVertex_injective p
  have hpair_idx : ∀ j : Fin 3,
      ({M.cellVertex p j, M.cellVertex p (j + 1)} : Finset (Fin N_L)) =
        {M.cellVertex p i, M.cellVertex p (i + 1)} → j = i := fun j hj ↦ by
    have hmem0 : M.cellVertex p j ∈
        ({M.cellVertex p i, M.cellVertex p (i + 1)} : Finset (Fin N_L)) :=
      hj ▸ Finset.mem_insert_self _ _
    have hmem1 : M.cellVertex p (j + 1) ∈
        ({M.cellVertex p i, M.cellVertex p (i + 1)} : Finset (Fin N_L)) :=
      hj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hmem0 hmem1
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨fun hp ↦ ?_, fun hm ↦ ?_⟩
  · subst hp
    obtain ⟨j, hj0, hj1, hj2⟩ := M.plusCell_compat m
    have heq : ({M.cellVertex (M.edgePlusCell m) j,
        M.cellVertex (M.edgePlusCell m) (j + 1)} : Finset (Fin N_L)) =
        {M.cellVertex (M.edgePlusCell m) i, M.cellVertex (M.edgePlusCell m) (i + 1)} := by
      rw [hj0, hj1, Finset.pair_comm]; exact hedg
    rw [← hj2, hpair_idx j heq]
  · subst hm
    obtain ⟨j, hj0, hj1, hj2⟩ := M.minusCell_compat m
    have heq : ({M.cellVertex (M.edgeMinusCell m) j,
        M.cellVertex (M.edgeMinusCell m) (j + 1)} : Finset (Fin N_L)) =
        {M.cellVertex (M.edgeMinusCell m) i, M.cellVertex (M.edgeMinusCell m) (i + 1)} := by
      rw [hj0, hj1]; exact hedg
    rw [← hj2, hpair_idx j heq]

/-- The assembled RWG $L^2(\Gamma)$ Gram matrix $\mathbf{G}$ is strictly positive definite on every
`OrientedSurfaceMesh`. -/
theorem rwgGramMatrix_posDef (M : OrientedSurfaceMesh N_L N N_S) :
    (rwgGramMatrix M).PosDef := by
  have hH : (rwgGramMatrix M).IsHermitian := by
    refine Matrix.IsHermitian.ext fun m n ↦ ?_
    simp only [star_trivial, rwgGramMatrix_apply]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg ((M.cellArea p / 3) * ·) ?_
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  simp only [star_trivial, rwgGramMatrix_quadForm]
  have hnonneg : ∀ p ∈ Finset.univ, 0 ≤ (M.cellArea p / 3) *
      ∑ k : Fin 3, ‖∑ m : Fin N, x m • rwgBasis M m p (cellEdgeMidpoint M p k)‖ ^ 2 := fun p _ ↦ by
    have := M.cellArea_pos p; positivity
  by_contra hnotpos
  have hall0 : ∀ p : Fin N_S, (M.cellArea p / 3) *
      ∑ k : Fin 3, ‖∑ m : Fin N, x m • rwgBasis M m p (cellEdgeMidpoint M p k)‖ ^ 2 = 0 :=
    fun p ↦ (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
      (le_antisymm (not_lt.mp hnotpos) (Finset.sum_nonneg hnonneg)) p (Finset.mem_univ p)
  apply hx
  ext m₀
  simp only [Pi.zero_apply]
  let p := M.edgePlusCell m₀
  have hmid0 : ∀ k : Fin 3, ∑ m : Fin N, x m • rwgBasis M m p (cellEdgeMidpoint M p k) = 0 := by
    intro k
    have hsum0 := (mul_eq_zero.mp (hall0 p)).resolve_left
      (div_pos (M.cellArea_pos p) (by norm_num)).ne'
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 k
      (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
  obtain ⟨i, hi0, hi1, hi2⟩ := M.plusCell_compat m₀
  have hvert0 : ∑ m : Fin N, x m • rwgBasis M m p (M.vertexPos (M.cellVertex p i)) = 0 := by
    have hrec : ∑ m : Fin N, x m • rwgBasis M m p (M.vertexPos (M.cellVertex p i)) =
        (∑ m : Fin N, x m • rwgBasis M m p (cellEdgeMidpoint M p (i + 1))) +
        (∑ m : Fin N, x m • rwgBasis M m p (cellEdgeMidpoint M p (i + 2))) -
        (∑ m : Fin N, x m • rwgBasis M m p (cellEdgeMidpoint M p i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← smul_add, ← smul_sub, rwgBasis_affine_vertex_recover]
    rw [hrec, hmid0, hmid0, hmid0, add_zero, sub_self]
  have hterm : ∀ m : Fin N, m ≠ m₀ →
      ∃ c_m : ℝ, x m • rwgBasis M m p (M.vertexPos (M.cellVertex p i)) =
        c_m • (M.vertexPos (M.cellVertex p i) - M.vertexPos (M.cellVertex p (i + 1))) := by
    intro m hm_ne
    by_cases hinc : p = M.edgePlusCell m ∨ p = M.edgeMinusCell m
    · have hsub := cell_incident_edges_subset M p hinc
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (Finset.card_pair (M.edgeVertex_ne m))
      have hcp : M.cellSimplex p =
          {M.cellVertex p i, M.cellVertex p (i + 1), M.cellVertex p (i + 2)} := by
        ext w; simp only [OrientedSurfaceMesh.cellSimplex_def, Finset.mem_insert,
          Finset.mem_singleton]; fin_cases i <;> dsimp <;> tauto
      have ha := hcp ▸ hsub (heq ▸ Finset.mem_insert_self a {b})
      have hb := hcp ▸ hsub (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      have h3cases : M.edgeSimplex m = {M.cellVertex p i, M.cellVertex p (i + 1)} ∨
          M.edgeSimplex m = {M.cellVertex p (i + 1), M.cellVertex p (i + 2)} ∨
          M.edgeSimplex m = {M.cellVertex p (i + 2), M.cellVertex p i} := by
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl heq
        · exact Or.inr (Or.inr (heq.trans (Finset.pair_comm _ _)))
        · exact Or.inl (heq.trans (Finset.pair_comm _ _))
        · exact absurd rfl hab
        · exact Or.inr (Or.inl heq)
        · exact Or.inr (Or.inr heq)
        · exact Or.inr (Or.inl (heq.trans (Finset.pair_comm _ _)))
        · exact absurd rfl hab
      rcases h3cases with hc0 | hc1 | hc2
      · exfalso; apply hm_ne; apply M.edgeSimplex_injective
        change M.edgeSimplex m = M.edgeSimplex m₀
        rw [hc0, OrientedSurfaceMesh.edgeSimplex_def, hi0, hi1, Finset.pair_comm]
      · have hi11 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
        have hi12 : i + 1 + 2 = i := by fin_cases i <;> decide
        obtain ⟨hoppP, hoppM⟩ := oppVertex_eq_of_incident M p (i + 1) (hi11.symm ▸ hc1)
        refine ⟨0, ?_⟩; rw [zero_smul]
        rcases hinc with hp' | hm'
        · conv_lhs => rw [hp', rwgBasis_edgePlusCell]
          rw [← hp', hoppP hp', hi12, sub_self, smul_zero, smul_zero]
        · conv_lhs => rw [hm', rwgBasis_edgeMinusCell]
          rw [← hm', hoppM hm', hi12, sub_self, smul_zero, neg_zero, smul_zero]
      · have hi21 : i + 2 + 1 = i := by fin_cases i <;> decide
        have hi22 : i + 2 + 2 = i + 1 := by fin_cases i <;> decide
        obtain ⟨hoppP, hoppM⟩ := oppVertex_eq_of_incident M p (i + 2)
          (by rwa [hi21] : M.edgeSimplex m = {M.cellVertex p (i + 2), M.cellVertex p (i + 2 + 1)})
        rcases hinc with hp' | hm'
        · refine ⟨x m * (2 * M.cellArea p)⁻¹, ?_⟩
          conv_lhs => rw [hp', rwgBasis_edgePlusCell]
          rw [← hp', hoppP hp', hi22, smul_smul]
        · refine ⟨-(x m * (2 * M.cellArea p)⁻¹), ?_⟩
          conv_lhs => rw [hm', rwgBasis_edgeMinusCell]
          rw [← hm', hoppM hm', hi22, smul_neg, smul_smul, neg_smul]
    · push Not at hinc
      exact ⟨0, by rw [rwgBasis_of_ne M m hinc.1 hinc.2, smul_zero, zero_smul]⟩
  let cFun : Fin N → ℝ := fun m ↦ if h : m ≠ m₀ then (hterm m h).choose else 0
  have hcFun : ∀ m : Fin N, m ≠ m₀ →
      x m • rwgBasis M m p (M.vertexPos (M.cellVertex p i)) =
        cFun m • (M.vertexPos (M.cellVertex p i) - M.vertexPos (M.cellVertex p (i + 1))) :=
    fun m hm ↦ by simp only [cFun, dite_eq_left hm]; exact (hterm m hm).choose_spec
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)] at hvert0
  have hrest : ∑ m ∈ Finset.univ.erase m₀,
      x m • rwgBasis M m p (M.vertexPos (M.cellVertex p i)) =
      (∑ m ∈ Finset.univ.erase m₀, cFun m) •
        (M.vertexPos (M.cellVertex p i) - M.vertexPos (M.cellVertex p (i + 1))) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun m hm ↦ hcFun m (Finset.ne_of_mem_erase hm)
  have hm0_val : x m₀ • rwgBasis M m₀ p (M.vertexPos (M.cellVertex p i)) =
      (x m₀ * (2 * M.cellArea p)⁻¹) •
        (M.vertexPos (M.cellVertex p i) - M.vertexPos (M.cellVertex p (i + 2))) := by
    change x m₀ • rwgBasis M m₀ (M.edgePlusCell m₀) _ = _
    rw [rwgBasis_edgePlusCell, hi2, smul_smul]
  rw [hm0_val, hrest] at hvert0
  let α := x m₀ * (2 * M.cellArea p)⁻¹
  let β := ∑ m ∈ Finset.univ.erase m₀, cFun m
  have hlin : ∃ a b : ℝ, (a = 0 → b = 0 → α = 0) ∧
      a • (M.vertexPos (M.cellVertex p 1) - M.vertexPos (M.cellVertex p 0)) +
      b • (M.vertexPos (M.cellVertex p 2) - M.vertexPos (M.cellVertex p 0)) = 0 := by
    fin_cases i
    · refine ⟨-β, -α, fun _ hb ↦ neg_eq_zero.mp hb, ?_⟩
      ext d; have hd := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v d) hvert0
      simp only [Fin.zero_eta, Fin.isValue, zero_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at hd ⊢; linarith
    · refine ⟨α + β, -β, fun ha hb ↦ by linarith, ?_⟩
      ext d; have hd := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v d) hvert0
      change α * (M.vertexPos (M.cellVertex p 1) d - M.vertexPos (M.cellVertex p 0) d) +
        β * (M.vertexPos (M.cellVertex p 1) d - M.vertexPos (M.cellVertex p 2) d) = 0 at hd
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul]; linarith
    · refine ⟨-α, α + β, fun ha _ ↦ neg_eq_zero.mp ha, ?_⟩
      ext d; have hd := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v d) hvert0
      change α * (M.vertexPos (M.cellVertex p 2) d - M.vertexPos (M.cellVertex p 1) d) +
        β * (M.vertexPos (M.cellVertex p 2) d - M.vertexPos (M.cellVertex p 0) d) = 0 at hd
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul]; linarith
  obtain ⟨a, b, hab0, hcomb⟩ := hlin
  obtain ⟨ha, hb⟩ := eq_zero_of_smul_add_smul_eq_zero_of_gramDet_pos (M.gramDet_pos p) hcomb
  exact (mul_eq_zero.mp (hab0 ha hb)).resolve_right
    (inv_ne_zero (mul_pos (by norm_num) (M.cellArea_pos p)).ne')

end BasisAndGram

/-! ### 3. Loop (`Λ`) and Star (`Σ`) transformation matrices and graph Laplacians -/

namespace OrientedSurfaceMesh

section LoopStarMatrices

variable {N_L N N_S : ℕ} (M : OrientedSurfaceMesh N_L N N_S)

/-- Loop transformation matrix $\mathbf{\Lambda} \in \mathbb{R}^{N \times N_L}$
with entries `Λ m n = 1` when `n = v_m^+`, `-1` when `n = v_m^-`, and `0` otherwise. -/
def loopMatrix : Matrix (Fin N) (Fin N_L) ℝ :=
  Matrix.of fun m n ↦
    if n = M.edgePlusVertex m then 1 else if n = M.edgeMinusVertex m then -1 else 0

theorem loopMatrix_def : M.loopMatrix = Matrix.of fun m n ↦
    if n = M.edgePlusVertex m then 1 else if n = M.edgeMinusVertex m then -1 else 0 := rfl

@[simp, grind =] theorem loopMatrix_apply (m : Fin N) (n : Fin N_L) : M.loopMatrix m n =
    if n = M.edgePlusVertex m then 1 else if n = M.edgeMinusVertex m then -1 else 0 := rfl

/-- Star transformation matrix $\mathbf{\Sigma} \in \mathbb{R}^{N \times N_S}$
with entries `Σ m n = 1` when `n = c_m^+`, `-1` when `n = c_m^-`, and `0` otherwise. -/
def starMatrix : Matrix (Fin N) (Fin N_S) ℝ :=
  Matrix.of fun m n ↦
    if n = M.edgePlusCell m then 1 else if n = M.edgeMinusCell m then -1 else 0

theorem starMatrix_def : M.starMatrix = Matrix.of fun m n ↦
    if n = M.edgePlusCell m then 1 else if n = M.edgeMinusCell m then -1 else 0 := rfl

@[simp, grind =] theorem starMatrix_apply (m : Fin N) (n : Fin N_S) : M.starMatrix m n =
    if n = M.edgePlusCell m then 1 else if n = M.edgeMinusCell m then -1 else 0 := rfl

/-- Action of `M.loopMatrix` on a vertex potential `x : Fin N_L → ℝ`:
`(Λ *ᵥ x) m = x (v_m^+) - x (v_m^-)`. -/
@[simp]
theorem loopMatrix_mulVec_apply (x : Fin N_L → ℝ) (m : Fin N) :
    (M.loopMatrix *ᵥ x) m = x (M.edgePlusVertex m) - x (M.edgeMinusVertex m) := by
  have hne := M.edgeVertex_ne m
  simp only [Matrix.mulVec, dotProduct, loopMatrix_apply]
  rw [Finset.sum_eq_add (M.edgePlusVertex m) (M.edgeMinusVertex m) hne] <;>
    [simp [hne.symm, sub_eq_add_neg]; (intro u _ ⟨h1, h2⟩; simp [h1, h2]); simp; simp]

/-- Action of `M.starMatrix` on a cell potential `y : Fin N_S → ℝ`:
`(Σ *ᵥ y) m = y (c_m^+) - y (c_m^-)`. -/
@[simp]
theorem starMatrix_mulVec_apply (y : Fin N_S → ℝ) (m : Fin N) :
    (M.starMatrix *ᵥ y) m = y (M.edgePlusCell m) - y (M.edgeMinusCell m) := by
  have hne := M.edgeCell_ne m
  simp only [Matrix.mulVec, dotProduct, starMatrix_apply]
  rw [Finset.sum_eq_add (M.edgePlusCell m) (M.edgeMinusCell m) hne] <;>
    [simp [hne.symm, sub_eq_add_neg]; (intro u _ ⟨h1, h2⟩; simp [h1, h2]); simp; simp]

/-- The constant vertex vector `1` lies in the nullspace of `M.loopMatrix`: `Λ *ᵥ 1 = 0`. -/
@[simp, grind =]
theorem loopMatrix_mulVec_one : M.loopMatrix *ᵥ 1 = 0 := by ext m; simp

/-- The constant cell vector `1` lies in the nullspace of `M.starMatrix`: `Σ *ᵥ 1 = 0`. -/
@[simp, grind =]
theorem starMatrix_mulVec_one : M.starMatrix *ᵥ 1 = 0 := by ext m; simp

private lemma edge_incident_cells_eq_pair (m : Fin N) :
    M.complex.toPreAbstractSimplicialComplex.incidentFacets 2 (M.edgeSimplex m) =
      {M.cellSimplex (M.edgePlusCell m), M.cellSimplex (M.edgeMinusCell m)} := by
  have hclosed :=
    (AbstractSimplicialComplex.isClosedSurfaceTriangulation_iff_isClosedWeakPseudomanifold.mp
      M.isClosedSurface_complex).2
  obtain ⟨hweak, hbot⟩ := AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hclosed
  rw [← AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex] at hbot
  have hridge := PreAbstractSimplicialComplex.isRidge_iff.mpr
    ⟨M.edge_mem m, Finset.card_pair (M.edgeVertex_ne m)⟩
  have hint := (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
    hweak).isInteriorRidge_iff_not_isBoundaryRidge.mpr
    ⟨hridge, PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot _⟩
  have henc2 := (PreAbstractSimplicialComplex.isInteriorRidge_iff.mp hint).2
  have hmemP : M.cellSimplex (M.edgePlusCell m) ∈
      M.complex.toPreAbstractSimplicialComplex.incidentFacets 2 (M.edgeSimplex m) :=
    PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
      ⟨M.cell_mem _, cell_incident_edges_subset M _ (m := m) (Or.inl rfl), card_cellSimplex M _⟩
  have hmemM : M.cellSimplex (M.edgeMinusCell m) ∈
      M.complex.toPreAbstractSimplicialComplex.incidentFacets 2 (M.edgeSimplex m) :=
    PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
      ⟨M.cell_mem _, cell_incident_edges_subset M _ (m := m) (Or.inr rfl), card_cellSimplex M _⟩
  have hsub : ({M.cellSimplex (M.edgePlusCell m), M.cellSimplex (M.edgeMinusCell m)} :
      Set (Finset (Fin N_L))) ⊆
      M.complex.toPreAbstractSimplicialComplex.incidentFacets 2 (M.edgeSimplex m) :=
    fun _ hx ↦ hx.elim (· ▸ hmemP) (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hmemM)
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
  have hncard : (M.complex.toPreAbstractSimplicialComplex.incidentFacets 2
      (M.edgeSimplex m)).ncard = 2 := by
    have := (Set.toFinite (M.complex.toPreAbstractSimplicialComplex.incidentFacets 2
      (M.edgeSimplex m))).cast_ncard_eq.trans henc2
    exact_mod_cast this
  have hne : M.cellSimplex (M.edgePlusCell m) ≠ M.cellSimplex (M.edgeMinusCell m) :=
    M.cellSimplex_injective.ne (M.edgeCell_ne m)
  rw [hncard, Set.ncard_pair hne]

private lemma cell_incident_iff (m : Fin N) (p : Fin N_S) :
    M.edgeSimplex m ⊆ M.cellSimplex p ↔ p = M.edgePlusCell m ∨ p = M.edgeMinusCell m := by
  refine ⟨fun hsub ↦ ?_, cell_incident_edges_subset M p⟩
  have hmem : M.cellSimplex p ∈
      M.complex.toPreAbstractSimplicialComplex.incidentFacets 2 (M.edgeSimplex m) :=
    PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
      ⟨M.cell_mem p, hsub, card_cellSimplex M p⟩
  rw [edge_incident_cells_eq_pair M m, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact hmem.imp (fun h ↦ M.cellSimplex_injective h) (fun h ↦ M.cellSimplex_injective h)

private lemma star_loop_entry_on_side (p : Fin N_S) (i : Fin 3) (v : Fin N_L)
    {m : Fin N} (hm : M.edgeSimplex m = {M.cellVertex p i, M.cellVertex p (i + 1)}) :
    M.starMatrix m p * M.loopMatrix m v =
      (if v = M.cellVertex p (i + 1) then 1 else 0) -
        (if v = M.cellVertex p i then 1 else 0) := by
  have hinj := M.cellVertex_injective p
  have hsub : M.edgeSimplex m ⊆ M.cellSimplex p := by
    rw [hm]; intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [cellSimplex_def, Finset.mem_insert, Finset.mem_singleton]
    rcases hw with rfl | rfl <;> (fin_cases i <;> simp)
  have hpair_idx : ∀ j : Fin 3,
      ({M.cellVertex p j, M.cellVertex p (j + 1)} : Finset (Fin N_L)) =
        {M.cellVertex p i, M.cellVertex p (i + 1)} → j = i := fun j hj ↦ by
    have hm0 := hj ▸ Finset.mem_insert_self (M.cellVertex p j) _
    have hm1 := hj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (M.cellVertex p (j + 1)))
    simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hm0 hm1
    fin_cases i <;> fin_cases j <;> simp_all
  rcases (cell_incident_iff M m p).mp hsub with hp | hmin
  · obtain ⟨j, hj0, hj1, -⟩ := M.plusCell_compat m
    have hji := hpair_idx j
      (by rw [← hp] at hj0 hj1; rw [hj0, hj1, Finset.pair_comm, ← edgeSimplex_def, hm])
    have hv_plus : M.edgePlusVertex m = M.cellVertex p (i + 1) := by rw [← hj1, ← hp, hji]
    have hv_minus : M.edgeMinusVertex m = M.cellVertex p i := by rw [← hj0, ← hp, hji]
    have hne : M.cellVertex p (i + 1) ≠ M.cellVertex p i := hinj.ne (by fin_cases i <;> decide)
    rw [starMatrix_apply, ite_eq_left hp, one_mul, loopMatrix_apply, hv_plus, hv_minus]
    split_ifs with h1 h0 <;> [exact absurd (h1.symm.trans h0) hne; ring; ring; ring]
  · obtain ⟨j, hj0, hj1, -⟩ := M.minusCell_compat m
    have hji := hpair_idx j (by rw [← hmin] at hj0 hj1; rw [hj0, hj1, ← edgeSimplex_def, hm])
    have hv_plus : M.edgePlusVertex m = M.cellVertex p i := by rw [← hj0, ← hmin, hji]
    have hv_minus : M.edgeMinusVertex m = M.cellVertex p (i + 1) := by rw [← hj1, ← hmin, hji]
    have hne : M.cellVertex p i ≠ M.cellVertex p (i + 1) := hinj.ne (by fin_cases i <;> decide)
    have hp_ne : p ≠ M.edgePlusCell m := hmin ▸ (M.edgeCell_ne m).symm
    rw [starMatrix_apply, ite_eq_right hp_ne, ite_eq_left hmin, loopMatrix_apply, hv_plus, hv_minus]
    split_ifs with h0 h1 <;> [exact absurd (h0.symm.trans h1) hne; ring; ring; ring]

/-- Discrete $\mathrm{div} \circ \mathrm{curl} = 0$ orthogonality of Star and Loop matrices:
`Σᵀ * Λ = 0`. -/
@[simp, grind =]
theorem starMatrix_transpose_mul_loopMatrix :
    M.starMatrixᵀ * M.loopMatrix = 0 := by
  ext p v; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hinj := M.cellVertex_injective p
  have hside_mem : ∀ i : Fin 3,
      ({M.cellVertex p i, M.cellVertex p (i + 1)} : Finset (Fin N_L)) ∈ M.complex := fun i ↦
    (M.complex.isRelLowerSet_faces (M.cell_mem p)).2
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl <;> (fin_cases i <;> simp))
      (Finset.insert_nonempty _ _)
  have hside_card : ∀ i : Fin 3,
      ({M.cellVertex p i, M.cellVertex p (i + 1)} : Finset (Fin N_L)).card = 2 := fun i ↦
    Finset.card_pair (hinj.ne (by fin_cases i <;> decide))
  obtain ⟨m₀, hm₀⟩ := M.edgeSimplex_surjective _ (hside_mem 0) (hside_card 0)
  obtain ⟨m₁, hm₁⟩ := M.edgeSimplex_surjective _ (hside_mem 1) (hside_card 1)
  obtain ⟨m₂, hm₂⟩ := M.edgeSimplex_surjective _ (hside_mem 2) (hside_card 2)
  change M.edgeSimplex m₀ = _ at hm₀; change M.edgeSimplex m₁ = _ at hm₁
  change M.edgeSimplex m₂ = _ at hm₂
  have hm01 : m₀ ≠ m₁ := fun h ↦ by
    have hmem := ((hm₀.symm.trans (congrArg M.edgeSimplex h)).trans hm₁) ▸
      Finset.mem_insert_self (M.cellVertex p 0) _
    simp [hinj.eq_iff] at hmem
  have hm02 : m₀ ≠ m₂ := fun h ↦ by
    have hmem := ((hm₀.symm.trans (congrArg M.edgeSimplex h)).trans hm₂) ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self (M.cellVertex p 1))
    simp [hinj.eq_iff] at hmem
  have hm12 : m₁ ≠ m₂ := fun h ↦ by
    have hmem := ((hm₁.symm.trans (congrArg M.edgeSimplex h)).trans hm₂) ▸
      Finset.mem_insert_self (M.cellVertex p 1) _
    simp [hinj.eq_iff] at hmem
  have honly : ∀ m : Fin N, m ∉ ({m₀, m₁, m₂} : Finset (Fin N)) →
      M.starMatrix m p * M.loopMatrix m v = 0 := fun m hm_not ↦ by
    by_cases hinc : p = M.edgePlusCell m ∨ p = M.edgeMinusCell m
    · exfalso; apply hm_not
      have hsub := cell_incident_edges_subset M p hinc
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (Finset.card_pair (M.edgeVertex_ne m))
      have ha := hsub (heq ▸ Finset.mem_insert_self a {b})
      have hb := hsub (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      simp only [cellSimplex_def, Finset.mem_insert, Finset.mem_singleton] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl (M.edgeSimplex_injective (heq.trans hm₀.symm))
      · exact Or.inr (Or.inr (M.edgeSimplex_injective
          ((heq.trans (Finset.pair_comm _ _)).trans hm₂.symm)))
      · exact Or.inl (M.edgeSimplex_injective ((heq.trans (Finset.pair_comm _ _)).trans hm₀.symm))
      · exact absurd rfl hab
      · exact Or.inr (Or.inl (M.edgeSimplex_injective (heq.trans hm₁.symm)))
      · exact Or.inr (Or.inr (M.edgeSimplex_injective (heq.trans hm₂.symm)))
      · exact Or.inr (Or.inl (M.edgeSimplex_injective
          ((heq.trans (Finset.pair_comm _ _)).trans hm₁.symm)))
      · exact absurd rfl hab
    · push Not at hinc; simp [starMatrix_apply, hinc.1, hinc.2]
  rw [← Finset.sum_subset (Finset.subset_univ {m₀, m₁, m₂}) (fun m _ hm ↦ honly m hm),
    Finset.sum_insert (by simp [hm01, hm02]), Finset.sum_insert (by simp [hm12]),
    Finset.sum_singleton, star_loop_entry_on_side M p 0 v hm₀,
    star_loop_entry_on_side M p 1 v hm₁, star_loop_entry_on_side M p 2 v hm₂]
  have h21 : (2 : Fin 3) + 1 = 0 := by decide
  have h11 : (1 : Fin 3) + 1 = 2 := by decide
  have h01' : (0 : Fin 3) + 1 = 1 := by decide
  rw [h01', h11, h21]; ring

/-- Symmetric orthogonality `Λᵀ * Σ = 0`. -/
@[simp, grind =]
theorem loopMatrix_transpose_mul_starMatrix :
    M.loopMatrixᵀ * M.starMatrix = 0 := by
  rw [← Matrix.transpose_transpose M.starMatrix, ← Matrix.transpose_mul,
    M.starMatrix_transpose_mul_loopMatrix, Matrix.transpose_zero]

private lemma eq_of_isSymm_of_quadForm_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hqf : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  refine Matrix.ext fun u v ↦ ?_
  have hbilin : ∀ C : Matrix (Fin n) (Fin n) ℝ, C.IsSymm →
      2 * C u v = (Pi.single u 1 + Pi.single v 1) ⬝ᵥ (C *ᵥ (Pi.single u 1 + Pi.single v 1)) -
        Pi.single u 1 ⬝ᵥ (C *ᵥ Pi.single u 1) -
        Pi.single v 1 ⬝ᵥ (C *ᵥ Pi.single v 1) := fun C hC ↦ by
    have hent : ∀ a b : Fin n, Pi.single a (1 : ℝ) ⬝ᵥ (C *ᵥ Pi.single b 1) = C a b := fun a b ↦ by
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul,
        Matrix.col_apply]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hent u u, hent v u, hent u v, hent v v, (hC.apply u v).symm]; ring
  linarith [hbilin A hA, hbilin B hB,
    hqf (Pi.single u 1 + Pi.single v 1), hqf (Pi.single u 1), hqf (Pi.single v 1)]

private lemma lapMatrix_quadForm_eq_sum_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ep em : Fin N → V)
    (hne : ∀ m, ep m ≠ em m)
    (hinj : Function.Injective fun m : Fin N ↦ ({ep m, em m} : Finset V))
    (hadj_iff : ∀ u v : V, G.Adj u v ↔ ∃ m : Fin N, ({ep m, em m} : Finset V) = {u, v})
    (x : V → ℝ) :
    ∑ m : Fin N, (x (ep m) - x (em m)) ^ 2 = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  have hrhs := G.lapMatrix_toLinearMap₂' ℝ x
  rw [Matrix.toLinearMap₂'_apply'] at hrhs; rw [hrhs]
  let pairs : Finset (V × V) := Finset.univ.filter fun pq ↦ G.Adj pq.1 pq.2
  have hrhs_sum : (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) =
      ∑ pq ∈ pairs, (x pq.1 - x pq.2) ^ 2 := by
    rw [Finset.sum_filter, ← Finset.sum_product']; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hrhs_sum]
  let fPos : Fin N ↪ V × V := ⟨fun m ↦ (ep m, em m), fun m₁ m₂ h ↦ by
    injection h with h1 h2; exact hinj (by simp [h1, h2])⟩
  let fNeg : Fin N ↪ V × V := ⟨fun m ↦ (em m, ep m), fun m₁ m₂ h ↦ by
    injection h with h1 h2; exact hinj (by simp [h1, h2])⟩
  have hdisj : Disjoint (Finset.univ.map fPos) (Finset.univ.map fNeg) := by
    rw [Finset.disjoint_left]; rintro _ hp hn
    obtain ⟨m₁, -, rfl⟩ := Finset.mem_map.mp hp; obtain ⟨m₂, -, hm₂⟩ := Finset.mem_map.mp hn
    dsimp [fPos, fNeg] at hm₂; injection hm₂ with h1 h2
    have hm12 : m₁ = m₂ := hinj (by dsimp; rw [← h1, ← h2, Finset.pair_comm])
    subst hm12; exact hne m₁ h1.symm
  have hpairs_eq : pairs = Finset.univ.map fPos ∪ Finset.univ.map fNeg := by
    ext ⟨u, v⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_map, hadj_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hu := hm.symm ▸ Finset.mem_insert_self u {v}
      have hv := hm.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have huv : u ≠ v := fun heq ↦ by
        subst heq; have hc := congrArg Finset.card hm
        rw [Finset.card_pair (hne m), Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr ⟨m, rfl⟩
      · exact absurd rfl huv
    · rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
      · dsimp [fPos] at hm; injection hm with h1 h2; subst h1 h2; exact ⟨m, rfl⟩
      · dsimp [fNeg] at hm; injection hm with h1 h2; subst h1 h2; exact ⟨m, Finset.pair_comm _ _⟩
  rw [hpairs_eq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  have hpos_eq : ∑ m : Fin N, (x (fPos m).1 - x (fPos m).2) ^ 2 =
      ∑ m : Fin N, (x (ep m) - x (em m)) ^ 2 := rfl
  have hneg_eq : ∑ m : Fin N, (x (fNeg m).1 - x (fNeg m).2) ^ 2 =
      ∑ m : Fin N, (x (ep m) - x (em m)) ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by change (x (em m) - x (ep m)) ^ 2 = _; ring
  rw [hpos_eq, hneg_eq]; ring

/-- Primal graph-Laplacian identity: `Λᵀ * Λ` equals the combinatorial Laplacian matrix
`M.oneSkeleton.lapMatrix ℝ` of the `1`-skeleton graph. -/
theorem loopMatrix_transpose_mul_self_eq_lapMatrix :
    M.loopMatrixᵀ * M.loopMatrix = M.oneSkeleton.lapMatrix ℝ := by
  have hsym : (M.loopMatrixᵀ * M.loopMatrix).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine eq_of_isSymm_of_quadForm_eq hsym (M.oneSkeleton.isSymm_lapMatrix ℝ) fun x ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, loopMatrix_mulVec_apply, ← sq]
  exact lapMatrix_quadForm_eq_sum_edges M.oneSkeleton M.edgePlusVertex M.edgeMinusVertex
    M.edgeVertex_ne M.edgeSimplex_injective (fun u v ↦
      ⟨fun hadj ↦ by
        obtain ⟨huv, hmem⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hadj
        exact M.edgeSimplex_surjective {u, v} hmem (Finset.card_pair huv),
       fun ⟨m, hm⟩ ↦ AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨fun h ↦ by
        subst h; have hc := congrArg Finset.card hm
        rw [Finset.card_pair (M.edgeVertex_ne m), Finset.pair_eq_singleton,
          Finset.card_singleton] at hc; omega, hm ▸ M.edge_mem m⟩⟩) x

private lemma dualGraph_edge_unique {m₁ m₂ : Fin N}
    (h : ({M.edgePlusCell m₁, M.edgeMinusCell m₁} : Finset (Fin N_S)) =
      {M.edgePlusCell m₂, M.edgeMinusCell m₂}) : m₁ = m₂ := by
  by_contra hne
  have hsub1 := Finset.subset_inter (cell_incident_edges_subset M _ (m := m₁) (Or.inl rfl))
    (cell_incident_edges_subset M _ (m := m₁) (Or.inr rfl))
  have hsub2 : M.edgeSimplex m₂ ⊆
      M.cellSimplex (M.edgePlusCell m₁) ∩ M.cellSimplex (M.edgeMinusCell m₁) := by
    have hp2 := h ▸ Finset.mem_insert_self (M.edgePlusCell m₂) _
    have hm2 := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (M.edgeMinusCell m₂))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2 hm2
    rcases hp2 with hp | hp <;> rcases hm2 with hm | hm
    · exact absurd (hp.trans hm.symm) (M.edgeCell_ne m₂)
    · exact Finset.subset_inter (hp ▸ cell_incident_edges_subset M _ (Or.inl rfl))
        (hm ▸ cell_incident_edges_subset M _ (Or.inr rfl))
    · exact Finset.subset_inter (hm ▸ cell_incident_edges_subset M _ (Or.inr rfl))
        (hp ▸ cell_incident_edges_subset M _ (Or.inl rfl))
    · exact absurd (hp.trans hm.symm) (M.edgeCell_ne m₂)
  have hunion := (Finset.union_subset hsub1 hsub2).trans Finset.inter_subset_left
  have hc1 : (M.edgeSimplex m₁).card = 2 := Finset.card_pair (M.edgeVertex_ne m₁)
  have hc2 : (M.edgeSimplex m₂).card = 2 := Finset.card_pair (M.edgeVertex_ne m₂)
  have hcard_inter : 3 ≤ (M.edgeSimplex m₁ ∪ M.edgeSimplex m₂).card := by
    by_contra hlt
    have heq1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega :
      (M.edgeSimplex m₁ ∪ M.edgeSimplex m₂).card ≤ (M.edgeSimplex m₁).card)
    have heq2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega :
      (M.edgeSimplex m₁ ∪ M.edgeSimplex m₂).card ≤ (M.edgeSimplex m₂).card)
    exact hne (M.edgeSimplex_injective (heq1.trans heq2.symm))
  have h3 := card_cellSimplex M (M.edgePlusCell m₁)
  have hcs_eq := Finset.eq_of_subset_of_card_le hunion (by omega)
  have hcs_eq2 := Finset.eq_of_subset_of_card_le
    ((Finset.union_subset hsub1 hsub2).trans Finset.inter_subset_right)
    (by rw [card_cellSimplex M (M.edgeMinusCell m₁)]; omega)
  exact M.edgeCell_ne m₁ (M.cellSimplex_injective (hcs_eq.symm.trans hcs_eq2))

/-- Dual graph-Laplacian identity: `Σᵀ * Σ` equals the combinatorial Laplacian matrix
`M.dualGraph.lapMatrix ℝ` of the dual cell adjacency graph. -/
theorem starMatrix_transpose_mul_self_eq_dual_lapMatrix :
    M.starMatrixᵀ * M.starMatrix = M.dualGraph.lapMatrix ℝ := by
  have hsym : (M.starMatrixᵀ * M.starMatrix).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine eq_of_isSymm_of_quadForm_eq hsym (M.dualGraph.isSymm_lapMatrix ℝ) fun y ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, starMatrix_mulVec_apply, ← sq]
  exact lapMatrix_quadForm_eq_sum_edges M.dualGraph M.edgePlusCell M.edgeMinusCell
    M.edgeCell_ne (fun _ _ h ↦ dualGraph_edge_unique M h) (fun _ _ ↦ dualGraph_adj_iff M) y

/-- The dual cell adjacency graph `M.dualGraph` of an `OrientedSurfaceMesh` is connected. -/
theorem connected_dualGraph : M.dualGraph.Connected := by
  have hpm := M.isClosedSurface_complex.isSurfaceTriangulation.isPseudomanifold_two
  have hstrong := (PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
    (AbstractSimplicialComplex.isPseudomanifold_iff.mp hpm)).2
  have : Nonempty (Fin N_S) := ⟨⟨0, lt_of_lt_of_le (by decide) M.four_le_cells⟩⟩
  refine ⟨fun p q ↦ ?_⟩
  let τp : {σ : Finset (Fin N_L) // σ ∈ M.complex.toPreAbstractSimplicialComplex ∧ σ.card = 3} :=
    ⟨M.cellSimplex p, M.cell_mem p, card_cellSimplex M p⟩
  let τq : {σ : Finset (Fin N_L) // σ ∈ M.complex.toPreAbstractSimplicialComplex ∧ σ.card = 3} :=
    ⟨M.cellSimplex q, M.cell_mem q, card_cellSimplex M q⟩
  suffices ∀ τ₁ τ₂,
      Relation.ReflTransGen (fun a b :
        {σ : Finset (Fin N_L) // σ ∈ M.complex.toPreAbstractSimplicialComplex ∧ σ.card = 3} ↦
        PreAbstractSimplicialComplex.RidgeAdjacent 2 a.1 b.1) τ₁ τ₂ →
      ∀ p₁ p₂ : Fin N_S, M.cellSimplex p₁ = τ₁.1 → M.cellSimplex p₂ = τ₂.1 →
        M.dualGraph.Reachable p₁ p₂ from
    this τp τq (hstrong τp τq) p q rfl rfl
  intro τ₁ τ₂ hrel
  induction hrel with
  | refl =>
    intro p₁ p₂ hp₁ hp₂; rw [M.cellSimplex_injective (hp₁.trans hp₂.symm)]
  | @tail a b _ hab ih =>
    intro p₁ p₂ hp₁ hp₂
    obtain ⟨pa, hpa⟩ := M.cellSimplex_surjective a.1 a.2.1 a.2.2
    change M.cellSimplex pa = a.1 at hpa
    obtain ⟨hne_ab, hcard_inter⟩ := PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hab
    have hmem_inter : (a.1 ∩ b.1) ∈ M.complex :=
      (M.complex.isRelLowerSet_faces a.2.1).2 Finset.inter_subset_left
        (Finset.card_pos.mp (by rw [hcard_inter]; decide))
    obtain ⟨m, hm⟩ := M.edgeSimplex_surjective (a.1 ∩ b.1) hmem_inter hcard_inter
    change M.edgeSimplex m = a.1 ∩ b.1 at hm
    have hinc_pa := (cell_incident_iff M m pa).mp
      (by rw [hm, ← hpa]; exact Finset.inter_subset_left)
    have hinc_p2 := (cell_incident_iff M m p₂).mp
      (by rw [hm, hp₂]; exact Finset.inter_subset_right)
    have hne_p : pa ≠ p₂ := fun h ↦ hne_ab (by rw [← hpa, h, hp₂])
    have hadj : M.dualGraph.Adj pa p₂ := by
      rw [dualGraph_adj_iff]
      rcases hinc_pa with h1 | h1 <;> rcases hinc_p2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_p
      · exact ⟨m, by rw [h1, h2]⟩
      · exact ⟨m, by rw [h2, h1, Finset.pair_comm]⟩
      · exact absurd (h1.trans h2.symm) hne_p
    exact (ih p₁ pa hp₁ hpa).trans hadj.reachable

private lemma mulVec_eq_zero_iff_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) : A *ᵥ x = 0 ↔ (Aᵀ * A) *ᵥ x = 0 :=
  ⟨fun h ↦ by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero], fun h ↦ by
    have hd : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = 0 := by rw [h, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hd
    exact dotProduct_self_eq_zero.mp hd⟩

/-- Characterization of the kernel of `M.loopMatrix`: `Λ *ᵥ x = 0` iff `x` is constant. -/
theorem loopMatrix_mulVec_eq_zero_iff {x : Fin N_L → ℝ} :
    M.loopMatrix *ᵥ x = 0 ↔ ∀ u v : Fin N_L, x u = x v := by
  rw [mulVec_eq_zero_iff_transpose_mul_self, M.loopMatrix_transpose_mul_self_eq_lapMatrix,
    M.oneSkeleton.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  have hconn := M.isClosedSurface_complex.isSurfaceTriangulation.oneSkeleton_connected
  exact ⟨fun h u v ↦ h u v (hconn.preconnected u v), fun h u v _ ↦ h u v⟩

/-- Characterization of the kernel of `M.starMatrix`: `Σ *ᵥ y = 0` iff `y` is constant. -/
theorem starMatrix_mulVec_eq_zero_iff {y : Fin N_S → ℝ} :
    M.starMatrix *ᵥ y = 0 ↔ ∀ p q : Fin N_S, y p = y q := by
  rw [mulVec_eq_zero_iff_transpose_mul_self, M.starMatrix_transpose_mul_self_eq_dual_lapMatrix,
    M.dualGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  have hconn := M.connected_dualGraph
  exact ⟨fun h p q ↦ h p q (hconn.preconnected p q), fun h p q _ ↦ h p q⟩

private lemma rank_lapMatrix_of_connected {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.lapMatrix ℝ).rank = n - 1 := by
  have hcard1 : Fintype.card G.ConnectedComponent = 1 := by
    classical
    have : Unique G.ConnectedComponent :=
      { default := G.connectedComponentMk ⟨0, hn⟩
        uniq := fun c ↦ by
          obtain ⟨u, rfl⟩ := Quot.exists_rep c
          exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected u _) }
    exact Fintype.card_unique
  have hker : Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).toLin') = 1 := by
    classical rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]; exact hcard1
  have hrn := LinearMap.finrank_range_add_finrank_ker (G.lapMatrix ℝ).toLin'
  rw [Module.finrank_fin_fun, hker] at hrn
  change Module.finrank ℝ (LinearMap.range (G.lapMatrix ℝ).mulVecLin) = n - 1
  change Module.finrank ℝ (LinearMap.range (G.lapMatrix ℝ).mulVecLin) + 1 = n at hrn
  omega

/-- Exact rank of the Loop transformation matrix on a closed connected surface mesh:
`M.loopMatrix.rank = N_L - 1`. -/
theorem rank_loopMatrix : M.loopMatrix.rank = N_L - 1 := by
  have h := rank_lapMatrix_of_connected (lt_of_lt_of_le (by decide) M.four_le_vertices)
    M.oneSkeleton M.isClosedSurface_complex.isSurfaceTriangulation.oneSkeleton_connected
  rwa [← M.loopMatrix_transpose_mul_self_eq_lapMatrix, Matrix.rank_transpose_mul_self] at h

/-- Exact rank of the Star transformation matrix on a closed connected surface mesh:
`M.starMatrix.rank = N_S - 1`. -/
theorem rank_starMatrix : M.starMatrix.rank = N_S - 1 := by
  have h := rank_lapMatrix_of_connected (lt_of_lt_of_le (by decide) M.four_le_cells)
    M.dualGraph M.connected_dualGraph
  rwa [← M.starMatrix_transpose_mul_self_eq_dual_lapMatrix, Matrix.rank_transpose_mul_self] at h

/-- General Euler-characteristic Loop-Star rank identity on any oriented closed surface mesh:
`(Λ.rank : ℤ) + (Σ.rank : ℤ) + (2 - χ(M.complex)) = N`. -/
theorem intCast_rank_loopMatrix_add_rank_starMatrix :
    (M.loopMatrix.rank : ℤ) + (M.starMatrix.rank : ℤ) + (2 - M.complex.eulerChar) = (N : ℤ) := by
  have hL := M.four_le_vertices; have hS := M.four_le_cells
  rw [M.rank_loopMatrix, M.rank_starMatrix, M.eulerChar_eq]; omega

/-- Simply-connected (sphere triangulation) Loop-Star rank identity: when `M.complex` is a
combinatorial sphere triangulation (`χ = 2`), `Λ.rank + Σ.rank = N`. -/
theorem rank_loopMatrix_add_rank_starMatrix_eq (hsphere : M.complex.IsSphereTriangulation) :
    M.loopMatrix.rank + M.starMatrix.rank = N := by
  have h := M.intCast_rank_loopMatrix_add_rank_starMatrix
  rw [(AbstractSimplicialComplex.isSphereTriangulation_iff.mp hsphere).2.2] at h; omega

end LoopStarMatrices
end OrientedSurfaceMesh
end Papers.arxiv_2211_07704
