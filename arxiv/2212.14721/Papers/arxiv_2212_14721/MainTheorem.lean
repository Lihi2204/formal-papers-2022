module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Combinatorial
   Polyhedron Can Unfold with Overlap", arXiv:2212.14721 (v2), https://arxiv.org/abs/2212.14721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralNecessity
public import Papers.arxiv_2212_14721.PolyhedralFlattening
public import Papers.arxiv_2212_14721.TetrahedronOverlap
public import Papers.arxiv_2212_14721.UnfoldingExistence

/-!
# Every Combinatorial Polyhedron and $3$-Connected Planar Graph Unfolds with Overlap

Completes the main theorem of Joseph O'Rourke, *Every Combinatorial Polyhedron Can Unfold with
Overlap* (`arXiv:2212.14721v2`, Abstract, Section 1, and Section 5) under standard Lean axioms:

1. **Unified $\texttt{Z}$-Cut Overlapping Realization & Combinatorial Polyhedron Theorem**
   (`exists_zCut_overlapping_realization`, `exists_zCutTree_overlapping_unfolding`,
   `polyhedralMap_can_unfold_with_overlap`): combines the Section 4 combinatorial dichotomy
   (`exists_zDart_disjoint_from_base_or_isTetrahedron`), the Algorithm 1 Steps (1)–(7) base-lifting
   and horizontal/vertical scaling theorem
   (`exists_overlapping_realization_of_zDart_disjoint_from_base`), the Section 4 Case 3 thin
   tetrahedron construction (`exists_overlapping_realization_of_card_four`), the $\texttt{Z}$-cut
   spanning tree existence theorem (`exists_isZCutTree`), the isometric planar unfolding existence
   theorem (`exists_isPlanarUnfolding`), and the Section 3 two-hinge $\texttt{Z}$-cut overlap
   theorem (`IsZCutTree.hasFaceOverlap_of_isPlanarUnfolding`).
2. **Negative Resolution of Malkevitch's Question**
   (`not_forall_unfolds_without_overlap`,
   `no_combinatorial_polyhedron_always_unfolds_without_overlap`,
   `no_combinatorial_polyhedron_every_cutTree_admits_net`): proves that no combinatorial polyhedron
   has all of its metric realizations and spanning cut-trees unfold to a non-overlapping planar net.
3. **Main Theorem on $3$-Connected Planar and Polyhedral Graphs**
   (`every_three_connected_planar_graph_unfolds_with_overlap`,
   `every_three_connected_wagnerPlanar_graph_unfolds_with_overlap`,
   `every_three_connected_kuratowskiPlanar_graph_unfolds_with_overlap`,
   `every_polyhedral_graph_unfolds_with_overlap`): lifts the combinatorial polyhedral result to
   arbitrary universe-polymorphic finite $3$-vertex-connected planar graphs `G : SimpleGraph V`
   across topological, Kuratowski, Wagner, and $3$-polytope $1$-skeleton formulations.
4. **Intended-Domain Non-Vacuity Witnesses** (`tetrahedronMap_can_unfold_with_overlap`,
   `completeGraph_fin4_unfolds_with_overlap`): instantiates the main theorems unconditionally on
   `SimpleGraph.tetrahedronMap` and `completeGraph (Fin 4)`.

## Main declarations

* `Papers.arxiv_2212_14721.exists_zCut_overlapping_realization`
* `Papers.arxiv_2212_14721.exists_zCutTree_overlapping_unfolding`
* `Papers.arxiv_2212_14721.polyhedralMap_can_unfold_with_overlap`
* `Papers.arxiv_2212_14721.not_forall_unfolds_without_overlap`
* `Papers.arxiv_2212_14721.no_combinatorial_polyhedron_always_unfolds_without_overlap`
* `Papers.arxiv_2212_14721.no_combinatorial_polyhedron_every_cutTree_admits_net`
* `Papers.arxiv_2212_14721.every_three_connected_wagnerPlanar_graph_unfolds_with_overlap`
* `Papers.arxiv_2212_14721.every_three_connected_kuratowskiPlanar_graph_unfolds_with_overlap`
* `Papers.arxiv_2212_14721.every_three_connected_planar_graph_unfolds_with_overlap`
* `Papers.arxiv_2212_14721.every_polyhedral_graph_unfolds_with_overlap`
* `Papers.arxiv_2212_14721.tetrahedronMap_can_unfold_with_overlap`
* `Papers.arxiv_2212_14721.completeGraph_fin4_unfolds_with_overlap`

## Source correspondence

Corresponds to `AlwaysOverlap.tex` (`arXiv:2212.14721v2`):
* Abstract (lines 133–140) & Section 1 Introduction (lines 146–155): negative answer to Joseph
  Malkevitch's question (`no_combinatorial_polyhedron_always_unfolds_without_overlap`,
  `no_combinatorial_polyhedron_every_cutTree_admits_net`, `polyhedralMap_can_unfold_with_overlap`).
* Section 5 `\thmlab{main}` (lines 481–493): main theorem for $3$-connected planar graphs and
  combinatorial polyhedra (`every_three_connected_planar_graph_unfolds_with_overlap` and planarity /
  polyhedrality corollaries).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open SimpleGraph

section MainTheorem

/-! ### 1. Combinatorial Polyhedral Map Main Theorem -/

/-- Every finite combinatorial polyhedral map `M : SimpleGraph.PolyhedralMap D` admits a metric
convex polyhedron realization `R : PolyhedralRealization M` and a corner dart `d₀ : D` satisfying
the two-hinge $\texttt{Z}$-cut overlap conditions: the corner angle at `zCornerDart M d₀` is at most
$\pi / 3$, the incoming edge `a₁ a₂` is no longer than `a₃ a₂`, and the vertex curvatures at
`a₁ = zVert1 M d₀` and `a₂ = zVert2 M d₀` lie strictly in `(0, curvatureThreshold)`. -/
theorem exists_zCut_overlapping_realization {D : Type} [Fintype D] (M : PolyhedralMap D) :
    ∃ (R : PolyhedralRealization M) (d₀ : D),
      R.cornerAngle (zCornerDart M d₀) ≤ Real.pi / 3 ∧
      ‖R.v (zVert1 M d₀) - R.v (zVert2 M d₀)‖ ≤
        ‖R.v (zVert3 M d₀) - R.v (zVert2 M d₀)‖ ∧
      0 < R.vertexCurvature (zVert1 M d₀) ∧
      R.vertexCurvature (zVert1 M d₀) < curvatureThreshold ∧
      0 < R.vertexCurvature (zVert2 M d₀) ∧
      R.vertexCurvature (zVert2 M d₀) < curvatureThreshold := by
  rcases exists_zDart_disjoint_from_base_or_isTetrahedron M with
    ⟨B, d₀, hF, h1, h2⟩ | ⟨hV4, _, _, _⟩
  · obtain ⟨R, hang, hL, hω1_pos, hω1_lt, hω2_pos, hω2_lt⟩ :=
      exists_overlapping_realization_of_zDart_disjoint_from_base M B d₀ hF h1 h2
    exact ⟨R, d₀, hang, hL, hω1_pos, hω1_lt, hω2_pos, hω2_lt⟩
  · exact exists_overlapping_realization_of_card_four M hV4

/-- Every finite combinatorial polyhedral map `M : SimpleGraph.PolyhedralMap D` admits a metric
convex polyhedron realization `R : PolyhedralRealization M`, a corner dart `d₀ : D`, a
$\texttt{Z}$-cut spanning tree `T` (`IsZCutTree M d₀ T`), and an isometric planar edge-unfolding `ι`
(`IsPlanarUnfolding R T ι`) with `HasFaceOverlap R ι`, such that every $\texttt{Z}$-cut spanning
tree `T'` at `d₀` and every isometric planar edge-unfolding `ι'` of `(R, T')` exhibits interior
face overlap (`HasFaceOverlap R ι'`). -/
theorem exists_zCutTree_overlapping_unfolding {D : Type} [Fintype D] (M : PolyhedralMap D) :
    ∃ (R : PolyhedralRealization M) (d₀ : D) (T : SimpleGraph M.Vert)
      (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      IsZCutTree M d₀ T ∧
      IsPlanarUnfolding R T ι ∧
      HasFaceOverlap R ι ∧
      ∀ (T' : SimpleGraph M.Vert)
        (ι' : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
        IsZCutTree M d₀ T' → IsPlanarUnfolding R T' ι' → HasFaceOverlap R ι' := by
  obtain ⟨R, d₀, hang, hL, hω1_pos, hω1_lt, hω2_pos, hω2_lt⟩ :=
    exists_zCut_overlapping_realization M
  obtain ⟨T, hT⟩ := exists_isZCutTree M d₀
  obtain ⟨ι, hι⟩ := exists_isPlanarUnfolding R hT.1 hT.2.1
  have hall : ∀ (T' : SimpleGraph M.Vert)
      (ι' : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      IsZCutTree M d₀ T' → IsPlanarUnfolding R T' ι' → HasFaceOverlap R ι' :=
    fun _ _ hT' hι' ↦
      hT'.hasFaceOverlap_of_isPlanarUnfolding hι' hang hL hω1_pos hω1_lt hω2_pos hω2_lt
  exact ⟨R, d₀, T, ι, hT, hι, hall T ι hT hι, hall⟩

/-- **Combinatorial Polyhedron Overlapping Unfolding Theorem**: for every finite combinatorial
polyhedral map `M : SimpleGraph.PolyhedralMap D`, there exist a metric convex polyhedron realization
`R : PolyhedralRealization M`, a spanning cut-tree `T : SimpleGraph M.Vert` (`T ≤ M.graph` and
`T.IsTree`), and an isometric planar edge-unfolding `ι` (`IsPlanarUnfolding R T ι`) that
self-overlaps in the plane (`HasFaceOverlap R ι`), and moreover every isometric planar
edge-unfolding `ι'` of `(R, T)` has `HasFaceOverlap R ι'`. -/
theorem polyhedralMap_can_unfold_with_overlap {D : Type} [Fintype D] (M : PolyhedralMap D) :
    ∃ (R : PolyhedralRealization M) (T : SimpleGraph M.Vert)
      (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      T ≤ M.graph ∧
      T.IsTree ∧
      IsPlanarUnfolding R T ι ∧
      HasFaceOverlap R ι ∧
      ∀ ι' : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        IsPlanarUnfolding R T ι' → HasFaceOverlap R ι' := by
  obtain ⟨R, d₀, T, ι, hT, hι, hov, hall⟩ := exists_zCutTree_overlapping_unfolding M
  exact ⟨R, T, ι, hT.1, hT.2.1, hι, hov, fun ι' hι' ↦ hall T ι' hT hι'⟩

/-! ### 2. Negative Answer to Malkevitch's Question -/

/-- For every finite combinatorial polyhedral map `M : SimpleGraph.PolyhedralMap D`, it is not the
case that every metric convex polyhedron realization `R`, every spanning cut-tree `T ≤ M.graph`
(`T.IsTree`), and every isometric planar edge-unfolding `IsPlanarUnfolding R T ι` avoids interior
self-overlap (`¬ HasFaceOverlap R ι`). -/
theorem not_forall_unfolds_without_overlap {D : Type} [Fintype D] (M : PolyhedralMap D) :
    ¬ ∀ (R : PolyhedralRealization M) (T : SimpleGraph M.Vert)
        (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
        T ≤ M.graph → T.IsTree → IsPlanarUnfolding R T ι → ¬ HasFaceOverlap R ι := by
  intro hno
  obtain ⟨R, T, ι, hT_le, hT, hι, hov, _⟩ := polyhedralMap_can_unfold_with_overlap M
  exact hno R T ι hT_le hT hι hov

/-- **Negative Resolution of Malkevitch's Question**: there does not exist a finite combinatorial
polyhedron `M : SimpleGraph.PolyhedralMap D` whose every metric convex polyhedron realization
`R : PolyhedralRealization M`, every spanning cut-tree `T ≤ M.graph` (`T.IsTree`), and every
isometric planar edge-unfolding `IsPlanarUnfolding R T ι` unfolds without interior self-overlap
(`¬ HasFaceOverlap R ι`). -/
theorem no_combinatorial_polyhedron_always_unfolds_without_overlap :
    ¬ ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D),
      ∀ (R : PolyhedralRealization M) (T : SimpleGraph M.Vert)
        (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
        T ≤ M.graph → T.IsTree → IsPlanarUnfolding R T ι → ¬ HasFaceOverlap R ι := by
  rintro ⟨D, _, M, hM⟩
  exact not_forall_unfolds_without_overlap M hM

/-- **Stronger Negative Resolution of Malkevitch's Question**: there does not exist a finite
combinatorial polyhedron `M : SimpleGraph.PolyhedralMap D` for which every metric convex polyhedron
realization `R : PolyhedralRealization M` and every spanning cut-tree `T ≤ M.graph` (`T.IsTree`)
admit even a single non-overlapping isometric planar edge-unfolding `ι`. -/
theorem no_combinatorial_polyhedron_every_cutTree_admits_net :
    ¬ ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D),
      ∀ (R : PolyhedralRealization M) (T : SimpleGraph M.Vert),
        T ≤ M.graph → T.IsTree →
        ∃ ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
          IsPlanarUnfolding R T ι ∧ ¬ HasFaceOverlap R ι := by
  rintro ⟨D, _, M, hM⟩
  obtain ⟨R, T, _, hT_le, hT, _, _, hall⟩ := polyhedralMap_can_unfold_with_overlap M
  obtain ⟨ι', hι', hno⟩ := hM R T hT_le hT
  exact hno (hall ι' hι')

/-! ### 3. Main Theorem for $3$-Connected Planar and Polyhedral Graphs -/

private theorem comap_le_of_iso_le {V W : Type*} {G : SimpleGraph V} {H T : SimpleGraph W}
    (φ : G ≃g H) (hT : T ≤ H) : T.comap φ ≤ G :=
  fun _ _ huv ↦ φ.map_rel_iff.mp (hT huv)

private theorem isTree_comap_of_iso {V W : Type*} {G : SimpleGraph V} {H T : SimpleGraph W}
    (φ : G ≃g H) (hT : T.IsTree) : (T.comap φ).IsTree :=
  (Iso.comap φ.toEquiv T).isTree_iff.mpr hT

private theorem map_comap_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (T : SimpleGraph W) : (T.comap φ).map φ = T := by
  ext x y
  rw [SimpleGraph.map_adj']
  constructor
  · rintro ⟨_, u, v, huv, rfl, rfl⟩
    exact huv
  · intro hxy
    refine ⟨T.ne_of_adj hxy, φ.symm x, φ.symm y, ?_, φ.apply_symm_apply x, φ.apply_symm_apply y⟩
    change T.Adj (φ (φ.symm x)) (φ (φ.symm y))
    rwa [φ.apply_symm_apply, φ.apply_symm_apply]

/-- **Overlapping Unfolding Theorem for $3$-Connected Wagner-Planar Graphs**: every finite
$3$-vertex-connected Wagner-planar simple graph `G : SimpleGraph V` can be realized as the
$1$-skeleton of a convex $3$-polytope `R.polytope ⊆ EuclideanSpace ℝ (Fin 3)` via a combinatorial
polyhedral map `M : SimpleGraph.PolyhedralMap D`, a graph isomorphism `φ : G ≃g M.graph`, a metric
realization `R : PolyhedralRealization M`, and a $1$-skeleton isomorphism
`ψ : G ≃g SimpleGraph.polytopeOneSkeleton R.polytope` sending each `u : V` to `R.v (φ u)`, together
with a spanning cut-tree `T_G ≤ G` (`T_G.IsTree`) mapped by `φ` to `T = T_G.map φ ≤ M.graph` and an
isometric planar edge-unfolding `ι` (`IsPlanarUnfolding R T ι`) such that `HasFaceOverlap R ι` (and
every isometric planar edge-unfolding `ι'` of `(R, T)` has `HasFaceOverlap R ι'`). -/
theorem every_three_connected_wagnerPlanar_graph_unfolds_with_overlap
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.IsVertexConnected 3) (hplan : G.IsWagnerPlanar) :
    ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D) (φ : G ≃g M.graph)
      (R : PolyhedralRealization M) (ψ : G ≃g polytopeOneSkeleton R.polytope)
      (T_G : SimpleGraph V) (T : SimpleGraph M.Vert)
      (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      IsConvexThreePolytope R.polytope ∧
      (∀ u : V, (ψ u : EuclideanSpace ℝ (Fin 3)) = R.v (φ u)) ∧
      T_G ≤ G ∧
      T_G.IsTree ∧
      T_G.map φ = T ∧
      T ≤ M.graph ∧
      T.IsTree ∧
      IsPlanarUnfolding R T ι ∧
      HasFaceOverlap R ι ∧
      ∀ ι' : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        IsPlanarUnfolding R T ι' → HasFaceOverlap R ι' := by
  obtain ⟨D, instD, M, ⟨φ⟩⟩ :=
    exists_polyhedralMap_of_isVertexConnected_three_and_isWagnerPlanar hconn hplan
  obtain ⟨R, T, ι, hT_le, hT, hι, hov, hall⟩ := polyhedralMap_can_unfold_with_overlap M
  refine ⟨D, instD, M, φ, R, φ.trans R.skeletonIso, T.comap φ, T, ι,
    R.isConvexThreePolytope, fun u ↦ R.skeletonIso_coe (φ u),
    comap_le_of_iso_le φ hT_le, isTree_comap_of_iso φ hT, map_comap_eq_of_iso φ T,
    hT_le, hT, hι, hov, hall⟩

/-- **Overlapping Unfolding Theorem for $3$-Connected Kuratowski-Planar Graphs**: every finite
$3$-vertex-connected Kuratowski-planar simple graph `G : SimpleGraph V` can be realized as a convex
$3$-polytope in `EuclideanSpace ℝ (Fin 3)` whose $1$-skeleton is isomorphic to `G` and which admits
a spanning cut-tree `T_G ≤ G` whose planar edge-unfolding overlaps in the plane. -/
theorem every_three_connected_kuratowskiPlanar_graph_unfolds_with_overlap
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.IsVertexConnected 3) (hplan : G.IsKuratowskiPlanar) :
    ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D) (φ : G ≃g M.graph)
      (R : PolyhedralRealization M) (ψ : G ≃g polytopeOneSkeleton R.polytope)
      (T_G : SimpleGraph V) (T : SimpleGraph M.Vert)
      (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      IsConvexThreePolytope R.polytope ∧
      (∀ u : V, (ψ u : EuclideanSpace ℝ (Fin 3)) = R.v (φ u)) ∧
      T_G ≤ G ∧
      T_G.IsTree ∧
      T_G.map φ = T ∧
      T ≤ M.graph ∧
      T.IsTree ∧
      IsPlanarUnfolding R T ι ∧
      HasFaceOverlap R ι ∧
      ∀ ι' : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        IsPlanarUnfolding R T ι' → HasFaceOverlap R ι' :=
  every_three_connected_wagnerPlanar_graph_unfolds_with_overlap G hconn hplan.isWagnerPlanar

/-- **Main Theorem — Every $3$-Connected Planar Graph Unfolds with Overlap**: every finite
$3$-vertex-connected topologically planar simple graph `G : SimpleGraph V` can be realized as a
convex $3$-polytope `R.polytope ⊆ EuclideanSpace ℝ (Fin 3)` whose $1$-skeleton is isomorphic to `G`
via `ψ : G ≃g SimpleGraph.polytopeOneSkeleton R.polytope`, together with a spanning cut-tree
`T_G ≤ G` (`T_G.IsTree`) mapped by `φ : G ≃g M.graph` to `T = T_G.map φ ≤ M.graph` and an isometric
planar edge-unfolding `ι` (`IsPlanarUnfolding R T ι`) that overlaps in the plane (`HasFaceOverlap R
ι`), with every isometric planar edge-unfolding `ι'` of `(R, T)` exhibiting
`HasFaceOverlap R ι'`. -/
theorem every_three_connected_planar_graph_unfolds_with_overlap
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.IsVertexConnected 3) (hplan : G.IsTopologicallyPlanar) :
    ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D) (φ : G ≃g M.graph)
      (R : PolyhedralRealization M) (ψ : G ≃g polytopeOneSkeleton R.polytope)
      (T_G : SimpleGraph V) (T : SimpleGraph M.Vert)
      (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      IsConvexThreePolytope R.polytope ∧
      (∀ u : V, (ψ u : EuclideanSpace ℝ (Fin 3)) = R.v (φ u)) ∧
      T_G ≤ G ∧
      T_G.IsTree ∧
      T_G.map φ = T ∧
      T ≤ M.graph ∧
      T.IsTree ∧
      IsPlanarUnfolding R T ι ∧
      HasFaceOverlap R ι ∧
      ∀ ι' : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        IsPlanarUnfolding R T ι' → HasFaceOverlap R ι' :=
  every_three_connected_kuratowskiPlanar_graph_unfolds_with_overlap G hconn hplan.isKuratowskiPlanar

/-- **Overlapping Unfolding Theorem for Polyhedrally Realizable Graphs**: every polyhedrally
realizable simple graph `G : SimpleGraph V` (`G.IsPolyhedralRealizable`) admits a convex
$3$-polytope realization `R : PolyhedralRealization M` (`ψ : G ≃g polytopeOneSkeleton R.polytope`)
and a spanning cut-tree `T_G ≤ G` (`T = T_G.map φ ≤ M.graph`) whose isometric planar edge-unfolding
overlaps in the plane (`HasFaceOverlap R ι`). -/
theorem every_polyhedral_graph_unfolds_with_overlap {V : Type*} (G : SimpleGraph V)
    (hG : G.IsPolyhedralRealizable) :
    ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D) (φ : G ≃g M.graph)
      (R : PolyhedralRealization M) (ψ : G ≃g polytopeOneSkeleton R.polytope)
      (T_G : SimpleGraph V) (T : SimpleGraph M.Vert)
      (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      IsConvexThreePolytope R.polytope ∧
      (∀ u : V, (ψ u : EuclideanSpace ℝ (Fin 3)) = R.v (φ u)) ∧
      T_G ≤ G ∧
      T_G.IsTree ∧
      T_G.map φ = T ∧
      T ≤ M.graph ∧
      T.IsTree ∧
      IsPlanarUnfolding R T ι ∧
      HasFaceOverlap R ι ∧
      ∀ ι' : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        IsPlanarUnfolding R T ι' → HasFaceOverlap R ι' := by
  have : Finite V := hG.finite
  obtain ⟨hconn, hplan⟩ := hG.isVertexConnected_three_and_isTopologicallyPlanar
  exact every_three_connected_planar_graph_unfolds_with_overlap G hconn hplan

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain non-vacuity witness instantiating `polyhedralMap_can_unfold_with_overlap` on the
canonical $12$-dart tetrahedral map `SimpleGraph.tetrahedronMap`. -/
theorem tetrahedronMap_can_unfold_with_overlap :
    ∃ (R : PolyhedralRealization tetrahedronMap) (T : SimpleGraph tetrahedronMap.Vert)
      (ι : tetrahedronMap.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      T ≤ tetrahedronMap.graph ∧
      T.IsTree ∧
      IsPlanarUnfolding R T ι ∧
      HasFaceOverlap R ι ∧
      ∀ ι' : tetrahedronMap.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        IsPlanarUnfolding R T ι' → HasFaceOverlap R ι' :=
  polyhedralMap_can_unfold_with_overlap tetrahedronMap

/-- Intended-domain non-vacuity witness instantiating
`every_three_connected_planar_graph_unfolds_with_overlap` unconditionally on the complete graph
`completeGraph (Fin 4)`. -/
theorem completeGraph_fin4_unfolds_with_overlap :
    ∃ (D : Type) (_ : Fintype D) (M : PolyhedralMap D)
      (φ : completeGraph (Fin 4) ≃g M.graph)
      (R : PolyhedralRealization M)
      (ψ : completeGraph (Fin 4) ≃g polytopeOneSkeleton R.polytope)
      (T_G : SimpleGraph (Fin 4)) (T : SimpleGraph M.Vert)
      (ι : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      IsConvexThreePolytope R.polytope ∧
      (∀ u : Fin 4, (ψ u : EuclideanSpace ℝ (Fin 3)) = R.v (φ u)) ∧
      T_G ≤ completeGraph (Fin 4) ∧
      T_G.IsTree ∧
      T_G.map φ = T ∧
      T ≤ M.graph ∧
      T.IsTree ∧
      IsPlanarUnfolding R T ι ∧
      HasFaceOverlap R ι ∧
      ∀ ι' : M.Face → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        IsPlanarUnfolding R T ι' → HasFaceOverlap R ι' :=
  every_three_connected_planar_graph_unfolds_with_overlap (completeGraph (Fin 4))
    (tetrahedronMapGraphIso.isVertexConnected_iff.mp tetrahedronMap.vertexConnected_three)
    isStraightLinePlanar_completeGraph_fin4.isTopologicallyPlanar

end MainTheorem

end Papers.arxiv_2212_14721
