module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v1), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.ColoredDigraph
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

/-!
# Enumeration of Paths in Acyclic Colored Digraphs

Main determinant theorem of Sudip Bera, *A matrix for counting paths in acyclic colored digraphs*
(`arXiv:2204.03367`), Stanley's uncolored path-counting theorem (ordered and order-free forms),
non-vacuity witnesses, and the 37-term determinant expansion for `figureOneDigraph`.
-/

namespace Papers.arxiv_2204_03367

@[expose] public section

open Finset
open scoped Matrix

namespace UncoloredDigraph

section UncoloredPaths

variable {V : Type*}

/-- An acyclic digraph on a finite vertex type has finitely many directed walks. -/
theorem finite_arrowWalk [Finite V] {D : _root_.Digraph V} (h : D.IsAcyclic) :
    Finite (Σ u v : V, TauCeti.ArrowWalk D.AdjHom u v) :=
  @TauCeti.finite_paths_of_isAcyclic V ⟨D.AdjHom⟩ _
    (fun u v ↦ inferInstanceAs (Finite (PLift (D.Adj u v))))
    (_root_.Digraph.isAcyclic_iff_quiverIsAcyclic.mp h)

/-- The finite set of all directed walks `i₁ → ... → i_t` (`t ≥ 1`) in a finite acyclic digraph.
-/
noncomputable def pathsFinset (D : _root_.Digraph V) [Finite V] (hD : D.IsAcyclic) :
    Finset (Σ u v : V, TauCeti.ArrowWalk D.AdjHom u v) :=
  have := finite_arrowWalk hD
  (Set.finite_univ : (Set.univ : Set (Σ u v : V, TauCeti.ArrowWalk D.AdjHom u v)).Finite).toFinset

/-- Characterization of `UncoloredDigraph.pathsFinset` as `Set.univ`. -/
lemma pathsFinset_def (D : _root_.Digraph V) [Finite V] (hD : D.IsAcyclic) :
    (pathsFinset D hD : Set (Σ u v : V, TauCeti.ArrowWalk D.AdjHom u v)) = Set.univ := by
  simp [pathsFinset]

@[simp]
theorem mem_pathsFinset (D : _root_.Digraph V) [Finite V] (hD : D.IsAcyclic)
    (p : Σ u v : V, TauCeti.ArrowWalk D.AdjHom u v) : p ∈ pathsFinset D hD := by
  simp [pathsFinset]

/-- The product of vertex weights `x_{k₁} ⋯ x_{k_j}` along an uncolored directed walk. -/
def pathVertexWeight {R : Type*} [CommMonoid R] {D : _root_.Digraph V} (x : V → R)
    (p : Σ u v : V, TauCeti.ArrowWalk D.AdjHom u v) : R :=
  (p.2.2.vertices.map x).prod

/-- Definitional unfolding of `UncoloredDigraph.pathVertexWeight`. -/
lemma pathVertexWeight_def {R : Type*} [CommMonoid R] {D : _root_.Digraph V} (x : V → R)
    (p : Σ u v : V, TauCeti.ArrowWalk D.AdjHom u v) :
    pathVertexWeight x p = (p.2.2.vertices.map x).prod := rfl

@[simp]
theorem pathVertexWeight_nil {R : Type*} [CommMonoid R] {D : _root_.Digraph V} (x : V → R)
    (u : V) :
    pathVertexWeight x (⟨u, u, TauCeti.ArrowWalk.nil u⟩ :
      Σ a b : V, TauCeti.ArrowWalk D.AdjHom a b) = x u := by
  simp [pathVertexWeight_def]

@[simp]
theorem pathVertexWeight_cons {R : Type*} [CommMonoid R] {D : _root_.Digraph V} (x : V → R)
    {u v w : V} (p : TauCeti.ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) :
    pathVertexWeight x ⟨u, w, p.cons e⟩ = pathVertexWeight x ⟨u, v, p⟩ * x w := by
  simp [pathVertexWeight_def]

end UncoloredPaths

end UncoloredDigraph

namespace ColoredDigraph

section AlgebraicMainTheorem

variable {V C R : Type*}

/-- The weighted adjacency matrix `G.adjWeightMatrix x` is upper triangular. -/
theorem isUpperTriangular_adjWeightMatrix [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    (G.adjWeightMatrix x).IsUpperTriangular :=
  fun _ _ hji ↦ adjWeightMatrix_apply_of_le G x hji.le

/-- Every diagonal entry of `G.adjWeightMatrix x` vanishes. -/
theorem adjWeightMatrix_apply_diag [Fintype C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) (i : V) :
    (G.adjWeightMatrix x) i i = 0 :=
  adjWeightMatrix_apply_of_le G x le_rfl

/-- Since `G.adjWeightMatrix x` is strictly upper triangular, its `|V|`-th power is zero. -/
theorem adjWeightMatrix_pow_card_eq_zero [Fintype V] [LinearOrder V]
    [Fintype C] [CommSemiring R] (G : ColoredDigraph V C) (x : V → C → R) :
    (G.adjWeightMatrix x) ^ Fintype.card V = 0 := by
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  exact Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
    (isUpperTriangular_adjWeightMatrix G x) (adjWeightMatrix_apply_diag G x)

/-- The truncated geometric series `∑ m < |V|, (G.adjWeightMatrix x) ^ m` is upper unitriangular.
-/
theorem isUpperUnitriangular_sum_range_adjWeightMatrix_pow
    [Fintype V] [LinearOrder V] [Fintype C] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    (∑ m ∈ Finset.range (Fintype.card V), (G.adjWeightMatrix x) ^ m).IsUpperUnitriangular := by
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  exact Matrix.isUpperUnitriangular_geom_sum_card_of_isUpperTriangular_of_diag_eq_zero
    (isUpperTriangular_adjWeightMatrix G x) (adjWeightMatrix_apply_diag G x)

/-- The truncated geometric series `∑ m < |V|, (G.adjWeightMatrix x) ^ m` has determinant `1`. -/
theorem det_sum_range_adjWeightMatrix_pow
    [Fintype V] [LinearOrder V] [Fintype C] [CommRing R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    (∑ m ∈ Finset.range (Fintype.card V), (G.adjWeightMatrix x) ^ m).det = 1 := by
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  exact (isUpperUnitriangular_sum_range_adjWeightMatrix_pow G x).det_eq_one

/-- The truncated geometric series `∑ m < |V|, (G.adjWeightMatrix x) ^ m` is a left inverse of
`1 - G.adjWeightMatrix x`. -/
theorem sum_range_adjWeightMatrix_pow_mul_one_sub
    [Fintype V] [LinearOrder V] [Fintype C] [CommRing R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    (∑ m ∈ Finset.range (Fintype.card V), (G.adjWeightMatrix x) ^ m) *
      (1 - G.adjWeightMatrix x) = 1 := by
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  rw [geom_sum_mul_neg, adjWeightMatrix_pow_card_eq_zero, sub_zero]

/-- In a topologically ordered colored digraph, the `(u, v)` entry of `(G.adjWeightMatrix x) ^ m`
sums the prefix weights `pathPrefixWeight x p.2.2` over all length-`m` colored walks from `u` to
`v`. -/
theorem adjWeightMatrix_pow_apply_eq_sum
    [Fintype V] [LinearOrder V] [Fintype C] [CommSemiring R]
    {G : ColoredDigraph V C} (hG : G.IsTopologicallyOrdered) (x : V → C → R)
    (m : ℕ) (u v : V) :
    ((G.adjWeightMatrix x) ^ m) u v =
      ∑ p ∈ (G.pathsFinset hG.isAcyclic).filter
        (fun p ↦ p.1 = u ∧ p.2.1 = v ∧ p.2.2.length = m),
        pathPrefixWeight x p.2.2 := by
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  classical
  induction m generalizing v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      have hfilt : (G.pathsFinset hG.isAcyclic).filter
          (fun p ↦ p.1 = u ∧ p.2.1 = u ∧ p.2.2.length = 0) =
          {⟨u, u, TauCeti.ArrowWalk.nil u⟩} := by
        ext ⟨a, b, q⟩
        simp only [Finset.mem_filter, mem_pathsFinset, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2, hl⟩ ↦ by subst h1 h2; cases q with
          | nil => rfl | cons _ _ => simp at hl, fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩⟩
      rw [Matrix.one_apply_eq, hfilt, Finset.sum_singleton, pathPrefixWeight_nil]
    · have hfilt : (G.pathsFinset hG.isAcyclic).filter
          (fun p ↦ p.1 = u ∧ p.2.1 = v ∧ p.2.2.length = 0) = ∅ := by
        ext ⟨a, b, q⟩
        simp only [Finset.mem_filter, mem_pathsFinset, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, rfl, hl⟩; cases q with | nil => exact huv rfl | cons _ _ => simp at hl
      rw [Matrix.one_apply_ne huv, hfilt, Finset.sum_empty]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hstep : ∀ w : V, ((G.adjWeightMatrix x) ^ m) u w * (G.adjWeightMatrix x) w v =
        ∑ q ∈ (G.pathsFinset hG.isAcyclic).filter
          (fun q ↦ q.1 = u ∧ q.2.1 = w ∧ q.2.2.length = m),
          ∑ e : G.AdjHom w v, pathPrefixWeight x q.2.2 * x w e.1 := fun w ↦ by
      rw [ih w, hG.adjWeightMatrix_apply_eq_sum_adjHom x w v, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hstep]
    let S : Finset (Σ w : V, Σ _ : G.ColoredPath, G.AdjHom w v) :=
      (Finset.univ : Finset V).sigma fun w ↦
        ((G.pathsFinset hG.isAcyclic).filter
          (fun q ↦ q.1 = u ∧ q.2.1 = w ∧ q.2.2.length = m)).sigma fun _ ↦
            (Finset.univ : Finset (G.AdjHom w v))
    have hmemS : ∀ {w a w' : V} {q : TauCeti.ArrowWalk G.AdjHom a w'} {e : G.AdjHom w v},
        (⟨w, ⟨a, w', q⟩, e⟩ : Σ w : V, Σ _ : G.ColoredPath, G.AdjHom w v) ∈ S ↔
          a = u ∧ w' = w ∧ q.length = m := by
      intros; simp [S]
    have hsumS :
        (∑ w : V, ∑ q ∈ (G.pathsFinset hG.isAcyclic).filter
          (fun q ↦ q.1 = u ∧ q.2.1 = w ∧ q.2.2.length = m),
          ∑ e : G.AdjHom w v, pathPrefixWeight x q.2.2 * x w e.1) =
          ∑ y ∈ S, pathPrefixWeight x y.2.1.2.2 * x y.1 y.2.2.1 := by
      symm; simp only [S, Finset.sum_sigma]
    rw [hsumS]
    let stepFwd : ∀ y : (Σ w : V, Σ _ : G.ColoredPath, G.AdjHom w v),
        y ∈ S → G.ColoredPath := fun ⟨_, ⟨_, _, q⟩, e⟩ hy ↦
      ⟨u, v, ((hmemS.mp hy).1 ▸ (hmemS.mp hy).2.1 ▸ q).cons e⟩
    let stepBwd : ∀ p : G.ColoredPath,
        p ∈ (G.pathsFinset hG.isAcyclic).filter
          (fun p ↦ p.1 = u ∧ p.2.1 = v ∧ p.2.2.length = m + 1) →
        Σ w : V, Σ _ : G.ColoredPath, G.AdjHom w v := fun ⟨a, _, walk⟩ hp ↦ by
      simp only [Finset.mem_filter, mem_pathsFinset, true_and] at hp
      cases walk with
      | nil => exact False.elim (by simp at hp)
      | cons q e => exact ⟨_, ⟨a, _, q⟩, hp.2.1 ▸ e⟩
    refine Finset.sum_bij' stepFwd stepBwd ?_ ?_ ?_ ?_ ?_
    · rintro ⟨w, ⟨a, w', q⟩, e⟩ hy
      obtain ⟨rfl, rfl, hlen⟩ := hmemS.mp hy; simp [stepFwd, hlen]
    · rintro ⟨a, b, walk⟩ hp
      simp only [Finset.mem_filter, mem_pathsFinset, true_and] at hp
      rcases hp with ⟨ha, rfl, hlen⟩
      cases walk with
      | nil => simp at hlen
      | cons q e => simp [stepBwd, hmemS, ha]; simpa using hlen
    · rintro ⟨w, ⟨a, w', q⟩, e⟩ hy
      obtain ⟨rfl, rfl, _⟩ := hmemS.mp hy; rfl
    · rintro ⟨a, b, walk⟩ hp
      simp only [Finset.mem_filter, mem_pathsFinset, true_and] at hp
      rcases hp with ⟨rfl, rfl, hlen⟩
      cases walk with | nil => simp at hlen | cons _ _ => rfl
    · rintro ⟨w, ⟨a, w', q⟩, e⟩ hy
      obtain ⟨rfl, rfl, _⟩ := hmemS.mp hy; exact (pathPrefixWeight_cons x q e).symm

/-- **Colored path determinant theorem**: for a topologically ordered finite colored digraph `G`
over any commutative ring `R`, the determinant of `G.coloredPathMatrix x` equals `1` plus the sum
of `G.pathWeight x p` over all colored walks `p` in `G`. -/
theorem det_coloredPathMatrix
    {V C R : Type*} [Fintype V] [LinearOrder V] [Fintype C] [CommRing R]
    {G : ColoredDigraph V C} (hG : G.IsTopologicallyOrdered) (x : V → C → R) :
    (G.coloredPathMatrix x).det = 1 + ∑ p ∈ G.pathsFinset hG.isAcyclic, G.pathWeight x p := by
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  let geomSum : Matrix V V R :=
    ∑ m ∈ Finset.range (Fintype.card V), (G.adjWeightMatrix x) ^ m
  have hA : G.coloredPathMatrix x = (1 - G.adjWeightMatrix x) +
      Matrix.replicateCol Unit (rowWeightSum x) * Matrix.replicateRow Unit (fun _ ↦ (1 : R)) :=
    coloredPathMatrix_eq_one_sub_add G x
  have hdet_eq := congrArg Matrix.det (show geomSum * G.coloredPathMatrix x =
      1 + Matrix.replicateCol Unit (geomSum *ᵥ rowWeightSum x) *
        Matrix.replicateRow Unit (fun _ ↦ (1 : R)) by
    rw [hA, mul_add, sum_range_adjWeightMatrix_pow_mul_one_sub G x, ← Matrix.mul_assoc,
      ← Matrix.replicateCol_mulVec])
  rw [Matrix.det_mul, det_sum_range_adjWeightMatrix_pow G x, one_mul,
    Matrix.det_one_add_replicateCol_mul_replicateRow] at hdet_eq
  rw [hdet_eq]; congr 1
  simp only [dotProduct, Matrix.mulVec, one_mul, geomSum, Matrix.sum_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hinner : (∑ m ∈ Finset.range (Fintype.card V), ∑ u : V, ∑ v : V,
      ((G.adjWeightMatrix x) ^ m) u v * rowWeightSum x v) =
      ∑ m ∈ Finset.range (Fintype.card V), ∑ u : V, ∑ v : V,
        ∑ p ∈ (G.pathsFinset hG.isAcyclic).filter
          (fun p ↦ p.1 = u ∧ p.2.1 = v ∧ p.2.2.length = m), G.pathWeight x p := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_
    rw [adjWeightMatrix_pow_apply_eq_sum hG x m u v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ⟨u', v', walk⟩ hp ↦ ?_
    simp only [Finset.mem_filter, mem_pathsFinset, true_and] at hp
    rcases hp with ⟨rfl, rfl, -⟩; rw [pathWeight_mk, rowWeightSum_def]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := G.pathsFinset hG.isAcyclic)
    (t := Finset.range (Fintype.card V) ×ˢ ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)))
    (g := fun p ↦ (p.2.2.length, p.1, p.2.1)) (f := fun p ↦ G.pathWeight x p)
    (fun p _ ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hG.isAcyclic.length_lt_card p.2.2),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
  rw [hinner, ← hfib]; simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p; simp only [Finset.mem_filter, mem_pathsFinset, true_and, Prod.mk.injEq]; tauto

/-- Finite `Fin`-indexed specialization of `det_coloredPathMatrix`. -/
theorem det_coloredPathMatrix_fin {n k : ℕ} {R : Type*} [CommRing R]
    {G : ColoredDigraph (Fin n) (Fin k)} (hG : G.IsTopologicallyOrdered)
    (x : Fin n → Fin k → R) :
    (G.coloredPathMatrix x).det = 1 + ∑ p ∈ G.pathsFinset hG.isAcyclic, G.pathWeight x p :=
  det_coloredPathMatrix hG x

/-- Multivariate integer polynomial specialization of `det_coloredPathMatrix`. -/
theorem det_coloredPathMatrix_mvPolynomial
    {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    {G : ColoredDigraph V C} (hG : G.IsTopologicallyOrdered) :
    (G.coloredPathMatrix
      (fun i c ↦ (MvPolynomial.X (i, c) : MvPolynomial (V × C) ℤ))).det =
      1 + ∑ p ∈ G.pathsFinset hG.isAcyclic,
        G.pathWeight (fun i c ↦ (MvPolynomial.X (i, c) : MvPolynomial (V × C) ℤ)) p :=
  det_coloredPathMatrix hG _

end AlgebraicMainTheorem

section UnorderedAcyclic

variable {V W C : Type*}

/-- Characterization of topological ordering on `G.reindex σ`. -/
theorem isTopologicallyOrdered_reindex_iff [LT W] (G : ColoredDigraph V C) (σ : V ≃ W) :
    (G.reindex σ).IsTopologicallyOrdered ↔
      ∀ ⦃c : C⦄ ⦃u v : V⦄, (G.ofColor c).Adj u v → σ u < σ v := by
  rw [isTopologicallyOrdered_iff]
  refine ⟨fun h c u v hc ↦ ?_, fun h c i j hij ↦ ?_⟩
  · simpa using h ((G.reindex_ofColor_adj σ c (σ u) (σ v)).mpr (by simpa using hc))
  · simpa using h ((G.reindex_ofColor_adj σ c i j).mp hij)

private lemma adjHom_cast_eq {G : ColoredDigraph V C} {a a' b b' : V}
    (ha : a' = a) (hb : b' = b) (e' : G.AdjHom a' b') (e : G.AdjHom a b) (hc : e'.1 = e.1) :
    @Quiver.Hom.cast V ⟨G.AdjHom⟩ a' b' a b ha hb e' = e := by
  subst ha hb; rcases e' with ⟨c', ⟨h'⟩⟩; rcases e with ⟨c, ⟨h⟩⟩; dsimp at hc; subst hc; rfl

private def reindexPrefunctor (G : ColoredDigraph V C) (σ : V ≃ W) :
    @Prefunctor V ⟨G.AdjHom⟩ W ⟨(G.reindex σ).AdjHom⟩ :=
  @Prefunctor.mk V ⟨G.AdjHom⟩ W ⟨(G.reindex σ).AdjHom⟩ σ fun e ↦
    ⟨e.1, ⟨(G.reindex_ofColor_adj σ e.1 _ _).mpr (by simpa using e.2.down)⟩⟩

private def reindexSymmPrefunctor (G : ColoredDigraph V C) (σ : V ≃ W) :
    @Prefunctor W ⟨(G.reindex σ).AdjHom⟩ V ⟨G.AdjHom⟩ :=
  @Prefunctor.mk W ⟨(G.reindex σ).AdjHom⟩ V ⟨G.AdjHom⟩ σ.symm fun e ↦
    ⟨e.1, ⟨(G.reindex_ofColor_adj σ e.1 _ _).mp e.2.down⟩⟩

private lemma coloredPath_cast_eq {G : ColoredDigraph V C} {a a' b b' : V}
    (ha : a' = a) (hb : b' = b) (q : TauCeti.ArrowWalk G.AdjHom a' b') :
    (⟨a', b', q⟩ : G.ColoredPath) = ⟨a, b, @Quiver.Path.cast V ⟨G.AdjHom⟩ a' b' a b ha hb q⟩ := by
  subst ha hb; rfl

private def reindexColoredPathEquiv (G : ColoredDigraph V C) (σ : V ≃ W) :
    G.ColoredPath ≃ (G.reindex σ).ColoredPath where
  toFun p := ⟨σ p.1, σ p.2.1, @Prefunctor.mapPath V ⟨G.AdjHom⟩ W ⟨(G.reindex σ).AdjHom⟩
    (reindexPrefunctor G σ) p.1 p.2.1 p.2.2⟩
  invFun p := ⟨σ.symm p.1, σ.symm p.2.1,
    @Prefunctor.mapPath W ⟨(G.reindex σ).AdjHom⟩ V ⟨G.AdjHom⟩
      (reindexSymmPrefunctor G σ) p.1 p.2.1 p.2.2⟩
  left_inv := fun ⟨u, v, p⟩ ↦ by
    dsimp only [reindexPrefunctor, reindexSymmPrefunctor]
    rw [coloredPath_cast_eq (σ.symm_apply_apply u) (σ.symm_apply_apply v)]; congr 2
    exact @Prefunctor.cast_mapPath_mapPath V W ⟨G.AdjHom⟩ ⟨(G.reindex σ).AdjHom⟩
      (reindexPrefunctor G σ) (reindexSymmPrefunctor G σ)
      σ.symm_apply_apply (fun {a b} e ↦ adjHom_cast_eq _ _ _ _ rfl) u v p
  right_inv := fun ⟨i, j, q⟩ ↦ by
    dsimp only [reindexPrefunctor, reindexSymmPrefunctor]
    rw [coloredPath_cast_eq (σ.apply_symm_apply i) (σ.apply_symm_apply j)]; congr 2
    exact @Prefunctor.cast_mapPath_mapPath W V ⟨(G.reindex σ).AdjHom⟩ ⟨G.AdjHom⟩
      (reindexSymmPrefunctor G σ) (reindexPrefunctor G σ)
      σ.apply_symm_apply (fun {a b} e ↦ adjHom_cast_eq _ _ _ _ rfl) i j q

private theorem pathPrefixWeight_mapPath_reindexPrefunctor {R : Type*} [CommMonoid R]
    (G : ColoredDigraph V C) (σ : V ≃ W) (x : V → C → R) {u v : V}
    (p : TauCeti.ArrowWalk G.AdjHom u v) :
    pathPrefixWeight (fun i c ↦ x (σ.symm i) c)
      (@Prefunctor.mapPath V ⟨G.AdjHom⟩ W ⟨(G.reindex σ).AdjHom⟩
        (reindexPrefunctor G σ) u v p) = pathPrefixWeight x p := by
  induction p with
  | nil => simp [-reindex_def, pathPrefixWeight_nil]
  | @cons b c p e ih =>
    rw [@Prefunctor.mapPath_cons V ⟨G.AdjHom⟩ W ⟨(G.reindex σ).AdjHom⟩,
      pathPrefixWeight_cons, pathPrefixWeight_cons, ih]
    simp [reindexPrefunctor]

/-- For any finite acyclic colored digraph `G` (with no pre-assigned linear order on `V`), there
exists a topological bijection `σ : V ≃ Fin (Fintype.card V)` such that the determinant of the
reindexed colored path matrix equals `1` plus the sum of colored path weights in `G`. -/
theorem IsAcyclic.exists_equiv_fin_det_coloredPathMatrix
    {V C R : Type*} [Fintype V] [Fintype C] [CommRing R]
    {G : ColoredDigraph V C} (hG : G.IsAcyclic) (x : V → C → R) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      (G.reindex σ).IsTopologicallyOrdered ∧
        ((G.reindex σ).coloredPathMatrix (fun i c ↦ x (σ.symm i) c)).det =
          1 + ∑ p ∈ G.pathsFinset hG, G.pathWeight x p := by
  obtain ⟨σ, hσ⟩ := hG.exists_equiv_fin
  refine ⟨σ, (G.isTopologicallyOrdered_reindex_iff σ).mpr hσ, ?_⟩
  rw [det_coloredPathMatrix ((G.isTopologicallyOrdered_reindex_iff σ).mpr hσ)
    (fun i c ↦ x (σ.symm i) c)]
  congr 1; symm
  refine Finset.sum_bij (fun p _ ↦ reindexColoredPathEquiv G σ p)
    (fun _ _ ↦ mem_pathsFinset _ _ _)
    (fun _ _ _ _ h ↦ (reindexColoredPathEquiv G σ).injective h)
    (fun q _ ↦ ⟨(reindexColoredPathEquiv G σ).symm q, mem_pathsFinset _ _ _,
      (reindexColoredPathEquiv G σ).apply_symm_apply q⟩)
    (fun ⟨u, v, p⟩ _ ↦ ?_)
  rw [pathWeight_def, pathWeight_def]
  change pathPrefixWeight x p * ∑ c : C, x v c =
    pathPrefixWeight (fun i c ↦ x (σ.symm i) c) (@Prefunctor.mapPath V ⟨G.AdjHom⟩ _
      ⟨(G.reindex σ).AdjHom⟩ (reindexPrefunctor G σ) u v p) * ∑ c : C, x (σ.symm (σ v)) c
  rw [pathPrefixWeight_mapPath_reindexPrefunctor, σ.symm_apply_apply]

end UnorderedAcyclic

section StanleyCorollary

variable {V : Type*}

private def ofDigraphPrefunctor (D : Digraph V) :
    @Prefunctor V ⟨(ofDigraph D).AdjHom⟩ V ⟨D.AdjHom⟩ :=
  @Prefunctor.mk V ⟨(ofDigraph D).AdjHom⟩ V ⟨D.AdjHom⟩ (fun v ↦ v) fun e ↦
    ⟨by simpa only [ofDigraph_ofColor] using e.2.down⟩

private def ofDigraphSymmPrefunctor (D : Digraph V) :
    @Prefunctor V ⟨D.AdjHom⟩ V ⟨(ofDigraph D).AdjHom⟩ :=
  @Prefunctor.mk V ⟨D.AdjHom⟩ V ⟨(ofDigraph D).AdjHom⟩ (fun v ↦ v) fun e ↦
    ⟨0, ⟨by simpa only [ofDigraph_ofColor] using e.down⟩⟩

private def ofDigraphPathEquiv (D : Digraph V) :
    (ofDigraph D).ColoredPath ≃ Σ u v : V, TauCeti.ArrowWalk D.AdjHom u v where
  toFun p := ⟨p.1, p.2.1, @Prefunctor.mapPath V ⟨(ofDigraph D).AdjHom⟩ V ⟨D.AdjHom⟩
    (ofDigraphPrefunctor D) p.1 p.2.1 p.2.2⟩
  invFun p := ⟨p.1, p.2.1, @Prefunctor.mapPath V ⟨D.AdjHom⟩ V ⟨(ofDigraph D).AdjHom⟩
    (ofDigraphSymmPrefunctor D) p.1 p.2.1 p.2.2⟩
  left_inv := fun ⟨u, v, p⟩ ↦ by
    dsimp only; congr 2; exact @Prefunctor.cast_mapPath_mapPath V V ⟨(ofDigraph D).AdjHom⟩
      ⟨D.AdjHom⟩ (ofDigraphPrefunctor D) (ofDigraphSymmPrefunctor D)
      (fun _ ↦ rfl) (fun {a b} ⟨c, _⟩ ↦ by cases Fin.eq_zero c; rfl) u v p
  right_inv := fun ⟨u, v, p⟩ ↦ by
    dsimp only; congr 2; exact @Prefunctor.cast_mapPath_mapPath V V ⟨D.AdjHom⟩
      ⟨(ofDigraph D).AdjHom⟩ (ofDigraphSymmPrefunctor D) (ofDigraphPrefunctor D)
      (fun _ ↦ rfl) (fun {a b} ⟨_⟩ ↦ rfl) u v p

private theorem pathWeight_ofDigraph_eq {R : Type*} [CommRing R] (D : Digraph V) (x : V → R)
    {u v : V} (p : TauCeti.ArrowWalk (ofDigraph D).AdjHom u v) :
    (ofDigraph D).pathWeight (fun i _ ↦ x i) ⟨u, v, p⟩ =
      UncoloredDigraph.pathVertexWeight x (ofDigraphPathEquiv D ⟨u, v, p⟩) := by
  have hwalk : ∀ {a b : V} (q : TauCeti.ArrowWalk (ofDigraph D).AdjHom a b),
      (ofDigraph D).pathWeight (fun i _ ↦ x i) ⟨a, b, q⟩ = (q.vertices.map x).prod := by
    intro a b q
    induction q with
    | nil => simp
    | @cons b c q e ih =>
      rw [pathWeight_mk, pathPrefixWeight_cons, Finset.sum_const, Finset.card_fin, one_smul]
      simp only [TauCeti.ArrowWalk.vertices, Quiver.Path.vertices_cons, List.concat_eq_append,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      congr 1; simpa [pathWeight_mk, Finset.sum_const, Finset.card_fin, one_smul] using ih
  rw [hwalk p, UncoloredDigraph.pathVertexWeight_def]
  simp only [ofDigraphPathEquiv, Equiv.coe_fn_mk]; congr 2
  exact (TauCeti.ArrowWalk.vertices_mapPath_of_obj_eq_id (ofDigraphPrefunctor D) rfl p).symm

private theorem sum_ofDigraphPathEquiv_eq {R : Type*} [Finite V] [CommRing R] (D : Digraph V)
    (hD : D.IsAcyclic) (hG : (ofDigraph D).IsAcyclic) (x : V → R) :
    ∑ p ∈ (ofDigraph D).pathsFinset hG, (ofDigraph D).pathWeight (fun i _ ↦ x i) p =
      ∑ p ∈ UncoloredDigraph.pathsFinset D hD, UncoloredDigraph.pathVertexWeight x p :=
  Finset.sum_bij (fun p _ ↦ ofDigraphPathEquiv D p)
    (fun _ _ ↦ UncoloredDigraph.mem_pathsFinset _ _ _)
    (fun _ _ _ _ h ↦ (ofDigraphPathEquiv D).injective h)
    (fun q _ ↦ ⟨(ofDigraphPathEquiv D).symm q, mem_pathsFinset _ _ _,
      (ofDigraphPathEquiv D).apply_symm_apply q⟩)
    (fun ⟨_, _, p⟩ _ ↦ pathWeight_ofDigraph_eq D x p)

/-- **Stanley's path enumeration theorem**: for a finite digraph `D` whose arcs are strictly
increasing (`∀ ⦃u v⦄, D.Adj u v → u < v`), the determinant of `stanleyMatrix D x` equals `1` plus
the sum of vertex-weight products `UncoloredDigraph.pathVertexWeight x p` over all directed walks
`p` in `D`. -/
theorem det_stanleyMatrix
    {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]
    {D : Digraph V} (hD : ∀ ⦃u v : V⦄, D.Adj u v → u < v) (x : V → R) :
    (stanleyMatrix D x).det =
      1 + ∑ p ∈ UncoloredDigraph.pathsFinset D
        (Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, hD⟩),
        UncoloredDigraph.pathVertexWeight x p := by
  have hG : (ofDigraph D).IsTopologicallyOrdered :=
    (isTopologicallyOrdered_iff).mpr fun _ _ _ hadj ↦ hD (ofDigraph_ofColor D _ ▸ hadj)
  rw [← coloredPathMatrix_ofDigraph_eq_stanleyMatrix D x,
    det_coloredPathMatrix hG (fun i _ ↦ x i), sum_ofDigraphPathEquiv_eq]

/-- Finite `Fin`-indexed specialization of `det_stanleyMatrix`. -/
theorem det_stanleyMatrix_fin {n : ℕ} {R : Type*} [CommRing R]
    {D : Digraph (Fin n)} (hD : ∀ ⦃u v : Fin n⦄, D.Adj u v → u < v) (x : Fin n → R) :
    (stanleyMatrix D x).det =
      1 + ∑ p ∈ UncoloredDigraph.pathsFinset D
        (Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, hD⟩),
        UncoloredDigraph.pathVertexWeight x p :=
  det_stanleyMatrix hD x

/-- Multivariate integer polynomial specialization of `det_stanleyMatrix`. -/
theorem det_stanleyMatrix_mvPolynomial
    {V : Type*} [Fintype V] [LinearOrder V]
    {D : Digraph V} (hD : ∀ ⦃u v : V⦄, D.Adj u v → u < v) :
    (stanleyMatrix D (fun i ↦ (MvPolynomial.X i : MvPolynomial V ℤ))).det =
      1 + ∑ p ∈ UncoloredDigraph.pathsFinset D
        (Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, hD⟩),
        UncoloredDigraph.pathVertexWeight (fun i ↦ (MvPolynomial.X i : MvPolynomial V ℤ)) p :=
  det_stanleyMatrix hD _

/-- **Order-free Stanley path enumeration theorem**: for any finite acyclic digraph `D` (with no
pre-assigned linear order on `V`), there exists a topological bijection
`σ : V ≃ Fin (Fintype.card V)` such that the determinant of the reindexed Stanley matrix equals `1`
plus the sum of vertex-weight products over all directed walks in `D`. -/
theorem exists_equiv_fin_det_stanleyMatrix
    {V R : Type*} [Fintype V] [CommRing R] {D : Digraph V} (hD : D.IsAcyclic) (x : V → R) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      (∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v) ∧
        (stanleyMatrix ⟨fun i j ↦ D.Adj (σ.symm i) (σ.symm j)⟩ (fun i ↦ x (σ.symm i))).det =
          1 + ∑ p ∈ UncoloredDigraph.pathsFinset D hD, UncoloredDigraph.pathVertexWeight x p := by
  have hG : (ofDigraph D).IsAcyclic := (isAcyclic_ofDigraph_iff D).mpr hD
  obtain ⟨σ, hord, hdet⟩ := hG.exists_equiv_fin_det_coloredPathMatrix (fun i _ ↦ x i)
  refine ⟨σ, fun u v huv ↦ (isTopologicallyOrdered_reindex_iff (ofDigraph D) σ).mp hord
    (c := 0) huv, ?_⟩
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (σ.symm i) (σ.symm j)⟩
  have hre : (ofDigraph D).reindex σ = ofDigraph D' := rfl
  rw [hre, coloredPathMatrix_ofDigraph_eq_stanleyMatrix D' (fun i ↦ x (σ.symm i))] at hdet
  rw [hdet, sum_ofDigraphPathEquiv_eq]

/-- Concrete non-degenerate witness on the 3-vertex path digraph `0 → 1 → 2` verifying
`det_stanleyMatrix`. -/
theorem stanleyMatrix_path3_witness {R : Type*} [CommRing R] (x : Fin 3 → R) :
    let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
    ∃ hD : ∀ ⦃u v : Fin 3⦄, D.Adj u v → u < v,
      (stanleyMatrix D x).det =
        1 + ∑ p ∈ UncoloredDigraph.pathsFinset D
          (Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, hD⟩),
          UncoloredDigraph.pathVertexWeight x p ∧
      (stanleyMatrix D x).det =
        1 + x 0 + x 1 + x 2 + x 0 * x 1 + x 1 * x 2 + x 0 * x 1 * x 2 := by
  intro D
  have hD : ∀ ⦃u v : Fin 3⦄, D.Adj u v → u < v := by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  refine ⟨hD, det_stanleyMatrix hD x, ?_⟩
  rw [Matrix.det_fin_three]; simp only [D, stanleyMatrix_def, Matrix.of_apply]; norm_num; ring

/-- For any singleton color type `C` (`[Unique C]`), the colored path matrix of `G` coincides with
Stanley's uncolored matrix `stanleyMatrix G.toDigraph (fun i ↦ x i default)` (Remark 6). -/
theorem coloredPathMatrix_eq_stanleyMatrix_of_unique
    {V C R : Type*} [Unique C] [LinearOrder V] [CommSemiring R]
    (G : ColoredDigraph V C) (x : V → C → R) :
    G.coloredPathMatrix x = stanleyMatrix G.toDigraph (fun i ↦ x i default) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hadj : G.toDigraph.Adj i j
    · obtain ⟨c, hc⟩ := (toDigraph_adj G i j).mp hadj
      rw [Unique.eq_default c] at hc
      rw [coloredPathMatrix_apply_of_lt_eq_zero x hij (fun c' ↦ Unique.eq_default c' ▸ hc),
        stanleyMatrix_apply_of_lt_of_adj G.toDigraph _ hij hadj]
    · rw [coloredPathMatrix_apply_of_lt G x hij,
        stanleyMatrix_apply_of_lt_of_not_adj G.toDigraph _ hij hadj]
      have hfilt :
          @Finset.filter C (fun c ↦ ¬ (G.ofColor c).Adj i j)
            (Classical.decPred _) Finset.univ = Finset.univ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fun h ↦ hadj ((toDigraph_adj G i j).mpr ⟨c, h⟩)
      rw [hfilt, Fintype.sum_unique]
  · simp
  · simp [hji]

/-- **Remark 6 (singleton-color specialization)**: when the color type `C` has a unique element
(`[Unique C]`), the determinant of `G.coloredPathMatrix x` equals `1` plus the sum of vertex
weights over all directed walks in `G.toDigraph`. -/
theorem det_coloredPathMatrix_unique_color
    {V C R : Type*} [Fintype V] [LinearOrder V] [Unique C] [CommRing R]
    {G : ColoredDigraph V C} (hG : G.IsTopologicallyOrdered) (x : V → C → R) :
    (G.coloredPathMatrix x).det =
      1 + ∑ p ∈ UncoloredDigraph.pathsFinset G.toDigraph hG.isAcyclic,
        UncoloredDigraph.pathVertexWeight (fun i ↦ x i default) p := by
  have hD : ∀ ⦃u v : V⦄, G.toDigraph.Adj u v → u < v :=
    isTopologicallyOrdered_iff_toDigraph.mp hG
  rw [coloredPathMatrix_eq_stanleyMatrix_of_unique, det_stanleyMatrix hD]

end StanleyCorollary

section FigureOneDeterminant

private def fig1Edge01_0 : figureOneDigraph.AdjHom 0 1 := ⟨0, ⟨Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
private def fig1Edge01_1 : figureOneDigraph.AdjHom 0 1 := ⟨1, ⟨Or.inr ⟨rfl, rfl, rfl⟩⟩⟩
private def fig1Edge12_0 : figureOneDigraph.AdjHom 1 2 :=
    ⟨0, ⟨Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩⟩
private def fig1Edge13_0 : figureOneDigraph.AdjHom 1 3 :=
    ⟨0, ⟨Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩⟩

private def figureOnePathOfFin : Fin 12 → figureOneDigraph.ColoredPath
  | 0 => ⟨0, 0, TauCeti.ArrowWalk.nil 0⟩ | 1 => ⟨1, 1, TauCeti.ArrowWalk.nil 1⟩
  | 2 => ⟨2, 2, TauCeti.ArrowWalk.nil 2⟩ | 3 => ⟨3, 3, TauCeti.ArrowWalk.nil 3⟩
  | 4 => ⟨0, 1, (TauCeti.ArrowWalk.nil 0).cons fig1Edge01_0⟩
  | 5 => ⟨0, 1, (TauCeti.ArrowWalk.nil 0).cons fig1Edge01_1⟩
  | 6 => ⟨1, 2, (TauCeti.ArrowWalk.nil 1).cons fig1Edge12_0⟩
  | 7 => ⟨1, 3, (TauCeti.ArrowWalk.nil 1).cons fig1Edge13_0⟩
  | 8 => ⟨0, 2, ((TauCeti.ArrowWalk.nil 0).cons fig1Edge01_0).cons fig1Edge12_0⟩
  | 9 => ⟨0, 2, ((TauCeti.ArrowWalk.nil 0).cons fig1Edge01_1).cons fig1Edge12_0⟩
  | 10 => ⟨0, 3, ((TauCeti.ArrowWalk.nil 0).cons fig1Edge01_0).cons fig1Edge13_0⟩
  | 11 => ⟨0, 3, ((TauCeti.ArrowWalk.nil 0).cons fig1Edge01_1).cons fig1Edge13_0⟩

private def figureOneFinOfWalk :
    ∀ {u v : Fin 4}, TauCeti.ArrowWalk figureOneDigraph.AdjHom u v → Fin 12
  | u, _, .nil _ => ⟨u.1, u.isLt.trans (by decide)⟩
  | u, v, .cons (.nil _) e =>
    if u = 0 ∧ v = 1 ∧ e.1 = 0 then 4 else if u = 0 ∧ v = 1 ∧ e.1 = 1 then 5
    else if u = 1 ∧ v = 2 ∧ e.1 = 0 then 6 else 7
  | _, v, .cons (.cons (.nil _) e₁) _ =>
    if e₁.1 = 0 ∧ v = 2 then 8 else if e₁.1 = 1 ∧ v = 2 then 9
    else if e₁.1 = 0 ∧ v = 3 then 10 else 11
  | _, _, .cons (.cons (.cons _ _) _) _ => 0

private lemma figureOne_walk_to_zero_eq_nil {u : Fin 4}
    (q : TauCeti.ArrowWalk figureOneDigraph.AdjHom u 0) :
    ∃ _ : u = 0,
      HEq q (TauCeti.ArrowWalk.nil 0 : TauCeti.ArrowWalk figureOneDigraph.AdjHom 0 0) := by
  cases q with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons _ e => rcases e with ⟨_, ⟨⟨_, ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, _, h⟩⟩⟩ <;> simp at h

private lemma figureOne_walk_to_one {u : Fin 4}
    (q : TauCeti.ArrowWalk figureOneDigraph.AdjHom u 1) :
    (∃ _ : u = 1,
        HEq q (TauCeti.ArrowWalk.nil 1 : TauCeti.ArrowWalk figureOneDigraph.AdjHom 1 1)) ∨
      (∃ _ : u = 0, HEq q ((TauCeti.ArrowWalk.nil 0 :
        TauCeti.ArrowWalk figureOneDigraph.AdjHom 0 0).cons fig1Edge01_0)) ∨
      (∃ _ : u = 0, HEq q ((TauCeti.ArrowWalk.nil 0 :
        TauCeti.ArrowWalk figureOneDigraph.AdjHom 0 0).cons fig1Edge01_1)) := by
  cases q with
  | nil => exact Or.inl ⟨rfl, HEq.rfl⟩
  | cons q' e' =>
    rcases e' with ⟨c', ⟨⟨rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ | ⟨rfl, rfl, h⟩⟩⟩
    · obtain ⟨rfl, hq'⟩ := figureOne_walk_to_zero_eq_nil q'; cases hq'
      exact Or.inr (Or.inl ⟨rfl, HEq.rfl⟩)
    · simp at h
    · simp at h
    · obtain ⟨rfl, hq'⟩ := figureOne_walk_to_zero_eq_nil q'; cases hq'
      exact Or.inr (Or.inr ⟨rfl, HEq.rfl⟩)

private def figureOnePathEquiv : Fin 12 ≃ figureOneDigraph.ColoredPath where
  toFun := figureOnePathOfFin
  invFun p := figureOneFinOfWalk p.2.2
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨u, v, walk⟩
    cases walk with
    | nil => fin_cases u <;> rfl
    | cons q e =>
      rcases e with ⟨c, ⟨⟨hc, ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨hc, hu, hv⟩⟩⟩
      · subst hc hu hv; obtain ⟨rfl, hq⟩ := figureOne_walk_to_zero_eq_nil q; cases hq; rfl
      · subst hc hu hv
        rcases figureOne_walk_to_one q with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> (cases hq; rfl)
      · subst hc hu hv
        rcases figureOne_walk_to_one q with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;> (cases hq; rfl)
      · subst hc hu hv; obtain ⟨rfl, hq⟩ := figureOne_walk_to_zero_eq_nil q; cases hq; rfl

private theorem sum_figureOnePathEquiv {R : Type*} [AddCommMonoid R]
    (f : figureOneDigraph.ColoredPath → R) :
    ∑ p ∈ figureOneDigraph.pathsFinset figureOneDigraph_isAcyclic, f p =
      ∑ i : Fin 12, f (figureOnePathEquiv i) := by
  symm
  refine Finset.sum_bij (fun i _ ↦ figureOnePathEquiv i) (fun i _ ↦ mem_pathsFinset _ _ _)
    (fun i _ j _ h ↦ figureOnePathEquiv.injective h)
    (fun p _ ↦ ⟨figureOnePathEquiv.symm p, Finset.mem_univ _,
      figureOnePathEquiv.apply_symm_apply p⟩) (fun _ _ ↦ rfl)

/-- There are exactly 12 nonempty colored walks in `figureOneDigraph`. -/
theorem figureOneDigraph_pathsFinset_card :
    (figureOneDigraph.pathsFinset figureOneDigraph_isAcyclic).card = 12 := by
  simpa using sum_figureOnePathEquiv (fun _ ↦ (1 : ℕ))

/-- Exact sum of `figureOneDigraph.pathWeight x` over all 12 nonempty colored walks of
`figureOneDigraph`. -/
theorem figureOneDigraph_sum_pathWeight_eq {R : Type*} [CommRing R] (x : Fin 4 → Fin 3 → R) :
    ∑ p ∈ figureOneDigraph.pathsFinset figureOneDigraph_isAcyclic, figureOneDigraph.pathWeight x p =
      x 0 0 + x 0 1 + x 0 2 + x 1 0 + x 1 1 + x 1 2 +
        x 2 0 + x 2 1 + x 2 2 + x 3 0 + x 3 1 + x 3 2 +
        x 0 0 * x 1 0 + x 0 0 * x 1 1 + x 0 0 * x 1 2 + x 0 1 * x 1 0 +
        x 0 1 * x 1 1 + x 0 1 * x 1 2 + x 1 0 * x 2 0 + x 1 0 * x 2 1 +
        x 1 0 * x 2 2 + x 1 0 * x 3 0 + x 1 0 * x 3 1 + x 1 0 * x 3 2 +
        x 0 0 * x 1 0 * x 2 0 + x 0 0 * x 1 0 * x 2 1 + x 0 0 * x 1 0 * x 2 2 +
        x 0 1 * x 1 0 * x 2 0 + x 0 1 * x 1 0 * x 2 1 + x 0 1 * x 1 0 * x 2 2 +
        x 0 0 * x 1 0 * x 3 0 + x 0 0 * x 1 0 * x 3 1 + x 0 0 * x 1 0 * x 3 2 +
        x 0 1 * x 1 0 * x 3 0 + x 0 1 * x 1 0 * x 3 1 + x 0 1 * x 1 0 * x 3 2 := by
  rw [sum_figureOnePathEquiv]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc, figureOnePathEquiv,
    figureOnePathOfFin, Equiv.coe_fn_mk, pathWeight_mk, pathPrefixWeight_nil,
    pathPrefixWeight_cons, fig1Edge01_0, fig1Edge01_1, fig1Edge12_0, fig1Edge13_0]
  ring

/-- Exact 37-term determinant expansion of `figureOneDigraph.coloredPathMatrix x` over any
commutative ring. -/
theorem figureOneDigraph_det_coloredPathMatrix_eq {R : Type*} [CommRing R]
    (x : Fin 4 → Fin 3 → R) :
    (figureOneDigraph.coloredPathMatrix x).det =
      1 + x 0 0 + x 0 1 + x 0 2 + x 1 0 + x 1 1 + x 1 2 +
        x 2 0 + x 2 1 + x 2 2 + x 3 0 + x 3 1 + x 3 2 +
        x 0 0 * x 1 0 + x 0 0 * x 1 1 + x 0 0 * x 1 2 + x 0 1 * x 1 0 +
        x 0 1 * x 1 1 + x 0 1 * x 1 2 + x 1 0 * x 2 0 + x 1 0 * x 2 1 +
        x 1 0 * x 2 2 + x 1 0 * x 3 0 + x 1 0 * x 3 1 + x 1 0 * x 3 2 +
        x 0 0 * x 1 0 * x 2 0 + x 0 0 * x 1 0 * x 2 1 + x 0 0 * x 1 0 * x 2 2 +
        x 0 1 * x 1 0 * x 2 0 + x 0 1 * x 1 0 * x 2 1 + x 0 1 * x 1 0 * x 2 2 +
        x 0 0 * x 1 0 * x 3 0 + x 0 0 * x 1 0 * x 3 1 + x 0 0 * x 1 0 * x 3 2 +
        x 0 1 * x 1 0 * x 3 0 + x 0 1 * x 1 0 * x 3 1 + x 0 1 * x 1 0 * x 3 2 := by
  rw [det_coloredPathMatrix_fin figureOneDigraph_isTopologicallyOrdered x,
    figureOneDigraph_sum_pathWeight_eq x]; ring

/-- Concrete non-degenerate witness on a 3-vertex, 2-color acyclic colored digraph (`2 →⁰ 0`
and `0 →¹ 1`) that is not topologically ordered under standard `Fin 3` order, verifying
`IsAcyclic.exists_equiv_fin_det_coloredPathMatrix`. -/
theorem nonOrderedAcyclic_det_witness {R : Type*} [CommRing R] (x : Fin 3 → Fin 2 → R) :
    let G : ColoredDigraph (Fin 3) (Fin 2) :=
      ⟨fun c ↦ ⟨fun u v ↦ (c = 0 ∧ u = 2 ∧ v = 0) ∨ (c = 1 ∧ u = 0 ∧ v = 1)⟩⟩
    ¬ G.IsTopologicallyOrdered ∧
    ∃ (hG : G.IsAcyclic) (σ : Fin 3 ≃ Fin (Fintype.card (Fin 3))),
      (G.reindex σ).IsTopologicallyOrdered ∧
      ((G.reindex σ).coloredPathMatrix (fun i c ↦ x (σ.symm i) c)).det =
        1 + ∑ p ∈ G.pathsFinset hG, G.pathWeight x p ∧
      ((G.reindex σ).coloredPathMatrix (fun i c ↦ x (σ.symm i) c)).det =
        1 + (x 0 0 + x 0 1) + (x 1 0 + x 1 1) + (x 2 0 + x 2 1) +
          x 2 0 * (x 0 0 + x 0 1) + x 0 1 * (x 1 0 + x 1 1) +
          x 2 0 * x 0 1 * (x 1 0 + x 1 1) := by
  intro G
  have hnot : ¬ G.IsTopologicallyOrdered :=
    fun h ↦ absurd (h (c := 0) (Or.inl ⟨rfl, rfl, rfl⟩)) (by decide)
  have hG : G.IsAcyclic := by
    rw [isAcyclic_iff, Digraph.isAcyclic_iff_exists_equiv_fin]
    exact ⟨Equiv.addRight (1 : Fin 3),
      by rintro u v ⟨c, (⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩)⟩ <;> decide⟩
  obtain ⟨σ, hord, hdet⟩ := hG.exists_equiv_fin_det_coloredPathMatrix x
  refine ⟨hnot, hG, σ, hord, hdet, ?_⟩
  let e : Fin (Fintype.card (Fin 3)) ≃o Fin 3 := Fin.castOrderIso (Fintype.card_fin 3)
  let eEquiv : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := e.toEquiv
  have hord' := (isTopologicallyOrdered_reindex_iff G σ).mp hord
  have h20 : (e (σ 2) : ℕ) < e (σ 0) := hord' (c := 0) (Or.inl ⟨rfl, rfl, rfl⟩)
  have h01 : (e (σ 0) : ℕ) < e (σ 1) := hord' (c := 1) (Or.inr ⟨rfl, rfl, rfl⟩)
  have hs0 : σ.symm (eEquiv.symm 0) = 2 := by
    rw [← (Fin.ext (by omega) : e (σ 2) = 0)]; exact σ.symm_apply_apply 2
  have hs1 : σ.symm (eEquiv.symm 1) = 0 := by
    rw [← (Fin.ext (by omega) : e (σ 0) = 1)]; exact σ.symm_apply_apply 0
  have hs2 : σ.symm (eEquiv.symm 2) = 1 := by
    rw [← (Fin.ext (by omega) : e (σ 1) = 2)]; exact σ.symm_apply_apply 1
  have hlt01 : eEquiv.symm 0 < eEquiv.symm 1 := e.symm.lt_iff_lt.mpr (by decide)
  have hlt12 : eEquiv.symm 1 < eEquiv.symm 2 := e.symm.lt_iff_lt.mpr (by decide)
  rw [← Matrix.det_reindex_self eEquiv, Matrix.det_fin_three]
  simp only [G, Matrix.reindex_apply, Matrix.submatrix_apply, coloredPathMatrix_def, reindex_def,
    Matrix.of_apply, Finset.sum_filter, Fin.sum_univ_two, hs0, hs1, hs2, hlt01, hlt12]
  norm_num; ring

end FigureOneDeterminant

end ColoredDigraph

end

end Papers.arxiv_2204_03367
