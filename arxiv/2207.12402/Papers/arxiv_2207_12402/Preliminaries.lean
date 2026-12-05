module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, Vinayak Gupta, "Moore-Penrose
   inverse of distance Laplacians of trees are Z matrices", arXiv:2207.12402,
   https://arxiv.org/abs/2207.12402. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Data.Finset.Piecewise
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Preliminaries and Determinant Reformulation

This module formalizes the foundational graph-theoretic and matrix-analytic preliminaries and the
determinant reformulation for the Moore–Penrose inverse of the weighted distance Laplacian of a
tree, under standard Lean axioms.

## Main declarations

- **Tree paths and weighted geodesic distances**: `treePath`, `isPath_treePath`,
  `treePath_eq_of_isPath`, `treePath_self`, `treePath_reverse`, `mem_support_treePath_comm`,
  `weightedDist_eq_treePath_weight`, `weightedDist_pos_of_ne`, `weightedDist_triangle`,
  `mem_treePath_iff_weightedDist_eq_add`, `weightedDist_eq_add_of_mem_treePath`.
- **Weighted distance matrix, transmission, distance Laplacian, and conductance Laplacian**:
  `weightedDistMatrix`, `weightedTransmission`, `weightedTransmissionMatrix`,
  `weightedDistLapMatrix`, unit-weight bridges `weightedDist_one_eq_dist`,
  `weightedDistMatrix_one_eq_distanceMatrix`, `weightedTransmission_one_eq_transmission`,
  `weightedDistLapMatrix_one_eq_distLapMatrix`, reciprocal conductance `invEdgeWeight`,
  `treeConductanceLapMatrix`, and `treeConductanceLapMatrix_one_eq_lapMatrix`.
- **Resistance identity, block determinant factorization, and matrix determinant lemma**:
  `weightedDist_eq_pinv_treeConductanceLapMatrix`,
  `dotProduct_weightedDistMatrix_mulVec_eq_neg_two_pinv`,
  `dotProduct_weightedDistMatrix_mulVec_neg`, `partSigmaEquiv`, `partPermMatrix`,
  `det_eq_prod_of_blockLowerTriangular`, `det_eq_prod_of_blockUpperTriangular`,
  `det_eq_prod_of_blockDiagonal`, flat-subset variants
  `det_submatrix_eq_prod_of_blockLowerTriangular`,
  `det_submatrix_eq_prod_of_blockUpperTriangular`, `det_submatrix_eq_prod_of_blockDiagonal`,
  and `det_add_vecMulVec_adjugate`.
- **Common properties of Laplacians and distance Laplacians**:
  `posSemidef_weightedDistLapMatrix`, `rowSum_weightedDistLapMatrix_eq_zero`,
  `rank_weightedDistLapMatrix`, `isZMatrix_weightedDistLapMatrix`, and counterparts for
  `treeConductanceLapMatrix` and `SimpleGraph.lapMatrix`.
- **Shifted distance Laplacian and determinant reformulation**:
  `allOnesMat`, `shiftedDistLapMatrix`, `distLapCofactor`,
  `adjugate_weightedDistLapMatrix_eq_smul_allOnesMat`, `cofactor_weightedDistLapMatrix_apply`,
  `distLapCofactor_pos`, `posDef_shiftedDistLapMatrix`, `isUnit_shiftedDistLapMatrix`,
  `inv_shiftedDistLapMatrix`, `det_shiftedDistLapMatrix`, `RemVertices`, `deletedSubmatrix`,
  `det_deletedSubmatrix`, `isUnit_deletedSubmatrix`,
  `pinv_weightedDistLapMatrix_apply_eq_quadratic`, `reformulationMatrix`,
  `reformulationMatrix_diag_pos`, `reformulationSubmatrix`,
  `pinv_weightedDistLapMatrix_eq_neg_det_reformulationMatrix`, and
  `pinv_weightedDistLapMatrix_nonpos_iff_det_reformulationMatrix_nonneg`.

## Source correspondence

Corresponds to `arXiv:2207.12402` (`main.tex`, lines 93–408):
- Section 1 properties `(i)`–`(iv)`:
  `posSemidef_weightedDistLapMatrix`, `rowSum_weightedDistLapMatrix_eq_zero`,
  `rank_weightedDistLapMatrix`, `isZMatrix_weightedDistLapMatrix`, and corresponding lemmas for
  `treeConductanceLapMatrix` and `SimpleGraph.lapMatrix`.
- Section 2.2 `(P1)`: `weightedDist_eq_pinv_treeConductanceLapMatrix`,
  `dotProduct_weightedDistMatrix_mulVec_eq_neg_two_pinv`,
  `dotProduct_weightedDistMatrix_mulVec_neg`.
- Section 2.2 `(P2)`: `weightedDist_triangle`, `mem_treePath_iff_weightedDist_eq_add`.
- Section 2.2 `(P3)`: `partSigmaEquiv`, `partPermMatrix`, `det_eq_prod_of_blockLowerTriangular`,
  `det_eq_prod_of_blockUpperTriangular`, `det_eq_prod_of_blockDiagonal`, and `det_submatrix_eq_*`.
- Section 2.2 `(P4)`: `det_add_vecMulVec_adjugate`.
- Section 3.1 Lemma : `posSemidef_weightedDistLapMatrix`, `rank_weightedDistLapMatrix`,
  `posDef_shiftedDistLapMatrix`, `inv_shiftedDistLapMatrix`, `det_shiftedDistLapMatrix`,
  `det_deletedSubmatrix`, `pinv_weightedDistLapMatrix_apply_eq_quadratic`.
- Section 3.1 Definition : `reformulationMatrix`, `reformulationMatrix_diag_pos`,
  `reformulationSubmatrix`.
- Section 3.1 Lemma :
  `pinv_weightedDistLapMatrix_eq_neg_det_reformulationMatrix`,
  `pinv_weightedDistLapMatrix_nonpos_iff_det_reformulationMatrix_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

open Function
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_12402

/-! ### 1. Tree Paths and Weighted Geodesic Distances -/

section TreePaths
variable {V : Type*} {T : SimpleGraph V}
/-- The unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose
theorem treePath_def (hT : T.IsTree) (u v : V) :
    treePath hT u v = (hT.existsUnique_path u v).choose := rfl
/-- The walk `treePath hT u v` is a simple path. -/
theorem isPath_treePath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1
/-- Any simple path between `u` and `v` in a tree `T` coincides with `treePath hT u v`. -/
theorem treePath_eq_of_isPath (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    treePath hT u v = p := ((hT.existsUnique_path u v).choose_spec.2 p hp).symm
/-- The tree path from a vertex to itself is the empty walk. -/
@[simp, grind =] theorem treePath_self (hT : T.IsTree) (u : V) : treePath hT u u = .nil :=
  treePath_eq_of_isPath hT SimpleGraph.Walk.IsPath.nil
/-- Reversing `treePath hT u v` yields `treePath hT v u`. -/
theorem treePath_reverse (hT : T.IsTree) (u v : V) :
    (treePath hT u v).reverse = treePath hT v u :=
  (treePath_eq_of_isPath hT (isPath_treePath hT u v).reverse).symm
/-- Support membership in `treePath` is symmetric in the endpoints. -/
theorem mem_support_treePath_comm (hT : T.IsTree) (u v z : V) :
    z ∈ (treePath hT u v).support ↔ z ∈ (treePath hT v u).support := by
  rw [← treePath_reverse hT u v, SimpleGraph.Walk.support_reverse, List.mem_reverse]
private lemma weight_dropUntil_le_aux [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    (p.dropUntil z hz).weight w ≤ p.weight w := by
  have hsplit := congrArg (SimpleGraph.Walk.weight w) (p.take_spec hz)
  rw [SimpleGraph.Walk.weight_append] at hsplit; linarith [(p.takeUntil z hz).weight_nonneg hw]
private lemma bypass_weight_eq_iff_isPath [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {u v : V} (p : G.Walk u v) :
    p.bypass.weight w = p.weight w ↔ p.IsPath := by
  refine ⟨?_, fun hp ↦ by rw [hp.bypass_eq_self]⟩
  induction p with
  | nil => intro _; exact SimpleGraph.Walk.IsPath.nil
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.bypass, SimpleGraph.Walk.weight_cons]; split_ifs with hs
    · intro heq
      have h1 := weight_dropUntil_le_aux (fun _ _ h ↦ hw.nonneg h) q.bypass hs
      linarith [q.weight_bypass_le fun _ _ h ↦ hw.nonneg h, hw.pos hab]
    · rw [SimpleGraph.Walk.weight_cons]; intro heq
      have hq : q.IsPath := ih (by linarith)
      exact (SimpleGraph.Walk.cons_isPath_iff hab q).mpr ⟨hq, by rwa [hq.bypass_eq_self] at hs⟩
/-- On a tree with positive symmetric edge weights, the weighted walk distance equals the weight of
the unique geodesic path `treePath hT u v`. -/
theorem weightedDist_eq_treePath_weight {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (u v : V) : T.weightedDist w u v = (treePath hT u v).weight w := by
  classical
  refine le_antisymm (T.weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h) (treePath hT u v))
    (le_csInf ⟨(treePath hT u v).weight w, treePath hT u v, rfl⟩ ?_)
  rintro _ ⟨p, rfl⟩; rw [treePath_eq_of_isPath hT p.bypass_isPath]
  exact p.weight_bypass_le fun _ _ h ↦ hw.nonneg h
/-- Distinct vertices in a weighted tree with positive edge weights have strictly positive weighted
distance. -/
theorem weightedDist_pos_of_ne {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {u v : V} (huv : u ≠ v) : 0 < T.weightedDist w u v := by
  rw [weightedDist_eq_treePath_weight hT hw u v]
  exact SimpleGraph.Walk.weight_pos_of_ne (fun _ _ h ↦ hw.pos h) huv (treePath hT u v)
/-- Triangle inequality for weighted geodesic distance on a tree. -/
theorem weightedDist_triangle {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    (i j k : V) : T.weightedDist w i k ≤ T.weightedDist w i j + T.weightedDist w j k :=
  SimpleGraph.weightedDist_triangle hT.connected (fun _ _ h ↦ hw.nonneg h) i j k
/-- A vertex `z` lies on the unique path between `u` and `v` in a weighted tree if and only if
weighted distance splits additively through `z`. -/
theorem mem_treePath_iff_weightedDist_eq_add {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (u v z : V) :
    z ∈ (treePath hT u v).support ↔
      T.weightedDist w u v = T.weightedDist w u z + T.weightedDist w z v := by
  classical
  simp only [weightedDist_eq_treePath_weight hT hw]; refine ⟨fun hz ↦ ?_, fun hadd ↦ ?_⟩
  · have hp := isPath_treePath hT u v
    have hsplit := congrArg (SimpleGraph.Walk.weight w) ((treePath hT u v).take_spec hz)
    rw [SimpleGraph.Walk.weight_append, ← treePath_eq_of_isPath hT (hp.takeUntil hz),
      ← treePath_eq_of_isPath hT (hp.dropUntil hz)] at hsplit
    exact hsplit.symm
  · let q : T.Walk u v := (treePath hT u z).append (treePath hT z v)
    have hbyp : q.bypass.weight w = q.weight w := by
      rw [← treePath_eq_of_isPath hT q.bypass_isPath, hadd, SimpleGraph.Walk.weight_append]
    rw [treePath_eq_of_isPath hT ((bypass_weight_eq_iff_isPath hw q).mp hbyp),
      SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr (SimpleGraph.Walk.start_mem_support _)
/-- Geodesic additivity along `treePath`: if `z` lies on `treePath hT u v`, then
`d(u, v) = d(u, z) + d(z, v)`. -/
theorem weightedDist_eq_add_of_mem_treePath {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {u v z : V} (hz : z ∈ (treePath hT u v).support) :
    T.weightedDist w u v = T.weightedDist w u z + T.weightedDist w z v :=
  (mem_treePath_iff_weightedDist_eq_add hT hw u v z).mp hz

end TreePaths

/-! ### 2. Weighted Distance Matrix, Transmission, Distance Laplacian, and Unweighted Bridges -/

section WeightedDistanceLaplacian

/-- All-pairs weighted distance matrix of a graph `T` with `0` forced along the diagonal. -/
noncomputable def weightedDistMatrix {V : Type*} (T : SimpleGraph V) (w : V → V → ℝ) :
    Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦ if i = j then 0 else T.weightedDist w i j
theorem weightedDistMatrix_def {V : Type*} [DecidableEq V] (T : SimpleGraph V) (w : V → V → ℝ) :
    weightedDistMatrix T w = Matrix.of fun i j ↦ if i = j then 0 else T.weightedDist w i j := by
  ext i j; simp only [weightedDistMatrix, Matrix.of_apply]; split_ifs <;> rfl
@[simp, grind =] theorem weightedDistMatrix_self {V : Type*} (T : SimpleGraph V) (w : V → V → ℝ)
    (i : V) : weightedDistMatrix T w i i = 0 := by classical simp [weightedDistMatrix]
theorem weightedDistMatrix_of_ne {V : Type*} (T : SimpleGraph V) (w : V → V → ℝ) {i j : V}
    (hij : i ≠ j) : weightedDistMatrix T w i j = T.weightedDist w i j := by
  classical simp [weightedDistMatrix, hij]
/-- Under positive symmetric edge weights, `weightedDistMatrix T w i j = T.weightedDist w i j`. -/
theorem weightedDistMatrix_eq_weightedDist {V : Type*} {T : SimpleGraph V} {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (i j : V) : weightedDistMatrix T w i j = T.weightedDist w i j := by
  by_cases hij : i = j
  · subst hij; rw [weightedDistMatrix_self, T.weightedDist_self (fun _ _ h ↦ hw.nonneg h)]
  · exact weightedDistMatrix_of_ne T w hij
theorem isSymm_weightedDistMatrix {V : Type*} {T : SimpleGraph V} {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) : (weightedDistMatrix T w).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, weightedDistMatrix_eq_weightedDist hw,
    weightedDistMatrix_eq_weightedDist hw, T.weightedDist_symm hw.symm]
/-- Weighted vertex transmission `η_i = ∑_j D_{i, j}` of vertex `i`. -/
noncomputable def weightedTransmission {V : Type*} [Fintype V] (T : SimpleGraph V)
    (w : V → V → ℝ) (i : V) : ℝ := ∑ j : V, weightedDistMatrix T w i j
theorem weightedTransmission_def {V : Type*} [Fintype V] (T : SimpleGraph V) (w : V → V → ℝ)
    (i : V) : weightedTransmission T w i = ∑ j : V, weightedDistMatrix T w i j := rfl
theorem weightedTransmission_eq_sum_weightedDist {V : Type*} [Fintype V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) (i : V) :
    weightedTransmission T w i = ∑ j : V, T.weightedDist w i j :=
  Finset.sum_congr rfl fun j _ ↦ weightedDistMatrix_eq_weightedDist hw i j
/-- Diagonal matrix `Δ = diag(η_1, …, η_n)` of weighted vertex transmissions. -/
noncomputable def weightedTransmissionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (weightedTransmission T w)
theorem weightedTransmissionMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) :
    weightedTransmissionMatrix T w = Matrix.diagonal (weightedTransmission T w) := rfl
@[simp, grind =] theorem weightedTransmissionMatrix_apply_self {V : Type*} [Fintype V]
    [DecidableEq V] (T : SimpleGraph V) (w : V → V → ℝ) (i : V) :
    weightedTransmissionMatrix T w i i = weightedTransmission T w i := by
  simp [weightedTransmissionMatrix_def]
@[simp, grind =] theorem weightedTransmissionMatrix_apply_of_ne {V : Type*} [Fintype V]
    [DecidableEq V] (T : SimpleGraph V) (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    weightedTransmissionMatrix T w i j = 0 := by simp [weightedTransmissionMatrix_def, hij]
/-- Weighted distance Laplacian matrix `L_D = Δ - D` of `T`. -/
noncomputable def weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) : Matrix V V ℝ :=
  weightedTransmissionMatrix T w - weightedDistMatrix T w
theorem weightedDistLapMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) :
    weightedDistLapMatrix T w = weightedTransmissionMatrix T w - weightedDistMatrix T w := rfl
@[simp, grind =] theorem weightedDistLapMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (i : V) :
    weightedDistLapMatrix T w i i = weightedTransmission T w i := by
  simp [weightedDistLapMatrix_def]
@[simp, grind =] theorem weightedDistLapMatrix_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    weightedDistLapMatrix T w i j = -T.weightedDist w i j := by
  simp [weightedDistLapMatrix_def, hij, weightedDistMatrix_of_ne T w hij]
theorem isSymm_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) : (weightedDistLapMatrix T w).IsSymm :=
  (Matrix.isSymm_diagonal _).sub (isSymm_weightedDistMatrix hw)
theorem isHermitian_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_weightedDistLapMatrix hw
private lemma walk_weight_one {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.weight (fun _ _ ↦ (1 : ℝ)) = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ q ih =>
    rw [SimpleGraph.Walk.weight_cons, ih, SimpleGraph.Walk.length_cons, Nat.cast_add,
      Nat.cast_one, add_comm]
/-- At unit edge weight `1`, `weightedDist` coincides with `(T.dist u v : ℝ)`. -/
theorem weightedDist_one_eq_dist {V : Type*} (T : SimpleGraph V) (u v : V) :
    T.weightedDist (fun _ _ ↦ 1) u v = (T.dist u v : ℝ) := by
  by_cases hreach : T.Reachable u v
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    refine le_antisymm
      ((T.weightedDist_le_weight (fun _ _ _ ↦ zero_le_one) p).trans_eq
        (by rw [walk_weight_one, hp]))
      (le_csInf ⟨p.weight (fun _ _ ↦ 1), p, rfl⟩ ?_)
    rintro _ ⟨q, rfl⟩; rw [walk_weight_one]; exact Nat.cast_le.mpr (T.dist_le q)
  · have hemp : {r : ℝ | ∃ p : T.Walk u v, p.weight (fun _ _ ↦ 1) = r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩; exact hreach ⟨p⟩
    rw [SimpleGraph.weightedDist_def, hemp, Real.sInf_empty,
      SimpleGraph.dist_eq_zero_of_not_reachable hreach, Nat.cast_zero]
/-- At unit edge weight `1`, `weightedDistMatrix` equals `T.distanceMatrix ℝ`. -/
theorem weightedDistMatrix_one_eq_distanceMatrix {V : Type*} (T : SimpleGraph V) :
    weightedDistMatrix T (fun _ _ ↦ 1) = T.distanceMatrix ℝ := by
  ext i j
  rw [weightedDistMatrix_eq_weightedDist (T.isPosEdgeWeight_const one_pos),
    SimpleGraph.distanceMatrix_apply, weightedDist_one_eq_dist]
/-- At unit edge weight `1`, `weightedTransmission` equals `(T.transmission i : ℝ)`. -/
theorem weightedTransmission_one_eq_transmission {V : Type*} [Fintype V] (T : SimpleGraph V)
    (i : V) : weightedTransmission T (fun _ _ ↦ 1) i = (T.transmission i : ℝ) := by
  rw [weightedTransmission_def, weightedDistMatrix_one_eq_distanceMatrix,
    SimpleGraph.transmission_def, Nat.cast_sum]; rfl
/-- At unit edge weight `1`, `weightedDistLapMatrix` equals `T.distLapMatrix ℝ`. -/
theorem weightedDistLapMatrix_one_eq_distLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) : weightedDistLapMatrix T (fun _ _ ↦ 1) = T.distLapMatrix ℝ := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [weightedDistLapMatrix_apply_self, SimpleGraph.distLapMatrix_apply_self,
      weightedTransmission_one_eq_transmission]
  · rw [weightedDistLapMatrix_apply_of_ne T _ hij, SimpleGraph.distLapMatrix_apply_of_ne T ℝ hij,
      weightedDist_one_eq_dist]
/-- Reciprocal conductance weight `(w i j)⁻¹` associated with edge resistances `w`. -/
noncomputable def invEdgeWeight {V : Type*} (w : V → V → ℝ) (i j : V) : ℝ := (w i j)⁻¹
theorem invEdgeWeight_def {V : Type*} (w : V → V → ℝ) (i j : V) :
    invEdgeWeight w i j = (w i j)⁻¹ := rfl
@[simp, grind =] theorem invEdgeWeight_apply {V : Type*} (w : V → V → ℝ) (i j : V) :
    invEdgeWeight w i j = (w i j)⁻¹ := rfl
theorem isPosEdgeWeight_invEdgeWeight {V : Type*} {T : SimpleGraph V} {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) : T.IsPosEdgeWeight (invEdgeWeight w) :=
  ⟨fun _ _ hadj ↦ inv_pos.mpr (hw.pos hadj), fun i j ↦ congrArg Inv.inv (hw.symm i j)⟩
/-- Conductance Laplacian matrix `T.weightedLapMatrix (invEdgeWeight w)` of `(T, w)`. -/
noncomputable def treeConductanceLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) : Matrix V V ℝ := T.weightedLapMatrix (invEdgeWeight w)
theorem treeConductanceLapMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) :
    treeConductanceLapMatrix T w = T.weightedLapMatrix (invEdgeWeight w) := rfl
/-- At unit edge weight `1`, `treeConductanceLapMatrix` coincides with `T.lapMatrix ℝ`. -/
theorem treeConductanceLapMatrix_one_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    treeConductanceLapMatrix T (fun _ _ ↦ 1) = T.lapMatrix ℝ := by
  ext i j
  rw [treeConductanceLapMatrix_def, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix]
  by_cases hij : i = j
  · subst hij
    rw [SimpleGraph.weightedLapMatrix_apply_same, Matrix.diagonal_apply_eq,
      SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj,
      show (if T.Adj i i then (1 : ℝ) else 0) = 0 by simp, sub_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hki : T.Adj k i <;>
        [simp [hki, hki.symm]; simp [hki, show ¬T.Adj i k from fun h ↦ hki h.symm]]
  · rw [SimpleGraph.weightedLapMatrix_apply_of_ne T _ hij, Matrix.diagonal_apply_ne _ hij,
      SimpleGraph.adjMatrix_apply, zero_sub]
    split_ifs <;> simp

end WeightedDistanceLaplacian

/-! ### 3. Resistance Identity, Block Determinant Factorization, and Matrix Determinant Lemma -/

section BasicResultsAndProperties

private lemma pinv_isSymm_of_isSymm {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) : M.pinv.IsSymm := by
  have hH : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM
  have hp : M.pinvᴴ = M.pinv := by rw [← Matrix.pinv_conjTranspose, hH.eq]
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
private lemma mul_pinv_comm_of_isSymm {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsSymm) : M * M.pinv = M.pinv * M := by
  have h1 : (M * M.pinv)ᵀ = M * M.pinv := by
    have hH := Matrix.isHermitian_mul_pinv M
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  rw [← h1, Matrix.transpose_mul, (pinv_isSymm_of_isSymm hM).eq, hM.eq]
private lemma rank_and_mul_pinv_of_ker_const {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsSymm)
    (hker : ∀ x : V → ℝ, M *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ i, x i = c) :
    M.rank = Fintype.card V - 1 ∧
      M * M.pinv = 1 - ((1 : ℝ) / (Fintype.card V : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  let v₀ : V := Classical.arbitrary V
  let f : ℝ →ₗ[ℝ] LinearMap.ker M.mulVecLin :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, LinearMap.mem_ker.mpr ((hker _).mpr ⟨c, fun _ ↦ rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective f := ⟨fun a b hab ↦ congrFun (congrArg Subtype.val hab) v₀,
    fun ⟨x, hx⟩ ↦ let ⟨c, hc⟩ := (hker x).mp (LinearMap.mem_ker.mp hx)
      ⟨c, Subtype.ext (funext fun i ↦ (hc i).symm)⟩⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
    rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_self]
  have hrn := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card ℝ, hker_dim] at hrn
  have hrank : M.rank = Fintype.card V - 1 := by change M.rank + 1 = Fintype.card V at hrn; omega
  refine ⟨hrank, ?_⟩
  let lsum : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ i : V, y i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c y ↦ by simp [Finset.mul_sum] }
  have hlsum_surj : Function.Surjective lsum := fun r ↦
    ⟨Pi.single v₀ r, by simp [lsum, Pi.single_apply]⟩
  have hlsum_rn := lsum.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card ℝ, LinearMap.range_eq_top.mpr hlsum_surj,
    finrank_top, Module.finrank_self] at hlsum_rn
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker lsum := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
    have hdot : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq,
        (hker _).mpr ⟨1, fun _ ↦ rfl⟩, zero_dotProduct]
    simpa [lsum, dotProduct] using hdot
  have hrange_eq : LinearMap.range M.mulVecLin = LinearMap.ker lsum :=
    Submodule.eq_of_le_of_finrank_eq hle (by change M.rank = _; omega)
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Matrix.mulVec_injective; funext x
  set avg : ℝ := (∑ i : V, x i) / n
  let y : V → ℝ := fun i ↦ x i - avg
  let z : V → ℝ := fun _ ↦ avg
  have hx : x = y + z := funext fun i ↦ (sub_add_cancel (x i) avg).symm
  have hysum : ∑ i : V, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
    field_simp [hn_ne]; ring
  obtain ⟨u, hu⟩ : ∃ u : V → ℝ, M *ᵥ u = y := by
    have hy_mem : y ∈ LinearMap.range M.mulVecLin := by
      rw [hrange_eq, LinearMap.mem_ker]; exact hysum
    exact hy_mem
  have hPy : (M * M.pinv) *ᵥ y = y := by rw [← hu, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  have hPz : (M * M.pinv) *ᵥ z = 0 := by
    rw [mul_pinv_comm_of_isSymm hM, ← Matrix.mulVec_mulVec,
      (hker z).mpr ⟨avg, fun _ ↦ rfl⟩, Matrix.mulVec_zero]
  let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hJy : J *ᵥ y = 0 := funext fun i ↦ by simpa [J, Matrix.mulVec, dotProduct] using hysum
  have hJz : ((1 : ℝ) / n) • (J *ᵥ z) = z := funext fun i ↦ by
    simp only [J, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, z,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    change 1 / n * (n * avg) = avg; field_simp [hn_ne]
  rw [hx, Matrix.mulVec_add, hPy, hPz, add_zero, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_add, hJy, zero_add, hJz]
  ext i; simp [y, z]
private lemma treeConductanceLapMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    (f : V → ℝ) (x : V) :
    (treeConductanceLapMatrix T w *ᵥ f) x =
      ∑ y : V, if T.Adj x y then (w x y)⁻¹ * (f x - f y) else 0 := by
  rw [treeConductanceLapMatrix_def, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x), SimpleGraph.weightedLapMatrix_apply_same]
  have hdiag : (∑ k : V, if T.Adj k x then invEdgeWeight w k x else 0) * f x =
      ∑ y ∈ Finset.univ.erase x, if T.Adj x y then (w x y)⁻¹ * f x else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      show (if T.Adj x x then invEdgeWeight w x x else 0) = 0 by simp, zero_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases hyx : T.Adj y x <;>
        [simp [hyx, hyx.symm, hw.symm y x]; simp [hyx, show ¬T.Adj x y from fun h ↦ hyx h.symm]]
  have hoff : (∑ y ∈ Finset.univ.erase x,
        T.weightedLapMatrix (invEdgeWeight w) x y * f y) =
      ∑ y ∈ Finset.univ.erase x, if T.Adj x y then -((w x y)⁻¹ * f y) else 0 :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne T _ (Finset.ne_of_mem_erase hy).symm,
        invEdgeWeight_apply]; split_ifs <;> ring
  rw [hdiag, hoff, ← Finset.sum_add_distrib]; symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    show (if T.Adj x x then (w x x)⁻¹ * (f x - f x) else 0) = 0 by simp, zero_add]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
private lemma two_mul_dotProduct_treeConductanceLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    (f : V → ℝ) :
    2 * (f ⬝ᵥ (treeConductanceLapMatrix T w *ᵥ f)) =
      ∑ x : V, ∑ y : V, if T.Adj x y then (w x y)⁻¹ * (f x - f y) ^ 2 else 0 := by
  have hdot : f ⬝ᵥ (treeConductanceLapMatrix T w *ᵥ f) =
      ∑ x : V, ∑ y : V, if T.Adj x y then (w x y)⁻¹ * (f x * (f x - f y)) else 0 := by
    simp only [dotProduct, treeConductanceLapMatrix_mulVec_apply hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  rw [two_mul, hdot]; conv_lhs => enter [2]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hadj : T.Adj x y
  · simp only [hadj, hadj.symm, ↓reduceIte, hw.symm y x]; ring
  · simp [hadj, show ¬T.Adj y x from fun h ↦ hadj h.symm]
private lemma bapat_tree_mulVec_dist {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) (u x : V) :
    let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    (treeConductanceLapMatrix T w *ᵥ fun z ↦ T.weightedDist w z u) x =
      2 - (∑ y : V, if T.Adj x y then (1 : ℝ) else 0) - if x = u then 2 else 0 := by
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  rw [treeConductanceLapMatrix_mulVec_apply hw]
  by_cases hxu : x = u
  · subst hxu
    have hterm : ∀ y : V,
        (if T.Adj x y then (w x y)⁻¹ * (T.weightedDist w x x - T.weightedDist w y x) else 0) =
          -(if T.Adj x y then (1 : ℝ) else 0) := fun y ↦ by
      by_cases hadj : T.Adj x y
      · have hp : treePath hT y x = SimpleGraph.Walk.cons hadj.symm .nil :=
          treePath_eq_of_isPath hT hadj.symm.isPath_toWalk
        have hd : T.weightedDist w y x = w x y := by
          rw [weightedDist_eq_treePath_weight hT hw y x, hp, SimpleGraph.Walk.weight_cons,
            SimpleGraph.Walk.weight_nil, add_zero, hw.symm y x]
        have hpos : w x y ≠ 0 := (hw.pos hadj).ne'
        simp only [hadj, ↓reduceIte, T.weightedDist_self (fun _ _ h ↦ hw.nonneg h), hd]
        field_simp [hpos]; ring
      · simp [hadj]
    simp_rw [hterm, Finset.sum_neg_distrib, ite_true]; ring
  · generalize hp_eq : treePath hT x u = p
    have hp : p.IsPath := hp_eq ▸ isPath_treePath hT x u
    cases p with
    | nil => exact absurd rfl hxu
    | @cons _ y₀ _ hadj₀ q =>
      have hq_path : q.IsPath := hp.of_cons
      have hx_not_q : x ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hadj₀ q).mp hp |>.2
      have hq_eq : treePath hT y₀ u = q := treePath_eq_of_isPath hT hq_path
      have hterm : ∀ y : V,
          (if T.Adj x y then (w x y)⁻¹ * (T.weightedDist w x u - T.weightedDist w y u) else 0) =
            (if y = y₀ then (2 : ℝ) else 0) - if T.Adj x y then 1 else 0 := fun y ↦ by
        by_cases hadj : T.Adj x y
        · by_cases hy : y = y₀
          · subst hy
            have hd : T.weightedDist w x u - T.weightedDist w y u = w x y := by
              rw [weightedDist_eq_treePath_weight hT hw x u,
                weightedDist_eq_treePath_weight hT hw y u, hp_eq, hq_eq,
                SimpleGraph.Walk.weight_cons]; ring
            simp only [hadj, ↓reduceIte, hd, inv_mul_cancel₀ (hw.pos hadj).ne']; norm_num
          · have hy_not_supp : y ∉ (treePath hT x u).support := by
              rw [hp_eq, SimpleGraph.Walk.support_cons, List.mem_cons]
              rintro (rfl | hyq)
              · exact T.loopless.irrefl y hadj
              · let r := q.takeUntil y hyq
                have hr_path : (SimpleGraph.Walk.cons hadj₀ r).IsPath :=
                  (SimpleGraph.Walk.cons_isPath_iff hadj₀ r).mpr
                    ⟨hq_path.takeUntil hyq, fun hxr ↦
                      hx_not_q ((q.isSubwalk_takeUntil hyq).support_subset hxr)⟩
                have heq_walk : SimpleGraph.Walk.cons hadj₀ r = SimpleGraph.Walk.cons hadj .nil :=
                  (treePath_eq_of_isPath hT hr_path).symm.trans
                    (treePath_eq_of_isPath hT hadj.isPath_toWalk)
                have hsupp := congrArg SimpleGraph.Walk.support heq_walk
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.cons.injEq] at hsupp
                have hhead : r.support.head? = some y₀ := by cases r <;> simp
                rw [hsupp.2] at hhead; exact hy (Option.some.inj hhead)
            have hy_path : (SimpleGraph.Walk.cons hadj.symm (treePath hT x u)).IsPath :=
              (SimpleGraph.Walk.cons_isPath_iff hadj.symm _).mpr
                ⟨isPath_treePath hT x u, hy_not_supp⟩
            have hd : T.weightedDist w y u = w x y + T.weightedDist w x u := by
              rw [weightedDist_eq_treePath_weight hT hw y u,
                weightedDist_eq_treePath_weight hT hw x u,
                treePath_eq_of_isPath hT hy_path, SimpleGraph.Walk.weight_cons, hw.symm y x]
            have hpos : w x y ≠ 0 := (hw.pos hadj).ne'
            simp only [hadj, hy, ↓reduceIte, hd]; field_simp [hpos]; ring
        · simp [hadj, show y ≠ y₀ from fun h ↦ hadj (h ▸ hadj₀)]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [hxu]
private lemma treeConductanceLapMatrix_potential_eq_single_sub {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (i j : V) :
    treeConductanceLapMatrix T w *ᵥ
        (fun z ↦ (1 / 2 : ℝ) * (T.weightedDist w z j - T.weightedDist w z i)) =
      Pi.single i 1 - Pi.single j 1 := by
  have heq : (fun z ↦ (1 / 2 : ℝ) * (T.weightedDist w z j - T.weightedDist w z i)) =
      (1 / 2 : ℝ) • ((fun z ↦ T.weightedDist w z j) - fun z ↦ T.weightedDist w z i) := by
    funext z; simp [Pi.sub_apply]
  rw [heq, Matrix.mulVec_smul, Matrix.mulVec_sub]; funext x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, bapat_tree_mulVec_dist hT hw,
    Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hxi : x = i
    · subst hxi; simp [hij]
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]; ring
      · simp [hxi, hxj]
/-- Resistance distance identity on a weighted tree: for `L = treeConductanceLapMatrix T w`,
`d(i, j) = L^\dag_{i, i} + L^\dag_{j, j} - 2 L^\dag_{i, j}`. -/
theorem weightedDist_eq_pinv_treeConductanceLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) (i j : V) :
    T.weightedDist w i j =
      (treeConductanceLapMatrix T w).pinv i i + (treeConductanceLapMatrix T w).pinv j j -
        2 * (treeConductanceLapMatrix T w).pinv i j := by
  set L := treeConductanceLapMatrix T w
  have hL_symm : L.IsSymm :=
    SimpleGraph.isSymm_weightedLapMatrix T (isPosEdgeWeight_invEdgeWeight hw).symm
  have hP_symm : L.pinv.IsSymm := pinv_isSymm_of_isSymm hL_symm
  let φ : V → ℝ := fun z ↦ (1 / 2 : ℝ) * (T.weightedDist w z j - T.weightedDist w z i)
  let δ : V → ℝ := Pi.single i 1 - Pi.single j 1
  have hLφ : L *ᵥ φ = δ := treeConductanceLapMatrix_potential_eq_single_sub hT hw i j
  have hquad_entry : δ ⬝ᵥ (L.pinv *ᵥ δ) = L.pinv i i + L.pinv j j - 2 * L.pinv i j := by
    have hsingle : ∀ a b : V,
        (Pi.single a (1 : ℝ) : V → ℝ) ⬝ᵥ (L.pinv *ᵥ Pi.single b 1) = L.pinv a b := fun a b ↦ by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    simp only [δ, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsingle]
    rw [hP_symm.apply i j]; ring
  have hquad_dist : δ ⬝ᵥ (L.pinv *ᵥ δ) = T.weightedDist w i j := by
    calc δ ⬝ᵥ (L.pinv *ᵥ δ)
        = (L *ᵥ φ) ⬝ᵥ (L.pinv *ᵥ (L *ᵥ φ)) := by rw [hLφ]
      _ = (φ ᵥ* L) ⬝ᵥ (L.pinv *ᵥ (L *ᵥ φ)) := by rw [← Matrix.vecMul_transpose, hL_symm.eq]
      _ = φ ⬝ᵥ ((L * L.pinv * L) *ᵥ φ) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
      _ = φ ⬝ᵥ δ := by rw [Matrix.mul_pinv_mul_self, hLφ]
      _ = φ i - φ j := by simp only [δ, dotProduct_sub, dotProduct_single, mul_one]
      _ = T.weightedDist w i j := by
          simp only [φ, T.weightedDist_self (fun _ _ h ↦ hw.nonneg h),
            T.weightedDist_symm hw.symm j i]; ring
  exact hquad_dist.symm.trans hquad_entry
/-- Quadratic-form relation between `weightedDistMatrix T w` and
`(treeConductanceLapMatrix T w).pinv` on the zero-sum hyperplane `∑ i, x i = 0`. -/
theorem dotProduct_weightedDistMatrix_mulVec_eq_neg_two_pinv {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {x : V → ℝ} (hsum : ∑ i : V, x i = 0) :
    x ⬝ᵥ (weightedDistMatrix T w *ᵥ x) =
      -2 * (x ⬝ᵥ ((treeConductanceLapMatrix T w).pinv *ᵥ x)) := by
  let P := (treeConductanceLapMatrix T w).pinv
  have hexp : ∀ i j : V,
      x i * (weightedDistMatrix T w i j * x j) =
        (x i * P i i) * x j + x i * (x j * P j j) - 2 * (x i * (P i j * x j)) := fun i j ↦ by
    rw [weightedDistMatrix_eq_weightedDist hw, weightedDist_eq_pinv_treeConductanceLapMatrix hT hw]
    dsimp only [P]; ring
  have hlhs : x ⬝ᵥ (weightedDistMatrix T w *ᵥ x) =
      ∑ i : V, ∑ j : V, x i * (weightedDistMatrix T w i j * x j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hrhs : x ⬝ᵥ (P *ᵥ x) = ∑ i : V, ∑ j : V, x i * (P i j * x j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  change x ⬝ᵥ (weightedDistMatrix T w *ᵥ x) = -2 * (x ⬝ᵥ (P *ᵥ x))
  rw [hlhs, hrhs]; simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ i : V, ∑ j : V, (x i * P i i) * x j) = 0 := by
    simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
  have hs2 : (∑ i : V, ∑ j : V, x i * (x j * P j j)) = 0 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hsum, zero_mul, Finset.sum_const_zero]
  have hs3 : (∑ i : V, ∑ j : V, 2 * (x i * (P i j * x j))) =
      2 * ∑ i : V, ∑ j : V, x i * (P i j * x j) := by simp_rw [← Finset.mul_sum]
  rw [hs1, hs2, hs3, add_zero, zero_sub]; ring
/-- Strict conditional negative definiteness of the weighted tree distance matrix on nonzero
zero-sum vectors. -/
theorem dotProduct_weightedDistMatrix_mulVec_neg {V : Type*} [Fintype V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) {x : V → ℝ}
    (hx0 : x ≠ 0) (hsum : ∑ i : V, x i = 0) : x ⬝ᵥ (weightedDistMatrix T w *ᵥ x) < 0 := by
  classical
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  rw [dotProduct_weightedDistMatrix_mulVec_eq_neg_two_pinv hT hw hsum]
  obtain ⟨v₀⟩ := hT.connected.nonempty
  let φ : V → V → ℝ := fun i z ↦ (1 / 2 : ℝ) * (T.weightedDist w z v₀ - T.weightedDist w z i)
  let u : V → ℝ := ∑ i : V, x i • φ i
  have hLu : treeConductanceLapMatrix T w *ᵥ u = x := by
    rw [Matrix.mulVec_sum]
    have hterm : ∀ i : V, treeConductanceLapMatrix T w *ᵥ (x i • φ i) =
        x i • (Pi.single i (1 : ℝ) - Pi.single v₀ 1) := fun i ↦ by
      rw [Matrix.mulVec_smul, treeConductanceLapMatrix_potential_eq_single_sub hT hw i v₀]
    simp_rw [hterm]; funext z
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply,
      mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hzv : z = v₀ <;> simp [hzv, hsum]
  have hL_symm : (treeConductanceLapMatrix T w).IsSymm :=
    SimpleGraph.isSymm_weightedLapMatrix T (isPosEdgeWeight_invEdgeWeight hw).symm
  have hpinv_eq : x ⬝ᵥ ((treeConductanceLapMatrix T w).pinv *ᵥ x) =
      u ⬝ᵥ (treeConductanceLapMatrix T w *ᵥ u) := by
    calc x ⬝ᵥ ((treeConductanceLapMatrix T w).pinv *ᵥ x)
        = (treeConductanceLapMatrix T w *ᵥ u) ⬝ᵥ
            ((treeConductanceLapMatrix T w).pinv *ᵥ (treeConductanceLapMatrix T w *ᵥ u)) := by
          rw [hLu]
      _ = (u ᵥ* treeConductanceLapMatrix T w) ⬝ᵥ
            ((treeConductanceLapMatrix T w).pinv *ᵥ (treeConductanceLapMatrix T w *ᵥ u)) := by
          rw [← Matrix.vecMul_transpose, hL_symm.eq]
      _ = u ⬝ᵥ ((treeConductanceLapMatrix T w * (treeConductanceLapMatrix T w).pinv *
            treeConductanceLapMatrix T w) *ᵥ u) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
      _ = u ⬝ᵥ (treeConductanceLapMatrix T w *ᵥ u) := by rw [Matrix.mul_pinv_mul_self]
  have htwo := two_mul_dotProduct_treeConductanceLapMatrix hw u
  have hnonneg : 0 ≤ ∑ p : V, ∑ q : V, if T.Adj p q then (w p q)⁻¹ * (u p - u q) ^ 2 else 0 :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ by
      split_ifs with hadj <;>
        [exact mul_nonneg (inv_nonneg.mpr (hw.nonneg hadj)) (sq_nonneg _); exact le_rfl]
  have hpos : 0 < u ⬝ᵥ (treeConductanceLapMatrix T w *ᵥ u) := by
    rcases eq_or_lt_of_le hnonneg with h0 | hgt
    · exfalso
      have hall_zero : ∀ p q : V, T.Adj p q → u p - u q = 0 := fun p q hadj ↦ by
        have hp_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
          split_ifs with h <;> [exact mul_nonneg (inv_nonneg.mpr (hw.nonneg h)) (sq_nonneg _);
            exact le_rfl])).mp h0.symm p (Finset.mem_univ p)
        have hpq_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ by
          split_ifs with h <;> [exact mul_nonneg (inv_nonneg.mpr (hw.nonneg h)) (sq_nonneg _);
            exact le_rfl])).mp hp_zero q (Finset.mem_univ q)
        simp only [hadj, ↓reduceIte] at hpq_zero
        exact sq_eq_zero_iff.mp
          ((mul_eq_zero.mp hpq_zero).resolve_left (inv_ne_zero (hw.pos hadj).ne'))
      have hLu_zero : treeConductanceLapMatrix T w *ᵥ u = 0 := by
        funext p; rw [treeConductanceLapMatrix_mulVec_apply hw, Pi.zero_apply]
        exact Finset.sum_eq_zero fun q _ ↦ by
          split_ifs with hadj <;> [rw [hall_zero p q hadj, mul_zero]; rfl]
      exact hx0 (hLu.symm.trans hLu_zero)
    · linarith
  linarith [hpinv_eq]
/-- Canonical equivalence `(Σ k : Fin N, ↥(L k)) ≃ I` induced by a pairwise-disjoint partition
`L : Fin N → Finset I` of `Finset.univ`. -/
noncomputable def partSigmaEquiv {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) : (Σ k : Fin N, ↥(L k)) ≃ I :=
  Equiv.ofBijective (fun p ↦ p.2.1)
    ⟨by
      rintro ⟨k₁, x₁, hx₁⟩ ⟨k₂, x₂, hx₂⟩ hval; dsimp only at hval
      have hk : k₁ = k₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) hx₁ (hval ▸ hx₂)
      subst hk; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval)),
    fun x ↦ by
      obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ Finset.mem_univ x)
      exact ⟨⟨k, x, hxk⟩, rfl⟩⟩
@[simp, grind =] theorem partSigmaEquiv_apply {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) (p : Σ k : Fin N, ↥(L k)) :
    partSigmaEquiv hdisj hcov p = p.2.1 := rfl
/-- Permutation matrix indexed by `I × (Σ k : Fin N, ↥(L k))` conjugating `A : Matrix I I R` to its
partitioned block form `A.submatrix (partSigmaEquiv hdisj hcov) (partSigmaEquiv hdisj hcov)`. -/
noncomputable def partPermMatrix {I R : Type*} [Fintype I] [DecidableEq I] [Zero R] [One R]
    {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) : Matrix I (Σ k : Fin N, ↥(L k)) R :=
  (1 : Matrix I I R).submatrix id (partSigmaEquiv hdisj hcov)
/-- Orthogonality identity `Pᵀ * P = 1` for `partPermMatrix`. -/
theorem transpose_partPermMatrix_mul_self {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) :
    (partPermMatrix (R := R) hdisj hcov)ᵀ * partPermMatrix (R := R) hdisj hcov = 1 := by
  let e := partSigmaEquiv hdisj hcov
  ext p q
  change ∑ x : I, (if x = e p then (1 : R) else 0) * (if x = e q then 1 else 0) =
    if p = q then 1 else 0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e p)),
    Finset.sum_eq_zero fun x hx ↦ by simp [Finset.ne_of_mem_erase hx], add_zero]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq, e.injective.ne hpq]
/-- Conjugation identity `Pᵀ * A * P = A.submatrix e e` for `partPermMatrix`. -/
theorem transpose_partPermMatrix_mul_mul {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) (A : Matrix I I R) :
    (partPermMatrix (R := R) hdisj hcov)ᵀ * A * partPermMatrix (R := R) hdisj hcov =
      A.submatrix (partSigmaEquiv hdisj hcov) (partSigmaEquiv hdisj hcov) := by
  let e := partSigmaEquiv hdisj hcov
  ext p q
  change ∑ y : I, (∑ x : I, (if x = e p then (1 : R) else 0) * A x y) *
    (if y = e q then 1 else 0) = A (e p) (e q)
  simp
/-- Reindexing `A` along `partSigmaEquiv` produces a block-upper-triangular matrix when
`A x y = 0` for `x ∈ L i`, `y ∈ L j`, `j < i`. -/
theorem blockTriangular_submatrix_partSigmaEquiv_upper {I R : Type*} [Fintype I] [DecidableEq I]
    [Zero R] {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) {A : Matrix I I R}
    (h : ∀ i j : Fin N, j < i → ∀ x ∈ L i, ∀ y ∈ L j, A x y = 0) :
    (A.submatrix (partSigmaEquiv hdisj hcov) (partSigmaEquiv hdisj hcov)).BlockTriangular
      Sigma.fst := by
  rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ hij; exact h i j hij x hx y hy
/-- Reindexing `A` along `partSigmaEquiv` produces a block-lower-triangular matrix when
`A x y = 0` for `x ∈ L i`, `y ∈ L j`, `i < j`. -/
theorem blockTriangular_submatrix_partSigmaEquiv_lower {I R : Type*} [Fintype I] [DecidableEq I]
    [Zero R] {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) {A : Matrix I I R}
    (h : ∀ i j : Fin N, i < j → ∀ x ∈ L i, ∀ y ∈ L j, A x y = 0) :
    (A.submatrix (partSigmaEquiv hdisj hcov) (partSigmaEquiv hdisj hcov)).BlockTriangular
      (OrderDual.toDual ∘ Sigma.fst) := by
  rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ hij; exact h i j hij x hx y hy
/-- Reindexing `A` along `partSigmaEquiv` produces `Matrix.blockDiagonal'` when all off-diagonal
blocks vanish (`i ≠ j → A[L_i, L_j] = 0`). -/
theorem submatrix_partSigmaEquiv_eq_blockDiagonal {I R : Type*} [Fintype I] [DecidableEq I]
    [Zero R] {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) {A : Matrix I I R}
    (h : ∀ i j : Fin N, i ≠ j → ∀ x ∈ L i, ∀ y ∈ L j, A x y = 0) :
    A.submatrix (partSigmaEquiv hdisj hcov) (partSigmaEquiv hdisj hcov) =
      Matrix.blockDiagonal' fun i : Fin N ↦ A.submatrix (Subtype.val : ↥(L i) → I) Subtype.val := by
  ext ⟨i, x, hx⟩ ⟨j, y, hy⟩; by_cases hij : i = j
  · subst hij; simp [Matrix.blockDiagonal'_apply_eq]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]; exact h i j hij x hx y hy
/-- Determinant factorization for a matrix that is block upper triangular with respect to a
partition `L : Fin N → Finset I`. -/
theorem det_eq_prod_of_blockUpperTriangular {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) {A : Matrix I I R}
    (h : ∀ i j : Fin N, j < i → ∀ x ∈ L i, ∀ y ∈ L j, A x y = 0) :
    A.det = ∏ i : Fin N, (A.submatrix (Subtype.val : ↥(L i) → I) Subtype.val).det := by
  let e := partSigmaEquiv hdisj hcov
  let M := A.submatrix e e
  have hBT : M.BlockTriangular Sigma.fst :=
    blockTriangular_submatrix_partSigmaEquiv_upper hdisj hcov h
  rw [← Matrix.det_submatrix_equiv_self e A, hBT.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let ek : ↥(L k) ≃ {p : Σ i : Fin N, ↥(L i) // p.1 = k} :=
    { toFun := fun x ↦ ⟨⟨k, x⟩, rfl⟩, invFun := fun p ↦ p.2 ▸ p.1.2
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨i, x⟩, hi⟩ ↦ by subst hi; rfl }
  rw [← Matrix.det_submatrix_equiv_self ek (M.toSquareBlock Sigma.fst k)]; rfl
/-- Determinant factorization for a matrix that is block lower triangular with respect to a
partition `L : Fin N → Finset I`. -/
theorem det_eq_prod_of_blockLowerTriangular {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) {A : Matrix I I R}
    (h : ∀ i j : Fin N, i < j → ∀ x ∈ L i, ∀ y ∈ L j, A x y = 0) :
    A.det = ∏ i : Fin N, (A.submatrix (Subtype.val : ↥(L i) → I) Subtype.val).det := by
  have ht := det_eq_prod_of_blockUpperTriangular hdisj hcov (A := Aᵀ)
    (fun i j hji x hx y hy ↦ h j i hji y hy x hx)
  rw [Matrix.det_transpose] at ht; rw [ht]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
/-- Determinant factorization for a matrix that is block diagonal with respect to a partition
`L : Fin N → Finset I`. -/
theorem det_eq_prod_of_blockDiagonal {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = Finset.univ) {A : Matrix I I R}
    (h : ∀ i j : Fin N, i ≠ j → ∀ x ∈ L i, ∀ y ∈ L j, A x y = 0) :
    A.det = ∏ i : Fin N, (A.submatrix (Subtype.val : ↥(L i) → I) Subtype.val).det :=
  det_eq_prod_of_blockLowerTriangular hdisj hcov fun i j hij ↦ h i j (ne_of_lt hij)
private lemma submatrix_partition_aux {I : Type*} [DecidableEq I] {S : Finset I} {N : ℕ}
    {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = S) :
    let L' : Fin N → Finset ↥S := fun k ↦ S.attach.filter fun x ↦ x.1 ∈ L k
    Pairwise (Disjoint on L') ∧ Finset.univ.biUnion L' = Finset.univ ∧
      ∀ k : Fin N, ∃ φ : ↥(L' k) ≃ ↥(L k), ∀ x : ↥(L' k), (φ x).1 = x.1.1 := by
  intro L'
  refine ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦
    Finset.disjoint_left.mp (hdisj hij) (Finset.mem_filter.mp hxi).2
      (Finset.mem_filter.mp hxj).2, ?_, fun k ↦ ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, L', Finset.mem_filter,
      Finset.mem_attach]
    have hxS : x.1 ∈ Finset.univ.biUnion L := by rw [hcov]; exact x.2
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hxS; exact ⟨k, hxk⟩
  · have hsub : L k ⊆ S := by rw [← hcov]; exact Finset.subset_biUnion_of_mem L (Finset.mem_univ k)
    exact ⟨{
      toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y ↦ ⟨⟨y.1, hsub y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, y.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }, fun _ ↦ rfl⟩
/-- Flat-subset block-lower-triangular determinant factorization on a principal submatrix indexed
by `S : Finset I` partitioned into `L : Fin N → Finset I`. -/
theorem det_submatrix_eq_prod_of_blockLowerTriangular {I R : Type*} [DecidableEq I] [CommRing R]
    {S : Finset I} {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = S) {A : Matrix I I R}
    (h : ∀ i j : Fin N, i < j → ∀ x ∈ L i, ∀ y ∈ L j, A x y = 0) :
    (A.submatrix (Subtype.val : ↥S → I) Subtype.val).det =
      ∏ i : Fin N, (A.submatrix (Subtype.val : ↥(L i) → I) Subtype.val).det := by
  obtain ⟨hdisj', hcov', hφ⟩ := submatrix_partition_aux hdisj hcov
  rw [det_eq_prod_of_blockLowerTriangular hdisj' hcov'
    (A := A.submatrix (Subtype.val : ↥S → I) Subtype.val)
    (fun i j hij x hx y hy ↦ h i j hij x.1 (Finset.mem_filter.mp hx).2 y.1
      (Finset.mem_filter.mp hy).2)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  obtain ⟨φ, hφval⟩ := hφ k
  rw [← Matrix.det_submatrix_equiv_self φ.symm]
  congr 1; ext x y; simp only [Matrix.submatrix_apply]
  have hx := congrArg (fun a : ↥(L k) ↦ a.1) (φ.apply_symm_apply x)
  have hy := congrArg (fun a : ↥(L k) ↦ a.1) (φ.apply_symm_apply y)
  rw [hφval] at hx hy; rw [hx, hy]
/-- Flat-subset block-upper-triangular determinant factorization on a principal submatrix indexed
by `S : Finset I` partitioned into `L : Fin N → Finset I`. -/
theorem det_submatrix_eq_prod_of_blockUpperTriangular {I R : Type*} [DecidableEq I] [CommRing R]
    {S : Finset I} {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = S) {A : Matrix I I R}
    (h : ∀ i j : Fin N, j < i → ∀ x ∈ L i, ∀ y ∈ L j, A x y = 0) :
    (A.submatrix (Subtype.val : ↥S → I) Subtype.val).det =
      ∏ i : Fin N, (A.submatrix (Subtype.val : ↥(L i) → I) Subtype.val).det := by
  have ht := det_submatrix_eq_prod_of_blockLowerTriangular hdisj hcov (A := Aᵀ)
    (fun i j hij x hx y hy ↦ h j i hij y hy x hx)
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose] at ht; rw [ht]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
/-- Flat-subset block-diagonal determinant factorization on a principal submatrix indexed by
`S : Finset I` partitioned into `L : Fin N → Finset I`. -/
theorem det_submatrix_eq_prod_of_blockDiagonal {I R : Type*} [DecidableEq I] [CommRing R]
    {S : Finset I} {N : ℕ} {L : Fin N → Finset I} (hdisj : Pairwise (Disjoint on L))
    (hcov : Finset.univ.biUnion L = S) {A : Matrix I I R}
    (h : ∀ i j : Fin N, i ≠ j → ∀ x ∈ L i, ∀ y ∈ L j, A x y = 0) :
    (A.submatrix (Subtype.val : ↥S → I) Subtype.val).det =
      ∏ i : Fin N, (A.submatrix (Subtype.val : ↥(L i) → I) Subtype.val).det :=
  det_submatrix_eq_prod_of_blockLowerTriangular hdisj hcov fun i j hij ↦ h i j (ne_of_lt hij)
/-- Matrix determinant lemma over an arbitrary commutative ring (valid without any invertibility
hypothesis on `A`): `det(A + x yᵀ) = det(A) + yᵀ adj(A) x`. -/
theorem det_add_vecMulVec_adjugate {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (x y : m → R) :
    (A + Matrix.vecMulVec x y).det = A.det + y ⬝ᵥ (A.adjugate *ᵥ x) := by
  let D : (m → R) [⋀^m]→ₗ[R] R := Matrix.detRowAlternating
  let B : Matrix m m R := Matrix.vecMulVec x y
  have hexp : (A + B).det = ∑ s : Finset m, D (s.piecewise (fun i ↦ x i • y) (fun i ↦ A i)) := by
    have hrow : (fun i ↦ (A + B) i) = (fun i ↦ x i • y) + fun i ↦ A i := by
      ext i j; simp [B, Matrix.vecMulVec_apply, add_comm]
    exact (congrArg D hrow).trans (D.map_add_univ _ _)
  have hzero_ge_two : ∀ s : Finset m, (∃ a ∈ s, ∃ b ∈ s, a ≠ b) →
      D (s.piecewise (fun i ↦ x i • y) (fun i ↦ A i)) = 0 := by
    rintro s ⟨a, ha, b, hb, hab⟩
    have hsmul : D (s.piecewise (fun i ↦ x i • y) (fun i ↦ A i)) =
        (∏ i ∈ s, x i) * D (s.piecewise (fun _ ↦ y) (fun i ↦ A i)) := by
      convert D.map_piecewise_smul x (s.piecewise (fun _ ↦ y) fun i ↦ A i) s using 2
      exact congrArg D <| s.piecewise_congr (fun i hi ↦ by simp [hi]) fun i hi ↦ by simp [hi]
    rw [hsmul, D.map_eq_zero_of_eq _ (by simp [ha, hb]) hab, mul_zero]
  let small : Finset (Finset m) := insert ∅ (Finset.univ.image fun i : m ↦ ({i} : Finset m))
  have hsub : ∑ s : Finset m, D (s.piecewise (fun i ↦ x i • y) (fun i ↦ A i)) =
      ∑ s ∈ small, D (s.piecewise (fun i ↦ x i • y) (fun i ↦ A i)) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact absurd (Finset.mem_insert_self _ _) hs
    · rcases hne.exists_eq_singleton_or_nontrivial with ⟨i, rfl⟩ | ⟨a, ha, b, hb, hab⟩
      · exact absurd (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)) hs
      · exact hzero_ge_two s ⟨a, ha, b, hb, hab⟩
  rw [hexp, hsub, Finset.sum_insert (by simp), Finset.piecewise_empty,
    Finset.sum_image (fun i _ j _ hij ↦ Finset.singleton_injective hij)]
  have hsingle : ∀ i : m,
      D (({i} : Finset m).piecewise (fun k ↦ x k • y) (fun k ↦ A k)) =
        (A.updateRow i (B i)).det := fun i ↦ by
    congr 1; ext k j; by_cases hk : k = i <;> [subst hk; skip] <;>
      simp [B, Matrix.vecMulVec_apply, *]
  simp_rw [hsingle]
  change A.det + ∑ i : m, (A.updateRow i (B i)).det = A.det + y ⬝ᵥ (A.adjugate *ᵥ x)
  rw [Matrix.sum_det_updateRow_eq_trace_adjugate_mul]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, B, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Every row of `weightedDistLapMatrix T w` sums to `0`. -/
theorem rowSum_weightedDistLapMatrix_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (i : V) : ∑ j : V, weightedDistLapMatrix T w i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), weightedDistLapMatrix_apply_self,
    weightedTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    weightedDistMatrix_self, zero_add]
  have hoff : (∑ j ∈ Finset.univ.erase i, weightedDistLapMatrix T w i j) =
      ∑ j ∈ Finset.univ.erase i, -weightedDistMatrix T w i j := Finset.sum_congr rfl fun j hj ↦ by
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [weightedDistLapMatrix_apply_of_ne T w hne, weightedDistMatrix_of_ne T w hne]
  rw [hoff, Finset.sum_neg_distrib, add_neg_cancel]
@[simp, grind =] theorem weightedDistLapMatrix_mulVec_one_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (T : SimpleGraph V) (w : V → V → ℝ) :
    weightedDistLapMatrix T w *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  funext i; simpa [Matrix.mulVec, dotProduct] using rowSum_weightedDistLapMatrix_eq_zero T w i
/-- On a weighted tree with positive edge weights, `x ⬝ᵥ (weightedDistLapMatrix T w *ᵥ x)` is
strictly positive for every nonzero zero-sum vector `x`. -/
theorem dotProduct_weightedDistLapMatrix_mulVec_pos_of_sum_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {x : V → ℝ} (hx0 : x ≠ 0) (hsum : ∑ i : V, x i = 0) :
    0 < x ⬝ᵥ (weightedDistLapMatrix T w *ᵥ x) := by
  rw [weightedDistLapMatrix_def, Matrix.sub_mulVec, dotProduct_sub]
  have hdiag_nonneg : 0 ≤ x ⬝ᵥ (weightedTransmissionMatrix T w *ᵥ x) := by
    simp only [weightedTransmissionMatrix_def, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have htr : 0 ≤ weightedTransmission T w i := by
      rw [weightedTransmission_eq_sum_weightedDist hw]
      exact Finset.sum_nonneg fun j _ ↦ T.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) i j
    calc 0 ≤ weightedTransmission T w i * (x i * x i) := mul_nonneg htr (mul_self_nonneg (x i))
      _ = x i * (weightedTransmission T w i * x i) := by ring
  linarith [dotProduct_weightedDistMatrix_mulVec_neg hT hw hx0 hsum]
/-- The weighted distance Laplacian of a tree with positive symmetric edge weights is positive
semidefinite. -/
theorem posSemidef_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).PosSemidef := by
  have hSymm := isSymm_weightedDistLapMatrix hw
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_weightedDistLapMatrix hw)
    fun x ↦ ?_
  rw [star_trivial]
  have : Nonempty V := hT.connected.nonempty
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set avg : ℝ := (∑ i : V, x i) / n
  let y : V → ℝ := fun i ↦ x i - avg
  have hx : x = y + fun _ ↦ avg := funext fun i ↦ (sub_add_cancel (x i) avg).symm
  have hSc : weightedDistLapMatrix T w *ᵥ (fun _ ↦ avg) = 0 := by
    have h1 : (fun _ : V ↦ avg) = avg • fun _ ↦ (1 : ℝ) := funext fun _ ↦ (mul_one avg).symm
    rw [h1, Matrix.mulVec_smul, weightedDistLapMatrix_mulVec_one_eq_zero, smul_zero]
  have hquad_eq : x ⬝ᵥ (weightedDistLapMatrix T w *ᵥ x) =
      y ⬝ᵥ (weightedDistLapMatrix T w *ᵥ y) := by
    rw [hx, Matrix.mulVec_add, hSc, add_zero, add_dotProduct]
    have hcy : (fun _ : V ↦ avg) ⬝ᵥ (weightedDistLapMatrix T w *ᵥ y) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, hSc, zero_dotProduct]
    rw [hcy, add_zero]
  rw [hquad_eq]
  by_cases hy0 : y = 0
  · rw [hy0, zero_dotProduct]
  · have hysum : ∑ i : V, y i = 0 := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
      field_simp [hn_ne]; ring
    exact (dotProduct_weightedDistLapMatrix_mulVec_pos_of_sum_eq_zero hT hw hy0 hysum).le
/-- Kernel characterization for `weightedDistLapMatrix T w`: on a weighted tree, `S *ᵥ x = 0` iff
`x` is constant. -/
theorem weightedDistLapMatrix_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) (x : V → ℝ) :
    weightedDistLapMatrix T w *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ i, x i = c := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have : Nonempty V := hT.connected.nonempty
    set n : ℝ := (Fintype.card V : ℝ)
    have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set avg : ℝ := (∑ i : V, x i) / n
    let y : V → ℝ := fun i ↦ x i - avg
    have hSy : weightedDistLapMatrix T w *ᵥ y = 0 := by
      have hy_def : y = x - avg • fun _ ↦ (1 : ℝ) := funext fun i ↦ by simp [y]
      rw [hy_def, Matrix.mulVec_sub, hx, Matrix.mulVec_smul,
        weightedDistLapMatrix_mulVec_one_eq_zero, smul_zero, sub_zero]
    have hysum : ∑ i : V, y i = 0 := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
      field_simp [hn_ne]; ring
    have hy0 : y = 0 := by
      by_contra hne
      have hpos := dotProduct_weightedDistLapMatrix_mulVec_pos_of_sum_eq_zero hT hw hne hysum
      rw [hSy, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    exact ⟨avg, fun i ↦ sub_eq_zero.mp (congrFun hy0 i)⟩
  · rintro ⟨c, hc⟩
    have hx : x = c • fun _ ↦ (1 : ℝ) := funext fun i ↦ by rw [hc i]; simp
    rw [hx, Matrix.mulVec_smul, weightedDistLapMatrix_mulVec_one_eq_zero, smul_zero]
/-- The rank of the weighted distance Laplacian of a tree on `V` is `|V| - 1`. -/
theorem rank_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).rank = Fintype.card V - 1 := by
  have : Nonempty V := hT.connected.nonempty
  exact (rank_and_mul_pinv_of_ker_const (isSymm_weightedDistLapMatrix hw)
    (weightedDistLapMatrix_mulVec_eq_zero_iff hT hw)).1
/-- `weightedDistLapMatrix T w` is a Z-matrix under positive symmetric edge weights. -/
theorem isZMatrix_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij
  rw [weightedDistLapMatrix_apply_of_ne T w hij, Left.neg_nonpos_iff]
  exact T.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) i j
/-- `treeConductanceLapMatrix T w` is positive semidefinite under positive symmetric edge weights.
-/
theorem posSemidef_treeConductanceLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    (treeConductanceLapMatrix T w).PosSemidef := by
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  have hSymm := SimpleGraph.isSymm_weightedLapMatrix T (isPosEdgeWeight_invEdgeWeight hw).symm
  have hH : (treeConductanceLapMatrix T w).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  rw [star_trivial]
  have htwo := two_mul_dotProduct_treeConductanceLapMatrix hw x
  have hnonneg : 0 ≤ ∑ p : V, ∑ q : V, if T.Adj p q then (w p q)⁻¹ * (x p - x q) ^ 2 else 0 :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ by
      split_ifs with hadj <;>
        [exact mul_nonneg (inv_nonneg.mpr (hw.nonneg hadj)) (sq_nonneg _); exact le_rfl]
  linarith
theorem rowSum_treeConductanceLapMatrix_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) (i : V) :
    ∑ j : V, treeConductanceLapMatrix T w i j = 0 :=
  SimpleGraph.sum_row_weightedLapMatrix_eq_zero T (isPosEdgeWeight_invEdgeWeight hw).symm i
private lemma treeConductanceLapMatrix_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) (x : V → ℝ) :
    treeConductanceLapMatrix T w *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ i, x i = c := by
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hquad : 2 * (x ⬝ᵥ (treeConductanceLapMatrix T w *ᵥ x)) = 0 := by
      rw [hx, dotProduct_zero, mul_zero]
    rw [two_mul_dotProduct_treeConductanceLapMatrix hw] at hquad
    have hall_adj : ∀ p q : V, T.Adj p q → x p = x q := fun p q hadj ↦ by
      have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
        split_ifs with h <;> [exact mul_nonneg (inv_nonneg.mpr (hw.nonneg h)) (sq_nonneg _);
          exact le_rfl])).mp hquad p (Finset.mem_univ p)
      have hpq := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ by
        split_ifs with h <;> [exact mul_nonneg (inv_nonneg.mpr (hw.nonneg h)) (sq_nonneg _);
          exact le_rfl])).mp hp q (Finset.mem_univ q)
      simp only [hadj, ↓reduceIte] at hpq
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hpq).resolve_left (inv_ne_zero (hw.pos hadj).ne')))
    obtain ⟨v₀⟩ := hT.connected.nonempty
    refine ⟨x v₀, fun i ↦ ?_⟩
    obtain ⟨p⟩ := hT.connected i v₀
    induction p with | nil => rfl | cons hadj _ ih => exact (hall_adj _ _ hadj).trans ih
  · rintro ⟨c, hc⟩; funext i; rw [treeConductanceLapMatrix_mulVec_apply hw, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hc i, hc j, sub_self, mul_zero, ite_self]
/-- The conductance Laplacian of a weighted tree on `V` has rank `|V| - 1`. -/
theorem rank_treeConductanceLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (treeConductanceLapMatrix T w).rank = Fintype.card V - 1 := by
  have : Nonempty V := hT.connected.nonempty
  exact (rank_and_mul_pinv_of_ker_const
    (SimpleGraph.isSymm_weightedLapMatrix T (isPosEdgeWeight_invEdgeWeight hw).symm)
    (treeConductanceLapMatrix_mulVec_eq_zero_iff hT hw)).1
/-- `treeConductanceLapMatrix T w` is a Z-matrix under positive symmetric edge weights. -/
theorem isZMatrix_treeConductanceLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    (treeConductanceLapMatrix T w).IsZMatrix := by
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  rw [Matrix.isZMatrix_iff]; intro i j hij
  rw [treeConductanceLapMatrix_def, SimpleGraph.weightedLapMatrix_apply_of_ne T _ hij]
  split_ifs with hadj <;> [exact neg_nonpos.mpr (inv_nonneg.mpr (hw.nonneg hadj)); exact le_rfl]
theorem rowSum_lapMatrix_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (i : V) : ∑ j : V, T.lapMatrix ℝ i j = 0 := by
  rw [← treeConductanceLapMatrix_one_eq_lapMatrix]
  exact rowSum_treeConductanceLapMatrix_eq_zero (T.isPosEdgeWeight_const one_pos) i
theorem posSemidef_tree_lapMatrix {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : (T.lapMatrix ℝ).PosSemidef := by
  rw [← treeConductanceLapMatrix_one_eq_lapMatrix]
  exact posSemidef_treeConductanceLapMatrix (T.isPosEdgeWeight_const one_pos)
theorem rank_lapMatrix_of_isTree {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) : (T.lapMatrix ℝ).rank = Fintype.card V - 1 := by
  rw [← treeConductanceLapMatrix_one_eq_lapMatrix]
  exact rank_treeConductanceLapMatrix hT (T.isPosEdgeWeight_const one_pos)
theorem isZMatrix_lapMatrix {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : (T.lapMatrix ℝ).IsZMatrix := by
  rw [← treeConductanceLapMatrix_one_eq_lapMatrix]
  exact isZMatrix_treeConductanceLapMatrix (T.isPosEdgeWeight_const one_pos)

end BasicResultsAndProperties

/-! ### 4. Shifted Distance Laplacian and Determinant Reformulation -/

section Reformulation

/-- The real all-ones square matrix `J` on index type `I`. -/
def allOnesMat (I : Type*) : Matrix I I ℝ := Matrix.of fun _ _ ↦ 1
theorem allOnesMat_def (I : Type*) : allOnesMat I = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =] theorem allOnesMat_apply {I : Type*} (i j : I) : allOnesMat I i j = 1 := rfl
theorem isSymm_allOnesMat (I : Type*) : (allOnesMat I).IsSymm := by ext _ _; rfl
theorem isHermitian_allOnesMat (I : Type*) : (allOnesMat I).IsHermitian := by
  ext _ _; simp [Matrix.conjTranspose_apply]
theorem allOnesMat_mul_allOnesMat (I : Type*) [Fintype I] :
    allOnesMat I * allOnesMat I = (Fintype.card I : ℝ) • allOnesMat I := by
  ext _ _; simp [Matrix.mul_apply]
theorem allOnesMat_eq_vecMulVec (I : Type*) :
    allOnesMat I = Matrix.vecMulVec (fun _ : I ↦ (1 : ℝ)) (fun _ : I ↦ (1 : ℝ)) := by
  ext _ _; simp [Matrix.vecMulVec_apply]
/-- Shifted weighted distance Laplacian `S_* = S + J`. -/
noncomputable def shiftedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) : Matrix V V ℝ := weightedDistLapMatrix T w + allOnesMat V
theorem shiftedDistLapMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (w : V → V → ℝ) : shiftedDistLapMatrix T w = weightedDistLapMatrix T w + allOnesMat V := rfl
@[simp, grind =] theorem shiftedDistLapMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (i j : V) :
    shiftedDistLapMatrix T w i j = weightedDistLapMatrix T w i j + 1 := rfl
theorem isSymm_shiftedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) : (shiftedDistLapMatrix T w).IsSymm :=
  (isSymm_weightedDistLapMatrix hw).add (isSymm_allOnesMat V)
theorem isHermitian_shiftedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    (shiftedDistLapMatrix T w).IsHermitian :=
  (isHermitian_weightedDistLapMatrix hw).add (isHermitian_allOnesMat V)
/-- On a weighted tree with positive symmetric edge weights, `shiftedDistLapMatrix T w` is
strictly positive definite. -/
theorem posDef_shiftedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (shiftedDistLapMatrix T w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_shiftedDistLapMatrix hw) fun x hx ↦ ?_
  rw [star_trivial, shiftedDistLapMatrix_def, Matrix.add_mulVec, dotProduct_add]
  have hS : 0 ≤ x ⬝ᵥ (weightedDistLapMatrix T w *ᵥ x) := by
    simpa only [star_trivial] using
      (posSemidef_weightedDistLapMatrix hT hw).dotProduct_mulVec_nonneg x
  have hJ_eq : x ⬝ᵥ (allOnesMat V *ᵥ x) = (∑ i : V, x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, allOnesMat_apply, one_mul, ← Finset.sum_mul, sq]
  rw [hJ_eq]; by_cases hsum : ∑ i : V, x i = 0
  · rw [hsum, zero_pow two_ne_zero, add_zero]
    exact dotProduct_weightedDistLapMatrix_mulVec_pos_of_sum_eq_zero hT hw hx hsum
  · exact add_pos_of_nonneg_of_pos hS (sq_pos_of_ne_zero hsum)
theorem isUnit_shiftedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    IsUnit (shiftedDistLapMatrix T w) := (posDef_shiftedDistLapMatrix hT hw).isUnit
/-- Closed-form inverse of `shiftedDistLapMatrix T w`: `S_*⁻¹ = S^\dag + (1 / |V|²) • J`. -/
theorem inv_shiftedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (shiftedDistLapMatrix T w)⁻¹ =
      (weightedDistLapMatrix T w).pinv + ((1 : ℝ) / (Fintype.card V : ℝ) ^ 2) • allOnesMat V := by
  have : Nonempty V := hT.connected.nonempty
  let S := weightedDistLapMatrix T w; set n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hSymm := isSymm_weightedDistLapMatrix hw
  have hproj : S * S.pinv = 1 - ((1 : ℝ) / n) • allOnesMat V :=
    (rank_and_mul_pinv_of_ker_const hSymm (weightedDistLapMatrix_mulVec_eq_zero_iff hT hw)).2
  have hSJ : S * allOnesMat V = 0 := by
    ext i j; simpa [S, Matrix.mul_apply] using rowSum_weightedDistLapMatrix_eq_zero T w i
  have hJS : allOnesMat V * S = 0 := by
    have h := congrArg Matrix.transpose hSJ
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, hSymm.eq, (isSymm_allOnesMat V).eq] at h
  have hJp : allOnesMat V * S.pinv = 0 := by
    calc allOnesMat V * S.pinv = allOnesMat V * (S.pinv * S * S.pinv) := by
          rw [Matrix.pinv_mul_self_mul_pinv]
      _ = allOnesMat V * ((S * S.pinv) * S.pinv) := by rw [mul_pinv_comm_of_isSymm hSymm]
      _ = (allOnesMat V * S) * S.pinv * S.pinv := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hJS, Matrix.zero_mul, Matrix.zero_mul]
  refine Matrix.inv_eq_right_inv ?_
  change (S + allOnesMat V) * (S.pinv + (1 / n ^ 2) • allOnesMat V) = 1
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hproj,
    hSJ, hJp, smul_zero, add_zero, zero_add, allOnesMat_mul_allOnesMat, smul_smul]
  have hcoeff : 1 / n ^ 2 * n = 1 / n := by field_simp [hn_ne]
  rw [hcoeff, sub_add_cancel]
/-- Common cofactor `γ` of `weightedDistLapMatrix T w`. -/
noncomputable def distLapCofactor {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) : ℝ :=
  (∑ i : V, ∑ j : V, (weightedDistLapMatrix T w).cofactor i j) / (Fintype.card V : ℝ) ^ 2
theorem distLapCofactor_def {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (w : V → V → ℝ) : distLapCofactor T w =
      (∑ i : V, ∑ j : V, (weightedDistLapMatrix T w).cofactor i j) / (Fintype.card V : ℝ) ^ 2 := rfl
private lemma det_weightedDistLapMatrix_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (T : SimpleGraph V) (w : V → V → ℝ) : (weightedDistLapMatrix T w).det = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := v₀)
    (weightedDistLapMatrix_mulVec_one_eq_zero T w) (by simp)
/-- Every cofactor of `weightedDistLapMatrix T w` on a weighted tree equals `distLapCofactor T w`.
-/
theorem cofactor_weightedDistLapMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) (i j : V) :
    (weightedDistLapMatrix T w).cofactor i j = distLapCofactor T w := by
  have : Nonempty V := hT.connected.nonempty; let S := weightedDistLapMatrix T w
  have hSymm := isSymm_weightedDistLapMatrix hw
  have hmul0 : S * S.adjugate = 0 := by
    rw [Matrix.mul_adjugate, det_weightedDistLapMatrix_eq_zero T w, zero_smul]
  have hcol_const : ∀ b a₁ a₂ : V, S.adjugate a₁ b = S.adjugate a₂ b := fun b a₁ a₂ ↦ by
    have hker_col : S *ᵥ (fun k ↦ S.adjugate k b) = 0 := funext fun r ↦ by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hmul0 r) b
    obtain ⟨c, hc⟩ := (weightedDistLapMatrix_mulVec_eq_zero_iff hT hw _).mp hker_col
    exact (hc a₁).trans (hc a₂).symm
  have hadj_symm : S.adjugate.IsSymm := hSymm.adjugate
  have hall_eq : ∀ a b : V, S.cofactor a b = S.cofactor i j := fun a b ↦ by
    simp only [Matrix.cofactor_apply]
    calc S.adjugate b a = S.adjugate j a := hcol_const a b j
      _ = S.adjugate a j := hadj_symm.apply a j
      _ = S.adjugate i j := hcol_const j a i
      _ = S.adjugate j i := hadj_symm.apply j i
  change S.cofactor i j = (∑ a : V, ∑ b : V, S.cofactor a b) / (Fintype.card V : ℝ) ^ 2
  simp_rw [hall_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hn_ne]
theorem adjugate_weightedDistLapMatrix_eq_smul_allOnesMat {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).adjugate = distLapCofactor T w • allOnesMat V := by
  ext i j; rw [← Matrix.cofactor_apply, cofactor_weightedDistLapMatrix_apply hT hw j i,
    Matrix.smul_apply, allOnesMat_apply, smul_eq_mul, mul_one]
/-- Determinant of the shifted distance Laplacian: `det(S_*) = |V|² * distLapCofactor T w`. -/
theorem det_shiftedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (shiftedDistLapMatrix T w).det = (Fintype.card V : ℝ) ^ 2 * distLapCofactor T w := by
  have : Nonempty V := hT.connected.nonempty
  rw [shiftedDistLapMatrix_def, allOnesMat_eq_vecMulVec, det_add_vecMulVec_adjugate,
    det_weightedDistLapMatrix_eq_zero, zero_add, adjugate_weightedDistLapMatrix_eq_smul_allOnesMat
      hT hw]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, allOnesMat_apply, smul_eq_mul,
    mul_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
/-- Strict positivity of the common cofactor `distLapCofactor T w` on a weighted tree. -/
theorem distLapCofactor_pos {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) : 0 < distLapCofactor T w := by
  have : Nonempty V := hT.connected.nonempty
  have hdet_pos : 0 < (shiftedDistLapMatrix T w).det := (posDef_shiftedDistLapMatrix hT hw).det_pos
  rw [det_shiftedDistLapMatrix hT hw] at hdet_pos
  exact pos_of_mul_pos_right hdet_pos (sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)).le
/-- Subtype of vertices remaining after deleting a distinguished pair `v₁, v₂ : V`. -/
abbrev RemVertices {V : Type*} [Fintype V] [DecidableEq V] (v₁ v₂ : V) : Type _ :=
  ↥(({v₁, v₂} : Finset V)ᶜ)
private lemma remVertex_ne_left {V : Type*} [Fintype V] [DecidableEq V] {v₁ v₂ : V}
    (z : RemVertices v₁ v₂) : z.1 ≠ v₁ := by
  have hz := z.2
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact hz.1
private lemma remVertex_ne_right {V : Type*} [Fintype V] [DecidableEq V] {v₁ v₂ : V}
    (z : RemVertices v₁ v₂) : z.1 ≠ v₂ := by
  have hz := z.2
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact hz.2
/-- Off-diagonal `(n - 1) × (n - 1)` submatrix `C = S(v₁ | v₂)` obtained from
`weightedDistLapMatrix T w` by deleting row `v₁` and column `v₂`. -/
noncomputable def deletedSubmatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) :
    Matrix (Unit ⊕ RemVertices v₁ v₂) (Unit ⊕ RemVertices v₁ v₂) ℝ :=
  (weightedDistLapMatrix T w).submatrix
    (Sum.elim (fun _ ↦ v₂) Subtype.val) (Sum.elim (fun _ ↦ v₁) Subtype.val)
theorem deletedSubmatrix_def {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (w : V → V → ℝ) (v₁ v₂ : V) : deletedSubmatrix T w v₁ v₂ = (weightedDistLapMatrix T w).submatrix
      (Sum.elim (fun _ ↦ v₂) Subtype.val) (Sum.elim (fun _ ↦ v₁) Subtype.val) := rfl
private lemma det_submatrix_deletedRowCol_eq_neg_cofactor {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (A : Matrix V V R) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    (A.submatrix (Sum.elim (fun _ : Unit ↦ v₂) Subtype.val)
      (Sum.elim (fun _ : Unit ↦ v₁) (Subtype.val : RemVertices v₁ v₂ → V))).det =
      -A.cofactor v₁ v₂ := by
  let rowE : Unit ⊕ RemVertices v₁ v₂ → V := Sum.elim (fun _ ↦ v₂) Subtype.val
  let colE : Unit ⊕ RemVertices v₁ v₂ → V := Sum.elim (fun _ ↦ v₁) Subtype.val
  let eFun : Option (Unit ⊕ RemVertices v₁ v₂) → V
    | none => v₁ | some (.inl ()) => v₂ | some (.inr z) => z.1
  let eInv : V → Option (Unit ⊕ RemVertices v₁ v₂) := fun x ↦
    if hx1 : x = v₁ then none else if hx2 : x = v₂ then some (.inl ())
    else some (.inr ⟨x, by simp [hx1, hx2]⟩)
  let e : Option (Unit ⊕ RemVertices v₁ v₂) ≃ V :=
    { toFun := eFun, invFun := eInv
      left_inv := by rintro (_ | ⟨⟨⟩ | z⟩) <;>
        simp [eFun, eInv, hv₁₂.symm, remVertex_ne_left, remVertex_ne_right]
      right_inv := fun x ↦ by by_cases hx1 : x = v₁ <;> [subst hx1; by_cases hx2 : x = v₂] <;>
        first | (subst hx2; simp [eInv, eFun, hx1]) | simp [eInv, eFun, *] }
  let M : Matrix V V R := A.updateRow v₁ (Pi.single v₂ 1)
  have hMcof : M.det = A.cofactor v₁ v₂ := by
    rw [Matrix.cofactor_apply, Matrix.adjugate_apply, ← Matrix.cramer_transpose_apply]
  let σ : Equiv.Perm (Option (Unit ⊕ RemVertices v₁ v₂)) := Equiv.swap none (some (.inl ()))
  have hσ_ne : (none : Option (Unit ⊕ RemVertices v₁ v₂)) ≠ some (.inl ()) := by simp
  have hdet_swap : ((M.submatrix e e).submatrix id σ).det = -M.det := by
    rw [← Matrix.det_transpose ((M.submatrix e e).submatrix id σ), Matrix.transpose_submatrix,
      Matrix.det_permute σ (M.submatrix e e)ᵀ, Matrix.det_transpose,
      Matrix.det_submatrix_equiv_self e M, Equiv.Perm.sign_swap hσ_ne]; simp
  let eqSum : Option (Unit ⊕ RemVertices v₁ v₂) ≃ Unit ⊕ (Unit ⊕ RemVertices v₁ v₂) :=
    { toFun := fun | none => .inl () | some x => .inr x
      invFun := fun | .inl () => none | .inr x => some x
      left_inv := by rintro (_ | x) <;> rfl
      right_inv := by rintro (⟨⟩ | x) <;> rfl }
  have hblock : ((M.submatrix e e).submatrix id σ).submatrix eqSum.symm eqSum.symm =
      Matrix.fromBlocks 1 0 (Matrix.of fun i _ ↦ A (rowE i) v₂) (A.submatrix rowE colE) := by
    ext x y; rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · change M (e none) (e (σ none)) = 1; simp [M, e, eFun, σ]
    · change M (e none) (e (σ (some y))) = 0; rcases y with ⟨⟩ | z
      · simp [M, e, eFun, σ, hv₁₂]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        simp [M, e, eFun, remVertex_ne_right z]
    · change M (e (some x)) (e (σ none)) = A (rowE x) v₂
      rcases x with ⟨⟩ | z <;> simp [M, e, eFun, σ, hv₁₂.symm, remVertex_ne_left, rowE]
    · change M (e (some x)) (e (σ (some y))) = A (rowE x) (colE y)
      rcases x with ⟨⟩ | zx <;> rcases y with ⟨⟩ | zy
      · simp [M, e, eFun, σ, hv₁₂.symm, rowE, colE]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        simp [M, e, eFun, hv₁₂.symm, rowE, colE]
      · simp [M, e, eFun, σ, remVertex_ne_left zx, rowE, colE]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        simp [M, e, eFun, remVertex_ne_left zx, rowE, colE]
  have hdet_block := congrArg Matrix.det hblock
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    hdet_swap, hMcof] at hdet_block
  exact hdet_block.symm
/-- On a weighted tree with `v₁ ≠ v₂`, `det(deletedSubmatrix T w v₁ v₂) = -distLapCofactor T w`. -/
theorem det_deletedSubmatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    (deletedSubmatrix T w v₁ v₂).det = -distLapCofactor T w := by
  rw [deletedSubmatrix_def, det_submatrix_deletedRowCol_eq_neg_cofactor _ hv₁₂,
    cofactor_weightedDistLapMatrix_apply hT hw]
theorem isUnit_deletedSubmatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    IsUnit (deletedSubmatrix T w v₁ v₂) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_deletedSubmatrix hT hw hv₁₂,
    neg_ne_zero]
  exact (distLapCofactor_pos hT hw).ne'
/-- Quadratic-form formula for off-diagonal entries of `(weightedDistLapMatrix T w).pinv` in terms
of `(deletedSubmatrix T w v₁ v₂)⁻¹`. -/
theorem pinv_weightedDistLapMatrix_apply_eq_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V}
    (hv₁₂ : v₁ ≠ v₂) :
    (weightedDistLapMatrix T w).pinv v₁ v₂ =
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ((deletedSubmatrix T w v₁ v₂)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) /
        (Fintype.card V : ℝ) ^ 2 := by
  have : Nonempty V := hT.connected.nonempty; let Sstar := shiftedDistLapMatrix T w
  let C := deletedSubmatrix T w v₁ v₂; set γ := distLapCofactor T w
  set n : ℝ := (Fintype.card V : ℝ); let oneVec : Unit ⊕ RemVertices v₁ v₂ → ℝ := fun _ ↦ 1
  have hγ_ne : γ ≠ 0 := (distLapCofactor_pos hT hw).ne'
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv_entry : (weightedDistLapMatrix T w).pinv v₁ v₂ = Sstar⁻¹ v₁ v₂ - 1 / n ^ 2 := by
    have h := congrFun (congrFun (inv_shiftedDistLapMatrix hT hw) v₁) v₂
    simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMat_apply, smul_eq_mul, mul_one] at h
    dsimp only [Sstar, n] at h ⊢; linarith
  have hSstar_symm : Sstar.IsSymm := isSymm_shiftedDistLapMatrix hw
  have hSstar_inv_entry : Sstar⁻¹ v₁ v₂ = Sstar.cofactor v₁ v₂ / (n ^ 2 * γ) := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      det_shiftedDistLapMatrix hT hw]
    have hadj_eq : Sstar.adjugate v₁ v₂ = Sstar.cofactor v₁ v₂ := by
      rw [Matrix.cofactor_apply]; exact hSstar_symm.adjugate.apply v₂ v₁
    rw [hadj_eq, div_eq_inv_mul]
  have hsub_eq : Sstar.submatrix (Sum.elim (fun _ : Unit ↦ v₂) Subtype.val)
      (Sum.elim (fun _ : Unit ↦ v₁) Subtype.val) = C + Matrix.vecMulVec oneVec oneVec := by
    ext x y; simp [Sstar, shiftedDistLapMatrix_def, C, deletedSubmatrix_def, oneVec,
      Matrix.vecMulVec_apply]
  have hC_det : C.det = -γ := det_deletedSubmatrix hT hw hv₁₂
  have hC_det_ne : C.det ≠ 0 := by rw [hC_det]; exact neg_ne_zero.mpr hγ_ne
  have hC_adj : C.adjugate = C.det • C⁻¹ := Matrix.adjugate_eq_det_smul_of_mul_eq_one
    (Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC_det_ne))
  have hcof_Sstar : Sstar.cofactor v₁ v₂ = γ * (1 + oneVec ⬝ᵥ (C⁻¹ *ᵥ oneVec)) := by
    have h1 := det_submatrix_deletedRowCol_eq_neg_cofactor Sstar hv₁₂
    rw [hsub_eq, det_add_vecMulVec_adjugate, hC_adj, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, hC_det] at h1; linarith
  change (weightedDistLapMatrix T w).pinv v₁ v₂ = (oneVec ⬝ᵥ (C⁻¹ *ᵥ oneVec)) / n ^ 2
  rw [hinv_entry, hSstar_inv_entry, hcof_Sstar]; field_simp [hn_ne, hγ_ne]; ring
/-- The `(n - 2) × (n - 2)` reformulation matrix `R` on `RemVertices v₁ v₂`. -/
noncomputable def reformulationMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) :
    Matrix (RemVertices v₁ v₂) (RemVertices v₁ v₂) ℝ := Matrix.of fun i j ↦
  if i = j then -T.weightedDist w v₂ v₁ + T.weightedDist w i.1 v₁ + T.weightedDist w v₂ i.1 +
    ∑ k : V, T.weightedDist w i.1 k
  else -T.weightedDist w v₂ v₁ + T.weightedDist w i.1 v₁ + T.weightedDist w v₂ j.1 -
    T.weightedDist w i.1 j.1
theorem reformulationMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (w : V → V → ℝ) (v₁ v₂ : V) : reformulationMatrix T w v₁ v₂ = Matrix.of fun i j ↦
      if i = j then -T.weightedDist w v₂ v₁ + T.weightedDist w i.1 v₁ + T.weightedDist w v₂ i.1 +
        ∑ k : V, T.weightedDist w i.1 k
      else -T.weightedDist w v₂ v₁ + T.weightedDist w i.1 v₁ + T.weightedDist w v₂ j.1 -
        T.weightedDist w i.1 j.1 := rfl
@[simp, grind =] theorem reformulationMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) (i : RemVertices v₁ v₂) :
    reformulationMatrix T w v₁ v₂ i i = -T.weightedDist w v₂ v₁ + T.weightedDist w i.1 v₁ +
      T.weightedDist w v₂ i.1 + ∑ k : V, T.weightedDist w i.1 k := by simp [reformulationMatrix_def]
@[simp, grind =] theorem reformulationMatrix_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) {i j : RemVertices v₁ v₂} (hij : i ≠ j) :
    reformulationMatrix T w v₁ v₂ i j = -T.weightedDist w v₂ v₁ + T.weightedDist w i.1 v₁ +
      T.weightedDist w v₂ j.1 - T.weightedDist w i.1 j.1 := by simp [reformulationMatrix_def, hij]
/-- Every diagonal entry of `reformulationMatrix T w v₁ v₂` on a weighted tree is strictly
positive. -/
theorem reformulationMatrix_diag_pos {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) (v₁ v₂ : V)
    (i : RemVertices v₁ v₂) : 0 < reformulationMatrix T w v₁ v₂ i i := by
  rw [reformulationMatrix_apply_self]
  have hsum_pos : 0 < ∑ k : V, T.weightedDist w i.1 k :=
    lt_of_lt_of_le (weightedDist_pos_of_ne hT hw (remVertex_ne_left i)) <| Finset.single_le_sum
      (fun k _ ↦ T.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) i.1 k) (Finset.mem_univ v₁)
  linarith [weightedDist_triangle hT hw v₂ i.1 v₁]
/-- Principal submatrix of `reformulationMatrix T w v₁ v₂` restricted to `E`. -/
noncomputable def reformulationSubmatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) (E : Finset (RemVertices v₁ v₂)) :
    Matrix ↥E ↥E ℝ := (reformulationMatrix T w v₁ v₂).submatrix Subtype.val Subtype.val
theorem reformulationSubmatrix_def {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (w : V → V → ℝ) (v₁ v₂ : V) (E : Finset (RemVertices v₁ v₂)) :
    reformulationSubmatrix T w v₁ v₂ E =
      (reformulationMatrix T w v₁ v₂).submatrix Subtype.val Subtype.val := rfl
@[simp, grind =] theorem reformulationSubmatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) (E : Finset (RemVertices v₁ v₂)) (i j : ↥E) :
    reformulationSubmatrix T w v₁ v₂ E i j = reformulationMatrix T w v₁ v₂ i.1 j.1 := rfl
/-- Exact determinant formula for off-diagonal entries of `(weightedDistLapMatrix T w).pinv`:
`S^\dag_{v₁, v₂} = -det(R) / (|V|² * distLapCofactor T w)`. -/
theorem pinv_weightedDistLapMatrix_eq_neg_det_reformulationMatrix {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    (weightedDistLapMatrix T w).pinv v₁ v₂ =
      -(reformulationMatrix T w v₁ v₂).det / ((Fintype.card V : ℝ) ^ 2 * distLapCofactor T w) := by
  have : Nonempty V := hT.connected.nonempty; let C := deletedSubmatrix T w v₁ v₂
  set γ := distLapCofactor T w; set n : ℝ := (Fintype.card V : ℝ)
  have hγ_ne : γ ≠ 0 := (distLapCofactor_pos hT hw).ne'
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Q : Matrix (Unit ⊕ RemVertices v₁ v₂) (Unit ⊕ RemVertices v₁ v₂) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun _ _ ↦ 1) 0 1
  let Qinv : Matrix (Unit ⊕ RemVertices v₁ v₂) (Unit ⊕ RemVertices v₁ v₂) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun _ _ ↦ -1) 0 1
  have hQQinv : Q * Qinv = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h12 : (Matrix.of fun (_ : Unit) (_ : RemVertices v₁ v₂) ↦ (-1 : ℝ)) +
        Matrix.of (fun _ _ ↦ 1) = 0 := by ext _ _; simp
    rw [h12, Matrix.fromBlocks_one]
  have hQinv_det : Qinv.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  let M := Qinvᵀ * C * Qinv
  have hM_det : M.det = -γ := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQinv_det, one_mul, mul_one]
    exact det_deletedSubmatrix hT hw hv₁₂
  have hC_det_unit : IsUnit C.det :=
    (Matrix.isUnit_iff_isUnit_det C).mp (isUnit_deletedSubmatrix hT hw hv₁₂)
  have hM_inv : M⁻¹ = Q * C⁻¹ * Qᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc M * (Q * C⁻¹ * Qᵀ)
        = Qinvᵀ * C * (Qinv * Q) * C⁻¹ * Qᵀ := by simp only [M, Matrix.mul_assoc]
      _ = Qinvᵀ * (C * C⁻¹) * Qᵀ := by
          rw [mul_eq_one_comm.mp hQQinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv C hC_det_unit, Matrix.mul_one, ← Matrix.transpose_mul,
            hQQinv, Matrix.transpose_one]
  have h1c1 : (Q * C⁻¹ * Qᵀ) (.inl ()) (.inl ()) =
      (fun _ ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) := by
    have hQrow : ∀ x : Unit ⊕ RemVertices v₁ v₂, Q (.inl ()) x = 1 := by
      rintro (⟨⟩ | z) <;> simp [Q]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hQrow, one_mul, mul_one, dotProduct,
      Matrix.mulVec]
    exact Finset.sum_comm
  have hM_block22 : M.toBlocks₂₂ = reformulationMatrix T w v₁ v₂ := by
    ext i j
    have hQinv_col : ∀ (z : RemVertices v₁ v₂) (x : Unit ⊕ RemVertices v₁ v₂),
        Qinv x (.inr z) = match x with | .inl () => -1 | .inr k => if k = z then 1 else 0 := by
      intro z x; rcases x with ⟨⟩ | k <;> simp [Qinv, Matrix.one_apply]
    have hMij : M (.inr i) (.inr j) = C (.inl ()) (.inl ()) - C (.inr i) (.inl ()) -
        C (.inl ()) (.inr j) + C (.inr i) (.inr j) := by
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fintype.sum_unique, hQinv_col, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    change M (.inr i) (.inr j) = reformulationMatrix T w v₁ v₂ i j; rw [hMij]
    have hC11 : C (.inl ()) (.inl ()) = -T.weightedDist w v₂ v₁ :=
      weightedDistLapMatrix_apply_of_ne T w hv₁₂.symm
    have hCi1 : C (.inr i) (.inl ()) = -T.weightedDist w i.1 v₁ :=
      weightedDistLapMatrix_apply_of_ne T w (remVertex_ne_left i)
    have hC1j : C (.inl ()) (.inr j) = -T.weightedDist w v₂ j.1 :=
      weightedDistLapMatrix_apply_of_ne T w (remVertex_ne_right j).symm
    rw [hC11, hCi1, hC1j]; by_cases hij : i = j
    · subst hij
      have hCii : C (.inr i) (.inr i) = ∑ k : V, T.weightedDist w i.1 k := by
        simpa [C, deletedSubmatrix_def] using (weightedDistLapMatrix_apply_self T w i.1).trans
          (weightedTransmission_eq_sum_weightedDist hw i.1)
      rw [hCii, reformulationMatrix_apply_self]; ring
    · have hCij : C (.inr i) (.inr j) = -T.weightedDist w i.1 j.1 :=
        weightedDistLapMatrix_apply_of_ne T w (fun h ↦ hij (Subtype.ext h))
      rw [hCij, reformulationMatrix_apply_of_ne T w v₁ v₂ hij]; ring
  have hMinv_11 : M⁻¹ (.inl ()) (.inl ()) = -(reformulationMatrix T w v₁ v₂).det / γ := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hM_det,
      Matrix.adjugate_apply]
    have hupd : M.updateRow (.inl ()) (Pi.single (.inl ()) 1) =
        Matrix.fromBlocks 1 0 M.toBlocks₂₁ M.toBlocks₂₂ := by
      ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;>
        simp [Matrix.updateRow_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    change (-γ)⁻¹ * (M.updateRow (.inl ()) (Pi.single (.inl ()) 1)).det =
      -(reformulationMatrix T w v₁ v₂).det / γ
    rw [hupd, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, hM_block22]; field_simp [hγ_ne]
  rw [pinv_weightedDistLapMatrix_apply_eq_quadratic hT hw hv₁₂]
  change ((fun _ ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) / n ^ 2 =
    -(reformulationMatrix T w v₁ v₂).det / (n ^ 2 * γ)
  rw [← h1c1, ← hM_inv, hMinv_11]; field_simp [hn_ne, hγ_ne]
/-- Sign reformulation equivalence: on a weighted tree with `v₁ ≠ v₂`,
`(weightedDistLapMatrix T w).pinv v₁ v₂ ≤ 0` iff `0 ≤ (reformulationMatrix T w v₁ v₂).det`. -/
theorem pinv_weightedDistLapMatrix_nonpos_iff_det_reformulationMatrix_nonneg {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    (weightedDistLapMatrix T w).pinv v₁ v₂ ≤ 0 ↔ 0 ≤ (reformulationMatrix T w v₁ v₂).det := by
  have : Nonempty V := hT.connected.nonempty
  rw [pinv_weightedDistLapMatrix_eq_neg_det_reformulationMatrix hT hw hv₁₂]
  have hden : 0 < (Fintype.card V : ℝ) ^ 2 * distLapCofactor T w :=
    mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)) (distLapCofactor_pos hT hw)
  rw [div_nonpos_iff]; refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨by linarith, hden.le⟩⟩
  rcases h with ⟨_, hle⟩ | ⟨hle, _⟩ <;> linarith

end Reformulation

end Papers.arxiv_2207_12402

end
