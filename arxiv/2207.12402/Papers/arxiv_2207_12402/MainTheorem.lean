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

public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Papers.arxiv_2207_12402.Benchmarks
public import Papers.arxiv_2207_12402.BlockFactorization
public import Papers.arxiv_2207_12402.Preliminaries
public import Papers.arxiv_2207_12402.SubmatrixPosSemidef

/-!
# Moore–Penrose Inverse of Distance Laplacians of Trees are Z-Matrices

This module completes the determinant-nonnegativity chain on the hierarchical tree partition of the
reformulation matrix `R`, proves the main theorem that the Moore–Penrose pseudoinverse of the
weighted (and unweighted) distance Laplacian of any finite tree is a Z-matrix, establishes the
irreducible singular M-matrix and group-inverse corollaries, and verifies the general partition
definitions and main theorems on the illustrative 16-vertex tree `tree16`, in Lean with standard
axioms.

## Main declarations

- **Determinant nonnegativity chain**:
  `posSemidef_reformulationSubmatrix_blockV_of_pos`, `det_reformulationSubmatrix_blockV_nonneg`,
  `posSemidef_reformulationSubmatrix_setQ`, `det_reformulationSubmatrix_setQ_nonneg`,
  `det_reformulationSubmatrix_setU_nonneg`, `det_reformulationSubmatrix_setVA_nonneg`,
  `posSemidef_reformulationSubmatrix_setW`, `det_reformulationSubmatrix_setW_nonneg`,
  `det_reformulationSubmatrix_setVB_nonneg`, `det_reformulationSubmatrix_setV1_nonneg`,
  `det_reformulationMatrix_nonneg`.
- **Main Z-matrix theorem**:
  `pinv_weightedDistLapMatrix_apply_nonpos`, `isZMatrix_pinv_weightedDistLapMatrix`,
  `pinv_distLapMatrix_apply_nonpos`, `isZMatrix_pinv_distLapMatrix`.
- **Irreducible M-matrix and group-inverse corollaries**:
  `isBlockIrreducible_weightedDistLapMatrix`, `isBlockIrreducible_distLapMatrix`,
  `isSingularMMatrix_weightedDistLapMatrix`, `isMMatrix_weightedDistLapMatrix`,
  `isSingularMMatrix_distLapMatrix`, `isMMatrix_distLapMatrix`,
  `pinv_weightedDistLapMatrix_mulVec_one_eq_zero`, `pinv_distLapMatrix_mulVec_one_eq_zero`,
  `isSingularMMatrix_pinv_weightedDistLapMatrix`, `isMMatrix_pinv_weightedDistLapMatrix`,
  `isSingularMMatrix_pinv_distLapMatrix`, `isMMatrix_pinv_distLapMatrix`,
  `isGroupInvertible_weightedDistLapMatrix`, `drazinInverse_weightedDistLapMatrix_eq_pinv`,
  `isGroupInvertible_distLapMatrix`, `drazinInverse_distLapMatrix_eq_pinv`,
  `isGroupInvertible_treeConductanceLapMatrix`, `drazinInverse_treeConductanceLapMatrix_eq_pinv`,
  `isGroupInvertible_lapMatrix`, `drazinInverse_lapMatrix_eq_pinv`,
  `isMMatrix_drazinInverse_weightedDistLapMatrix`, `isMMatrix_drazinInverse_distLapMatrix`.
- **Illustrative 16-vertex tree `tree16` verification**:
  `compV1Prime_tree16`, `rootNeighborCard_tree16_zero`, `map_setV1_tree16`, `map_setVA_tree16`,
  `map_setVB_tree16`, `internalPathCount_tree16`, `internalPathVertex_zero_tree16`,
  `internalPathVertex_one_tree16`, `map_setU_zero_tree16`, `map_setU_one_tree16`,
  `compQCount_zero_tree16`, `image_map_setQ_zero_tree16`, `compWCount_tree16`,
  `image_map_setW_tree16`, `isZMatrix_pinv_distLapMatrix_tree16`,
  `isMMatrix_pinv_distLapMatrix_tree16`, `isSingularMMatrix_pinv_distLapMatrix_tree16`,
  `isBlockIrreducible_distLapMatrix_tree16`.

## Source correspondence

Corresponds to `arXiv:2207.12402` (`main.tex`, lines 172–179 and
650–1171):
- Section 3.4 Lemma : `posSemidef_reformulationSubmatrix_blockV_of_pos`,
  `det_reformulationSubmatrix_blockV_nonneg`.
- Section 3.8 Lemma (iii): `posSemidef_reformulationSubmatrix_setQ`,
  `det_reformulationSubmatrix_setQ_nonneg`, `det_reformulationSubmatrix_setU_nonneg`.
- Section 3.8 Lemma : `det_reformulationSubmatrix_setVA_nonneg`.
- Section 3.9 Lemma (ii)–(iii): `posSemidef_reformulationSubmatrix_setW`,
  `det_reformulationSubmatrix_setW_nonneg`, `det_reformulationSubmatrix_setVB_nonneg`.
- Section 3.9 Lemma : `det_reformulationSubmatrix_setV1_nonneg`.
- Section 3.10 Theorem : `det_reformulationMatrix_nonneg`,
  `pinv_weightedDistLapMatrix_apply_nonpos`, `isZMatrix_pinv_weightedDistLapMatrix`,
  `pinv_distLapMatrix_apply_nonpos`, `isZMatrix_pinv_distLapMatrix`.
- Section 1 irreducible M-matrix and group-inverse corollaries (lines 172–179):
  `isBlockIrreducible_weightedDistLapMatrix`, `isBlockIrreducible_distLapMatrix`,
  `isSingularMMatrix_weightedDistLapMatrix`, `isMMatrix_weightedDistLapMatrix`,
  `isSingularMMatrix_pinv_weightedDistLapMatrix`, `isMMatrix_pinv_weightedDistLapMatrix`,
  `drazinInverse_weightedDistLapMatrix_eq_pinv`, `drazinInverse_distLapMatrix_eq_pinv`,
  `drazinInverse_treeConductanceLapMatrix_eq_pinv`, `drazinInverse_lapMatrix_eq_pinv`.
- Sections 3.3–3.9 Figure 1  verification on `tree16`:
  `compV1Prime_tree16`, `map_setV1_tree16`, `map_setVA_tree16`, `map_setVB_tree16`,
  `internalPathCount_tree16`, `map_setU_zero_tree16`, `map_setU_one_tree16`,
  `compQCount_zero_tree16`, `image_map_setQ_zero_tree16`, `compWCount_tree16`,
  `image_map_setW_tree16`, `isZMatrix_pinv_distLapMatrix_tree16`,
  `isMMatrix_pinv_distLapMatrix_tree16`.

## Formalization Notes

None.
-/

@[expose] public section

open Function
open scoped BigOperators Matrix Sym2

namespace Papers.arxiv_2207_12402

/-! ### 1. Determinant Nonnegativity Chain for the Reformulation Matrix `R` -/

section DetNonnegChain

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ}

/-- For every non-initial root-deletion block `blockV hT hv₁₂ j` (`0 < j.val`), the principal
submatrix `reformulationSubmatrix T w v₁ v₂ (blockV hT hv₁₂ j)` is positive semidefinite. -/
theorem posSemidef_reformulationSubmatrix_blockV_of_pos (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    {j : Fin (rootNeighborCard T v₁)} (hj : 0 < j.val) :
    (reformulationSubmatrix T w v₁ v₂ (blockV hT hv₁₂ j)).PosSemidef :=
  posSemidef_reformulationSubmatrix_of_componentCompl hT hw
    (left_mem_treePath hT v₁ v₂)
    (fun _ hz ↦ ne_left_of_mem_blockV hT hv₁₂ j hz)
    (fun _ ↦ connected_induce_blockV_of_pos hT hv₁₂ hj)
    (fun _ hz _ hy₁ hadj ↦ mem_blockV_of_adj_of_pos hT hv₁₂ hj hz hy₁ hadj)

/-- For every non-initial root-deletion block `blockV hT hv₁₂ j` (`0 < j.val`), the determinant of
`reformulationSubmatrix T w v₁ v₂ (blockV hT hv₁₂ j)` is nonnegative. -/
theorem det_reformulationSubmatrix_blockV_nonneg (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    {j : Fin (rootNeighborCard T v₁)} (hj : 0 < j.val) :
    0 ≤ (reformulationSubmatrix T w v₁ v₂ (blockV hT hv₁₂ j)).det :=
  (posSemidef_reformulationSubmatrix_blockV_of_pos hT hw hv₁₂ hj).det_nonneg

/-- For every internal geodesic index `i` and sub-component index `k`, the principal submatrix
`reformulationSubmatrix T w v₁ v₂ (setQ hT w hv₁₂ i k)` is positive semidefinite. -/
theorem posSemidef_reformulationSubmatrix_setQ (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) :
    (reformulationSubmatrix T w v₁ v₂ (setQ hT w hv₁₂ i k)).PosSemidef :=
  posSemidef_reformulationSubmatrix_of_componentCompl hT hw
    (internalPathVertex_mem_treePath hT hv₁₂ i)
    (fun _ hz ↦ ne_internalPathVertex_of_mem_setQ hT w hv₁₂ i k hz)
    (fun _ ↦ connected_induce_setQ hT w hv₁₂ i k)
    (fun _ hz _ hy hadj ↦ mem_setQ_of_adj hT hw hv₁₂ i k hz hy hadj)

/-- For every internal geodesic index `i` and sub-component index `k`, the determinant of
`reformulationSubmatrix T w v₁ v₂ (setQ hT w hv₁₂ i k)` is nonnegative. -/
theorem det_reformulationSubmatrix_setQ_nonneg (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) (k : Fin (compQCount hT w hv₁₂ i)) :
    0 ≤ (reformulationSubmatrix T w v₁ v₂ (setQ hT w hv₁₂ i k)).det :=
  (posSemidef_reformulationSubmatrix_setQ hT hw hv₁₂ i k).det_nonneg

/-- For every internal geodesic block `setU hT w hv₁₂ i`, the determinant of
`reformulationSubmatrix T w v₁ v₂ (setU hT w hv₁₂ i)` is nonnegative. -/
theorem det_reformulationSubmatrix_setU_nonneg (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    (i : Fin (internalPathCount hT v₁ v₂)) :
    0 ≤ (reformulationSubmatrix T w v₁ v₂ (setU hT w hv₁₂ i)).det := by
  rw [det_reformulationSubmatrix_setU hT hw hv₁₂ i]
  exact mul_nonneg (reformulationMatrix_diag_pos hT hw v₁ v₂ (internalPathVertex hT hv₁₂ i)).le
    (Finset.prod_nonneg fun k _ ↦ det_reformulationSubmatrix_setQ_nonneg hT hw hv₁₂ i k)

/-- The determinant of the principal submatrix `reformulationSubmatrix T w v₁ v₂ (setVA hT hv₁₂)`
on `V_A` is nonnegative. -/
theorem det_reformulationSubmatrix_setVA_nonneg (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    0 ≤ (reformulationSubmatrix T w v₁ v₂ (setVA hT hv₁₂)).det := by
  rw [det_reformulationSubmatrix_setVA hT hw hv₁₂]
  exact Finset.prod_nonneg fun i _ ↦ det_reformulationSubmatrix_setU_nonneg hT hw hv₁₂ i

/-- For every connected component `setW hT hv₁₂ ν` of `[V_B]`, the principal submatrix
`reformulationSubmatrix T w v₁ v₂ (setW hT hv₁₂ ν)` is positive semidefinite. -/
theorem posSemidef_reformulationSubmatrix_setW (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    (ν : Fin (compWCount hT hv₁₂)) :
    (reformulationSubmatrix T w v₁ v₂ (setW hT hv₁₂ ν)).PosSemidef :=
  posSemidef_reformulationSubmatrix_of_componentCompl hT hw
    (right_mem_treePath hT v₁ v₂)
    (fun _ hz ↦ ne_right_of_mem_setW hT hv₁₂ ν hz)
    (fun _ ↦ connected_induce_setW hT hv₁₂ ν)
    (fun _ hz _ hy₂ hadj ↦ mem_setW_of_adj hT hv₁₂ ν hz hy₂ hadj)

/-- For every connected component `setW hT hv₁₂ ν` of `[V_B]`, the determinant of
`reformulationSubmatrix T w v₁ v₂ (setW hT hv₁₂ ν)` is nonnegative. -/
theorem det_reformulationSubmatrix_setW_nonneg (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂)
    (ν : Fin (compWCount hT hv₁₂)) :
    0 ≤ (reformulationSubmatrix T w v₁ v₂ (setW hT hv₁₂ ν)).det :=
  (posSemidef_reformulationSubmatrix_setW hT hw hv₁₂ ν).det_nonneg

/-- The determinant of the principal submatrix `reformulationSubmatrix T w v₁ v₂ (setVB hT hv₁₂)`
on `V_B` is nonnegative. -/
theorem det_reformulationSubmatrix_setVB_nonneg (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    0 ≤ (reformulationSubmatrix T w v₁ v₂ (setVB hT hv₁₂)).det := by
  rw [det_reformulationSubmatrix_setVB hT hw hv₁₂]
  exact Finset.prod_nonneg fun ν _ ↦ det_reformulationSubmatrix_setW_nonneg hT hw hv₁₂ ν

/-- The determinant of the principal submatrix `reformulationSubmatrix T w v₁ v₂ (setV1 hT hv₁₂)`
on `V_1` is nonnegative. -/
theorem det_reformulationSubmatrix_setV1_nonneg (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    0 ≤ (reformulationSubmatrix T w v₁ v₂ (setV1 hT hv₁₂)).det := by
  rw [det_reformulationSubmatrix_setV1 hT hw hv₁₂]
  exact mul_nonneg (det_reformulationSubmatrix_setVA_nonneg hT hw hv₁₂)
    (det_reformulationSubmatrix_setVB_nonneg hT hw hv₁₂)

/-- On any finite positively edge-weighted tree `T`, the reformulation matrix
`reformulationMatrix T w v₁ v₂` for distinct vertices `v₁ ≠ v₂` has nonnegative determinant. -/
theorem det_reformulationMatrix_nonneg (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    0 ≤ (reformulationMatrix T w v₁ v₂).det := by
  rw [det_reformulationMatrix_eq_prod_blockV hT hw hv₁₂]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi : i = ⟨0, rootNeighborCard_pos hT hv₁₂⟩ := Fin.ext hi0
    rw [hi, ← setV1_def]
    exact det_reformulationSubmatrix_setV1_nonneg hT hw hv₁₂
  · exact det_reformulationSubmatrix_blockV_nonneg hT hw hv₁₂ hipos

end DetNonnegChain

/-! ### 2. Main Z-Matrix Theorem for Weighted and Unweighted Tree Distance Laplacians -/

section MainTheorem

/-- Every off-diagonal entry of the Moore–Penrose pseudoinverse of the weighted distance Laplacian
of a finite positively edge-weighted tree is nonpositive. -/
theorem pinv_weightedDistLapMatrix_apply_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    (weightedDistLapMatrix T w).pinv v₁ v₂ ≤ 0 :=
  (pinv_weightedDistLapMatrix_nonpos_iff_det_reformulationMatrix_nonneg hT hw hv₁₂).mpr
    (det_reformulationMatrix_nonneg hT hw hv₁₂)

/-- **Main Theorem (Weighted Tree)**: The Moore–Penrose pseudoinverse of the weighted distance
Laplacian matrix of a finite positively edge-weighted tree is a Z-matrix. -/
theorem isZMatrix_pinv_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).pinv.IsZMatrix :=
  Matrix.isZMatrix_iff.mpr fun _ _ hij ↦ pinv_weightedDistLapMatrix_apply_nonpos hT hw hij

/-- Every off-diagonal entry of the Moore–Penrose pseudoinverse of the unweighted distance
Laplacian `T.distLapMatrix ℝ` of a finite tree is nonpositive. -/
theorem pinv_distLapMatrix_apply_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) :
    (T.distLapMatrix ℝ).pinv v₁ v₂ ≤ 0 := by
  rw [← weightedDistLapMatrix_one_eq_distLapMatrix]
  exact pinv_weightedDistLapMatrix_apply_nonpos hT (T.isPosEdgeWeight_const one_pos) hv₁₂

/-- **Main Theorem (Unweighted Tree)**: The Moore–Penrose pseudoinverse of the distance Laplacian
matrix `T.distLapMatrix ℝ` of a finite tree is a Z-matrix. -/
theorem isZMatrix_pinv_distLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T.distLapMatrix ℝ).pinv.IsZMatrix := by
  rw [← weightedDistLapMatrix_one_eq_distLapMatrix]
  exact isZMatrix_pinv_weightedDistLapMatrix hT (T.isPosEdgeWeight_const one_pos)

end MainTheorem

/-! ### 3. Irreducible Singular M-Matrix and Group-Inverse Corollaries -/

section MMatrixAndGroupInverseCorollaries

/-- The weighted distance Laplacian of a finite positively edge-weighted tree is
block-irreducible. -/
theorem isBlockIrreducible_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).IsBlockIrreducible := by
  rw [Matrix.isBlockIrreducible_iff, Matrix.isBlockReducible_iff]
  refine ⟨hT.connected.nonempty, ?_⟩
  rintro ⟨s, ⟨j, hj⟩, hs_ne, hzero⟩
  have hnot_all : ∃ i : V, i ∉ s := by
    by_contra hall; push Not at hall
    exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i, hi⟩ := hnot_all
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  have hneg : weightedDistLapMatrix T w i j < 0 := by
    rw [weightedDistLapMatrix_apply_of_ne T w hij]
    exact neg_lt_zero.mpr (weightedDist_pos_of_ne hT hw hij)
  exact hneg.ne (hzero i hi j hj)

/-- The unweighted distance Laplacian `T.distLapMatrix ℝ` of a finite tree is block-irreducible. -/
theorem isBlockIrreducible_distLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T.distLapMatrix ℝ).IsBlockIrreducible := by
  rw [← weightedDistLapMatrix_one_eq_distLapMatrix]
  exact isBlockIrreducible_weightedDistLapMatrix hT (T.isPosEdgeWeight_const one_pos)

/-- The weighted distance Laplacian of a finite positively edge-weighted tree is a singular
M-matrix. -/
theorem isSingularMMatrix_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).IsSingularMMatrix := by
  have : Nonempty V := hT.connected.nonempty
  exact (isZMatrix_weightedDistLapMatrix hw).isSingularMMatrix_of_exists_pos_mulVec_eq_zero
    ⟨fun _ ↦ 1, fun _ ↦ one_pos, weightedDistLapMatrix_mulVec_one_eq_zero T w⟩

/-- The weighted distance Laplacian of a finite positively edge-weighted tree is an M-matrix. -/
theorem isMMatrix_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).IsMMatrix :=
  (isSingularMMatrix_weightedDistLapMatrix hT hw).isMMatrix

/-- The unweighted distance Laplacian `T.distLapMatrix ℝ` of a finite tree is a singular M-matrix.
-/
theorem isSingularMMatrix_distLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T.distLapMatrix ℝ).IsSingularMMatrix := by
  rw [← weightedDistLapMatrix_one_eq_distLapMatrix]
  exact isSingularMMatrix_weightedDistLapMatrix hT (T.isPosEdgeWeight_const one_pos)

/-- The unweighted distance Laplacian `T.distLapMatrix ℝ` of a finite tree is an M-matrix. -/
theorem isMMatrix_distLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T.distLapMatrix ℝ).IsMMatrix :=
  (isSingularMMatrix_distLapMatrix hT).isMMatrix

/-- Under positive symmetric edge weights, the weighted distance Laplacian `weightedDistLapMatrix`
is group invertible. -/
theorem isGroupInvertible_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    IsGroupInvertible (weightedDistLapMatrix T w) :=
  (isHermitian_weightedDistLapMatrix hw).isGroupInvertible

/-- Under positive symmetric edge weights, the group (Drazin) inverse of `weightedDistLapMatrix T w`
coincides with its Moore–Penrose pseudoinverse. -/
theorem drazinInverse_weightedDistLapMatrix_eq_pinv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    drazinInverse (weightedDistLapMatrix T w) = (weightedDistLapMatrix T w).pinv :=
  (isHermitian_weightedDistLapMatrix hw).drazinInverse_eq_pinv

/-- On any finite simple graph `T`, `T.distLapMatrix ℝ` is group invertible. -/
theorem isGroupInvertible_distLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) :
    IsGroupInvertible (T.distLapMatrix ℝ) := by
  rw [← weightedDistLapMatrix_one_eq_distLapMatrix]
  exact isGroupInvertible_weightedDistLapMatrix (T.isPosEdgeWeight_const one_pos)

/-- On any finite simple graph `T`, the group (Drazin) inverse of `T.distLapMatrix ℝ` coincides
with its Moore–Penrose pseudoinverse. -/
theorem drazinInverse_distLapMatrix_eq_pinv {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) :
    drazinInverse (T.distLapMatrix ℝ) = (T.distLapMatrix ℝ).pinv := by
  rw [← weightedDistLapMatrix_one_eq_distLapMatrix]
  exact drazinInverse_weightedDistLapMatrix_eq_pinv (T.isPosEdgeWeight_const one_pos)

/-- Under positive symmetric edge weights, `treeConductanceLapMatrix T w` is group invertible. -/
theorem isGroupInvertible_treeConductanceLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    IsGroupInvertible (treeConductanceLapMatrix T w) :=
  (posSemidef_treeConductanceLapMatrix hw).isHermitian.isGroupInvertible

/-- Under positive symmetric edge weights, the group (Drazin) inverse of
`treeConductanceLapMatrix T w` coincides with its Moore–Penrose pseudoinverse. -/
theorem drazinInverse_treeConductanceLapMatrix_eq_pinv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    drazinInverse (treeConductanceLapMatrix T w) = (treeConductanceLapMatrix T w).pinv :=
  (posSemidef_treeConductanceLapMatrix hw).isHermitian.drazinInverse_eq_pinv

/-- On any finite simple graph `T`, the classical Laplacian `T.lapMatrix ℝ` is group invertible. -/
theorem isGroupInvertible_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    IsGroupInvertible (T.lapMatrix ℝ) :=
  (posSemidef_tree_lapMatrix T).isHermitian.isGroupInvertible

/-- On any finite simple graph `T`, the group (Drazin) inverse of the classical Laplacian
`T.lapMatrix ℝ` coincides with its Moore–Penrose pseudoinverse. -/
theorem drazinInverse_lapMatrix_eq_pinv {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    drazinInverse (T.lapMatrix ℝ) = (T.lapMatrix ℝ).pinv :=
  (posSemidef_tree_lapMatrix T).isHermitian.drazinInverse_eq_pinv

/-- Under positive symmetric edge weights, `(weightedDistLapMatrix T w).pinv` annihilates the
all-ones vector. -/
theorem pinv_weightedDistLapMatrix_mulVec_one_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).pinv *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  let S := weightedDistLapMatrix T w
  have hdraz := Matrix.IsGroupInvertible.isDrazinInverseOf_drazinInverse
    (isGroupInvertible_weightedDistLapMatrix hw)
  rw [drazinInverse_weightedDistLapMatrix_eq_pinv hw] at hdraz
  obtain ⟨_, hXMX, hcomm⟩ := Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp hdraz
  calc S.pinv *ᵥ (fun _ ↦ (1 : ℝ))
      = (S.pinv * S * S.pinv) *ᵥ (fun _ ↦ (1 : ℝ)) := by rw [hXMX]
    _ = (S.pinv * (S.pinv * S)) *ᵥ (fun _ ↦ (1 : ℝ)) := by rw [Matrix.mul_assoc, hcomm]
    _ = S.pinv *ᵥ (S.pinv *ᵥ (S *ᵥ fun _ ↦ (1 : ℝ))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = 0 := by
        rw [weightedDistLapMatrix_mulVec_one_eq_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- On any finite simple graph `T`, `(T.distLapMatrix ℝ).pinv` annihilates the all-ones vector. -/
@[simp, grind =]
theorem pinv_distLapMatrix_mulVec_one_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) :
    (T.distLapMatrix ℝ).pinv *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [← weightedDistLapMatrix_one_eq_distLapMatrix]
  exact pinv_weightedDistLapMatrix_mulVec_one_eq_zero (T.isPosEdgeWeight_const one_pos)

/-- The Moore–Penrose pseudoinverse of the weighted distance Laplacian of a finite positively
edge-weighted tree is a singular M-matrix. -/
theorem isSingularMMatrix_pinv_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).pinv.IsSingularMMatrix := by
  have : Nonempty V := hT.connected.nonempty
  exact (isZMatrix_pinv_weightedDistLapMatrix hT hw).isSingularMMatrix_of_exists_pos_mulVec_eq_zero
    ⟨fun _ ↦ 1, fun _ ↦ one_pos, pinv_weightedDistLapMatrix_mulVec_one_eq_zero hw⟩

/-- The Moore–Penrose pseudoinverse of the weighted distance Laplacian of a finite positively
edge-weighted tree is an M-matrix. -/
theorem isMMatrix_pinv_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (weightedDistLapMatrix T w).pinv.IsMMatrix :=
  (isSingularMMatrix_pinv_weightedDistLapMatrix hT hw).isMMatrix

/-- The Moore–Penrose pseudoinverse of the unweighted distance Laplacian `T.distLapMatrix ℝ` of a
finite tree is a singular M-matrix. -/
theorem isSingularMMatrix_pinv_distLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T.distLapMatrix ℝ).pinv.IsSingularMMatrix := by
  rw [← weightedDistLapMatrix_one_eq_distLapMatrix]
  exact isSingularMMatrix_pinv_weightedDistLapMatrix hT (T.isPosEdgeWeight_const one_pos)

/-- The Moore–Penrose pseudoinverse of the unweighted distance Laplacian `T.distLapMatrix ℝ` of a
finite tree is an M-matrix. -/
theorem isMMatrix_pinv_distLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T.distLapMatrix ℝ).pinv.IsMMatrix :=
  (isSingularMMatrix_pinv_distLapMatrix hT).isMMatrix

/-- The group (Drazin) inverse of the weighted distance Laplacian of a finite positively
edge-weighted tree is an M-matrix. -/
theorem isMMatrix_drazinInverse_weightedDistLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w) :
    (drazinInverse (weightedDistLapMatrix T w)).IsMMatrix := by
  rw [drazinInverse_weightedDistLapMatrix_eq_pinv hw]
  exact isMMatrix_pinv_weightedDistLapMatrix hT hw

/-- The group (Drazin) inverse of the unweighted distance Laplacian `T.distLapMatrix ℝ` of a finite
tree is an M-matrix. -/
theorem isMMatrix_drazinInverse_distLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (drazinInverse (T.distLapMatrix ℝ)).IsMMatrix := by
  rw [drazinInverse_distLapMatrix_eq_pinv]
  exact isMMatrix_pinv_distLapMatrix hT

end MMatrixAndGroupInverseCorollaries

/-! ### 4. Intended-Domain Non-Vacuity and Illustrative `tree16` Partition Verification -/

section Tree16Verification

private lemma treePath_tree16_zero (v : Fin 16) :
    treePath isTree_tree16 0 v = tree16RootPath v :=
  treePath_eq_of_isPath isTree_tree16 (isPath_tree16RootPath v)

/-- On `tree16` with `v₁ = 0` ("1") and `v₂ = 1` ("2"), the first step vertex along the geodesic
path from `0` to `1` is `2` ("3"). -/
theorem firstStepVertex_tree16 :
    firstStepVertex isTree_tree16 (by decide : (0 : Fin 16) ≠ 1) = 2 := by
  rw [firstStepVertex_def, treePath_tree16_zero]
  rfl

/-- Vertex `0` ("1") has `rootNeighborCard` equal to `3` in `tree16`. -/
theorem rootNeighborCard_tree16_zero : rootNeighborCard tree16 0 = 3 := by
  rw [rootNeighborCard_eq_degree, degree_tree16_zero]

/-- On `tree16`, the root-deletion component `compV1Prime` containing `1` ("2") equals
`tree16V1Prime`. -/
theorem compV1Prime_tree16 :
    compV1Prime isTree_tree16 (by decide : (0 : Fin 16) ≠ 1) = tree16V1Prime := by
  rw [compV1Prime_def, firstStepVertex_tree16]
  exact SimpleGraph.edgeSide_eq_of_forall_adj connected_tree16.preconnected
    (by decide) (by decide) (by decide)

/-- On `tree16`, the underlying vertex set of `setV1` equals `tree16V1`. -/
theorem map_setV1_tree16 :
    (setV1 isTree_tree16 (by decide : (0 : Fin 16) ≠ 1)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = tree16V1 := by
  rw [map_setV1_eq_erase_compV1Prime, compV1Prime_tree16, tree16V1_eq_erase]

/-- On `tree16`, the underlying vertex set of `setVA` equals `tree16VA`. -/
theorem map_setVA_tree16 :
    (setVA isTree_tree16 (by decide : (0 : Fin 16) ≠ 1)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = tree16VA := by
  ext y
  rw [mem_tree16VA_iff, ← map_setV1_tree16, Finset.mem_map, Finset.mem_map]
  simp only [Function.Embedding.coeFn_mk, mem_setVA]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    rw [treePath_tree16_zero] at hz2
    exact ⟨⟨z, hz1, rfl⟩, hz2⟩
  · rintro ⟨⟨z, hz1, rfl⟩, hz2⟩
    rw [← treePath_tree16_zero] at hz2
    exact ⟨z, ⟨hz1, hz2⟩, rfl⟩

/-- On `tree16`, the underlying vertex set of `setVB` equals `tree16VB`. -/
theorem map_setVB_tree16 :
    (setVB isTree_tree16 (by decide : (0 : Fin 16) ≠ 1)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = tree16VB := by
  ext y
  rw [mem_tree16VB_iff, ← map_setV1_tree16, Finset.mem_map, Finset.mem_map]
  simp only [Function.Embedding.coeFn_mk, mem_setVB]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    rw [treePath_tree16_zero] at hz2
    exact ⟨⟨z, hz1, rfl⟩, hz2⟩
  · rintro ⟨⟨z, hz1, rfl⟩, hz2⟩
    rw [← treePath_tree16_zero] at hz2
    exact ⟨z, ⟨hz1, hz2⟩, rfl⟩

/-- On `tree16`, there are `2` internal vertices along the geodesic between `0` ("1") and `1` ("2").
-/
theorem internalPathCount_tree16 : internalPathCount isTree_tree16 (0 : Fin 16) 1 = 2 := by
  rw [internalPathCount_def, treePath_tree16_zero]
  rfl

/-- On `tree16`, the first internal geodesic vertex `u₁` (`i = 0`) equals `2` ("3"). -/
theorem internalPathVertex_zero_tree16 :
    (internalPathVertex isTree_tree16 (by decide : (0 : Fin 16) ≠ 1)
      ⟨0, by rw [internalPathCount_tree16]; decide⟩).1 = 2 := by
  rw [internalPathVertex_val, treePath_tree16_zero]
  rfl

/-- On `tree16`, the second internal geodesic vertex `u₂` (`i = 1`) equals `3` ("4"). -/
theorem internalPathVertex_one_tree16 :
    (internalPathVertex isTree_tree16 (by decide : (0 : Fin 16) ≠ 1)
      ⟨1, by rw [internalPathCount_tree16]; decide⟩).1 = 3 := by
  rw [internalPathVertex_val, treePath_tree16_zero]
  rfl

/-- On `tree16` with unit edge weights, the first Voronoi-like block `setU` (`i = 0`) maps to
`tree16U1`. -/
theorem map_setU_zero_tree16 :
    (setU isTree_tree16 (fun _ _ ↦ 1) (by decide : (0 : Fin 16) ≠ 1)
      ⟨0, by rw [internalPathCount_tree16]; decide⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩ = tree16U1 := by
  let i₀ : Fin (internalPathCount isTree_tree16 0 1) :=
    ⟨0, by rw [internalPathCount_tree16]; decide⟩
  let i₁ : Fin (internalPathCount isTree_tree16 0 1) :=
    ⟨1, by rw [internalPathCount_tree16]; decide⟩
  ext y
  rw [mem_tree16U1_iff, ← map_setVA_tree16, Finset.mem_map, Finset.mem_map]
  simp only [Function.Embedding.coeFn_mk, mem_setU]
  constructor
  · rintro ⟨z, ⟨hzVA, hmin⟩, rfl⟩
    have hle := hmin i₁ (fun h ↦ by have := congrArg Fin.val h; norm_num [i₁, i₀] at this)
    rw [internalPathVertex_zero_tree16, internalPathVertex_one_tree16,
      weightedDist_one_eq_dist, weightedDist_one_eq_dist, Nat.cast_le] at hle
    exact ⟨⟨z, hzVA, rfl⟩, hle⟩
  · rintro ⟨⟨z, hzVA, rfl⟩, hle⟩
    refine ⟨z, ⟨hzVA, fun j hj ↦ ?_⟩, rfl⟩
    have hj_eq : j = i₁ := by
      ext
      have hj_lt : j.val < 2 := j.2.trans_eq internalPathCount_tree16
      have hj_ne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      change j.val = 1
      omega
    rw [hj_eq, internalPathVertex_zero_tree16, internalPathVertex_one_tree16,
      weightedDist_one_eq_dist, weightedDist_one_eq_dist, Nat.cast_le]
    exact hle

/-- On `tree16` with unit edge weights, the second Voronoi-like block `setU` (`i = 1`) maps to
`tree16U2`. -/
theorem map_setU_one_tree16 :
    (setU isTree_tree16 (fun _ _ ↦ 1) (by decide : (0 : Fin 16) ≠ 1)
      ⟨1, by rw [internalPathCount_tree16]; decide⟩).map
        ⟨Subtype.val, Subtype.val_injective⟩ = tree16U2 := by
  let i₀ : Fin (internalPathCount isTree_tree16 0 1) :=
    ⟨0, by rw [internalPathCount_tree16]; decide⟩
  let i₁ : Fin (internalPathCount isTree_tree16 0 1) :=
    ⟨1, by rw [internalPathCount_tree16]; decide⟩
  ext y
  rw [mem_tree16U2_iff, ← map_setVA_tree16, Finset.mem_map, Finset.mem_map]
  simp only [Function.Embedding.coeFn_mk, mem_setU]
  constructor
  · rintro ⟨z, ⟨hzVA, hmin⟩, rfl⟩
    have hle := hmin i₀ (fun h ↦ by have := congrArg Fin.val h; norm_num [i₀, i₁] at this)
    rw [internalPathVertex_zero_tree16, internalPathVertex_one_tree16,
      weightedDist_one_eq_dist, weightedDist_one_eq_dist, Nat.cast_le] at hle
    exact ⟨⟨z, hzVA, rfl⟩, hle⟩
  · rintro ⟨⟨z, hzVA, rfl⟩, hle⟩
    refine ⟨z, ⟨hzVA, fun j hj ↦ ?_⟩, rfl⟩
    have hj_eq : j = i₀ := by
      ext
      have hj_lt : j.val < 2 := j.2.trans_eq internalPathCount_tree16
      have hj_ne : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
      change j.val = 0
      omega
    rw [hj_eq, internalPathVertex_zero_tree16, internalPathVertex_one_tree16,
      weightedDist_one_eq_dist, weightedDist_one_eq_dist, Nat.cast_le]
    exact hle

private lemma walk_stays_in_star_side {G : SimpleGraph (Fin 16)} {S : Set (Fin 16)}
    {C₁ C₂ : Finset (Fin 16)} (hsub : ∀ x ∈ S, x ∈ C₁ ∪ C₂)
    (hno : ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v)
    {a b : ↥S} (p : (G.induce S).Walk a b) (ha : a.1 ∈ C₁) : b.1 ∈ C₁ := by
  induction p with
  | nil => exact ha
  | @cons x y _ hadj _ ih =>
    have hy_mem : y.1 ∈ C₁ ∪ C₂ := hsub y.1 y.2
    rw [Finset.mem_union] at hy_mem
    exact ih (hy_mem.resolve_right fun hy₂ ↦ hno x.1 ha y.1 hy₂ hadj)

private lemma two_star_components_eq {N : ℕ}
    {F : Fin N → Finset (RemVertices (0 : Fin 16) 1)}
    (hne : ∀ k, (F k).Nonempty)
    (hdisj : Pairwise (Disjoint on F))
    {C₁ C₂ : Finset (Fin 16)}
    (hcov : (Finset.univ.biUnion F).map ⟨Subtype.val, Subtype.val_injective⟩ = C₁ ∪ C₂)
    (hconn : ∀ k,
      (tree16.induce {x : Fin 16 | ∃ hx, (⟨x, hx⟩ : RemVertices (0 : Fin 16) 1) ∈ F k}).Connected)
    (hclosed : ∀ k, ∀ z ∈ F k, ∀ y ∈ C₁ ∪ C₂, tree16.Adj z.1 y →
      ∃ hy, (⟨y, hy⟩ : RemVertices (0 : Fin 16) 1) ∈ F k)
    {r₁ r₂ : Fin 16} (hr₁ : r₁ ∈ C₁) (hr₂ : r₂ ∈ C₂)
    (hstar₁ : ∀ y ∈ C₁, y = r₁ ∨ tree16.Adj r₁ y)
    (hstar₂ : ∀ y ∈ C₂, y = r₂ ∨ tree16.Adj r₂ y)
    (hdisjC : Disjoint C₁ C₂)
    (hno : ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ tree16.Adj u v) :
    N = 2 ∧
      (Finset.univ.image fun k ↦ (F k).map ⟨Subtype.val, Subtype.val_injective⟩) = {C₁, C₂} := by
  let M : Fin N → Finset (Fin 16) := fun k ↦ (F k).map ⟨Subtype.val, Subtype.val_injective⟩
  have hM_sub : ∀ k, M k ⊆ C₁ ∪ C₂ := fun k x hx ↦ by
    rw [← hcov, Finset.mem_map]
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨z, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hz⟩, rfl⟩
  have hM_dichot : ∀ k, M k = C₁ ∨ M k = C₂ := fun k ↦ by
    obtain ⟨z₀, hz₀⟩ := hne k
    have hz₀_mem : z₀.1 ∈ C₁ ∪ C₂ := hM_sub k (Finset.mem_map.mpr ⟨z₀, hz₀, rfl⟩)
    let Sk : Set (Fin 16) := {x : Fin 16 | ∃ hx, (⟨x, hx⟩ : RemVertices (0 : Fin 16) 1) ∈ F k}
    have hSk_sub : ∀ x ∈ Sk, x ∈ C₁ ∪ C₂ := fun x ⟨hx, hxF⟩ ↦
      hM_sub k (Finset.mem_map.mpr ⟨⟨x, hx⟩, hxF, rfl⟩)
    rcases Finset.mem_union.mp hz₀_mem with hz₁ | hz₂
    · left
      refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨p⟩ := (hconn k).preconnected ⟨z₀.1, z₀.2, hz₀⟩ ⟨z.1, z.2, hz⟩
        exact walk_stays_in_star_side hSk_sub hno p hz₁
      · obtain ⟨hr₁_rem, hr₁_F⟩ : ∃ hr, (⟨r₁, hr⟩ : RemVertices (0 : Fin 16) 1) ∈ F k := by
          rcases hstar₁ z₀.1 hz₁ with heq | hadj
          · exact ⟨heq ▸ z₀.2, heq ▸ hz₀⟩
          · exact hclosed k z₀ hz₀ r₁ (Finset.mem_union_left _ hr₁) hadj.symm
        rcases hstar₁ y hy with hyr | hadj
        · subst y
          exact Finset.mem_map.mpr ⟨⟨r₁, hr₁_rem⟩, hr₁_F, rfl⟩
        · obtain ⟨hy_rem, hy_F⟩ :=
            hclosed k ⟨r₁, hr₁_rem⟩ hr₁_F y (Finset.mem_union_left _ hy) hadj
          exact Finset.mem_map.mpr ⟨⟨y, hy_rem⟩, hy_F, rfl⟩
    · right
      have hno' : ∀ u ∈ C₂, ∀ v ∈ C₁, ¬ tree16.Adj u v := fun u hu v hv h ↦ hno v hv u hu h.symm
      have hSk_sub' : ∀ x ∈ Sk, x ∈ C₂ ∪ C₁ := fun x hx ↦ Finset.union_comm C₁ C₂ ▸ hSk_sub x hx
      refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨p⟩ := (hconn k).preconnected ⟨z₀.1, z₀.2, hz₀⟩ ⟨z.1, z.2, hz⟩
        exact walk_stays_in_star_side hSk_sub' hno' p hz₂
      · obtain ⟨hr₂_rem, hr₂_F⟩ : ∃ hr, (⟨r₂, hr⟩ : RemVertices (0 : Fin 16) 1) ∈ F k := by
          rcases hstar₂ z₀.1 hz₂ with heq | hadj
          · exact ⟨heq ▸ z₀.2, heq ▸ hz₀⟩
          · exact hclosed k z₀ hz₀ r₂ (Finset.mem_union_right _ hr₂) hadj.symm
        rcases hstar₂ y hy with hyr | hadj
        · subst y
          exact Finset.mem_map.mpr ⟨⟨r₂, hr₂_rem⟩, hr₂_F, rfl⟩
        · obtain ⟨hy_rem, hy_F⟩ :=
            hclosed k ⟨r₂, hr₂_rem⟩ hr₂_F y (Finset.mem_union_right _ hy) hadj
          exact Finset.mem_map.mpr ⟨⟨y, hy_rem⟩, hy_F, rfl⟩
  have hM_inj : Function.Injective M := fun k₁ k₂ heq ↦ by
    by_contra hne_k
    obtain ⟨z, hz₁⟩ := hne k₁
    have hz_map : z.1 ∈ M k₂ := heq ▸ Finset.mem_map.mpr ⟨z, hz₁, rfl⟩
    obtain ⟨z', hz₂, hzz'⟩ := Finset.mem_map.mp hz_map
    have heq_z : z' = z := Subtype.ext hzz'
    exact Finset.disjoint_left.mp (hdisj hne_k) hz₁ (heq_z ▸ hz₂)
  have himg : Finset.univ.image M = {C₁, C₂} := by
    refine Finset.Subset.antisymm (fun X hX ↦ ?_) (fun X hX ↦ ?_)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hX
      rcases hM_dichot k with h | h <;> simp [h]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · have hr₁_cov : r₁ ∈ (Finset.univ.biUnion F).map ⟨Subtype.val, Subtype.val_injective⟩ :=
          hcov.symm ▸ Finset.mem_union_left _ hr₁
        obtain ⟨z, hz, hz_eq⟩ := Finset.mem_map.mp hr₁_cov
        obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hz
        refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
        rcases hM_dichot k with h | h
        · exact h
        · exfalso
          have hr₁_C₂ : r₁ ∈ C₂ := h ▸ Finset.mem_map.mpr ⟨z, hzk, hz_eq⟩
          exact Finset.disjoint_left.mp hdisjC hr₁ hr₁_C₂
      · have hr₂_cov : r₂ ∈ (Finset.univ.biUnion F).map ⟨Subtype.val, Subtype.val_injective⟩ :=
          hcov.symm ▸ Finset.mem_union_right _ hr₂
        obtain ⟨z, hz, hz_eq⟩ := Finset.mem_map.mp hr₂_cov
        obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hz
        refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
        rcases hM_dichot k with h | h
        · exfalso
          have hr₂_C₁ : r₂ ∈ C₁ := h ▸ Finset.mem_map.mpr ⟨z, hzk, hz_eq⟩
          exact Finset.disjoint_left.mp hdisjC hr₂_C₁ hr₂
        · exact h
  have hC_ne : C₁ ≠ C₂ := fun h ↦ Finset.disjoint_left.mp hdisjC hr₁ (h ▸ hr₁)
  have hcard : N = 2 := by
    calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
      _ = (Finset.univ.image M).card := (Finset.card_image_of_injective _ hM_inj).symm
      _ = ({C₁, C₂} : Finset (Finset (Fin 16))).card := by rw [himg]
      _ = 2 := Finset.card_pair hC_ne
  exact ⟨hcard, himg⟩

private lemma compQ_zero_tree16_pair :
    compQCount isTree_tree16 (fun _ _ ↦ 1) (by decide : (0 : Fin 16) ≠ 1)
      ⟨0, by rw [internalPathCount_tree16]; decide⟩ = 2 ∧
      (Finset.univ.image fun k ↦
        (setQ isTree_tree16 (fun _ _ ↦ 1) (by decide : (0 : Fin 16) ≠ 1)
          ⟨0, by rw [internalPathCount_tree16]; decide⟩ k).map
            ⟨Subtype.val, Subtype.val_injective⟩) = {tree16Q11, tree16Q12} := by
  let hv : (0 : Fin 16) ≠ 1 := by decide
  let i₀ : Fin (internalPathCount isTree_tree16 0 1) :=
    ⟨0, by rw [internalPathCount_tree16]; decide⟩
  have hcov : (Finset.univ.biUnion (setQ isTree_tree16 (fun _ _ ↦ 1) hv i₀)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = tree16Q11 ∪ tree16Q12 := by
    rw [biUnion_setQ_eq_erase, tree16Q11_union_tree16Q12.1, ← map_setU_zero_tree16]
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase]
    constructor
    · rintro ⟨z, ⟨hne, hzU⟩, rfl⟩
      refine ⟨fun h ↦ hne (Subtype.ext ?_), ⟨z, hzU, rfl⟩⟩
      rw [internalPathVertex_zero_tree16]
      exact h
    · rintro ⟨hx2, ⟨z, hzU, rfl⟩⟩
      refine ⟨z, ⟨fun h ↦ hx2 ?_, hzU⟩, rfl⟩
      have hv0 := congrArg Subtype.val h
      rwa [internalPathVertex_zero_tree16] at hv0
  have hclosed : ∀ k, ∀ z ∈ setQ isTree_tree16 (fun _ _ ↦ 1) hv i₀ k,
      ∀ y ∈ tree16Q11 ∪ tree16Q12, tree16.Adj z.1 y →
        ∃ hy, (⟨y, hy⟩ : RemVertices (0 : Fin 16) 1) ∈
          setQ isTree_tree16 (fun _ _ ↦ 1) hv i₀ k := by
    intro k z hz y hy hadj
    have hy_ne : y ≠ (internalPathVertex isTree_tree16 hv i₀).1 := by
      rw [internalPathVertex_zero_tree16]
      rw [tree16Q11_union_tree16Q12.1] at hy
      exact (Finset.mem_erase.mp hy).1
    exact mem_setQ_of_adj isTree_tree16 (tree16.isPosEdgeWeight_const one_pos) hv i₀ k hz hy_ne hadj
  exact two_star_components_eq
    (setQ_nonempty isTree_tree16 (fun _ _ ↦ 1) hv i₀)
    (pairwise_disjoint_setQ isTree_tree16 (fun _ _ ↦ 1) hv i₀)
    hcov
    (connected_induce_setQ isTree_tree16 (fun _ _ ↦ 1) hv i₀)
    hclosed
    (r₁ := 10) (r₂ := 12) (by decide) (by decide) (by decide) (by decide)
    tree16Q11_union_tree16Q12.2.1 tree16Q11_union_tree16Q12.2.2

/-- On `tree16` with unit edge weights, `[U₁] \ {u₁}` has `2` connected components. -/
theorem compQCount_zero_tree16 :
    compQCount isTree_tree16 (fun _ _ ↦ 1) (by decide : (0 : Fin 16) ≠ 1)
      ⟨0, by rw [internalPathCount_tree16]; decide⟩ = 2 :=
  compQ_zero_tree16_pair.1

/-- On `tree16` with unit edge weights, the sub-components `setQ` of `[U₁] \ {u₁}` are precisely
`{tree16Q11, tree16Q12}`. -/
theorem image_map_setQ_zero_tree16 :
    (Finset.univ.image fun k ↦
      (setQ isTree_tree16 (fun _ _ ↦ 1) (by decide : (0 : Fin 16) ≠ 1)
        ⟨0, by rw [internalPathCount_tree16]; decide⟩ k).map
          ⟨Subtype.val, Subtype.val_injective⟩) = {tree16Q11, tree16Q12} :=
  compQ_zero_tree16_pair.2

private lemma compW_tree16_pair :
    compWCount isTree_tree16 (by decide : (0 : Fin 16) ≠ 1) = 2 ∧
      (Finset.univ.image fun ν ↦
        (setW isTree_tree16 (by decide : (0 : Fin 16) ≠ 1) ν).map
          ⟨Subtype.val, Subtype.val_injective⟩) = {tree16W1, tree16W2} := by
  let hv : (0 : Fin 16) ≠ 1 := by decide
  have hcov : (Finset.univ.biUnion (setW isTree_tree16 hv)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = tree16W1 ∪ tree16W2 := by
    rw [biUnion_setW_eq_setVB, map_setVB_tree16, tree16W1_union_tree16W2.1]
  have hne_one : ∀ w ∈ tree16W1 ∪ tree16W2, w ≠ 1 := by decide
  have hclosed : ∀ ν, ∀ z ∈ setW isTree_tree16 hv ν,
      ∀ y ∈ tree16W1 ∪ tree16W2, tree16.Adj z.1 y →
        ∃ hy, (⟨y, hy⟩ : RemVertices (0 : Fin 16) 1) ∈ setW isTree_tree16 hv ν :=
    fun ν z hz y hy hadj ↦ mem_setW_of_adj isTree_tree16 hv ν hz (hne_one y hy) hadj
  exact two_star_components_eq
    (setW_nonempty isTree_tree16 hv)
    (pairwise_disjoint_setW isTree_tree16 hv)
    hcov
    (connected_induce_setW isTree_tree16 hv)
    hclosed
    (r₁ := 4) (r₂ := 14) (by decide) (by decide) (by decide) (by decide)
    tree16W1_union_tree16W2.2.1 tree16W1_union_tree16W2.2.2.2.2

/-- On `tree16`, `[V_B]` has `2` connected components. -/
theorem compWCount_tree16 :
    compWCount isTree_tree16 (by decide : (0 : Fin 16) ≠ 1) = 2 :=
  compW_tree16_pair.1

/-- On `tree16`, the connected component vertex sets `setW` of `[V_B]` are precisely
`{tree16W1, tree16W2}`. -/
theorem image_map_setW_tree16 :
    (Finset.univ.image fun ν ↦
      (setW isTree_tree16 (by decide : (0 : Fin 16) ≠ 1) ν).map
        ⟨Subtype.val, Subtype.val_injective⟩) = {tree16W1, tree16W2} :=
  compW_tree16_pair.2

/-- The distance Laplacian `tree16.distLapMatrix ℝ` of `tree16` is block-irreducible. -/
theorem isBlockIrreducible_distLapMatrix_tree16 :
    (tree16.distLapMatrix ℝ).IsBlockIrreducible :=
  isBlockIrreducible_distLapMatrix isTree_tree16

/-- The Moore–Penrose pseudoinverse `(tree16.distLapMatrix ℝ).pinv` on `tree16` is a Z-matrix. -/
theorem isZMatrix_pinv_distLapMatrix_tree16 :
    (tree16.distLapMatrix ℝ).pinv.IsZMatrix :=
  isZMatrix_pinv_distLapMatrix isTree_tree16

/-- The Moore–Penrose pseudoinverse `(tree16.distLapMatrix ℝ).pinv` on `tree16` is a singular
M-matrix. -/
theorem isSingularMMatrix_pinv_distLapMatrix_tree16 :
    (tree16.distLapMatrix ℝ).pinv.IsSingularMMatrix :=
  isSingularMMatrix_pinv_distLapMatrix isTree_tree16

/-- The Moore–Penrose pseudoinverse `(tree16.distLapMatrix ℝ).pinv` on `tree16` is an M-matrix. -/
theorem isMMatrix_pinv_distLapMatrix_tree16 :
    (tree16.distLapMatrix ℝ).pinv.IsMMatrix :=
  isMMatrix_pinv_distLapMatrix isTree_tree16

end Tree16Verification

end Papers.arxiv_2207_12402

end
