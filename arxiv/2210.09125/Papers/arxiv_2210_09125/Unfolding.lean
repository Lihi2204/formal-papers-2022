module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhong-Heng Tan and Zhenyue Zhang, "Stable Discrete Minimization of Conformal Energy for Disk
Conformal Parameterization", arXiv:2210.09125 (v1), https://arxiv.org/abs/2210.09125. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import PaperLib.Geometry.Polygon.SignedArea
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

import Mathlib.Analysis.Convex.Combination

/-!
# Triangle Folding Classification, Unfolding Linear Systems, and Angle Error Metrics

This module formalizes the geometric triangle folding analysis, boundary and interior triangle
unfolding updates, and post-parameterization quality metrics from Sections 3.2, 4, and 5 of
Zhong-Heng Tan and Zhenyue Zhang, *Stable Discrete Minimization of Conformal Energy for Disk
Conformal Parameterization* (`arXiv:2210.09125v1`):

1. **Signed triangle algebraic area and boundary folding classification** (Section 4):
   `triangleAlgArea`, `IsTriangleFolded`, `boundarySectorSign`, `chordOutwardVal`, the exact
   unit-circle identity `one_add_inner_mul_triangleAlgArea_eq`, the four sign theorems
   (`triangleAlgArea_pos_of_unfolded`, `triangleAlgArea_neg_of_boundaryFoldCase1`,
   `triangleAlgArea_neg_of_boundaryFoldCase2`, `triangleAlgArea_pos_of_boundaryFoldCase3`), and
   concrete unit-circle counterexamples and witnesses.
2. **Convex-combination weight problem and boundary triangle unfolding** (Section 4.2):
   `IsConvexWeights`, `convWeightObj`, compactness existence `exists_minimizer_convWeightObj`,
   `convexUpdate`, convex-hull and unit-disk containment, and strict boundary unfolding
   `triangleAlgArea_convexUpdate_pos`.
3. **Interior triangle unfolding `3 × 3` linear system** (Section 4.3):
   `interiorUnfoldMat`, explicit determinant `det_interiorUnfoldMat`, strict row diagonal dominance
   `isStrictlyRowDiagDominant_interiorUnfoldMat`, `det_interiorUnfoldMat_pos`,
   `isUnit_interiorUnfoldMat`, entrywise inverse nonnegativity `inv_interiorUnfoldMat_nonneg`,
   `interiorUnfoldExtWeight`, `interiorUnfold_row_sum_weights`, `interiorUnfoldUpdate`, closed/open
   unit-disk preservation, unique recovery `interiorUnfold_exact_recovery`, and boundary singularity
   `det_interiorUnfoldMat_eq_zero_of_row_sum_one`.
4. **Relative angle error and nearest-neighbor injectivity diagnostic** (Sections 3.2 and 5):
   `relativeAngleError`, `meanRelativeAngleError`, `IsNearestImageNeighbor`, and
   `origNearestNeighborDist`.

## Main declarations

* `Papers.arxiv_2210_09125.triangleAlgArea`, `Papers.arxiv_2210_09125.IsTriangleFolded`,
  `Papers.arxiv_2210_09125.boundarySectorSign`, `Papers.arxiv_2210_09125.chordOutwardVal`,
  `Papers.arxiv_2210_09125.one_add_inner_pos_of_norm_eq_one`,
  `Papers.arxiv_2210_09125.one_add_inner_mul_triangleAlgArea_eq`,
  `Papers.arxiv_2210_09125.triangleAlgArea_pos_of_unfolded`,
  `Papers.arxiv_2210_09125.triangleAlgArea_neg_of_boundaryFoldCase1`,
  `Papers.arxiv_2210_09125.triangleAlgArea_neg_of_boundaryFoldCase2`,
  `Papers.arxiv_2210_09125.triangleAlgArea_pos_of_boundaryFoldCase3`,
  `Papers.arxiv_2210_09125.boundaryFoldCase1_counterexample`,
  `Papers.arxiv_2210_09125.boundaryFoldCase2_counterexample`,
  `Papers.arxiv_2210_09125.boundaryFoldCase3_witness`.
* `Papers.arxiv_2210_09125.IsConvexWeights`, `Papers.arxiv_2210_09125.convWeightObj`,
  `Papers.arxiv_2210_09125.exists_minimizer_convWeightObj`,
  `Papers.arxiv_2210_09125.convexUpdate`,
  `Papers.arxiv_2210_09125.convexUpdate_mem_convexHull`,
  `Papers.arxiv_2210_09125.norm_convexUpdate_le_one`,
  `Papers.arxiv_2210_09125.norm_convexUpdate_lt_one_of_exists_lt_one`,
  `Papers.arxiv_2210_09125.chordOutwardVal_convexUpdate_neg`,
  `Papers.arxiv_2210_09125.triangleAlgArea_convexUpdate_pos`.
* `Papers.arxiv_2210_09125.interiorUnfoldMat`,
  `Papers.arxiv_2210_09125.det_interiorUnfoldMat`,
  `Papers.arxiv_2210_09125.isStrictlyRowDiagDominant_interiorUnfoldMat`,
  `Papers.arxiv_2210_09125.det_interiorUnfoldMat_pos`,
  `Papers.arxiv_2210_09125.isUnit_interiorUnfoldMat`,
  `Papers.arxiv_2210_09125.inv_interiorUnfoldMat_nonneg`,
  `Papers.arxiv_2210_09125.interiorUnfoldExtWeight`,
  `Papers.arxiv_2210_09125.interiorUnfold_row_sum_weights`,
  `Papers.arxiv_2210_09125.interiorUnfoldUpdate`,
  `Papers.arxiv_2210_09125.interiorUnfold_mem_closedUnitDisk`,
  `Papers.arxiv_2210_09125.interiorUnfold_mem_openUnitDisk`,
  `Papers.arxiv_2210_09125.interiorUnfold_exact_recovery`,
  `Papers.arxiv_2210_09125.det_interiorUnfoldMat_eq_zero_of_row_sum_one`.
* `Papers.arxiv_2210_09125.relativeAngleError`,
  `Papers.arxiv_2210_09125.meanRelativeAngleError`,
  `Papers.arxiv_2210_09125.IsNearestImageNeighbor`,
  `Papers.arxiv_2210_09125.exists_isNearestImageNeighbor`,
  `Papers.arxiv_2210_09125.origNearestNeighborDist`.

## Source correspondence

* `SMDCE_R.tex` (`arXiv:2210.09125v1`):
  - Section 3.2, equation (line 466): `IsNearestImageNeighbor`, `exists_isNearestImageNeighbor`,
    `origNearestNeighborDist`, `origNearestNeighborDist_pos_of_injective`.
  - Section 4, lines 590–600 and Section 4.1, lines 620–626: `triangleAlgArea`, `IsTriangleFolded`,
    `boundarySectorSign`, `boundarySectorSign_unitCircle`, `chordOutwardVal`,
    `one_add_inner_mul_triangleAlgArea_eq`, `triangleAlgArea_pos_of_unfolded`,
    `triangleAlgArea_neg_of_boundaryFoldCase1`, `triangleAlgArea_neg_of_boundaryFoldCase2`,
    `triangleAlgArea_pos_of_boundaryFoldCase3`.
  - Section 4.2,  and  (lines 667–677):
    `IsConvexWeights`, `convWeightObj`, `exists_minimizer_convWeightObj`, `convexUpdate`,
    `convexUpdate_mem_convexHull`, `norm_convexUpdate_le_one`, `triangleAlgArea_convexUpdate_pos`.
  - Section 4.3, eq. (4.4) (lines 688–716): `interiorUnfoldMat`,
    `det_interiorUnfoldMat`, `isStrictlyRowDiagDominant_interiorUnfoldMat`,
    `inv_interiorUnfoldMat_nonneg`, `interiorUnfold_row_sum_weights`, `interiorUnfoldUpdate`,
    `interiorUnfold_mem_closedUnitDisk`, `interiorUnfold_exact_recovery`,
    `det_interiorUnfoldMat_eq_zero_of_row_sum_one`.
  - Section 5,  (lines 746–749): `relativeAngleError`,
    `meanRelativeAngleError`.

## Formalization Notes

* In `SMDCE_R.tex` (`arXiv:2210.09125v1`), Section 4, lines 594–595, items (1) and (2) state that
  the algebraic area $\det([f_{ji}, f_{kj}])$ is "positive" when either (1) a boundary triangle
  folds outward over an unfolded boundary edge or (2) a boundary triangle does not fold over a
  folded boundary edge. Because each of (1) and (2) reverses the triangle's orientation once
  (clockwise), the algebraic area in both cases is strictly **negative** (as subsequently reflected
  on lines 598 and 643, where only case (3) — folding outward across an already folded boundary
  edge — has positive algebraic area and is missed by counting negative algebraic areas). This
  discrepancy is established generally by `triangleAlgArea_neg_of_boundaryFoldCase1` and
  `triangleAlgArea_neg_of_boundaryFoldCase2` and on explicit unit-circle witnesses by
  `boundaryFoldCase1_counterexample`, `boundaryFoldCase2_counterexample`, and
  `boundaryFoldCase3_witness`.
-/

public section

namespace Papers.arxiv_2210_09125

open scoped EuclideanGeometry Matrix

/-! ### Section 1: Signed Triangle Algebraic Area and Boundary Folding Classification -/

section TriangleFolding

/-- Twice the signed planar area of the oriented triangle $(p, q, r)$ in
`EuclideanSpace ℝ (Fin 2)`, defined as $\det([q - p, r - q])$. -/
def triangleAlgArea (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Matrix.of fun a b : Fin 2 ↦ match a, b with
    | 0, 0 => q 0 - p 0
    | 0, 1 => r 0 - q 0
    | 1, 0 => q 1 - p 1
    | 1, 1 => r 1 - q 1).det

/-- Definitional expansion of `triangleAlgArea`. -/
theorem triangleAlgArea_def (p q r : EuclideanSpace ℝ (Fin 2)) :
    triangleAlgArea p q r =
      (Matrix.of fun a b : Fin 2 ↦ match a, b with
        | 0, 0 => q 0 - p 0
        | 0, 1 => r 0 - q 0
        | 1, 0 => q 1 - p 1
        | 1, 1 => r 1 - q 1).det := by rfl

/-- Coordinate expansion $(q_0 - p_0)(r_1 - p_1) - (r_0 - p_0)(q_1 - p_1)$ of `triangleAlgArea`. -/
theorem triangleAlgArea_eq (p q r : EuclideanSpace ℝ (Fin 2)) :
    triangleAlgArea p q r = (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1) := by
  rw [triangleAlgArea_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

/-- Cyclic permutation of $(p, q, r)$ preserves `triangleAlgArea`. -/
theorem triangleAlgArea_cyclic (p q r : EuclideanSpace ℝ (Fin 2)) :
    triangleAlgArea q r p = triangleAlgArea p q r := by
  rw [triangleAlgArea_eq, triangleAlgArea_eq]
  ring

/-- Swapping the last two vertices of $(p, q, r)$ negates `triangleAlgArea`. -/
theorem triangleAlgArea_swap (p q r : EuclideanSpace ℝ (Fin 2)) :
    triangleAlgArea p r q = -triangleAlgArea p q r := by
  rw [triangleAlgArea_eq, triangleAlgArea_eq]
  ring

/-- Simultaneous translation of all three vertices preserves `triangleAlgArea`. -/
@[simp, grind =]
theorem triangleAlgArea_translate (p q r v : EuclideanSpace ℝ (Fin 2)) :
    triangleAlgArea (p + v) (q + v) (r + v) = triangleAlgArea p q r := by
  rw [triangleAlgArea_eq, triangleAlgArea_eq]
  simp only [PiLp.add_apply]
  ring

/-- `triangleAlgArea p q r` agrees with `EuclideanGeometry.stdPlaneOrientation.areaForm` evaluated
on the edge displacements `q -ᵥ p` and `r -ᵥ p`. -/
theorem triangleAlgArea_eq_stdPlaneOrientation_areaForm (p q r : EuclideanSpace ℝ (Fin 2)) :
    triangleAlgArea p q r =
      EuclideanGeometry.stdPlaneOrientation.areaForm (q -ᵥ p) (r -ᵥ p) := by
  rw [triangleAlgArea_eq, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  simp only [vsub_eq_sub, PiLp.sub_apply]
  ring

/-- `triangleAlgArea p q r` equals twice the oriented `Polygon.signedArea` of the $3$-gon
$(p, q, r)$. -/
theorem triangleAlgArea_eq_two_mul_signedArea (p q r : EuclideanSpace ℝ (Fin 2)) :
    triangleAlgArea p q r =
      2 * (⟨![p, q, r]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea
        EuclideanGeometry.stdPlaneOrientation := by
  rw [Polygon.signedArea_three]
  change triangleAlgArea p q r =
    2 * (2⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm (q -ᵥ p) (r -ᵥ p))
  rw [← triangleAlgArea_eq_stdPlaneOrientation_areaForm]
  ring

/-- An oriented planar triangle $(p, q, r)$ has negative algebraic area (clockwise orientation). -/
def IsTriangleFolded (p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  triangleAlgArea p q r < 0

/-- Definitional expansion of `IsTriangleFolded`. -/
theorem isTriangleFolded_def (p q r : EuclideanSpace ℝ (Fin 2)) :
    IsTriangleFolded p q r ↔ triangleAlgArea p q r < 0 := Iff.rfl

/-- Characterization of `IsTriangleFolded p q r` as `triangleAlgArea p q r < 0`. -/
@[simp, grind =]
theorem isTriangleFolded_iff {p q r : EuclideanSpace ℝ (Fin 2)} :
    IsTriangleFolded p q r ↔ triangleAlgArea p q r < 0 := Iff.rfl

/-- Boundary sector orientation quantity $f_{k, 1} f_{j, 0} - f_{k, 0} f_{j, 1}$, equal to
$\sin(t_k - t_j)$ for unit-circle points $f_j = (\cos t_j, \sin t_j)$ and
$f_k = (\cos t_k, \sin t_k)$. -/
def boundarySectorSign (fj fk : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fk 1 * fj 0 - fk 0 * fj 1

/-- Definitional expansion of `boundarySectorSign`. -/
theorem boundarySectorSign_def (fj fk : EuclideanSpace ℝ (Fin 2)) :
    boundarySectorSign fj fk = fk 1 * fj 0 - fk 0 * fj 1 := by rfl

/-- `boundarySectorSign` vanishes on identical vectors. -/
@[simp, grind =]
theorem boundarySectorSign_self (f : EuclideanSpace ℝ (Fin 2)) :
    boundarySectorSign f f = 0 := by
  rw [boundarySectorSign_def]
  ring

/-- Swapping the two arguments negates `boundarySectorSign`. -/
theorem boundarySectorSign_swap (fj fk : EuclideanSpace ℝ (Fin 2)) :
    boundarySectorSign fk fj = -boundarySectorSign fj fk := by
  rw [boundarySectorSign_def, boundarySectorSign_def]
  ring

/-- `boundarySectorSign fj fk` agrees with `EuclideanGeometry.stdPlaneOrientation.areaForm` on
`(fj, fk)`. -/
theorem boundarySectorSign_eq_stdPlaneOrientation_areaForm (fj fk : EuclideanSpace ℝ (Fin 2)) :
    boundarySectorSign fj fk = EuclideanGeometry.stdPlaneOrientation.areaForm fj fk := by
  rw [boundarySectorSign_def, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  ring

/-- On unit-circle points $(\cos t_j, \sin t_j)$ and $(\cos t_k, \sin t_k)$,
`boundarySectorSign` equals $\sin(t_k - t_j)$. -/
theorem boundarySectorSign_unitCircle (tj tk : ℝ) :
    boundarySectorSign !₂[Real.cos tj, Real.sin tj] !₂[Real.cos tk, Real.sin tk] =
      Real.sin (tk - tj) := by
  rw [boundarySectorSign_def, Real.sin_sub]
  simp

/-- Outward normal projection $\langle f_i - f_j, f_j + f_k \rangle$ across the boundary chord
$(f_j, f_k)$: negative when $f_i$ lies on the inward/origin side of the chord, zero on the chord
line when $\|f_j\| = \|f_k\|$, and positive when $f_i$ folds outward past the chord. -/
noncomputable def chordOutwardVal (fi fj fk : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (fi - fj) (fj + fk)

/-- Definitional expansion of `chordOutwardVal`. -/
theorem chordOutwardVal_def (fi fj fk : EuclideanSpace ℝ (Fin 2)) :
    chordOutwardVal fi fj fk = inner ℝ (fi - fj) (fj + fk) := by rfl

/-- `chordOutwardVal` vanishes at the first chord endpoint `fj`. -/
@[simp, grind =]
theorem chordOutwardVal_self_left (fj fk : EuclideanSpace ℝ (Fin 2)) :
    chordOutwardVal fj fj fk = 0 := by
  simp [chordOutwardVal_def]

/-- `chordOutwardVal` vanishes at the second chord endpoint `fk` whenever `‖fj‖ = ‖fk‖`. -/
theorem chordOutwardVal_self_right_of_norm_eq {fj fk : EuclideanSpace ℝ (Fin 2)}
    (h : ‖fj‖ = ‖fk‖) : chordOutwardVal fk fj fk = 0 := by
  rw [chordOutwardVal_def, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm fj fk, h]
  ring

/-- At the origin `0`, `chordOutwardVal 0 fj fk = -(1 + inner ℝ fj fk)` whenever `‖fj‖ = 1`. -/
theorem chordOutwardVal_zero_left {fj fk : EuclideanSpace ℝ (Fin 2)} (hfj : ‖fj‖ = 1) :
    chordOutwardVal 0 fj fk = -(1 + inner ℝ fj fk) := by
  rw [chordOutwardVal_def, zero_sub, inner_neg_left, inner_add_right,
    real_inner_self_eq_norm_sq, hfj, one_pow]

private lemma norm_eq_one_coord_sq {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 = 1 := by
  have h := real_inner_self_eq_norm_sq u
  rw [hu, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
  simpa [sq] using h

private lemma inner_fin_two_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- For non-antipodal unit vectors `fj` and `fk` (`‖fj‖ = 1`, `‖fk‖ = 1`, `fj + fk ≠ 0`),
`0 < 1 + inner ℝ fj fk`. -/
theorem one_add_inner_pos_of_norm_eq_one {fj fk : EuclideanSpace ℝ (Fin 2)}
    (hfj : ‖fj‖ = 1) (hfk : ‖fk‖ = 1) (hsum : fj + fk ≠ 0) :
    0 < 1 + inner ℝ fj fk := by
  have hsq : 0 < ‖fj + fk‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum)
  rw [norm_add_sq_real, hfj, hfk] at hsq
  linarith

/-- **Unit-circle boundary triangle algebraic identity**: whenever `‖fj‖ = 1` and `‖fk‖ = 1`,
`(1 + inner ℝ fj fk) * triangleAlgArea fi fj fk` equals
`boundarySectorSign fj fk * (-chordOutwardVal fi fj fk)`. -/
theorem one_add_inner_mul_triangleAlgArea_eq {fi fj fk : EuclideanSpace ℝ (Fin 2)}
    (hfj : ‖fj‖ = 1) (hfk : ‖fk‖ = 1) :
    (1 + inner ℝ fj fk) * triangleAlgArea fi fj fk =
      boundarySectorSign fj fk * (-chordOutwardVal fi fj fk) := by
  have hj := norm_eq_one_coord_sq hfj
  have hk := norm_eq_one_coord_sq hfk
  rw [inner_fin_two_eq, triangleAlgArea_eq, boundarySectorSign_def, chordOutwardVal_def,
    inner_fin_two_eq]
  simp only [PiLp.sub_apply, PiLp.add_apply]
  linear_combination
    (-fk 0 * (fi 1 - fj 1) + fk 1 * (fi 0 - fj 0)) * hj +
      (fj 0 * (fi 1 - fj 1) - fj 1 * (fi 0 - fj 0)) * hk

/-- **Unfolded boundary triangle**: if `fj, fk` are non-antipodal unit vectors with positive
`boundarySectorSign fj fk` (anticlockwise boundary arc) and `fi` lies strictly on the inward side
of the chord (`chordOutwardVal fi fj fk < 0`), then `0 < triangleAlgArea fi fj fk`. -/
theorem triangleAlgArea_pos_of_unfolded {fi fj fk : EuclideanSpace ℝ (Fin 2)}
    (hfj : ‖fj‖ = 1) (hfk : ‖fk‖ = 1) (hsum : fj + fk ≠ 0)
    (hsec : 0 < boundarySectorSign fj fk) (hchord : chordOutwardVal fi fj fk < 0) :
    0 < triangleAlgArea fi fj fk := by
  have hpos := one_add_inner_pos_of_norm_eq_one hfj hfk hsum
  have hid := one_add_inner_mul_triangleAlgArea_eq (fi := fi) hfj hfk
  nlinarith [mul_pos hsec (neg_pos.mpr hchord)]

/-- **Boundary folding case (1)**: if `fj, fk` are non-antipodal unit vectors with unfolded
boundary order (`0 < boundarySectorSign fj fk`) and `fi` folds outward across the boundary chord
(`0 < chordOutwardVal fi fj fk`), then `triangleAlgArea fi fj fk < 0`. -/
theorem triangleAlgArea_neg_of_boundaryFoldCase1 {fi fj fk : EuclideanSpace ℝ (Fin 2)}
    (hfj : ‖fj‖ = 1) (hfk : ‖fk‖ = 1) (hsum : fj + fk ≠ 0)
    (hsec : 0 < boundarySectorSign fj fk) (hchord : 0 < chordOutwardVal fi fj fk) :
    triangleAlgArea fi fj fk < 0 := by
  have hpos := one_add_inner_pos_of_norm_eq_one hfj hfk hsum
  have hid := one_add_inner_mul_triangleAlgArea_eq (fi := fi) hfj hfk
  nlinarith [mul_neg_of_pos_of_neg hsec (neg_neg_of_pos hchord)]

/-- **Boundary folding case (2)**: if `fj, fk` are non-antipodal unit vectors with folded boundary
order (`boundarySectorSign fj fk < 0`) and `fi` remains on the inward side of the boundary chord
(`chordOutwardVal fi fj fk < 0`), then `triangleAlgArea fi fj fk < 0`. -/
theorem triangleAlgArea_neg_of_boundaryFoldCase2 {fi fj fk : EuclideanSpace ℝ (Fin 2)}
    (hfj : ‖fj‖ = 1) (hfk : ‖fk‖ = 1) (hsum : fj + fk ≠ 0)
    (hsec : boundarySectorSign fj fk < 0) (hchord : chordOutwardVal fi fj fk < 0) :
    triangleAlgArea fi fj fk < 0 := by
  have hpos := one_add_inner_pos_of_norm_eq_one hfj hfk hsum
  have hid := one_add_inner_mul_triangleAlgArea_eq (fi := fi) hfj hfk
  nlinarith [mul_neg_of_neg_of_pos hsec (neg_pos.mpr hchord)]

/-- **Boundary folding case (3)**: if `fj, fk` are non-antipodal unit vectors with folded boundary
order (`boundarySectorSign fj fk < 0`) and `fi` also folds outward across that folded chord
(`0 < chordOutwardVal fi fj fk`), then `0 < triangleAlgArea fi fj fk` (orientation reverses twice,
so negative-area triangle counting misses this folded triangle). -/
theorem triangleAlgArea_pos_of_boundaryFoldCase3 {fi fj fk : EuclideanSpace ℝ (Fin 2)}
    (hfj : ‖fj‖ = 1) (hfk : ‖fk‖ = 1) (hsum : fj + fk ≠ 0)
    (hsec : boundarySectorSign fj fk < 0) (hchord : 0 < chordOutwardVal fi fj fk) :
    0 < triangleAlgArea fi fj fk := by
  have hpos := one_add_inner_pos_of_norm_eq_one hfj hfk hsum
  have hid := one_add_inner_mul_triangleAlgArea_eq (fi := fi) hfj hfk
  nlinarith [mul_pos_of_neg_of_neg hsec (neg_neg_of_pos hchord)]

private lemma norm_vec2_eq_sqrt (x y : ℝ) :
    ‖!₂[x, y]‖ = √(x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

private lemma e0_add_e1_ne_zero : !₂[(1 : ℝ), 0] + !₂[(0 : ℝ), 1] ≠ 0 := by
  intro h
  have h0 : (!₂[(1 : ℝ), 0] + !₂[(0 : ℝ), 1]) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  norm_num at h0

/-- Concrete unit-circle counterexample for boundary folding case (1): with $f_j = (1, 0)$,
$f_k = (0, 1)$, and $f_i = (1, 1)$ folded outward across the unfolded boundary edge $(f_j, f_k)$,
`boundarySectorSign = 1 > 0` and `chordOutwardVal = 1 > 0`, while `triangleAlgArea = -1 < 0`. -/
theorem boundaryFoldCase1_counterexample :
    let fj : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let fk : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let fi : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    ‖fj‖ = 1 ∧ ‖fk‖ = 1 ∧ fj + fk ≠ 0 ∧
      boundarySectorSign fj fk = 1 ∧ chordOutwardVal fi fj fk = 1 ∧
      triangleAlgArea fi fj fk = -1 ∧ IsTriangleFolded fi fj fk := by
  dsimp only
  refine ⟨by rw [norm_vec2_eq_sqrt]; norm_num, by rw [norm_vec2_eq_sqrt]; norm_num,
    e0_add_e1_ne_zero, ?_, ?_, ?_, ?_⟩
  · simp [boundarySectorSign_def]
  · simp [chordOutwardVal_def, inner_fin_two_eq]
  · simp [triangleAlgArea_eq]
  · simp [triangleAlgArea_eq]

/-- Concrete unit-circle counterexample for boundary folding case (2): with $f_j = (0, 1)$,
$f_k = (1, 0)$ (folded boundary order), and interior point $f_i = (0, 0)$ on the inward side of
the chord, `boundarySectorSign = -1 < 0` and `chordOutwardVal = -1 < 0`, while
`triangleAlgArea = -1 < 0`. -/
theorem boundaryFoldCase2_counterexample :
    let fj : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let fk : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let fi : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    ‖fj‖ = 1 ∧ ‖fk‖ = 1 ∧ ‖fi‖ < 1 ∧ fj + fk ≠ 0 ∧
      boundarySectorSign fj fk = -1 ∧ chordOutwardVal fi fj fk = -1 ∧
      triangleAlgArea fi fj fk = -1 ∧ IsTriangleFolded fi fj fk := by
  dsimp only
  refine ⟨by rw [norm_vec2_eq_sqrt]; norm_num, by rw [norm_vec2_eq_sqrt]; norm_num,
    by rw [norm_vec2_eq_sqrt]; norm_num, by rw [add_comm]; exact e0_add_e1_ne_zero,
    ?_, ?_, ?_, ?_⟩
  · simp [boundarySectorSign_def]
  · simp [chordOutwardVal_def, inner_fin_two_eq]
  · simp [triangleAlgArea_eq]
  · simp [triangleAlgArea_eq]

/-- Concrete unit-circle witness for boundary folding case (3): with $f_j = (0, 1)$, $f_k = (1, 0)$
(folded boundary order), and $f_i = (1, 1)$ folded outward across the chord,
`boundarySectorSign = -1 < 0` and `chordOutwardVal = 1 > 0`, giving `triangleAlgArea = 1 > 0`
(`¬ IsTriangleFolded fi fj fk`). -/
theorem boundaryFoldCase3_witness :
    let fj : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let fk : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let fi : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    ‖fj‖ = 1 ∧ ‖fk‖ = 1 ∧ fj + fk ≠ 0 ∧
      boundarySectorSign fj fk = -1 ∧ chordOutwardVal fi fj fk = 1 ∧
      triangleAlgArea fi fj fk = 1 ∧ ¬ IsTriangleFolded fi fj fk := by
  dsimp only
  refine ⟨by rw [norm_vec2_eq_sqrt]; norm_num, by rw [norm_vec2_eq_sqrt]; norm_num,
    by rw [add_comm]; exact e0_add_e1_ne_zero, ?_, ?_, ?_, ?_⟩
  · simp [boundarySectorSign_def]
  · simp [chordOutwardVal_def, inner_fin_two_eq]
  · simp [triangleAlgArea_eq]
  · simp [triangleAlgArea_eq]

end TriangleFolding

/-! ### Section 2: Convex-Combination Weight Optimization and Boundary Triangle Unfolding -/

section ConvexUnfolding

variable {ι : Type*} [Fintype ι]

/-- Nonnegative convex-combination weights on a finite neighbor index type `ι` summing to `1`. -/
def IsConvexWeights (w : ι → ℝ) : Prop :=
  (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1

/-- Definitional expansion of `IsConvexWeights`. -/
theorem isConvexWeights_def (w : ι → ℝ) :
    IsConvexWeights w ↔ (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 := Iff.rfl

/-- Characterization of `IsConvexWeights w` as `(∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1`. -/
@[simp, grind =]
theorem isConvexWeights_iff {w : ι → ℝ} :
    IsConvexWeights w ↔ (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 := Iff.rfl

/-- Every coordinate of a convex weight vector is at most `1`. -/
theorem IsConvexWeights.le_one {w : ι → ℝ} (hw : IsConvexWeights w) (l : ι) : w l ≤ 1 :=
  hw.2 ▸ Finset.single_le_sum (fun i _ ↦ hw.1 i) (Finset.mem_univ l)

/-- The simplex `{w : ι → ℝ | IsConvexWeights w}` is compact in `ι → ℝ`. -/
theorem isCompact_setOf_isConvexWeights : IsCompact {w : ι → ℝ | IsConvexWeights w} := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ))
    (b := 1)) ?_ fun w hw l _ ↦ ⟨hw.1 l, hw.le_one l⟩
  have h1 : IsClosed {w : ι → ℝ | ∀ l, 0 ≤ w l} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun l : ι ↦ isClosed_le continuous_const (continuous_apply l)
  have h2 : IsClosed {w : ι → ℝ | ∑ l, w l = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

/-- Euclidean residual norm $\|v - \sum_\ell w_\ell\,\mathrm{nbr}_\ell\|_2$ for approximating a 3D
surface vertex `v` as a convex combination of its adjacent neighbors `nbr`. -/
noncomputable def convWeightObj (v : EuclideanSpace ℝ (Fin 3))
    (nbr : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) : ℝ :=
  ‖v - ∑ l, w l • nbr l‖

/-- Definitional expansion of `convWeightObj`. -/
theorem convWeightObj_def (v : EuclideanSpace ℝ (Fin 3))
    (nbr : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) :
    convWeightObj v nbr w = ‖v - ∑ l, w l • nbr l‖ := by rfl

/-- `convWeightObj` is always nonnegative. -/
theorem convWeightObj_nonneg (v : EuclideanSpace ℝ (Fin 3))
    (nbr : ι → EuclideanSpace ℝ (Fin 3)) (w : ι → ℝ) :
    0 ≤ convWeightObj v nbr w :=
  norm_nonneg _

/-- **Existence of optimal convex weights**: for any nonempty finite neighbor set `[Nonempty ι]`,
`convWeightObj v nbr` attains its minimum over `{w | IsConvexWeights w}`. -/
theorem exists_minimizer_convWeightObj [Nonempty ι] (v : EuclideanSpace ℝ (Fin 3))
    (nbr : ι → EuclideanSpace ℝ (Fin 3)) :
    ∃ w : ι → ℝ, IsConvexWeights w ∧
      ∀ w' : ι → ℝ, IsConvexWeights w' → convWeightObj v nbr w ≤ convWeightObj v nbr w' := by
  classical
  let l₀ : ι := Classical.arbitrary ι
  have hne : {w : ι → ℝ | IsConvexWeights w}.Nonempty :=
    ⟨fun l ↦ if l = l₀ then 1 else 0,
      ⟨fun l ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩⟩
  have hcont : Continuous (convWeightObj v nbr) := by
    unfold convWeightObj
    fun_prop
  obtain ⟨w, hw, hmin⟩ := isCompact_setOf_isConvexWeights.exists_isMinOn hne hcont.continuousOn
  exact ⟨w, hw, fun w' hw' ↦ hmin hw'⟩

/-- Planar barycentric update $\sum_\ell w_\ell f_{\mathrm{nbr},\ell}$ for unfolding a vertex from
its neighbor positions `fNbr` in `EuclideanSpace ℝ (Fin 2)`. -/
def convexUpdate (w : ι → ℝ) (fNbr : ι → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ l, w l • fNbr l

/-- Definitional expansion of `convexUpdate`. -/
theorem convexUpdate_def (w : ι → ℝ) (fNbr : ι → EuclideanSpace ℝ (Fin 2)) :
    convexUpdate w fNbr = ∑ l, w l • fNbr l := by rfl

/-- For `IsConvexWeights w`, `convexUpdate w fNbr` lies in `convexHull ℝ (Set.range fNbr)`. -/
theorem convexUpdate_mem_convexHull {w : ι → ℝ} (hw : IsConvexWeights w)
    (fNbr : ι → EuclideanSpace ℝ (Fin 2)) :
    convexUpdate w fNbr ∈ convexHull ℝ (Set.range fNbr) :=
  (convex_convexHull ℝ (Set.range fNbr)).sum_mem (fun l _ ↦ hw.1 l) hw.2
    fun l _ ↦ subset_convexHull ℝ _ (Set.mem_range_self l)

/-- If `IsConvexWeights w` and all neighbors lie in the closed unit disk (`‖fNbr l‖ ≤ 1`), then
`‖convexUpdate w fNbr‖ ≤ 1`. -/
theorem norm_convexUpdate_le_one {w : ι → ℝ} {fNbr : ι → EuclideanSpace ℝ (Fin 2)}
    (hw : IsConvexWeights w) (hNbr : ∀ l, ‖fNbr l‖ ≤ 1) :
    ‖convexUpdate w fNbr‖ ≤ 1 := by
  calc
    ‖convexUpdate w fNbr‖ ≤ ∑ l, ‖w l • fNbr l‖ := norm_sum_le _ _
    _ = ∑ l, w l * ‖fNbr l‖ := Finset.sum_congr rfl fun l _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw.1 l)]
    _ ≤ ∑ l, w l * 1 := Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (hNbr l) (hw.1 l)
    _ = 1 := by simpa using hw.2

/-- If `IsConvexWeights w`, all neighbors satisfy `‖fNbr l‖ ≤ 1`, and at least one positively
weighted neighbor lies strictly inside the open unit disk (`‖fNbr l‖ < 1`), then
`‖convexUpdate w fNbr‖ < 1`. -/
theorem norm_convexUpdate_lt_one_of_exists_lt_one {w : ι → ℝ}
    {fNbr : ι → EuclideanSpace ℝ (Fin 2)} (hw : IsConvexWeights w)
    (hNbr : ∀ l, ‖fNbr l‖ ≤ 1) (hex : ∃ l, 0 < w l ∧ ‖fNbr l‖ < 1) :
    ‖convexUpdate w fNbr‖ < 1 := by
  obtain ⟨l₀, hwl₀, hfl₀⟩ := hex
  calc
    ‖convexUpdate w fNbr‖ ≤ ∑ l, ‖w l • fNbr l‖ := norm_sum_le _ _
    _ = ∑ l, w l * ‖fNbr l‖ := Finset.sum_congr rfl fun l _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw.1 l)]
    _ < ∑ l, w l * 1 := Finset.sum_lt_sum
        (fun l _ ↦ mul_le_mul_of_nonneg_left (hNbr l) (hw.1 l))
        ⟨l₀, Finset.mem_univ l₀, mul_lt_mul_of_pos_left hfl₀ hwl₀⟩
    _ = 1 := by simpa using hw.2

/-- Affine linearity of `chordOutwardVal` under weights summing to `1`. -/
theorem chordOutwardVal_convexUpdate_eq_sum {w : ι → ℝ} (hw : ∑ l, w l = 1)
    (fNbr : ι → EuclideanSpace ℝ (Fin 2)) (fj fk : EuclideanSpace ℝ (Fin 2)) :
    chordOutwardVal (convexUpdate w fNbr) fj fk =
      ∑ l, w l * chordOutwardVal (fNbr l) fj fk := by
  have hsub : convexUpdate w fNbr - fj = ∑ l, w l • (fNbr l - fj) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul, convexUpdate_def]
  rw [chordOutwardVal_def, hsub, sum_inner]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_smul_left, chordOutwardVal_def]

/-- If `IsConvexWeights w`, every neighbor satisfies `chordOutwardVal (fNbr l) fj fk ≤ 0`, and at
least one neighbor with positive weight lies strictly inside the chord half-plane
(`chordOutwardVal (fNbr l) fj fk < 0`), then `chordOutwardVal (convexUpdate w fNbr) fj fk < 0`. -/
theorem chordOutwardVal_convexUpdate_neg {w : ι → ℝ} {fNbr : ι → EuclideanSpace ℝ (Fin 2)}
    {fj fk : EuclideanSpace ℝ (Fin 2)} (hw : IsConvexWeights w)
    (hNbr : ∀ l, chordOutwardVal (fNbr l) fj fk ≤ 0)
    (hex : ∃ l, 0 < w l ∧ chordOutwardVal (fNbr l) fj fk < 0) :
    chordOutwardVal (convexUpdate w fNbr) fj fk < 0 := by
  obtain ⟨l₀, hwl₀, hcl₀⟩ := hex
  rw [chordOutwardVal_convexUpdate_eq_sum hw.2]
  simpa using Finset.sum_lt_sum
    (f := fun l ↦ w l * chordOutwardVal (fNbr l) fj fk) (g := fun _ ↦ (0 : ℝ))
    (fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw.1 l) (hNbr l))
    ⟨l₀, Finset.mem_univ l₀, mul_neg_of_pos_of_neg hwl₀ hcl₀⟩

/-- **Strict boundary triangle unfolding**: if `fj, fk` are non-antipodal unit boundary vertices
in anticlockwise order (`0 < boundarySectorSign fj fk`), all neighbors of `v_i` satisfy
`chordOutwardVal (fNbr l) fj fk ≤ 0`, and at least one positively weighted neighbor satisfies
`chordOutwardVal (fNbr l) fj fk < 0`, then the updated triangle `(convexUpdate w fNbr, fj, fk)`
has strictly positive algebraic area. -/
theorem triangleAlgArea_convexUpdate_pos {w : ι → ℝ} {fNbr : ι → EuclideanSpace ℝ (Fin 2)}
    {fj fk : EuclideanSpace ℝ (Fin 2)} (hw : IsConvexWeights w)
    (hfj : ‖fj‖ = 1) (hfk : ‖fk‖ = 1) (hsum : fj + fk ≠ 0)
    (hsec : 0 < boundarySectorSign fj fk)
    (hNbr : ∀ l, chordOutwardVal (fNbr l) fj fk ≤ 0)
    (hex : ∃ l, 0 < w l ∧ chordOutwardVal (fNbr l) fj fk < 0) :
    0 < triangleAlgArea (convexUpdate w fNbr) fj fk :=
  triangleAlgArea_pos_of_unfolded hfj hfk hsum hsec
    (chordOutwardVal_convexUpdate_neg hw hNbr hex)

end ConvexUnfolding

/-! ### Section 3: Interior Triangle Unfolding `3 × 3` Linear System -/

section InteriorUnfolding

/-- The `3 × 3` coefficient matrix coupling the internal convex weights $(w_{ij}, w_{ik}, w_{ji},
w_{jk}, w_{ki}, w_{kj})$ of a folded interior triangle $F_{ijk}$ during simultaneous 3-vertex
unfolding. -/
def interiorUnfoldMat (wij wik wji wjk wki wkj : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b : Fin 3 ↦ match a, b with
    | 0, 0 => 1    | 0, 1 => -wij | 0, 2 => -wik
    | 1, 0 => -wji | 1, 1 => 1    | 1, 2 => -wjk
    | 2, 0 => -wki | 2, 1 => -wkj | 2, 2 => 1

/-- Definitional expansion of `interiorUnfoldMat`. -/
theorem interiorUnfoldMat_def (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj =
      Matrix.of fun a b : Fin 3 ↦ match a, b with
        | 0, 0 => 1    | 0, 1 => -wij | 0, 2 => -wik
        | 1, 0 => -wji | 1, 1 => 1    | 1, 2 => -wjk
        | 2, 0 => -wki | 2, 1 => -wkj | 2, 2 => 1 := by rfl

/-- Entry `(0, 0)` of `interiorUnfoldMat` equals `1`. -/
@[simp, grind =]
theorem interiorUnfoldMat_zero_zero (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj 0 0 = 1 := by rfl

/-- Entry `(0, 1)` of `interiorUnfoldMat` equals `-wij`. -/
@[simp, grind =]
theorem interiorUnfoldMat_zero_one (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj 0 1 = -wij := by rfl

/-- Entry `(0, 2)` of `interiorUnfoldMat` equals `-wik`. -/
@[simp, grind =]
theorem interiorUnfoldMat_zero_two (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj 0 2 = -wik := by rfl

/-- Entry `(1, 0)` of `interiorUnfoldMat` equals `-wji`. -/
@[simp, grind =]
theorem interiorUnfoldMat_one_zero (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj 1 0 = -wji := by rfl

/-- Entry `(1, 1)` of `interiorUnfoldMat` equals `1`. -/
@[simp, grind =]
theorem interiorUnfoldMat_one_one (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj 1 1 = 1 := by rfl

/-- Entry `(1, 2)` of `interiorUnfoldMat` equals `-wjk`. -/
@[simp, grind =]
theorem interiorUnfoldMat_one_two (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj 1 2 = -wjk := by rfl

/-- Entry `(2, 0)` of `interiorUnfoldMat` equals `-wki`. -/
@[simp, grind =]
theorem interiorUnfoldMat_two_zero (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj 2 0 = -wki := by rfl

/-- Entry `(2, 1)` of `interiorUnfoldMat` equals `-wkj`. -/
@[simp, grind =]
theorem interiorUnfoldMat_two_one (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj 2 1 = -wkj := by rfl

/-- Entry `(2, 2)` of `interiorUnfoldMat` equals `1`. -/
@[simp, grind =]
theorem interiorUnfoldMat_two_two (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldMat wij wik wji wjk wki wkj 2 2 = 1 := by rfl

/-- Closed-form determinant of `interiorUnfoldMat`:
`1 - wij * wji - wik * wki - wjk * wkj - wij * wjk * wki - wik * wji * wkj`. -/
theorem det_interiorUnfoldMat (wij wik wji wjk wki wkj : ℝ) :
    (interiorUnfoldMat wij wik wji wjk wki wkj).det =
      1 - wij * wji - wik * wki - wjk * wkj - wij * wjk * wki - wik * wji * wkj := by
  rw [Matrix.det_fin_three]
  simp only [interiorUnfoldMat_zero_zero, interiorUnfoldMat_zero_one, interiorUnfoldMat_zero_two,
    interiorUnfoldMat_one_zero, interiorUnfoldMat_one_one, interiorUnfoldMat_one_two,
    interiorUnfoldMat_two_zero, interiorUnfoldMat_two_one, interiorUnfoldMat_two_two]
  ring

private lemma det_interiorUnfoldMat_factored (wij wik wji wjk wki wkj : ℝ) :
    (interiorUnfoldMat wij wik wji wjk wki wkj).det =
      (1 - wij - wik) * (1 - wjk * wkj) +
        (1 - wji - wjk) * (wij + wik * wkj) +
        (1 - wki - wkj) * (wik + wij * wjk) := by
  rw [det_interiorUnfoldMat]
  ring

/-- When all six internal weights are nonnegative and each vertex places positive total weight on
its external neighbors (`wij + wik < 1`, `wji + wjk < 1`, `wki + wkj < 1`), `interiorUnfoldMat` is
strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_interiorUnfoldMat
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1) :
    (interiorUnfoldMat wij wik wji wjk wki wkj).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro a
  rw [Matrix.offDiagRowSum_def]
  fin_cases a
  · simp [Fin.sum_univ_three, abs_of_nonneg hwij, abs_of_nonneg hwik]; linarith
  · simp [Fin.sum_univ_three, abs_of_nonneg hwji, abs_of_nonneg hwjk]; linarith
  · simp [Fin.sum_univ_three, abs_of_nonneg hwki, abs_of_nonneg hwkj]; linarith

/-- Under nonnegative internal weights and strict external weight sums (`< 1`), `interiorUnfoldMat`
has strictly positive determinant. -/
theorem det_interiorUnfoldMat_pos
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1) :
    0 < (interiorUnfoldMat wij wik wji wjk wki wkj).det := by
  rw [det_interiorUnfoldMat_factored]
  have h1 : 0 < 1 - wjk * wkj := by nlinarith
  have h2 : 0 ≤ (1 - wji - wjk) * (wij + wik * wkj) :=
    mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ (1 - wki - wkj) * (wik + wij * wjk) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- Under nonnegative internal weights and strict external weight sums (`< 1`), `interiorUnfoldMat`
is invertible (`IsUnit`). -/
theorem isUnit_interiorUnfoldMat
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1) :
    IsUnit (interiorUnfoldMat wij wik wji wjk wki wkj) :=
  (isStrictlyRowDiagDominant_interiorUnfoldMat hwij hwik hwji hwjk hwki hwkj hi hj hk).isUnit

/-- **M-matrix inverse nonnegativity**: under nonnegative internal weights and strict external
weight sums (`< 1`), every entry of `(interiorUnfoldMat wij wik wji wjk wki wkj)⁻¹` is
nonnegative. -/
theorem inv_interiorUnfoldMat_nonneg
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1)
    (a b : Fin 3) :
    0 ≤ (interiorUnfoldMat wij wik wji wjk wki wkj)⁻¹ a b := by
  set M := interiorUnfoldMat wij wik wji wjk wki wkj
  have hdet : 0 < M.det := det_interiorUnfoldMat_pos hwij hwik hwji hwjk hwki hwkj hi hj hk
  have hu : IsUnit M.det := hdet.ne'.isUnit
  have hadj : 0 ≤ M.adjugate a b := by
    rw [Matrix.adjugate_fin_three]
    fin_cases a <;> fin_cases b <;> simp [M] <;> nlinarith
  rw [Matrix.nonsing_inv_apply M hu, Units.val_inv_eq_inv_val, IsUnit.unit_spec,
    Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hdet.le) hadj

/-- External convex-weight row sums `![1 - wij - wik, 1 - wji - wjk, 1 - wki - wkj]` of the three
vertices of an interior triangle $F_{ijk}$. -/
def interiorUnfoldExtWeight (wij wik wji wjk wki wkj : ℝ) : Fin 3 → ℝ :=
  ![1 - wij - wik, 1 - wji - wjk, 1 - wki - wkj]

/-- Definitional expansion of `interiorUnfoldExtWeight`. -/
theorem interiorUnfoldExtWeight_def (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldExtWeight wij wik wji wjk wki wkj =
      ![1 - wij - wik, 1 - wji - wjk, 1 - wki - wkj] := by rfl

/-- Zeroth entry `1 - wij - wik` of `interiorUnfoldExtWeight`. -/
@[simp, grind =]
theorem interiorUnfoldExtWeight_zero (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldExtWeight wij wik wji wjk wki wkj 0 = 1 - wij - wik := by rfl

/-- First entry `1 - wji - wjk` of `interiorUnfoldExtWeight`. -/
@[simp, grind =]
theorem interiorUnfoldExtWeight_one (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldExtWeight wij wik wji wjk wki wkj 1 = 1 - wji - wjk := by rfl

/-- Second entry `1 - wki - wkj` of `interiorUnfoldExtWeight`. -/
@[simp, grind =]
theorem interiorUnfoldExtWeight_two (wij wik wji wjk wki wkj : ℝ) :
    interiorUnfoldExtWeight wij wik wji wjk wki wkj 2 = 1 - wki - wkj := by rfl

/-- Multiplying `interiorUnfoldMat` by the all-ones vector produces the external weight-sum vector
`interiorUnfoldExtWeight`. -/
theorem interiorUnfoldMat_mulVec_one (wij wik wji wjk wki wkj : ℝ) :
    (interiorUnfoldMat wij wik wji wjk wki wkj) *ᵥ (fun _ ↦ 1) =
      interiorUnfoldExtWeight wij wik wji wjk wki wkj := by
  ext a
  fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Row-sum stochasticity of the inverse unfolding operator**: `interiorUnfoldMat *ᵥ 1 = s` and
`interiorUnfoldMat⁻¹ *ᵥ s = 1` for `s = interiorUnfoldExtWeight wij wik wji wjk wki wkj`. -/
theorem interiorUnfold_row_sum_weights
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1) :
    let M := interiorUnfoldMat wij wik wji wjk wki wkj
    let s := interiorUnfoldExtWeight wij wik wji wjk wki wkj
    M *ᵥ (fun _ ↦ 1) = s ∧ M⁻¹ *ᵥ s = fun _ ↦ 1 := by
  dsimp only
  set M := interiorUnfoldMat wij wik wji wjk wki wkj
  set s := interiorUnfoldExtWeight wij wik wji wjk wki wkj
  have h1 : M *ᵥ (fun _ ↦ 1) = s := interiorUnfoldMat_mulVec_one wij wik wji wjk wki wkj
  have hdet : IsUnit M.det := (M.isUnit_iff_isUnit_det).mp
    (isUnit_interiorUnfoldMat hwij hwik hwji hwjk hwki hwkj hi hj hk)
  refine ⟨h1, ?_⟩
  rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- Simultaneous 3-vertex interior unfolding update $M^{-1}\,\mathrm{rhs}$, where `b c` is the
external neighbor barycenter $w_c' F_c' / s_c$ of vertex $c \in \{0, 1, 2\}$ so that
$\mathrm{rhs}_c = s_c \cdot b_c$ with $s = \mathrm{interiorUnfoldExtWeight}$. -/
noncomputable def interiorUnfoldUpdate (wij wik wji wjk wki wkj : ℝ)
    (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  let M := interiorUnfoldMat wij wik wji wjk wki wkj
  let s := interiorUnfoldExtWeight wij wik wji wjk wki wkj
  fun a ↦ ∑ c : Fin 3, (M⁻¹ a c * s c) • b c

/-- Definitional expansion of `interiorUnfoldUpdate`. -/
theorem interiorUnfoldUpdate_def (wij wik wji wjk wki wkj : ℝ)
    (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) (a : Fin 3) :
    interiorUnfoldUpdate wij wik wji wjk wki wkj b a =
      ∑ c : Fin 3, ((interiorUnfoldMat wij wik wji wjk wki wkj)⁻¹ a c *
        interiorUnfoldExtWeight wij wik wji wjk wki wkj c) • b c := by rfl

/-- Each row `c ↦ M⁻¹ a c * s c` of the interior unfolding operator forms convex weights summing to
`1`. -/
theorem isConvexWeights_inv_interiorUnfoldMat_mul_extWeight
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1)
    (a : Fin 3) :
    IsConvexWeights (fun c : Fin 3 ↦
      (interiorUnfoldMat wij wik wji wjk wki wkj)⁻¹ a c *
        interiorUnfoldExtWeight wij wik wji wjk wki wkj c) := by
  refine ⟨fun c ↦ mul_nonneg
    (inv_interiorUnfoldMat_nonneg hwij hwik hwji hwjk hwki hwkj hi hj hk a c) ?_, ?_⟩
  · fin_cases c <;> simp <;> linarith
  · have hrow := (interiorUnfold_row_sum_weights hwij hwik hwji hwjk hwki hwkj hi hj hk).2
    exact congr_fun hrow a

/-- Every updated vertex of `interiorUnfoldUpdate` lies in the convex hull of the external neighbor
barycenters `Set.range b`. -/
theorem interiorUnfoldUpdate_mem_convexHull
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1)
    (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) (a : Fin 3) :
    interiorUnfoldUpdate wij wik wji wjk wki wkj b a ∈ convexHull ℝ (Set.range b) :=
  convexUpdate_mem_convexHull
    (isConvexWeights_inv_interiorUnfoldMat_mul_extWeight hwij hwik hwji hwjk hwki hwkj hi hj hk a) b

/-- **Closed unit-disk invariance of interior unfolding**: if all three external neighbor
barycenters lie in the closed unit disk (`∀ a, ‖b a‖ ≤ 1`), then all three updated vertices satisfy
`‖interiorUnfoldUpdate ... b a‖ ≤ 1`. -/
theorem interiorUnfold_mem_closedUnitDisk
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1)
    {b : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hb : ∀ a, ‖b a‖ ≤ 1) (a : Fin 3) :
    ‖interiorUnfoldUpdate wij wik wji wjk wki wkj b a‖ ≤ 1 :=
  norm_convexUpdate_le_one
    (isConvexWeights_inv_interiorUnfoldMat_mul_extWeight hwij hwik hwji hwjk hwki hwkj hi hj hk a)
    hb

/-- **Open unit-disk invariance of interior unfolding**: if all three external neighbor barycenters
lie strictly inside the open unit disk (`∀ a, ‖b a‖ < 1`), then all three updated vertices satisfy
`‖interiorUnfoldUpdate ... b a‖ < 1`. -/
theorem interiorUnfold_mem_openUnitDisk
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1)
    {b : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hb : ∀ a, ‖b a‖ < 1) (a : Fin 3) :
    ‖interiorUnfoldUpdate wij wik wji wjk wki wkj b a‖ < 1 := by
  have hw :=
    isConvexWeights_inv_interiorUnfoldMat_mul_extWeight hwij hwik hwji hwjk hwki hwkj hi hj hk a
  have hex : ∃ c : Fin 3, 0 < (interiorUnfoldMat wij wik wji wjk wki wkj)⁻¹ a c *
      interiorUnfoldExtWeight wij wik wji wjk wki wkj c := by
    by_contra! hle
    have h0 : ∑ c : Fin 3, (interiorUnfoldMat wij wik wji wjk wki wkj)⁻¹ a c *
        interiorUnfoldExtWeight wij wik wji wjk wki wkj c ≤ 0 :=
      Finset.sum_nonpos fun c _ ↦ hle c
    linarith [hw.2]
  obtain ⟨c, hc⟩ := hex
  exact norm_convexUpdate_lt_one_of_exists_lt_one hw (fun l ↦ (hb l).le) ⟨c, hc, hb c⟩

private lemma mat_smul_assoc (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (a : Fin 3) :
    (∑ c : Fin 3, A a c • ∑ k : Fin 3, B c k • x k) = ∑ k : Fin 3, (A * B) a k • x k := by
  simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

private lemma one_mat_smul (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (a : Fin 3) :
    (∑ k : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) a k • x k) = x a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro k _ hk
    rw [Matrix.one_apply_ne' hk, zero_smul]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

/-- **Unique exact recovery of coupled barycentric equilibria**: under nonnegative internal weights
and strict external weight sums (`< 1`), a triple `f : Fin 3 → EuclideanSpace ℝ (Fin 2)` equals
`interiorUnfoldUpdate wij wik wji wjk wki wkj b` if and only if it satisfies the three coupled
barycentric equations with external right-hand sides `s a • b a`. -/
theorem interiorUnfold_exact_recovery
    {wij wik wji wjk wki wkj : ℝ}
    (hwij : 0 ≤ wij) (hwik : 0 ≤ wik) (hwji : 0 ≤ wji)
    (hwjk : 0 ≤ wjk) (hwki : 0 ≤ wki) (hwkj : 0 ≤ wkj)
    (hi : wij + wik < 1) (hj : wji + wjk < 1) (hk : wki + wkj < 1)
    (b f : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    let s := interiorUnfoldExtWeight wij wik wji wjk wki wkj
    f = interiorUnfoldUpdate wij wik wji wjk wki wkj b ↔
      (f 0 = wij • f 1 + wik • f 2 + s 0 • b 0 ∧
        f 1 = wji • f 0 + wjk • f 2 + s 1 • b 1 ∧
        f 2 = wki • f 0 + wkj • f 1 + s 2 • b 2) := by
  dsimp only
  let M := interiorUnfoldMat wij wik wji wjk wki wkj
  let s := interiorUnfoldExtWeight wij wik wji wjk wki wkj
  have hdet : IsUnit M.det := (M.isUnit_iff_isUnit_det).mp
    (isUnit_interiorUnfoldMat hwij hwik hwji hwjk hwki hwkj hi hj hk)
  have hsys : (∀ c : Fin 3, ∑ k : Fin 3, M c k • f k = s c • b c) ↔
      (f 0 = wij • f 1 + wik • f 2 + s 0 • b 0 ∧
        f 1 = wji • f 0 + wjk • f 2 + s 1 • b 1 ∧
        f 2 = wki • f 0 + wkj • f 1 + s 2 • b 2) := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_three,
      M, interiorUnfoldMat_zero_zero, interiorUnfoldMat_zero_one, interiorUnfoldMat_zero_two,
      interiorUnfoldMat_one_zero, interiorUnfoldMat_one_one, interiorUnfoldMat_one_two,
      interiorUnfoldMat_two_zero, interiorUnfoldMat_two_one, interiorUnfoldMat_two_two,
      one_smul, neg_smul]
    refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [← h0]; abel
    · rw [← h1]; abel
    · rw [← h2]; abel
    · rw [h0]; abel
    · rw [h1]; abel
    · rw [h2]; abel
  rw [← hsys]
  refine ⟨fun hf c ↦ ?_, fun h ↦ funext fun a ↦ ?_⟩
  · rw [hf]
    simp_rw [interiorUnfoldUpdate_def, mul_smul]
    rw [mat_smul_assoc M M⁻¹ (fun j ↦ s j • b j) c, Matrix.mul_nonsing_inv M hdet, one_mat_smul]
  · rw [interiorUnfoldUpdate_def]
    have hsum : (∑ c : Fin 3, (M⁻¹ a c * s c) • b c) =
        ∑ c : Fin 3, M⁻¹ a c • ∑ k : Fin 3, M c k • f k :=
      Finset.sum_congr rfl fun c _ ↦ by rw [mul_smul, ← h c]
    rw [hsum, mat_smul_assoc M⁻¹ M f a, Matrix.nonsing_inv_mul M hdet, one_mat_smul]

/-- **Sharpness at zero external weight**: when `wij + wik = 1`, `wji + wjk = 1`, and
`wki + wkj = 1` (all external neighbor weights vanish), `interiorUnfoldMat` has determinant `0`. -/
theorem det_interiorUnfoldMat_eq_zero_of_row_sum_one
    {wij wik wji wjk wki wkj : ℝ}
    (hi : wij + wik = 1) (hj : wji + wjk = 1) (hk : wki + wkj = 1) :
    (interiorUnfoldMat wij wik wji wjk wki wkj).det = 0 := by
  rw [det_interiorUnfoldMat_factored]
  have h1 : 1 - wij - wik = 0 := by linarith
  have h2 : 1 - wji - wjk = 0 := by linarith
  have h3 : 1 - wki - wkj = 0 := by linarith
  rw [h1, h2, h3]
  ring

end InteriorUnfolding

/-! ### Section 4: Relative Angle Error and Nearest-Neighbor Injectivity Diagnostic -/

section QualityMetrics

/-- Relative interior angle distortion $|\theta_v - \theta_f| / \theta_v$ between an original mesh
corner angle `θv` and its parameterized image angle `θf`. -/
noncomputable def relativeAngleError (θv θf : ℝ) : ℝ :=
  |θv - θf| / θv

/-- Definitional expansion of `relativeAngleError`. -/
theorem relativeAngleError_def (θv θf : ℝ) :
    relativeAngleError θv θf = |θv - θf| / θv := by rfl

/-- `relativeAngleError` vanishes when `θv = θf`. -/
@[simp, grind =]
theorem relativeAngleError_self (θv : ℝ) : relativeAngleError θv θv = 0 := by
  simp [relativeAngleError_def]

/-- For a positive original angle `0 < θv`, `relativeAngleError θv θf` is nonnegative. -/
theorem relativeAngleError_nonneg {θv : ℝ} (hθ : 0 < θv) (θf : ℝ) :
    0 ≤ relativeAngleError θv θf :=
  div_nonneg (abs_nonneg _) hθ.le

/-- For a positive original angle `0 < θv`, `relativeAngleError θv θf = 0` iff `θv = θf`. -/
theorem relativeAngleError_eq_zero_iff {θv θf : ℝ} (hθ : 0 < θv) :
    relativeAngleError θv θf = 0 ↔ θv = θf := by
  rw [relativeAngleError_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero]
  exact or_iff_left hθ.ne'

/-- Mean relative angle error
$\frac{1}{|\iota|} \sum_{\ell \in \iota} \epsilon_{\theta_\ell}$ across a finite index type `ι`
of triangle corners. -/
noncomputable def meanRelativeAngleError {ι : Type*} [Fintype ι] (θv θf : ι → ℝ) : ℝ :=
  (∑ l, relativeAngleError (θv l) (θf l)) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `meanRelativeAngleError`. -/
theorem meanRelativeAngleError_def {ι : Type*} [Fintype ι] (θv θf : ι → ℝ) :
    meanRelativeAngleError θv θf =
      (∑ l, relativeAngleError (θv l) (θf l)) / (Fintype.card ι : ℝ) := by rfl

/-- When all original corner angles are positive (`∀ l, 0 < θv l`), `meanRelativeAngleError θv θf`
is nonnegative. -/
theorem meanRelativeAngleError_nonneg {ι : Type*} [Fintype ι] {θv : ι → ℝ}
    (hθ : ∀ l, 0 < θv l) (θf : ι → ℝ) :
    0 ≤ meanRelativeAngleError θv θf :=
  div_nonneg (Finset.sum_nonneg fun l _ ↦ relativeAngleError_nonneg (hθ l) (θf l))
    (Nat.cast_nonneg _)

/-- On a nonempty finite corner index set `[Nonempty ι]` with positive original angles
`∀ l, 0 < θv l`, `meanRelativeAngleError θv θf = 0` iff `θv = θf`. -/
theorem meanRelativeAngleError_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {θv θf : ι → ℝ} (hθ : ∀ l, 0 < θv l) :
    meanRelativeAngleError θv θf = 0 ↔ θv = θf := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanRelativeAngleError_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ relativeAngleError_nonneg (hθ l) (θf l))]
  simp only [Finset.mem_univ, forall_true_left, funext_iff]
  exact forall_congr' fun l ↦ relativeAngleError_eq_zero_iff (hθ l)

/-- `IsNearestImageNeighbor f i i'` states that `i' ≠ i` minimizes the planar image distance
`‖f i - f i'‖` over all vertices `j ≠ i`. -/
def IsNearestImageNeighbor {V : Type*} (f : V → EuclideanSpace ℝ (Fin 2)) (i i' : V) : Prop :=
  i' ≠ i ∧ ∀ j : V, j ≠ i → ‖f i - f i'‖ ≤ ‖f i - f j‖

/-- Definitional expansion of `IsNearestImageNeighbor`. -/
theorem isNearestImageNeighbor_def {V : Type*} (f : V → EuclideanSpace ℝ (Fin 2)) (i i' : V) :
    IsNearestImageNeighbor f i i' ↔
      i' ≠ i ∧ ∀ j : V, j ≠ i → ‖f i - f i'‖ ≤ ‖f i - f j‖ := Iff.rfl

/-- Characterization of `IsNearestImageNeighbor f i i'`. -/
@[simp, grind =]
theorem isNearestImageNeighbor_iff {V : Type*} {f : V → EuclideanSpace ℝ (Fin 2)} {i i' : V} :
    IsNearestImageNeighbor f i i' ↔
      i' ≠ i ∧ ∀ j : V, j ≠ i → ‖f i - f i'‖ ≤ ‖f i - f j‖ := Iff.rfl

/-- Every vertex `i` in a nontrivial finite vertex set `[Finite V] [Nontrivial V]` admits at least
one nearest image neighbor `i' ≠ i`. -/
theorem exists_isNearestImageNeighbor {V : Type*} [Finite V] [Nontrivial V]
    (f : V → EuclideanSpace ℝ (Fin 2)) (i : V) :
    ∃ i' : V, IsNearestImageNeighbor f i i' := by
  classical
  cases nonempty_fintype V
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have hne : (Finset.univ.erase i).Nonempty := ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩⟩
  obtain ⟨i', hi', hmin⟩ := Finset.exists_min_image (Finset.univ.erase i) (fun j ↦ ‖f i - f j‖) hne
  exact ⟨i', (Finset.mem_erase.mp hi').1,
    fun j hj ↦ hmin j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩

/-- Whenever two distinct vertices `i' ≠ i` collide under `f` (`f i = f i'`, as in a multi-sheeted
covering degeneration), `i'` is automatically a nearest image neighbor of `i`. -/
theorem isNearestImageNeighbor_of_apply_eq {V : Type*} {f : V → EuclideanSpace ℝ (Fin 2)}
    {i i' : V} (hne : i' ≠ i) (heq : f i = f i') :
    IsNearestImageNeighbor f i i' :=
  ⟨hne, fun j _ ↦ by simp [heq]⟩

/-- Original-surface 3D Euclidean distance $d_i = \|v_i - v_{i'}\|_2$ used alongside
`IsNearestImageNeighbor` to detect non-injective multi-covering degenerations. -/
noncomputable def origNearestNeighborDist {V : Type*}
    (v : V → EuclideanSpace ℝ (Fin 3)) (i i' : V) : ℝ :=
  ‖v i - v i'‖

/-- Definitional expansion of `origNearestNeighborDist`. -/
theorem origNearestNeighborDist_def {V : Type*}
    (v : V → EuclideanSpace ℝ (Fin 3)) (i i' : V) :
    origNearestNeighborDist v i i' = ‖v i - v i'‖ := by rfl

/-- `origNearestNeighborDist` is nonnegative. -/
theorem origNearestNeighborDist_nonneg {V : Type*}
    (v : V → EuclideanSpace ℝ (Fin 3)) (i i' : V) :
    0 ≤ origNearestNeighborDist v i i' :=
  norm_nonneg _

/-- If the original mesh embedding `v` is injective and `IsNearestImageNeighbor f i i'`, then
`0 < origNearestNeighborDist v i i'`. -/
theorem origNearestNeighborDist_pos_of_injective {V : Type*}
    {v : V → EuclideanSpace ℝ (Fin 3)} {f : V → EuclideanSpace ℝ (Fin 2)} {i i' : V}
    (hv : Function.Injective v) (hnn : IsNearestImageNeighbor f i i') :
    0 < origNearestNeighborDist v i i' :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hv.ne hnn.1.symm))

end QualityMetrics

end Papers.arxiv_2210_09125
