module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhong-Heng Tan and Zhenyue Zhang, "Stable Discrete Minimization of Conformal Energy for Disk
Conformal Parameterization", arXiv:2210.09125 (v1), https://arxiv.org/abs/2210.09125. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2210_09125.Basic
public import Papers.arxiv_2210_09125.Unfolding

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Boundary Folding Penalty, Multi-Covering Diagnostics, and Adaptive Parameter Schedules

This module formalizes the boundary vertex folding penalty, multi-sheeted covering diagnostics,
and adaptive penalty-parameter update schedules from Sections 2.2, 3.2, and 4.1 of Zhong-Heng Tan
and Zhenyue Zhang, *Stable Discrete Minimization of Conformal Energy for Disk Conformal
Parameterization* (`arXiv:2210.09125v1`):

1. **Boundary sector orientation and cyclic matrix identities** (Section 4.1, lines 620–632):
   `boundarySectorDot`, determinant and `boundarySectorSign` identifications, central-angle
   trigonometric formula `boundarySectorDot_angleMatrix`, exact rowwise identity
   `rdot_cyclicShiftMat_mul_thetaMat_eq_neg_boundarySectorDot`, disk-area summation formulas, and
   verification of the missing factor `1 / 2` on line 624 via
   `half_sin_eq_half_boundarySectorDot_angleMatrix` and
   `boundarySectorDot_ne_half_sin_counterexample`.
2. **Boundary folding predicates, penalty functional, and regularized disk SDMCE** (Section 4.1,
   eq. , lines 620–644, and Algorithm 2 lines 726–729):
   `IsBoundaryVertexFolded`, `IsBoundaryFoldingFree`, nonnegativity of `diskArea` on folding-free
   boundaries, `boundaryFoldPenalty` with continuity, vanishing/positivity characterizations,
   `regularizedSdmceObj`, compactness existence of a unit-circle minimizer
   `exists_minimizer_regularizedSdmceObj`, exact folding-elimination threshold
   `regularizedSdmceObj_lt_of_folded_large_alpha`, and the adaptive weight update
   `adaptiveAlphaStep` / `adaptiveAlphaIter`.
3. **Multi-covering degeneration diagnosis and adaptive `μ` tuning** (Section 3.2, line 482, and
   Section 2.2 / Algorithm 1 , lines 172–215):
   `multiWrapAngles`, closed-form `diskArea_angleMatrix_multiWrapAngles`, asymptotic limits
   `tendsto_diskArea_multiWrapAngles` ($k \pi$) and `tendsto_diskAreaDeviation_doubleWrap`
   ($-\pi$), finite double-cover witness at `k = 2, n = 8`, quadratic schedule `muScheduleStep` /
   `muSchedule`, acceptance predicate `IsMuAcceptable`, and bisection termination
   `exists_bisect_le_five`.

## Main declarations

* `Papers.arxiv_2210_09125.boundarySectorDot`,
  `Papers.arxiv_2210_09125.boundarySectorDot_eq_det`,
  `Papers.arxiv_2210_09125.boundarySectorDot_eq_boundarySectorSign`,
  `Papers.arxiv_2210_09125.boundarySectorDot_angleMatrix`,
  `Papers.arxiv_2210_09125.half_sin_eq_half_boundarySectorDot_angleMatrix`,
  `Papers.arxiv_2210_09125.boundarySectorDot_ne_half_sin_counterexample`,
  `Papers.arxiv_2210_09125.rdot_cyclicShiftMat_mul_thetaMat_eq_neg_boundarySectorDot`,
  `Papers.arxiv_2210_09125.rdot_cyclicShiftMat_mul_thetaMat_angleMatrix`,
  `Papers.arxiv_2210_09125.sum_boundarySectorDot_eq_two_mul_diskArea`,
  `Papers.arxiv_2210_09125.sum_rdot_cyclicShiftMat_mul_thetaMat_eq_neg_two_mul_diskArea`.
* `Papers.arxiv_2210_09125.IsBoundaryVertexFolded`,
  `Papers.arxiv_2210_09125.IsBoundaryFoldingFree`,
  `Papers.arxiv_2210_09125.isBoundaryFoldingFree_iff_not_folded`,
  `Papers.arxiv_2210_09125.diskArea_nonneg_of_isBoundaryFoldingFree`,
  `Papers.arxiv_2210_09125.isBoundaryFoldingFree_regularAngles`,
  `Papers.arxiv_2210_09125.regularAngles_four_folding_benchmark`.
* `Papers.arxiv_2210_09125.boundaryFoldPenalty`,
  `Papers.arxiv_2210_09125.boundaryFoldPenalty_eq_sum_neg_sector`,
  `Papers.arxiv_2210_09125.boundaryFoldPenalty_nonneg`,
  `Papers.arxiv_2210_09125.boundaryFoldPenalty_zero_left`,
  `Papers.arxiv_2210_09125.boundaryFoldPenalty_eq_zero_of_isBoundaryFoldingFree`,
  `Papers.arxiv_2210_09125.boundaryFoldPenalty_eq_zero_iff`,
  `Papers.arxiv_2210_09125.boundaryFoldPenalty_pos_of_folded`,
  `Papers.arxiv_2210_09125.boundaryFoldPenalty_mono_alpha`,
  `Papers.arxiv_2210_09125.continuous_boundaryFoldPenalty`.
* `Papers.arxiv_2210_09125.regularizedSdmceObj`,
  `Papers.arxiv_2210_09125.regularizedSdmceObj_eq_add_penalty`,
  `Papers.arxiv_2210_09125.regularizedSdmceObj_eq_of_isBoundaryFoldingFree`,
  `Papers.arxiv_2210_09125.continuous_regularizedSdmceObj`,
  `Papers.arxiv_2210_09125.exists_minimizer_regularizedSdmceObj`,
  `Papers.arxiv_2210_09125.regularizedSdmceObj_lt_of_folded_large_alpha`,
  `Papers.arxiv_2210_09125.not_minimizer_regularizedSdmceObj_of_folded_large_alpha`.
* `Papers.arxiv_2210_09125.adaptiveAlphaStep`,
  `Papers.arxiv_2210_09125.adaptiveAlphaStep_nonneg`,
  `Papers.arxiv_2210_09125.le_adaptiveAlphaStep`,
  `Papers.arxiv_2210_09125.adaptiveAlphaStep_eq_self_iff`,
  `Papers.arxiv_2210_09125.sum_adaptiveAlphaStep_gt`,
  `Papers.arxiv_2210_09125.adaptiveAlphaIter`,
  `Papers.arxiv_2210_09125.adaptiveAlphaIter_nonneg`,
  `Papers.arxiv_2210_09125.adaptiveAlphaStep_iter_ge`,
  `Papers.arxiv_2210_09125.exists_adaptiveAlphaIter_gt`.
* `Papers.arxiv_2210_09125.multiWrapAngles`,
  `Papers.arxiv_2210_09125.diskArea_angleMatrix_multiWrapAngles`,
  `Papers.arxiv_2210_09125.tendsto_diskArea_multiWrapAngles`,
  `Papers.arxiv_2210_09125.tendsto_diskAreaDeviation_doubleWrap`,
  `Papers.arxiv_2210_09125.diskArea_angleMatrix_multiWrapAngles_two_eight`,
  `Papers.arxiv_2210_09125.diskAreaDeviation_multiWrapAngles_two_eight_neg`.
* `Papers.arxiv_2210_09125.muScheduleStep`, `Papers.arxiv_2210_09125.muSchedule`,
  `Papers.arxiv_2210_09125.muSchedule_snd`, `Papers.arxiv_2210_09125.muSchedule_fst`,
  `Papers.arxiv_2210_09125.muSchedule_fst_strictMono_of_one_le`,
  `Papers.arxiv_2210_09125.muSchedule_fst_unbounded`,
  `Papers.arxiv_2210_09125.IsMuAcceptable`,
  `Papers.arxiv_2210_09125.exists_bisect_le_five`.

## Source correspondence

* `SMDCE_R.tex` (`arXiv:2210.09125v1`):
  - Section 2.2 and Algorithm 1 (, lines 172–215):
    `muScheduleStep`, `muSchedule`, `muSchedule_snd`, `muSchedule_fst`,
    `muSchedule_fst_strictMono_of_one_le`, `muSchedule_fst_unbounded`, `IsMuAcceptable`,
    `exists_bisect_le_five`.
  - Section 3.2, line 482 (multi-covering degeneration):
    `multiWrapAngles`, `diskArea_angleMatrix_multiWrapAngles`, `tendsto_diskArea_multiWrapAngles`,
    `tendsto_diskAreaDeviation_doubleWrap`, `diskArea_angleMatrix_multiWrapAngles_two_eight`,
    `diskAreaDeviation_multiWrapAngles_two_eight_neg`.
  - Section 4.1, eq.  (lines 620–644) and Algorithm 2 (lines 726–729):
    `boundarySectorDot`, `boundarySectorDot_eq_det`, `boundarySectorDot_eq_boundarySectorSign`,
    `boundarySectorDot_angleMatrix`, `half_sin_eq_half_boundarySectorDot_angleMatrix`,
    `boundarySectorDot_ne_half_sin_counterexample`,
    `rdot_cyclicShiftMat_mul_thetaMat_eq_neg_boundarySectorDot`,
    `rdot_cyclicShiftMat_mul_thetaMat_angleMatrix`, `sum_boundarySectorDot_eq_two_mul_diskArea`,
    `sum_rdot_cyclicShiftMat_mul_thetaMat_eq_neg_two_mul_diskArea`, `IsBoundaryVertexFolded`,
    `IsBoundaryFoldingFree`, `isBoundaryFoldingFree_iff_not_folded`,
    `diskArea_nonneg_of_isBoundaryFoldingFree`, `isBoundaryFoldingFree_regularAngles`,
    `regularAngles_four_folding_benchmark`, `boundaryFoldPenalty`,
    `boundaryFoldPenalty_eq_sum_neg_sector`, `boundaryFoldPenalty_nonneg`,
    `boundaryFoldPenalty_zero_left`, `boundaryFoldPenalty_eq_zero_of_isBoundaryFoldingFree`,
    `boundaryFoldPenalty_eq_zero_iff`, `boundaryFoldPenalty_pos_of_folded`,
    `boundaryFoldPenalty_mono_alpha`, `continuous_boundaryFoldPenalty`, `regularizedSdmceObj`,
    `regularizedSdmceObj_eq_add_penalty`, `regularizedSdmceObj_eq_of_isBoundaryFoldingFree`,
    `continuous_regularizedSdmceObj`, `exists_minimizer_regularizedSdmceObj`,
    `regularizedSdmceObj_lt_of_folded_large_alpha`,
    `not_minimizer_regularizedSdmceObj_of_folded_large_alpha`, `adaptiveAlphaStep`,
    `adaptiveAlphaStep_nonneg`, `le_adaptiveAlphaStep`, `adaptiveAlphaStep_eq_self_iff`,
    `sum_adaptiveAlphaStep_gt`, `adaptiveAlphaIter`, `adaptiveAlphaIter_nonneg`,
    `adaptiveAlphaStep_iter_ge`, `exists_adaptiveAlphaIter_gt`.

## Formalization Notes

* In `SMDCE_R.tex` (`arXiv:2210.09125v1`), Section 4.1, line 624, the second equality of the
  displayed sector-area formula writes
  `\frac{1}{2}(\sin t_i \cos t_{i-1} - \cos t_i \sin t_{i-1}) = f_{j_i}\Theta f_{j_{i-1}}^\top`,
  omitting the factor `\frac{1}{2}` on the right-hand side. The exact identity is
  `\frac{1}{2}\sin(t_i - t_{i-1}) = \frac{1}{2} f_{j_i}\Theta f_{j_{i-1}}^\top`
  (`half_sin_eq_half_boundarySectorDot_angleMatrix`), as confirmed on the unit square
  `regularAngles 4` (`boundarySectorDot_ne_half_sin_counterexample`), where
  `\frac{1}{2}\sin(t_1 - t_0) = \frac{1}{2} ≠ 1 = f_{j_1}\Theta f_{j_0}^\top`. The sign
  condition and the subsequent penalty identity on lines 628–630 are unaffected.
-/

public section

namespace Papers.arxiv_2210_09125

open Matrix Filter
open scoped Topology

private lemma finRotate_symm_zero_eq_last (m : ℕ) :
    (finRotate (m + 1)).symm 0 = Fin.last m := by
  refine (finRotate (m + 1)).symm_apply_eq.mpr ?_
  ext
  simp

private lemma finRotate_symm_succ_eq_castSucc {m : ℕ} (k : Fin m) :
    (finRotate (m + 1)).symm k.succ = k.castSucc :=
  (finRotate (m + 1)).symm_apply_eq.mpr (Fin.finRotate_castSucc k).symm

private lemma sin_scaled_angles_diff (k m : ℕ) (i : Fin (m + 1)) :
    Real.sin (2 * Real.pi * (k : ℝ) * (i : ℕ) / (m + 1 : ℕ) -
      2 * Real.pi * (k : ℝ) * (((finRotate (m + 1)).symm i : Fin (m + 1)) : ℕ) /
        (m + 1 : ℕ)) = Real.sin (2 * Real.pi * k / (m + 1 : ℕ)) := by
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [finRotate_symm_zero_eq_last]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Fin.val_last, zero_sub]
    have harg : -(2 * Real.pi * k * (m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        2 * Real.pi * k / ((m + 1 : ℕ) : ℝ) - k * (2 * Real.pi) := by
      push_cast
      field_simp [hm_ne]
      ring
    rw [harg, Real.sin_periodic.sub_nat_mul_eq]
  · rw [finRotate_symm_succ_eq_castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc]
    congr 1
    push_cast
    field_simp [hm_ne]
    ring

/-! ### Section 1: Boundary Sector Sign and Exact Matrix Identities -/

section BoundarySector

/-- Boundary sector dot product $\mathrm{rdot}(F \Theta, D_1 F)_i = f_{j_i} \Theta f_{j_{i-1}}^\top$
for a boundary coordinate matrix `F : Matrix (Fin n) (Fin 2) ℝ`. -/
def boundarySectorDot {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) : ℝ :=
  rdot (F * thetaMat) (cyclicShiftMat n * F) i

/-- Definitional expansion of `Papers.arxiv_2210_09125.boundarySectorDot`. -/
theorem boundarySectorDot_def {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    boundarySectorDot F i = rdot (F * thetaMat) (cyclicShiftMat n * F) i := by rfl

/-- Shoelace determinant formula for `boundarySectorDot`:
`boundarySectorDot F i = F i 1 * F ((finRotate n).symm i) 0 -`
`F i 0 * F ((finRotate n).symm i) 1`. -/
theorem boundarySectorDot_eq_det {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    boundarySectorDot F i =
      F i 1 * F ((finRotate n).symm i) 0 - F i 0 * F ((finRotate n).symm i) 1 := by
  rw [boundarySectorDot_def, rdot_apply, Fin.sum_univ_two, mul_thetaMat_apply_zero,
    mul_thetaMat_apply_one, cyclicShiftMat_mul_apply, cyclicShiftMat_mul_apply]
  ring

/-- Bridge between `boundarySectorDot F i` and `boundarySectorSign` on `EuclideanSpace ℝ (Fin 2)`
row vectors. -/
theorem boundarySectorDot_eq_boundarySectorSign {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ)
    (i : Fin n) :
    boundarySectorDot F i =
      boundarySectorSign (WithLp.toLp 2 (F ((finRotate n).symm i))) (WithLp.toLp 2 (F i)) := by
  rw [boundarySectorDot_eq_det, boundarySectorSign_def]

/-- Trigonometric evaluation of `boundarySectorDot` on central-angle unit-circle coordinates:
`boundarySectorDot (angleMatrix t) i = Real.sin (t i - t ((finRotate n).symm i))`. -/
theorem boundarySectorDot_angleMatrix {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    boundarySectorDot (angleMatrix t) i = Real.sin (t i - t ((finRotate n).symm i)) := by
  rw [boundarySectorDot_eq_det, angleMatrix_apply_zero, angleMatrix_apply_one,
    angleMatrix_apply_zero, angleMatrix_apply_one, Real.sin_sub]

/-- Corrected factor-of-`1/2` sector-area identity for central angles `t : Fin n → ℝ`:
`(1 / 2) * Real.sin (t i - t ((finRotate n).symm i)) =`
`(1 / 2) * boundarySectorDot (angleMatrix t) i`. -/
theorem half_sin_eq_half_boundarySectorDot_angleMatrix {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    (1 / 2 : ℝ) * Real.sin (t i - t ((finRotate n).symm i)) =
      (1 / 2 : ℝ) * boundarySectorDot (angleMatrix t) i := by
  rw [boundarySectorDot_angleMatrix]

/-- Concrete unit-circle counterexample on `regularAngles 4` showing that
`(1 / 2) * Real.sin (t 1 - t 0) = 1 / 2 ≠ 1 = boundarySectorDot (angleMatrix t) 1`. -/
theorem boundarySectorDot_ne_half_sin_counterexample :
    let t := regularAngles 4
    let F := angleMatrix t
    IsUnitBoundary F ∧
      (1 / 2 : ℝ) * Real.sin (t 1 - t ((finRotate 4).symm 1)) = 1 / 2 ∧
      boundarySectorDot F 1 = 1 ∧
      (1 / 2 : ℝ) * Real.sin (t 1 - t ((finRotate 4).symm 1)) ≠ boundarySectorDot F 1 := by
  dsimp only
  have hrot : (finRotate 4).symm 1 = 0 := by decide
  have hsin : Real.sin (regularAngles 4 1 - regularAngles 4 ((finRotate 4).symm 1)) = 1 := by
    rw [hrot, regularAngles_apply, regularAngles_apply]
    have harg : (2 * Real.pi * ((1 : Fin 4) : ℕ) / (4 : ℕ) -
        2 * Real.pi * ((0 : Fin 4) : ℕ) / (4 : ℕ) : ℝ) = Real.pi / 2 := by
      simp only [Fin.val_one, Fin.val_zero]
      push_cast
      ring
    rw [harg, Real.sin_pi_div_two]
  have hdot : boundarySectorDot (angleMatrix (regularAngles 4)) 1 = 1 := by
    rw [boundarySectorDot_angleMatrix, hsin]
  refine ⟨isUnitBoundary_angleMatrix (regularAngles 4), ?_, hdot, ?_⟩
  · rw [hsin]
    norm_num
  · rw [hsin, hdot]
    norm_num

/-- Exact rowwise penalty-vector identity
$\mathrm{rdot}(D_1 F \Theta, F)_i = -f_{j_i} \Theta f_{j_{i-1}}^\top$. -/
theorem rdot_cyclicShiftMat_mul_thetaMat_eq_neg_boundarySectorDot {n : ℕ}
    (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    rdot (cyclicShiftMat n * F * thetaMat) F i = -boundarySectorDot F i := by
  rw [rdot_apply, Fin.sum_univ_two, mul_thetaMat_apply_zero, mul_thetaMat_apply_one,
    cyclicShiftMat_mul_apply, cyclicShiftMat_mul_apply, boundarySectorDot_eq_det]
  ring

/-- Central-angle specialization of `rdot (D₁ F Θ) F`:
`rdot (cyclicShiftMat n * angleMatrix t * thetaMat) (angleMatrix t) i =`
`-Real.sin (t i - t ((finRotate n).symm i))`. -/
theorem rdot_cyclicShiftMat_mul_thetaMat_angleMatrix {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    rdot (cyclicShiftMat n * angleMatrix t * thetaMat) (angleMatrix t) i =
      -Real.sin (t i - t ((finRotate n).symm i)) := by
  rw [rdot_cyclicShiftMat_mul_thetaMat_eq_neg_boundarySectorDot, boundarySectorDot_angleMatrix]

/-- Summing `boundarySectorDot F i` over all boundary vertices equals `2 * diskArea F`. -/
theorem sum_boundarySectorDot_eq_two_mul_diskArea {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    ∑ i, boundarySectorDot F i = 2 * diskArea F := by
  simp_rw [boundarySectorDot_eq_det]
  rw [diskArea_eq_half_sum_det]
  ring

/-- Summing `rdot (cyclicShiftMat n * F * thetaMat) F i` over all boundary vertices equals
`-(2 * diskArea F)`. -/
theorem sum_rdot_cyclicShiftMat_mul_thetaMat_eq_neg_two_mul_diskArea {n : ℕ}
    (F : Matrix (Fin n) (Fin 2) ℝ) :
    ∑ i, rdot (cyclicShiftMat n * F * thetaMat) F i = -(2 * diskArea F) := by
  simp_rw [rdot_cyclicShiftMat_mul_thetaMat_eq_neg_boundarySectorDot, Finset.sum_neg_distrib,
    sum_boundarySectorDot_eq_two_mul_diskArea]

end BoundarySector

/-! ### Section 2: Boundary Folding Predicates, Penalty Functional, and Regularized SDMCE -/

section FoldingPenalty

/-- Boundary vertex `i` is folded when `boundarySectorDot F i < 0` (clockwise boundary step). -/
def IsBoundaryVertexFolded {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) : Prop :=
  boundarySectorDot F i < 0

/-- Definitional expansion of `Papers.arxiv_2210_09125.IsBoundaryVertexFolded`. -/
theorem isBoundaryVertexFolded_def {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    IsBoundaryVertexFolded F i ↔ boundarySectorDot F i < 0 := Iff.rfl

/-- Characterization of `IsBoundaryVertexFolded F i` as `boundarySectorDot F i < 0`. -/
@[simp, grind =]
theorem isBoundaryVertexFolded_iff {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    IsBoundaryVertexFolded F i ↔ boundarySectorDot F i < 0 := Iff.rfl

/-- A boundary coordinate matrix `F` is folding-free when every sector product
`boundarySectorDot F i` is nonnegative. -/
def IsBoundaryFoldingFree {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) : Prop :=
  ∀ i, 0 ≤ boundarySectorDot F i

/-- Definitional expansion of `Papers.arxiv_2210_09125.IsBoundaryFoldingFree`. -/
theorem isBoundaryFoldingFree_def {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    IsBoundaryFoldingFree F ↔ ∀ i, 0 ≤ boundarySectorDot F i := Iff.rfl

/-- Characterization of `IsBoundaryFoldingFree F` as `∀ i, 0 ≤ boundarySectorDot F i`. -/
@[simp, grind =]
theorem isBoundaryFoldingFree_iff {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    IsBoundaryFoldingFree F ↔ ∀ i, 0 ≤ boundarySectorDot F i := Iff.rfl

/-- A boundary matrix is folding-free if and only if no boundary vertex is folded. -/
theorem isBoundaryFoldingFree_iff_not_folded {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    IsBoundaryFoldingFree F ↔ ∀ i, ¬ IsBoundaryVertexFolded F i := by
  simp only [isBoundaryFoldingFree_iff, isBoundaryVertexFolded_iff, not_lt]

/-- Every folding-free boundary polygon encloses nonnegative discrete area `0 ≤ diskArea F`. -/
theorem diskArea_nonneg_of_isBoundaryFoldingFree {n : ℕ} {F : Matrix (Fin n) (Fin 2) ℝ}
    (hF : IsBoundaryFoldingFree F) : 0 ≤ diskArea F := by
  have hsum : 0 ≤ ∑ i, boundarySectorDot F i :=
    Finset.sum_nonneg fun i _ ↦ (isBoundaryFoldingFree_iff F).mp hF i
  rw [sum_boundarySectorDot_eq_two_mul_diskArea] at hsum
  linarith

private lemma boundarySectorDot_angleMatrix_regularAngles {m : ℕ} (i : Fin (m + 1)) :
    boundarySectorDot (angleMatrix (regularAngles (m + 1))) i =
      Real.sin (2 * Real.pi / (m + 1 : ℕ)) := by
  rw [boundarySectorDot_angleMatrix]
  simp only [regularAngles_apply]
  simpa using sin_scaled_angles_diff 1 m i

/-- Equally spaced regular boundary angles `regularAngles n` yield a folding-free unit-circle
boundary for every `n : ℕ`. -/
theorem isBoundaryFoldingFree_regularAngles (n : ℕ) :
    IsBoundaryFoldingFree (angleMatrix (regularAngles n)) := by
  cases n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ m =>
    intro i
    rw [boundarySectorDot_angleMatrix_regularAngles]
    cases m with
    | zero =>
      simp [Real.sin_two_pi]
    | succ m' =>
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      have hge : (2 : ℝ) ≤ (m' + 1 + 1 : ℕ) := by norm_cast; omega
      nlinarith [Real.pi_pos]

/-- Positive and negative unit-circle benchmarks for boundary folding:
`angleMatrix (regularAngles 4)` is folding-free with all sector products equal to `1`, whereas
reversing its angles produces sector products `-1` and folds every vertex. -/
theorem regularAngles_four_folding_benchmark :
    let F := angleMatrix (regularAngles 4)
    let F_rev := angleMatrix (fun i ↦ -regularAngles 4 i)
    IsUnitBoundary F ∧ IsUnitBoundary F_rev ∧
      IsBoundaryFoldingFree F ∧ (∀ i : Fin 4, boundarySectorDot F i = 1) ∧
      (∀ i : Fin 4, boundarySectorDot F_rev i = -1) ∧
      (∀ i : Fin 4, IsBoundaryVertexFolded F_rev i) := by
  dsimp only
  have hF_all : ∀ i : Fin 4, boundarySectorDot (angleMatrix (regularAngles 4)) i = 1 := by
    intro i
    rw [boundarySectorDot_angleMatrix_regularAngles (m := 3) i]
    have harg : (2 * Real.pi / ((3 + 1 : ℕ) : ℝ)) = Real.pi / 2 := by
      push_cast
      ring
    rw [harg, Real.sin_pi_div_two]
  have hF_rev_all : ∀ i : Fin 4,
      boundarySectorDot (angleMatrix (fun j ↦ -regularAngles 4 j)) i = -1 := by
    intro i
    rw [boundarySectorDot_angleMatrix,
      show -regularAngles 4 i - -regularAngles 4 ((finRotate 4).symm i) =
        -(regularAngles 4 i - regularAngles 4 ((finRotate 4).symm i)) by ring,
      Real.sin_neg, ← boundarySectorDot_angleMatrix, hF_all i]
  refine ⟨isUnitBoundary_angleMatrix _, isUnitBoundary_angleMatrix _,
    isBoundaryFoldingFree_regularAngles 4, hF_all, hF_rev_all, fun i ↦ ?_⟩
  rw [isBoundaryVertexFolded_iff, hF_rev_all i]
  norm_num

/-- Boundary folding penalty term $\alpha^\top \mathrm{rdot}(D_1 F \Theta, F)_+$ from the
regularized disk SDMCE objective. -/
noncomputable def boundaryFoldPenalty {n : ℕ} (α : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
  ∑ i, α i * max (rdot (cyclicShiftMat n * F * thetaMat) F i) 0

/-- Definitional expansion of `Papers.arxiv_2210_09125.boundaryFoldPenalty`. -/
theorem boundaryFoldPenalty_def {n : ℕ} (α : Fin n → ℝ) (F : Matrix (Fin n) (Fin 2) ℝ) :
    boundaryFoldPenalty α F =
      ∑ i, α i * max (rdot (cyclicShiftMat n * F * thetaMat) F i) 0 := by rfl

/-- Equivalent sum form `∑ i, α i * max (-boundarySectorDot F i) 0` of `boundaryFoldPenalty`. -/
theorem boundaryFoldPenalty_eq_sum_neg_sector {n : ℕ} (α : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin 2) ℝ) :
    boundaryFoldPenalty α F = ∑ i, α i * max (-boundarySectorDot F i) 0 := by
  rw [boundaryFoldPenalty_def]
  simp_rw [rdot_cyclicShiftMat_mul_thetaMat_eq_neg_boundarySectorDot]

/-- Nonnegativity of `boundaryFoldPenalty α F` whenever all penalty weights `α i` are
nonnegative. -/
theorem boundaryFoldPenalty_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    (F : Matrix (Fin n) (Fin 2) ℝ) : 0 ≤ boundaryFoldPenalty α F := by
  rw [boundaryFoldPenalty_eq_sum_neg_sector]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (le_max_right _ _)

/-- Zero penalty weights yield zero `boundaryFoldPenalty`. -/
@[simp, grind =]
theorem boundaryFoldPenalty_zero_left {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    boundaryFoldPenalty 0 F = 0 := by
  simp [boundaryFoldPenalty_def]

/-- `boundaryFoldPenalty α F` vanishes identically once `F` is folding-free. -/
theorem boundaryFoldPenalty_eq_zero_of_isBoundaryFoldingFree {n : ℕ} (α : Fin n → ℝ)
    {F : Matrix (Fin n) (Fin 2) ℝ} (hF : IsBoundaryFoldingFree F) :
    boundaryFoldPenalty α F = 0 := by
  rw [boundaryFoldPenalty_eq_sum_neg_sector]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : -boundarySectorDot F i ≤ 0 := neg_nonpos.mpr ((isBoundaryFoldingFree_iff F).mp hF i)
  rw [max_eq_right hi, mul_zero]

/-- Under strictly positive weights `∀ i, 0 < α i`, `boundaryFoldPenalty α F = 0` holds if and only
if `F` is folding-free. -/
theorem boundaryFoldPenalty_eq_zero_iff {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    (F : Matrix (Fin n) (Fin 2) ℝ) :
    boundaryFoldPenalty α F = 0 ↔ IsBoundaryFoldingFree F := by
  rw [boundaryFoldPenalty_eq_sum_neg_sector,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hα i).le (le_max_right _ _)]
  simp only [Finset.mem_univ, forall_true_left, isBoundaryFoldingFree_iff]
  refine forall_congr' fun i ↦ ?_
  rw [mul_eq_zero, or_iff_right (hα i).ne', max_eq_right_iff, neg_nonpos]

/-- Under nonnegative weights `∀ i, 0 ≤ α i`, if some folded vertex `i` carries strictly positive
weight `0 < α i`, then `0 < boundaryFoldPenalty α F`. -/
theorem boundaryFoldPenalty_pos_of_folded {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {F : Matrix (Fin n) (Fin 2) ℝ} (hex : ∃ i, 0 < α i ∧ IsBoundaryVertexFolded F i) :
    0 < boundaryFoldPenalty α F := by
  obtain ⟨i₀, hα₀, hfold⟩ := hex
  have hterm : 0 < α i₀ * max (-boundarySectorDot F i₀) 0 :=
    mul_pos hα₀ (lt_max_of_lt_left (neg_pos.mpr ((isBoundaryVertexFolded_iff F i₀).mp hfold)))
  calc
    0 < α i₀ * max (-boundarySectorDot F i₀) 0 := hterm
    _ ≤ ∑ i, α i * max (-boundarySectorDot F i) 0 :=
      Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (hα i) (le_max_right (-boundarySectorDot F i) 0))
        (Finset.mem_univ i₀)
    _ = boundaryFoldPenalty α F := (boundaryFoldPenalty_eq_sum_neg_sector α F).symm

/-- Entrywise monotonicity of `boundaryFoldPenalty α F` in the weight vector `α`. -/
theorem boundaryFoldPenalty_mono_alpha {n : ℕ} {α β : Fin n → ℝ} (hαβ : ∀ i, α i ≤ β i)
    (F : Matrix (Fin n) (Fin 2) ℝ) :
    boundaryFoldPenalty α F ≤ boundaryFoldPenalty β F := by
  rw [boundaryFoldPenalty_eq_sum_neg_sector, boundaryFoldPenalty_eq_sum_neg_sector]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hαβ i) (le_max_right _ _)

/-- Continuity of `boundaryFoldPenalty α` as a function of `F : Matrix (Fin n) (Fin 2) ℝ`. -/
theorem continuous_boundaryFoldPenalty {n : ℕ} (α : Fin n → ℝ) :
    Continuous (boundaryFoldPenalty α) := by
  have heq : boundaryFoldPenalty α = fun F ↦
      ∑ i, α i * max (-(F i 1 * F ((finRotate n).symm i) 0 -
        F i 0 * F ((finRotate n).symm i) 1)) 0 := by
    ext F
    simp_rw [boundaryFoldPenalty_eq_sum_neg_sector, boundarySectorDot_eq_det]
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
  refine Continuous.max (Continuous.neg ?_) continuous_const
  exact ((Continuous.matrix_elem continuous_id i 1).mul
    (Continuous.matrix_elem continuous_id ((finRotate n).symm i) 0)).sub
    ((Continuous.matrix_elem continuous_id i 0).mul
      (Continuous.matrix_elem continuous_id ((finRotate n).symm i) 1))

/-- Regularized unit-disk SDMCE objective functional
$\frac{1}{2}\langle S F, F \rangle - \pi + \frac{\mu}{2}(\pi - A(F))^2 +
\alpha^\top \mathrm{rdot}(D_1 F \Theta, F)_+$. -/
noncomputable def regularizedSdmceObj {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (α : Fin n → ℝ) (F : Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobInner (S * F) F - Real.pi + (μ / 2) * (Real.pi - diskArea F) ^ 2 +
    boundaryFoldPenalty α F

/-- Definitional expansion of `Papers.arxiv_2210_09125.regularizedSdmceObj`. -/
theorem regularizedSdmceObj_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (α : Fin n → ℝ) (F : Matrix (Fin n) (Fin 2) ℝ) :
    regularizedSdmceObj S μ α F =
      (1 / 2 : ℝ) * frobInner (S * F) F - Real.pi + (μ / 2) * (Real.pi - diskArea F) ^ 2 +
        boundaryFoldPenalty α F := by rfl

/-- Decomposition of `regularizedSdmceObj S μ α F` into the unpenalized SDMCE objective
`regularizedSdmceObj S μ 0 F` plus `boundaryFoldPenalty α F`. -/
theorem regularizedSdmceObj_eq_add_penalty {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (α : Fin n → ℝ) (F : Matrix (Fin n) (Fin 2) ℝ) :
    regularizedSdmceObj S μ α F = regularizedSdmceObj S μ 0 F + boundaryFoldPenalty α F := by
  simp only [regularizedSdmceObj_def, boundaryFoldPenalty_zero_left, add_zero]

/-- On any folding-free boundary `F`, `regularizedSdmceObj S μ α F` coincides with the unpenalized
objective `regularizedSdmceObj S μ 0 F`. -/
theorem regularizedSdmceObj_eq_of_isBoundaryFoldingFree {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℝ) (α : Fin n → ℝ) {F : Matrix (Fin n) (Fin 2) ℝ} (hF : IsBoundaryFoldingFree F) :
    regularizedSdmceObj S μ α F = regularizedSdmceObj S μ 0 F := by
  rw [regularizedSdmceObj_eq_add_penalty, boundaryFoldPenalty_eq_zero_of_isBoundaryFoldingFree α hF,
    add_zero]

/-- Continuity of `regularizedSdmceObj S μ α` on `Matrix (Fin n) (Fin 2) ℝ`. -/
theorem continuous_regularizedSdmceObj {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (α : Fin n → ℝ) : Continuous (regularizedSdmceObj S μ α) := by
  have hfrob : Continuous (fun F : Matrix (Fin n) (Fin 2) ℝ ↦ frobInner (S * F) F) := by
    have heq : (fun F : Matrix (Fin n) (Fin 2) ℝ ↦ frobInner (S * F) F) =
        fun F ↦ ∑ i, ∑ j, (∑ k, S i k * F k j) * F i j := by
      ext F
      simp only [frobInner_def, Matrix.mul_apply]
    rw [heq]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    refine Continuous.mul ?_ (Continuous.matrix_elem continuous_id i j)
    exact continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (Continuous.matrix_elem continuous_id k j)
  have harea : Continuous (fun F : Matrix (Fin n) (Fin 2) ℝ ↦ diskArea F) := by
    have heq : (fun F : Matrix (Fin n) (Fin 2) ℝ ↦ diskArea F) =
        fun F ↦ (1 / 2 : ℝ) * ∑ i, (F i 1 * F ((finRotate n).symm i) 0 -
          F i 0 * F ((finRotate n).symm i) 1) := by
      ext F
      rw [diskArea_eq_half_sum_det]
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
    exact ((Continuous.matrix_elem continuous_id i 1).mul
      (Continuous.matrix_elem continuous_id ((finRotate n).symm i) 0)).sub
      ((Continuous.matrix_elem continuous_id i 0).mul
        (Continuous.matrix_elem continuous_id ((finRotate n).symm i) 1))
  have heq : regularizedSdmceObj S μ α = fun F ↦
      (1 / 2 : ℝ) * frobInner (S * F) F - Real.pi + (μ / 2) * (Real.pi - diskArea F) ^ 2 +
        boundaryFoldPenalty α F := by
    ext F
    rfl
  rw [heq]
  exact (((continuous_const.mul hfrob).sub continuous_const).add
    (continuous_const.mul ((continuous_const.sub harea).pow 2))).add
    (continuous_boundaryFoldPenalty α)

private lemma isCompact_unitBoundary (n : ℕ) :
    IsCompact {F : Matrix (Fin n) (Fin 2) ℝ | IsUnitBoundary F} := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix :
      IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set (Matrix (Fin n) (Fin 2) ℝ))) ?_ ?_
  · have heq : {F : Matrix (Fin n) (Fin 2) ℝ | IsUnitBoundary F} =
        ⋂ i : Fin n, {F : Matrix (Fin n) (Fin 2) ℝ | (F i 0) ^ 2 + (F i 1) ^ 2 = 1} := by
      ext F
      simp only [Set.mem_ofPred_eq, isUnitBoundary_iff, rdot_self_eq_one_iff, Set.mem_iInter]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    exact ((Continuous.matrix_elem continuous_id i 0).pow 2).add
      ((Continuous.matrix_elem continuous_id i 1).pow 2)
  · intro F hF i j
    have hsq : (F i 0) ^ 2 + (F i 1) ^ 2 = 1 :=
      (rdot_self_eq_one_iff F i).mp ((isUnitBoundary_iff F).mp hF i)
    have hle1 : F i j ^ 2 ≤ 1 := by
      fin_cases j <;> dsimp
      · linarith [sq_nonneg (F i 1)]
      · linarith [sq_nonneg (F i 0)]
    exact ⟨by by_contra!; nlinarith, by by_contra!; nlinarith⟩

/-- **Existence of regularized minimizers**: for every `n`, `S`, `μ`, and `α`,
`regularizedSdmceObj S μ α` attains its global minimum on the unit-boundary constraint set
`{F | IsUnitBoundary F}`. -/
theorem exists_minimizer_regularizedSdmceObj {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℝ) (α : Fin n → ℝ) :
    ∃ F : Matrix (Fin n) (Fin 2) ℝ, IsUnitBoundary F ∧
      ∀ F' : Matrix (Fin n) (Fin 2) ℝ, IsUnitBoundary F' →
        regularizedSdmceObj S μ α F ≤ regularizedSdmceObj S μ α F' := by
  have hne : {F : Matrix (Fin n) (Fin 2) ℝ | IsUnitBoundary F}.Nonempty :=
    ⟨angleMatrix 0, isUnitBoundary_angleMatrix 0⟩
  obtain ⟨F, hF, hmin⟩ := (isCompact_unitBoundary n).exists_isMinOn hne
    (continuous_regularizedSdmceObj S μ α).continuousOn
  exact ⟨F, hF, fun F' hF' ↦ hmin hF'⟩

/-- **Folding elimination threshold**: if `F₀` is folding-free and `F` is folded at `i₀` under
nonnegative weights `α` with `α i₀` strictly exceeding the unpenalized objective gap divided by
`-boundarySectorDot F i₀`, then `regularizedSdmceObj S μ α F₀ < regularizedSdmceObj S μ α F`. -/
theorem regularizedSdmceObj_lt_of_folded_large_alpha {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℝ) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) {F₀ F : Matrix (Fin n) (Fin 2) ℝ}
    (hF₀ : IsBoundaryFoldingFree F₀) {i₀ : Fin n} (hfold : IsBoundaryVertexFolded F i₀)
    (hlarge : (regularizedSdmceObj S μ 0 F₀ - regularizedSdmceObj S μ 0 F) /
      (-boundarySectorDot F i₀) < α i₀) :
    regularizedSdmceObj S μ α F₀ < regularizedSdmceObj S μ α F := by
  have hneg_pos : 0 < -boundarySectorDot F i₀ :=
    neg_pos.mpr ((isBoundaryVertexFolded_iff F i₀).mp hfold)
  have hmul : regularizedSdmceObj S μ 0 F₀ - regularizedSdmceObj S μ 0 F <
      α i₀ * (-boundarySectorDot F i₀) :=
    (div_lt_iff₀ hneg_pos).mp hlarge
  have hterm : α i₀ * (-boundarySectorDot F i₀) ≤ boundaryFoldPenalty α F := by
    rw [boundaryFoldPenalty_eq_sum_neg_sector, ← max_eq_left hneg_pos.le]
    exact Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (hα i) (le_max_right (-boundarySectorDot F i) 0))
      (Finset.mem_univ i₀)
  rw [regularizedSdmceObj_eq_of_isBoundaryFoldingFree S μ α hF₀,
    regularizedSdmceObj_eq_add_penalty S μ α F]
  linarith

/-- A boundary matrix `F` folded at `i₀` cannot minimize `regularizedSdmceObj S μ α` on
`{F' | IsUnitBoundary F'}` once a folding-free unit-boundary competitor `F₀` exists and
`α i₀` exceeds the penalty threshold. -/
theorem not_minimizer_regularizedSdmceObj_of_folded_large_alpha {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {F₀ F : Matrix (Fin n) (Fin 2) ℝ} (hF₀_unit : IsUnitBoundary F₀)
    (hF₀ : IsBoundaryFoldingFree F₀) {i₀ : Fin n} (hfold : IsBoundaryVertexFolded F i₀)
    (hlarge : (regularizedSdmceObj S μ 0 F₀ - regularizedSdmceObj S μ 0 F) /
      (-boundarySectorDot F i₀) < α i₀) :
    ¬ ∀ F' : Matrix (Fin n) (Fin 2) ℝ, IsUnitBoundary F' →
      regularizedSdmceObj S μ α F ≤ regularizedSdmceObj S μ α F' := by
  intro hmin
  have hlt := regularizedSdmceObj_lt_of_folded_large_alpha S μ hα hF₀ hfold hlarge
  linarith [hmin F₀ hF₀_unit]

/-- One adaptive boundary-penalty update step, increasing `α i` by `δ` at each folded boundary
vertex (`boundarySectorDot F i < 0`). -/
noncomputable def adaptiveAlphaStep {n : ℕ} (δ : ℝ) (α : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin 2) ℝ) : Fin n → ℝ :=
  fun i ↦ if boundarySectorDot F i < 0 then α i + δ else α i

/-- Definitional expansion of `Papers.arxiv_2210_09125.adaptiveAlphaStep`. -/
theorem adaptiveAlphaStep_def {n : ℕ} (δ : ℝ) (α : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin 2) ℝ) :
    adaptiveAlphaStep δ α F = fun i ↦ if boundarySectorDot F i < 0 then α i + δ else α i := by rfl

/-- Coordinatewise evaluation of `adaptiveAlphaStep`. -/
@[simp, grind =]
theorem adaptiveAlphaStep_apply {n : ℕ} (δ : ℝ) (α : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    adaptiveAlphaStep δ α F i = if boundarySectorDot F i < 0 then α i + δ else α i := by rfl

/-- `adaptiveAlphaStep` preserves entrywise nonnegativity when `0 ≤ δ`. -/
theorem adaptiveAlphaStep_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    0 ≤ adaptiveAlphaStep δ α F i := by
  rw [adaptiveAlphaStep_apply]
  split_ifs
  · exact add_nonneg (hα i) hδ
  · exact hα i

/-- `adaptiveAlphaStep` never decreases any penalty weight when `0 ≤ δ`. -/
theorem le_adaptiveAlphaStep {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (α : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    α i ≤ adaptiveAlphaStep δ α F i := by
  rw [adaptiveAlphaStep_apply]
  split_ifs
  · linarith
  · exact le_rfl

/-- For `0 < δ`, the adaptive weight vector `α` is fixed by `adaptiveAlphaStep δ α F` if and only
if `F` is folding-free. -/
theorem adaptiveAlphaStep_eq_self_iff {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin 2) ℝ) :
    adaptiveAlphaStep δ α F = α ↔ IsBoundaryFoldingFree F := by
  rw [funext_iff, isBoundaryFoldingFree_iff]
  refine forall_congr' fun i ↦ ?_
  rw [adaptiveAlphaStep_apply]
  split_ifs with hlt
  · constructor
    · intro hadd
      linarith
    · intro hge
      linarith
  · exact ⟨fun _ ↦ not_lt.mp hlt, fun _ ↦ rfl⟩

/-- When `0 < δ` and at least one boundary vertex is folded, `adaptiveAlphaStep` strictly
increases the total penalty weight `∑ i, α i`. -/
theorem sum_adaptiveAlphaStep_gt {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α : Fin n → ℝ)
    {F : Matrix (Fin n) (Fin 2) ℝ} (hex : ∃ i, IsBoundaryVertexFolded F i) :
    ∑ i, α i < ∑ i, adaptiveAlphaStep δ α F i := by
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_lt_sum (fun i _ ↦ le_adaptiveAlphaStep hδ.le α F i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have hlt : boundarySectorDot F i₀ < 0 := (isBoundaryVertexFolded_iff F i₀).mp hi₀
  rw [adaptiveAlphaStep_apply]
  split_ifs
  linarith

/-- Iterated adaptive boundary-penalty weight sequence along a sequence of boundary iterates
`Fseq : ℕ → Matrix (Fin n) (Fin 2) ℝ`. -/
noncomputable def adaptiveAlphaIter {n : ℕ} (δ : ℝ) (α₀ : Fin n → ℝ)
    (Fseq : ℕ → Matrix (Fin n) (Fin 2) ℝ) : ℕ → (Fin n → ℝ)
  | 0 => α₀
  | k + 1 => adaptiveAlphaStep δ (adaptiveAlphaIter δ α₀ Fseq k) (Fseq k)

/-- Zero-th iterate of `adaptiveAlphaIter` equals `α₀`. -/
@[simp, grind =]
theorem adaptiveAlphaIter_zero {n : ℕ} (δ : ℝ) (α₀ : Fin n → ℝ)
    (Fseq : ℕ → Matrix (Fin n) (Fin 2) ℝ) :
    adaptiveAlphaIter δ α₀ Fseq 0 = α₀ := by rfl

/-- Step relation for `adaptiveAlphaIter`. -/
@[simp, grind =]
theorem adaptiveAlphaIter_succ {n : ℕ} (δ : ℝ) (α₀ : Fin n → ℝ)
    (Fseq : ℕ → Matrix (Fin n) (Fin 2) ℝ) (k : ℕ) :
    adaptiveAlphaIter δ α₀ Fseq (k + 1) =
      adaptiveAlphaStep δ (adaptiveAlphaIter δ α₀ Fseq k) (Fseq k) := by rfl

/-- Entrywise nonnegativity is preserved along all iterates of `adaptiveAlphaIter` whenever
`0 ≤ δ` and `∀ i, 0 ≤ α₀ i`. -/
theorem adaptiveAlphaIter_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {α₀ : Fin n → ℝ}
    (hα₀ : ∀ i, 0 ≤ α₀ i) (Fseq : ℕ → Matrix (Fin n) (Fin 2) ℝ) (k : ℕ) (i : Fin n) :
    0 ≤ adaptiveAlphaIter δ α₀ Fseq k i := by
  revert i
  induction k with
  | zero => exact hα₀
  | succ k ih => exact fun i ↦ adaptiveAlphaStep_nonneg hδ ih (Fseq k) i

/-- After `k` adaptive steps along any matrix sequence `Fseq` that remains folded at vertex `i`
at every step `m < k`, the weight satisfies `α₀ i + k * δ ≤ adaptiveAlphaIter δ α₀ Fseq k i`. -/
theorem adaptiveAlphaStep_iter_ge {n : ℕ} (δ : ℝ) (α₀ : Fin n → ℝ)
    (Fseq : ℕ → Matrix (Fin n) (Fin 2) ℝ) {i : Fin n} (k : ℕ)
    (hfold : ∀ m < k, IsBoundaryVertexFolded (Fseq m) i) :
    α₀ i + (k : ℝ) * δ ≤ adaptiveAlphaIter δ α₀ Fseq k i := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have ihk := ih fun m hm ↦ hfold m (Nat.lt_succ_of_lt hm)
    have hfk : boundarySectorDot (Fseq k) i < 0 :=
      (isBoundaryVertexFolded_iff (Fseq k) i).mp (hfold k (Nat.lt_succ_self k))
    rw [adaptiveAlphaIter_succ, adaptiveAlphaStep_apply]
    split_ifs
    push_cast
    linarith

/-- Whenever `0 < δ` and vertex `i` remains folded at every step of `Fseq`, the adaptive penalty
weight `adaptiveAlphaIter δ α₀ Fseq k i` eventually exceeds every threshold `B : ℝ`. -/
theorem exists_adaptiveAlphaIter_gt {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (α₀ : Fin n → ℝ)
    (Fseq : ℕ → Matrix (Fin n) (Fin 2) ℝ) {i : Fin n}
    (hfold : ∀ m, IsBoundaryVertexFolded (Fseq m) i) (B : ℝ) :
    ∃ k : ℕ, B < adaptiveAlphaIter δ α₀ Fseq k i := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((B - α₀ i) / δ)
  refine ⟨k, ?_⟩
  have hge := adaptiveAlphaStep_iter_ge δ α₀ Fseq k fun m _ ↦ hfold m
  have hmul : B - α₀ i < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
  linarith

end FoldingPenalty

/-! ### Section 3: Multi-Covering Degeneration Diagnosis and Adaptive `μ` Schedule -/

section MultiWrapAndMuSchedule

/-- Central angles $t_i = \frac{2\pi k i}{n}$ wrapping `n` boundary vertices `k` times around the
unit circle. -/
noncomputable def multiWrapAngles (k n : ℕ) : Fin n → ℝ :=
  fun i ↦ 2 * Real.pi * (k : ℝ) * (i : ℕ) / n

/-- Definitional expansion of `Papers.arxiv_2210_09125.multiWrapAngles`. -/
theorem multiWrapAngles_def (k n : ℕ) :
    multiWrapAngles k n = fun i : Fin n ↦ 2 * Real.pi * (k : ℝ) * (i : ℕ) / n := by rfl

/-- Evaluation of `multiWrapAngles k n` at index `i : Fin n`. -/
@[simp, grind =]
theorem multiWrapAngles_apply (k n : ℕ) (i : Fin n) :
    multiWrapAngles k n i = 2 * Real.pi * (k : ℝ) * (i : ℕ) / n := by rfl

/-- Single-wrap central angles `multiWrapAngles 1 n` coincide with `regularAngles n`. -/
theorem multiWrapAngles_one_eq_regularAngles (n : ℕ) :
    multiWrapAngles 1 n = regularAngles n := by
  ext i
  simp [multiWrapAngles_apply, regularAngles_apply]

/-- Closed-form discrete area of a `k`-fold multi-covered unit-circle boundary (`n ≥ 1`):
`diskArea (angleMatrix (multiWrapAngles k n)) = (n / 2) * Real.sin (2 * Real.pi * k / n)`. -/
theorem diskArea_angleMatrix_multiWrapAngles (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    diskArea (angleMatrix (multiWrapAngles k n)) =
      ((n : ℝ) / 2) * Real.sin (2 * Real.pi * k / n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [diskArea_angleMatrix]
  have hterm : ∀ i : Fin (m + 1),
      Real.sin (multiWrapAngles k (m + 1) i -
        multiWrapAngles k (m + 1) ((finRotate (m + 1)).symm i)) =
        Real.sin (2 * Real.pi * k / (m + 1 : ℕ)) := fun i ↦ by
    simpa [multiWrapAngles_apply] using sin_scaled_angles_diff k m i
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Asymptotically as `n → ∞`, the discrete area of a `k`-fold unit-circle boundary wrapping
converges to `k * π`. -/
theorem tendsto_diskArea_multiWrapAngles (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ diskArea (angleMatrix (multiWrapAngles k n)))
      Filter.atTop (𝓝 ((k : ℝ) * Real.pi)) := by
  by_cases hk : k = 0
  · subst hk
    have heq : (fun _ : ℕ ↦ ((0 : ℕ) : ℝ) * Real.pi) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ diskArea (angleMatrix (multiWrapAngles 0 n)) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        dsimp only
        rw [diskArea_angleMatrix_multiWrapAngles 0 hn]
        simp⟩
    exact Filter.Tendsto.congr' heq tendsto_const_nhds
  · let u : ℕ → ℝ := fun n ↦ 2 * Real.pi * (k : ℝ) / (n : ℝ)
    have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hu_ne : ∀ᶠ n in Filter.atTop, u n ∈ ({0}ᶜ : Set ℝ) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        change u n ≠ 0
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        exact ne_of_gt (by positivity)⟩
    have hu_within : Filter.Tendsto u Filter.atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim hu_ne
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ Real.sin (u n) / u n) Filter.atTop (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero.comp hu_within
    have hmul : Filter.Tendsto (fun n : ℕ ↦ ((k : ℝ) * Real.pi) * (Real.sin (u n) / u n))
        Filter.atTop (𝓝 ((k : ℝ) * Real.pi)) := by
      simpa using (tendsto_const_nhds (x := (k : ℝ) * Real.pi)).mul hdiv
    have heq : (fun n : ℕ ↦ ((k : ℝ) * Real.pi) * (Real.sin (u n) / u n)) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ diskArea (angleMatrix (multiWrapAngles k n)) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        dsimp only
        rw [diskArea_angleMatrix_multiWrapAngles k hn]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [u]
        field_simp [hk_ne, hn_ne]⟩
    exact hmul.congr' heq

/-- For a double covering (`k = 2`), the area deviation
`π - diskArea (angleMatrix (multiWrapAngles 2 n))` converges to `-π` as `n → ∞`. -/
theorem tendsto_diskAreaDeviation_doubleWrap :
    Filter.Tendsto (fun n : ℕ ↦ Real.pi - diskArea (angleMatrix (multiWrapAngles 2 n)))
      Filter.atTop (𝓝 (-Real.pi)) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ Real.pi - diskArea (angleMatrix (multiWrapAngles 2 n)))
      Filter.atTop (𝓝 (Real.pi - ((2 : ℕ) : ℝ) * Real.pi)) :=
    (tendsto_const_nhds (x := Real.pi)).sub (tendsto_diskArea_multiWrapAngles 2)
  rw [show Real.pi - ((2 : ℕ) : ℝ) * Real.pi = -Real.pi by push_cast; ring] at h
  exact h

/-- Concrete finite double-covering witness (`k = 2`, `n = 8`):
`diskArea (angleMatrix (multiWrapAngles 2 8)) = 4`. -/
theorem diskArea_angleMatrix_multiWrapAngles_two_eight :
    diskArea (angleMatrix (multiWrapAngles 2 8)) = 4 := by
  rw [diskArea_angleMatrix_multiWrapAngles 2 (by decide : 1 ≤ 8)]
  have harg : (2 * Real.pi * ((2 : ℕ) : ℝ) / (8 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast
    ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- Concrete finite double-covering diagnostic (`k = 2`, `n = 8`): the area deviation
`Real.pi - diskArea (angleMatrix (multiWrapAngles 2 8))` is strictly negative. -/
theorem diskAreaDeviation_multiWrapAngles_two_eight_neg :
    Real.pi - diskArea (angleMatrix (multiWrapAngles 2 8)) < 0 := by
  rw [diskArea_angleMatrix_multiWrapAngles_two_eight]
  linarith [Real.pi_lt_four]

/-- Single update step `(μ, s_μ) ↦ (μ + s_μ, s_μ + 10)` of the adaptive penalty parameter schedule
`(μ, s_μ)`. -/
def muScheduleStep (state : ℕ × ℕ) : ℕ × ℕ :=
  (state.1 + state.2, state.2 + 10)

/-- Definitional expansion of `Papers.arxiv_2210_09125.muScheduleStep`. -/
theorem muScheduleStep_def (state : ℕ × ℕ) :
    muScheduleStep state = (state.1 + state.2, state.2 + 10) := by rfl

/-- `k`-th iterate of `muScheduleStep` starting from `(0, 0)`. -/
def muSchedule (k : ℕ) : ℕ × ℕ :=
  muScheduleStep^[k] (0, 0)

/-- Definitional expansion of `Papers.arxiv_2210_09125.muSchedule`. -/
theorem muSchedule_def (k : ℕ) :
    muSchedule k = muScheduleStep^[k] (0, 0) := by rfl

/-- Initial state `muSchedule 0 = (0, 0)`. -/
@[simp, grind =]
theorem muSchedule_zero : muSchedule 0 = (0, 0) := by rfl

/-- Successor recurrence `muSchedule (k + 1) = muScheduleStep (muSchedule k)`. -/
@[simp, grind =]
theorem muSchedule_succ (k : ℕ) : muSchedule (k + 1) = muScheduleStep (muSchedule k) :=
  Function.iterate_succ_apply' muScheduleStep k (0, 0)

/-- Closed-form step size `(muSchedule k).2 = 10 * k`. -/
theorem muSchedule_snd (k : ℕ) : (muSchedule k).2 = 10 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [muSchedule_succ, muScheduleStep_def]
    dsimp only
    rw [ih]
    ring

/-- Closed-form quadratic penalty value `(muSchedule k).1 = 5 * k * (k - 1)`. -/
theorem muSchedule_fst (k : ℕ) : (muSchedule k).1 = 5 * k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [muSchedule_succ, muScheduleStep_def]
    dsimp only
    rw [ih, muSchedule_snd]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Strict monotonicity of the penalty parameter `(muSchedule k).1` for `k ≥ 1`. -/
theorem muSchedule_fst_strictMono_of_one_le {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    (muSchedule k₁).1 < (muSchedule k₂).1 := by
  rw [muSchedule_fst, muSchedule_fst]
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
  simp only [Nat.succ_sub_one]
  have hm : m₁ < m₂ := by omega
  nlinarith

/-- Unboundedness of the adaptive penalty schedule: `(muSchedule k).1` exceeds any bound `M : ℕ`. -/
theorem muSchedule_fst_unbounded (M : ℕ) : ∃ k : ℕ, M ≤ (muSchedule k).1 := by
  refine ⟨M + 2, ?_⟩
  rw [muSchedule_fst, show M + 2 - 1 = M + 1 by omega]
  nlinarith

/-- Numerical acceptability criterion `-τ < E_C ∧ -τ < epsA` for the discrete conformal energy `E_C`
and area deviation `epsA` with tolerance `τ`. -/
def IsMuAcceptable (τ E_C epsA : ℝ) : Prop :=
  -τ < E_C ∧ -τ < epsA

/-- Definitional expansion of `Papers.arxiv_2210_09125.IsMuAcceptable`. -/
theorem isMuAcceptable_def (τ E_C epsA : ℝ) :
    IsMuAcceptable τ E_C epsA ↔ -τ < E_C ∧ -τ < epsA := Iff.rfl

/-- Characterization of `IsMuAcceptable τ E_C epsA`. -/
@[simp, grind =]
theorem isMuAcceptable_iff {τ E_C epsA : ℝ} :
    IsMuAcceptable τ E_C epsA ↔ -τ < E_C ∧ -τ < epsA := Iff.rfl

/-- Bisection termination bound for halving the step length `s ↦ s / 2`: for every `s₀ : ℝ`,
there exists `k : ℕ` with `s₀ / 2 ^ k ≤ 5`. -/
theorem exists_bisect_le_five (s₀ : ℝ) : ∃ k : ℕ, s₀ / (2 : ℝ) ^ k ≤ 5 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (s₀ / 5)
  refine ⟨k, ?_⟩
  have hpow : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self
  rw [div_le_iff₀ (by positivity)]
  linarith

end MultiWrapAndMuSchedule

end Papers.arxiv_2210_09125
