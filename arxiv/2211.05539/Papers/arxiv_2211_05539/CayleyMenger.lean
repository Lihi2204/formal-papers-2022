module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alden Bradford, "An even more
   straightforward proof of Descartes's circle theorem", arXiv:2211.05539 (v1),
   https://arxiv.org/abs/2211.05539v1, DOI: https://doi.org/10.1007/s00283-022-10234-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Cayley–Menger Determinants and Bradford's Factorization

This module formalizes Section 2 ("Cayley-Menger determinants") of Alden Bradford,
*An even more straightforward proof of Descartes's circle theorem* (`arXiv:2211.05539v1`),
together with the dimension-vanishing step used in Sections 3–4.

## Main declarations

- `Papers.arxiv_2211_05539.cayleyMengerPointsMatrix`: bordered `(m + 1) × (m + 1)`
  Cayley–Menger matrix for an arbitrary family `x : Fin m → P` in a pseudometric space,
  with row and column `0` as the bordering index matching Bradford's display.
- `Papers.arxiv_2211_05539.det_cayleyMengerPointsMatrix_simplex`: bridge identifying
  `(cayleyMengerPointsMatrix s.points).det` with `s.cayleyMengerDet` for any simplex `s`.
- `Papers.arxiv_2211_05539.det_cayleyMengerPointsMatrix_two`,
  `Papers.arxiv_2211_05539.det_cayleyMengerPointsMatrix_three`,
  `Papers.arxiv_2211_05539.det_cayleyMengerPointsMatrix_eq_volume_sq`:
  the triangle (`-16 A^2`), tetrahedron (`288 v^2`), and general `(n + 1)`-simplex volume
  formulas under standard Lean axioms.
- `Papers.arxiv_2211_05539.bradfordU`, `Papers.arxiv_2211_05539.bradfordW`,
  `Papers.arxiv_2211_05539.bradfordU_transpose_mul_bradfordW_mul_bradfordU`:
  Bradford's explicit `(n + 3) × (n + 3)` matrix factorization `Uᵀ W U = D` for `n + 2`
  points in `EuclideanSpace ℝ (Fin (n + 1))`, together with `det_bradfordW`,
  `det_bradfordW_two`, `det_bradfordU`, and
  `det_cayleyMengerPointsMatrix_two_eq_eight_mul_det_bradfordU_sq`.
- `Papers.arxiv_2211_05539.det_cayleyMengerPointsMatrix_eq_zero_of_not_affineIndependent`,
  `Papers.arxiv_2211_05539.det_cayleyMengerPointsMatrix_eq_zero_of_finrank_le`,
  `Papers.arxiv_2211_05539.det_cayleyMengerPointsMatrix_eq_zero_of_coplanar`:
  vanishing of the Cayley–Menger determinant for affinely dependent, lower-dimensional,
  or coplanar point configurations.

## Source correspondence

- `main.tex` (`arXiv:2211.05539v1`):
  - Section 2 (`Cayley-Menger determinants`, lines 31–85):
    `cayleyMengerPointsMatrix`, `det_cayleyMengerPointsMatrix_two` (Heron's formula),
    `det_cayleyMengerPointsMatrix_three` (tetrahedral volume `288 v^2`), `bradfordU`, `bradfordW`,
    `bradfordU_transpose_mul_bradfordW_mul_bradfordU`, `det_bradfordW_two`, `det_bradfordU`, and
    `det_cayleyMengerPointsMatrix_two_eq_eight_mul_det_bradfordU_sq`.
  - Section 3 (`Proof`, lines 92–93) & Section 4 (`Generalizing to higher dimensions`, lines
    166–168): `det_cayleyMengerPointsMatrix_eq_volume_sq`,
    `det_cayleyMengerPointsMatrix_eq_zero_of_coplanar`, and
    `det_cayleyMengerPointsMatrix_eq_zero_of_finrank_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2211_05539

/-! ### 1. Bordered Cayley–Menger matrix for arbitrary point families -/

section PointConfigurations

/-- The bordered `(m + 1) × (m + 1)` Cayley–Menger matrix of `m` points `x : Fin m → P` in a
pseudometric space, with `0` in the `(0, 0)` corner, `1` along the bordering zeroth row and
zeroth column, and squared pairwise distances `dist (x i) (x j) ^ 2` at `(i.succ, j.succ)`. -/
noncomputable def cayleyMengerPointsMatrix {P : Type*} [PseudoMetricSpace P] {m : ℕ}
    (x : Fin m → P) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.cases 0 (fun _ ↦ 1) c)
      (fun i ↦ Fin.cases 1 (fun j ↦ dist (x i) (x j) ^ 2) c)
      r

/-- Definitional unfolding of `cayleyMengerPointsMatrix`. -/
theorem cayleyMengerPointsMatrix_def {P : Type*} [PseudoMetricSpace P] {m : ℕ}
    (x : Fin m → P) :
    cayleyMengerPointsMatrix x =
      Matrix.of fun r c ↦
        Fin.cases
          (Fin.cases 0 (fun _ ↦ 1) c)
          (fun i ↦ Fin.cases 1 (fun j ↦ dist (x i) (x j) ^ 2) c)
          r :=
  rfl

/-- The `(0, 0)` border corner of `cayleyMengerPointsMatrix x` is `0`. -/
@[simp]
theorem cayleyMengerPointsMatrix_zero_zero {P : Type*} [PseudoMetricSpace P] {m : ℕ}
    (x : Fin m → P) :
    cayleyMengerPointsMatrix x 0 0 = 0 := by
  simp [cayleyMengerPointsMatrix]

/-- Every `(0, j.succ)` top-border entry of `cayleyMengerPointsMatrix x` is `1`. -/
@[simp]
theorem cayleyMengerPointsMatrix_zero_succ {P : Type*} [PseudoMetricSpace P] {m : ℕ}
    (x : Fin m → P) (j : Fin m) :
    cayleyMengerPointsMatrix x 0 j.succ = 1 := by
  simp [cayleyMengerPointsMatrix]

/-- Every `(i.succ, 0)` left-border entry of `cayleyMengerPointsMatrix x` is `1`. -/
@[simp]
theorem cayleyMengerPointsMatrix_succ_zero {P : Type*} [PseudoMetricSpace P] {m : ℕ}
    (x : Fin m → P) (i : Fin m) :
    cayleyMengerPointsMatrix x i.succ 0 = 1 := by
  simp [cayleyMengerPointsMatrix]

/-- The `(i.succ, j.succ)` entry of `cayleyMengerPointsMatrix x` is `dist (x i) (x j) ^ 2`. -/
@[simp]
theorem cayleyMengerPointsMatrix_succ_succ {P : Type*} [PseudoMetricSpace P] {m : ℕ}
    (x : Fin m → P) (i j : Fin m) :
    cayleyMengerPointsMatrix x i.succ j.succ = dist (x i) (x j) ^ 2 := by
  simp [cayleyMengerPointsMatrix]

/-- Diagonal vertex entries `(i.succ, i.succ)` of `cayleyMengerPointsMatrix x` vanish. -/
@[grind =]
theorem cayleyMengerPointsMatrix_succ_self {P : Type*} [PseudoMetricSpace P] {m : ℕ}
    (x : Fin m → P) (i : Fin m) :
    cayleyMengerPointsMatrix x i.succ i.succ = 0 := by
  simp

/-- The bordered Cayley–Menger matrix is symmetric. -/
theorem isSymm_cayleyMengerPointsMatrix {P : Type*} [PseudoMetricSpace P] {m : ℕ}
    (x : Fin m → P) :
    (cayleyMengerPointsMatrix x).IsSymm := by
  ext r c
  rw [Matrix.transpose_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;> simp [dist_comm]

/-- Two point configurations with identical pairwise distances have equal Cayley–Menger
matrices. -/
theorem cayleyMengerPointsMatrix_congr_dist {P Q : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace Q] {m : ℕ} {x : Fin m → P} {y : Fin m → Q}
    (h : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    cayleyMengerPointsMatrix x = cayleyMengerPointsMatrix y := by
  ext r c
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;> simp [h]

end PointConfigurations

/-! ### 2. Permutation bridge to `Affine.Simplex.cayleyMengerMatrix` and volume formulas -/

section SimplexBridge

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private def borderFirstToLastEquiv (n : ℕ) : Fin (n + 2) ≃ Fin (n + 2) where
  toFun := Fin.cases (Fin.last (n + 1)) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv r := by refine Fin.cases ?_ (fun i ↦ ?_) r <;> simp
  right_inv r := by refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> simp

/-- **Simplex Cayley–Menger bridge.** For any `n`-simplex `s`, the determinant of
`cayleyMengerPointsMatrix s.points` equals `s.cayleyMengerDet`. -/
theorem det_cayleyMengerPointsMatrix_simplex {n : ℕ} (s : Affine.Simplex ℝ P n) :
    (cayleyMengerPointsMatrix s.points).det = s.cayleyMengerDet := by
  have hsub : cayleyMengerPointsMatrix s.points =
      s.cayleyMengerMatrix.submatrix (borderFirstToLastEquiv n) (borderFirstToLastEquiv n) := by
    ext r c
    refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
      simp [borderFirstToLastEquiv]
  rw [hsub, Matrix.det_submatrix_equiv_self, Affine.Simplex.cayleyMengerDet_def]

/-- **Two-dimensional Cayley–Menger formula (Heron's formula).** For a triangle
`t : Affine.Simplex ℝ P 2`, `(cayleyMengerPointsMatrix t.points).det = -16 * t.volume ^ 2`. -/
theorem det_cayleyMengerPointsMatrix_two (t : Affine.Simplex ℝ P 2) :
    (cayleyMengerPointsMatrix t.points).det = -16 * t.volume ^ 2 := by
  rw [det_cayleyMengerPointsMatrix_simplex, Affine.Simplex.cayleyMengerDet_two]

/-- **Three-dimensional Cayley–Menger formula.** For a tetrahedron
`T : Affine.Simplex ℝ P 3`, `(cayleyMengerPointsMatrix T.points).det = 288 * T.volume ^ 2`. -/
theorem det_cayleyMengerPointsMatrix_three (T : Affine.Simplex ℝ P 3) :
    (cayleyMengerPointsMatrix T.points).det = 288 * T.volume ^ 2 := by
  rw [det_cayleyMengerPointsMatrix_simplex, Affine.Simplex.cayleyMengerDet_three]

/-- **General `(n + 1)`-simplex Cayley–Menger volume formula.** For an `(n + 1)`-simplex `s`,
`(cayleyMengerPointsMatrix s.points).det = (-1)^n * 2^(n + 1) * ((n + 1)! * s.volume)^2`. -/
theorem det_cayleyMengerPointsMatrix_eq_volume_sq {n : ℕ} (s : Affine.Simplex ℝ P (n + 1)) :
    (cayleyMengerPointsMatrix s.points).det =
      (-1 : ℝ) ^ n * 2 ^ (n + 1) * (((n + 1).factorial : ℝ) * s.volume) ^ 2 := by
  rw [det_cayleyMengerPointsMatrix_simplex, Affine.Simplex.cayleyMengerDet_eq_volume_sq]
  have hsign : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by
    rw [show n + 1 + 1 = n + 2 from rfl, pow_add]
    norm_num
  rw [hsign]

end SimplexBridge

/-! ### 3. Bradford's explicit `Uᵀ W U` factorization -/

section BradfordFactorization

/-- Bradford's `(n + 3) × (n + 3)` coordinate matrix `U` for `n + 2` points
`x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))`, with row `0` equal to
`(1, ‖x 0‖², ..., ‖x (n + 1)‖²)`, row `1` equal to `(0, 1, ..., 1)`, and row `2 + k` equal to
`(0, x 0 k, ..., x (n + 1) k)`. -/
noncomputable def bradfordU {n : ℕ}
    (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.cases 1 (fun j ↦ ‖x j‖ ^ 2) c)
      (fun r' ↦
        Fin.cases
          (Fin.cases 0 (fun _ ↦ 1) c)
          (fun k ↦ Fin.cases 0 (fun j ↦ x j k) c)
          r')
      r

/-- Definitional unfolding of `bradfordU`. -/
theorem bradfordU_def {n : ℕ} (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))) :
    bradfordU x =
      Matrix.of fun r c ↦
        Fin.cases
          (Fin.cases 1 (fun j ↦ ‖x j‖ ^ 2) c)
          (fun r' ↦
            Fin.cases
              (Fin.cases 0 (fun _ ↦ 1) c)
              (fun k ↦ Fin.cases 0 (fun j ↦ x j k) c)
              r')
          r :=
  rfl

/-- Entry `(0, 0)` of `bradfordU x` is `1`. -/
@[simp]
theorem bradfordU_zero_zero {n : ℕ} (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))) :
    bradfordU x 0 0 = 1 := by
  simp [bradfordU]

/-- Entry `(0, j.succ)` of `bradfordU x` is `‖x j‖ ^ 2`. -/
@[simp]
theorem bradfordU_zero_succ {n : ℕ} (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 2)) :
    bradfordU x 0 j.succ = ‖x j‖ ^ 2 := by
  simp [bradfordU]

/-- Entry `(1, 0)` of `bradfordU x` is `0`. -/
@[simp]
theorem bradfordU_one_zero {n : ℕ} (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))) :
    bradfordU x 1 0 = 0 := by
  rw [← Fin.succ_zero_eq_one, bradfordU, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
    Fin.cases_zero]

/-- Entry `(1, j.succ)` of `bradfordU x` is `1`. -/
@[simp]
theorem bradfordU_one_succ {n : ℕ} (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 2)) :
    bradfordU x 1 j.succ = 1 := by
  rw [← Fin.succ_zero_eq_one, bradfordU, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
    Fin.cases_succ]

/-- Entry `(k.succ.succ, 0)` of `bradfordU x` is `0`. -/
@[simp]
theorem bradfordU_succ_succ_zero {n : ℕ} (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) :
    bradfordU x k.succ.succ 0 = 0 := by
  simp [bradfordU]

/-- Entry `(k.succ.succ, j.succ)` of `bradfordU x` is the coordinate `x j k`. -/
@[simp]
theorem bradfordU_succ_succ_succ {n : ℕ} (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) (j : Fin (n + 2)) :
    bradfordU x k.succ.succ j.succ = x j k := by
  simp [bradfordU]

/-- Bradford's `(n + 3) × (n + 3)` signature/weight matrix `W`, having `1` at `(0, 1)` and
`(1, 0)`, `-2` along the remaining diagonal entries `(2 + k, 2 + k)`, and `0` elsewhere. -/
def bradfordW (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.cases 0 (Fin.cases 1 (fun _ ↦ 0)) c)
      (fun r' ↦
        Fin.cases
          (Fin.cases 1 (fun _ ↦ 0) c)
          (fun k ↦
            Fin.cases 0 (Fin.cases 0 (fun l ↦ if k = l then -2 else 0)) c)
          r')
      r

/-- Definitional unfolding of `bradfordW`. -/
theorem bradfordW_def (n : ℕ) :
    bradfordW n =
      Matrix.of fun r c ↦
        Fin.cases
          (Fin.cases 0 (Fin.cases 1 (fun _ ↦ 0)) c)
          (fun r' ↦
            Fin.cases
              (Fin.cases 1 (fun _ ↦ 0) c)
              (fun k ↦
                Fin.cases 0 (Fin.cases 0 (fun l ↦ if k = l then -2 else 0)) c)
              r')
          r :=
  rfl

@[simp] private lemma bradfordW_zero_zero (n : ℕ) : bradfordW n 0 0 = 0 := by simp [bradfordW]

@[simp] private lemma bradfordW_zero_one (n : ℕ) : bradfordW n 0 1 = 1 := by
  rw [← Fin.succ_zero_eq_one, bradfordW, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Fin.cases_zero]

@[simp] private lemma bradfordW_zero_succ_succ (n : ℕ) (l : Fin (n + 1)) :
    bradfordW n 0 l.succ.succ = 0 := by simp [bradfordW]

@[simp] private lemma bradfordW_one_zero (n : ℕ) : bradfordW n 1 0 = 1 := by
  rw [← Fin.succ_zero_eq_one, bradfordW, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
    Fin.cases_zero]

@[simp] private lemma bradfordW_one_one (n : ℕ) : bradfordW n 1 1 = 0 := by
  rw [← Fin.succ_zero_eq_one, bradfordW, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
    Fin.cases_succ]

@[simp] private lemma bradfordW_one_succ_succ (n : ℕ) (l : Fin (n + 1)) :
    bradfordW n 1 l.succ.succ = 0 := by
  rw [← Fin.succ_zero_eq_one, bradfordW, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
    Fin.cases_succ]

@[simp] private lemma bradfordW_succ_succ_zero (n : ℕ) (k : Fin (n + 1)) :
    bradfordW n k.succ.succ 0 = 0 := by simp [bradfordW]

@[simp] private lemma bradfordW_succ_succ_one (n : ℕ) (k : Fin (n + 1)) :
    bradfordW n k.succ.succ 1 = 0 := by
  rw [← Fin.succ_zero_eq_one, bradfordW, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ,
    Fin.cases_succ, Fin.cases_zero]

@[simp] private lemma bradfordW_succ_succ_succ_succ (n : ℕ) (k l : Fin (n + 1)) :
    bradfordW n k.succ.succ l.succ.succ = if k = l then -2 else 0 := by simp [bradfordW]

private lemma bradfordW_mul_vec {n : ℕ} (v : Fin (n + 3) → ℝ) :
    (∑ b, bradfordW n 0 b * v b = v 1) ∧
    (∑ b, bradfordW n 1 b * v b = v 0) ∧
    (∀ k : Fin (n + 1), ∑ b, bradfordW n k.succ.succ b * v b = -2 * v k.succ.succ) := by
  refine ⟨?_, ?_, fun k ↦ ?_⟩ <;> · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp

/-- **Bradford's matrix factorization (`Uᵀ W U = D`).** For any `n + 2` points
`x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))`, `(bradfordU x)ᵀ * bradfordW n * bradfordU x`
equals the bordered Cayley–Menger matrix `cayleyMengerPointsMatrix x`. -/
theorem bradfordU_transpose_mul_bradfordW_mul_bradfordU {n : ℕ}
    (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))) :
    (bradfordU x)ᵀ * bradfordW n * bradfordU x = cayleyMengerPointsMatrix x := by
  have hWU0 (c : Fin (n + 3)) : (bradfordW n * bradfordU x) 0 c = bradfordU x 1 c := by
    simpa [Matrix.mul_apply] using (bradfordW_mul_vec (fun b ↦ bradfordU x b c)).1
  have hWU1 (c : Fin (n + 3)) : (bradfordW n * bradfordU x) 1 c = bradfordU x 0 c := by
    simpa [Matrix.mul_apply] using (bradfordW_mul_vec (fun b ↦ bradfordU x b c)).2.1
  have hWUs (k : Fin (n + 1)) (c : Fin (n + 3)) :
      (bradfordW n * bradfordU x) k.succ.succ c = -2 * bradfordU x k.succ.succ c := by
    simpa [Matrix.mul_apply] using (bradfordW_mul_vec (fun b ↦ bradfordU x b c)).2.2 k
  ext r c
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  change (bradfordU x)ᵀ r 0 * (bradfordW n * bradfordU x) 0 c +
      ((bradfordU x)ᵀ r 1 * (bradfordW n * bradfordU x) 1 c +
        ∑ k : Fin (n + 1),
          (bradfordU x)ᵀ r k.succ.succ * (bradfordW n * bradfordU x) k.succ.succ c) =
    cayleyMengerPointsMatrix x r c
  simp_rw [Matrix.transpose_apply, hWU0, hWU1, hWUs]
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
  · simp
  · simp
  · simp
  · simp only [bradfordU_zero_succ, bradfordU_one_succ, bradfordU_succ_succ_succ,
      cayleyMengerPointsMatrix_succ_succ, mul_one, one_mul]
    have hsum :
        ∑ k : Fin (n + 1), x i k * (-2 * x j k) = -2 * ∑ k : Fin (n + 1), x i k * x j k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hdist : dist (x i) (x j) ^ 2 =
        ‖x i‖ ^ 2 + ‖x j‖ ^ 2 - 2 * ∑ k : Fin (n + 1), x i k * x j k := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp_rw [Real.dist_eq, sq_abs]
      have hexp : ∑ k : Fin (n + 1), (x i k - x j k) ^ 2 =
          ∑ k : Fin (n + 1), (x i k ^ 2 + x j k ^ 2 - 2 * (x i k * x j k)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, hdist]; ring

private def splitBradfordWEquiv (n : ℕ) : Fin 2 ⊕ Fin (n + 1) ≃ Fin (n + 3) where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr k => k.succ.succ
  invFun := Fin.cases (Sum.inl 0) (Fin.cases (Sum.inl 1) Sum.inr)
  left_inv := fun | Sum.inl a => by fin_cases a <;> rfl | Sum.inr _ => by simp
  right_inv := Fin.cases rfl (Fin.cases rfl fun _ ↦ by simp)

/-- In general dimension, `(bradfordW n).det = -(-2)^(n + 1)`. -/
theorem det_bradfordW (n : ℕ) : (bradfordW n).det = -((-2 : ℝ) ^ (n + 1)) := by
  have hsub : (bradfordW n).submatrix (splitBradfordWEquiv n) (splitBradfordWEquiv n) =
      Matrix.fromBlocks (Matrix.of ![![0, 1], ![1, 0]]) 0 0
        (Matrix.diagonal fun _ : Fin (n + 1) ↦ (-2 : ℝ)) := by
    ext x y
    rcases x with a | k <;> rcases y with b | l
    · fin_cases a <;> fin_cases b <;> simp [splitBradfordWEquiv]
    · fin_cases a <;> simp [splitBradfordWEquiv]
    · fin_cases b <;> simp [splitBradfordWEquiv]
    · simp [splitBradfordWEquiv, Matrix.diagonal_apply]
  rw [← Matrix.det_submatrix_equiv_self (splitBradfordWEquiv n) (bradfordW n), hsub,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_diagonal]
  simp

/-- For `n = 2` (the tetrahedral `5 × 5` case in Section 2), `(bradfordW 2).det = 8`. -/
theorem det_bradfordW_two : (bradfordW 2).det = 8 := by
  rw [det_bradfordW]; norm_num

/-- Expanding `bradfordU x` along column `0` yields the `(n + 2) × (n + 2)` homogeneous
coordinate determinant with top row `(1, ..., 1)` and coordinate rows `x j k`. -/
theorem det_bradfordU {n : ℕ} (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))) :
    (bradfordU x).det =
      (Matrix.of fun r (j : Fin (n + 2)) ↦ Fin.cases 1 (fun k ↦ x j k) r).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i.succ : ℕ) * bradfordU x i.succ 0 *
      ((bradfordU x).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz : bradfordU x i.succ 0 = 0 :=
      Fin.cases (bradfordU_one_zero x) (bradfordU_succ_succ_zero x) i
    rw [hz, mul_zero, zero_mul]
  rw [hrest, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, bradfordU_zero_zero, Fin.succAbove_zero]
  refine congrArg Matrix.det (Matrix.ext fun r j ↦ Fin.cases ?_ (fun k ↦ ?_) r)
  · simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, bradfordU_one_succ,
      Matrix.of_apply, Fin.cases_zero]
  · simp only [Matrix.submatrix_apply, bradfordU_succ_succ_succ, Matrix.of_apply, Fin.cases_succ]

/-- **General determinant identity from Bradford's factorization.** For `n + 2` points in
`EuclideanSpace ℝ (Fin (n + 1))`,
`(cayleyMengerPointsMatrix x).det = -(-2)^(n + 1) * (bradfordU x).det ^ 2`. -/
theorem det_cayleyMengerPointsMatrix_eq_det_bradfordW_mul_det_bradfordU_sq {n : ℕ}
    (x : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))) :
    (cayleyMengerPointsMatrix x).det = -((-2 : ℝ) ^ (n + 1)) * (bradfordU x).det ^ 2 := by
  rw [← bradfordU_transpose_mul_bradfordW_mul_bradfordU x, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_bradfordW]
  ring

/-- **Bradford's Section 2 tetrahedral factorization identity (`|D| = 8 |U|^2`).** For four
points `x : Fin 4 → EuclideanSpace ℝ (Fin 3)`,
`(cayleyMengerPointsMatrix x).det = 8 * (bradfordU x).det ^ 2`. -/
theorem det_cayleyMengerPointsMatrix_two_eq_eight_mul_det_bradfordU_sq
    (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (cayleyMengerPointsMatrix x).det = 8 * (bradfordU x).det ^ 2 := by
  rw [det_cayleyMengerPointsMatrix_eq_det_bradfordW_mul_det_bradfordU_sq (n := 2)]; norm_num

end BradfordFactorization

/-! ### 4. Vanishing for affinely dependent, lower-dimensional, and coplanar configurations -/

section DimensionVanishing

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private lemma linearIndependent_vsub_succ_iff {n : ℕ} (x : Fin (n + 2) → P) :
    AffineIndependent ℝ x ↔
      LinearIndependent ℝ (fun i : Fin (n + 1) ↦ x i.succ -ᵥ x 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ x 0]
  let e : Fin (n + 1) ≃ {j : Fin (n + 2) // j ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun j ↦ j.1.pred j.2
      left_inv := fun i ↦ by simp
      right_inv := fun j ↦ Subtype.ext (Fin.succ_pred j.1 j.2) }
  exact (linearIndependent_equiv e).symm

/-- **Cayley–Menger vanishing for affinely dependent configurations.** In any Euclidean affine
space `(V, P)`, if `n + 2` points `x : Fin (n + 2) → P` are not affinely independent, then
`(cayleyMengerPointsMatrix x).det = 0`. -/
theorem det_cayleyMengerPointsMatrix_eq_zero_of_not_affineIndependent {n : ℕ}
    (x : Fin (n + 2) → P) (hdep : ¬ AffineIndependent ℝ x) :
    (cayleyMengerPointsMatrix x).det = 0 := by
  have hlin : ¬ LinearIndependent ℝ (fun i : Fin (n + 1) ↦ x i.succ -ᵥ x 0) := by
    rwa [linearIndependent_vsub_succ_iff] at hdep
  let v : Fin (n + 1) → V := fun i ↦ x i.succ -ᵥ x 0
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hle : Module.finrank ℝ W ≤ n + 1 := by
    simpa [W, Set.finrank] using (finrank_range_le_card (R := ℝ) v)
  have hne : Module.finrank ℝ W ≠ n + 1 := fun heq ↦ hlin <| by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]; exact heq.symm
  have hlt : Module.finrank ℝ W < n + 1 := lt_of_le_of_ne hle hne
  let b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  have hmem (j : Fin (n + 2)) : x j -ᵥ x 0 ∈ W :=
    Fin.cases (by simp [W]) (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) j
  let y : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1)) := fun j ↦
    WithLp.toLp 2 fun k : Fin (n + 1) ↦
      if hk : (k : ℕ) < Module.finrank ℝ W then b.repr ⟨x j -ᵥ x 0, hmem j⟩ ⟨k, hk⟩ else 0
  have hdist (i j : Fin (n + 2)) : dist (x i) (x j) = dist (y i) (y j) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    let wi : W := ⟨x i -ᵥ x 0, hmem i⟩
    let wj : W := ⟨x j -ᵥ x 0, hmem j⟩
    let emb : Fin (Module.finrank ℝ W) ↪ Fin (n + 1) :=
      ⟨fun r ↦ ⟨r.1, lt_trans r.2 hlt⟩, fun _ _ hr ↦ Fin.ext (by simpa using hr)⟩
    have hy_emb (j' : Fin (n + 2)) (r : Fin (Module.finrank ℝ W)) :
        y j' (emb r) = b.repr ⟨x j' -ᵥ x 0, hmem j'⟩ r := by
      change (if hk : (r : ℕ) < Module.finrank ℝ W then
          b.repr ⟨x j' -ᵥ x 0, hmem j'⟩ ⟨r, hk⟩ else 0) = b.repr ⟨x j' -ᵥ x 0, hmem j'⟩ r
      split_ifs with hk
      · rfl
      · exact absurd r.isLt hk
    calc
      dist (x i) (x j) ^ 2 = ‖wi - wj‖ ^ 2 := by
        rw [dist_eq_norm_vsub V, show x i -ᵥ x j = ((wi - wj : W) : V) by simp [wi, wj],
          Submodule.norm_coe]
      _ = ∑ r : Fin (Module.finrank ℝ W), (b.repr wi r - b.repr wj r) ^ 2 := by
        rw [← b.repr.norm_map, map_sub, EuclideanSpace.real_norm_sq_eq]; rfl
      _ = ∑ r : Fin (Module.finrank ℝ W), (y i (emb r) - y j (emb r)) ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hy_emb i r, hy_emb j r]
      _ = ∑ k ∈ Finset.univ.map emb, (y i k - y j k) ^ 2 :=
        (Finset.sum_map Finset.univ emb (fun k ↦ (y i k - y j k) ^ 2)).symm
      _ = ∑ k : Fin (n + 1), (y i k - y j k) ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        have hnot : ¬ (k : ℕ) < Module.finrank ℝ W := fun hklt ↦
          hk (Finset.mem_map.mpr ⟨⟨k, hklt⟩, Finset.mem_univ _, rfl⟩)
        simp [y, hnot]
      _ = dist (y i) (y j) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]; simp_rw [Real.dist_eq, sq_abs]
  have hdetU : (bradfordU y).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last n).succ.succ (Fin.cases ?_ fun j ↦ ?_)
    · exact bradfordU_succ_succ_zero y (Fin.last n)
    · rw [bradfordU_succ_succ_succ]
      have hnot : ¬ n < Module.finrank ℝ W := by omega
      simp [y, hnot]
  rw [cayleyMengerPointsMatrix_congr_dist hdist,
    det_cayleyMengerPointsMatrix_eq_det_bradfordW_mul_det_bradfordU_sq, hdetU]
  ring

/-- **Cayley–Menger vanishing in dimension at most `n`.** In a finite-dimensional Euclidean
affine space `(V, P)` with `Module.finrank ℝ V ≤ n`, the Cayley–Menger determinant of any
`n + 2` points vanishes. -/
theorem det_cayleyMengerPointsMatrix_eq_zero_of_finrank_le [Module.Finite ℝ V] {n : ℕ}
    (hrank : Module.finrank ℝ V ≤ n) (x : Fin (n + 2) → P) :
    (cayleyMengerPointsMatrix x).det = 0 := by
  refine det_cayleyMengerPointsMatrix_eq_zero_of_not_affineIndependent x fun hind ↦ ?_
  have hcard : n + 2 ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range x)) + 1 := by
    simpa using hind.card_le_finrank_succ
  have hsub : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) ≤ Module.finrank ℝ V :=
    Submodule.finrank_le _
  omega

/-- **Cayley–Menger vanishing for four coplanar points.** In any Euclidean affine space `(V, P)`,
if four points `x : Fin 4 → P` are coplanar, then `(cayleyMengerPointsMatrix x).det = 0`. -/
theorem det_cayleyMengerPointsMatrix_eq_zero_of_coplanar (x : Fin 4 → P)
    (hcop : Coplanar ℝ (Set.range x)) :
    (cayleyMengerPointsMatrix x).det = 0 := by
  refine det_cayleyMengerPointsMatrix_eq_zero_of_not_affineIndependent (n := 2) x fun hind ↦ ?_
  have : FiniteDimensional ℝ (vectorSpan ℝ (Set.range x)) := hcop.finiteDimensional_vectorSpan
  have hfr : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) ≤ 2 := hcop.finrank_le_two
  have hcard : 4 ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range x)) + 1 := by
    simpa using hind.card_le_finrank_succ
  omega

end DimensionVanishing

end Papers.arxiv_2211_05539
