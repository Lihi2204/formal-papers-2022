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

public import Papers.arxiv_2211_05539.CayleyMenger
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Counterexample to the Literal Line-50 Cayley–Menger Display (`arXiv:2211.05539v1`)

In `main.tex` (`arXiv:2211.05539v1`, Section 2, lines 45–51), the
tetrahedral Cayley–Menger determinant display typesets entry `(5, 2)` (1-indexed; row `4`, column
`1` in `Fin 5`) as `d_{42}^2` rather than `d_{41}^2`:
```
  [ 0    1        1        1        1    ]
  [ 1    0        d_{12}^2 d_{13}^2 d_{14}^2 ]
  [ 1    d_{21}^2 0        d_{23}^2 d_{24}^2 ]
  [ 1    d_{31}^2 d_{32}^2 0        d_{34}^2 ]
  [ 1    d_{42}^2 d_{42}^2 d_{43}^2 0    ].
```
This module formalizes that literal `5 × 5` matrix (`literalLine50Matrix`) and evaluates both the
true Cayley–Menger determinant (`8`) and the literal line-50 determinant (`12`) on the
nondegenerate orthogonal unit tetrahedron `unitOrthTetrahedron` in `EuclideanSpace ℝ (Fin 3)` (of
volume `1 / 6`), proving that the literal display does not equal `288 * T.volume ^ 2`.

## Main declarations

- `Papers.arxiv_2211_05539.literalLine50Matrix`: the literal `5 × 5` matrix displayed on line 50
  of `main.tex`.
- `Papers.arxiv_2211_05539.unitOrthTetrahedron`: the nondegenerate orthogonal unit tetrahedron
  with vertices `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` in `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2211_05539.unitOrthTetrahedron_cayleyMengerDet` and
  `Papers.arxiv_2211_05539.unitOrthTetrahedron_volume`: verification that
  `(cayleyMengerPointsMatrix unitOrthTetrahedron.points).det = 8`,
  `288 * unitOrthTetrahedron.volume ^ 2 = 8`, and `unitOrthTetrahedron.volume = 1 / 6`.
- `Papers.arxiv_2211_05539.literalLine50Matrix_unitOrthTetrahedron_det` and
  `Papers.arxiv_2211_05539.literalLine50Matrix_unitOrthTetrahedron_ne_volume_formula`:
  proof that `(literalLine50Matrix unitOrthTetrahedron.points).det = 12 ≠ 8`.

## Source correspondence

- `main.tex` (`arXiv:2211.05539v1`):
  - Section 2 (`Cayley-Menger determinants`, lines 45–51): `literalLine50Matrix`,
    `literalLine50Matrix_unitOrthTetrahedron_det`, and
    `literalLine50Matrix_unitOrthTetrahedron_ne_volume_formula`.

## Formalization Notes

- Entry `(5, 2)` of the displayed `5 × 5` Cayley–Menger determinant matrix on line 50 of
  `main.tex` (`arXiv:2211.05539v1`) is typeset as `d_{42}^2` rather
  than `d_{41}^2`; see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2211_05539

/-! ### 1. Literal line-50 matrix definition -/

/-- The literal `5 × 5` matrix displayed on line 50 of `main.tex`
(`arXiv:2211.05539v1`), matching `cayleyMengerPointsMatrix x` everywhere except at `(4, 1)`
(1-indexed row `5`, column `2`), where `d_{42}^2 = dist (x 3) (x 1) ^ 2` appears in place of
`d_{41}^2 = dist (x 3) (x 0) ^ 2`. -/
noncomputable def literalLine50Matrix {P : Type*} [PseudoMetricSpace P] (x : Fin 4 → P) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun r c ↦
    if r = 4 ∧ c = 1 then dist (x 3) (x 1) ^ 2 else cayleyMengerPointsMatrix x r c

/-- Definitional unfolding of `literalLine50Matrix`. -/
theorem literalLine50Matrix_def {P : Type*} [PseudoMetricSpace P] (x : Fin 4 → P) :
    literalLine50Matrix x =
      Matrix.of fun r c ↦
        if r = 4 ∧ c = 1 then dist (x 3) (x 1) ^ 2 else cayleyMengerPointsMatrix x r c :=
  rfl

/-- At `(4, 1)` (1-indexed `(5, 2)`), `literalLine50Matrix x` has `dist (x 3) (x 1) ^ 2`. -/
@[simp]
theorem literalLine50Matrix_four_one {P : Type*} [PseudoMetricSpace P] (x : Fin 4 → P) :
    literalLine50Matrix x 4 1 = dist (x 3) (x 1) ^ 2 := by
  simp [literalLine50Matrix]

/-- Outside `(4, 1)`, `literalLine50Matrix x` agrees entrywise with `cayleyMengerPointsMatrix x`. -/
@[simp]
theorem literalLine50Matrix_apply_of_ne {P : Type*} [PseudoMetricSpace P] (x : Fin 4 → P)
    {r c : Fin 5} (h : ¬ (r = 4 ∧ c = 1)) :
    literalLine50Matrix x r c = cayleyMengerPointsMatrix x r c := by
  simp [literalLine50Matrix, h]

/-! ### 2. Orthogonal unit tetrahedron in `ℝ³` -/

/-- The standard nondegenerate orthogonal unit tetrahedron in `EuclideanSpace ℝ (Fin 3)` with
vertices `(0, 0, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, and `(0, 0, 1)`. -/
noncomputable def unitOrthTetrahedron : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 where
  points := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
  independent := by
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
    change AffineIndependent ℝ pts
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0]
    let e : Fin 3 ≃ {j : Fin 4 // j ≠ 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun j ↦ j.1.pred j.2
        left_inv := fun i ↦ by simp
        right_inv := fun j ↦ Subtype.ext (Fin.succ_pred j.1 j.2) }
    refine (linearIndependent_equiv e).mp ?_
    change LinearIndependent ℝ (fun i : Fin 3 ↦ pts (e i) -ᵥ pts 0)
    have hvec : (fun i : Fin 3 ↦ pts (e i) -ᵥ pts 0) =
        ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) := by
      ext i k
      fin_cases i <;> simp [e, pts]
    rw [hvec]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent

@[simp] private lemma unitOrthTetrahedron_point_zero :
    unitOrthTetrahedron.points 0 = 0 := rfl

@[simp] private lemma unitOrthTetrahedron_point_one :
    unitOrthTetrahedron.points 1 = EuclideanSpace.single 0 1 := rfl

@[simp] private lemma unitOrthTetrahedron_point_two :
    unitOrthTetrahedron.points 2 = EuclideanSpace.single 1 1 := rfl

@[simp] private lemma unitOrthTetrahedron_point_three :
    unitOrthTetrahedron.points 3 = EuclideanSpace.single 2 1 := rfl

private lemma dist_sq_single_zero (k : Fin 3) :
    dist (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single k 1) ^ 2 = 1 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  fin_cases k <;> simp

private lemma dist_sq_single_ne {a b : Fin 3} (hab : a ≠ b) :
    dist (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b 1) ^ 2 = 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp_all <;> norm_num

/-- The homogeneous coordinate determinant `|U|` of `unitOrthTetrahedron` equals `1`. -/
theorem det_bradfordU_unitOrthTetrahedron :
    (bradfordU unitOrthTetrahedron.points).det = 1 := by
  rw [det_bradfordU]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun r (j : Fin 4) ↦ Fin.cases 1 (fun k ↦ unitOrthTetrahedron.points j k) r
  have htri : M.IsUpperTriangular := by
    intro r j hlt
    fin_cases r <;> fin_cases j <;> simp_all [M] <;> rfl
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
  change ((1 : ℝ) * unitOrthTetrahedron.points 1 0) *
    unitOrthTetrahedron.points 2 1 * unitOrthTetrahedron.points 3 2 = 1
  simp

/-- For the orthogonal unit tetrahedron, both the true Cayley–Menger determinant and
`288 * unitOrthTetrahedron.volume ^ 2` equal `8`. -/
theorem unitOrthTetrahedron_cayleyMengerDet :
    (cayleyMengerPointsMatrix unitOrthTetrahedron.points).det = 8 ∧
      288 * unitOrthTetrahedron.volume ^ 2 = 8 := by
  have hcm : (cayleyMengerPointsMatrix unitOrthTetrahedron.points).det = 8 := by
    rw [det_cayleyMengerPointsMatrix_two_eq_eight_mul_det_bradfordU_sq,
      det_bradfordU_unitOrthTetrahedron]
    norm_num
  refine ⟨hcm, ?_⟩
  rw [← det_cayleyMengerPointsMatrix_three unitOrthTetrahedron, hcm]

/-- The orthogonal unit tetrahedron has volume `1 / 6`. -/
theorem unitOrthTetrahedron_volume :
    unitOrthTetrahedron.volume = 1 / 6 := by
  have hsq : unitOrthTetrahedron.volume ^ 2 = (1 / 6 : ℝ) ^ 2 := by
    linarith [unitOrthTetrahedron_cayleyMengerDet.2]
  have hpos : 0 ≤ unitOrthTetrahedron.volume := unitOrthTetrahedron.volume_pos.le
  nlinarith

/-! ### 3. Evaluation of the literal line-50 determinant and counterexample -/

private lemma fin4_succAbove_apply (a : Fin 4) (b : Fin 3) :
    a.succAbove b = if (b : ℕ) < (a : ℕ) then b.castSucc else b.succ := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma fin5_succAbove_apply (a : Fin 5) (b : Fin 4) :
    a.succAbove b = if (b : ℕ) < (a : ℕ) then b.castSucc else b.succ := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma det_fin_four (B : Matrix (Fin 4) (Fin 4) ℝ) :
    B.det =
      B 0 0 * (B.submatrix Fin.succ (0 : Fin 4).succAbove).det -
      B 0 1 * (B.submatrix Fin.succ (1 : Fin 4).succAbove).det +
      B 0 2 * (B.submatrix Fin.succ (2 : Fin 4).succAbove).det -
      B 0 3 * (B.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private lemma det_fin_five (A : Matrix (Fin 5) (Fin 5) ℝ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (0 : Fin 5).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 5).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 5).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 5).succAbove).det +
      A 0 4 * (A.submatrix Fin.succ (4 : Fin 5).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Evaluated on `unitOrthTetrahedron.points`, the literal `5 × 5` matrix on line 50 of
`main.tex` has determinant `12`. -/
theorem literalLine50Matrix_unitOrthTetrahedron_det :
    (literalLine50Matrix unitOrthTetrahedron.points).det = 12 := by
  have hentry (r c : Fin 5) :
      literalLine50Matrix unitOrthTetrahedron.points r c =
        if r = 0 ∧ c = 0 then 0
        else if r = 0 ∨ c = 0 then 1
        else if r = c then 0
        else if (r = 1 ∨ c = 1) ∧ ¬ (r = 4 ∧ c = 1) then 1
        else 2 := by
    refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
    · simp
    · simp
    · simp
    · simp only [literalLine50Matrix, Matrix.of_apply, cayleyMengerPointsMatrix_succ_succ]
      fin_cases i <;> fin_cases j <;>
        simp [dist_sq_single_ne, dist_comm]
  rw [det_fin_five]
  simp only [det_fin_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    fin4_succAbove_apply, fin5_succAbove_apply, hentry]
  norm_num

/-- **Counterexample to the literal line-50 display (`arXiv:2211.05539v1`).** For the
nondegenerate orthogonal unit tetrahedron `T = unitOrthTetrahedron`, the literal `5 × 5` matrix
on line 50 of `main.tex` satisfies
`(literalLine50Matrix T.points).det = 12 ≠ 8 = 288 * T.volume ^ 2`. -/
theorem literalLine50Matrix_unitOrthTetrahedron_ne_volume_formula :
    (literalLine50Matrix unitOrthTetrahedron.points).det ≠
      288 * unitOrthTetrahedron.volume ^ 2 := by
  rw [literalLine50Matrix_unitOrthTetrahedron_det, unitOrthTetrahedron_cayleyMengerDet.2]
  norm_num

end Papers.arxiv_2211_05539
