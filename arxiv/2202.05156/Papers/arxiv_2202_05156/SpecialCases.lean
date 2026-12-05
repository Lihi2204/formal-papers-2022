module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "A simple sum
   for simplices", arXiv:2202.05156 (v1), https://arxiv.org/abs/2202.05156. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05156.SimplexIdentity

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Low-Dimensional Special Cases and Triangular Bipyramid Example

Formalization of the low-dimensional specializations ($n = 1, 2, 3$), the planar quadrilateral
identity (`\eqref{E:college}`, `\eqref{E:collegedet}`), and the triangular bipyramid example
from Section 1 of Christian Aebi and Grant Cairns,
"A simple sum for simplices" (`arXiv:2202.05156v1`).

## Main declarations

* `Papers.arxiv_2202_05156.planarTriangleArea`: signed triangle area $K_{ABC}$ in $\mathbb{R}^2$
  defined by $2K_{ABC} = \det[B - A, C - A]$.
* `Papers.arxiv_2202_05156.quadrilateral_area_identity`: planar quadrilateral identity
  `\eqref{E:college}`, $K_{BCD} A - K_{ACD} B + K_{ABD} C - K_{ABC} D = 0$.
* `Papers.arxiv_2202_05156.quadrilateral_det_identity`: determinant quadrilateral identity
  `\eqref{E:collegedet}` ($n = 2$ specialization).
* `Papers.arxiv_2202_05156.simplex_vector_sum_one_eq_zero`: $n = 1$ specialization,
  $(A_2 - A_1) A_0 + (A_0 - A_2) A_1 + (A_1 - A_0) A_2 = 0$.
* `Papers.arxiv_2202_05156.simplex_vector_sum_three_eq_zero`: $n = 3$ 5-point expansion.
* `Papers.arxiv_2202_05156.triangularBipyramidPoints`: the 5 vertices in $\mathbb{R}^3$ of the
  triangular bipyramid in Figure .
* `Papers.arxiv_2202_05156.triangularBipyramid_vector_sum_eq_zero`: the identity
  $3A_0 - 2A_1 - 2A_2 - 2A_3 + 3A_4 = 0$ for the triangular bipyramid.

## Source correspondence

* Section 1, planar quadrilateral identity `\eqref{E:college}` and `\eqref{E:collegedet}`,
  Figure  (`higherdims.tex:107-129, 149`).
* Section 1, $n = 1$ special case (`higherdims.tex:144-148`).
* Section 1, $n = 3$ special case and triangular bipyramid example, Figure
  (`higherdims.tex:150-168`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05156

section DimensionOneAndTwo

/-- Section 1 ($n = 1$ case, lines 144–148): for three points $A_0, A_1, A_2 \in \mathbb{R}^1$,
$$(A_2 - A_1) A_0 + (A_0 - A_2) A_1 + (A_1 - A_0) A_2 = 0.$$ -/
theorem simplex_vector_sum_one_eq_zero (A : Fin 3 → (Fin 1 → ℝ)) :
    (A 2 0 - A 1 0) • A 0 + (A 0 0 - A 2 0) • A 1 + (A 1 0 - A 0 0) • A 2 = 0 := by
  have h := simplex_vector_sum_eq_zero A
  rw [Fin.sum_univ_three] at h
  have h0 : simplexDet A 0 = A 2 0 - A 1 0 := by
    rw [simplexDet_def, Matrix.det_fin_one]
    simp
  have h1 : simplexDet A 1 = A 0 0 - A 2 0 := by
    rw [simplexDet_def, Matrix.det_fin_one]
    simp [cyclicPoint_def]
  have h2 : simplexDet A 2 = A 1 0 - A 0 0 := by
    rw [simplexDet_def, Matrix.det_fin_one]
    simp [cyclicPoint_def]
  simp only [Fin.val_zero, zero_mul, pow_zero, one_smul, Fin.val_one',
    Fin.val_two, h0, h1, h2] at h
  norm_num at h
  simpa [add_assoc] using h

/-- Signed area $K_{ABC}$ of a planar triangle $(A, B, C)$ in $\mathbb{R}^2$, defined in Section 1
(line 124) by $2 K_{ABC} = \det[B - A, C - A]$. -/
noncomputable def planarTriangleArea (A B C : Fin 2 → ℝ) : ℝ :=
  ((Matrix.of fun r (c : Fin 2) ↦ if c = 0 then B r - A r else C r - A r).det) / 2

theorem planarTriangleArea_def (A B C : Fin 2 → ℝ) :
    planarTriangleArea A B C =
      ((Matrix.of fun r (c : Fin 2) ↦ if c = 0 then B r - A r else C r - A r).det) / 2 := by
  rfl

/-- Section 1, equation `\eqref{E:collegedet}` and $n = 2$ specialization (lines 125–129, 149):
for four points $A, B, C, D \in \mathbb{R}^2$,
$$\det[C - B, D - B] A - \det[D - C, A - C] B
  + \det[A - D, B - D] C - \det[B - A, C - A] D = 0.$$ -/
theorem quadrilateral_det_identity (A B C D : Fin 2 → ℝ) :
    (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then C r - B r else D r - B r).det • A -
      (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then D r - C r else A r - C r).det • B +
      (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then A r - D r else B r - D r).det • C -
      (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then B r - A r else C r - A r).det • D = 0 := by
  let P : Fin 4 → (Fin 2 → ℝ) := ![A, B, C, D]
  have h := simplex_vector_sum_eq_zero P
  rw [Fin.sum_univ_four] at h
  have h0 : simplexDet P 0 =
      (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then C r - B r else D r - B r).det := by
    rw [simplexDet_def]
    congr 1
    ext r c; fin_cases c <;> simp [P]
  have h1 : simplexDet P 1 =
      (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then D r - C r else A r - C r).det := by
    rw [simplexDet_def]
    congr 1
    ext r c; fin_cases c <;> simp [P, cyclicPoint_def]
  have h2 : simplexDet P 2 =
      (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then A r - D r else B r - D r).det := by
    rw [simplexDet_def]
    congr 1
    ext r c; fin_cases c <;> simp [P, cyclicPoint_def]
  have h3 : simplexDet P 3 =
      (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then B r - A r else C r - A r).det := by
    rw [simplexDet_def]
    congr 1
    ext r c; fin_cases c <;> simp [P, cyclicPoint_def]
  simp only [Fin.val_zero, zero_mul, pow_zero, one_smul, Fin.val_one',
    Fin.val_two, h0, h1, h2, h3, P, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  norm_num at h
  calc
    (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then C r - B r else D r - B r).det • A -
        (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then D r - C r else A r - C r).det • B +
        (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then A r - D r else B r - D r).det • C -
        (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then B r - A r else C r - A r).det • D =
      (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then C r - B r else D r - B r).det • A +
          -((Matrix.of fun r (c : Fin 2) ↦ if c = 0 then D r - C r else A r - C r).det • B) +
        (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then A r - D r else B r - D r).det • C +
      -((Matrix.of fun r (c : Fin 2) ↦ if c = 0 then B r - A r else C r - A r).det • D) := by
      module
    _ = 0 := h

/-- Cyclic permutation of vertices leaves the signed triangle area unchanged:
$K_{BCA} = K_{ABC}$. -/
theorem planarTriangleArea_cycle (A B C : Fin 2 → ℝ) :
    planarTriangleArea B C A = planarTriangleArea A B C := by
  simp only [planarTriangleArea_def]
  congr 1
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp
  ring

/-- Section 1, equation `\eqref{E:college}` (Figure , lines 118–120):
for planar quadrilateral vertices $A, B, C, D \in \mathbb{R}^2$ in cyclic order,
$$K_{BCD} A - K_{ACD} B + K_{ABD} C - K_{ABC} D = 0.$$ -/
theorem quadrilateral_area_identity (A B C D : Fin 2 → ℝ) :
    planarTriangleArea B C D • A - planarTriangleArea A C D • B +
      planarTriangleArea A B D • C - planarTriangleArea A B C • D = 0 := by
  have hdet := quadrilateral_det_identity A B C D
  have hhalf : ((2 : ℝ)⁻¹) •
      ((Matrix.of fun r (c : Fin 2) ↦ if c = 0 then C r - B r else D r - B r).det • A -
        (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then D r - C r else A r - C r).det • B +
        (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then A r - D r else B r - D r).det • C -
        (Matrix.of fun r (c : Fin 2) ↦ if c = 0 then B r - A r else C r - A r).det • D) = 0 := by
    rw [hdet, smul_zero]
  have hcyc : planarTriangleArea B C D • A - planarTriangleArea C D A • B +
      planarTriangleArea D A B • C - planarTriangleArea A B C • D = 0 := by
    simpa only [planarTriangleArea_def, div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹),
      ← smul_smul, smul_sub, smul_add] using hhalf
  rwa [planarTriangleArea_cycle A C D, ← planarTriangleArea_cycle D A B] at hcyc

end DimensionOneAndTwo

section DimensionThreeAndBipyramid

/-- Section 1 ($n = 3$ case, lines 150–155): for five points
$A_0, A_1, A_2, A_3, A_4 \in \mathbb{R}^3$,
$$\Delta_0 A_0 + \Delta_1 A_1 + \Delta_2 A_2 + \Delta_3 A_3 + \Delta_4 A_4 = 0.$$ -/
theorem simplex_vector_sum_three_eq_zero (A : Fin 5 → (Fin 3 → ℝ)) :
    simplexDet A 0 • A 0 + simplexDet A 1 • A 1 + simplexDet A 2 • A 2 +
      simplexDet A 3 • A 3 + simplexDet A 4 • A 4 = 0 := by
  have h := simplex_vector_sum_eq_zero A
  rw [Fin.sum_univ_five] at h
  simp only [Fin.val_zero, zero_mul, pow_zero, one_smul, Fin.val_one',
    Fin.val_two] at h
  norm_num at h
  simpa [add_assoc] using h

/-- Section 1, Figure  (line 157): the five vertices in $\mathbb{R}^3$ of the
triangular bipyramid $A_0 = (0, 0, -1)$, $A_1 = (1, 0, 0)$, $A_2 = (0, 1, 0)$,
$A_3 = (-1, -1, 0)$, $A_4 = (0, 0, 1)$. -/
def triangularBipyramidPoints : Fin 5 → (Fin 3 → ℝ) :=
  ![![0, 0, -1], ![1, 0, 0], ![0, 1, 0], ![-1, -1, 0], ![0, 0, 1]]

theorem triangularBipyramid_simplexDet_zero :
    simplexDet triangularBipyramidPoints 0 = 3 := by
  rw [simplexDet_def, Matrix.det_fin_three]
  simp [triangularBipyramidPoints]
  norm_num

theorem triangularBipyramid_simplexDet_one :
    simplexDet triangularBipyramidPoints 1 = -2 := by
  rw [simplexDet_def, Matrix.det_fin_three]
  simp [triangularBipyramidPoints, cyclicPoint_def]
  norm_num

theorem triangularBipyramid_simplexDet_two :
    simplexDet triangularBipyramidPoints 2 = -2 := by
  rw [simplexDet_def, Matrix.det_fin_three]
  simp [triangularBipyramidPoints, cyclicPoint_def]
  norm_num

theorem triangularBipyramid_simplexDet_three :
    simplexDet triangularBipyramidPoints 3 = -2 := by
  rw [simplexDet_def, Matrix.det_fin_three]
  simp [triangularBipyramidPoints, cyclicPoint_def]
  norm_num

theorem triangularBipyramid_simplexDet_four :
    simplexDet triangularBipyramidPoints 4 = 3 := by
  rw [simplexDet_def, Matrix.det_fin_three]
  simp [triangularBipyramidPoints, cyclicPoint_def]
  norm_num

/-- Section 1, Figure  (line 159): applying the Main Theorem to the triangular
bipyramid gives $3 A_0 - 2 A_1 - 2 A_2 - 2 A_3 + 3 A_4 = 0$. -/
theorem triangularBipyramid_vector_sum_eq_zero :
    (3 : ℝ) • triangularBipyramidPoints 0 - (2 : ℝ) • triangularBipyramidPoints 1 -
      (2 : ℝ) • triangularBipyramidPoints 2 - (2 : ℝ) • triangularBipyramidPoints 3 +
      (3 : ℝ) • triangularBipyramidPoints 4 = 0 := by
  have h := simplex_vector_sum_three_eq_zero triangularBipyramidPoints
  rw [triangularBipyramid_simplexDet_zero, triangularBipyramid_simplexDet_one,
    triangularBipyramid_simplexDet_two, triangularBipyramid_simplexDet_three,
    triangularBipyramid_simplexDet_four] at h
  calc
    (3 : ℝ) • triangularBipyramidPoints 0 - (2 : ℝ) • triangularBipyramidPoints 1 -
        (2 : ℝ) • triangularBipyramidPoints 2 - (2 : ℝ) • triangularBipyramidPoints 3 +
        (3 : ℝ) • triangularBipyramidPoints 4 =
      (3 : ℝ) • triangularBipyramidPoints 0 + (-2 : ℝ) • triangularBipyramidPoints 1 +
        (-2 : ℝ) • triangularBipyramidPoints 2 + (-2 : ℝ) • triangularBipyramidPoints 3 +
        (3 : ℝ) • triangularBipyramidPoints 4 := by
      module
    _ = 0 := h

end DimensionThreeAndBipyramid

end Papers.arxiv_2202_05156

end
