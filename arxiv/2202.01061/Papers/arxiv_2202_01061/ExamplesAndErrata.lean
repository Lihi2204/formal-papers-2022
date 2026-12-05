module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mazen Bou Khuzam, "A Direct Proof of the
   2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals", arXiv:2202.01061v1,
   https://arxiv.org/abs/2202.01061v1. Original paper copyright (c) 2021-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01061.BouKhuzamInequality
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Concrete Witnesses and Discrepancy Counterexamples

This module provides concrete convex quadrilateral witnesses and formal counterexamples to the
factor-of-2 and scalar-factor omissions in Section 3 (`main.tex` lines 627–694) of Mazen Bou
Khuzam's *"A Direct Proof of the 2nd Atiyah-Sutcliffe Conjecture for Convex Quadrilaterals"*
(`arXiv:2202.01061v1`):

* **Concrete witnesses**: we construct both the unit square
  `unitSquareQuad = ![0, 1, 1 + I, I]` and an asymmetric convex trapezoid
  `asymmetricTrapezoidQuad = ![0, 3, 2 + I, I]` with four distinct side lengths, proving that both
  satisfy `IsConvexQuad` and thereby instantiate `atiyahSutcliffeConjecture2_convexQuad`,
  `atiyahConjecture1_convexQuad`, `corollary1_S1_ge_four`,
  `corollary2_eight_S1_add_two_S2_ge_forty`, and `bouKhuzam_degree_six_ineq`.
* **Discrepancy counterexamples**: on `unitSquareQuad`, we evaluate the exact edge lengths,
  sub-triangle areas, `scalarPart`, `sineBlockSide`, `sineTermE`, and Bou Khuzam's six terms
  `bouKhuzamE12`..`bouKhuzamE24`, proving `scalarPart * sineBlockSide 0 ≠ 4 * E₃₄` (`4√2 ≠ 2√2`),
  `scalarPart * sineTermE ≠ 4 * (E₁₂ + E₂₃ + E₃₄ + E₁₄ - E₁₃ - E₂₄)` (`16 ≠ 8`), and
  `sineTermE ≠ 4 * (E₁₂ + E₂₃ + E₃₄ + E₁₄ - E₁₃ - E₂₄)` (with `2 * unitSquareQuad` giving
  `8 ≠ 512`), confirming the exact identity `P * E = 8 * (...)` from `BouKhuzamInequality.lean`.

## Main declarations

* `Papers.arxiv_2202_01061.unitSquareQuad`,
  `Papers.arxiv_2202_01061.isConvexQuad_unitSquareQuad`
* `Papers.arxiv_2202_01061.asymmetricTrapezoidQuad`,
  `Papers.arxiv_2202_01061.isConvexQuad_asymmetricTrapezoidQuad`
* `Papers.arxiv_2202_01061.erratum_side34_factor_disproof`,
  `Papers.arxiv_2202_01061.erratum_scalar_sineTermE_factor_disproof`,
  `Papers.arxiv_2202_01061.erratum_unscaled_sineTermE_factor_disproof`

## Source correspondence

* Section 3 (`main.tex`, lines 627–694): counterexamples to the
  stated `4 E_{ij}` and `E = 4(...)` formulas in lines 627, 633, 663–688, and 692.
-/

@[expose] public section

namespace Papers.arxiv_2202_01061

/-! ### 1. Concrete Convex Quadrilateral Witnesses -/

/-- The unit square `z₀ = 0, z₁ = 1, z₂ = 1 + i, z₃ = i` in `ℂ`. -/
def unitSquareQuad : Fin 4 → ℂ :=
  ![0, 1, 1 + Complex.I, Complex.I]

/-- `unitSquareQuad` satisfies `IsConvexQuad`. -/
theorem isConvexQuad_unitSquareQuad : IsConvexQuad unitSquareQuad := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [unitSquareQuad, orient2_eq_coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    norm_num

/-- Scaled unit square `z₀ = 0, z₁ = 2, z₂ = 2 + 2i, z₃ = 2i` with `scalarPart = 128`. -/
def scaledSquareQuad : Fin 4 → ℂ :=
  ![0, 2, 2 + 2 * Complex.I, 2 * Complex.I]

/-- `scaledSquareQuad` satisfies `IsConvexQuad`. -/
theorem isConvexQuad_scaledSquareQuad : IsConvexQuad scaledSquareQuad := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [scaledSquareQuad, orient2_eq_coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    norm_num

/-- Non-symmetric convex trapezoid `z₀ = 0, z₁ = 3, z₂ = 2 + i, z₃ = i` with four distinct side
lengths (`3, √2, 2, 1`) and two distinct diagonals (`√5, √10`). -/
def asymmetricTrapezoidQuad : Fin 4 → ℂ :=
  ![0, 3, 2 + Complex.I, Complex.I]

/-- `asymmetricTrapezoidQuad` satisfies `IsConvexQuad`. -/
theorem isConvexQuad_asymmetricTrapezoidQuad : IsConvexQuad asymmetricTrapezoidQuad := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [asymmetricTrapezoidQuad, orient2_eq_coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    norm_num

/-- Instantiation of the main theorem on `asymmetricTrapezoidQuad`. -/
theorem atiyahSutcliffeConjecture2_asymmetricTrapezoidQuad :
    ∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
      (2 * euclidNormR3 (planarLift asymmetricTrapezoidQuad p.1.2 -
        planarLift asymmetricTrapezoidQuad p.1.1)) ≤
      ‖atiyahDet (planarLift asymmetricTrapezoidQuad)‖ :=
  atiyahSutcliffeConjecture2_convexQuad isConvexQuad_asymmetricTrapezoidQuad

/-! ### 2. Exact Unit-Square Evaluations and Errata Disproofs -/

private theorem norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  have hsq : Complex.normSq ((1 : ℂ) + Complex.I) = 2 := by
    simp [Complex.normSq_apply]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hsq]

private theorem norm_one_sub_I : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  have hsq : Complex.normSq ((1 : ℂ) - Complex.I) = 2 := by
    simp [Complex.normSq_apply]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hsq]

private theorem edgeLen_unitSquareQuad :
    edgeLen unitSquareQuad 0 1 = 1 ∧
    edgeLen unitSquareQuad 1 2 = 1 ∧
    edgeLen unitSquareQuad 2 3 = 1 ∧
    edgeLen unitSquareQuad 0 3 = 1 ∧
    edgeLen unitSquareQuad 0 2 = Real.sqrt 2 ∧
    edgeLen unitSquareQuad 1 3 = Real.sqrt 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [edgeLen_def, unitSquareQuad]
  · simp [edgeLen_def, unitSquareQuad]
  · simp [edgeLen_def, unitSquareQuad]
  · simp [edgeLen_def, unitSquareQuad]
  · simp [edgeLen_def, unitSquareQuad, norm_one_add_I]
  · have hsub : Complex.I - (1 : ℂ) = -((1 : ℂ) - Complex.I) := by ring
    change ‖Complex.I - (1 : ℂ)‖ = Real.sqrt 2
    rw [hsub, norm_neg, norm_one_sub_I]

private theorem areas_unitSquareQuad :
    area123 unitSquareQuad = 1 / 2 ∧
    area124 unitSquareQuad = 1 / 2 ∧
    area134 unitSquareQuad = 1 / 2 ∧
    area234 unitSquareQuad = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [area123_def, area124_def, area134_def, area234_def, triArea_def, orient2_eq_coord,
      unitSquareQuad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    norm_num

theorem scalarPart_unitSquareQuad : scalarPart unitSquareQuad = 2 := by
  have ⟨h01, h12, h23, h03, h02, h13⟩ := edgeLen_unitSquareQuad
  rw [scalarPart_def, h01, h02, h03, h12, h13, h23]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc 1 * Real.sqrt 2 * 1 * 1 * Real.sqrt 2 * 1
      = Real.sqrt 2 * Real.sqrt 2 := by ring
    _ = 2 := hsq

theorem bouKhuzamE34_unitSquareQuad : bouKhuzamE34 unitSquareQuad = Real.sqrt 2 / 2 := by
  have ⟨h01, h12, h23, h03, h02, h13⟩ := edgeLen_unitSquareQuad
  have ⟨_, _, h134, h234⟩ := areas_unitSquareQuad
  rw [bouKhuzamE34_def, h134, h234, h01, h12, h13, h03, h02, h23]
  ring

theorem bouKhuzam_sum_unitSquareQuad :
    bouKhuzamE12 unitSquareQuad + bouKhuzamE23 unitSquareQuad +
      bouKhuzamE34 unitSquareQuad + bouKhuzamE14 unitSquareQuad -
      bouKhuzamE13 unitSquareQuad - bouKhuzamE24 unitSquareQuad = 2 := by
  have ⟨h01, h12, h23, h03, h02, h13⟩ := edgeLen_unitSquareQuad
  have ⟨h123, h124, h134, h234⟩ := areas_unitSquareQuad
  simp only [bouKhuzamE12_def, bouKhuzamE23_def, bouKhuzamE34_def, bouKhuzamE14_def,
    bouKhuzamE13_def, bouKhuzamE24_def, h123, h124, h134, h234, h01, h12, h23, h03, h02, h13]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ring_nf
  rw [sq, hsq]

theorem sineTermE_unitSquareQuad : sineTermE unitSquareQuad = 8 := by
  have hprod := scalarPart_mul_sineTermE isConvexQuad_unitSquareQuad
  rw [scalarPart_unitSquareQuad, bouKhuzam_sum_unitSquareQuad] at hprod
  linarith

/-- **Discrepancy Counterexample 1** (`main.tex` lines 633 & 663–688):
on the convex quadrilateral `unitSquareQuad`, `P * sineBlockSide z 0 = 4 √2 ≠ 2 √2 = 4 E₃₄`,
showing the missing factor of `2` in the edge-by-edge sine-product decomposition (the exact
identity is `P * sineBlockSide z 0 = 8 E₃₄`). -/
theorem erratum_side34_factor_disproof :
    scalarPart unitSquareQuad * sineBlockSide unitSquareQuad 0 ≠
      4 * bouKhuzamE34 unitSquareQuad := by
  rw [scalarPart_mul_sineBlockSide_zero isConvexQuad_unitSquareQuad,
    bouKhuzamE34_unitSquareQuad]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Discrepancy Counterexample 2** (`main.tex` lines 627 & 692, scaled form):
on `unitSquareQuad`, `P * E = 16 ≠ 8 = 4 * (E₁₂ + E₂₃ + E₃₄ + E₁₄ - E₁₃ - E₂₄)`. -/
theorem erratum_scalar_sineTermE_factor_disproof :
    scalarPart unitSquareQuad * sineTermE unitSquareQuad ≠
      4 * (bouKhuzamE12 unitSquareQuad + bouKhuzamE23 unitSquareQuad +
        bouKhuzamE34 unitSquareQuad + bouKhuzamE14 unitSquareQuad -
        bouKhuzamE13 unitSquareQuad - bouKhuzamE24 unitSquareQuad) := by
  rw [scalarPart_unitSquareQuad, sineTermE_unitSquareQuad, bouKhuzam_sum_unitSquareQuad]
  norm_num

/-- **Discrepancy Counterexample 3** (`main.tex` lines 627 & 692, literal statement
`E = 4(E₁₂ + E₂₃ + E₃₄ + E₁₄ - E₁₃ - E₂₄)`): on `scaledSquareQuad` (side length `2`),
`E = 8` while `4 * (E₁₂ + E₂₃ + E₃₄ + E₁₄ - E₁₃ - E₂₄) = 512` (since `P = 128`). -/
theorem erratum_unscaled_sineTermE_factor_disproof :
    sineTermE scaledSquareQuad ≠
      4 * (bouKhuzamE12 scaledSquareQuad + bouKhuzamE23 scaledSquareQuad +
        bouKhuzamE34 scaledSquareQuad + bouKhuzamE14 scaledSquareQuad -
        bouKhuzamE13 scaledSquareQuad - bouKhuzamE24 scaledSquareQuad) := by
  have h01 : edgeLen scaledSquareQuad 0 1 = 2 := by
    have h : (2 : ℂ) - 0 = ((2 : ℝ) : ℂ) := by norm_num
    change ‖(2 : ℂ) - 0‖ = 2
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h12 : edgeLen scaledSquareQuad 1 2 = 2 := by
    have h : (2 : ℂ) + 2 * Complex.I - 2 = ((2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    change ‖(2 : ℂ) + 2 * Complex.I - 2‖ = 2
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      Complex.norm_I, mul_one]
  have h23 : edgeLen scaledSquareQuad 2 3 = 2 := by
    have h : 2 * Complex.I - (2 + 2 * Complex.I) = -((2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    change ‖2 * Complex.I - (2 + 2 * Complex.I)‖ = 2
    rw [h, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h03 : edgeLen scaledSquareQuad 0 3 = 2 := by
    have h : 2 * Complex.I - 0 = ((2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    change ‖2 * Complex.I - 0‖ = 2
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      Complex.norm_I, mul_one]
  have h02 : edgeLen scaledSquareQuad 0 2 = 2 * Real.sqrt 2 := by
    have h : (2 : ℂ) + 2 * Complex.I - 0 = ((2 : ℝ) : ℂ) * ((1 : ℂ) + Complex.I) := by
      apply Complex.ext <;> simp
    change ‖(2 : ℂ) + 2 * Complex.I - 0‖ = 2 * Real.sqrt 2
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_one_add_I]
  have h13 : edgeLen scaledSquareQuad 1 3 = 2 * Real.sqrt 2 := by
    have h : 2 * Complex.I - 2 = -((2 : ℝ) : ℂ) * ((1 : ℂ) - Complex.I) := by
      apply Complex.ext <;> simp
    change ‖2 * Complex.I - 2‖ = 2 * Real.sqrt 2
    rw [h, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_one_sub_I]
  have hP : scalarPart scaledSquareQuad = 128 := by
    rw [scalarPart_def, h01, h02, h03, h12, h13, h23]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 2 * (2 * Real.sqrt 2) * 2 * 2 * (2 * Real.sqrt 2) * 2
        = 64 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 128 := by rw [hsq]; ring
  have hprod := scalarPart_mul_sineTermE isConvexQuad_scaledSquareQuad
  have hsum := bouKhuzam_degree_six_ineq isConvexQuad_scaledSquareQuad
  have hE := sineTermE_nonneg isConvexQuad_scaledSquareQuad
  intro heq
  rw [heq, hP] at hprod
  have hzero :
      bouKhuzamE12 scaledSquareQuad + bouKhuzamE23 scaledSquareQuad +
        bouKhuzamE34 scaledSquareQuad + bouKhuzamE14 scaledSquareQuad -
        bouKhuzamE13 scaledSquareQuad - bouKhuzamE24 scaledSquareQuad = 0 := by linarith
  have ha123 : area123 scaledSquareQuad = 2 := by
    simp only [area123_def, triArea_def, orient2_eq_coord, scaledSquareQuad,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have ha124 : area124 scaledSquareQuad = 2 := by
    simp only [area124_def, triArea_def, orient2_eq_coord, scaledSquareQuad,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three]
    norm_num
  have ha134 : area134 scaledSquareQuad = 2 := by
    simp only [area134_def, triArea_def, orient2_eq_coord, scaledSquareQuad,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have ha234 : area234 scaledSquareQuad = 2 := by
    simp only [area234_def, triArea_def, orient2_eq_coord, scaledSquareQuad,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  simp only [bouKhuzamE12_def, bouKhuzamE23_def, bouKhuzamE34_def, bouKhuzamE14_def,
    bouKhuzamE13_def, bouKhuzamE24_def, ha123, ha124, ha134, ha234,
    h01, h12, h23, h03, h02, h13] at hzero
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ring_nf at hzero
  rw [sq, hsq] at hzero
  linarith

end Papers.arxiv_2202_01061
