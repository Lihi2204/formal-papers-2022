module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Landysh N. Bakirova, Marina A. Shurygina,
   Vadim V. Shurygin,, "Symmetries of the Black-Scholes-Merton equation for European options",
   arXiv:2212.12476, https://arxiv.org/abs/2212.12476. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12476.Defs

import Papers.arxiv_2212_12476.ReductionCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reciprocal-Volatility Lie Algebra (`g ≠ 0`)

Formalization of the five-dimensional Lie bracket commutator table in Subsection 2.2 of
L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton
equation for European options* (`arXiv:2212.12476v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), for `f(y) = k / (y - m)` with nonzero combined
drift slope `g = 2 (α + ρ β (μ - r) / k) ≠ 0`.

## Main declarations

- Individual brackets: `lieBracket_bsmX1_bsmX2`, `lieBracket_bsmX1_bsmX3`,
  `lieBracket_bsmX1_bsmRecipNonzeroX4`, `lieBracket_bsmX1_bsmRecipNonzeroX5`,
  `lieBracket_bsmX2_bsmX3`, `lieBracket_bsmX2_bsmRecipNonzeroX4`,
  `lieBracket_bsmX2_bsmRecipNonzeroX5`, `lieBracket_bsmX3_bsmRecipNonzeroX4`,
  `lieBracket_bsmX3_bsmRecipNonzeroX5`, `lieBracket_bsmRecipNonzeroX4_bsmRecipNonzeroX5`.
- Bundled commutator table: `bsmRecipNonzero_lieBracket_table`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.2, lines 371–389):
- Commutator table for `{X₁, X₂, X₃, X₄, X₅}` in the `g ≠ 0` reciprocal-volatility regime.

## Formalization Notes

- In `[X₄, X₅]` (`main.tex:388`), the `X₂` coefficient is `g² ρ k / β + 2 g r` rather than
  `g² ρ k / β + 2 r`.
-/

public section

namespace Papers.arxiv_2212_12476

open Manifold

/-! ### Lie bracket commutator table -/

/-- `[X₁, X₂] = 0`. -/
theorem lieBracket_bsmX1_bsmX2 : bsmX1.lieBracket bsmX2 = 0 := by
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((isSmooth_bsmX2.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i <;> simp [Fin.sum_univ_three, indepPartial_def]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp) (by simp)]
    simp

/-- `[X₁, X₃] = 0`. -/
theorem lieBracket_bsmX1_bsmX3 : bsmX1.lieBracket bsmX3 = 0 := by
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp) (by simp)]
    simp
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (isSmooth_bsmX3.contDiff_eta.differentiable (by simp) (z, u))]
    simp

/-- `[X₁, X₄] = -g X₄`. -/
theorem lieBracket_bsmX1_bsmRecipNonzeroX4 (r m g : ℝ) :
    bsmX1.lieBracket (bsmRecipNonzeroX4 r m g) = (-g) • bsmRecipNonzeroX4 r m g := by
  have h4 := isSmooth_bsmRecipNonzeroX4 r m g
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((h4.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have h2 : indepPartial 2
          (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * r * q.1 0) z u =
          -g * (Real.exp (-g * z 2) * r * z 0) := indepPartial_of_hasSpatialDerivAt <| by
        refine ((((hasSpatialDerivAt_const 2 (-g) z).mul
          (hasSpatialDerivAt_coord_self 2 z)).exp.mul
          (hasSpatialDerivAt_const 2 r z)).mul
          (hasSpatialDerivAt_coord_ne 0 (by decide) z)).congr_deriv ?_
        ring
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, bsmX1_xi, bsmX1_eta,
        bsmRecipNonzeroX4_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero,
        indepPartial_const, depPartial_const, mul_zero, sub_zero,
        ScalarPdeVectorField.smul_xi, Pi.smul_apply, smul_eq_mul, h2]
    · have h2 : indepPartial 2
          (fun q : (Fin 3 → ℝ) × ℝ ↦ -(1 / 2 : ℝ) * g * Real.exp (-g * q.1 2) * (q.1 1 - m))
          z u = -g * (-(1 / 2 : ℝ) * g * Real.exp (-g * z 2) * (z 1 - m)) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine (((hasSpatialDerivAt_const 2 (-(1 / 2 : ℝ) * g) z).mul
            ((hasSpatialDerivAt_const 2 (-g) z).mul (hasSpatialDerivAt_coord_self 2 z)).exp).mul
            ((hasSpatialDerivAt_coord_ne 1 (by decide) z).sub
              (hasSpatialDerivAt_const 2 m z))).congr_deriv ?_
          ring
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, bsmX1_xi, bsmX1_eta,
        bsmRecipNonzeroX4_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero,
        indepPartial_const, depPartial_const, mul_zero, sub_zero,
        ScalarPdeVectorField.smul_xi, Pi.smul_apply, smul_eq_mul, h2]
    · have h2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2)) z u =
          -g * Real.exp (-g * z 2) := indepPartial_of_hasSpatialDerivAt <| by
        refine (((hasSpatialDerivAt_const 2 (-g) z).mul
          (hasSpatialDerivAt_coord_self 2 z)).exp).congr_deriv ?_
        ring
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, bsmX1_xi, bsmX1_eta,
        bsmRecipNonzeroX4_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero,
        indepPartial_const, depPartial_const, mul_zero, sub_zero,
        ScalarPdeVectorField.smul_xi, Pi.smul_apply, smul_eq_mul, h2]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (h4.contDiff_eta.differentiable (by simp) (z, u))]
    have h4u : HasSpatialDerivAt 2
        (fun w : Fin 3 → ℝ ↦ Real.exp (-g * w 2) * u * r)
        (-g * (Real.exp (-g * z 2) * u * r)) z := by
      refine ((((hasSpatialDerivAt_const 2 (-g) z).mul
        (hasSpatialDerivAt_coord_self 2 z)).exp.mul (hasSpatialDerivAt_const 2 u z)).mul
        (hasSpatialDerivAt_const 2 r z)).congr_deriv ?_
      ring
    simp only [Fin.sum_univ_three, Fin.isValue, bsmX1_xi, bsmX1_eta, bsmRecipNonzeroX4_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero, indepPartial_const,
      depPartial_const, mul_zero, sub_zero, ScalarPdeVectorField.smul_eta]
    rw [indepPartial_of_hasSpatialDerivAt h4u]

/-- `[X₁, X₅] = g X₅`. -/
theorem lieBracket_bsmX1_bsmRecipNonzeroX5 (r ρ m beta k g : ℝ) :
    bsmX1.lieBracket (bsmRecipNonzeroX5 r ρ m beta k g) =
      g • bsmRecipNonzeroX5 r ρ m beta k g := by
  have h5 := isSmooth_bsmRecipNonzeroX5 r ρ m beta k g
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((h5.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have h2 : indepPartial 2
          (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2) * (q.1 0 / beta) *
            (ρ * g * k + beta * r)) z u =
          g * (Real.exp (g * z 2) * (z 0 / beta) * (ρ * g * k + beta * r)) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine ((((hasSpatialDerivAt_const 2 g z).mul
            (hasSpatialDerivAt_coord_self 2 z)).exp.mul
            ((hasSpatialDerivAt_coord_ne 0 (by decide) z).div_const beta)).mul
            (hasSpatialDerivAt_const 2 (ρ * g * k + beta * r) z)).congr_deriv ?_
          ring
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, bsmX1_xi, bsmX1_eta,
        bsmRecipNonzeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero,
        indepPartial_const, depPartial_const, mul_zero, sub_zero,
        ScalarPdeVectorField.smul_xi, Pi.smul_apply, smul_eq_mul, h2]
    · have h2 : indepPartial 2
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (1 / 2 : ℝ) * g * Real.exp (g * q.1 2) * (q.1 1 - m)) z u =
          g * ((1 / 2 : ℝ) * g * Real.exp (g * z 2) * (z 1 - m)) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine (((hasSpatialDerivAt_const 2 ((1 / 2 : ℝ) * g) z).mul
            ((hasSpatialDerivAt_const 2 g z).mul (hasSpatialDerivAt_coord_self 2 z)).exp).mul
            ((hasSpatialDerivAt_coord_ne 1 (by decide) z).sub
              (hasSpatialDerivAt_const 2 m z))).congr_deriv ?_
          ring
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, bsmX1_xi, bsmX1_eta,
        bsmRecipNonzeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero,
        indepPartial_const, depPartial_const, mul_zero, sub_zero,
        ScalarPdeVectorField.smul_xi, Pi.smul_apply, smul_eq_mul, h2]
    · have h2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2)) z u =
          g * Real.exp (g * z 2) := indepPartial_of_hasSpatialDerivAt <| by
        refine (((hasSpatialDerivAt_const 2 g z).mul
          (hasSpatialDerivAt_coord_self 2 z)).exp).congr_deriv ?_
        ring
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, bsmX1_xi, bsmX1_eta,
        bsmRecipNonzeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero,
        indepPartial_const, depPartial_const, mul_zero, sub_zero,
        ScalarPdeVectorField.smul_xi, Pi.smul_apply, smul_eq_mul, h2]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (h5.contDiff_eta.differentiable (by simp) (z, u))]
    have h5u : HasSpatialDerivAt 2
        (fun w : Fin 3 → ℝ ↦ Real.exp (g * w 2) * (u / (2 * beta ^ 2)) *
          (g ^ 2 * (w 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)))
        (g * (Real.exp (g * z 2) * (u / (2 * beta ^ 2)) *
          (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)))) z := by
      refine ((((hasSpatialDerivAt_const 2 g z).mul
        (hasSpatialDerivAt_coord_self 2 z)).exp.mul
          (hasSpatialDerivAt_const 2 (u / (2 * beta ^ 2)) z)).mul
        (hasSpatialDerivAt_const_of_indep (i := 2)
          (u := fun w ↦ g ^ 2 * (w 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))
          (fun τ ↦ by simp))).congr_deriv ?_
      ring
    simp only [Fin.sum_univ_three, Fin.isValue, bsmX1_xi, bsmX1_eta, bsmRecipNonzeroX5_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero, indepPartial_const,
      depPartial_const, mul_zero, sub_zero, ScalarPdeVectorField.smul_eta]
    rw [indepPartial_of_hasSpatialDerivAt h5u]

/-- `[X₂, X₃] = 0`. -/
theorem lieBracket_bsmX2_bsmX3 : bsmX2.lieBracket bsmX3 = 0 := by
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i
      ((isSmooth_bsmX2.contDiff_xi_coord i).differentiable (by simp) (z, u)) (by simp)]
    fin_cases i <;> simp [indepPartial_def, depPartial_def]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (isSmooth_bsmX3.contDiff_eta.differentiable (by simp) (z, u))]
    simp

/-- `[X₂, X₄] = 0`. -/
theorem lieBracket_bsmX2_bsmRecipNonzeroX4 (r m g : ℝ) :
    bsmX2.lieBracket (bsmRecipNonzeroX4 r m g) = 0 := by
  have h2 := isSmooth_bsmX2
  have h4 := isSmooth_bsmRecipNonzeroX4 r m g
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i
      ((h2.contDiff_xi_coord i).differentiable (by simp) (z, u))
      ((h4.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have h0 : indepPartial 0
          (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * r * q.1 0) z u =
          Real.exp (-g * z 2) * r := indepPartial_of_hasSpatialDerivAt <| by
        refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun w ↦ Real.exp (-g * w 2))
            (fun τ ↦ by simp)).mul
          (hasSpatialDerivAt_const 0 r z)).mul (hasSpatialDerivAt_coord_self 0 z)).congr_deriv ?_
        ring
      have hx0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 1 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_self 0 z)
      have hx1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_ne 0 (by decide) z)
      have hx2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_ne 0 (by decide) z)
      have hxu : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        depPartial_fst (fun w ↦ w 0) z u
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, bsmX2_xi, bsmX2_eta,
        bsmRecipNonzeroX4_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, h0, hx0, hx1, hx2, hxu,
        ScalarPdeVectorField.zero_xi, Pi.zero_apply]
      ring
    · have h0 : indepPartial 0
          (fun q : (Fin 3 → ℝ) × ℝ ↦ -(1 / 2 : ℝ) * g * Real.exp (-g * q.1 2) * (q.1 1 - m))
          z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, bsmX2_xi, bsmX2_eta,
        bsmRecipNonzeroX4_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, indepPartial_const,
        depPartial_const, mul_zero, sub_zero, h0, ScalarPdeVectorField.zero_xi, Pi.zero_apply]
    · have h0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, bsmX2_xi, bsmX2_eta,
        bsmRecipNonzeroX4_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, indepPartial_const,
        depPartial_const, mul_zero, sub_zero, h0, ScalarPdeVectorField.zero_xi, Pi.zero_apply]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (h4.contDiff_eta.differentiable (by simp) (z, u))]
    have hd : HasSpatialDerivAt 0 (fun w : Fin 3 → ℝ ↦ Real.exp (-g * w 2) * u * r) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    simp only [Fin.sum_univ_three, Fin.isValue, bsmX2_xi, bsmX2_eta, bsmRecipNonzeroX4_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, add_zero, indepPartial_const, depPartial_const, mul_zero,
      sub_zero, ScalarPdeVectorField.zero_eta]
    rw [indepPartial_of_hasSpatialDerivAt hd, mul_zero]

/-- `[X₂, X₅] = 0`. -/
theorem lieBracket_bsmX2_bsmRecipNonzeroX5 (r ρ m beta k g : ℝ) :
    bsmX2.lieBracket (bsmRecipNonzeroX5 r ρ m beta k g) = 0 := by
  have h2 := isSmooth_bsmX2
  have h5 := isSmooth_bsmRecipNonzeroX5 r ρ m beta k g
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i
      ((h2.contDiff_xi_coord i).differentiable (by simp) (z, u))
      ((h5.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have h0 : indepPartial 0
          (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2) * (q.1 0 / beta) *
            (ρ * g * k + beta * r)) z u =
          Real.exp (g * z 2) * (1 / beta) * (ρ * g * k + beta * r) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun w ↦ Real.exp (g * w 2))
              (fun τ ↦ by simp)).mul
            ((hasSpatialDerivAt_coord_self 0 z).div_const beta)).mul
            (hasSpatialDerivAt_const 0 (ρ * g * k + beta * r) z)).congr_deriv ?_
          ring
      have hx0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 1 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_self 0 z)
      have hx1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_ne 0 (by decide) z)
      have hx2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_ne 0 (by decide) z)
      have hxu : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        depPartial_fst (fun w ↦ w 0) z u
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, bsmX2_xi, bsmX2_eta,
        bsmRecipNonzeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, h0, hx0, hx1, hx2, hxu,
        ScalarPdeVectorField.zero_xi, Pi.zero_apply]
      ring
    · have h0 : indepPartial 0
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (1 / 2 : ℝ) * g * Real.exp (g * q.1 2) * (q.1 1 - m))
          z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, bsmX2_xi, bsmX2_eta,
        bsmRecipNonzeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, indepPartial_const,
        depPartial_const, mul_zero, sub_zero, h0, ScalarPdeVectorField.zero_xi, Pi.zero_apply]
    · have h0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, bsmX2_xi, bsmX2_eta,
        bsmRecipNonzeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, indepPartial_const,
        depPartial_const, mul_zero, sub_zero, h0, ScalarPdeVectorField.zero_xi, Pi.zero_apply]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (h5.contDiff_eta.differentiable (by simp) (z, u))]
    have hd : HasSpatialDerivAt 0
        (fun w : Fin 3 → ℝ ↦ Real.exp (g * w 2) * (u / (2 * beta ^ 2)) *
          (g ^ 2 * (w 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))) 0 z :=
      hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
    simp only [Fin.sum_univ_three, Fin.isValue, bsmX2_xi, bsmX2_eta, bsmRecipNonzeroX5_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, add_zero, indepPartial_const, depPartial_const, mul_zero,
      sub_zero, ScalarPdeVectorField.zero_eta]
    rw [indepPartial_of_hasSpatialDerivAt hd, mul_zero]

/-- `[X₃, X₄] = 0`. -/
theorem lieBracket_bsmX3_bsmRecipNonzeroX4 (r m g : ℝ) :
    bsmX3.lieBracket (bsmRecipNonzeroX4 r m g) = 0 := by
  have h3 := isSmooth_bsmX3
  have h4 := isSmooth_bsmRecipNonzeroX4 r m g
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((h4.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i <;> simp [indepPartial_def, depPartial_def]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum
      (h3.contDiff_eta.differentiable (by simp) (z, u))
      (h4.contDiff_eta.differentiable (by simp) (z, u))]
    have hd : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * q.2 * r) z u =
        Real.exp (-g * z 2) * r :=
      depPartial_of_hasDerivAt
        (((((hasDerivAt_id' (0 : ℝ)).const_add u).const_mul (Real.exp (-g * z 2))).mul
          (hasDerivAt_const (0 : ℝ) r)).congr_deriv (by ring))
    simp only [Fin.sum_univ_three, Fin.isValue, bsmX3_xi, bsmX3_eta, bsmRecipNonzeroX4_eta,
      Pi.zero_apply, zero_mul, add_zero, depPartial_snd_id, mul_one, indepPartial_snd_id,
      ScalarPdeVectorField.zero_eta, hd]
    ring

/-- `[X₃, X₅] = 0`. -/
theorem lieBracket_bsmX3_bsmRecipNonzeroX5 (r ρ m beta k g : ℝ) :
    bsmX3.lieBracket (bsmRecipNonzeroX5 r ρ m beta k g) = 0 := by
  have h3 := isSmooth_bsmX3
  have h5 := isSmooth_bsmRecipNonzeroX5 r ρ m beta k g
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((h5.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i <;> simp [indepPartial_def, depPartial_def]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum
      (h3.contDiff_eta.differentiable (by simp) (z, u))
      (h5.contDiff_eta.differentiable (by simp) (z, u))]
    have hd_fun : HasDerivAt
        (fun τ : ℝ ↦ Real.exp (g * z 2) * ((u + τ) / (2 * beta ^ 2)) *
          (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)))
        (Real.exp (g * z 2) * (1 / (2 * beta ^ 2)) *
          (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add u).div_const (2 * beta ^ 2)).const_mul
        (Real.exp (g * z 2))).mul_const
        (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)) |>.congr_deriv (by ring)
    have hd : depPartial
        (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2) * (q.2 / (2 * beta ^ 2)) *
          (g ^ 2 * (q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))) z u =
        Real.exp (g * z 2) * (1 / (2 * beta ^ 2)) *
          (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)) :=
      depPartial_of_hasDerivAt hd_fun
    simp only [Fin.sum_univ_three, Fin.isValue, bsmX3_xi, bsmX3_eta, bsmRecipNonzeroX5_eta,
      Pi.zero_apply, zero_mul, add_zero, depPartial_snd_id, mul_one, indepPartial_snd_id,
      ScalarPdeVectorField.zero_eta, hd]
    ring

/-- `[X₄, X₅] = 2 g X₁ + (g² ρ k / β + 2 g r) X₂ - (1/2) g (g - 4 r) X₃`. -/
theorem lieBracket_bsmRecipNonzeroX4_bsmRecipNonzeroX5 (r ρ m beta k g : ℝ)
    (hbeta : beta ≠ 0) :
    (bsmRecipNonzeroX4 r m g).lieBracket (bsmRecipNonzeroX5 r ρ m beta k g) =
      (2 * g) • bsmX1 + (g ^ 2 * ρ * k / beta + 2 * g * r) • bsmX2 +
        (-(1 / 2 : ℝ) * g * (g - 4 * r)) • bsmX3 := by
  have h4 := isSmooth_bsmRecipNonzeroX4 r m g
  have h5 := isSmooth_bsmRecipNonzeroX5 r ρ m beta k g
  ext z u i
  · have hexp' : Real.exp (-g * z 2) * Real.exp (g * z 2) = 1 := by
      rw [← Real.exp_add, show -g * z 2 + g * z 2 = 0 by ring, Real.exp_zero]
    rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i
      ((h4.contDiff_xi_coord i).differentiable (by simp) (z, u))
      ((h5.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have d4_0 : indepPartial 0
          (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * r * q.1 0) z u =
          Real.exp (-g * z 2) * r := indepPartial_of_hasSpatialDerivAt <| by
        refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun w ↦ Real.exp (-g * w 2))
            (fun τ ↦ by simp)).mul
          (hasSpatialDerivAt_const 0 r z)).mul (hasSpatialDerivAt_coord_self 0 z)).congr_deriv ?_
        ring
      have d4_1 : indepPartial 1
          (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * r * q.1 0) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      have d4_2 : indepPartial 2
          (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * r * q.1 0) z u =
          -g * Real.exp (-g * z 2) * r * z 0 := indepPartial_of_hasSpatialDerivAt <| by
        refine ((((hasSpatialDerivAt_const 2 (-g) z).mul
          (hasSpatialDerivAt_coord_self 2 z)).exp.mul
          (hasSpatialDerivAt_const 2 r z)).mul
          (hasSpatialDerivAt_coord_ne 0 (by decide) z)).congr_deriv ?_
        ring
      have d4_u : depPartial
          (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * r * q.1 0) z u = 0 :=
        depPartial_fst (fun w ↦ Real.exp (-g * w 2) * r * w 0) z u
      have d5_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦
          Real.exp (g * q.1 2) * (q.1 0 / beta) * (ρ * g * k + beta * r)) z u =
          Real.exp (g * z 2) * (1 / beta) * (ρ * g * k + beta * r) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine (((hasSpatialDerivAt_const_of_indep (i := 0) (u := fun w ↦ Real.exp (g * w 2))
              (fun τ ↦ by simp)).mul
            ((hasSpatialDerivAt_coord_self 0 z).div_const beta)).mul
            (hasSpatialDerivAt_const 0 (ρ * g * k + beta * r) z)).congr_deriv ?_
          ring
      have d5_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦
          Real.exp (g * q.1 2) * (q.1 0 / beta) * (ρ * g * k + beta * r)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      have d5_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦
          Real.exp (g * q.1 2) * (q.1 0 / beta) * (ρ * g * k + beta * r)) z u =
          g * Real.exp (g * z 2) * (z 0 / beta) * (ρ * g * k + beta * r) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine ((((hasSpatialDerivAt_const 2 g z).mul (hasSpatialDerivAt_coord_self 2 z)).exp.mul
            ((hasSpatialDerivAt_coord_ne 0 (by decide) z).div_const beta)).mul
            (hasSpatialDerivAt_const 2 (ρ * g * k + beta * r) z)).congr_deriv ?_
          ring
      have d5_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦
          Real.exp (g * q.1 2) * (q.1 0 / beta) * (ρ * g * k + beta * r)) z u = 0 :=
        depPartial_fst (fun w ↦ Real.exp (g * w 2) * (w 0 / beta) * (ρ * g * k + beta * r)) z u
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, bsmRecipNonzeroX4_xi,
        bsmRecipNonzeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, d4_0, d4_1, d4_2, d4_u,
        d5_0, d5_1, d5_2, d5_u, ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsmX1_xi, bsmX2_xi, bsmX3_xi, Pi.zero_apply]
      have hexp1 : Real.exp (-g * z 2) = (Real.exp (g * z 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp1]
      field_simp [hbeta, Real.exp_ne_zero (g * z 2)]
      ring
    · have d4_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦
          -(1 / 2 : ℝ) * g * Real.exp (-g * q.1 2) * (q.1 1 - m)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      have d4_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦
          -(1 / 2 : ℝ) * g * Real.exp (-g * q.1 2) * (q.1 1 - m)) z u =
          -(1 / 2 : ℝ) * g * Real.exp (-g * z 2) := indepPartial_of_hasSpatialDerivAt <| by
        refine ((hasSpatialDerivAt_const_of_indep (i := 1)
            (u := fun w ↦ -(1 / 2 : ℝ) * g * Real.exp (-g * w 2)) (fun τ ↦ by simp)).mul
          ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z))).congr_deriv ?_
        ring
      have d4_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦
          -(1 / 2 : ℝ) * g * Real.exp (-g * q.1 2) * (q.1 1 - m)) z u =
          (1 / 2 : ℝ) * g ^ 2 * Real.exp (-g * z 2) * (z 1 - m) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine (((hasSpatialDerivAt_const 2 (-(1 / 2 : ℝ) * g) z).mul
            ((hasSpatialDerivAt_const 2 (-g) z).mul (hasSpatialDerivAt_coord_self 2 z)).exp).mul
            ((hasSpatialDerivAt_coord_ne 1 (by decide) z).sub
              (hasSpatialDerivAt_const 2 m z))).congr_deriv ?_
          ring
      have d4_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦
          -(1 / 2 : ℝ) * g * Real.exp (-g * q.1 2) * (q.1 1 - m)) z u = 0 :=
        depPartial_fst (fun w ↦ -(1 / 2 : ℝ) * g * Real.exp (-g * w 2) * (w 1 - m)) z u
      have d5_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦
          (1 / 2 : ℝ) * g * Real.exp (g * q.1 2) * (q.1 1 - m)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      have d5_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦
          (1 / 2 : ℝ) * g * Real.exp (g * q.1 2) * (q.1 1 - m)) z u =
          (1 / 2 : ℝ) * g * Real.exp (g * z 2) := indepPartial_of_hasSpatialDerivAt <| by
        refine ((hasSpatialDerivAt_const_of_indep (i := 1)
            (u := fun w ↦ (1 / 2 : ℝ) * g * Real.exp (g * w 2)) (fun τ ↦ by simp)).mul
          ((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z))).congr_deriv ?_
        ring
      have d5_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦
          (1 / 2 : ℝ) * g * Real.exp (g * q.1 2) * (q.1 1 - m)) z u =
          (1 / 2 : ℝ) * g ^ 2 * Real.exp (g * z 2) * (z 1 - m) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine (((hasSpatialDerivAt_const 2 ((1 / 2 : ℝ) * g) z).mul
            ((hasSpatialDerivAt_const 2 g z).mul (hasSpatialDerivAt_coord_self 2 z)).exp).mul
            ((hasSpatialDerivAt_coord_ne 1 (by decide) z).sub
              (hasSpatialDerivAt_const 2 m z))).congr_deriv ?_
          ring
      have d5_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦
          (1 / 2 : ℝ) * g * Real.exp (g * q.1 2) * (q.1 1 - m)) z u = 0 :=
        depPartial_fst (fun w ↦ (1 / 2 : ℝ) * g * Real.exp (g * w 2) * (w 1 - m)) z u
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, bsmRecipNonzeroX4_xi,
        bsmRecipNonzeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, d4_0, d4_1, d4_2, d4_u,
        d5_0, d5_1, d5_2, d5_u, ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsmX1_xi, bsmX2_xi, bsmX3_xi, Pi.zero_apply]
      ring
    · have d4_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      have d4_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      have d4_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2)) z u =
          -g * Real.exp (-g * z 2) := indepPartial_of_hasSpatialDerivAt <| by
        refine (((hasSpatialDerivAt_const 2 (-g) z).mul
          (hasSpatialDerivAt_coord_self 2 z)).exp).congr_deriv ?_
        ring
      have d4_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2)) z u = 0 :=
        depPartial_fst (fun w ↦ Real.exp (-g * w 2)) z u
      have d5_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      have d5_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
      have d5_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2)) z u =
          g * Real.exp (g * z 2) := indepPartial_of_hasSpatialDerivAt <| by
        refine (((hasSpatialDerivAt_const 2 g z).mul
          (hasSpatialDerivAt_coord_self 2 z)).exp).congr_deriv ?_
        ring
      have d5_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2)) z u = 0 :=
        depPartial_fst (fun w ↦ Real.exp (g * w 2)) z u
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, bsmRecipNonzeroX4_xi,
        bsmRecipNonzeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, d4_0, d4_1, d4_2, d4_u,
        d5_0, d5_1, d5_2, d5_u, ScalarPdeVectorField.add_xi, ScalarPdeVectorField.smul_xi,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsmX1_xi, bsmX2_xi, bsmX3_xi, Pi.zero_apply]
      linear_combination 2 * g * hexp'
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum
      (h4.contDiff_eta.differentiable (by simp) (z, u))
      (h5.contDiff_eta.differentiable (by simp) (z, u))]
    have d4_0 : indepPartial 0
        (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * q.2 * r) z u = 0 :=
      indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
    have d4_1 : indepPartial 1
        (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * q.2 * r) z u = 0 :=
      indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
    have d4_2 : indepPartial 2
        (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * q.2 * r) z u =
        -g * Real.exp (-g * z 2) * u * r := indepPartial_of_hasSpatialDerivAt <| by
      refine ((((hasSpatialDerivAt_const 2 (-g) z).mul
        (hasSpatialDerivAt_coord_self 2 z)).exp.mul (hasSpatialDerivAt_const 2 u z)).mul
        (hasSpatialDerivAt_const 2 r z)).congr_deriv ?_
      ring
    have d4_u : depPartial
        (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (-g * q.1 2) * q.2 * r) z u =
        Real.exp (-g * z 2) * r :=
      depPartial_of_hasDerivAt
        (((((hasDerivAt_id' (0 : ℝ)).const_add u).const_mul (Real.exp (-g * z 2))).mul
          (hasDerivAt_const (0 : ℝ) r)).congr_deriv (by ring))
    have d5_0 : indepPartial 0
        (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2) * (q.2 / (2 * beta ^ 2)) *
          (g ^ 2 * (q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))) z u = 0 :=
      indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
    have d5_1 : indepPartial 1
        (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2) * (q.2 / (2 * beta ^ 2)) *
          (g ^ 2 * (q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))) z u =
        Real.exp (g * z 2) * (u / (2 * beta ^ 2)) * (2 * g ^ 2 * (z 1 - m)) :=
      indepPartial_of_hasSpatialDerivAt <| by
        refine ((hasSpatialDerivAt_const_of_indep (i := 1)
            (u := fun w ↦ Real.exp (g * w 2) * (u / (2 * beta ^ 2))) (fun τ ↦ by simp)).mul
          (((hasSpatialDerivAt_const 1 (g ^ 2) z).mul
            (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).pow 2)).add
            (hasSpatialDerivAt_const 1 (beta ^ 2 * (2 * r - g)) z))).congr_deriv ?_
        ring
    have d5_2 : indepPartial 2
        (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2) * (q.2 / (2 * beta ^ 2)) *
          (g ^ 2 * (q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))) z u =
        g * Real.exp (g * z 2) * (u / (2 * beta ^ 2)) *
          (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)) :=
      indepPartial_of_hasSpatialDerivAt <| by
        refine ((((hasSpatialDerivAt_const 2 g z).mul
          (hasSpatialDerivAt_coord_self 2 z)).exp.mul
            (hasSpatialDerivAt_const 2 (u / (2 * beta ^ 2)) z)).mul
          (hasSpatialDerivAt_const_of_indep (i := 2)
            (u := fun w ↦ g ^ 2 * (w 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))
            (fun τ ↦ by simp))).congr_deriv ?_
        ring
    have d5_u_fun : HasDerivAt
        (fun τ : ℝ ↦ Real.exp (g * z 2) * ((u + τ) / (2 * beta ^ 2)) *
          (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)))
        (Real.exp (g * z 2) * (1 / (2 * beta ^ 2)) *
          (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add u).div_const (2 * beta ^ 2)).const_mul
        (Real.exp (g * z 2))).mul_const
        (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)) |>.congr_deriv (by ring)
    have d5_u : depPartial
        (fun q : (Fin 3 → ℝ) × ℝ ↦ Real.exp (g * q.1 2) * (q.2 / (2 * beta ^ 2)) *
          (g ^ 2 * (q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))) z u =
        Real.exp (g * z 2) * (1 / (2 * beta ^ 2)) *
          (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)) :=
      depPartial_of_hasDerivAt d5_u_fun
    simp only [Fin.sum_univ_three, Fin.isValue, bsmRecipNonzeroX4_eta, bsmRecipNonzeroX5_eta]
    rw [d4_0, d4_1, d4_2, d4_u, d5_0, d5_1, d5_2, d5_u]
    simp only [bsmRecipNonzeroX4_xi, bsmRecipNonzeroX5_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta, bsmX1_eta, bsmX2_eta,
      bsmX3_eta]
    have hexp : Real.exp (-g * z 2) = (Real.exp (g * z 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp]
    field_simp [hbeta, Real.exp_ne_zero (g * z 2)]
    ring

/-- Combined commutator table for the 5-dimensional reciprocal-volatility (`g ≠ 0`)
Lie algebra spanned by `{X₁, X₂, X₃, X₄, X₅}`. -/
theorem bsmRecipNonzero_lieBracket_table (r ρ m beta k g : ℝ) (hbeta : beta ≠ 0) :
    bsmX1.lieBracket bsmX2 = 0 ∧
      bsmX1.lieBracket bsmX3 = 0 ∧
      bsmX1.lieBracket (bsmRecipNonzeroX4 r m g) = (-g) • bsmRecipNonzeroX4 r m g ∧
      bsmX1.lieBracket (bsmRecipNonzeroX5 r ρ m beta k g) =
        g • bsmRecipNonzeroX5 r ρ m beta k g ∧
      bsmX2.lieBracket bsmX3 = 0 ∧
      bsmX2.lieBracket (bsmRecipNonzeroX4 r m g) = 0 ∧
      bsmX2.lieBracket (bsmRecipNonzeroX5 r ρ m beta k g) = 0 ∧
      bsmX3.lieBracket (bsmRecipNonzeroX4 r m g) = 0 ∧
      bsmX3.lieBracket (bsmRecipNonzeroX5 r ρ m beta k g) = 0 ∧
      (bsmRecipNonzeroX4 r m g).lieBracket (bsmRecipNonzeroX5 r ρ m beta k g) =
        (2 * g) • bsmX1 + (g ^ 2 * ρ * k / beta + 2 * g * r) • bsmX2 +
          (-(1 / 2 : ℝ) * g * (g - 4 * r)) • bsmX3 :=
  ⟨lieBracket_bsmX1_bsmX2, lieBracket_bsmX1_bsmX3,
   lieBracket_bsmX1_bsmRecipNonzeroX4 r m g, lieBracket_bsmX1_bsmRecipNonzeroX5 r ρ m beta k g,
   lieBracket_bsmX2_bsmX3, lieBracket_bsmX2_bsmRecipNonzeroX4 r m g,
   lieBracket_bsmX2_bsmRecipNonzeroX5 r ρ m beta k g,
   lieBracket_bsmX3_bsmRecipNonzeroX4 r m g, lieBracket_bsmX3_bsmRecipNonzeroX5 r ρ m beta k g,
   lieBracket_bsmRecipNonzeroX4_bsmRecipNonzeroX5 r ρ m beta k g hbeta⟩

end Papers.arxiv_2212_12476
