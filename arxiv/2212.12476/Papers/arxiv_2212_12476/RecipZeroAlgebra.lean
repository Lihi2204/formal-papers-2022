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
# Reciprocal-Volatility Lie Algebra (`g = 0`)

Formalization of the Lie bracket commutator table in Subsection 2.3 of L.N. Bakirova,
M.A. Shurygina, and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for
European options* (`arXiv:2212.12476v1`), for the reciprocal volatility profile `f(y) = k / (y - m)`
with zero combined drift slope `g = 2 (α + ρ β (μ - r) / k) = 0`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Pairwise Lie brackets: `lieBracket_bsmX1_bsmX2_zero`, `lieBracket_bsmX1_bsmX3_zero`,
  `lieBracket_bsmX2_bsmX3_zero`, `lieBracket_bsmX1_bsmRecipZeroX4`,
  `lieBracket_bsmX1_bsmRecipZeroX5`, `lieBracket_bsmX2_bsmRecipZeroX4`,
  `lieBracket_bsmX2_bsmRecipZeroX5`, `lieBracket_bsmX3_bsmRecipZeroX4`,
  `lieBracket_bsmX3_bsmRecipZeroX5`, `lieBracket_bsmRecipZeroX4_bsmRecipZeroX5`.
- Bundled commutator table: `bsmRecipZero_lieBracket_table`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.3, lines `530-548`):
- Lie bracket table (`main.tex:534-548`).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology

namespace Papers.arxiv_2212_12476

open Manifold

/-! ### Lie bracket commutator table (`main.tex:534-548`) -/

/-- `[X₁, X₂] = 0`. -/
theorem lieBracket_bsmX1_bsmX2_zero : bsmX1.lieBracket bsmX2 = 0 := by
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((isSmooth_bsmX2.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i <;> simp [Fin.sum_univ_three, indepPartial_def]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp) (by simp)]
    simp

/-- `[X₁, X₃] = 0`. -/
theorem lieBracket_bsmX1_bsmX3_zero : bsmX1.lieBracket bsmX3 = 0 := by
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp) (by simp)]
    simp
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (isSmooth_bsmX3.contDiff_eta.differentiable (by simp) (z, u))]
    simp

/-- `[X₂, X₃] = 0`. -/
theorem lieBracket_bsmX2_bsmX3_zero : bsmX2.lieBracket bsmX3 = 0 := by
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i
      ((isSmooth_bsmX2.contDiff_xi_coord i).differentiable (by simp) (z, u)) (by simp)]
    fin_cases i <;> simp [indepPartial_def, depPartial_def]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (isSmooth_bsmX3.contDiff_eta.differentiable (by simp) (z, u))]
    simp

/-- `[X₁, X₄] = X₁ + r X₂ + r X₃`. -/
theorem lieBracket_bsmX1_bsmRecipZeroX4 (r ρ m beta k : ℝ) (hbeta : beta ≠ 0) :
    bsmX1.lieBracket (bsmRecipZeroX4 r ρ m beta k) = bsmX1 + r • bsmX2 + r • bsmX3 := by
  have h4 := isSmooth_bsmRecipZeroX4 r ρ m beta k
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((h4.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have hd : HasSpatialDerivAt 2
          (fun w : Fin 3 → ℝ ↦ (1 / (2 * beta)) * (ρ * k + 2 * beta * r * w 2) * w 0)
          (r * z 0) z := by
        refine (((hasSpatialDerivAt_const 2 (1 / (2 * beta)) z).mul
          ((hasSpatialDerivAt_const 2 (ρ * k) z).add
            ((hasSpatialDerivAt_const 2 (2 * beta * r) z).mul
              (hasSpatialDerivAt_coord_self 2 z)))).mul
          (hasSpatialDerivAt_coord_ne 0 (by decide) z)).congr_deriv ?_
        field_simp [hbeta]; ring
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX1_xi, bsmX1_eta, bsmRecipZeroX4_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        one_mul, zero_add, add_zero, mul_zero, sub_zero, ScalarPdeVectorField.add_xi,
        ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsmX2_xi,
        bsmX3_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd]
    · have hd : HasSpatialDerivAt 2 (fun w : Fin 3 → ℝ ↦ (w 1 - m) / 2) 0 z :=
        hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp)
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX1_xi, bsmX1_eta, bsmRecipZeroX4_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        one_mul, zero_add, add_zero, mul_zero, sub_zero, ScalarPdeVectorField.add_xi,
        ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsmX2_xi,
        bsmX3_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd]
    · have hd : HasSpatialDerivAt 2 (fun w : Fin 3 → ℝ ↦ w 2) 1 z :=
        hasSpatialDerivAt_coord_self 2 z
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX1_xi, bsmX1_eta, bsmRecipZeroX4_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        one_mul, zero_add, add_zero, mul_zero, sub_zero, ScalarPdeVectorField.add_xi,
        ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsmX2_xi,
        bsmX3_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (h4.contDiff_eta.differentiable (by simp) (z, u))]
    have h4u : HasSpatialDerivAt 2 (fun w : Fin 3 → ℝ ↦ r * w 2 * u) (r * u) z := by
      refine (((hasSpatialDerivAt_const 2 r z).mul (hasSpatialDerivAt_coord_self 2 z)).mul
        (hasSpatialDerivAt_const 2 u z)).congr_deriv (by ring)
    simp only [Fin.sum_univ_three, Fin.isValue, indepPartial_const, depPartial_const, bsmX1_xi,
      bsmX1_eta, bsmRecipZeroX4_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add,
      add_zero, mul_zero, sub_zero, ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta,
      bsmX2_eta, bsmX3_eta]
    rw [indepPartial_of_hasSpatialDerivAt h4u]

/-- `[X₁, X₅] = -(1/2) X₃ + 2 X₄`. -/
theorem lieBracket_bsmX1_bsmRecipZeroX5 (r ρ m beta k : ℝ) (hbeta : beta ≠ 0) :
    bsmX1.lieBracket (bsmRecipZeroX5 r ρ m beta k) =
      (-(1 / 2 : ℝ)) • bsmX3 + (2 : ℝ) • bsmRecipZeroX4 r ρ m beta k := by
  have h5 := isSmooth_bsmRecipZeroX5 r ρ m beta k
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((h5.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have hd : HasSpatialDerivAt 2
          (fun w : Fin 3 → ℝ ↦ (w 0 * w 2 / beta) * (ρ * k + beta * r * w 2))
          ((z 0 / beta) * (ρ * k + 2 * beta * r * z 2)) z := by
        refine (((((hasSpatialDerivAt_coord_ne 0 (by decide) z).mul
          (hasSpatialDerivAt_coord_self 2 z)).div_const beta)).mul
          ((hasSpatialDerivAt_const 2 (ρ * k) z).add
            ((hasSpatialDerivAt_const 2 (beta * r) z).mul
              (hasSpatialDerivAt_coord_self 2 z)))).congr_deriv (by ring)
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX1_xi, bsmX1_eta, bsmRecipZeroX5_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        one_mul, zero_add, add_zero, mul_zero, sub_zero, ScalarPdeVectorField.add_xi,
        ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsmX3_xi,
        bsmRecipZeroX4_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd]
      field_simp [hbeta]
    · have hd : HasSpatialDerivAt 2 (fun w : Fin 3 → ℝ ↦ w 2 * (w 1 - m)) (z 1 - m) z := by
        refine ((hasSpatialDerivAt_coord_self 2 z).mul
          ((hasSpatialDerivAt_coord_ne 1 (by decide) z).sub
            (hasSpatialDerivAt_const 2 m z))).congr_deriv (by ring)
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX1_xi, bsmX1_eta, bsmRecipZeroX5_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        one_mul, zero_add, add_zero, mul_zero, sub_zero, ScalarPdeVectorField.add_xi,
        ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsmX3_xi,
        bsmRecipZeroX4_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd]
      ring
    · have hd : HasSpatialDerivAt 2 (fun w : Fin 3 → ℝ ↦ (w 2) ^ 2) (2 * z 2) z := by
        refine ((hasSpatialDerivAt_coord_self 2 z).pow 2).congr_deriv (by simp)
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX1_xi, bsmX1_eta, bsmRecipZeroX5_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        one_mul, zero_add, add_zero, mul_zero, sub_zero, ScalarPdeVectorField.add_xi,
        ScalarPdeVectorField.smul_xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsmX3_xi,
        bsmRecipZeroX4_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (h5.contDiff_eta.differentiable (by simp) (z, u))]
    have h5u : HasSpatialDerivAt 2
        (fun w : Fin 3 → ℝ ↦ (u / (2 * beta ^ 2)) *
          ((w 1 - m) ^ 2 + beta ^ 2 * (2 * r * (w 2) ^ 2 - w 2)))
        ((u / (2 * beta ^ 2)) * (beta ^ 2 * (4 * r * z 2 - 1))) z := by
      refine ((hasSpatialDerivAt_const 2 (u / (2 * beta ^ 2)) z).mul
        ((hasSpatialDerivAt_const_of_indep (i := 2) (u := fun w ↦ (w 1 - m) ^ 2)
            (fun τ ↦ by simp)).add
          ((hasSpatialDerivAt_const 2 (beta ^ 2) z).mul
            (((hasSpatialDerivAt_const 2 (2 * r) z).mul
              ((hasSpatialDerivAt_coord_self 2 z).pow 2)).sub
              (hasSpatialDerivAt_coord_self 2 z))))).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    simp only [Fin.sum_univ_three, Fin.isValue, indepPartial_const, depPartial_const, bsmX1_xi,
      bsmX1_eta, bsmRecipZeroX5_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add,
      add_zero, mul_zero, sub_zero, ScalarPdeVectorField.add_eta, ScalarPdeVectorField.smul_eta,
      bsmX3_eta, bsmRecipZeroX4_eta]
    rw [indepPartial_of_hasSpatialDerivAt h5u]
    field_simp [hbeta]; ring

/-- `[X₂, X₄] = 0`. -/
theorem lieBracket_bsmX2_bsmRecipZeroX4 (r ρ m beta k : ℝ) :
    bsmX2.lieBracket (bsmRecipZeroX4 r ρ m beta k) = 0 := by
  have h2 := isSmooth_bsmX2
  have h4 := isSmooth_bsmRecipZeroX4 r ρ m beta k
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i
      ((h2.contDiff_xi_coord i).differentiable (by simp) (z, u))
      ((h4.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have hd : HasSpatialDerivAt 0
          (fun w : Fin 3 → ℝ ↦ (1 / (2 * beta)) * (ρ * k + 2 * beta * r * w 2) * w 0)
          ((1 / (2 * beta)) * (ρ * k + 2 * beta * r * z 2)) z := by
        refine ((hasSpatialDerivAt_const_of_indep (i := 0)
            (u := fun w ↦ (1 / (2 * beta)) * (ρ * k + 2 * beta * r * w 2))
            (fun τ ↦ by simp)).mul
          (hasSpatialDerivAt_coord_self 0 z)).congr_deriv (by ring)
      have h00 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 1 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_self 0 z)
      have h01 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_ne 0 (by decide) z)
      have h02 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_ne 0 (by decide) z)
      have h0u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        depPartial_fst (fun w ↦ w 0) z u
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, bsmX2_xi, bsmX2_eta,
        bsmRecipZeroX4_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, mul_zero,
        ScalarPdeVectorField.zero_xi, Pi.zero_apply, h00, h01, h02, h0u]
      rw [indepPartial_of_hasSpatialDerivAt hd]
      ring
    · have hd : HasSpatialDerivAt 0 (fun w : Fin 3 → ℝ ↦ (w 1 - m) / 2) 0 z :=
        hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp)
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX2_xi, bsmX2_eta, bsmRecipZeroX4_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        add_zero, mul_zero, sub_zero, ScalarPdeVectorField.zero_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd, mul_zero]
    · have hd : HasSpatialDerivAt 0 (fun w : Fin 3 → ℝ ↦ w 2) 0 z :=
        hasSpatialDerivAt_coord_ne 2 (by decide) z
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX2_xi, bsmX2_eta, bsmRecipZeroX4_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        add_zero, mul_zero, sub_zero, ScalarPdeVectorField.zero_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd, mul_zero]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (h4.contDiff_eta.differentiable (by simp) (z, u))]
    have h40 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ r * q.1 2 * q.2) z u = 0 :=
      indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
    simp only [Fin.sum_univ_three, Fin.isValue, bsmX2_xi, bsmX2_eta, bsmRecipZeroX4_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, add_zero, h40, mul_zero, ScalarPdeVectorField.zero_eta,
      indepPartial_const, depPartial_const, sub_zero]

/-- `[X₂, X₅] = 0`. -/
theorem lieBracket_bsmX2_bsmRecipZeroX5 (r ρ m beta k : ℝ) :
    bsmX2.lieBracket (bsmRecipZeroX5 r ρ m beta k) = 0 := by
  have h2 := isSmooth_bsmX2
  have h5 := isSmooth_bsmRecipZeroX5 r ρ m beta k
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i
      ((h2.contDiff_xi_coord i).differentiable (by simp) (z, u))
      ((h5.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have hd : HasSpatialDerivAt 0
          (fun w : Fin 3 → ℝ ↦ (w 0 * w 2 / beta) * (ρ * k + beta * r * w 2))
          ((z 2 / beta) * (ρ * k + beta * r * z 2)) z := by
        refine ((((hasSpatialDerivAt_coord_self 0 z).mul
          (hasSpatialDerivAt_coord_ne 2 (by decide) z)).div_const beta).mul
          (hasSpatialDerivAt_const_of_indep (i := 0)
            (u := fun w ↦ ρ * k + beta * r * w 2) (fun τ ↦ by simp))).congr_deriv ?_
        ring
      have h00 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 1 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_self 0 z)
      have h01 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_ne 0 (by decide) z)
      have h02 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_ne 0 (by decide) z)
      have h0u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = 0 :=
        depPartial_fst (fun w ↦ w 0) z u
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, bsmX2_xi, bsmX2_eta,
        bsmRecipZeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, mul_zero,
        ScalarPdeVectorField.zero_xi, Pi.zero_apply, h00, h01, h02, h0u]
      rw [indepPartial_of_hasSpatialDerivAt hd]
      ring
    · have hd : HasSpatialDerivAt 0 (fun w : Fin 3 → ℝ ↦ w 2 * (w 1 - m)) 0 z :=
        hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp)
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX2_xi, bsmX2_eta, bsmRecipZeroX5_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        add_zero, mul_zero, sub_zero, ScalarPdeVectorField.zero_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd, mul_zero]
    · have hd : HasSpatialDerivAt 0 (fun w : Fin 3 → ℝ ↦ (w 2) ^ 2) 0 z :=
        hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp)
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, indepPartial_const,
        depPartial_const, bsmX2_xi, bsmX2_eta, bsmRecipZeroX5_xi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        add_zero, mul_zero, sub_zero, ScalarPdeVectorField.zero_xi, Pi.zero_apply]
      rw [indepPartial_of_hasSpatialDerivAt hd, mul_zero]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum (by simp)
      (h5.contDiff_eta.differentiable (by simp) (z, u))]
    have h50 : indepPartial 0
        (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.2 / (2 * beta ^ 2)) *
          ((q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r * (q.1 2) ^ 2 - q.1 2))) z u = 0 :=
      indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
    simp only [Fin.sum_univ_three, Fin.isValue, bsmX2_xi, bsmX2_eta, bsmRecipZeroX5_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, add_zero, h50, mul_zero, ScalarPdeVectorField.zero_eta,
      indepPartial_const, depPartial_const, sub_zero]

/-- `[X₃, X₄] = 0`. -/
theorem lieBracket_bsmX3_bsmRecipZeroX4 (r ρ m beta k : ℝ) :
    bsmX3.lieBracket (bsmRecipZeroX4 r ρ m beta k) = 0 := by
  have h3 := isSmooth_bsmX3
  have h4 := isSmooth_bsmRecipZeroX4 r ρ m beta k
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((h4.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i <;> simp [indepPartial_def, depPartial_def]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum
      (h3.contDiff_eta.differentiable (by simp) (z, u))
      (h4.contDiff_eta.differentiable (by simp) (z, u))]
    have hd : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ r * q.1 2 * q.2) z u = r * z 2 :=
      depPartial_of_hasDerivAt
        ((((hasDerivAt_id' (0 : ℝ)).const_add u).const_mul (r * z 2)).congr_deriv (by ring))
    simp only [bsmX3_xi, bsmX3_eta, Fin.sum_univ_three, Pi.zero_apply, zero_mul, add_zero,
      indepPartial_snd_id, mul_zero, depPartial_snd_id, mul_one, bsmRecipZeroX4_eta,
      ScalarPdeVectorField.zero_eta, hd]
    ring

/-- `[X₃, X₅] = 0`. -/
theorem lieBracket_bsmX3_bsmRecipZeroX5 (r ρ m beta k : ℝ) :
    bsmX3.lieBracket (bsmRecipZeroX5 r ρ m beta k) = 0 := by
  have h3 := isSmooth_bsmX3
  have h5 := isSmooth_bsmRecipZeroX5 r ρ m beta k
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i (by simp)
      ((h5.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i <;> simp [indepPartial_def, depPartial_def]
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum
      (h3.contDiff_eta.differentiable (by simp) (z, u))
      (h5.contDiff_eta.differentiable (by simp) (z, u))]
    have hd : depPartial
        (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.2 / (2 * beta ^ 2)) *
          ((q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r * (q.1 2) ^ 2 - q.1 2))) z u =
        (1 / (2 * beta ^ 2)) * ((z 1 - m) ^ 2 + beta ^ 2 * (2 * r * (z 2) ^ 2 - z 2)) :=
      depPartial_of_hasDerivAt
        (((((hasDerivAt_id' (0 : ℝ)).const_add u).div_const (2 * beta ^ 2)).mul
          (hasDerivAt_const (0 : ℝ)
            ((z 1 - m) ^ 2 + beta ^ 2 * (2 * r * (z 2) ^ 2 - z 2)))).congr_deriv (by ring))
    simp only [bsmX3_xi, bsmX3_eta, Fin.sum_univ_three, Pi.zero_apply, zero_mul, add_zero,
      indepPartial_snd_id, mul_zero, depPartial_snd_id, mul_one, bsmRecipZeroX5_eta,
      ScalarPdeVectorField.zero_eta, hd]
    ring

/-- `[X₄, X₅] = X₅` (`main.tex:538-546`). -/
theorem lieBracket_bsmRecipZeroX4_bsmRecipZeroX5 (r ρ m beta k : ℝ) (hbeta : beta ≠ 0) :
    (bsmRecipZeroX4 r ρ m beta k).lieBracket (bsmRecipZeroX5 r ρ m beta k) =
      bsmRecipZeroX5 r ρ m beta k := by
  have h4 := isSmooth_bsmRecipZeroX4 r ρ m beta k
  have h5 := isSmooth_bsmRecipZeroX5 r ρ m beta k
  ext z u i
  · rw [ScalarPdeVectorField.lieBracket_xi_eq_coord_sum i
      ((h4.contDiff_xi_coord i).differentiable (by simp) (z, u))
      ((h5.contDiff_xi_coord i).differentiable (by simp) (z, u))]
    fin_cases i
    · have d4_0 : indepPartial 0
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (1 / (2 * beta)) * (ρ * k + 2 * beta * r * q.1 2) * q.1 0)
          z u = (1 / (2 * beta)) * (ρ * k + 2 * beta * r * z 2) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine ((hasSpatialDerivAt_const_of_indep (i := 0)
              (u := fun w ↦ (1 / (2 * beta)) * (ρ * k + 2 * beta * r * w 2))
              (fun τ ↦ by simp)).mul
            (hasSpatialDerivAt_coord_self 0 z)).congr_deriv ?_
          ring
      have d4_1 : indepPartial 1
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (1 / (2 * beta)) * (ρ * k + 2 * beta * r * q.1 2) * q.1 0)
          z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
      have d4_2 : indepPartial 2
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (1 / (2 * beta)) * (ρ * k + 2 * beta * r * q.1 2) * q.1 0)
          z u = r * z 0 :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine (((hasSpatialDerivAt_const 2 (1 / (2 * beta)) z).mul
            ((hasSpatialDerivAt_const 2 (ρ * k) z).add
              ((hasSpatialDerivAt_const 2 (2 * beta * r) z).mul
                (hasSpatialDerivAt_coord_self 2 z)))).mul
            (hasSpatialDerivAt_coord_ne 0 (by decide) z)).congr_deriv ?_
          field_simp [hbeta]; ring
      have d4_u : depPartial
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (1 / (2 * beta)) * (ρ * k + 2 * beta * r * q.1 2) * q.1 0)
          z u = 0 :=
        depPartial_fst (fun w ↦ (1 / (2 * beta)) * (ρ * k + 2 * beta * r * w 2) * w 0) z u
      have d5_0 : indepPartial 0
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 0 * q.1 2 / beta) * (ρ * k + beta * r * q.1 2))
          z u = (z 2 / beta) * (ρ * k + beta * r * z 2) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine ((((hasSpatialDerivAt_coord_self 0 z).mul
            (hasSpatialDerivAt_coord_ne 2 (by decide) z)).div_const beta).mul
            (hasSpatialDerivAt_const_of_indep (i := 0)
              (u := fun w ↦ ρ * k + beta * r * w 2) (fun τ ↦ by simp))).congr_deriv ?_
          ring
      have d5_1 : indepPartial 1
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 0 * q.1 2 / beta) * (ρ * k + beta * r * q.1 2))
          z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
      have d5_2 : indepPartial 2
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 0 * q.1 2 / beta) * (ρ * k + beta * r * q.1 2))
          z u = (z 0 / beta) * (ρ * k + 2 * beta * r * z 2) :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine (((((hasSpatialDerivAt_coord_ne 0 (by decide) z).mul
            (hasSpatialDerivAt_coord_self 2 z)).div_const beta)).mul
            ((hasSpatialDerivAt_const 2 (ρ * k) z).add
              ((hasSpatialDerivAt_const 2 (beta * r) z).mul
                (hasSpatialDerivAt_coord_self 2 z)))).congr_deriv ?_
          ring
      have d5_u : depPartial
          (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 0 * q.1 2 / beta) * (ρ * k + beta * r * q.1 2))
          z u = 0 :=
        depPartial_fst (fun w ↦ (w 0 * w 2 / beta) * (ρ * k + beta * r * w 2)) z u
      simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, bsmRecipZeroX4_xi,
        bsmRecipZeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, d4_0, d4_1, d4_2, d4_u, d5_0, d5_1, d5_2, d5_u,
        mul_zero]
      field_simp [hbeta]
      ring
    · have d4_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 1 - m) / 2) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
      have d4_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 1 - m) / 2) z u = 1 / 2 :=
        indepPartial_of_hasSpatialDerivAt
          ((((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).div_const
            2).congr_deriv (by ring))
      have d4_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 1 - m) / 2) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
      have d4_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 1 - m) / 2) z u = 0 :=
        depPartial_fst (fun w ↦ (w 1 - m) / 2) z u
      have d5_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2 * (q.1 1 - m)) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
      have d5_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2 * (q.1 1 - m)) z u = z 2 :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine ((hasSpatialDerivAt_coord_ne 2 (by decide) z).mul
            ((hasSpatialDerivAt_coord_self 1 z).sub
              (hasSpatialDerivAt_const 1 m z))).congr_deriv ?_
          ring
      have d5_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2 * (q.1 1 - m)) z u =
          z 1 - m :=
        indepPartial_of_hasSpatialDerivAt <| by
          refine ((hasSpatialDerivAt_coord_self 2 z).mul
            ((hasSpatialDerivAt_coord_ne 1 (by decide) z).sub
              (hasSpatialDerivAt_const 2 m z))).congr_deriv ?_
          ring
      have d5_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2 * (q.1 1 - m)) z u = 0 :=
        depPartial_fst (fun w ↦ w 2 * (w 1 - m)) z u
      simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue, bsmRecipZeroX4_xi,
        bsmRecipZeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, d4_0, d4_1, d4_2, d4_u, d5_0, d5_1, d5_2, d5_u,
        mul_zero]
      ring
    · have d4_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
      have d4_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
      have d4_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2) z u = 1 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_coord_self 2 z)
      have d4_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2) z u = 0 :=
        depPartial_fst (fun w ↦ w 2) z u
      have d5_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 2) ^ 2) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
      have d5_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 2) ^ 2) z u = 0 :=
        indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
      have d5_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 2) ^ 2) z u = 2 * z 2 :=
        indepPartial_of_hasSpatialDerivAt
          (((hasSpatialDerivAt_coord_self 2 z).pow 2).congr_deriv (by simp))
      have d5_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.1 2) ^ 2) z u = 0 :=
        depPartial_fst (fun w ↦ (w 2) ^ 2) z u
      simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, bsmRecipZeroX4_xi,
        bsmRecipZeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, d4_0, d4_1, d4_2, d4_u, d5_0, d5_1, d5_2, d5_u,
        mul_zero]
      ring
  · rw [ScalarPdeVectorField.lieBracket_eta_eq_coord_sum
      (h4.contDiff_eta.differentiable (by simp) (z, u))
      (h5.contDiff_eta.differentiable (by simp) (z, u))]
    have d4_0 : indepPartial 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ r * q.1 2 * q.2) z u = 0 :=
      indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
    have d4_1 : indepPartial 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ r * q.1 2 * q.2) z u = 0 :=
      indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
    have d4_2 : indepPartial 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ r * q.1 2 * q.2) z u = r * u :=
      indepPartial_of_hasSpatialDerivAt
        ((((hasSpatialDerivAt_const 2 r z).mul (hasSpatialDerivAt_coord_self 2 z)).mul
          (hasSpatialDerivAt_const 2 u z)).congr_deriv (by ring))
    have d4_u : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ r * q.1 2 * q.2) z u = r * z 2 :=
      depPartial_of_hasDerivAt
        ((((hasDerivAt_id' (0 : ℝ)).const_add u).const_mul (r * z 2)).congr_deriv (by ring))
    have d5_0 : indepPartial 0
        (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.2 / (2 * beta ^ 2)) *
          ((q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r * (q.1 2) ^ 2 - q.1 2))) z u = 0 :=
      indepPartial_of_hasSpatialDerivAt (hasSpatialDerivAt_const_of_indep (fun τ ↦ by simp))
    have d5_1 : indepPartial 1
        (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.2 / (2 * beta ^ 2)) *
          ((q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r * (q.1 2) ^ 2 - q.1 2))) z u =
        (u / (2 * beta ^ 2)) * (2 * (z 1 - m)) :=
      indepPartial_of_hasSpatialDerivAt
        (((hasSpatialDerivAt_const 1 (u / (2 * beta ^ 2)) z).mul
          ((((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 m z)).pow 2).add
            (hasSpatialDerivAt_const_of_indep (i := 1)
              (u := fun w ↦ beta ^ 2 * (2 * r * (w 2) ^ 2 - w 2))
              (fun τ ↦ by simp)))).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring))
    have d5_2 : indepPartial 2
        (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.2 / (2 * beta ^ 2)) *
          ((q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r * (q.1 2) ^ 2 - q.1 2))) z u =
        (u / (2 * beta ^ 2)) * (beta ^ 2 * (4 * r * z 2 - 1)) :=
      indepPartial_of_hasSpatialDerivAt
        (((hasSpatialDerivAt_const 2 (u / (2 * beta ^ 2)) z).mul
          ((hasSpatialDerivAt_const_of_indep (i := 2)
              (u := fun w ↦ (w 1 - m) ^ 2) (fun τ ↦ by simp)).add
            ((hasSpatialDerivAt_const 2 (beta ^ 2) z).mul
              (((hasSpatialDerivAt_const 2 (2 * r) z).mul
                ((hasSpatialDerivAt_coord_self 2 z).pow 2)).sub
                (hasSpatialDerivAt_coord_self 2 z))))).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring))
    have d5_u : depPartial
        (fun q : (Fin 3 → ℝ) × ℝ ↦ (q.2 / (2 * beta ^ 2)) *
          ((q.1 1 - m) ^ 2 + beta ^ 2 * (2 * r * (q.1 2) ^ 2 - q.1 2))) z u =
        (1 / (2 * beta ^ 2)) * ((z 1 - m) ^ 2 + beta ^ 2 * (2 * r * (z 2) ^ 2 - z 2)) :=
      depPartial_of_hasDerivAt
        (((((hasDerivAt_id' (0 : ℝ)).const_add u).div_const (2 * beta ^ 2)).mul
          (hasDerivAt_const (0 : ℝ)
            ((z 1 - m) ^ 2 + beta ^ 2 * (2 * r * (z 2) ^ 2 - z 2)))).congr_deriv (by ring))
    simp only [Fin.sum_univ_three, Fin.isValue, bsmRecipZeroX4_eta, bsmRecipZeroX5_eta]
    rw [d4_0, d4_1, d4_2, d4_u, d5_0, d5_1, d5_2, d5_u]
    simp only [bsmRecipZeroX4_xi, bsmRecipZeroX5_xi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hbeta]
    ring

/-- Combined commutator table for the 5-dimensional reciprocal-volatility (`g = 0`) Lie
algebra (`main.tex:534-548`). -/
theorem bsmRecipZero_lieBracket_table (r ρ m beta k : ℝ) (hbeta : beta ≠ 0) :
    bsmX1.lieBracket bsmX2 = 0 ∧
      bsmX1.lieBracket bsmX3 = 0 ∧
      bsmX2.lieBracket bsmX3 = 0 ∧
      bsmX1.lieBracket (bsmRecipZeroX4 r ρ m beta k) = bsmX1 + r • bsmX2 + r • bsmX3 ∧
      bsmX1.lieBracket (bsmRecipZeroX5 r ρ m beta k) =
        (-(1 / 2 : ℝ)) • bsmX3 + (2 : ℝ) • bsmRecipZeroX4 r ρ m beta k ∧
      bsmX2.lieBracket (bsmRecipZeroX4 r ρ m beta k) = 0 ∧
      bsmX2.lieBracket (bsmRecipZeroX5 r ρ m beta k) = 0 ∧
      bsmX3.lieBracket (bsmRecipZeroX4 r ρ m beta k) = 0 ∧
      bsmX3.lieBracket (bsmRecipZeroX5 r ρ m beta k) = 0 ∧
      (bsmRecipZeroX4 r ρ m beta k).lieBracket (bsmRecipZeroX5 r ρ m beta k) =
        bsmRecipZeroX5 r ρ m beta k :=
  ⟨lieBracket_bsmX1_bsmX2_zero, lieBracket_bsmX1_bsmX3_zero, lieBracket_bsmX2_bsmX3_zero,
   lieBracket_bsmX1_bsmRecipZeroX4 r ρ m beta k hbeta,
   lieBracket_bsmX1_bsmRecipZeroX5 r ρ m beta k hbeta,
   lieBracket_bsmX2_bsmRecipZeroX4 r ρ m beta k,
   lieBracket_bsmX2_bsmRecipZeroX5 r ρ m beta k,
   lieBracket_bsmX3_bsmRecipZeroX4 r ρ m beta k,
   lieBracket_bsmX3_bsmRecipZeroX5 r ρ m beta k,
   lieBracket_bsmRecipZeroX4_bsmRecipZeroX5 r ρ m beta k hbeta⟩

end Papers.arxiv_2212_12476
