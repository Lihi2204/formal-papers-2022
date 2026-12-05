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

import Papers.arxiv_2212_12476.Prolongation
import Papers.arxiv_2212_12476.SymmetriesGeneralConst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Lie Point Symmetries of the Black-Scholes-Merton PDE

Formalization of the reciprocal-volatility (`f(y) = k / (y - m)`, `g ≠ 0` and `g = 0`) symmetry
proofs and the bundled Main Theorem (`main.tex:114-176`) of L.N. Bakirova, M.A. Shurygina, and
V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for European options*
(`arXiv:2212.12476v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **General and constant volatility** (re-used from `SymmetriesGeneralConst`): `X₁, X₂, X₃, X_b`
   for arbitrary smooth `f(y)` and `X₄, X₅, X₆` for `f(y) = f₀`.
2. **Reciprocal volatility `f(y) = k / (y - m)` with `g ≠ 0`** (`main.tex:139-155`): `X₄` and
   `X₅` are additional Lie point symmetries of `bsmReciprocalPde` (and `bsmPde`) on
   `bsmReciprocalDomain m`.
3. **Reciprocal volatility `f(y) = k / (y - m)` with `g = 0`** (`main.tex:156-175`): `X₄` and
   `X₅` are additional Lie point symmetries of `bsmReciprocalPde` (and `bsmPde`) on
   `bsmReciprocalDomain m`.

## Main declarations

- `isScalarPde3SymmetryOn_bsmRecipNonzeroX4`, `isScalarPde3SymmetryOn_bsmRecipNonzeroX5`,
  `isScalarPde3SymmetryOn_bsmPde_recipNonzeroX4`, `isScalarPde3SymmetryOn_bsmPde_recipNonzeroX5`.
- `isScalarPde3SymmetryOn_bsmRecipZeroX4`, `isScalarPde3SymmetryOn_bsmRecipZeroX5`,
  `isScalarPde3SymmetryOn_bsmPde_recipZeroX4`, `isScalarPde3SymmetryOn_bsmPde_recipZeroX5`.
- `bsm_lie_symmetries_main_theorem`, `bsm_standing_hypotheses_nonvacuous`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Section 1, lines 113–176):
- Main Theorem (`main.tex:114-176`).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2212_12476

open Manifold

private lemma cd2_coord (j : Fin 3) (z : Fin 3 → ℝ) :
    ContDiffAt ℝ 2 (fun w : Fin 3 → ℝ ↦ w j) z :=
  (contDiffAt_coord j z).of_le (by norm_num)

private lemma cd2_exp_mul_t (a : ℝ) (z : Fin 3 → ℝ) :
    ContDiffAt ℝ 2 (fun w : Fin 3 → ℝ ↦ Real.exp (a * w 2)) z :=
  (contDiffAt_const.mul (cd2_coord 2 z)).exp

private lemma hasDeriv_coord (i j : Fin 3) (z : Fin 3 → ℝ) :
    HasSpatialDerivAt i (fun w : Fin 3 → ℝ ↦ w j) (if i = j then 1 else 0) z := by
  by_cases h : i = j
  · subst h; simp only [↓reduceIte]; exact hasSpatialDerivAt_coord_self i z
  · simp only [h, ↓reduceIte]; exact hasSpatialDerivAt_coord_ne j (Ne.symm h) z

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [left; (right; left); (right; right)] <;> rfl

/-! ### 1. Reciprocal volatility `f(y) = k / (y - m)`, `g ≠ 0` (`main.tex:139-155`) -/

/-- Additional symmetry `X₄` for `f(y) = k / (y - m)` and `g ≠ 0`. -/
theorem isScalarPde3SymmetryOn_bsmRecipNonzeroX4 (r ρ m beta k g : ℝ) :
    IsScalarPde3SymmetryOn (bsmReciprocalDomain m) (bsmRecipNonzeroX4 r m g)
      (bsmReciprocalPde r ρ m beta k g) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ _ hH
  obtain ⟨_, hy⟩ := mem_bsmReciprocalDomain_iff.mp hΩ
  let ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun w ↦ ![Real.exp (-g * w 2) * r * w 0,
              -(1 / 2 : ℝ) * g * Real.exp (-g * w 2) * (w 1 - m), Real.exp (-g * w 2)]
  let c : (Fin 3 → ℝ) → ℝ := fun w ↦ Real.exp (-g * w 2) * r
  have hc2 : ContDiffAt ℝ 2 c z := (cd2_exp_mul_t (-g) z).mul contDiffAt_const
  have hξ2 : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w j) z := fun j ↦ by
    fin_cases j
    · exact ((cd2_exp_mul_t (-g) z).mul contDiffAt_const).mul (cd2_coord 0 z)
    · exact (contDiffAt_const.mul (cd2_exp_mul_t (-g) z)).mul
        ((cd2_coord 1 z).sub contDiffAt_const)
    · exact cd2_exp_mul_t (-g) z
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval (bsmRecipNonzeroX4 r m g) (ξ₀ := ξ₀) (c := c)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [c]; ring) z u₀ u₁ u₂ hc2 hξ2
  have hdc_d : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i c
      (if i = 2 then -g * Real.exp (-g * q 2) * r else 0) q := fun q i ↦ by
    refine ((hasSpatialDerivAt_exp_mul_t (-g) i q).mul
      (hasSpatialDerivAt_const i r q)).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;> ring
  have hc1 : ∀ i : Fin 3, spatialPartial i c z =
      if i = 2 then -g * Real.exp (-g * z 2) * r else 0 := fun i ↦ (hdc_d z i).spatialPartial_eq
  have hc2_01 : ∀ i j : Fin 3, j ≠ 2 → spatialPartial i (spatialPartial j c) z = 0 :=
    fun i j hj ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdc_d q j)
      (by simp only [hj, ↓reduceIte]; exact hasSpatialDerivAt_const i 0 z)
  have hdξ0 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 0)
      ((if i = 0 then r * Real.exp (-g * q 2) else 0) +
        if i = 2 then -r * g * Real.exp (-g * q 2) * q 0 else 0) q := fun q i ↦ by
    have heq : (fun w : Fin 3 → ℝ ↦ ξ₀ w 0) = fun w ↦ r * Real.exp (-g * w 2) * w 0 :=
      funext fun w ↦ by dsimp [ξ₀]; ring
    rw [heq]
    refine (hasSpatialDerivAt_exp_mul_t_mul_x r (-g) i q).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl
    · simp only [Fin.reduceEq, ↓reduceIte]
    · simp only [Fin.reduceEq, ↓reduceIte]
    · simp only [Fin.reduceEq, ↓reduceIte]; ring
  have hdξ1 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 1)
      ((if i = 1 then -(1 / 2 : ℝ) * g * Real.exp (-g * q 2) else 0) +
        if i = 2 then (1 / 2 : ℝ) * g ^ 2 * Real.exp (-g * q 2) * (q 1 - m) else 0) q :=
    fun q i ↦ by
      refine (hasSpatialDerivAt_exp_mul_t_mul_ym (-(1 / 2 : ℝ) * g) (-g) m i q).congr_deriv ?_
      rcases fin3_eq i with rfl | rfl | rfl
      · simp only [Fin.reduceEq, ↓reduceIte]
      · simp only [Fin.reduceEq, ↓reduceIte]
      · simp only [Fin.reduceEq, ↓reduceIte]; ring
  have hdξ2 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 2)
      (if i = 2 then -g * Real.exp (-g * q 2) else 0) q :=
    fun q i ↦ hasSpatialDerivAt_exp_mul_t (-g) i q
  have hξ0_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 0) z =
      (if i = 0 then r * Real.exp (-g * z 2) else 0) +
        if i = 2 then -r * g * Real.exp (-g * z 2) * z 0 else 0 := fun i ↦
    (hdξ0 z i).spatialPartial_eq
  have hξ1_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 1) z =
      (if i = 1 then -(1 / 2 : ℝ) * g * Real.exp (-g * z 2) else 0) +
        if i = 2 then (1 / 2 : ℝ) * g ^ 2 * Real.exp (-g * z 2) * (z 1 - m) else 0 := fun i ↦
    (hdξ1 z i).spatialPartial_eq
  have hξ2_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 2) z =
      if i = 2 then -g * Real.exp (-g * z 2) else 0 := fun i ↦ (hdξ2 z i).spatialPartial_eq
  have hξ_off := spatialPartial2_time_coeff_vanish z
    (fun _ hii _ ↦ by simp [hii.symm]) (fun _ hii _ ↦ by simp [hii.symm]) hdξ0 hdξ1 hdξ2
  rw [prolong3Action_bsmReciprocalPde r ρ m beta k g (bsmRecipNonzeroX4 r m g)
    (z, u₀, u₁, u₂, u₃) hy]
  simp only [bsmRecipNonzeroX4_xi, bsmRecipNonzeroX4_eta, Matrix.cons_val_zero,
    Matrix.cons_val_one, hp1, hp2, hc1,
    hc2_01 0 0 (by decide), hc2_01 0 1 (by decide), hc2_01 1 1 (by decide),
    hξ0_1, hξ1_1, hξ2_1,
    hξ_off,
    ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, sub_zero, add_zero]
  have hym : z 1 - m ≠ 0 := sub_ne_zero.mpr hy
  have hH' := bsmReciprocalPde_eq_zero_expanded hH
  dsimp only [c]
  trans ((r + g) * Real.exp (-g * z 2)) *
      ((1 / 2 : ℝ) * (k / (z 1 - m)) ^ 2 * (z 0) ^ 2 * u₂ 0 0 +
        ρ * beta * z 0 * (k / (z 1 - m)) * u₂ 0 1 + (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
        r * z 0 * u₁ 0 + (1 / 2 : ℝ) * g * (m - z 1) * u₁ 1 - r * u₀ + u₁ 2)
  · field_simp [hym]; ring
  · rw [hH', mul_zero]

/-- Additional symmetry `X₅` for `f(y) = k / (y - m)` and `g ≠ 0`. -/
theorem isScalarPde3SymmetryOn_bsmRecipNonzeroX5 (r ρ m beta k g : ℝ) (hbeta : beta ≠ 0) :
    IsScalarPde3SymmetryOn (bsmReciprocalDomain m) (bsmRecipNonzeroX5 r ρ m beta k g)
      (bsmReciprocalPde r ρ m beta k g) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ hsym hH
  obtain ⟨_, hy⟩ := mem_bsmReciprocalDomain_iff.mp hΩ
  let ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun w ↦ ![Real.exp (g * w 2) * (w 0 / beta) * (ρ * g * k + beta * r),
              (1 / 2 : ℝ) * g * Real.exp (g * w 2) * (w 1 - m), Real.exp (g * w 2)]
  let c : (Fin 3 → ℝ) → ℝ := fun w ↦
    Real.exp (g * w 2) * (1 / (2 * beta ^ 2)) * (g ^ 2 * (w 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))
  have hc2 : ContDiffAt ℝ 2 c z :=
    ((cd2_exp_mul_t g z).mul contDiffAt_const).mul
      ((contDiffAt_const.mul (((cd2_coord 1 z).sub contDiffAt_const).pow 2)).add contDiffAt_const)
  have hξ2 : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w j) z := fun j ↦ by
    fin_cases j
    · exact ((cd2_exp_mul_t g z).mul ((cd2_coord 0 z).div_const beta)).mul contDiffAt_const
    · exact (contDiffAt_const.mul (cd2_exp_mul_t g z)).mul
        ((cd2_coord 1 z).sub contDiffAt_const)
    · exact cd2_exp_mul_t g z
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval (bsmRecipNonzeroX5 r ρ m beta k g) (ξ₀ := ξ₀) (c := c)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [c]; ring) z u₀ u₁ u₂ hc2 hξ2
  have hdc_d : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i c
      ((if i = 1 then g ^ 2 / beta ^ 2 * Real.exp (g * q 2) * (q 1 - m) else 0) +
        if i = 2 then
          g * Real.exp (g * q 2) * (1 / (2 * beta ^ 2)) *
            (g ^ 2 * (q 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))
        else 0) q := fun q i ↦ by
    have heqc : c = fun w ↦ Real.exp (g * w 2) / (2 * beta ^ 2) *
        (g ^ 2 * (w 1 - m) ^ 2 + beta ^ 2 * (2 * r - g)) := funext fun w ↦ by dsimp [c]; ring
    have hpoly : HasSpatialDerivAt i
        (fun w ↦ g ^ 2 * (w 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))
        (if i = 1 then 2 * g ^ 2 * (q 1 - m) else 0) q := by
      refine ((((hasDeriv_coord i 1 q).sub (hasSpatialDerivAt_const i m q)).pow 2).const_mul
        (g ^ 2) |>.add (hasSpatialDerivAt_const i (beta ^ 2 * (2 * r - g)) q)).congr_deriv ?_
      rcases fin3_eq i with rfl | rfl | rfl <;>
        simp only [Fin.reduceEq, ↓reduceIte] <;> ring
    rw [heqc]
    refine (((hasSpatialDerivAt_exp_mul_t g i q).div_const (2 * beta ^ 2)).mul
      hpoly).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte]
    all_goals (field_simp [hbeta]; ring)
  have hc1 : ∀ i : Fin 3, spatialPartial i c z =
      (if i = 1 then g ^ 2 / beta ^ 2 * Real.exp (g * z 2) * (z 1 - m) else 0) +
        if i = 2 then
          g * Real.exp (g * z 2) * (1 / (2 * beta ^ 2)) *
            (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - g))
        else 0 := fun i ↦ (hdc_d z i).spatialPartial_eq
  have hc2_0 : ∀ i : Fin 3, spatialPartial i (spatialPartial 0 c) z = 0 := fun i ↦
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdc_d q 0)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero]; exact hasSpatialDerivAt_const i 0 z)
  have hc2_01 : ∀ i : Fin 3, i ≠ 2 → spatialPartial i (spatialPartial 1 c) z =
      if i = 1 then g ^ 2 / beta ^ 2 * Real.exp (g * z 2) else 0 := fun i hi ↦
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdc_d q 1) (by
      simp only [Fin.reduceEq, ↓reduceIte, add_zero]
      have hexp1 : HasSpatialDerivAt i (fun w : Fin 3 → ℝ ↦ g ^ 2 / beta ^ 2 * Real.exp (g * w 2))
          0 z := hasSpatialDerivAt_const_of_indep fun τ ↦ by simp [hi.symm]
      refine (hexp1.mul ((hasDeriv_coord i 1 z).sub (hasSpatialDerivAt_const i m z))).congr_deriv ?_
      rcases fin3_eq i with rfl | rfl | rfl
      · simp only [Fin.reduceEq, ↓reduceIte]
        ring
      · simp only [↓reduceIte]
        ring
      · exact absurd rfl hi)
  let a₀ : ℝ := (ρ * g * k + beta * r) / beta
  have hdξ0 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 0)
      ((if i = 0 then a₀ * Real.exp (g * q 2) else 0) +
        if i = 2 then a₀ * g * Real.exp (g * q 2) * q 0 else 0) q := fun q i ↦ by
    have heq : (fun w : Fin 3 → ℝ ↦ ξ₀ w 0) = fun w ↦ a₀ * Real.exp (g * w 2) * w 0 :=
      funext fun w ↦ by dsimp [ξ₀, a₀]; ring
    rw [heq]; exact hasSpatialDerivAt_exp_mul_t_mul_x a₀ g i q
  have hdξ1 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 1)
      ((if i = 1 then (1 / 2 : ℝ) * g * Real.exp (g * q 2) else 0) +
        if i = 2 then (1 / 2 : ℝ) * g ^ 2 * Real.exp (g * q 2) * (q 1 - m) else 0) q :=
    fun q i ↦ by
      refine (hasSpatialDerivAt_exp_mul_t_mul_ym ((1 / 2 : ℝ) * g) g m i q).congr_deriv ?_
      rcases fin3_eq i with rfl | rfl | rfl <;>
        simp only [Fin.reduceEq, ↓reduceIte]
      ring
  have hdξ2 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 2)
      (if i = 2 then g * Real.exp (g * q 2) else 0) q :=
    fun q i ↦ hasSpatialDerivAt_exp_mul_t g i q
  have hξ0_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 0) z =
      (if i = 0 then a₀ * Real.exp (g * z 2) else 0) +
        if i = 2 then a₀ * g * Real.exp (g * z 2) * z 0 else 0 := fun i ↦
    (hdξ0 z i).spatialPartial_eq
  have hξ1_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 1) z =
      (if i = 1 then (1 / 2 : ℝ) * g * Real.exp (g * z 2) else 0) +
        if i = 2 then (1 / 2 : ℝ) * g ^ 2 * Real.exp (g * z 2) * (z 1 - m) else 0 := fun i ↦
    (hdξ1 z i).spatialPartial_eq
  have hξ2_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 2) z =
      if i = 2 then g * Real.exp (g * z 2) else 0 := fun i ↦ (hdξ2 z i).spatialPartial_eq
  have hξ_off := spatialPartial2_time_coeff_vanish z
    (fun _ hii _ ↦ by simp [hii.symm]) (fun _ hii _ ↦ by simp [hii.symm]) hdξ0 hdξ1 hdξ2
  rw [prolong3Action_bsmReciprocalPde r ρ m beta k g (bsmRecipNonzeroX5 r ρ m beta k g)
    (z, u₀, u₁, u₂, u₃) hy]
  simp only [bsmRecipNonzeroX5_xi, bsmRecipNonzeroX5_eta, Matrix.cons_val_zero,
    Matrix.cons_val_one, hp1, hp2, hc1, hc2_0,
    hc2_01 0 (by decide), hc2_01 1 (by decide), hξ0_1, hξ1_1, hξ2_1,
    hξ_off,
    ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, sub_zero, add_zero]
  have hym : z 1 - m ≠ 0 := sub_ne_zero.mpr hy
  have hsym01 : u₂ 0 1 = u₂ 1 0 := (isSymmJet3_iff.mp hsym).1 0 1
  have hH' := bsmReciprocalPde_eq_zero_expanded hH
  dsimp only [c, a₀]
  trans (Real.exp (g * z 2) * (g ^ 2 * (z 1 - m) ^ 2 + beta ^ 2 * (2 * r - 3 * g)) /
        (2 * beta ^ 2)) *
      ((1 / 2 : ℝ) * (k / (z 1 - m)) ^ 2 * (z 0) ^ 2 * u₂ 0 0 +
        ρ * beta * z 0 * (k / (z 1 - m)) * u₂ 0 1 + (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
        r * z 0 * u₁ 0 + (1 / 2 : ℝ) * g * (m - z 1) * u₁ 1 - r * u₀ + u₁ 2)
  · rw [hsym01]; field_simp [hym, hbeta]; ring
  · rw [hH', mul_zero]

/-! ### 2. Reciprocal volatility `f(y) = k / (y - m)`, `g = 0` (`main.tex:156-175`) -/

/-- Additional symmetry `X₄` for `f(y) = k / (y - m)` and `g = 0`. -/
theorem isScalarPde3SymmetryOn_bsmRecipZeroX4 (r ρ m beta k : ℝ) (hbeta : beta ≠ 0) :
    IsScalarPde3SymmetryOn (bsmReciprocalDomain m) (bsmRecipZeroX4 r ρ m beta k)
      (bsmReciprocalPde r ρ m beta k 0) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ hsym hH
  obtain ⟨_, hy⟩ := mem_bsmReciprocalDomain_iff.mp hΩ
  let ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun w ↦ ![(1 / (2 * beta)) * (ρ * k + 2 * beta * r * w 2) * w 0, (w 1 - m) / 2, w 2]
  let c : (Fin 3 → ℝ) → ℝ := fun w ↦ r * w 2
  have hc2 : ContDiffAt ℝ 2 c z := contDiffAt_const.mul (cd2_coord 2 z)
  have hξ2 : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w j) z := fun j ↦ by
    fin_cases j
    · exact (contDiffAt_const.mul (contDiffAt_const.add
        (contDiffAt_const.mul (cd2_coord 2 z)))).mul (cd2_coord 0 z)
    · exact ((cd2_coord 1 z).sub contDiffAt_const).div_const 2
    · exact cd2_coord 2 z
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval (bsmRecipZeroX4 r ρ m beta k) (ξ₀ := ξ₀) (c := c)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [c]) z u₀ u₁ u₂ hc2 hξ2
  have hdc_d : ∀ (q : Fin 3 → ℝ) (i : Fin 3),
      HasSpatialDerivAt i c (if i = 2 then r else 0) q := fun q i ↦ by
    refine ((hasDeriv_coord i 2 q).const_mul r).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;> ring
  have hc1 : ∀ i : Fin 3, spatialPartial i c z = if i = 2 then r else 0 := fun i ↦
    (hdc_d z i).spatialPartial_eq
  have hc2_01 : ∀ i j : Fin 3, j ≠ 2 → spatialPartial i (spatialPartial j c) z = 0 :=
    fun i j hj ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdc_d q j)
      (by simp only [hj, ↓reduceIte]; exact hasSpatialDerivAt_const i 0 z)
  have hdξ0 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 0)
      ((if i = 0 then (1 / (2 * beta)) * (ρ * k + 2 * beta * r * q 2) else 0) +
        if i = 2 then r * q 0 else 0) q := fun q i ↦ by
    have hlin := (hasSpatialDerivAt_const i (ρ * k) q).add
      ((hasDeriv_coord i 2 q).const_mul (2 * beta * r))
    refine ((hlin.const_mul (1 / (2 * beta))).mul (hasDeriv_coord i 0 q)).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte]
    all_goals (field_simp [hbeta]; ring)
  have hdξ1 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 1)
      (if i = 1 then (1 / 2 : ℝ) else 0) q := fun q i ↦ by
    refine (((hasDeriv_coord i 1 q).sub (hasSpatialDerivAt_const i m q)).div_const 2).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;> ring
  have hdξ2 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 2)
      (if i = 2 then 1 else 0) q := fun q i ↦ hasDeriv_coord i 2 q
  have hξ0_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 0) z =
      (if i = 0 then (1 / (2 * beta)) * (ρ * k + 2 * beta * r * z 2) else 0) +
        if i = 2 then r * z 0 else 0 := fun i ↦ (hdξ0 z i).spatialPartial_eq
  have hξ1_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 1) z =
      if i = 1 then (1 / 2 : ℝ) else 0 := fun i ↦ (hdξ1 z i).spatialPartial_eq
  have hξ2_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 2) z =
      if i = 2 then 1 else 0 := fun i ↦ (hdξ2 z i).spatialPartial_eq
  have hξ0_01 : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 →
      spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 0)) z = 0 := fun i j hi hj ↦
    spatialPartial2_ite_indep2_eq_zero 0 (fun _ hii _ ↦ by simp [hii.symm]) hdξ0 hi hj
  have hξ1_2 : ∀ i j : Fin 3, spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 1)) z = 0 :=
    fun i j ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdξ1 q j)
      (hasSpatialDerivAt_const i _ z)
  have hξ2_2 : ∀ i j : Fin 3, spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 2)) z = 0 :=
    fun i j ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdξ2 q j)
      (hasSpatialDerivAt_const i _ z)
  rw [prolong3Action_bsmReciprocalPde r ρ m beta k 0 (bsmRecipZeroX4 r ρ m beta k)
    (z, u₀, u₁, u₂, u₃) hy]
  simp only [bsmRecipZeroX4_xi, bsmRecipZeroX4_eta, Matrix.cons_val_zero,
    Matrix.cons_val_one, hp1, hp2, hc1,
    hc2_01 0 0 (by decide), hc2_01 0 1 (by decide), hc2_01 1 1 (by decide),
    hξ0_1, hξ1_1, hξ2_1,
    hξ0_01 0 0 (by decide) (by decide), hξ0_01 0 1 (by decide) (by decide),
    hξ0_01 1 1 (by decide) (by decide), hξ1_2, hξ2_2,
    ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, sub_zero, add_zero]
  have hym : z 1 - m ≠ 0 := sub_ne_zero.mpr hy
  have hsym01 : u₂ 0 1 = u₂ 1 0 := (isSymmJet3_iff.mp hsym).1 0 1
  have hH' := bsmReciprocalPde_eq_zero_expanded hH
  dsimp only [c]
  trans (r * z 2 - 1) *
      ((1 / 2 : ℝ) * (k / (z 1 - m)) ^ 2 * (z 0) ^ 2 * u₂ 0 0 +
        ρ * beta * z 0 * (k / (z 1 - m)) * u₂ 0 1 + (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
        r * z 0 * u₁ 0 + (1 / 2 : ℝ) * 0 * (m - z 1) * u₁ 1 - r * u₀ + u₁ 2)
  · rw [hsym01]; field_simp [hym, hbeta]; ring
  · rw [hH', mul_zero]

/-- Additional symmetry `X₅` for `f(y) = k / (y - m)` and `g = 0`. -/
theorem isScalarPde3SymmetryOn_bsmRecipZeroX5 (r ρ m beta k : ℝ) (hbeta : beta ≠ 0) :
    IsScalarPde3SymmetryOn (bsmReciprocalDomain m) (bsmRecipZeroX5 r ρ m beta k)
      (bsmReciprocalPde r ρ m beta k 0) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ hsym hH
  obtain ⟨_, hy⟩ := mem_bsmReciprocalDomain_iff.mp hΩ
  let ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun w ↦ ![(w 0 * w 2 / beta) * (ρ * k + beta * r * w 2), w 2 * (w 1 - m), (w 2) ^ 2]
  let c : (Fin 3 → ℝ) → ℝ := fun w ↦
    ((w 1 - m) ^ 2 + beta ^ 2 * (2 * r * (w 2) ^ 2 - w 2)) / (2 * beta ^ 2)
  have hc2 : ContDiffAt ℝ 2 c z :=
    ((((cd2_coord 1 z).sub contDiffAt_const).pow 2).add
      (contDiffAt_const.mul ((contDiffAt_const.mul ((cd2_coord 2 z).pow 2)).sub
        (cd2_coord 2 z)))).div_const _
  have hξ2 : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w j) z := fun j ↦ by
    fin_cases j
    · exact (((cd2_coord 0 z).mul (cd2_coord 2 z)).div_const beta).mul
        (contDiffAt_const.add (contDiffAt_const.mul (cd2_coord 2 z)))
    · exact (cd2_coord 2 z).mul ((cd2_coord 1 z).sub contDiffAt_const)
    · exact (cd2_coord 2 z).pow 2
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval (bsmRecipZeroX5 r ρ m beta k) (ξ₀ := ξ₀) (c := c)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [c]; ring) z u₀ u₁ u₂ hc2 hξ2
  have hdc_d : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i c
      ((if i = 1 then (q 1 - m) / beta ^ 2 else 0) +
        if i = 2 then (4 * r * q 2 - 1) / 2 else 0) q := fun q i ↦ by
    have ht := ((((hasDeriv_coord i 2 q).pow 2).const_mul (2 * r)).sub
      (hasDeriv_coord i 2 q)).const_mul (beta ^ 2)
    have h1 := (((hasDeriv_coord i 1 q).sub (hasSpatialDerivAt_const i m q)).pow 2).add ht
    refine (h1.div_const (2 * beta ^ 2)).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte]
    all_goals (field_simp [hbeta]; ring)
  have hc1 : ∀ i : Fin 3, spatialPartial i c z =
      (if i = 1 then (z 1 - m) / beta ^ 2 else 0) +
        if i = 2 then (4 * r * z 2 - 1) / 2 else 0 := fun i ↦ (hdc_d z i).spatialPartial_eq
  have hc2_0 : ∀ i : Fin 3, spatialPartial i (spatialPartial 0 c) z = 0 := fun i ↦
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdc_d q 0)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero]; exact hasSpatialDerivAt_const i 0 z)
  have hc2_01 : ∀ i : Fin 3, spatialPartial i (spatialPartial 1 c) z =
      if i = 1 then 1 / beta ^ 2 else 0 := fun i ↦
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdc_d q 1) (by
      simp only [Fin.reduceEq, ↓reduceIte, add_zero]
      refine (((hasDeriv_coord i 1 z).sub
        (hasSpatialDerivAt_const i m z)).div_const (beta ^ 2)).congr_deriv ?_
      rcases fin3_eq i with rfl | rfl | rfl <;>
        simp only [Fin.reduceEq, ↓reduceIte] <;> ring)
  have hdξ0 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 0)
      ((if i = 0 then (q 2 / beta) * (ρ * k + beta * r * q 2) else 0) +
        if i = 2 then (ρ * k / beta + 2 * r * q 2) * q 0 else 0) q := fun q i ↦ by
    have h1 := (((hasDeriv_coord i 0 q).mul (hasDeriv_coord i 2 q)).div_const beta).mul
      ((hasSpatialDerivAt_const i (ρ * k) q).add ((hasDeriv_coord i 2 q).const_mul (beta * r)))
    refine h1.congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte]
    all_goals (field_simp [hbeta]; ring)
  have hdξ1 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 1)
      ((if i = 1 then q 2 else 0) + if i = 2 then q 1 - m else 0) q := fun q i ↦ by
    refine ((hasDeriv_coord i 2 q).mul
      ((hasDeriv_coord i 1 q).sub (hasSpatialDerivAt_const i m q))).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;> ring
  have hdξ2 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 2)
      (if i = 2 then 2 * q 2 else 0) q := fun q i ↦ by
    refine ((hasDeriv_coord i 2 q).pow 2).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;> ring
  have hξ0_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 0) z =
      (if i = 0 then (z 2 / beta) * (ρ * k + beta * r * z 2) else 0) +
        if i = 2 then (ρ * k / beta + 2 * r * z 2) * z 0 else 0 := fun i ↦
    (hdξ0 z i).spatialPartial_eq
  have hξ1_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 1) z =
      (if i = 1 then z 2 else 0) + if i = 2 then z 1 - m else 0 := fun i ↦
    (hdξ1 z i).spatialPartial_eq
  have hξ2_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 2) z =
      if i = 2 then 2 * z 2 else 0 := fun i ↦ (hdξ2 z i).spatialPartial_eq
  have hξ_off := spatialPartial2_time_coeff_vanish z
    (fun _ hii _ ↦ by simp [hii.symm]) (fun _ hii _ ↦ by simp [hii.symm]) hdξ0 hdξ1 hdξ2
  rw [prolong3Action_bsmReciprocalPde r ρ m beta k 0 (bsmRecipZeroX5 r ρ m beta k)
    (z, u₀, u₁, u₂, u₃) hy]
  simp only [bsmRecipZeroX5_xi, bsmRecipZeroX5_eta, Matrix.cons_val_zero,
    Matrix.cons_val_one, hp1, hp2, hc1, hc2_0, hc2_01, hξ0_1, hξ1_1, hξ2_1,
    hξ_off,
    ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, sub_zero, add_zero]
  have hym : z 1 - m ≠ 0 := sub_ne_zero.mpr hy
  have hsym01 : u₂ 0 1 = u₂ 1 0 := (isSymmJet3_iff.mp hsym).1 0 1
  have hH' := bsmReciprocalPde_eq_zero_expanded hH
  dsimp only [c]
  trans (((z 1 - m) ^ 2 + beta ^ 2 * (2 * r * (z 2) ^ 2 - 5 * z 2)) / (2 * beta ^ 2)) *
      ((1 / 2 : ℝ) * (k / (z 1 - m)) ^ 2 * (z 0) ^ 2 * u₂ 0 0 +
        ρ * beta * z 0 * (k / (z 1 - m)) * u₂ 0 1 + (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
        r * z 0 * u₁ 0 + (1 / 2 : ℝ) * 0 * (m - z 1) * u₁ 1 - r * u₀ + u₁ 2)
  · rw [hsym01]; field_simp [hym, hbeta]; ring
  · rw [hH', mul_zero]

/-! ### 3. Corollaries on `bsmPde` for `f(y) = k / (y - m)` and Bundled Main Theorem -/

private theorem isScalarPde3SymmetryOn_bsmPde_of_recip (r ρ m mu alpha beta k : ℝ)
    (hk : k ≠ 0) {X : ScalarPdeVectorField 3}
    (hX : IsScalarPde3SymmetryOn (bsmReciprocalDomain m) X
      (bsmReciprocalPde r ρ m beta k (bsmReciprocalSlope r ρ mu alpha beta k))) :
    IsScalarPde3SymmetryOn (bsmReciprocalDomain m) X
      (bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m))) := by
  have heq : bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m)) =
      bsmReciprocalPde r ρ m beta k (bsmReciprocalSlope r ρ mu alpha beta k) := by
    funext q
    by_cases hqy : q.1 1 = m
    · simp [bsmPde_def, bsmReciprocalPde_def, hqy]
    · exact bsmPde_eq_bsmReciprocalPde r ρ m mu alpha beta k hk q hqy
  rw [heq]
  exact hX

/-- `bsmRecipNonzeroX4` is a Lie point symmetry of `bsmPde` for `f(y) = k / (y - m)`, `k ≠ 0`. -/
theorem isScalarPde3SymmetryOn_bsmPde_recipNonzeroX4 (r ρ m mu alpha beta k : ℝ) (hk : k ≠ 0) :
    IsScalarPde3SymmetryOn (bsmReciprocalDomain m)
      (bsmRecipNonzeroX4 r m (bsmReciprocalSlope r ρ mu alpha beta k))
      (bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m))) :=
  isScalarPde3SymmetryOn_bsmPde_of_recip r ρ m mu alpha beta k hk
    (isScalarPde3SymmetryOn_bsmRecipNonzeroX4 r ρ m beta k (bsmReciprocalSlope r ρ mu alpha beta k))

/-- `bsmRecipNonzeroX5` is a Lie point symmetry of `bsmPde` for `f(y) = k / (y - m)`, `k ≠ 0`,
`β ≠ 0`. -/
theorem isScalarPde3SymmetryOn_bsmPde_recipNonzeroX5 (r ρ m mu alpha beta k : ℝ)
    (hk : k ≠ 0) (hbeta : beta ≠ 0) :
    IsScalarPde3SymmetryOn (bsmReciprocalDomain m)
      (bsmRecipNonzeroX5 r ρ m beta k (bsmReciprocalSlope r ρ mu alpha beta k))
      (bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m))) :=
  isScalarPde3SymmetryOn_bsmPde_of_recip r ρ m mu alpha beta k hk
    (isScalarPde3SymmetryOn_bsmRecipNonzeroX5 r ρ m beta k
      (bsmReciprocalSlope r ρ mu alpha beta k) hbeta)

/-- `bsmRecipZeroX4` is a Lie point symmetry of `bsmPde` when `f(y) = k / (y - m)` and `g = 0`. -/
theorem isScalarPde3SymmetryOn_bsmPde_recipZeroX4 (r ρ m mu alpha beta k : ℝ)
    (hk : k ≠ 0) (hbeta : beta ≠ 0) (hg : bsmReciprocalSlope r ρ mu alpha beta k = 0) :
    IsScalarPde3SymmetryOn (bsmReciprocalDomain m) (bsmRecipZeroX4 r ρ m beta k)
      (bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m))) := by
  have h := isScalarPde3SymmetryOn_bsmRecipZeroX4 r ρ m beta k hbeta
  rw [← hg] at h
  exact isScalarPde3SymmetryOn_bsmPde_of_recip r ρ m mu alpha beta k hk h

/-- `bsmRecipZeroX5` is a Lie point symmetry of `bsmPde` when `f(y) = k / (y - m)` and `g = 0`. -/
theorem isScalarPde3SymmetryOn_bsmPde_recipZeroX5 (r ρ m mu alpha beta k : ℝ)
    (hk : k ≠ 0) (hbeta : beta ≠ 0) (hg : bsmReciprocalSlope r ρ mu alpha beta k = 0) :
    IsScalarPde3SymmetryOn (bsmReciprocalDomain m) (bsmRecipZeroX5 r ρ m beta k)
      (bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m))) := by
  have h := isScalarPde3SymmetryOn_bsmRecipZeroX5 r ρ m beta k hbeta
  rw [← hg] at h
  exact isScalarPde3SymmetryOn_bsmPde_of_recip r ρ m mu alpha beta k hk h

/-- **Main Theorem** (`main.tex:114-176`): complete classification of the Lie point symmetries
`X₁, X₂, X₃, X_b` for arbitrary smooth `f(y)`, `X₄, X₅, X₆` for constant volatility `f(y) = f₀`,
and `X₄, X₅` for reciprocal volatility `f(y) = k / (y - m)` in both regimes `g ≠ 0` and `g = 0`. -/
theorem bsm_lie_symmetries_main_theorem (r ρ m mu alpha beta : ℝ) :
    (∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      IsScalarPde3SymmetryOn (bsmGeneralDomain f) bsmX1 (bsmPde r ρ m mu alpha beta f) ∧
      IsScalarPde3SymmetryOn (bsmGeneralDomain f) bsmX2 (bsmPde r ρ m mu alpha beta f) ∧
      IsScalarPde3SymmetryOn (bsmGeneralDomain f) bsmX3 (bsmPde r ρ m mu alpha beta f) ∧
      ∀ {b : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ ∞ b →
        (∀ z : Fin 3 → ℝ, 0 < z 0 → f (z 1) ≠ 0 →
          bsmPde r ρ m mu alpha beta f (jet3Ext b z) = 0) →
        IsScalarPde3SymmetryOn (bsmGeneralDomain f) (bsmXb b) (bsmPde r ρ m mu alpha beta f)) ∧
    (∀ f₀ : ℝ,
      IsScalarPde3SymmetryOn (bsmGeneralDomain (fun _ ↦ f₀)) (bsmConstX4 alpha)
        (bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)) ∧
      IsScalarPde3SymmetryOn (bsmGeneralDomain (fun _ ↦ f₀)) (bsmConstX5 r ρ alpha beta f₀)
        (bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)) ∧
      IsScalarPde3SymmetryOn (bsmGeneralDomain (fun _ ↦ f₀)) (bsmConstX6 r ρ m mu alpha beta f₀)
        (bsmPde r ρ m mu alpha beta (fun _ ↦ f₀))) ∧
    (∀ k : ℝ, k ≠ 0 → beta ≠ 0 →
      IsScalarPde3SymmetryOn (bsmReciprocalDomain m)
        (bsmRecipNonzeroX4 r m (bsmReciprocalSlope r ρ mu alpha beta k))
        (bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m))) ∧
      IsScalarPde3SymmetryOn (bsmReciprocalDomain m)
        (bsmRecipNonzeroX5 r ρ m beta k (bsmReciprocalSlope r ρ mu alpha beta k))
        (bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m)))) ∧
    (∀ k : ℝ, k ≠ 0 → beta ≠ 0 → bsmReciprocalSlope r ρ mu alpha beta k = 0 →
      IsScalarPde3SymmetryOn (bsmReciprocalDomain m) (bsmRecipZeroX4 r ρ m beta k)
        (bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m))) ∧
      IsScalarPde3SymmetryOn (bsmReciprocalDomain m) (bsmRecipZeroX5 r ρ m beta k)
        (bsmPde r ρ m mu alpha beta (fun y ↦ k / (y - m)))) :=
  ⟨fun hf ↦ ⟨isScalarPde3SymmetryOn_bsmX1 r ρ m mu alpha beta hf,
      isScalarPde3SymmetryOn_bsmX2 r ρ m mu alpha beta hf,
      isScalarPde3SymmetryOn_bsmX3 r ρ m mu alpha beta hf,
      fun hb hbsol ↦ isScalarPde3SymmetryOn_bsmXb r ρ m mu alpha beta hf hb hbsol⟩,
   fun f₀ ↦ ⟨isScalarPde3SymmetryOn_bsmConstX4 r ρ m mu alpha beta f₀,
      isScalarPde3SymmetryOn_bsmConstX5 r ρ m mu alpha beta f₀,
      isScalarPde3SymmetryOn_bsmConstX6 r ρ m mu alpha beta f₀⟩,
   fun k hk hbeta ↦ ⟨isScalarPde3SymmetryOn_bsmPde_recipNonzeroX4 r ρ m mu alpha beta k hk,
      isScalarPde3SymmetryOn_bsmPde_recipNonzeroX5 r ρ m mu alpha beta k hk hbeta⟩,
   fun k hk hbeta hg ↦ ⟨isScalarPde3SymmetryOn_bsmPde_recipZeroX4 r ρ m mu alpha beta k hk hbeta hg,
      isScalarPde3SymmetryOn_bsmPde_recipZeroX5 r ρ m mu alpha beta k hk hbeta hg⟩⟩

/-- **Non-vacuity witness**: the standing parameter constraints (`|ρ| < 1`, `f₀ ≠ 0`, `k ≠ 0`,
`β ≠ 0`) and PDE solution domains (`bsmGeneralDomain`, `bsmReciprocalDomain`) are jointly
inhabited in both `g ≠ 0` and `g = 0` regimes by the smooth linear payoff solution `u(x, y, t) = x`.
-/
theorem bsm_standing_hypotheses_nonvacuous :
    ∃ (r ρ m mu alpha1 alpha2 beta f₀ k : ℝ) (z : Fin 3 → ℝ) (u : (Fin 3 → ℝ) → ℝ),
      |ρ| < 1 ∧ f₀ ≠ 0 ∧ k ≠ 0 ∧ beta ≠ 0 ∧
      bsmReciprocalSlope r ρ mu alpha1 beta k ≠ 0 ∧
      bsmReciprocalSlope r ρ mu alpha2 beta k = 0 ∧
      (z, u z) ∈ bsmGeneralDomain (fun _ ↦ f₀) ∧
      (z, u z) ∈ bsmReciprocalDomain m ∧
      ContDiff ℝ ∞ u ∧
      (∀ f : ℝ → ℝ, bsmPde r ρ m mu alpha1 beta f (jet3Ext u z) = 0) ∧
      (∀ f : ℝ → ℝ, bsmPde r ρ m mu alpha2 beta f (jet3Ext u z) = 0) := by
  have hlin : ∀ (alpha : ℝ) (f : ℝ → ℝ),
      bsmPde (1 / 20) (1 / 2) 0 (1 / 10) alpha (1 / 5) f
        (jet3Ext (fun w : Fin 3 → ℝ ↦ w 0) ![100, 1, 1]) = 0 := by
    intro alpha f
    have h0 : spatialPartial 0 (fun w : Fin 3 → ℝ ↦ w 0) ![100, 1, 1] = 1 :=
      spatialPartial_coord 0 0 _
    have h1 : spatialPartial 1 (fun w : Fin 3 → ℝ ↦ w 0) ![100, 1, 1] = 0 := by
      simpa using spatialPartial_coord 1 0 ![100, 1, 1]
    have h2 : spatialPartial 2 (fun w : Fin 3 → ℝ ↦ w 0) ![100, 1, 1] = 0 := by
      simpa using spatialPartial_coord 2 0 ![100, 1, 1]
    have h00 : spatialPartial 0 (spatialPartial 0 (fun w : Fin 3 → ℝ ↦ w 0))
        ![100, 1, 1] = 0 := by
      have heq : spatialPartial 0 (fun w : Fin 3 → ℝ ↦ w 0) = fun _ ↦ 1 :=
        funext fun w ↦ spatialPartial_coord 0 0 w
      rw [heq]; exact spatialPartial_const 0 1 _
    have h01 : spatialPartial 0 (spatialPartial 1 (fun w : Fin 3 → ℝ ↦ w 0))
        ![100, 1, 1] = 0 := by
      have heq : spatialPartial 1 (fun w : Fin 3 → ℝ ↦ w 0) = fun _ ↦ 0 :=
        funext fun w ↦ by simpa using spatialPartial_coord 1 0 w
      rw [heq]; exact spatialPartial_const 0 0 _
    have h11 : spatialPartial 1 (spatialPartial 1 (fun w : Fin 3 → ℝ ↦ w 0))
        ![100, 1, 1] = 0 := by
      have heq : spatialPartial 1 (fun w : Fin 3 → ℝ ↦ w 0) = fun _ ↦ 0 :=
        funext fun w ↦ by simpa using spatialPartial_coord 1 0 w
      rw [heq]; exact spatialPartial_const 1 0 _
    simp only [bsmPde_def, jet3Ext_def, h0, h1, h2, h00, h01, h11, Matrix.cons_val_zero]
    ring
  refine ⟨1 / 20, 1 / 2, 0, 1 / 10, 1, -(1 / 40 : ℝ), 1 / 5, 1, 1 / 5, ![100, 1, 1],
    fun w ↦ w 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlin 1, hlin (-(1 / 40 : ℝ))⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simp [bsmReciprocalSlope_def]; norm_num
  · simp [bsmReciprocalSlope_def]; norm_num
  · simp [mem_bsmGeneralDomain_iff]
  · simp [mem_bsmReciprocalDomain_iff]
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff

end Papers.arxiv_2212_12476
