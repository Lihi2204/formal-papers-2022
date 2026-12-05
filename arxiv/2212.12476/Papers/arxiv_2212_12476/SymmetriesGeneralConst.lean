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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lie Point Symmetries: General and Constant Volatility

Formalization of the general-volatility (`X₁, X₂, X₃, X_b`) and constant-volatility
(`X₄, X₅, X₆`) parts of the Main Theorem (`main.tex:114-137`) of L.N. Bakirova, M.A. Shurygina,
and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for European options*
(`arXiv:2212.12476v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- General volatility `f(y)`: `isScalarPde3SymmetryOn_bsmX1`, `isScalarPde3SymmetryOn_bsmX2`,
  `isScalarPde3SymmetryOn_bsmX3`, `isScalarPde3SymmetryOn_bsmXb`.
- Constant volatility `f(y) = f₀`: `isScalarPde3SymmetryOn_bsmConstX4`,
  `isScalarPde3SymmetryOn_bsmConstX5`, `isScalarPde3SymmetryOn_bsmConstX6`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Section 1, lines 113–137):
- General and constant-volatility Lie point symmetries in the Main Theorem (`main.tex:114-137`).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2212_12476

open Manifold

private lemma isOpen_pos0 : IsOpen {z : Fin 3 → ℝ | 0 < z 0} :=
  isOpen_lt continuous_const (continuous_apply 0)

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

private lemma spatialPartial2_const (i j : Fin 3) (c : ℝ) (z : Fin 3 → ℝ) :
    spatialPartial i (spatialPartial j (fun _ ↦ c)) z = 0 := by
  have heq : spatialPartial j (fun _ : Fin 3 → ℝ ↦ c) = fun _ ↦ 0 :=
    funext fun w ↦ spatialPartial_const j c w
  rw [heq, spatialPartial_const]

/-! ### 1. General volatility `f(y)`: symmetries `X₁, X₂, X₃, X_b` (`main.tex:115-121`) -/

/-- Time translation `X₁ = ∂_t` is a Lie point symmetry of `bsmPde` for arbitrary smooth `f(y)`. -/
theorem isScalarPde3SymmetryOn_bsmX1 (r ρ m mu alpha beta : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    IsScalarPde3SymmetryOn (bsmGeneralDomain f) bsmX1 (bsmPde r ρ m mu alpha beta f) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ _ _
  obtain ⟨_, hf0⟩ := mem_bsmGeneralDomain_iff.mp hΩ
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval bsmX1 (fun _ _ ↦ rfl) (fun _ _ ↦ (zero_mul _).symm)
    z u₀ u₁ u₂ contDiffAt_const fun k ↦ by fin_cases k <;> exact contDiffAt_const
  rw [prolong3Action_bsmPde r ρ m mu alpha beta f bsmX1 (z, u₀, u₁, u₂, u₃)
    ((hf.differentiable (by simp)) (z 1)) hf0]
  simp [hp1, hp2, spatialPartial_const, spatialPartial2_const]

/-- Spatial scaling `X₂ = x ∂_x` is a Lie point symmetry of `bsmPde` for arbitrary smooth `f(y)`.
-/
theorem isScalarPde3SymmetryOn_bsmX2 (r ρ m mu alpha beta : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    IsScalarPde3SymmetryOn (bsmGeneralDomain f) bsmX2 (bsmPde r ρ m mu alpha beta f) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ _ _
  obtain ⟨_, hf0⟩ := mem_bsmGeneralDomain_iff.mp hΩ
  let ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ ![w 0, 0, 0]
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval bsmX2 (ξ₀ := ξ₀) (c := fun _ ↦ 0)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) z u₀ u₁ u₂ contDiffAt_const fun k ↦ by
      fin_cases k <;> [exact cd2_coord 0 z; exact contDiffAt_const; exact contDiffAt_const]
  have hsp : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 0) z = if i = 0 then 1 else 0 :=
    fun i ↦ (hasDeriv_coord i 0 z).spatialPartial_eq
  have hsp2 : ∀ i j : Fin 3,
      spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 0)) z = 0 := fun i j ↦
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hasDeriv_coord j 0 q)
      (hasSpatialDerivAt_const i _ z)
  have hξ1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 1) z = 0 := fun i ↦
    spatialPartial_const i 0 z
  have hξ2 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 2) z = 0 := fun i ↦
    spatialPartial_const i 0 z
  have hξ1_2 : ∀ i j : Fin 3, spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 1)) z = 0 :=
    fun i j ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial
      (fun q _ ↦ hasSpatialDerivAt_const j 0 q) (hasSpatialDerivAt_const i 0 z)
  have hξ2_2 : ∀ i j : Fin 3, spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 2)) z = 0 :=
    fun i j ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial
      (fun q _ ↦ hasSpatialDerivAt_const j 0 q) (hasSpatialDerivAt_const i 0 z)
  rw [prolong3Action_bsmPde r ρ m mu alpha beta f bsmX2 (z, u₀, u₁, u₂, u₃)
    ((hf.differentiable (by simp)) (z 1)) hf0]
  simp only [bsmX2_xi, bsmX2_eta, Matrix.cons_val_zero, Matrix.cons_val_one, hp1, hp2, hsp, hsp2,
    hξ1, hξ2, hξ1_2, hξ2_2, spatialPartial_const, spatialPartial2_const, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  ring

/-- Option-value scaling `X₃ = u ∂_u` is a Lie point symmetry of `bsmPde` for arbitrary smooth
`f(y)`. -/
theorem isScalarPde3SymmetryOn_bsmX3 (r ρ m mu alpha beta : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    IsScalarPde3SymmetryOn (bsmGeneralDomain f) bsmX3 (bsmPde r ρ m mu alpha beta f) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ _ hH
  obtain ⟨_, hf0⟩ := mem_bsmGeneralDomain_iff.mp hΩ
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval bsmX3 (ξ₀ := fun _ ↦ 0) (c := fun _ ↦ 1)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) z u₀ u₁ u₂ contDiffAt_const fun _ ↦ contDiffAt_const
  rw [prolong3Action_bsmPde r ρ m mu alpha beta f bsmX3 (z, u₀, u₁, u₂, u₃)
    ((hf.differentiable (by simp)) (z 1)) hf0]
  simp only [bsmX3_xi, bsmX3_eta, Pi.zero_apply, hp1, hp2, spatialPartial_const,
    spatialPartial2_const, zero_mul, mul_zero, add_zero, one_mul, sub_zero]
  have hH' : (1 / 2 : ℝ) * (f (z 1)) ^ 2 * (z 0) ^ 2 * u₂ 0 0 +
      ρ * beta * z 0 * f (z 1) * u₂ 0 1 + (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
      r * z 0 * u₁ 0 + (alpha * (m - z 1) - beta * ρ * (mu - r) / f (z 1)) * u₁ 1 -
      r * u₀ + u₁ 2 = 0 := by
    simpa only [bsmPde_def] using hH
  linear_combination hH'

/-- Superposition generator `X_b = b(x, y, t) ∂_u` is a Lie point symmetry of `bsmPde` whenever
`b` is a smooth solution of `bsmPde` on `{z | 0 < z 0 ∧ f (z 1) ≠ 0}`. -/
theorem isScalarPde3SymmetryOn_bsmXb (r ρ m mu alpha beta : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbsol : ∀ z : Fin 3 → ℝ, 0 < z 0 → f (z 1) ≠ 0 →
      bsmPde r ρ m mu alpha beta f (jet3Ext b z) = 0) :
    IsScalarPde3SymmetryOn (bsmGeneralDomain f) (bsmXb b) (bsmPde r ρ m mu alpha beta f) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ _ _
  obtain ⟨hx, hf0⟩ := mem_bsmGeneralDomain_iff.mp hΩ
  have hp1 : ∀ i : Fin 3, (bsmXb b).prolong1 z u₀ u₁ i = spatialPartial i b z := fun i ↦ by
    rw [prolong1_of_projectable_affine (bsmXb b) (ξ₀ := fun _ ↦ 0) (c := fun _ ↦ 0) (b := b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) u₀ u₁ i (differentiableAt_const _)
      (hb.differentiable (by simp) z) fun _ ↦ differentiableAt_const _]
    simp [spatialPartial_const]
  have hp2 : ∀ i j : Fin 3, (bsmXb b).prolong2 z u₀ u₁ u₂ i j =
      spatialPartial i (spatialPartial j b) z := fun i j ↦ by
    rw [prolong2_of_projectable_affine (bsmXb b) (ξ₀ := fun _ ↦ 0) (c := fun _ ↦ 0) (b := b)
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) u₀ u₁ u₂ i j contDiffAt_const
      ((hb.of_le (by norm_num)).contDiffAt (x := z)) fun _ ↦ contDiffAt_const]
    simp [spatialPartial_const, spatialPartial2_const]
  rw [prolong3Action_bsmPde r ρ m mu alpha beta f (bsmXb b) (z, u₀, u₁, u₂, u₃)
    ((hf.differentiable (by simp)) (z 1)) hf0]
  have hsol : (1 / 2 : ℝ) * (f (z 1)) ^ 2 * (z 0) ^ 2 *
      spatialPartial 0 (spatialPartial 0 b) z +
      ρ * beta * z 0 * f (z 1) * spatialPartial 0 (spatialPartial 1 b) z +
      (1 / 2 : ℝ) * beta ^ 2 * spatialPartial 1 (spatialPartial 1 b) z +
      r * z 0 * spatialPartial 0 b z +
      (alpha * (m - z 1) - beta * ρ * (mu - r) / f (z 1)) * spatialPartial 1 b z -
      r * b z + spatialPartial 2 b z = 0 := by
    simpa only [bsmPde_def, jet3Ext_def] using hbsol z hx hf0
  simp only [bsmXb_xi, bsmXb_eta, Pi.zero_apply, hp1, hp2, mul_zero, zero_mul, add_zero, zero_add]
  linear_combination hsol

/-! ### 2. Constant volatility `f(y) = f₀`: symmetries `X₄, X₅, X₆` (`main.tex:123-137`) -/

/-- Additional symmetry `X₄ = e^{-α t} ∂_y` for constant volatility `f(y) = f₀`. -/
theorem isScalarPde3SymmetryOn_bsmConstX4 (r ρ m mu alpha beta f₀ : ℝ) :
    IsScalarPde3SymmetryOn (bsmGeneralDomain (fun _ ↦ f₀)) (bsmConstX4 alpha)
      (bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ _ _
  obtain ⟨_, hf0⟩ := mem_bsmGeneralDomain_iff.mp hΩ
  let ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w ↦ ![0, Real.exp (-alpha * w 2), 0]
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval (bsmConstX4 alpha) (ξ₀ := ξ₀) (c := fun _ ↦ 0)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) z u₀ u₁ u₂ contDiffAt_const fun k ↦ by
      fin_cases k <;> dsimp <;>
        [exact contDiffAt_const; exact cd2_exp_mul_t (-alpha) z; exact contDiffAt_const]
  have hd1 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 1)
      (if i = 2 then -alpha * Real.exp (-alpha * q 2) else 0) q := fun q i ↦
    hasSpatialDerivAt_exp_mul_t (-alpha) i q
  have h1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 1) z =
      if i = 2 then -alpha * Real.exp (-alpha * z 2) else 0 := fun i ↦ (hd1 z i).spatialPartial_eq
  have h1_01 : ∀ i j : Fin 3, j ≠ 2 →
      spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 1)) z = 0 := fun i j hj ↦
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hd1 q j)
      (by simp only [hj, ↓reduceIte]; exact hasSpatialDerivAt_const i 0 z)
  have h0 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 0) z = 0 := fun i ↦
    spatialPartial_const i 0 z
  have h2 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 2) z = 0 := fun i ↦
    spatialPartial_const i 0 z
  have h0_2 : ∀ i j : Fin 3, spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 0)) z = 0 :=
    fun i j ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial
      (fun q _ ↦ hasSpatialDerivAt_const j 0 q) (hasSpatialDerivAt_const i 0 z)
  have h2_2 : ∀ i j : Fin 3, spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 2)) z = 0 :=
    fun i j ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial
      (fun q _ ↦ hasSpatialDerivAt_const j 0 q) (hasSpatialDerivAt_const i 0 z)
  rw [prolong3Action_bsmPde r ρ m mu alpha beta (fun _ ↦ f₀) (bsmConstX4 alpha)
    (z, u₀, u₁, u₂, u₃) (differentiableAt_const _) hf0]
  simp only [bsmConstX4_xi, bsmConstX4_eta, Matrix.cons_val_zero, Matrix.cons_val_one, hp1, hp2,
    h0, h2, h1, h0_2, h2_2, h1_01 0 0 (by decide), h1_01 0 1 (by decide),
    h1_01 1 1 (by decide), deriv_const', spatialPartial_const, spatialPartial2_const,
    Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero]
  ring

/-- Additional symmetry `X₅` for constant volatility `f(y) = f₀`. -/
theorem isScalarPde3SymmetryOn_bsmConstX5 (r ρ m mu alpha beta f₀ : ℝ) :
    IsScalarPde3SymmetryOn (bsmGeneralDomain (fun _ ↦ f₀)) (bsmConstX5 r ρ alpha beta f₀)
      (bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ hsym hH
  obtain ⟨hx, hf0⟩ := mem_bsmGeneralDomain_iff.mp hΩ
  let ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun w ↦ ![f₀ ^ 2 * (ρ ^ 2 + alpha * w 2) * w 0, f₀ * ρ * beta, 0]
  let c : (Fin 3 → ℝ) → ℝ :=
    fun w ↦ (1 / 2 : ℝ) * alpha * (w 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (w 0))
  have hc2 : ContDiffAt ℝ 2 c z :=
    (contDiffAt_const.mul (((cd2_coord 2 z).mul contDiffAt_const).add
      (contDiffAt_const.mul ((cd2_coord 0 z).log hx.ne'))))
  have hξ2 : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w k) z := fun k ↦ by
    fin_cases k
    · exact (contDiffAt_const.mul (contDiffAt_const.add
        (contDiffAt_const.mul (cd2_coord 2 z)))).mul (cd2_coord 0 z)
    · exact contDiffAt_const
    · exact contDiffAt_const
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval (bsmConstX5 r ρ alpha beta f₀) (ξ₀ := ξ₀) (c := c)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [c]) z u₀ u₁ u₂ hc2 hξ2
  have hdc_d : ∀ (q : Fin 3 → ℝ), 0 < q 0 → ∀ i : Fin 3, HasSpatialDerivAt i c
      ((if i = 0 then alpha * (q 0)⁻¹ else 0) +
        if i = 2 then (1 / 2 : ℝ) * alpha * (f₀ ^ 2 - 2 * r) else 0) q := fun q hq0 i ↦ by
    have hlog := (hasDeriv_coord i 0 q).log hq0.ne'
    refine (((((hasDeriv_coord i 2 q).mul
      (hasSpatialDerivAt_const i (f₀ ^ 2 - 2 * r) q)).add
      (hlog.const_mul 2)).const_mul ((1 / 2 : ℝ) * alpha))).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte]
    all_goals (rw [one_div]; ring)
  have hc1 : ∀ i : Fin 3, spatialPartial i c z =
      (if i = 0 then alpha * (z 0)⁻¹ else 0) +
        if i = 2 then (1 / 2 : ℝ) * alpha * (f₀ ^ 2 - 2 * r) else 0 := fun i ↦
    (hdc_d z hx i).spatialPartial_eq
  have hc2_00 : spatialPartial 0 (spatialPartial 0 c) z = -alpha * ((z 0) ^ 2)⁻¹ :=
    spatialPartial_eq_of_forall_mem isOpen_pos0 hx (fun q hq ↦ hdc_d q hq 0)
      (by simp only [↓reduceIte, Fin.reduceEq, add_zero]
          refine ((hasSpatialDerivAt_coord_self 0 z).comp_real (hasDerivAt_inv hx.ne')
            |>.const_mul alpha).congr_deriv ?_; ring)
  have hc2_1 : ∀ i : Fin 3, spatialPartial i (spatialPartial 1 c) z = 0 := fun i ↦
    spatialPartial_eq_of_forall_mem isOpen_pos0 hx (fun q hq ↦ hdc_d q hq 1)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero]; exact hasSpatialDerivAt_const i 0 z)
  have hdξ0 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 0)
      ((if i = 0 then f₀ ^ 2 * (ρ ^ 2 + alpha * q 2) else 0) +
        if i = 2 then f₀ ^ 2 * alpha * q 0 else 0) q := fun q i ↦ by
    refine (((((hasSpatialDerivAt_const i (ρ ^ 2) q).add
      ((hasDeriv_coord i 2 q).const_mul alpha)).const_mul
      (f₀ ^ 2)).mul (hasDeriv_coord i 0 q))).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;> ring
  have hξ0_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 0) z =
      (if i = 0 then f₀ ^ 2 * (ρ ^ 2 + alpha * z 2) else 0) +
        if i = 2 then f₀ ^ 2 * alpha * z 0 else 0 := fun i ↦ (hdξ0 z i).spatialPartial_eq
  have hξ0_00 : spatialPartial 0 (spatialPartial 0 (fun w ↦ ξ₀ w 0)) z = 0 :=
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdξ0 q 0)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero]
          exact hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
  have hξ0_01 : spatialPartial 0 (spatialPartial 1 (fun w ↦ ξ₀ w 0)) z = 0 :=
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdξ0 q 1)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero]; exact hasSpatialDerivAt_const 0 0 z)
  have hξ0_11 : spatialPartial 1 (spatialPartial 1 (fun w ↦ ξ₀ w 0)) z = 0 :=
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdξ0 q 1)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero]; exact hasSpatialDerivAt_const 1 0 z)
  have hξ1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 1) z = 0 := fun i ↦
    spatialPartial_const i _ z
  have hξ2 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 2) z = 0 := fun i ↦
    spatialPartial_const i 0 z
  have hξ1_2 : ∀ i j : Fin 3, spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 1)) z = 0 :=
    fun i j ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial
      (fun q _ ↦ hasSpatialDerivAt_const j _ q) (hasSpatialDerivAt_const i 0 z)
  have hξ2_2 : ∀ i j : Fin 3, spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 2)) z = 0 :=
    fun i j ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial
      (fun q _ ↦ hasSpatialDerivAt_const j 0 q) (hasSpatialDerivAt_const i 0 z)
  rw [prolong3Action_bsmPde r ρ m mu alpha beta (fun _ ↦ f₀) (bsmConstX5 r ρ alpha beta f₀)
    (z, u₀, u₁, u₂, u₃) (differentiableAt_const _) hf0]
  simp only [bsmConstX5_xi, bsmConstX5_eta, Matrix.cons_val_zero, Matrix.cons_val_one, hp1, hp2,
    hc1, hc2_00, hc2_1, hξ0_1, hξ0_00, hξ0_01, hξ0_11, hξ1, hξ2, hξ1_2, hξ2_2, deriv_const',
    ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, sub_zero, add_zero]
  have hsym01 : u₂ 0 1 = u₂ 1 0 := (isSymmJet3_iff.mp hsym).1 0 1
  have hH' : (1 / 2 : ℝ) * f₀ ^ 2 * (z 0) ^ 2 * u₂ 0 0 +
      ρ * beta * z 0 * f₀ * u₂ 0 1 + (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
      r * z 0 * u₁ 0 + (alpha * (m - z 1) - beta * ρ * (mu - r) / f₀) * u₁ 1 -
      r * u₀ + u₁ 2 = 0 := by
    simpa only [bsmPde_def] using hH
  dsimp only [c]
  have hx0 : z 0 ≠ 0 := hx.ne'
  trans ((1 / 2 : ℝ) * alpha * (z 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (z 0))) *
      ((1 / 2 : ℝ) * f₀ ^ 2 * (z 0) ^ 2 * u₂ 0 0 + ρ * beta * z 0 * f₀ * u₂ 0 1 +
        (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 + r * z 0 * u₁ 0 +
        (alpha * (m - z 1) - beta * ρ * (mu - r) / f₀) * u₁ 1 - r * u₀ + u₁ 2)
  · rw [hsym01]; field_simp [hx0, hf0]; ring
  · rw [hH', mul_zero]

/-- Additional symmetry `X₆` for constant volatility `f(y) = f₀`. -/
theorem isScalarPde3SymmetryOn_bsmConstX6 (r ρ m mu alpha beta f₀ : ℝ) :
    IsScalarPde3SymmetryOn (bsmGeneralDomain (fun _ ↦ f₀)) (bsmConstX6 r ρ m mu alpha beta f₀)
      (bsmPde r ρ m mu alpha beta (fun _ ↦ f₀)) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro z u₀ u₁ u₂ u₃ hΩ hsym hH
  obtain ⟨_, hf0⟩ := mem_bsmGeneralDomain_iff.mp hΩ
  let ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun w ↦ ![2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * w 2) * w 0,
              beta ^ 2 * f₀ * Real.exp (alpha * w 2), 0]
  let c : (Fin 3 → ℝ) → ℝ :=
    fun w ↦ -2 * Real.exp (alpha * w 2) * (alpha * f₀ * (m - w 1) + beta * ρ * (r - mu))
  have hc2 : ContDiffAt ℝ 2 c z :=
    (contDiffAt_const.mul (cd2_exp_mul_t alpha z)).mul
      ((contDiffAt_const.mul (contDiffAt_const.sub (cd2_coord 1 z))).add contDiffAt_const)
  have hξ2 : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun w ↦ ξ₀ w k) z := fun k ↦ by
    fin_cases k
    · exact (contDiffAt_const.mul (cd2_exp_mul_t alpha z)).mul (cd2_coord 0 z)
    · exact contDiffAt_const.mul (cd2_exp_mul_t alpha z)
    · exact contDiffAt_const
  obtain ⟨hp1, hp2⟩ := prolong_linear_eval (bsmConstX6 r ρ m mu alpha beta f₀) (ξ₀ := ξ₀) (c := c)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [c]) z u₀ u₁ u₂ hc2 hξ2
  have hdc_d : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i c
      ((if i = 1 then 2 * alpha * f₀ * Real.exp (alpha * q 2) else 0) +
        if i = 2 then -2 * alpha * Real.exp (alpha * q 2) *
          (alpha * f₀ * (m - q 1) + beta * ρ * (r - mu)) else 0) q := fun q i ↦ by
    have hy := (((hasSpatialDerivAt_const i m q).sub (hasDeriv_coord i 1 q)).const_mul
      (alpha * f₀)).add (hasSpatialDerivAt_const i (beta * ρ * (r - mu)) q)
    refine (((hasSpatialDerivAt_exp_mul_t alpha i q).const_mul (-2)).mul hy).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;> ring
  have hc1 : ∀ i : Fin 3, spatialPartial i c z =
      (if i = 1 then 2 * alpha * f₀ * Real.exp (alpha * z 2) else 0) +
        if i = 2 then -2 * alpha * Real.exp (alpha * z 2) *
          (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)) else 0 := fun i ↦
    (hdc_d z i).spatialPartial_eq
  have hc2_0 : ∀ i : Fin 3, spatialPartial i (spatialPartial 0 c) z = 0 := fun i ↦
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdc_d q 0)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero]; exact hasSpatialDerivAt_const i 0 z)
  have hc2_1 : ∀ i : Fin 3, i ≠ 2 → spatialPartial i (spatialPartial 1 c) z = 0 := fun i hi ↦
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdc_d q 1)
      (by simp only [Fin.reduceEq, ↓reduceIte, add_zero]
          exact hasSpatialDerivAt_const_of_indep fun τ ↦ by simp [hi.symm])
  have hdξ0 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 0)
      ((if i = 0 then 2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * q 2) else 0) +
        if i = 2 then 2 * beta * f₀ ^ 2 * ρ * alpha * Real.exp (alpha * q 2) * q 0 else 0) q :=
    fun q i ↦ hasSpatialDerivAt_exp_mul_t_mul_x (2 * beta * f₀ ^ 2 * ρ) alpha i q
  have hdξ1 : ∀ (q : Fin 3 → ℝ) (i : Fin 3), HasSpatialDerivAt i (fun w ↦ ξ₀ w 1)
      (if i = 2 then beta ^ 2 * f₀ * alpha * Real.exp (alpha * q 2) else 0) q := fun q i ↦ by
    refine ((hasSpatialDerivAt_exp_mul_t alpha i q).const_mul (beta ^ 2 * f₀)).congr_deriv ?_
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte] <;> ring
  have hξ0_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 0) z =
      (if i = 0 then 2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * z 2) else 0) +
        if i = 2 then 2 * beta * f₀ ^ 2 * ρ * alpha * Real.exp (alpha * z 2) * z 0 else 0 :=
    fun i ↦ (hdξ0 z i).spatialPartial_eq
  have hξ1_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 1) z =
      if i = 2 then beta ^ 2 * f₀ * alpha * Real.exp (alpha * z 2) else 0 :=
    fun i ↦ (hdξ1 z i).spatialPartial_eq
  have hξ2_1 : ∀ i : Fin 3, spatialPartial i (fun w ↦ ξ₀ w 2) z = 0 := fun i ↦
    spatialPartial_const i 0 z
  have hξ0_01 : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 →
      spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 0)) z = 0 := fun i j hi hj ↦
    spatialPartial2_ite_indep2_eq_zero 0 (fun _ hii _ ↦ by simp [hii.symm]) hdξ0 hi hj
  have hξ1_01 : ∀ i j : Fin 3, j ≠ 2 →
      spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 1)) z = 0 := fun i j hj ↦
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdξ1 q j)
      (by simp only [hj, ↓reduceIte]; exact hasSpatialDerivAt_const i 0 z)
  have hξ2_2 : ∀ i j : Fin 3, spatialPartial i (spatialPartial j (fun w ↦ ξ₀ w 2)) z = 0 :=
    fun i j ↦ spatialPartial_eq_of_forall_mem isOpen_univ trivial
      (fun q _ ↦ hasSpatialDerivAt_const j 0 q) (hasSpatialDerivAt_const i 0 z)
  rw [prolong3Action_bsmPde r ρ m mu alpha beta (fun _ ↦ f₀) (bsmConstX6 r ρ m mu alpha beta f₀)
    (z, u₀, u₁, u₂, u₃) (differentiableAt_const _) hf0]
  simp only [bsmConstX6_xi, bsmConstX6_eta, Matrix.cons_val_zero, Matrix.cons_val_one, hp1, hp2,
    hc1, hc2_0, hc2_1 0 (by decide), hc2_1 1 (by decide), hξ0_1, hξ1_1, hξ2_1,
    hξ0_01 0 0 (by decide) (by decide), hξ0_01 0 1 (by decide) (by decide),
    hξ0_01 1 1 (by decide) (by decide),
    hξ1_01 0 0 (by decide), hξ1_01 0 1 (by decide), hξ1_01 1 1 (by decide), hξ2_2,
    deriv_const', ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul,
    sub_zero, add_zero]
  have hsym01 : u₂ 0 1 = u₂ 1 0 := (isSymmJet3_iff.mp hsym).1 0 1
  have hH' : (1 / 2 : ℝ) * f₀ ^ 2 * (z 0) ^ 2 * u₂ 0 0 +
      ρ * beta * z 0 * f₀ * u₂ 0 1 + (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 +
      r * z 0 * u₁ 0 + (alpha * (m - z 1) - beta * ρ * (mu - r) / f₀) * u₁ 1 -
      r * u₀ + u₁ 2 = 0 := by
    simpa only [bsmPde_def] using hH
  dsimp only [c]
  trans (-2 * Real.exp (alpha * z 2) * (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu))) *
      ((1 / 2 : ℝ) * f₀ ^ 2 * (z 0) ^ 2 * u₂ 0 0 + ρ * beta * z 0 * f₀ * u₂ 0 1 +
        (1 / 2 : ℝ) * beta ^ 2 * u₂ 1 1 + r * z 0 * u₁ 0 +
        (alpha * (m - z 1) - beta * ρ * (mu - r) / f₀) * u₁ 1 - r * u₀ + u₁ 2)
  · rw [hsym01]; field_simp [hf0]; ring
  · rw [hH', mul_zero]

end Papers.arxiv_2212_12476
