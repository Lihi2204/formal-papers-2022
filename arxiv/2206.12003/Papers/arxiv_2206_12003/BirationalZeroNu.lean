module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Smeenk, "Geometry of the discrete time
   Euler top and related 3-dimensional birational maps", arXiv:2206.12003 (v1),
   https://arxiv.org/abs/2206.12003. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12003.SquareRootMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birational Factorizations at Shifts `ν_i = 0` and `ν_i = ν`

This module formalizes the special-shift evaluations at `ν_i = 0` (degenerate cylinders `C_3` /
`C_1` and coordinate reflections `invZeroA`, `invZeroB`) and `ν_i = ν` (birational involutions
`invNuA` and repaired `invNuB`), their hyperboloid–cylinder identifications, their factorizations
of `discreteEulerTop`, and the concrete counterexample `printed_invNuB_counterexample`
documenting the `±δ` vs. `∓δ` sign discrepancy in Case (b).

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes Sections 4.4.1 (`ν_i = 0`) and 4.4.2 (`\label{The_case_nu}`, `ν_i = ν`) of
`Masterarbeit.tex` (`arXiv:2206.12003v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix TauCeti.Real

/-! ### Section 4.4.1: The case `ν_i = 0` -/

/-- Elliptic value `sn(0 / 2)² = 0` at `ν_i = 0`. -/
private lemma jacobiSn_zero_div_two_sq (k : ℝ) : jacobiSn k (0 / 2) ^ 2 = 0 := by
  simp [jacobiSn_zero]

/-- At `λ = 0` (Case (b), `ν_i = 0`), the pencil quadric degenerates to `cylinder1 δ F_1`. -/
theorem pencilQuadric_zero (δ : Fin 3 → ℝ) (F1 F3 : ℝ) :
    pencilQuadric δ F1 F3 0 = cylinder1 δ F1 := by
  ext x; simp only [mem_pencilQuadric_iff, mem_cylinder1_iff]; constructor <;> intro h <;> linarith

/-- Rescaled pencil equation for `λ ≠ 0`, whose `λ⁻¹ → 0` (`λ = ∞`, Case (a), `ν_i = 0`) limit
is `cylinder3 δ F_3`. -/
theorem mem_pencilQuadric_iff_inv {δ : Fin 3 → ℝ} {F1 F3 lam : ℝ} (hlam : lam ≠ 0)
    (x : Fin 3 → ℝ) :
    x ∈ pencilQuadric δ F1 F3 lam ↔
      lam⁻¹ * (δ 0 * δ 2 * x 1 ^ 2 - F1 * δ 0 * δ 1 * x 2 ^ 2 - (1 - F1)) +
        (δ 1 * δ 2 * x 0 ^ 2 - F3 * δ 0 * δ 2 * x 1 ^ 2 - (1 - F3)) = 0 := by
  rw [mem_pencilQuadric_iff]
  constructor
  · intro h
    have hmul : lam * (lam⁻¹ * (δ 0 * δ 2 * x 1 ^ 2 - F1 * δ 0 * δ 1 * x 2 ^ 2 - (1 - F1)) +
        (δ 1 * δ 2 * x 0 ^ 2 - F3 * δ 0 * δ 2 * x 1 ^ 2 - (1 - F3))) = 0 := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]; linear_combination h
    exact (mul_eq_zero.1 hmul).resolve_left hlam
  · intro h
    have hmul := congrArg (lam * ·) h
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul, mul_zero] at hmul
    linear_combination hmul

/-- Trivial Case (a) involution `ι^a_{(0, ±δ)}(x) = (x_0, x_1, -x_2)`. -/
def invZeroA (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, -x 2]
theorem invZeroA_def : invZeroA = fun x ↦ ![x 0, x 1, -x 2] := by rfl
theorem invZeroA_apply (x : Fin 3 → ℝ) : invZeroA x = ![x 0, x 1, -x 2] := by rfl
@[simp] theorem invZeroA_zero (x : Fin 3 → ℝ) : invZeroA x 0 = x 0 := by rfl
@[simp] theorem invZeroA_one (x : Fin 3 → ℝ) : invZeroA x 1 = x 1 := by rfl
@[simp] theorem invZeroA_two (x : Fin 3 → ℝ) : invZeroA x 2 = -x 2 := by rfl

/-- Trivial Case (b) involution `ι^b_{(0, ±δ)}(x) = (-x_0, x_1, x_2)`. -/
def invZeroB (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-x 0, x 1, x 2]
theorem invZeroB_def : invZeroB = fun x ↦ ![-x 0, x 1, x 2] := by rfl
theorem invZeroB_apply (x : Fin 3 → ℝ) : invZeroB x = ![-x 0, x 1, x 2] := by rfl
@[simp] theorem invZeroB_zero (x : Fin 3 → ℝ) : invZeroB x 0 = -x 0 := by rfl
@[simp] theorem invZeroB_one (x : Fin 3 → ℝ) : invZeroB x 1 = x 1 := by rfl
@[simp] theorem invZeroB_two (x : Fin 3 → ℝ) : invZeroB x 2 = x 2 := by rfl

/-- `invZeroA` is an involution on `ℝ^3`. -/
theorem invZeroA_involutive (x : Fin 3 → ℝ) : invZeroA (invZeroA x) = x := by
  ext i; fin_cases i <;> simp

/-- `invZeroB` is an involution on `ℝ^3`. -/
theorem invZeroB_involutive (x : Fin 3 → ℝ) : invZeroB (invZeroB x) = x := by
  ext i; fin_cases i <;> simp

/-- `invZeroA` preserves `cylinder1 δ F_1 ∩ cylinder3 δ F_3` and swaps `x` with `invZeroA x`
along the vertical generator `t ↦ x + t • (0, 0, 1)` of `cylinder3 δ F_3`. -/
theorem invZeroA_along_cylinder3_generator {δ x : Fin 3 → ℝ} {F1 F3 : ℝ}
    (hx : x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) :
    invZeroA x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3 ∧
    (∀ t : ℝ, x + t • ![0, 0, 1] ∈ cylinder3 δ F3) ∧
    invZeroA x = x + (-2 * x 2) • ![0, 0, 1] ∧
    (F1 * δ 0 * δ 1 ≠ 0 →
      ∀ t : ℝ, x + t • ![0, 0, 1] ∈ cylinder1 δ F1 ↔ t = 0 ∨ t = -2 * x 2) := by
  rcases hx with ⟨h1, h3⟩; rw [mem_cylinder1_iff] at h1; rw [mem_cylinder3_iff] at h3
  refine ⟨⟨by rw [mem_cylinder1_iff]; simpa [neg_sq] using h1,
    by rw [mem_cylinder3_iff]; simpa using h3⟩,
    fun t ↦ by rw [mem_cylinder3_iff]; simpa [Pi.add_apply] using h3,
    by ext i; fin_cases i <;> simp [Pi.add_apply]; ring, fun hne t ↦ ?_⟩
  rw [mem_cylinder1_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_one, cons_val, mul_zero,
    add_zero, mul_one]
  have hpoly : δ 0 * δ 2 * x 1 ^ 2 - F1 * δ 0 * δ 1 * (x 2 + t) ^ 2 - (1 - F1) =
      -(F1 * δ 0 * δ 1) * (t * (t + 2 * x 2)) := by linear_combination h1
  constructor
  · intro ht
    have hprod : -(F1 * δ 0 * δ 1) * (t * (t + 2 * x 2)) = 0 := by linarith
    have hz := (mul_eq_zero.1 hprod).resolve_left (neg_ne_zero.2 hne)
    rcases mul_eq_zero.1 hz with rfl | hsum
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> linarith

/-- `invZeroB` preserves `cylinder1 δ F_1 ∩ cylinder3 δ F_3` and swaps `x` with `invZeroB x`
along the horizontal generator `t ↦ x + t • (1, 0, 0)` of `cylinder1 δ F_1`. -/
theorem invZeroB_along_cylinder1_generator {δ x : Fin 3 → ℝ} {F1 F3 : ℝ}
    (hx : x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) :
    invZeroB x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3 ∧
    (∀ t : ℝ, x + t • ![1, 0, 0] ∈ cylinder1 δ F1) ∧
    invZeroB x = x + (-2 * x 0) • ![1, 0, 0] ∧
    (δ 1 * δ 2 ≠ 0 →
      ∀ t : ℝ, x + t • ![1, 0, 0] ∈ cylinder3 δ F3 ↔ t = 0 ∨ t = -2 * x 0) := by
  rcases hx with ⟨h1, h3⟩; rw [mem_cylinder1_iff] at h1; rw [mem_cylinder3_iff] at h3
  refine ⟨⟨by rw [mem_cylinder1_iff]; simpa using h1,
    by rw [mem_cylinder3_iff]; simpa [neg_sq] using h3⟩,
    fun t ↦ by rw [mem_cylinder1_iff]; simpa [Pi.add_apply] using h1,
    by ext i; fin_cases i <;> simp [Pi.add_apply]; ring, fun hne t ↦ ?_⟩
  rw [mem_cylinder3_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, mul_zero,
    add_zero, mul_one]
  have hpoly : δ 1 * δ 2 * (x 0 + t) ^ 2 - F3 * δ 0 * δ 2 * x 1 ^ 2 - (1 - F3) =
      (δ 1 * δ 2) * (t * (t + 2 * x 0)) := by linear_combination h3
  constructor
  · intro ht
    have hprod : (δ 1 * δ 2) * (t * (t + 2 * x 0)) = 0 := by linarith
    have hz := (mul_eq_zero.1 hprod).resolve_left hne
    rcases mul_eq_zero.1 hz with rfl | hsum
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> linarith

/-! ### Section 4.4.2: The case `ν_i = ν` -/

/-- Pencil parameter `λ = -(1 - F_3)⁻¹` at `ν_i = ν` in Case (a). -/
def lamNuA (F3 : ℝ) : ℝ := -(1 - F3)⁻¹
theorem lamNuA_def : lamNuA = fun F3 ↦ -(1 - F3)⁻¹ := by rfl
@[simp] theorem lamNuA_apply (F3 : ℝ) : lamNuA F3 = -(1 - F3)⁻¹ := by rfl

/-- Pencil parameter `λ = (1 - F_1) / F_3` at `ν_i = ν` in Case (b). -/
def lamNuB (F1 F3 : ℝ) : ℝ := (1 - F1) / F3
theorem lamNuB_def : lamNuB = fun F1 F3 ↦ (1 - F1) / F3 := by rfl
@[simp] theorem lamNuB_apply (F1 F3 : ℝ) : lamNuB F1 F3 = (1 - F1) / F3 := by rfl

/-- Derivation of `lamNuA` from `-((1 - F_1) / (1 - F_3)) ns²(ν / 2)` at `sn²(ν / 2) = 1 - F_1`. -/
theorem lamNuA_eq_of_sn_sq {F1 F3 : ℝ} (hF1 : F1 ≠ 1) (hF3 : F3 ≠ 1) :
    -((1 - F1) / (1 - F3)) * (1 - F1)⁻¹ = lamNuA F3 := by
  rw [lamNuA_apply]; field_simp [sub_ne_zero.2 hF1.symm, sub_ne_zero.2 hF3.symm]

/-- Derivation of `lamNuB` from `-((1 - F_1) / (1 - F_3)) sn²(ν / 2)` at
`sn²(ν / 2) = 1 - F_3⁻¹`. -/
theorem lamNuB_eq_of_sn_sq {F1 F3 : ℝ} (hF3_ne0 : F3 ≠ 0) (hF3_ne1 : F3 ≠ 1) :
    -((1 - F1) / (1 - F3)) * (1 - F3⁻¹) = lamNuB F1 F3 := by
  rw [lamNuB_apply]; field_simp [hF3_ne0, sub_ne_zero.2 hF3_ne1.symm]; ring

/-- Explicit hyperboloid coefficients `(A, B, C, D)` at `ν_i = ν` in Case (a). -/
theorem pencil_lamNuA_coeffs (δ : Fin 3 → ℝ) (F1 : ℝ) {F3 : ℝ} (hF3 : F3 ≠ 1) :
    pencilA δ (lamNuA F3) = -(1 / (1 - F3)) * δ 1 * δ 2 ∧
    pencilB δ F3 (lamNuA F3) = (1 / (1 - F3)) * δ 0 * δ 2 ∧
    pencilC δ F1 = -F1 * δ 0 * δ 1 ∧ pencilD F1 F3 (lamNuA F3) = F1 := by
  have h3 : 1 - F3 ≠ 0 := sub_ne_zero.2 hF3.symm
  refine ⟨by simp [pencilA_apply, lamNuA_apply], ?_, by simp [pencilC_apply], ?_⟩
  · simp only [pencilB_apply, lamNuA_apply]; field_simp [h3]; ring
  · simp only [pencilD_apply, lamNuA_apply]; field_simp [h3]; ring

/-- Explicit hyperboloid coefficients `(A, B, C, D)` at `ν_i = ν` in Case (b). -/
theorem pencil_lamNuB_coeffs (δ : Fin 3 → ℝ) (F1 : ℝ) {F3 : ℝ} (hF3 : F3 ≠ 0) :
    pencilA δ (lamNuB F1 F3) = (1 - F1) / F3 * δ 1 * δ 2 ∧
    pencilB δ F3 (lamNuB F1 F3) = F1 * δ 0 * δ 2 ∧
    pencilC δ F1 = -F1 * δ 0 * δ 1 ∧ pencilD F1 F3 (lamNuB F1 F3) = -((1 - F1) / F3) := by
  refine ⟨by simp [pencilA_apply, lamNuB_apply], ?_, by simp [pencilC_apply], ?_⟩
  · simp only [pencilB_apply, lamNuB_apply]; field_simp [hF3]; ring
  · simp only [pencilD_apply, lamNuB_apply]; field_simp [hF3]; ring

/-- Explicit positive square root `√(A B C D)` at `ν_i = ν` in Case (a). -/
theorem sqrt_prod_lamNuA {δ : Fin 3 → ℝ} {F1 F3 : ℝ}
    (hδ : HasStandardSigns δ) (hF1_pos : 0 < F1) (hF3_gt : 1 < F3) :
    Real.sqrt (pencilA δ (lamNuA F3) * pencilB δ F3 (lamNuA F3) *
        pencilC δ F1 * pencilD F1 F3 (lamNuA F3)) = (δ 0 * δ 1 * δ 2) * F1 / (F3 - 1) := by
  have ⟨_, _, _, hδprod⟩ := pair_signs_of_standardSigns hδ
  rcases pencil_lamNuA_coeffs δ F1 hF3_gt.ne' with ⟨hA, hB, hC, hD⟩
  have hS_nn : 0 ≤ (δ 0 * δ 1 * δ 2) * F1 / (F3 - 1) := by
    have : 0 < F3 - 1 := by linarith
    positivity
  have hsq : pencilA δ (lamNuA F3) * pencilB δ F3 (lamNuA F3) *
      pencilC δ F1 * pencilD F1 F3 (lamNuA F3) = ((δ 0 * δ 1 * δ 2) * F1 / (F3 - 1)) ^ 2 := by
    rw [hA, hB, hC, hD]; field_simp [show 1 - F3 ≠ 0 by linarith, show F3 - 1 ≠ 0 by linarith]; ring
  rw [hsq, Real.sqrt_sq hS_nn]

/-- Explicit positive square root `√(A B C D)` at `ν_i = ν` in Case (b). -/
theorem sqrt_prod_lamNuB {δ : Fin 3 → ℝ} {F1 F3 : ℝ}
    (hδ : HasStandardSigns δ) (hF1_pos : 0 < F1) (hF1_lt : F1 < 1) (hF3_pos : 0 < F3) :
    Real.sqrt (pencilA δ (lamNuB F1 F3) * pencilB δ F3 (lamNuB F1 F3) *
        pencilC δ F1 * pencilD F1 F3 (lamNuB F1 F3)) =
      (δ 0 * δ 1 * δ 2) * F1 * (1 - F1) / F3 := by
  have ⟨_, _, _, hδprod⟩ := pair_signs_of_standardSigns hδ
  rcases pencil_lamNuB_coeffs δ F1 hF3_pos.ne' with ⟨hA, hB, hC, hD⟩
  have hS_nn : 0 ≤ (δ 0 * δ 1 * δ 2) * F1 * (1 - F1) / F3 := by
    have : 0 < 1 - F1 := by linarith
    positivity
  have hsq : pencilA δ (lamNuB F1 F3) * pencilB δ F3 (lamNuB F1 F3) *
      pencilC δ F1 * pencilD F1 F3 (lamNuB F1 F3) =
      ((δ 0 * δ 1 * δ 2) * F1 * (1 - F1) / F3) ^ 2 := by
    rw [hA, hB, hC, hD]; field_simp [hF3_pos.ne']
  rw [hsq, Real.sqrt_sq hS_nn]

/-- Case (a) birational involution `ι^a_{(ν, δ)}(x) = (f(x, δ)_0, f(x, δ)_1, -f(x, δ)_2)`. -/
def invNuA (δ x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![discreteEulerTop δ x 0, discreteEulerTop δ x 1, -discreteEulerTop δ x 2]
theorem invNuA_def : invNuA = fun δ x ↦
    ![discreteEulerTop δ x 0, discreteEulerTop δ x 1, -discreteEulerTop δ x 2] := by rfl
theorem invNuA_apply (δ x : Fin 3 → ℝ) : invNuA δ x =
    ![discreteEulerTop δ x 0, discreteEulerTop δ x 1, -discreteEulerTop δ x 2] := by rfl
theorem invNuA_zero (δ x : Fin 3 → ℝ) : invNuA δ x 0 = discreteEulerTop δ x 0 := by rfl
theorem invNuA_one (δ x : Fin 3 → ℝ) : invNuA δ x 1 = discreteEulerTop δ x 1 := by rfl
theorem invNuA_two (δ x : Fin 3 → ℝ) : invNuA δ x 2 = -discreteEulerTop δ x 2 := by rfl

/-- Repaired Case (b) birational involution
`ι^b_{(ν, δ)}(x) = (-f(x, -δ)_0, f(x, -δ)_1, f(x, -δ)_2)`. -/
def invNuB (δ x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-discreteEulerTop (-δ) x 0, discreteEulerTop (-δ) x 1, discreteEulerTop (-δ) x 2]
theorem invNuB_def : invNuB = fun δ x ↦
    ![-discreteEulerTop (-δ) x 0, discreteEulerTop (-δ) x 1, discreteEulerTop (-δ) x 2] := by rfl
theorem invNuB_apply (δ x : Fin 3 → ℝ) : invNuB δ x =
    ![-discreteEulerTop (-δ) x 0, discreteEulerTop (-δ) x 1, discreteEulerTop (-δ) x 2] := by rfl
theorem invNuB_zero (δ x : Fin 3 → ℝ) : invNuB δ x 0 = -discreteEulerTop (-δ) x 0 := by rfl
theorem invNuB_one (δ x : Fin 3 → ℝ) : invNuB δ x 1 = discreteEulerTop (-δ) x 1 := by rfl
theorem invNuB_two (δ x : Fin 3 → ℝ) : invNuB δ x 2 = discreteEulerTop (-δ) x 2 := by rfl

private theorem hypCylInvolution_lamNuA_core {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x) (hD : 0 < detDenom δ x) :
    let F1 := conservedF1 δ x; let F2 := conservedF2 δ x; let F3 := conservedF3 δ x
    let lam := lamNuA F3; let S := (δ 0 * δ 1 * δ 2) * F1 / (F3 - 1)
    hypCylInvolution (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
      (-F2 * δ 1 * δ 2) (δ 0 * δ 1) x = invNuA δ x := by
  intro F1 F2 F3 lam S
  have ⟨hd0, hd2, hF1_pos, _, _, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hδ0 : δ 0 ≠ 0 := left_ne_zero_of_mul h02.ne'
  have hδ1 : δ 1 ≠ 0 := left_ne_zero_of_mul h12.ne
  have hδ2 : δ 2 ≠ 0 := right_ne_zero_of_mul h12.ne
  rcases pencil_lamNuA_coeffs δ F1 (F3 := F3) hF3.ne' with ⟨hA, hB, hC, hD'⟩
  have h13 : 1 - F3 ≠ 0 := by linarith
  have h31 : F3 - 1 ≠ 0 := by linarith
  have hA_neg : pencilA δ lam < 0 := by
    rw [show pencilA δ lam = pencilA δ (lamNuA F3) from rfl, hA]
    have : 1 / (1 - F3) < 0 := div_neg_of_pos_of_neg one_pos (by linarith); nlinarith
  have hB_neg : pencilB δ F3 lam < 0 := by
    rw [show pencilB δ F3 lam = pencilB δ F3 (lamNuA F3) from rfl, hB]
    have : 1 / (1 - F3) < 0 := div_neg_of_pos_of_neg one_pos (by linarith); nlinarith
  have hD_pos : 0 < pencilD F1 F3 lam := by
    rw [show pencilD F1 F3 lam = pencilD F1 F3 (lamNuA F3) from rfl, hD']; exact hF1_pos
  have hyC : invNuA δ x ∈ cylinder2 δ F2 := by
    rw [mem_cylinder2_iff]
    simpa [invNuA_zero, invNuA_two, neg_sq] using (mem_cylinder2_iff δ F2 _).1
      (discreteEulerTop_mem_cylinder2 (mem_cylinder2_of_conserved hd0.ne') hD.ne')
  have hyx2 : invNuA δ x 2 ≠ x 2 := by
    have hpos := x2_mul_discreteEulerTop_pos_of_caseA h02 h12 h01 h1 hF2 hD
    intro heq; rw [invNuA_two] at heq
    have : x 2 * (-discreteEulerTop δ x 2) = x 2 ^ 2 := by rw [heq]; ring
    nlinarith [sq_nonneg (x 2)]
  refine caseA_hyp_eq h12 h01 h1 hF2 hA_neg hB_neg hD_pos hyC hyx2 ?_
  set A := pencilA δ lam; set B := pencilB δ F3 lam; set C := pencilC δ F1
  set w : Fin 3 → ℝ :=
    ![-δ 0 * δ 1 * x 0 * x 2 - δ 0 * x 1, -δ 0 * δ 1 * x 1 * x 2 - δ 1 * x 0,
      1 - δ 0 * δ 1 * x 2 ^ 2]
  have hSA : S / A = δ 0 * F1 := by
    dsimp only [S]; rw [hA]
    field_simp [h13, h31, hδ1, hδ2]; ring
  have hSB : S / B = -δ 1 * F1 := by
    dsimp only [S]; rw [hB]
    field_simp [h13, h31, hδ0, hδ2]; ring
  have hAB_sum : A * x 0 ^ 2 + B * x 1 ^ 2 = -F1 * (1 - δ 0 * δ 1 * x 2 ^ 2) := by
    rw [hA, hB]
    set q0 := 1 - δ 1 * δ 2 * x 0 ^ 2
    set q1 := 1 - δ 0 * δ 2 * x 1 ^ 2
    set q2 := 1 - δ 0 * δ 1 * x 2 ^ 2
    have hF1d : F1 = q1 / q2 := by simp only [F1, conservedF1_apply, q1, q2]; ring
    have hF3d : F3 = q0 / q1 := by simp only [F3, conservedF3_apply, q0, q1]; ring
    have hq10 : q1 - q0 ≠ 0 := by
      have h13' : 1 - q0 / q1 ≠ 0 := hF3d ▸ h13
      intro h0; exact h13' (by rw [sub_eq_zero, eq_div_iff h1.ne']; linarith)
    have h1mF3 : 1 - F3 = (q1 - q0) / q1 := by rw [hF3d]; field_simp [h1.ne']
    rw [h1mF3, hF1d]; field_simp [h1.ne', hd2.ne', hq10]; simp only [q0, q1]; ring
  have hdir_eq : dirVec A B C S x = (A * B * F1) • w := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, dirVec_zero, Pi.smul_apply, smul_eq_mul, w,
        cons_val_zero]
      rw [← mul_div_cancel₀ S hA_neg.ne, hSA, hC]; ring
    · simp only [Fin.mk_one, Fin.isValue, dirVec_one, Pi.smul_apply, smul_eq_mul, w, cons_val_one,
        cons_val_zero]
      rw [← mul_div_cancel₀ S hB_neg.ne, hSB, hC]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, dirVec_two, Pi.smul_apply, smul_eq_mul, w, cons_val]
      rw [hAB_sum]; ring
  have hu_eq : invNuA δ x - x = (-2 * (x 2 + δ 2 * x 0 * x 1) / detDenom δ x) • w := by
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.sub_apply,
          invNuA_zero, invNuA_one, invNuA_two, discreteEulerTop_zero, discreteEulerTop_one,
          discreteEulerTop_two, Pi.smul_apply, smul_eq_mul, w, cons_val_zero, cons_val_one,
          cons_val]
        field_simp [hD.ne']; simp only [detDenom_apply]; ring
  rw [hdir_eq, hu_eq, map_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero, smul_zero]

/-- On Case (a) points, the hyperboloid–cylinder involution at `ν_i = ν` with `+√(A B C D)`
simplifies to `invNuA δ`. -/
theorem hypCylInvolution_lamNuA_pos {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x) :
    let lam := lamNuA (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution A B C (Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invNuA δ x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, _, _, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  rw [sqrt_prod_lamNuA hδ hF1_pos hF3]
  exact hypCylInvolution_lamNuA_core h02 h12 h01 h1 hF2 hF3 (detDenom_pos_of_standardSigns hδ h1)

/-- On Case (a) points, the hyperboloid–cylinder involution at `ν_i = ν` with `-√(A B C D)`
simplifies to `invNuA (-δ)`. -/
theorem hypCylInvolution_lamNuA_neg {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x) :
    let lam := lamNuA (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution A B C (-Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invNuA (-δ) x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, _, _, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  rw [sqrt_prod_lamNuA hδ hF1_pos hF3]
  have hcore := hypCylInvolution_lamNuA_core (δ := -δ) (x := x)
    (by simpa using h02) (by simpa using h12) (by simpa using h01) (by simpa using h1)
    (by simpa [conservedF2_neg_delta] using hF2) (by simpa [conservedF3_neg_delta] using hF3)
    (detDenom_neg_pos_of_standardSigns hδ h1)
  have hA' : pencilA (-δ) lam = A := by simp [A, pencilA_apply]
  have hB' : pencilB (-δ) (conservedF3 δ x) lam = B := by simp [B, pencilB_apply]
  have hC' : pencilC (-δ) (conservedF1 δ x) = C := by simp [C, pencilC_apply]
  simpa only [conservedF1_neg_delta, conservedF2_neg_delta, conservedF3_neg_delta,
    show lamNuA (conservedF3 δ x) = lam from rfl, hA', hB', hC',
    Pi.neg_apply, neg_mul_neg, neg_mul, mul_neg, neg_neg, neg_div] using hcore

private theorem hypCylInvolution1_lamNuB_core {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1) (hD : 0 < detDenom (-δ) x) :
    let F1 := conservedF1 δ x; let F2 := conservedF2 δ x; let F3 := conservedF3 δ x
    let lam := lamNuB F1 F3; let S := (δ 0 * δ 1 * δ 2) * F1 * (1 - F1) / F3
    hypCylInvolution1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
      (-F2 * δ 1 * δ 2) (δ 0 * δ 1) x = invNuB δ x := by
  intro F1 F2 F3 lam S
  have ⟨hd0, hd2, hF1_pos, _, hF3_pos, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hδ0 : δ 0 ≠ 0 := left_ne_zero_of_mul h02.ne'
  have hδ1 : δ 1 ≠ 0 := left_ne_zero_of_mul h12.ne
  have hδ2 : δ 2 ≠ 0 := right_ne_zero_of_mul h12.ne
  rcases pencil_lamNuB_coeffs δ F1 (F3 := F3) hF3_pos.ne' with ⟨hA, hB, hC, hD'⟩
  have hA_neg : pencilA δ lam < 0 := by
    rw [show pencilA δ lam = pencilA δ (lamNuB F1 F3) from rfl, hA]
    have : 0 < (1 - F1) / F3 := div_pos (by linarith) hF3_pos; nlinarith
  have hB_pos : 0 < pencilB δ F3 lam := by
    rw [show pencilB δ F3 lam = pencilB δ F3 (lamNuB F1 F3) from rfl, hB]; nlinarith
  have hC_pos : 0 < pencilC δ F1 := by rw [pencilC_apply]; nlinarith
  have hD_neg : pencilD F1 F3 lam < 0 := by
    rw [show pencilD F1 F3 lam = pencilD F1 F3 (lamNuB F1 F3) from rfl, hD']
    have : 0 < (1 - F1) / F3 := div_pos (by linarith) hF3_pos; linarith
  have hyC : invNuB δ x ∈ cylinder2 δ F2 := by
    rw [mem_cylinder2_iff]
    have hm0 : x ∈ cylinder2 (-δ) F2 := by
      rw [mem_cylinder2_iff]; simpa [Pi.neg_apply, neg_mul_neg] using
        (mem_cylinder2_iff δ F2 x).1 (mem_cylinder2_of_conserved hd0.ne')
    simpa [invNuB_zero, invNuB_two, Pi.neg_apply, neg_mul_neg, neg_sq] using
      (mem_cylinder2_iff (-δ) F2 _).1 (discreteEulerTop_mem_cylinder2 hm0 hD.ne')
  have hyx0 : invNuB δ x 0 ≠ x 0 := by
    have hpos := x0_mul_discreteEulerTop_pos_of_caseB (δ := -δ) (x := x)
      (by simpa using h02) (by simpa using h12) (by simpa using h01) (by simpa using h1)
      (by simpa [conservedF2_neg_delta] using hF2) hD
    intro heq; rw [invNuB_zero] at heq
    have : x 0 * (-discreteEulerTop (-δ) x 0) = x 0 ^ 2 := by rw [heq]; ring
    nlinarith [sq_nonneg (x 0)]
  refine caseB_hyp1_eq h12 h01 h1 hF2 hA_neg hB_pos hD_neg hyC hyx0 ?_
  set A := pencilA δ lam; set B := pencilB δ F3 lam; set C := pencilC δ F1
  set w : Fin 3 → ℝ :=
    ![-(1 - δ 1 * δ 2 * x 0 ^ 2), δ 1 * δ 2 * x 0 * x 1 - δ 1 * x 2,
      δ 1 * δ 2 * x 0 * x 2 - δ 2 * x 1]
  have hSB : S / B = δ 1 * (1 - F1) / F3 := by
    dsimp only [S]; rw [hB]
    field_simp [show F1 ≠ 0 from hF1_pos.ne', show F3 ≠ 0 from hF3_pos.ne', hδ0, hδ2]
  have hSC : S / C = -δ 2 * (1 - F1) / F3 := by
    dsimp only [S]; rw [hC]
    field_simp [show F1 ≠ 0 from hF1_pos.ne', show F3 ≠ 0 from hF3_pos.ne', hδ0, hδ1]
  have hBC_sum : B * x 1 ^ 2 + C * x 2 ^ 2 = ((1 - F1) / F3) * (1 - δ 1 * δ 2 * x 0 ^ 2) := by
    rw [hB, hC]
    set q0 := 1 - δ 1 * δ 2 * x 0 ^ 2
    set q1 := 1 - δ 0 * δ 2 * x 1 ^ 2
    set q2 := 1 - δ 0 * δ 1 * x 2 ^ 2
    have hF1d : F1 = q1 / q2 := by simp only [F1, conservedF1_apply, q1, q2]; ring
    have hF3d : F3 = q0 / q1 := by simp only [F3, conservedF3_apply, q0, q1]; ring
    rw [hF1d, hF3d]; field_simp [hd0.ne', h1.ne', hd2.ne']; simp only [q1, q2]; ring
  have hdir_eq : dirVec1 A B C S x = (B * C * ((1 - F1) / F3)) • w := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, dirVec1_zero, Pi.smul_apply, smul_eq_mul, w,
        cons_val_zero]
      rw [hBC_sum]; ring
    · simp only [Fin.mk_one, Fin.isValue, dirVec1_one, Pi.smul_apply, smul_eq_mul, w, cons_val_one,
        cons_val_zero]
      rw [← mul_div_cancel₀ S hB_pos.ne', hSB, hA]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, dirVec1_two, Pi.smul_apply, smul_eq_mul, w, cons_val]
      rw [← mul_div_cancel₀ S hC_pos.ne', hSC, hA]; ring
  have hu_eq : invNuB δ x - x = (2 * (x 0 - δ 0 * x 1 * x 2) / detDenom (-δ) x) • w := by
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.sub_apply,
          invNuB_zero, invNuB_one, invNuB_two, discreteEulerTop_zero, discreteEulerTop_one,
          discreteEulerTop_two, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, w, cons_val_zero,
          cons_val_one, cons_val]
        field_simp [hD.ne']; simp only [detDenom_apply, Pi.neg_apply]; ring
  rw [hdir_eq, hu_eq, map_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero, smul_zero]

/-- On Case (b) points, the hyperboloid–cylinder involution (cyclic form) at `ν_i = ν` with
`+√(A B C D)` simplifies to the repaired map `invNuB δ`. -/
theorem hypCylInvolution1_lamNuB_pos {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1) :
    let lam := lamNuB (conservedF1 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution1 A B C (Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invNuB δ x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, _, hF3_pos, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  rw [sqrt_prod_lamNuB hδ hF1_pos hF1 hF3_pos]
  exact hypCylInvolution1_lamNuB_core h02 h12 h01 h1 hF1 hF2
    (detDenom_neg_pos_of_standardSigns hδ h1)

/-- On Case (b) points, the hyperboloid–cylinder involution (cyclic form) at `ν_i = ν` with
`-√(A B C D)` simplifies to `invNuB (-δ)`. -/
theorem hypCylInvolution1_lamNuB_neg {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1) :
    let lam := lamNuB (conservedF1 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution1 A B C (-Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invNuB (-δ) x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, _, hF3_pos, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  rw [sqrt_prod_lamNuB hδ hF1_pos hF1 hF3_pos]
  have hcore := hypCylInvolution1_lamNuB_core (δ := -δ) (x := x)
    (by simpa using h02) (by simpa using h12) (by simpa using h01) (by simpa using h1)
    (by simpa [conservedF1_neg_delta] using hF1) (by simpa [conservedF2_neg_delta] using hF2)
    (by simpa only [neg_neg] using detDenom_pos_of_standardSigns hδ h1)
  have hA' : pencilA (-δ) lam = A := by simp [A, pencilA_apply]
  have hB' : pencilB (-δ) (conservedF3 δ x) lam = B := by simp [B, pencilB_apply]
  have hC' : pencilC (-δ) (conservedF1 δ x) = C := by simp [C, pencilC_apply]
  simpa only [conservedF1_neg_delta, conservedF2_neg_delta, conservedF3_neg_delta,
    show lamNuB (conservedF1 δ x) (conservedF3 δ x) = lam from rfl, hA', hB', hC',
    Pi.neg_apply, neg_mul_neg, neg_mul, mul_neg, neg_neg, neg_div] using hcore

/-- Concrete Case (b) counterexample documenting the sign discrepancy in the printed Case (b)
involution at `ν_i = ν`: at `δ = (-1, 1, -1)` and `x = (4/3, 3/5, 3/4)`, the printed formula
`(-f(x, δ)_0, f(x, δ)_1, f(x, δ)_2)` differs from `hypCylInvolution1 A B C (+√(A B C D)) α β x`
and fails `invZeroB ∘ ι^b_{printed, -δ} = f(·, δ)`. -/
theorem printed_invNuB_counterexample :
    let δ : Fin 3 → ℝ := ![-1, 1, -1]; let x : Fin 3 → ℝ := ![4 / 3, 3 / 5, 3 / 4]
    let lam := lamNuB (conservedF1 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    let invPrinted (d y : Fin 3 → ℝ) : Fin 3 → ℝ :=
      ![-discreteEulerTop d y 0, discreteEulerTop d y 1, discreteEulerTop d y 2]
    HasStandardSigns δ ∧ 0 < 1 - δ 0 * δ 2 * x 1 ^ 2 ∧
    conservedF1 δ x < 1 ∧ conservedF2 δ x < 1 ∧
    hypCylInvolution1 A B C (Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invNuB δ x ∧
    hypCylInvolution1 A B C (Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x ≠ invPrinted δ x ∧
    invZeroB (invPrinted (-δ) x) ≠ discreteEulerTop δ x := by
  intro δ x lam A B C D invPrinted
  have hδ : HasStandardSigns δ := by
    simp only [hasStandardSigns_iff, δ, cons_val_zero, cons_val_one, cons_val]; norm_num
  have h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2 := by
    simp only [δ, x, cons_val_zero, cons_val_one, cons_val]; norm_num
  have hF1 : conservedF1 δ x < 1 := by
    simp only [conservedF1_apply, δ, x, cons_val_zero, cons_val_one, cons_val]; norm_num
  have hF2 : conservedF2 δ x < 1 := by
    simp only [conservedF2_apply, δ, x, cons_val_zero, cons_val_one, cons_val]; norm_num
  have hhyp := hypCylInvolution1_lamNuB_pos hδ h1 hF1 hF2
  have hne0 : discreteEulerTop (-δ) x 0 ≠ discreteEulerTop δ x 0 := by
    simp only [discreteEulerTop_zero, detDenom_apply, Pi.neg_apply, δ, x, cons_val_zero,
      cons_val_one, cons_val]; norm_num
  refine ⟨hδ, h1, hF1, hF2, hhyp, ?_, ?_⟩
  · rw [hhyp]; intro heq
    have h0 := congrFun heq 0; simp only [invNuB_zero, invPrinted, cons_val_zero] at h0
    exact hne0 (neg_inj.1 h0)
  · intro heq
    have h0 := congrFun heq 0; simp only [invZeroB_zero, invPrinted, cons_val_zero, neg_neg] at h0
    exact hne0 h0

/-- Case (a) birational factorization `invNuA (-δ) ∘ invZeroA = discreteEulerTop δ`. -/
theorem invNuA_neg_comp_invZeroA (δ x : Fin 3 → ℝ) :
    invNuA (-δ) (invZeroA x) = discreteEulerTop δ x := by
  rw [invNuA_apply, invZeroA_apply, discreteEulerTop_reflect_z, neg_neg]
  ext i; fin_cases i <;> simp

/-- Case (a) birational factorization `invZeroA ∘ invNuA δ = discreteEulerTop δ`. -/
theorem invZeroA_comp_invNuA (δ x : Fin 3 → ℝ) :
    invZeroA (invNuA δ x) = discreteEulerTop δ x := by
  ext i; fin_cases i <;> simp [invNuA_zero, invNuA_one, invNuA_two]

/-- Case (b) birational factorization `invNuB δ ∘ invZeroB = discreteEulerTop δ`. -/
theorem invNuB_comp_invZeroB (δ x : Fin 3 → ℝ) :
    invNuB δ (invZeroB x) = discreteEulerTop δ x := by
  rw [invNuB_apply, invZeroB_apply, discreteEulerTop_reflect_x, neg_neg]
  ext i; fin_cases i <;> simp

/-- Case (b) birational factorization `invZeroB ∘ invNuB (-δ) = discreteEulerTop δ`. -/
theorem invZeroB_comp_invNuB_neg (δ x : Fin 3 → ℝ) :
    invZeroB (invNuB (-δ) x) = discreteEulerTop δ x := by
  ext i; fin_cases i <;> simp [invNuB_zero, invNuB_one, invNuB_two]

/-- Involutivity of `invNuA δ` wherever `detDenom δ x ≠ 0` and `detFactor δ x ≠ 0`. -/
theorem invNuA_involutive {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0) (hQ : detFactor δ x ≠ 0) :
    invNuA δ (invNuA δ x) = x := by
  rw [invNuA_apply, invNuA_apply, discreteEulerTop_reflect_z]
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cons_val_zero,
        cons_val_one, cons_val, neg_neg]
      exact congrFun (discreteEulerTop_neg_comp_of_detFactor hD hQ) _

/-- Involutivity of `invNuB δ` wherever `detDenom (-δ) x ≠ 0` and `detFactor (-δ) x ≠ 0`. -/
theorem invNuB_involutive {δ x : Fin 3 → ℝ} (hD : detDenom (-δ) x ≠ 0)
    (hQ : detFactor (-δ) x ≠ 0) : invNuB δ (invNuB δ x) = x := by
  rw [invNuB_apply, invNuB_apply, discreteEulerTop_reflect_x, neg_neg]
  have hinv := discreteEulerTop_neg_comp_of_detFactor hD hQ; rw [neg_neg] at hinv
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cons_val_zero,
        cons_val_one, cons_val, neg_neg]
      exact congrFun hinv _

end Papers.arxiv_2206_12003
