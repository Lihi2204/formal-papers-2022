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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birational Factorizations at Shifts `ν_i = 2 K_σ` and `ν_i = ν - 2 K_σ`

This module formalizes the special-shift evaluations at `ν_i = 2 K_σ` (degenerate cone through the
origin and antipodal involution `invTwoK`) and `ν_i = ν - 2 K_σ` (quarter-period shifted elliptic
evaluations, common pencil parameter `lamNuSubTwoK`, birational involutions `invNuSubTwoKA` and
`invNuSubTwoKB`, their hyperboloid–cylinder identifications, and their factorizations of
`discreteEulerTop`).

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes Sections 4.4.3 (`ν_i = 2 K_σ`) and 4.4.4 (`\label{Sec:The_case_2K_plus_nu}`,
`ν_i = ν - 2 K_σ`) of `Masterarbeit.tex` (`arXiv:2206.12003v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix TauCeti.Real

/-! ### Section 4.4.3: The case `ν_i = 2 K_σ` -/

/-- Elliptic value `sn(2 K(k) / 2)² = 1` at `ν_i = 2 K(k)`. -/
private lemma jacobiSn_two_legendreK_div_two_sq {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiSn k (2 * legendreK k / 2) ^ 2 = 1 := by
  rw [show 2 * legendreK k / 2 = legendreK k by ring, jacobiSn_legendreK hk, one_pow]

/-- Common pencil parameter `λ = -(1 - F_1) / (1 - F_3)` at `ν_i = 2 K_σ`. -/
def lamTwoK (F1 F3 : ℝ) : ℝ := -((1 - F1) / (1 - F3))
theorem lamTwoK_def : lamTwoK = fun F1 F3 ↦ -((1 - F1) / (1 - F3)) := by rfl
@[simp] theorem lamTwoK_apply (F1 F3 : ℝ) : lamTwoK F1 F3 = -((1 - F1) / (1 - F3)) := by rfl

/-- At `λ = lamTwoK F_1 F_3` (`F_3 ≠ 1`), `pencilQuadric` degenerates to the homogeneous cone
`-(1 - F_1) δ_2 δ_3 x_1² + (1 - F_1 F_3) δ_1 δ_3 x_2² - F_1 (1 - F_3) δ_1 δ_2 x_3² = 0`. -/
theorem pencilQuadric_lamTwoK_eq_cone (δ : Fin 3 → ℝ) (F1 : ℝ) {F3 : ℝ} (hF3 : F3 ≠ 1) :
    pencilQuadric δ F1 F3 (lamTwoK F1 F3) =
      quadric (-(1 - F1) * δ 1 * δ 2) ((1 - F1 * F3) * δ 0 * δ 2)
        (-F1 * (1 - F3) * δ 0 * δ 1) 0 := by
  have h3 : 1 - F3 ≠ 0 := sub_ne_zero.2 hF3.symm
  ext x; simp only [mem_pencilQuadric_iff, mem_quadric_iff, lamTwoK_apply, add_zero]
  constructor
  · intro h
    have hmul := congrArg ((1 - F3) * ·) h; rw [mul_zero] at hmul
    field_simp [h3] at hmul; linear_combination hmul
  · intro h
    have hmul : (1 - F3) * (-((1 - F1) / (1 - F3)) * δ 1 * δ 2 * x 0 ^ 2 +
        (1 - -((1 - F1) / (1 - F3)) * F3) * δ 0 * δ 2 * x 1 ^ 2 +
        -F1 * δ 0 * δ 1 * x 2 ^ 2 + (-(1 - F1) - -((1 - F1) / (1 - F3)) * (1 - F3))) = 0 := by
      field_simp [h3]; linear_combination h
    exact (mul_eq_zero.1 hmul).resolve_left h3

/-- Trivial antipodal involution `ι^σ_{(2 K_σ, ±δ)}(x) = -x`. -/
def invTwoK (x : Fin 3 → ℝ) : Fin 3 → ℝ := -x
theorem invTwoK_def : invTwoK = fun x ↦ -x := by rfl
theorem invTwoK_apply (x : Fin 3 → ℝ) : invTwoK x = -x := by rfl
@[simp] theorem invTwoK_zero (x : Fin 3 → ℝ) : invTwoK x 0 = -x 0 := by rfl
@[simp] theorem invTwoK_one (x : Fin 3 → ℝ) : invTwoK x 1 = -x 1 := by rfl
@[simp] theorem invTwoK_two (x : Fin 3 → ℝ) : invTwoK x 2 = -x 2 := by rfl

/-- `invTwoK` is an involution on `ℝ^3`. -/
theorem invTwoK_involutive (x : Fin 3 → ℝ) : invTwoK (invTwoK x) = x := by simp [invTwoK_apply]

/-- `invTwoK` preserves `cylinder1 δ F_1 ∩ cylinder3 δ F_3` and swaps `x` with `-x` along the
cone generator `t ↦ t • x` through the origin. -/
theorem invTwoK_along_cone_generator {δ x : Fin 3 → ℝ} {F1 F3 : ℝ}
    (hx : x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3) (hF3 : F3 ≠ 1) :
    invTwoK x ∈ cylinder1 δ F1 ∩ cylinder3 δ F3 ∧
    (∀ t : ℝ, t • x ∈ pencilQuadric δ F1 F3 (lamTwoK F1 F3)) ∧
    invTwoK x = (-1 : ℝ) • x ∧
    (∀ t : ℝ, t • x ∈ cylinder3 δ F3 ↔ t = 1 ∨ t = -1) := by
  rcases hx with ⟨h1, h3⟩
  have hxQ := cylinder1_inter_cylinder3_subset_pencilQuadric δ F1 F3 (lamTwoK F1 F3) ⟨h1, h3⟩
  rw [pencilQuadric_lamTwoK_eq_cone δ F1 hF3, mem_quadric_iff] at hxQ
  rw [mem_cylinder1_iff] at h1; rw [mem_cylinder3_iff] at h3
  refine ⟨⟨by rw [mem_cylinder1_iff]; simpa [neg_sq] using h1,
    by rw [mem_cylinder3_iff]; simpa [neg_sq] using h3⟩, fun t ↦ ?_, by simp [invTwoK_apply],
    fun t ↦ ?_⟩
  · rw [pencilQuadric_lamTwoK_eq_cone δ F1 hF3, mem_quadric_iff]
    simp only [Pi.smul_apply, smul_eq_mul, add_zero]; linear_combination t ^ 2 * hxQ
  · rw [mem_cylinder3_iff]; simp only [Pi.smul_apply, smul_eq_mul]
    have h13 : 1 - F3 ≠ 0 := sub_ne_zero.2 hF3.symm
    have hpoly : δ 1 * δ 2 * (t * x 0) ^ 2 - F3 * δ 0 * δ 2 * (t * x 1) ^ 2 - (1 - F3) =
        (1 - F3) * (t ^ 2 - 1) := by linear_combination t ^ 2 * h3
    constructor
    · intro ht
      exact sq_eq_one_iff.1 (sub_eq_zero.1 ((mul_eq_zero.1
        (show (1 - F3) * (t ^ 2 - 1) = 0 by linarith)).resolve_left h13))
    · rintro (rfl | rfl) <;> linarith

/-! ### Section 4.4.4: The case `ν_i = ν - 2 K_σ` -/

/-- Elliptic evaluation `sn((ν - 2 K(k)) / 2)² = F_2⁻¹` in Case (a). -/
theorem jacobiSn_nu_sub_two_legendreK_sq_caseA {k ν F1 F2 F3 : ℝ} (hk : k ^ 2 < 1)
    (hcn : jacobiCn k (ν / 2) ^ 2 = F1) (hdn : jacobiDn k (ν / 2) ^ 2 = F3⁻¹)
    (hF2 : F2 ≠ 0) (hprod : F1 * F2 * F3 = 1) :
    jacobiSn k ((ν - 2 * legendreK k) / 2) ^ 2 = F2⁻¹ := by
  rw [show (ν - 2 * legendreK k) / 2 = -legendreK k + ν / 2 by ring,
    JacobiElliptic.jacobiSn_neg_legendreK_add_sq hk (ν / 2), hcn, hdn, div_inv_eq_mul]
  field_simp [hF2]; linarith

/-- Elliptic evaluation `sn((ν - 2 K(k)) / 2)² = F_2` in Case (b). -/
theorem jacobiSn_nu_sub_two_legendreK_sq_caseB {k ν F1 F2 F3 : ℝ} (hk : k ^ 2 < 1)
    (hcn : jacobiCn k (ν / 2) ^ 2 = F3⁻¹) (hdn : jacobiDn k (ν / 2) ^ 2 = F1)
    (hF1 : F1 ≠ 0) (hF3 : F3 ≠ 0) (hprod : F1 * F2 * F3 = 1) :
    jacobiSn k ((ν - 2 * legendreK k) / 2) ^ 2 = F2 := by
  rw [show (ν - 2 * legendreK k) / 2 = -legendreK k + ν / 2 by ring,
    JacobiElliptic.jacobiSn_neg_legendreK_add_sq hk (ν / 2), hcn, hdn]
  field_simp [hF1, hF3]; linarith

/-- Common pencil parameter `λ = -((1 - F_1) / (1 - F_3) * F_2)` at `ν_i = ν - 2 K_σ`. -/
def lamNuSubTwoK (F1 F2 F3 : ℝ) : ℝ := -((1 - F1) / (1 - F3) * F2)
theorem lamNuSubTwoK_def : lamNuSubTwoK = fun F1 F2 F3 ↦ -((1 - F1) / (1 - F3) * F2) := by rfl
@[simp] theorem lamNuSubTwoK_apply (F1 F2 F3 : ℝ) :
    lamNuSubTwoK F1 F2 F3 = -((1 - F1) / (1 - F3) * F2) := by rfl

/-- Explicit hyperboloid coefficients `(A, B, C, D)` at `ν_i = ν - 2 K_σ` for both cases. -/
theorem pencil_lamNuSubTwoK_coeffs (δ : Fin 3 → ℝ) {F1 F2 F3 : ℝ}
    (hF3 : F3 ≠ 1) (hprod : F1 * F2 * F3 = 1) :
    pencilA δ (lamNuSubTwoK F1 F2 F3) = -((1 - F1) / (1 - F3)) * F2 * δ 1 * δ 2 ∧
    pencilB δ F3 (lamNuSubTwoK F1 F2 F3) = -F3 * ((1 - F2) / (1 - F3)) * δ 0 * δ 2 ∧
    pencilC δ F1 = -F1 * δ 0 * δ 1 ∧
    pencilD F1 F3 (lamNuSubTwoK F1 F2 F3) = -(1 - F1) * (1 - F2) := by
  have h3 : 1 - F3 ≠ 0 := sub_ne_zero.2 hF3.symm
  refine ⟨by simp only [pencilA_apply, lamNuSubTwoK_apply]; ring, ?_, by simp [pencilC_apply], ?_⟩
  · simp only [pencilB_apply, lamNuSubTwoK_apply]; field_simp [h3]
    linear_combination -δ 0 * δ 2 * hprod
  · simp only [pencilD_apply, lamNuSubTwoK_apply]; field_simp [h3]; ring

/-- Explicit positive square root `√(A B C D)` at `ν_i = ν - 2 K_a` in Case (a) (`F_2 > 1`). -/
theorem sqrt_prod_lamNuSubTwoK_caseA {δ : Fin 3 → ℝ} {F1 F2 F3 : ℝ}
    (hδ : HasStandardSigns δ) (hF1_lt : F1 < 1) (hF2_gt : 1 < F2) (hF3_gt : 1 < F3)
    (hprod : F1 * F2 * F3 = 1) :
    Real.sqrt (pencilA δ (lamNuSubTwoK F1 F2 F3) * pencilB δ F3 (lamNuSubTwoK F1 F2 F3) *
        pencilC δ F1 * pencilD F1 F3 (lamNuSubTwoK F1 F2 F3)) =
      (δ 0 * δ 1 * δ 2) * (1 - F1) * (F2 - 1) / (F3 - 1) := by
  have ⟨_, _, _, hδprod⟩ := pair_signs_of_standardSigns hδ
  rcases pencil_lamNuSubTwoK_coeffs δ hF3_gt.ne' hprod with ⟨hA, hB, hC, hD⟩
  have hS_nn : 0 ≤ (δ 0 * δ 1 * δ 2) * (1 - F1) * (F2 - 1) / (F3 - 1) := by
    have : 0 < 1 - F1 := by linarith
    have : 0 < F2 - 1 := by linarith
    have : 0 < F3 - 1 := by linarith
    positivity
  have hsq : pencilA δ (lamNuSubTwoK F1 F2 F3) * pencilB δ F3 (lamNuSubTwoK F1 F2 F3) *
      pencilC δ F1 * pencilD F1 F3 (lamNuSubTwoK F1 F2 F3) =
      ((δ 0 * δ 1 * δ 2) * (1 - F1) * (F2 - 1) / (F3 - 1)) ^ 2 := by
    rw [hA, hB, hC, hD]
    have hfac : -((1 - F1) / (1 - F3)) * F2 * δ 1 * δ 2 *
        (-F3 * ((1 - F2) / (1 - F3)) * δ 0 * δ 2) * (-F1 * δ 0 * δ 1) * (-(1 - F1) * (1 - F2)) =
        (F1 * F2 * F3) * ((δ 0 * δ 1 * δ 2) * (1 - F1) * (F2 - 1) / (F3 - 1)) ^ 2 := by
      field_simp [show 1 - F3 ≠ 0 by linarith, show F3 - 1 ≠ 0 by linarith]; ring
    rw [hfac, hprod, one_mul]
  rw [hsq, Real.sqrt_sq hS_nn]

/-- Explicit positive square root `√(A B C D)` at `ν_i = ν - 2 K_b` in Case (b) (`F_2 < 1`). -/
theorem sqrt_prod_lamNuSubTwoK_caseB {δ : Fin 3 → ℝ} {F1 F2 F3 : ℝ}
    (hδ : HasStandardSigns δ) (hF1_lt : F1 < 1) (hF2_lt : F2 < 1) (hF3_gt : 1 < F3)
    (hprod : F1 * F2 * F3 = 1) :
    Real.sqrt (pencilA δ (lamNuSubTwoK F1 F2 F3) * pencilB δ F3 (lamNuSubTwoK F1 F2 F3) *
        pencilC δ F1 * pencilD F1 F3 (lamNuSubTwoK F1 F2 F3)) =
      (δ 0 * δ 1 * δ 2) * (1 - F1) * (1 - F2) / (F3 - 1) := by
  have ⟨_, _, _, hδprod⟩ := pair_signs_of_standardSigns hδ
  rcases pencil_lamNuSubTwoK_coeffs δ hF3_gt.ne' hprod with ⟨hA, hB, hC, hD⟩
  have hS_nn : 0 ≤ (δ 0 * δ 1 * δ 2) * (1 - F1) * (1 - F2) / (F3 - 1) := by
    have : 0 < 1 - F1 := by linarith
    have : 0 < 1 - F2 := by linarith
    have : 0 < F3 - 1 := by linarith
    positivity
  have hsq : pencilA δ (lamNuSubTwoK F1 F2 F3) * pencilB δ F3 (lamNuSubTwoK F1 F2 F3) *
      pencilC δ F1 * pencilD F1 F3 (lamNuSubTwoK F1 F2 F3) =
      ((δ 0 * δ 1 * δ 2) * (1 - F1) * (1 - F2) / (F3 - 1)) ^ 2 := by
    rw [hA, hB, hC, hD]
    have hfac : -((1 - F1) / (1 - F3)) * F2 * δ 1 * δ 2 *
        (-F3 * ((1 - F2) / (1 - F3)) * δ 0 * δ 2) * (-F1 * δ 0 * δ 1) * (-(1 - F1) * (1 - F2)) =
        (F1 * F2 * F3) * ((δ 0 * δ 1 * δ 2) * (1 - F1) * (1 - F2) / (F3 - 1)) ^ 2 := by
      field_simp [show 1 - F3 ≠ 0 by linarith, show F3 - 1 ≠ 0 by linarith]; ring
    rw [hfac, hprod, one_mul]
  rw [hsq, Real.sqrt_sq hS_nn]

/-- Case (a) birational involution `ι^a_{(ν - 2 K_a, δ)}(x) = -f(x, -δ)`. -/
def invNuSubTwoKA (δ x : Fin 3 → ℝ) : Fin 3 → ℝ := -discreteEulerTop (-δ) x
theorem invNuSubTwoKA_def : invNuSubTwoKA = fun δ x ↦ -discreteEulerTop (-δ) x := by rfl
theorem invNuSubTwoKA_apply (δ x : Fin 3 → ℝ) : invNuSubTwoKA δ x = -discreteEulerTop (-δ) x := by
  rfl
theorem invNuSubTwoKA_zero (δ x : Fin 3 → ℝ) : invNuSubTwoKA δ x 0 = -discreteEulerTop (-δ) x 0 :=
  by rfl
theorem invNuSubTwoKA_one (δ x : Fin 3 → ℝ) : invNuSubTwoKA δ x 1 = -discreteEulerTop (-δ) x 1 :=
  by rfl
theorem invNuSubTwoKA_two (δ x : Fin 3 → ℝ) : invNuSubTwoKA δ x 2 = -discreteEulerTop (-δ) x 2 :=
  by rfl

/-- Case (b) birational involution `ι^b_{(ν - 2 K_b, δ)}(x) = -f(x, δ)`. -/
def invNuSubTwoKB (δ x : Fin 3 → ℝ) : Fin 3 → ℝ := -discreteEulerTop δ x
theorem invNuSubTwoKB_def : invNuSubTwoKB = fun δ x ↦ -discreteEulerTop δ x := by rfl
theorem invNuSubTwoKB_apply (δ x : Fin 3 → ℝ) : invNuSubTwoKB δ x = -discreteEulerTop δ x := by rfl
theorem invNuSubTwoKB_zero (δ x : Fin 3 → ℝ) : invNuSubTwoKB δ x 0 = -discreteEulerTop δ x 0 := by
  rfl
theorem invNuSubTwoKB_one (δ x : Fin 3 → ℝ) : invNuSubTwoKB δ x 1 = -discreteEulerTop δ x 1 := by
  rfl
theorem invNuSubTwoKB_two (δ x : Fin 3 → ℝ) : invNuSubTwoKB δ x 2 = -discreteEulerTop δ x 2 := by
  rfl

private theorem hypCylInvolution_lamNuSubTwoK_core {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x) (hD : 0 < detDenom (-δ) x) :
    let F1 := conservedF1 δ x; let F2 := conservedF2 δ x; let F3 := conservedF3 δ x
    let lam := lamNuSubTwoK F1 F2 F3; let S := (δ 0 * δ 1 * δ 2) * (1 - F1) * (F2 - 1) / (F3 - 1)
    hypCylInvolution (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
      (-F2 * δ 1 * δ 2) (δ 0 * δ 1) x = invNuSubTwoKA δ x := by
  intro F1 F2 F3 lam S
  have ⟨hd0, hd2, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hδ0 : δ 0 ≠ 0 := left_ne_zero_of_mul h02.ne'
  have hδ1 : δ 1 ≠ 0 := left_ne_zero_of_mul h12.ne
  have hδ2 : δ 2 ≠ 0 := right_ne_zero_of_mul h12.ne
  have hF1_lt : F1 < 1 := by nlinarith [mul_pos hF1_pos hF2_pos]
  rcases pencil_lamNuSubTwoK_coeffs δ (F1 := F1) (F2 := F2) (F3 := F3) hF3.ne' hprod with
    ⟨hA, hB, hC, hD'⟩
  have h13 : 1 - F3 ≠ 0 := by linarith
  have h31 : F3 - 1 ≠ 0 := by linarith
  have hA_neg : pencilA δ lam < 0 := by
    rw [show pencilA δ lam = pencilA δ (lamNuSubTwoK F1 F2 F3) from rfl, hA, mul_assoc (_ * _)]
    have hq : 0 < -((1 - F1) / (1 - F3)) :=
      neg_pos.2 (div_neg_of_pos_of_neg (by linarith) (by linarith))
    exact mul_neg_of_pos_of_neg (mul_pos hq hF2_pos) h12
  have hB_neg : pencilB δ F3 lam < 0 := by
    rw [show pencilB δ F3 lam = pencilB δ F3 (lamNuSubTwoK F1 F2 F3) from rfl, hB,
      mul_assoc (_ * _)]
    have hq : 0 < (1 - F2) / (1 - F3) := div_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.2 (by linarith)) hq) h02
  have hD_pos : 0 < pencilD F1 F3 lam := by
    rw [show pencilD F1 F3 lam = pencilD F1 F3 (lamNuSubTwoK F1 F2 F3) from rfl, hD']; nlinarith
  have hyC : invNuSubTwoKA δ x ∈ cylinder2 δ F2 := by
    rw [mem_cylinder2_iff]
    have hm0 : x ∈ cylinder2 (-δ) F2 := by
      rw [mem_cylinder2_iff]; simpa [Pi.neg_apply, neg_mul_neg] using
        (mem_cylinder2_iff δ F2 x).1 (mem_cylinder2_of_conserved hd0.ne')
    simpa [invNuSubTwoKA_zero, invNuSubTwoKA_two, Pi.neg_apply, neg_mul_neg, neg_sq] using
      (mem_cylinder2_iff (-δ) F2 _).1 (discreteEulerTop_mem_cylinder2 hm0 hD.ne')
  have hyx2 : invNuSubTwoKA δ x 2 ≠ x 2 := by
    have hpos := x2_mul_discreteEulerTop_pos_of_caseA (δ := -δ) (x := x)
      (by simpa using h02) (by simpa using h12) (by simpa using h01) (by simpa using h1)
      (by simpa [conservedF2_neg_delta] using hF2) hD
    intro heq; rw [invNuSubTwoKA_two] at heq
    have : x 2 * (-discreteEulerTop (-δ) x 2) = x 2 ^ 2 := by rw [heq]; ring
    nlinarith [sq_nonneg (x 2)]
  refine caseA_hyp_eq h12 h01 h1 hF2 hA_neg hB_neg hD_pos hyC hyx2 ?_
  set A := pencilA δ lam; set B := pencilB δ F3 lam; set C := pencilC δ F1
  set q0 := 1 - δ 1 * δ 2 * x 0 ^ 2
  set q1 := 1 - δ 0 * δ 2 * x 1 ^ 2
  set q2 := 1 - δ 0 * δ 1 * x 2 ^ 2
  set w : Fin 3 → ℝ :=
    ![-q0 * (x 0 - δ 0 * x 1 * x 2), -q1 * (x 1 - δ 1 * x 0 * x 2), -q2 * (x 2 - δ 2 * x 0 * x 1)]
  have hF1d : F1 = q1 / q2 := by simp only [F1, conservedF1_apply, q1, q2]; ring
  have hF2d : F2 = q2 / q0 := conservedF2_apply δ x
  have hF3d : F3 = q0 / q1 := by simp only [F3, conservedF3_apply, q0, q1]; ring
  have hq10 : q1 - q0 ≠ 0 := by
    have h13' : 1 - q0 / q1 ≠ 0 := hF3d ▸ h13
    intro h0; exact h13' (by rw [sub_eq_zero, eq_div_iff h1.ne']; linarith)
  have h1mF3 : 1 - F3 = (q1 - q0) / q1 := by rw [hF3d]; field_simp [h1.ne']
  have hSA : S / A = δ 0 * (F2 - 1) / F2 := by
    dsimp only [S]; rw [hA]
    field_simp [h13, h31, show 1 - F1 ≠ 0 by linarith, hF2_pos.ne', hδ1, hδ2]; ring
  have hSB : S / B = -δ 1 * (1 - F1) / F3 := by
    dsimp only [S]; rw [hB]
    field_simp [h13, h31, show 1 - F2 ≠ 0 by linarith, show F3 ≠ 0 by linarith, hδ0, hδ2]; ring
  have hAB_sum : A * x 0 ^ 2 + B * x 1 ^ 2 =
      δ 0 * δ 1 * (x 2 + δ 2 * x 0 * x 1) * (x 2 - δ 2 * x 0 * x 1) / q0 := by
    rw [hA, hB, h1mF3, hF1d, hF2d, hF3d]
    field_simp [hd0.ne', h1.ne', hd2.ne', hq10]; simp only [q0, q1, q2]; ring
  have hdir_eq : dirVec A B C S x =
      (A * B * δ 0 * δ 1 * (x 2 + δ 2 * x 0 * x 1) / (q0 * q2)) • w := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, dirVec_zero, Pi.smul_apply, smul_eq_mul, w,
        cons_val_zero]
      rw [← mul_div_cancel₀ S hA_neg.ne, hSA, hC, hF1d, hF2d]
      field_simp [hd0.ne', hd2.ne']; simp only [q0, q1, q2]; ring
    · simp only [Fin.mk_one, Fin.isValue, dirVec_one, Pi.smul_apply, smul_eq_mul, w, cons_val_one,
        cons_val_zero]
      rw [← mul_div_cancel₀ S hB_neg.ne, hSB, hC, hF1d, hF3d]
      field_simp [hd0.ne', h1.ne', hd2.ne']; simp only [q0, q1, q2]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, dirVec_two, Pi.smul_apply, smul_eq_mul, w, cons_val]
      rw [hAB_sum]; field_simp [hd0.ne', hd2.ne']
  have hu_eq : invNuSubTwoKA δ x - x = (2 / detDenom (-δ) x) • w := by
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.sub_apply,
          invNuSubTwoKA_zero, invNuSubTwoKA_one, invNuSubTwoKA_two, discreteEulerTop_zero,
          discreteEulerTop_one, discreteEulerTop_two, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, w,
          cons_val_zero, cons_val_one, cons_val]
        field_simp [hD.ne']; simp only [detDenom_apply, Pi.neg_apply, q0, q1, q2]; ring
  rw [hdir_eq, hu_eq, map_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero, smul_zero]

/-- On Case (a) points, the hyperboloid–cylinder involution at `ν_i = ν - 2 K_a` with
`+√(A B C D)` simplifies to `invNuSubTwoKA δ`. -/
theorem hypCylInvolution_lamNuSubTwoK_pos {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x) :
    let lam := lamNuSubTwoK (conservedF1 δ x) (conservedF2 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution A B C (Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invNuSubTwoKA δ x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hF1_lt : conservedF1 δ x < 1 := by nlinarith [mul_pos hF1_pos hF2_pos]
  rw [sqrt_prod_lamNuSubTwoK_caseA hδ hF1_lt hF2 hF3 hprod]
  exact hypCylInvolution_lamNuSubTwoK_core h02 h12 h01 h1 hF2 hF3
    (detDenom_neg_pos_of_standardSigns hδ h1)

/-- On Case (a) points, the hyperboloid–cylinder involution at `ν_i = ν - 2 K_a` with
`-√(A B C D)` simplifies to `invNuSubTwoKA (-δ)`. -/
theorem hypCylInvolution_lamNuSubTwoK_neg {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF2 : 1 < conservedF2 δ x) (hF3 : 1 < conservedF3 δ x) :
    let lam := lamNuSubTwoK (conservedF1 δ x) (conservedF2 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution A B C (-Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invNuSubTwoKA (-δ) x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hF1_lt : conservedF1 δ x < 1 := by nlinarith [mul_pos hF1_pos hF2_pos]
  rw [sqrt_prod_lamNuSubTwoK_caseA hδ hF1_lt hF2 hF3 hprod]
  have hcore := hypCylInvolution_lamNuSubTwoK_core (δ := -δ) (x := x)
    (by simpa using h02) (by simpa using h12) (by simpa using h01) (by simpa using h1)
    (by simpa [conservedF2_neg_delta] using hF2) (by simpa [conservedF3_neg_delta] using hF3)
    (by simpa only [neg_neg] using detDenom_pos_of_standardSigns hδ h1)
  have hA' : pencilA (-δ) lam = A := by simp [A, pencilA_apply]
  have hB' : pencilB (-δ) (conservedF3 δ x) lam = B := by simp [B, pencilB_apply]
  have hC' : pencilC (-δ) (conservedF1 δ x) = C := by simp [C, pencilC_apply]
  simpa only [conservedF1_neg_delta, conservedF2_neg_delta, conservedF3_neg_delta,
    show lamNuSubTwoK (conservedF1 δ x) (conservedF2 δ x) (conservedF3 δ x) = lam from rfl,
    hA', hB', hC', Pi.neg_apply, neg_mul_neg, neg_mul, mul_neg, neg_neg, neg_div] using hcore

private theorem hypCylInvolution1_lamNuSubTwoK_core {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1) (hD : 0 < detDenom δ x) :
    let F1 := conservedF1 δ x; let F2 := conservedF2 δ x; let F3 := conservedF3 δ x
    let lam := lamNuSubTwoK F1 F2 F3; let S := (δ 0 * δ 1 * δ 2) * (1 - F1) * (1 - F2) / (F3 - 1)
    hypCylInvolution1 (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) S
      (-F2 * δ 1 * δ 2) (δ 0 * δ 1) x = invNuSubTwoKB δ x := by
  intro F1 F2 F3 lam S
  have ⟨hd0, hd2, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hδ0 : δ 0 ≠ 0 := left_ne_zero_of_mul h02.ne'
  have hδ1 : δ 1 ≠ 0 := left_ne_zero_of_mul h12.ne
  have hδ2 : δ 2 ≠ 0 := right_ne_zero_of_mul h12.ne
  have hF3_gt := one_lt_F3_of_caseB hF1_pos hF1 hF2_pos hF2 hprod
  rcases pencil_lamNuSubTwoK_coeffs δ (F1 := F1) (F2 := F2) (F3 := F3) hF3_gt.ne' hprod with
    ⟨hA, hB, hC, hD'⟩
  have h13 : 1 - F3 ≠ 0 := by linarith
  have h31 : F3 - 1 ≠ 0 := by linarith
  have hA_neg : pencilA δ lam < 0 := by
    rw [show pencilA δ lam = pencilA δ (lamNuSubTwoK F1 F2 F3) from rfl, hA, mul_assoc (_ * _)]
    have hq : 0 < -((1 - F1) / (1 - F3)) :=
      neg_pos.2 (div_neg_of_pos_of_neg (by linarith) (by linarith))
    exact mul_neg_of_pos_of_neg (mul_pos hq hF2_pos) h12
  have hB_pos : 0 < pencilB δ F3 lam := by
    rw [show pencilB δ F3 lam = pencilB δ F3 (lamNuSubTwoK F1 F2 F3) from rfl, hB,
      mul_assoc (_ * _)]
    have hq : (1 - F2) / (1 - F3) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    exact mul_pos (mul_pos_of_neg_of_neg (neg_lt_zero.2 (by linarith)) hq) h02
  have hC_pos : 0 < pencilC δ F1 := by rw [pencilC_apply]; nlinarith
  have hD_neg : pencilD F1 F3 lam < 0 := by
    rw [show pencilD F1 F3 lam = pencilD F1 F3 (lamNuSubTwoK F1 F2 F3) from rfl, hD']; nlinarith
  have hyC : invNuSubTwoKB δ x ∈ cylinder2 δ F2 := by
    rw [mem_cylinder2_iff]
    simpa [invNuSubTwoKB_zero, invNuSubTwoKB_two, neg_sq] using (mem_cylinder2_iff δ F2 _).1
      (discreteEulerTop_mem_cylinder2 (mem_cylinder2_of_conserved hd0.ne') hD.ne')
  have hyx0 : invNuSubTwoKB δ x 0 ≠ x 0 := by
    have hpos := x0_mul_discreteEulerTop_pos_of_caseB h02 h12 h01 h1 hF2 hD
    intro heq; rw [invNuSubTwoKB_zero] at heq
    have : x 0 * (-discreteEulerTop δ x 0) = x 0 ^ 2 := by rw [heq]; ring
    nlinarith [sq_nonneg (x 0)]
  refine caseB_hyp1_eq h12 h01 h1 hF2 hA_neg hB_pos hD_neg hyC hyx0 ?_
  set A := pencilA δ lam; set B := pencilB δ F3 lam; set C := pencilC δ F1
  set q0 := 1 - δ 1 * δ 2 * x 0 ^ 2
  set q1 := 1 - δ 0 * δ 2 * x 1 ^ 2
  set q2 := 1 - δ 0 * δ 1 * x 2 ^ 2
  set w : Fin 3 → ℝ :=
    ![-q0 * (x 0 + δ 0 * x 1 * x 2), -q1 * (x 1 + δ 1 * x 0 * x 2), -q2 * (x 2 + δ 2 * x 0 * x 1)]
  have hF1d : F1 = q1 / q2 := by simp only [F1, conservedF1_apply, q1, q2]; ring
  have hF2d : F2 = q2 / q0 := conservedF2_apply δ x
  have hF3d : F3 = q0 / q1 := by simp only [F3, conservedF3_apply, q0, q1]; ring
  have hq01 : q0 - q1 ≠ 0 := by
    have h3 : 1 < q0 / q1 := hF3d ▸ hF3_gt
    rw [one_lt_div h1] at h3; linarith
  have hq10 : q1 - q0 ≠ 0 := fun h ↦ hq01 (by linarith)
  have h1mF3 : 1 - F3 = (q1 - q0) / q1 := by rw [hF3d]; field_simp [h1.ne']
  have hF3m1 : F3 - 1 = (q0 - q1) / q1 := by rw [hF3d]; field_simp [h1.ne']
  have hSB : S / B = δ 1 * (1 - F1) / F3 := by
    dsimp only [S]; rw [hB]
    field_simp [h13, h31, show 1 - F2 ≠ 0 by linarith, show F3 ≠ 0 by linarith, hδ0, hδ2]; ring
  have hSC : S / C = -δ 2 * (1 - F1) * (1 - F2) / (F1 * (F3 - 1)) := by
    dsimp only [S]; rw [hC]
    field_simp [h31, hF1_pos.ne', hδ0, hδ1]
  have hBC_sum : B * x 1 ^ 2 + C * x 2 ^ 2 =
      -δ 1 * δ 2 * (q2 - q1) * (x 0 - δ 0 * x 1 * x 2) * (x 0 + δ 0 * x 1 * x 2) /
        (q2 * (q0 - q1)) := by
    rw [hB, hC, h1mF3, hF1d, hF2d, hF3d]
    field_simp [hd0.ne', h1.ne', hd2.ne', hq01, hq10]; simp only [q0, q1, q2]; ring
  have hdir_eq : dirVec1 A B C S x =
      (-B * C * δ 1 * δ 2 * (q2 - q1) * (x 0 - δ 0 * x 1 * x 2) / (q0 * q2 * (q0 - q1))) • w := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, dirVec1_zero, Pi.smul_apply, smul_eq_mul, w,
        cons_val_zero]
      rw [hBC_sum]; field_simp [hd0.ne', hd2.ne', hq01]
    · simp only [Fin.mk_one, Fin.isValue, dirVec1_one, Pi.smul_apply, smul_eq_mul, w, cons_val_one,
        cons_val_zero]
      rw [← mul_div_cancel₀ S hB_pos.ne', hSB, hA, h1mF3, hF1d, hF2d, hF3d]
      field_simp [hd0.ne', h1.ne', hd2.ne', hq01, hq10]; simp only [q0, q1, q2]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, dirVec1_two, Pi.smul_apply, smul_eq_mul, w, cons_val]
      rw [← mul_div_cancel₀ S hC_pos.ne', hSC, hA, h1mF3, hF3m1, hF1d, hF2d]
      field_simp [hd0.ne', h1.ne', hd2.ne', hq01, hq10]; simp only [q0, q1, q2]; ring
  have hu_eq : invNuSubTwoKB δ x - x = (2 / detDenom δ x) • w := by
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.sub_apply,
          invNuSubTwoKB_zero, invNuSubTwoKB_one, invNuSubTwoKB_two, discreteEulerTop_zero,
          discreteEulerTop_one, discreteEulerTop_two, Pi.smul_apply, smul_eq_mul, w, cons_val_zero,
          cons_val_one, cons_val]
        field_simp [hD.ne']; simp only [detDenom_apply, q0, q1, q2]; ring
  rw [hdir_eq, hu_eq, map_smul, map_smul, LinearMap.smul_apply, cross_self, smul_zero, smul_zero]

/-- On Case (b) points, the hyperboloid–cylinder involution (cyclic form) at `ν_i = ν - 2 K_b`
with `+√(A B C D)` simplifies to `invNuSubTwoKB δ`. -/
theorem hypCylInvolution1_lamNuSubTwoK_pos {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1) :
    let lam := lamNuSubTwoK (conservedF1 δ x) (conservedF2 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution1 A B C (Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invNuSubTwoKB δ x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hF3_gt := one_lt_F3_of_caseB hF1_pos hF1 hF2_pos hF2 hprod
  rw [sqrt_prod_lamNuSubTwoK_caseB hδ hF1 hF2 hF3_gt hprod]
  exact hypCylInvolution1_lamNuSubTwoK_core h02 h12 h01 h1 hF1 hF2
    (detDenom_pos_of_standardSigns hδ h1)

/-- On Case (b) points, the hyperboloid–cylinder involution (cyclic form) at `ν_i = ν - 2 K_b`
with `-√(A B C D)` simplifies to `invNuSubTwoKB (-δ)`. -/
theorem hypCylInvolution1_lamNuSubTwoK_neg {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (hF1 : conservedF1 δ x < 1) (hF2 : conservedF2 δ x < 1) :
    let lam := lamNuSubTwoK (conservedF1 δ x) (conservedF2 δ x) (conservedF3 δ x)
    let A := pencilA δ lam; let B := pencilB δ (conservedF3 δ x) lam
    let C := pencilC δ (conservedF1 δ x); let D := pencilD (conservedF1 δ x) (conservedF3 δ x) lam
    hypCylInvolution1 A B C (-Real.sqrt (A * B * C * D))
      (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = invNuSubTwoKB (-δ) x := by
  intro lam A B C D
  have ⟨h02, h12, h01, _⟩ := pair_signs_of_standardSigns hδ
  have ⟨_, _, hF1_pos, hF2_pos, _, hprod⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have hF3_gt := one_lt_F3_of_caseB hF1_pos hF1 hF2_pos hF2 hprod
  rw [sqrt_prod_lamNuSubTwoK_caseB hδ hF1 hF2 hF3_gt hprod]
  have hcore := hypCylInvolution1_lamNuSubTwoK_core (δ := -δ) (x := x)
    (by simpa using h02) (by simpa using h12) (by simpa using h01) (by simpa using h1)
    (by simpa [conservedF1_neg_delta] using hF1) (by simpa [conservedF2_neg_delta] using hF2)
    (detDenom_neg_pos_of_standardSigns hδ h1)
  have hA' : pencilA (-δ) lam = A := by simp [A, pencilA_apply]
  have hB' : pencilB (-δ) (conservedF3 δ x) lam = B := by simp [B, pencilB_apply]
  have hC' : pencilC (-δ) (conservedF1 δ x) = C := by simp [C, pencilC_apply]
  simpa only [conservedF1_neg_delta, conservedF2_neg_delta, conservedF3_neg_delta,
    show lamNuSubTwoK (conservedF1 δ x) (conservedF2 δ x) (conservedF3 δ x) = lam from rfl,
    hA', hB', hC', Pi.neg_apply, neg_mul_neg, neg_mul, mul_neg, neg_neg, neg_div] using hcore

/-- Case (a) birational factorization `invTwoK ∘ invNuSubTwoKA (-δ) = discreteEulerTop δ`. -/
theorem invTwoK_comp_invNuSubTwoKA_neg (δ x : Fin 3 → ℝ) :
    invTwoK (invNuSubTwoKA (-δ) x) = discreteEulerTop δ x := by
  rw [invTwoK_apply, invNuSubTwoKA_apply, neg_neg, neg_neg]

/-- Case (a) birational factorization `invNuSubTwoKA δ ∘ invTwoK = discreteEulerTop δ`. -/
theorem invNuSubTwoKA_comp_invTwoK (δ x : Fin 3 → ℝ) :
    invNuSubTwoKA δ (invTwoK x) = discreteEulerTop δ x := by
  rw [invNuSubTwoKA_apply, invTwoK_apply, discreteEulerTop_neg, neg_neg, neg_neg]

/-- Case (b) birational factorization `invTwoK ∘ invNuSubTwoKB δ = discreteEulerTop δ`. -/
theorem invTwoK_comp_invNuSubTwoKB (δ x : Fin 3 → ℝ) :
    invTwoK (invNuSubTwoKB δ x) = discreteEulerTop δ x := by
  rw [invTwoK_apply, invNuSubTwoKB_apply, neg_neg]

/-- Case (b) birational factorization `invNuSubTwoKB (-δ) ∘ invTwoK = discreteEulerTop δ`. -/
theorem invNuSubTwoKB_neg_comp_invTwoK (δ x : Fin 3 → ℝ) :
    invNuSubTwoKB (-δ) (invTwoK x) = discreteEulerTop δ x := by
  rw [invNuSubTwoKB_apply, invTwoK_apply, discreteEulerTop_neg, neg_neg, neg_neg]

/-- Involutivity of `invNuSubTwoKA δ` wherever `detDenom (-δ) x ≠ 0` and
`detFactor (-δ) x ≠ 0`. -/
theorem invNuSubTwoKA_involutive {δ x : Fin 3 → ℝ} (hD : detDenom (-δ) x ≠ 0)
    (hQ : detFactor (-δ) x ≠ 0) : invNuSubTwoKA δ (invNuSubTwoKA δ x) = x := by
  rw [invNuSubTwoKA_apply, invNuSubTwoKA_apply, discreteEulerTop_neg, neg_neg, neg_neg]
  have hinv := discreteEulerTop_neg_comp_of_detFactor hD hQ; rwa [neg_neg] at hinv

/-- Involutivity of `invNuSubTwoKB δ` wherever `detDenom δ x ≠ 0` and `detFactor δ x ≠ 0`. -/
theorem invNuSubTwoKB_involutive {δ x : Fin 3 → ℝ} (hD : detDenom δ x ≠ 0)
    (hQ : detFactor δ x ≠ 0) : invNuSubTwoKB δ (invNuSubTwoKB δ x) = x := by
  rw [invNuSubTwoKB_apply, invNuSubTwoKB_apply, discreteEulerTop_neg, neg_neg]
  exact discreteEulerTop_neg_comp_of_detFactor hD hQ

end Papers.arxiv_2206_12003
