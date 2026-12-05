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

public import Papers.arxiv_2206_12003.HyperboloidInvolution
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Identities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square Root Map of the Discrete Time Euler Top and Shared Special-Case Infrastructure

This module provides the collinearity characterization of the hyperboloid–cylinder involutions,
shared sign and positivity helpers for special-shift evaluations, and the algebraic theory of
Section 4.3 (`ν_i = ν / 2`): half-argument elliptic identities (`sn(ν / 4)²`), pencil parameters
`lamHalfA` and repaired `lamHalfB`, hyperboloid coefficients `(A, B, C, D)`, the square root map
`sqrtDET` (`φ(·, δ)`), half-step involutions `invHalfA` and `invHalfB`, their conservation laws,
involutivity, and factorizations of `discreteEulerTop`.

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes the algebraic part of Section 4.3 (`\label{Sec:sqrt}`) of `Masterarbeit.tex`
(`arXiv:2206.12003v1`), including `\ref{inv_nu_2_case_a}`, `\ref{inv_nu_2_case_b}`, and
`\ref{iotainversion}`, together with `printed_lamHalfB_counterexample` documenting the `+√F_1`
vs. `-√F_1` sign discrepancy in Case (b).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix TauCeti.Real

/-! ### Collinearity characterization of hyperboloid–cylinder involutions -/

/-- Automatic non-vanishing of the cylinder step denominator `α d_0^2 + β d_2^2` when `x` and `y`
lie on a non-degenerate cylinder `genCylinder α β γ` with `y - x = v • d` and distinct `(0, 2)`
projections. -/
theorem stepParam_denom_ne_zero_of_mem_genCylinder {α β γ v : ℝ} {x y d : Fin 3 → ℝ}
    (hxC : x ∈ genCylinder α β γ) (hyC : y ∈ genCylinder α β γ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hxy02 : y 0 ≠ x 0 ∨ y 2 ≠ x 2) (hv : y - x = v • d) :
    α * d 0 ^ 2 + β * d 2 ^ 2 ≠ 0 := by
  intro hden; rw [mem_genCylinder_iff] at hxC hyC
  have hy0 : y 0 = x 0 + v * d 0 := by
    have h := congrFun hv 0; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h; linarith
  have hy2 : y 2 = x 2 + v * d 2 := by
    have h := congrFun hv 2; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h; linarith
  have hv0 : v ≠ 0 := by
    rintro rfl; rcases hxy02 with h0 | h2 <;> [exact h0 (by linarith); exact h2 (by linarith)]
  have hlin : α * d 0 * x 0 + β * d 2 * x 2 = 0 :=
    (mul_eq_zero.1 (by rw [hy0, hy2] at hyC; linear_combination hyC - hxC - v ^ 2 * hden :
      2 * v * (α * d 0 * x 0 + β * d 2 * x 2) = 0)).resolve_left (mul_ne_zero two_ne_zero hv0)
  have hsum : α * x 0 ^ 2 + β * x 2 ^ 2 ≠ 0 := fun h ↦ hγ (by linarith)
  rcases hxy02 with h0 | h2
  · have hd0 : d 0 ≠ 0 := fun hd ↦ h0 (by rw [hy0, hd]; ring)
    exact mul_ne_zero (mul_ne_zero hα (pow_ne_zero 2 hd0)) hsum
      (by linear_combination β * x 2 ^ 2 * hden + (α * d 0 * x 0 - β * d 2 * x 2) * hlin)
  · have hd2 : d 2 ≠ 0 := fun hd ↦ h2 (by rw [hy2, hd]; ring)
    exact mul_ne_zero (mul_ne_zero hβ (pow_ne_zero 2 hd2)) hsum
      (by linear_combination α * x 0 ^ 2 * hden + (β * d 2 * x 2 - α * d 0 * x 0) * hlin)

private theorem quadricCylinderMap_eq_of_crossProduct {α β γ : ℝ} {x y d : Fin 3 → ℝ}
    (hxC : x ∈ genCylinder α β γ) (hyC : y ∈ genCylinder α β γ) (hyx : y ≠ x)
    (hd : d ≠ 0) (hden : α * d 0 ^ 2 + β * d 2 ^ 2 ≠ 0) (hcr : crossProduct d (y - x) = 0) :
    x + stepParam α β x d • d = y := by
  obtain ⟨v, hv⟩ := exists_smul_eq_of_crossProduct_eq_zero hcr hd
  have hy_eq : y = x + v • d := eq_add_of_sub_eq' hv
  have hv_step : v = stepParam α β x d := ((mem_genCylinder_line_iff hxC hden v).1
    (hy_eq ▸ hyC)).resolve_left (fun h ↦ hyx (by simp [hy_eq, h]))
  rw [← hv_step, ← hy_eq]

/-- If `x, y ∈ genCylinder α β γ` are distinct and `y - x` is collinear with the nonzero direction
vector `dirVec A B C S x` with nonzero cylinder denominator, then `hypCylInvolution` maps `x`
to `y`. -/
theorem hypCylInvolution_eq_of_crossProduct {A B C S α β γ : ℝ} {x y : Fin 3 → ℝ}
    (hxC : x ∈ genCylinder α β γ) (hyC : y ∈ genCylinder α β γ) (hyx : y ≠ x)
    (hd : dirVec A B C S x ≠ 0)
    (hden : α * dirVec A B C S x 0 ^ 2 + β * dirVec A B C S x 2 ^ 2 ≠ 0)
    (hcr : crossProduct (dirVec A B C S x) (y - x) = 0) :
    hypCylInvolution A B C S α β x = y := by
  rw [hypCylInvolution_apply]; exact quadricCylinderMap_eq_of_crossProduct hxC hyC hyx hd hden hcr

/-- If `x, y ∈ genCylinder α β γ` are distinct and `y - x` is collinear with the nonzero direction
vector `dirVec1 A B C S x` with nonzero cylinder denominator, then `hypCylInvolution1` maps `x`
to `y`. -/
theorem hypCylInvolution1_eq_of_crossProduct {A B C S α β γ : ℝ} {x y : Fin 3 → ℝ}
    (hxC : x ∈ genCylinder α β γ) (hyC : y ∈ genCylinder α β γ) (hyx : y ≠ x)
    (hd : dirVec1 A B C S x ≠ 0)
    (hden : α * dirVec1 A B C S x 0 ^ 2 + β * dirVec1 A B C S x 2 ^ 2 ≠ 0)
    (hcr : crossProduct (dirVec1 A B C S x) (y - x) = 0) :
    hypCylInvolution1 A B C S α β x = y := by
  rw [hypCylInvolution1_apply]; exact quadricCylinderMap_eq_of_crossProduct hxC hyC hyx hd hden hcr

/-- Version of `hypCylInvolution_eq_of_crossProduct` discharging the step denominator condition
automatically from `α ≠ 0`, `β ≠ 0`, `γ ≠ 0`, and `(y 0, y 2) ≠ (x 0, x 2)`. -/
theorem hypCylInvolution_eq_of_crossProduct_of_ne {A B C S α β γ : ℝ} {x y : Fin 3 → ℝ}
    (hxC : x ∈ genCylinder α β γ) (hyC : y ∈ genCylinder α β γ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hxy02 : y 0 ≠ x 0 ∨ y 2 ≠ x 2) (hd : dirVec A B C S x ≠ 0)
    (hcr : crossProduct (dirVec A B C S x) (y - x) = 0) :
    hypCylInvolution A B C S α β x = y := by
  obtain ⟨v, hv⟩ := exists_smul_eq_of_crossProduct_eq_zero hcr hd
  exact hypCylInvolution_eq_of_crossProduct hxC hyC
    (fun h ↦ hxy02.elim (fun h0 ↦ h0 (by rw [h])) (fun h2 ↦ h2 (by rw [h]))) hd
    (stepParam_denom_ne_zero_of_mem_genCylinder hxC hyC hα hβ hγ hxy02 hv) hcr

/-- Version of `hypCylInvolution1_eq_of_crossProduct` discharging the step denominator condition
automatically from `α ≠ 0`, `β ≠ 0`, `γ ≠ 0`, and `(y 0, y 2) ≠ (x 0, x 2)`. -/
theorem hypCylInvolution1_eq_of_crossProduct_of_ne {A B C S α β γ : ℝ} {x y : Fin 3 → ℝ}
    (hxC : x ∈ genCylinder α β γ) (hyC : y ∈ genCylinder α β γ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hxy02 : y 0 ≠ x 0 ∨ y 2 ≠ x 2) (hd : dirVec1 A B C S x ≠ 0)
    (hcr : crossProduct (dirVec1 A B C S x) (y - x) = 0) :
    hypCylInvolution1 A B C S α β x = y := by
  obtain ⟨v, hv⟩ := exists_smul_eq_of_crossProduct_eq_zero hcr hd
  exact hypCylInvolution1_eq_of_crossProduct hxC hyC
    (fun h ↦ hxy02.elim (fun h0 ↦ h0 (by rw [h])) (fun h2 ↦ h2 (by rw [h]))) hd
    (stepParam_denom_ne_zero_of_mem_genCylinder hxC hyC hα hβ hγ hxy02 hv) hcr

/-! ### Shared sign, positivity, and reduction helpers -/

/-- Pairwise and triple product signs of `δ` under `HasStandardSigns δ` (`δ 0 < 0 < δ 1`,
`δ 2 < 0`). -/
theorem pair_signs_of_standardSigns {δ : Fin 3 → ℝ} (hδ : HasStandardSigns δ) :
    0 < δ 0 * δ 2 ∧ δ 1 * δ 2 < 0 ∧ δ 0 * δ 1 < 0 ∧ 0 < δ 0 * δ 1 * δ 2 := by
  rw [hasStandardSigns_iff] at hδ; rcases hδ with ⟨h0, h1, h2⟩
  have h02 : 0 < δ 0 * δ 2 := mul_pos_of_neg_of_neg h0 h2
  exact ⟨h02, mul_neg_of_pos_of_neg h1 h2, mul_neg_of_neg_of_pos h0 h1,
    by rw [show δ 0 * δ 1 * δ 2 = (δ 0 * δ 2) * δ 1 by ring]; exact mul_pos h02 h1⟩

/-- Positivity of `detDenom (-δ) x` under `HasStandardSigns δ` and `0 < 1 - δ 0 * δ 2 * x 1 ^ 2`.
-/
theorem detDenom_neg_pos_of_standardSigns {δ x : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) :
    0 < detDenom (-δ) x := by
  rw [← detDenom_neg]; exact detDenom_pos_of_standardSigns hδ (by simpa using h1)

/-- Positivity of the radical factors and conserved quantities `F_1, F_2, F_3`, together with
`F_1 * F_2 * F_3 = 1`, from pairwise signs of `δ` and `0 < 1 - δ 0 * δ 2 * x 1 ^ 2`. -/
theorem conserved_facts_of_pair_signs {δ x : Fin 3 → ℝ}
    (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) :
    0 < 1 - δ 1 * δ 2 * x 0 ^ 2 ∧ 0 < 1 - δ 0 * δ 1 * x 2 ^ 2 ∧
    0 < conservedF1 δ x ∧ 0 < conservedF2 δ x ∧ 0 < conservedF3 δ x ∧
    conservedF1 δ x * conservedF2 δ x * conservedF3 δ x = 1 := by
  have hd0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2 := by nlinarith [sq_nonneg (x 0)]
  have hd1 : 0 < 1 - δ 2 * δ 0 * x 1 ^ 2 := by linarith
  have hd2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2 := by nlinarith [sq_nonneg (x 2)]
  exact ⟨hd0, hd2, by rw [conservedF1_apply]; exact div_pos hd1 hd2,
    by rw [conservedF2_apply]; exact div_pos hd2 hd0,
    by rw [conservedF3_apply]; exact div_pos hd0 hd1,
    conservedF_prod_eq_one hd0.ne' hd1.ne' hd2.ne'⟩

private theorem sqrt_F2_eq_inv {F1 F2 F3 : ℝ} (h1 : 0 < F1) (h2 : 0 < F2)
    (hp : F1 * F2 * F3 = 1) : Real.sqrt F2 = (Real.sqrt F1 * Real.sqrt F3)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [mul_right_comm, ← Real.sqrt_mul h1.le, ← Real.sqrt_mul (mul_nonneg h1.le h2.le), hp,
    Real.sqrt_one]

/-- In Case (b) (`0 < F_1 < 1`, `0 < F_2 < 1`, `F_1 * F_2 * F_3 = 1`), we have `1 < F_3`. -/
theorem one_lt_F3_of_caseB {F1 F2 F3 : ℝ} (hF1_pos : 0 < F1) (hF1 : F1 < 1)
    (hF2_pos : 0 < F2) (hF2 : F2 < 1) (hprod : F1 * F2 * F3 = 1) : 1 < F3 := by
  have : F1 * F2 < 1 := by nlinarith
  have : 0 < F1 * F2 := mul_pos hF1_pos hF2_pos
  nlinarith

private theorem mem_pencil_quadric_and_cyl2 {δ x : Fin 3 → ℝ} {lam : ℝ}
    (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) :
    0 < conservedF2 δ x ∧ 0 < pencilC δ (conservedF1 δ x) ∧
    x ∈ quadric (pencilA δ lam) (pencilB δ (conservedF3 δ x) lam)
      (pencilC δ (conservedF1 δ x)) (pencilD (conservedF1 δ x) (conservedF3 δ x) lam) ∧
    x ∈ genCylinder (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) (-(1 - conservedF2 δ x)) := by
  have ⟨hd0, hd2, hF1_pos, hF2_pos, _, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  exact ⟨hF2_pos, by rw [pencilC_apply]; nlinarith,
    by
      rw [← pencilQuadric_eq_quadric]
      exact cylinder1_inter_cylinder3_subset_pencilQuadric δ _ _ lam
        ⟨mem_cylinder1_of_conserved hd2.ne', mem_cylinder3_of_conserved (by linarith)⟩,
    by rw [← cylinder2_eq_genCylinder]; exact mem_cylinder2_of_conserved hd0.ne'⟩

/-- Case (a) reduction of `hypCylInvolution` equality to cylinder membership, `y 2 ≠ x 2`, and
collinearity with `dirVec`. -/
theorem caseA_hyp_eq {δ x y : Fin 3 → ℝ} {lam S : ℝ}
    (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) (hF2 : 1 < conservedF2 δ x)
    (hA : pencilA δ lam < 0) (hB : pencilB δ (conservedF3 δ x) lam < 0)
    (hD : 0 < pencilD (conservedF1 δ x) (conservedF3 δ x) lam)
    (hyC : y ∈ cylinder2 δ (conservedF2 δ x)) (hyx2 : y 2 ≠ x 2)
    (hcr : crossProduct (dirVec (pencilA δ lam) (pencilB δ (conservedF3 δ x) lam)
      (pencilC δ (conservedF1 δ x)) S x) (y - x) = 0) :
    hypCylInvolution (pencilA δ lam) (pencilB δ (conservedF3 δ x) lam)
      (pencilC δ (conservedF1 δ x)) S (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = y := by
  have ⟨hF2_pos, hC, hxQ, hxC⟩ := mem_pencil_quadric_and_cyl2 (lam := lam) h12 h01 h1
  rw [cylinder2_eq_genCylinder] at hyC
  exact hypCylInvolution_eq_of_crossProduct_of_ne hxC hyC (by nlinarith) h01.ne (by linarith)
    (Or.inr hyx2) (dirVec_ne_zero_of_pos (S := S) hxQ (mul_pos_of_neg_of_neg hA hB) (mul_pos hC hD))
    hcr

/-- Case (b) reduction of `hypCylInvolution1` equality to cylinder membership, `y 0 ≠ x 0`, and
collinearity with `dirVec1`. -/
theorem caseB_hyp1_eq {δ x y : Fin 3 → ℝ} {lam S : ℝ}
    (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) (hF2 : conservedF2 δ x < 1)
    (hA : pencilA δ lam < 0) (hB : 0 < pencilB δ (conservedF3 δ x) lam)
    (hD : pencilD (conservedF1 δ x) (conservedF3 δ x) lam < 0)
    (hyC : y ∈ cylinder2 δ (conservedF2 δ x)) (hyx0 : y 0 ≠ x 0)
    (hcr : crossProduct (dirVec1 (pencilA δ lam) (pencilB δ (conservedF3 δ x) lam)
      (pencilC δ (conservedF1 δ x)) S x) (y - x) = 0) :
    hypCylInvolution1 (pencilA δ lam) (pencilB δ (conservedF3 δ x) lam)
      (pencilC δ (conservedF1 δ x)) S (-conservedF2 δ x * δ 1 * δ 2) (δ 0 * δ 1) x = y := by
  have ⟨hF2_pos, hC, hxQ, hxC⟩ := mem_pencil_quadric_and_cyl2 (lam := lam) h12 h01 h1
  rw [cylinder2_eq_genCylinder] at hyC
  exact hypCylInvolution1_eq_of_crossProduct_of_ne hxC hyC (by nlinarith) h01.ne (by linarith)
    (Or.inl hyx0) (dirVec1_ne_zero_of_pos (S := S) hxQ (mul_pos hB hC)
      (mul_pos_of_neg_of_neg hA hD)) hcr

/-- On Case (a) points (`F_2 > 1`), `x 2` and `x 2 + δ 2 * x 0 * x 1` have the same strict sign. -/
theorem x2_mul_add_pos_of_caseA {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) (hF2 : 1 < conservedF2 δ x) :
    0 < x 2 * (x 2 + δ 2 * x 0 * x 1) := by
  have hd0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2 := by nlinarith [sq_nonneg (x 0)]
  rw [conservedF2_apply, one_lt_div hd0] at hF2
  have hstep : δ 2 ^ 2 * x 0 ^ 2 < δ 0 * δ 2 * x 2 ^ 2 := lt_of_mul_lt_mul_left (by nlinarith :
    δ 1 ^ 2 * (δ 2 ^ 2 * x 0 ^ 2) < δ 1 ^ 2 * (δ 0 * δ 2 * x 2 ^ 2)) (sq_nonneg (δ 1))
  have hx2_sq : 0 < x 2 ^ 2 := by nlinarith [sq_nonneg (δ 2 * x 0)]
  have hle : (δ 2 * x 0 * x 1) ^ 2 ≤ δ 0 * δ 2 * x 2 ^ 2 * x 1 ^ 2 := by
    rw [show (δ 2 * x 0 * x 1) ^ 2 = (δ 2 ^ 2 * x 0 ^ 2) * x 1 ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hstep.le (sq_nonneg (x 1))
  nlinarith [sq_nonneg (x 2 + δ 2 * x 0 * x 1)]

/-- On Case (b) points (`F_2 < 1`), `x 0` and `x 0 + δ 0 * x 1 * x 2` have the same strict sign. -/
theorem x0_mul_add_pos_of_caseB {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) (hF2 : conservedF2 δ x < 1) :
    0 < x 0 * (x 0 + δ 0 * x 1 * x 2) := by
  have hd0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2 := by nlinarith [sq_nonneg (x 0)]
  rw [conservedF2_apply, div_lt_one hd0] at hF2
  have hstep : δ 0 ^ 2 * x 2 ^ 2 < δ 0 * δ 2 * x 0 ^ 2 := lt_of_mul_lt_mul_left (by nlinarith :
    δ 1 ^ 2 * (δ 0 ^ 2 * x 2 ^ 2) < δ 1 ^ 2 * (δ 0 * δ 2 * x 0 ^ 2)) (sq_nonneg (δ 1))
  have hx0_sq : 0 < x 0 ^ 2 := by nlinarith [sq_nonneg (δ 0 * x 2)]
  have hle : (δ 0 * x 1 * x 2) ^ 2 ≤ δ 0 * δ 2 * x 0 ^ 2 * x 1 ^ 2 := by
    rw [show (δ 0 * x 1 * x 2) ^ 2 = (δ 0 ^ 2 * x 2 ^ 2) * x 1 ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hstep.le (sq_nonneg (x 1))
  nlinarith [sq_nonneg (x 0 + δ 0 * x 1 * x 2)]

/-! ### Section 4.3: Half-argument identities and pencil parameters for `ν_i = ν / 2` -/

/-- Half-argument evaluation of `sn(ν / 4)²` in Case (a) from `cn(ν / 2)` and `dn(ν / 2)`. -/
private lemma jacobiSn_quarter_sq_caseA {k ν F1 F3 : ℝ} (hk : k ^ 2 < 1)
    (hcn : jacobiCn k (ν / 2) = Real.sqrt F1) (hdn : jacobiDn k (ν / 2) = Real.sqrt F3⁻¹) :
    jacobiSn k (ν / 4) ^ 2 = (1 - Real.sqrt F1) / (1 + Real.sqrt F3⁻¹) := by
  rw [show ν / 4 = (ν / 2) / 2 by ring, JacobiElliptic.jacobiSn_sq_div_two hk (ν / 2), hcn, hdn]

/-- Deduction of `cn(ν / 2)`, `dn(ν / 2)`, and `sn(ν / 4)²` in Case (a) from
`sn(ν / 2)² = 1 - F_1` and `k² = (1 - F_3⁻¹) / (1 - F_1)`. -/
theorem jacobiSn_quarter_sq_caseA_of_sn_sq {k ν F1 F3 : ℝ} (hk : k ^ 2 < 1)
    (hF1_lt : F1 < 1) (hk_sq : k ^ 2 = (1 - F3⁻¹) / (1 - F1))
    (hsn : jacobiSn k (ν / 2) ^ 2 = 1 - F1) (hcn_nn : 0 ≤ jacobiCn k (ν / 2)) :
    jacobiCn k (ν / 2) = Real.sqrt F1 ∧ jacobiDn k (ν / 2) = Real.sqrt F3⁻¹ ∧
    jacobiSn k (ν / 4) ^ 2 = (1 - Real.sqrt F1) / (1 + Real.sqrt F3⁻¹) := by
  have hcn : jacobiCn k (ν / 2) = Real.sqrt F1 := by
    rw [← show jacobiCn k (ν / 2) ^ 2 = F1 by linarith [jacobiSn_sq_add_jacobiCn_sq k (ν / 2)],
      Real.sqrt_sq hcn_nn]
  have hdn : jacobiDn k (ν / 2) = Real.sqrt F3⁻¹ := by
    rw [← show jacobiDn k (ν / 2) ^ 2 = F3⁻¹ by
        rw [jacobiDn_sq hk.le (ν / 2), hk_sq, hsn]; field_simp [show 1 - F1 ≠ 0 by linarith]; ring,
      Real.sqrt_sq (jacobiDn_pos hk (ν / 2)).le]
  exact ⟨hcn, hdn, jacobiSn_quarter_sq_caseA hk hcn hdn⟩

/-- Half-argument evaluation of `sn(ν / 4)²` in Case (b) from `cn(ν / 2)` and `dn(ν / 2)`. -/
private lemma jacobiSn_quarter_sq_caseB {k ν F1 F3 : ℝ} (hk : k ^ 2 < 1)
    (hcn : jacobiCn k (ν / 2) = Real.sqrt F3⁻¹) (hdn : jacobiDn k (ν / 2) = Real.sqrt F1) :
    jacobiSn k (ν / 4) ^ 2 = (1 - Real.sqrt F3⁻¹) / (1 + Real.sqrt F1) := by
  rw [show ν / 4 = (ν / 2) / 2 by ring, JacobiElliptic.jacobiSn_sq_div_two hk (ν / 2), hcn, hdn]

/-- Deduction of `cn(ν / 2)`, `dn(ν / 2)`, and `sn(ν / 4)²` in Case (b) from
`sn(ν / 2)² = 1 - F_3⁻¹` and `k² = (1 - F_1) / (1 - F_3⁻¹)`. -/
theorem jacobiSn_quarter_sq_caseB_of_sn_sq {k ν F1 F3 : ℝ} (hk : k ^ 2 < 1)
    (hF3_gt : 1 < F3) (hk_sq : k ^ 2 = (1 - F1) / (1 - F3⁻¹))
    (hsn : jacobiSn k (ν / 2) ^ 2 = 1 - F3⁻¹) (hcn_nn : 0 ≤ jacobiCn k (ν / 2)) :
    jacobiCn k (ν / 2) = Real.sqrt F3⁻¹ ∧ jacobiDn k (ν / 2) = Real.sqrt F1 ∧
    jacobiSn k (ν / 4) ^ 2 = (1 - Real.sqrt F3⁻¹) / (1 + Real.sqrt F1) := by
  have hcn : jacobiCn k (ν / 2) = Real.sqrt F3⁻¹ := by
    rw [← show jacobiCn k (ν / 2) ^ 2 = F3⁻¹ by linarith [jacobiSn_sq_add_jacobiCn_sq k (ν / 2)],
      Real.sqrt_sq hcn_nn]
  have hdn : jacobiDn k (ν / 2) = Real.sqrt F1 := by
    have hne : 1 - F3⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ hF3_gt]
    rw [← show jacobiDn k (ν / 2) ^ 2 = F1 by
        rw [jacobiDn_sq hk.le (ν / 2), hk_sq, hsn]; field_simp [hne]; ring,
      Real.sqrt_sq (jacobiDn_pos hk (ν / 2)).le]
  exact ⟨hcn, hdn, jacobiSn_quarter_sq_caseB hk hcn hdn⟩

/-- Pencil parameter `λ` at `ν_i = ν / 2` in Case (a). -/
def lamHalfA (F1 F3 : ℝ) : ℝ := -((1 + Real.sqrt F1) / (Real.sqrt F3 * (1 - Real.sqrt F3)))
theorem lamHalfA_def :
    lamHalfA = fun F1 F3 ↦ -((1 + Real.sqrt F1) / (Real.sqrt F3 * (1 - Real.sqrt F3))) := by rfl
@[simp] theorem lamHalfA_apply (F1 F3 : ℝ) :
    lamHalfA F1 F3 = -((1 + Real.sqrt F1) / (Real.sqrt F3 * (1 - Real.sqrt F3))) := by rfl

/-- Repaired pencil parameter `λ` at `ν_i = ν / 2` in Case (b). -/
def lamHalfB (F1 F3 : ℝ) : ℝ := (1 - Real.sqrt F1) / (Real.sqrt F3 * (1 + Real.sqrt F3))
theorem lamHalfB_def :
    lamHalfB = fun F1 F3 ↦ (1 - Real.sqrt F1) / (Real.sqrt F3 * (1 + Real.sqrt F3)) := by rfl
@[simp] theorem lamHalfB_apply (F1 F3 : ℝ) :
    lamHalfB F1 F3 = (1 - Real.sqrt F1) / (Real.sqrt F3 * (1 + Real.sqrt F3)) := by rfl

/-- Algebraic derivation of `lamHalfA` from `-((1 - F_1) / (1 - F_3)) ns²(ν / 4)`. -/
theorem lamHalfA_eq_of_sn_quarter_sq {F1 F3 : ℝ} (hF1_pos : 0 < F1) (hF1_lt : F1 < 1)
    (hF3_gt : 1 < F3) :
    -((1 - F1) / (1 - F3)) * ((1 - Real.sqrt F1) / (1 + Real.sqrt F3⁻¹))⁻¹ =
      lamHalfA F1 F3 := by
  have hs1_lt : Real.sqrt F1 < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have hs3_gt : 1 < Real.sqrt F3 := (Real.lt_sqrt zero_le_one).2 (by linarith)
  have h1 := (Real.sq_sqrt hF1_pos.le).symm; have h3 := (Real.sq_sqrt (by linarith : 0 ≤ F3)).symm
  rw [lamHalfA_apply, Real.sqrt_inv, inv_div]
  generalize Real.sqrt F1 = s1 at h1 hs1_lt ⊢; generalize Real.sqrt F3 = s3 at h3 hs3_gt ⊢
  rw [h1, h3]; field_simp [show 1 - s3 ^ 2 ≠ 0 by nlinarith, show 1 - s1 ≠ 0 by linarith,
    show 1 - s3 ≠ 0 by linarith, show s3 ≠ 0 by linarith]; ring

/-- Algebraic derivation of the repaired `lamHalfB` from `-((1 - F_1) / (1 - F_3)) sn²(ν / 4)`. -/
theorem lamHalfB_eq_of_sn_quarter_sq {F1 F3 : ℝ} (hF1_pos : 0 < F1) (hF3_gt : 1 < F3) :
    -((1 - F1) / (1 - F3)) * ((1 - Real.sqrt F3⁻¹) / (1 + Real.sqrt F1)) =
      lamHalfB F1 F3 := by
  have hs1_pos : 0 < Real.sqrt F1 := Real.sqrt_pos.2 hF1_pos
  have hs3_gt : 1 < Real.sqrt F3 := (Real.lt_sqrt zero_le_one).2 (by linarith)
  have h1 := (Real.sq_sqrt hF1_pos.le).symm; have h3 := (Real.sq_sqrt (by linarith : 0 ≤ F3)).symm
  rw [lamHalfB_apply, Real.sqrt_inv]
  generalize Real.sqrt F1 = s1 at h1 hs1_pos ⊢; generalize Real.sqrt F3 = s3 at h3 hs3_gt ⊢
  rw [h1, h3]; field_simp [show 1 - s3 ^ 2 ≠ 0 by nlinarith, show 1 + s1 ≠ 0 by linarith,
    show 1 + s3 ≠ 0 by linarith, show s3 ≠ 0 by linarith]; ring

/-- Explicit hyperboloid coefficients `(A, B, C, D)` at `ν_i = ν / 2` in Case (a). -/
theorem pencil_lamHalfA_coeffs {δ : Fin 3 → ℝ} {F1 F2 F3 : ℝ}
    (hF1_pos : 0 < F1) (hF2_pos : 0 < F2) (hF3_gt : 1 < F3) (hprod : F1 * F2 * F3 = 1) :
    pencilA δ (lamHalfA F1 F3) =
      -((1 + Real.sqrt F1) / (Real.sqrt F3 * (1 - Real.sqrt F3))) * δ 1 * δ 2 ∧
    pencilB δ F3 (lamHalfA F1 F3) =
      (1 + Real.sqrt F2) / (Real.sqrt F2 * (1 - Real.sqrt F3)) * δ 0 * δ 2 ∧
    pencilC δ F1 = -F1 * δ 0 * δ 1 ∧
    pencilD F1 F3 (lamHalfA F1 F3) =
      Real.sqrt F1 * (1 + Real.sqrt F1) * (1 + Real.sqrt F2) := by
  have hs1_pos := Real.sqrt_pos.2 hF1_pos
  have hs3_gt : 1 < Real.sqrt F3 := (Real.lt_sqrt zero_le_one).2 (by linarith)
  have hs2_eq := sqrt_F2_eq_inv hF1_pos hF2_pos hprod
  have h1 := (Real.sq_sqrt hF1_pos.le).symm; have h3 := (Real.sq_sqrt (by linarith : 0 ≤ F3)).symm
  refine ⟨by rw [pencilA_apply, lamHalfA_apply], ?_, by rw [pencilC_apply], ?_⟩
  · rw [pencilB_apply, lamHalfA_apply, hs2_eq]
    generalize Real.sqrt F1 = s1 at hs1_pos ⊢; generalize Real.sqrt F3 = s3 at hs3_gt h3 ⊢
    rw [h3]; field_simp [hs1_pos.ne', show s3 ≠ 0 by linarith, show 1 - s3 ≠ 0 by linarith]; ring
  · rw [pencilD_apply, lamHalfA_apply, hs2_eq]
    generalize Real.sqrt F1 = s1 at h1 hs1_pos ⊢; generalize Real.sqrt F3 = s3 at hs3_gt h3 ⊢
    rw [h1, h3]
    field_simp [hs1_pos.ne', show s3 ≠ 0 by linarith, show 1 - s3 ≠ 0 by linarith]; ring

/-- Explicit hyperboloid coefficients `(A, B, C, D)` at `ν_i = ν / 2` in Case (b) using the
repaired parameter `lamHalfB`. -/
theorem pencil_lamHalfB_coeffs {δ : Fin 3 → ℝ} {F1 F2 F3 : ℝ}
    (hF1_pos : 0 < F1) (hF2_pos : 0 < F2) (hF3_gt : 1 < F3) (hprod : F1 * F2 * F3 = 1) :
    pencilA δ (lamHalfB F1 F3) =
      (1 - Real.sqrt F1) / (Real.sqrt F3 * (1 + Real.sqrt F3)) * δ 1 * δ 2 ∧
    pencilB δ F3 (lamHalfB F1 F3) =
      (1 + Real.sqrt F2) / (Real.sqrt F2 * (1 + Real.sqrt F3)) * δ 0 * δ 2 ∧
    pencilC δ F1 = -F1 * δ 0 * δ 1 ∧
    pencilD F1 F3 (lamHalfB F1 F3) =
      -Real.sqrt F1 * (1 - Real.sqrt F1) * (1 + Real.sqrt F2) := by
  have hs1_pos := Real.sqrt_pos.2 hF1_pos; have hs3_pos := Real.sqrt_pos.2 (by linarith : 0 < F3)
  have hs2_eq := sqrt_F2_eq_inv hF1_pos hF2_pos hprod
  have h1 := (Real.sq_sqrt hF1_pos.le).symm; have h3 := (Real.sq_sqrt (by linarith : 0 ≤ F3)).symm
  refine ⟨by rw [pencilA_apply, lamHalfB_apply], ?_, by rw [pencilC_apply], ?_⟩
  · rw [pencilB_apply, lamHalfB_apply, hs2_eq]
    generalize Real.sqrt F1 = s1 at hs1_pos ⊢; generalize Real.sqrt F3 = s3 at hs3_pos h3 ⊢
    rw [h3]; field_simp [hs1_pos.ne', hs3_pos.ne', show 1 + s3 ≠ 0 by linarith]; ring
  · rw [pencilD_apply, lamHalfB_apply, hs2_eq]
    generalize Real.sqrt F1 = s1 at h1 hs1_pos ⊢; generalize Real.sqrt F3 = s3 at hs3_pos h3 ⊢
    rw [h1, h3]; field_simp [hs1_pos.ne', hs3_pos.ne', show 1 + s3 ≠ 0 by linarith]; ring

/-- Explicit positive square root `√(A B C D)` at `ν_i = ν / 2` in Case (a). -/
theorem sqrt_prod_lamHalfA {δ : Fin 3 → ℝ} {F1 F2 F3 : ℝ}
    (hδ : HasStandardSigns δ) (hF1_pos : 0 < F1) (hF2_pos : 0 < F2) (hF3_gt : 1 < F3)
    (hprod : F1 * F2 * F3 = 1) :
    Real.sqrt (pencilA δ (lamHalfA F1 F3) * pencilB δ F3 (lamHalfA F1 F3) *
        pencilC δ F1 * pencilD F1 F3 (lamHalfA F1 F3)) =
      (δ 0 * δ 1 * δ 2) * F1 * (1 + Real.sqrt F1) * (1 + Real.sqrt F2) / (Real.sqrt F3 - 1) := by
  rcases pencil_lamHalfA_coeffs (δ := δ) hF1_pos hF2_pos hF3_gt hprod with ⟨hA, hB, hC, hD⟩
  have ⟨_, _, _, hδprod⟩ := pair_signs_of_standardSigns hδ
  have hs1_pos := Real.sqrt_pos.2 hF1_pos
  have hs3_gt : 1 < Real.sqrt F3 := (Real.lt_sqrt zero_le_one).2 (by linarith)
  have hs2_eq := sqrt_F2_eq_inv hF1_pos hF2_pos hprod
  have hS_nn : 0 ≤ (δ 0 * δ 1 * δ 2) * F1 * (1 + Real.sqrt F1) * (1 + Real.sqrt F2) /
      (Real.sqrt F3 - 1) := by
    have : 0 < Real.sqrt F3 - 1 := by linarith
    positivity
  rw [show pencilA δ (lamHalfA F1 F3) * pencilB δ F3 (lamHalfA F1 F3) *
      pencilC δ F1 * pencilD F1 F3 (lamHalfA F1 F3) =
      ((δ 0 * δ 1 * δ 2) * F1 * (1 + Real.sqrt F1) * (1 + Real.sqrt F2) /
        (Real.sqrt F3 - 1)) ^ 2 by
    rw [hA, hB, hC, hD, hs2_eq]; have h1 := (Real.sq_sqrt hF1_pos.le).symm
    generalize Real.sqrt F1 = s1 at h1 hs1_pos ⊢; generalize Real.sqrt F3 = s3 at hs3_gt ⊢
    rw [h1]; field_simp [hs1_pos.ne', show s3 ≠ 0 by linarith, show 1 - s3 ≠ 0 by linarith,
      show s3 - 1 ≠ 0 by linarith]; ring, Real.sqrt_sq hS_nn]

/-- Explicit positive square root `√(A B C D)` at `ν_i = ν / 2` in Case (b). -/
theorem sqrt_prod_lamHalfB {δ : Fin 3 → ℝ} {F1 F2 F3 : ℝ}
    (hδ : HasStandardSigns δ) (hF1_pos : 0 < F1) (hF1_lt : F1 < 1) (hF2_pos : 0 < F2)
    (hF3_gt : 1 < F3) (hprod : F1 * F2 * F3 = 1) :
    Real.sqrt (pencilA δ (lamHalfB F1 F3) * pencilB δ F3 (lamHalfB F1 F3) *
        pencilC δ F1 * pencilD F1 F3 (lamHalfB F1 F3)) =
      (δ 0 * δ 1 * δ 2) * F1 * (1 - Real.sqrt F1) * (1 + Real.sqrt F2) / (1 + Real.sqrt F3) := by
  rcases pencil_lamHalfB_coeffs (δ := δ) hF1_pos hF2_pos hF3_gt hprod with ⟨hA, hB, hC, hD⟩
  have ⟨_, _, _, hδprod⟩ := pair_signs_of_standardSigns hδ
  have hs1_pos := Real.sqrt_pos.2 hF1_pos; have hs3_pos := Real.sqrt_pos.2 (by linarith : 0 < F3)
  have hs1_lt : Real.sqrt F1 < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have hs2_eq := sqrt_F2_eq_inv hF1_pos hF2_pos hprod
  have hS_nn : 0 ≤ (δ 0 * δ 1 * δ 2) * F1 * (1 - Real.sqrt F1) * (1 + Real.sqrt F2) /
      (1 + Real.sqrt F3) := by
    have : 0 < 1 - Real.sqrt F1 := by linarith
    positivity
  rw [show pencilA δ (lamHalfB F1 F3) * pencilB δ F3 (lamHalfB F1 F3) *
      pencilC δ F1 * pencilD F1 F3 (lamHalfB F1 F3) =
      ((δ 0 * δ 1 * δ 2) * F1 * (1 - Real.sqrt F1) * (1 + Real.sqrt F2) /
        (1 + Real.sqrt F3)) ^ 2 by
    rw [hA, hB, hC, hD, hs2_eq]; have h1 := (Real.sq_sqrt hF1_pos.le).symm
    generalize Real.sqrt F1 = s1 at h1 hs1_pos ⊢; generalize Real.sqrt F3 = s3 at hs3_pos ⊢
    rw [h1]; field_simp [hs1_pos.ne', hs3_pos.ne', show 1 + s3 ≠ 0 by linarith],
    Real.sqrt_sq hS_nn]

/-- Concrete Case (b) counterexample documenting the sign discrepancy in the printed Case (b)
pencil parameter at `ν_i = ν / 2`: at `δ = (-1, 1, -1)` and `x = (4/3, 3/5, 3/4)`, the printed
formula `(1 + √F_1) / (√F_3 (1 + √F_3))` disagrees with `-((1 - F_1) / (1 - F_3)) sn²(ν / 4)`
and yields `B < 0` and `D > 0`, whereas `lamHalfB` satisfies `B > 0` and `D < 0`. -/
theorem printed_lamHalfB_counterexample :
    let δ : Fin 3 → ℝ := ![-1, 1, -1]; let x : Fin 3 → ℝ := ![4 / 3, 3 / 5, 3 / 4]
    let F1 := conservedF1 δ x; let F2 := conservedF2 δ x; let F3 := conservedF3 δ x
    let lamPrinted := (1 + Real.sqrt F1) / (Real.sqrt F3 * (1 + Real.sqrt F3))
    HasStandardSigns δ ∧ 0 < 1 - δ 0 * δ 2 * x 1 ^ 2 ∧ F1 < 1 ∧ F2 < 1 ∧ 1 < F3 ∧
    lamPrinted ≠ -((1 - F1) / (1 - F3)) * ((1 - Real.sqrt F3⁻¹) / (1 + Real.sqrt F1)) ∧
    pencilB δ F3 lamPrinted < 0 ∧ 0 < pencilD F1 F3 lamPrinted ∧
    0 < pencilB δ F3 (lamHalfB F1 F3) ∧ pencilD F1 F3 (lamHalfB F1 F3) < 0 := by
  intro δ x F1 F2 F3 lamPrinted
  have hF1 : F1 = 256 / 625 := by
    simp only [F1, conservedF1_apply, δ, x, cons_val_zero, cons_val_one, cons_val]; norm_num
  have hF2 : F2 = 9 / 16 := by
    simp only [F2, conservedF2_apply, δ, x, cons_val_zero, cons_val_one, cons_val]; norm_num
  have hF3 : F3 = 625 / 144 := by
    simp only [F3, conservedF3_apply, δ, x, cons_val_zero, cons_val_one, cons_val]; norm_num
  have hsF1 : Real.sqrt F1 = 16 / 25 := by
    rw [hF1, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hsF3 : Real.sqrt F3 = 25 / 12 := by
    rw [hF3, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hsF3i : Real.sqrt F3⁻¹ = 12 / 25 := by
    rw [hF3, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  refine ⟨by simp only [hasStandardSigns_iff, δ, cons_val_zero, cons_val_one, cons_val]; norm_num,
    by simp only [δ, x, cons_val_zero, cons_val_one, cons_val]; norm_num,
    by linarith, by linarith, by linarith,
    by dsimp only [lamPrinted]; rw [hsF1, hsF3, hsF3i, hF1, hF3]; norm_num,
    by simp only [pencilB_apply, lamPrinted, δ, cons_val_zero, cons_val]; rw [hsF1, hsF3, hF3]
       norm_num,
    by simp only [pencilD_apply, lamPrinted]; rw [hsF1, hsF3, hF1, hF3]; norm_num,
    by simp only [pencilB_apply, lamHalfB_apply, δ, cons_val_zero, cons_val]; rw [hsF1, hsF3, hF3]
       norm_num,
    by simp only [pencilD_apply, lamHalfB_apply]; rw [hsF1, hsF3, hF1, hF3]; norm_num⟩

/-! ### Section 4.3: Square root map `sqrtDET` and half-step involutions `invHalfA`, `invHalfB` -/

/-- Square root map `φ(·, δ)` of the Hirota–Kimura discrete time Euler top. -/
def sqrtDET (δ x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(x 0 + δ 0 * x 1 * x 2) /
      (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
    (x 1 + δ 1 * x 0 * x 2) /
      (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
    (x 2 + δ 2 * x 0 * x 1) /
      (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2))]
theorem sqrtDET_def : sqrtDET = fun δ x ↦
    ![(x 0 + δ 0 * x 1 * x 2) /
        (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      (x 1 + δ 1 * x 0 * x 2) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      (x 2 + δ 2 * x 0 * x 1) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2))] := by rfl
theorem sqrtDET_apply (δ x : Fin 3 → ℝ) : sqrtDET δ x =
    ![(x 0 + δ 0 * x 1 * x 2) /
        (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      (x 1 + δ 1 * x 0 * x 2) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      (x 2 + δ 2 * x 0 * x 1) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2))] := by rfl
@[simp] theorem sqrtDET_zero (δ x : Fin 3 → ℝ) : sqrtDET δ x 0 = (x 0 + δ 0 * x 1 * x 2) /
    (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)) := by rfl
@[simp] theorem sqrtDET_one (δ x : Fin 3 → ℝ) : sqrtDET δ x 1 = (x 1 + δ 1 * x 0 * x 2) /
    (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)) := by rfl
@[simp] theorem sqrtDET_two (δ x : Fin 3 → ℝ) : sqrtDET δ x 2 = (x 2 + δ 2 * x 0 * x 1) /
    (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2)) := by rfl

/-- Case (a) half-step involution `ι^a_{(ν / 2, δ)}`. -/
def invHalfA (δ x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(x 0 + δ 0 * x 1 * x 2) /
      (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
    (x 1 + δ 1 * x 0 * x 2) /
      (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
    -((x 2 + δ 2 * x 0 * x 1) /
      (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2)))]
theorem invHalfA_def : invHalfA = fun δ x ↦
    ![(x 0 + δ 0 * x 1 * x 2) /
        (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      (x 1 + δ 1 * x 0 * x 2) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      -((x 2 + δ 2 * x 0 * x 1) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2)))] := by rfl
theorem invHalfA_apply (δ x : Fin 3 → ℝ) : invHalfA δ x =
    ![(x 0 + δ 0 * x 1 * x 2) /
        (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      (x 1 + δ 1 * x 0 * x 2) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      -((x 2 + δ 2 * x 0 * x 1) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2)))] := by rfl
@[simp] theorem invHalfA_zero (δ x : Fin 3 → ℝ) : invHalfA δ x 0 = (x 0 + δ 0 * x 1 * x 2) /
    (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)) := by rfl
@[simp] theorem invHalfA_one (δ x : Fin 3 → ℝ) : invHalfA δ x 1 = (x 1 + δ 1 * x 0 * x 2) /
    (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)) := by rfl
@[simp] theorem invHalfA_two (δ x : Fin 3 → ℝ) : invHalfA δ x 2 = -((x 2 + δ 2 * x 0 * x 1) /
    (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2))) := by rfl

/-- Case (b) half-step involution `ι^b_{(ν / 2, δ)}`. -/
def invHalfB (δ x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-((x 0 - δ 0 * x 1 * x 2) /
      (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2))),
    (x 1 - δ 1 * x 0 * x 2) /
      (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
    (x 2 - δ 2 * x 0 * x 1) /
      (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2))]
theorem invHalfB_def : invHalfB = fun δ x ↦
    ![-((x 0 - δ 0 * x 1 * x 2) /
        (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2))),
      (x 1 - δ 1 * x 0 * x 2) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      (x 2 - δ 2 * x 0 * x 1) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2))] := by rfl
theorem invHalfB_apply (δ x : Fin 3 → ℝ) : invHalfB δ x =
    ![-((x 0 - δ 0 * x 1 * x 2) /
        (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2))),
      (x 1 - δ 1 * x 0 * x 2) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)),
      (x 2 - δ 2 * x 0 * x 1) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2))] := by rfl
@[simp] theorem invHalfB_zero (δ x : Fin 3 → ℝ) : invHalfB δ x 0 = -((x 0 - δ 0 * x 1 * x 2) /
    (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2))) := by rfl
@[simp] theorem invHalfB_one (δ x : Fin 3 → ℝ) : invHalfB δ x 1 = (x 1 - δ 1 * x 0 * x 2) /
    (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)) := by rfl
@[simp] theorem invHalfB_two (δ x : Fin 3 → ℝ) : invHalfB δ x 2 = (x 2 - δ 2 * x 0 * x 1) /
    (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2)) := by rfl

/-- Transformation of `1 - δ_2 δ_3 x_1²` under `sqrtDET`. -/
theorem one_sub_mul_sqrtDET_zero_sq {δ x : Fin 3 → ℝ}
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) :
    1 - δ 1 * δ 2 * sqrtDET δ x 0 ^ 2 =
      detDenom δ x / ((1 - δ 0 * δ 2 * x 1 ^ 2) * (1 - δ 0 * δ 1 * x 2 ^ 2)) := by
  have h12 := mul_ne_zero h1.ne' h2.ne'
  rw [sqrtDET_zero, div_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, detDenom_apply,
    eq_div_iff h12, sub_mul, mul_assoc (δ 1 * δ 2), div_mul_cancel₀ _ h12]; ring

/-- Transformation of `1 - δ_1 δ_3 x_2²` under `sqrtDET`. -/
theorem one_sub_mul_sqrtDET_one_sq {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) :
    1 - δ 0 * δ 2 * sqrtDET δ x 1 ^ 2 =
      detDenom δ x / ((1 - δ 1 * δ 2 * x 0 ^ 2) * (1 - δ 0 * δ 1 * x 2 ^ 2)) := by
  have h02 := mul_ne_zero h0.ne' h2.ne'
  rw [sqrtDET_one, div_pow, mul_pow, Real.sq_sqrt h0.le, Real.sq_sqrt h2.le, detDenom_apply,
    eq_div_iff h02, sub_mul, mul_assoc (δ 0 * δ 2), div_mul_cancel₀ _ h02]; ring

/-- Transformation of `1 - δ_1 δ_2 x_3²` under `sqrtDET`. -/
theorem one_sub_mul_sqrtDET_two_sq {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) :
    1 - δ 0 * δ 1 * sqrtDET δ x 2 ^ 2 =
      detDenom δ x / ((1 - δ 1 * δ 2 * x 0 ^ 2) * (1 - δ 0 * δ 2 * x 1 ^ 2)) := by
  have h01 := mul_ne_zero h0.ne' h1.ne'
  rw [sqrtDET_two, div_pow, mul_pow, Real.sq_sqrt h0.le, Real.sq_sqrt h1.le, detDenom_apply,
    eq_div_iff h01, sub_mul, mul_assoc (δ 0 * δ 1), div_mul_cancel₀ _ h01]; ring

/-- Positivity preservation of all three radical factors under `sqrtDET`. -/
theorem sqrtDET_radicals_pos {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : 0 < detDenom δ x) :
    0 < 1 - δ 1 * δ 2 * sqrtDET δ x 0 ^ 2 ∧ 0 < 1 - δ 0 * δ 2 * sqrtDET δ x 1 ^ 2 ∧
    0 < 1 - δ 0 * δ 1 * sqrtDET δ x 2 ^ 2 := by
  rw [one_sub_mul_sqrtDET_zero_sq h1 h2, one_sub_mul_sqrtDET_one_sq h0 h2,
    one_sub_mul_sqrtDET_two_sq h0 h1]
  exact ⟨by positivity, by positivity, by positivity⟩

private theorem div_div_div_cancel_pair {D a b c : ℝ} (hD : D ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) : (D / (a * b)) / (D / (a * c)) = c / b := by
  field_simp

/-- Conservation of `F_1, F_2, F_3` under `sqrtDET`. -/
theorem conservedF_sqrtDET {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : detDenom δ x ≠ 0) :
    conservedF1 δ (sqrtDET δ x) = conservedF1 δ x ∧
    conservedF2 δ (sqrtDET δ x) = conservedF2 δ x ∧
    conservedF3 δ (sqrtDET δ x) = conservedF3 δ x := by
  have h1' : 1 - δ 2 * δ 0 * sqrtDET δ x 1 ^ 2 =
      detDenom δ x / ((1 - δ 1 * δ 2 * x 0 ^ 2) * (1 - δ 0 * δ 1 * x 2 ^ 2)) := by
    have := one_sub_mul_sqrtDET_one_sq h0 h2; linarith
  have h1eq : 1 - δ 2 * δ 0 * x 1 ^ 2 = 1 - δ 0 * δ 2 * x 1 ^ 2 := by ring
  have hs0 := one_sub_mul_sqrtDET_zero_sq h1 h2; have hs2 := one_sub_mul_sqrtDET_two_sq h0 h1
  exact ⟨by simp only [conservedF1_apply]; rw [h1', hs2, h1eq]
            exact div_div_div_cancel_pair hD h0.ne' h2.ne' h1.ne',
    by simp only [conservedF2_apply]; rw [hs2, hs0, mul_comm (1 - δ 1 * δ 2 * x 0 ^ 2)]
       exact div_div_div_cancel_pair hD h1.ne' h0.ne' h2.ne',
    by simp only [conservedF3_apply]; rw [hs0, h1', h1eq, mul_comm (1 - δ 0 * δ 2 * x 1 ^ 2),
         mul_comm (1 - δ 1 * δ 2 * x 0 ^ 2)]
       exact div_div_div_cancel_pair hD h2.ne' h1.ne' h0.ne'⟩

private theorem sqrtDET_sqrt_factors {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : 0 < detDenom δ x) :
    Real.sqrt (1 - δ 1 * δ 2 * sqrtDET δ x 0 ^ 2) = Real.sqrt (detDenom δ x) /
        (Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)) ∧
    Real.sqrt (1 - δ 0 * δ 2 * sqrtDET δ x 1 ^ 2) = Real.sqrt (detDenom δ x) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 1 * x 2 ^ 2)) ∧
    Real.sqrt (1 - δ 0 * δ 1 * sqrtDET δ x 2 ^ 2) = Real.sqrt (detDenom δ x) /
        (Real.sqrt (1 - δ 1 * δ 2 * x 0 ^ 2) * Real.sqrt (1 - δ 0 * δ 2 * x 1 ^ 2)) :=
  ⟨by rw [one_sub_mul_sqrtDET_zero_sq h1 h2, Real.sqrt_div hD.le, Real.sqrt_mul h1.le],
   by rw [one_sub_mul_sqrtDET_one_sq h0 h2, Real.sqrt_div hD.le, Real.sqrt_mul h0.le],
   by rw [one_sub_mul_sqrtDET_two_sq h0 h1, Real.sqrt_div hD.le, Real.sqrt_mul h0.le]⟩

private theorem sqrtDET_comp_coord {a b c d0 d1 d2 ra rb rc sD D : ℝ}
    (hra : ra ≠ 0) (hrb : rb ≠ 0) (hrc : rc ≠ 0) (hsD : sD ≠ 0) (hD : D ≠ 0)
    (hra2 : ra ^ 2 = 1 - d1 * d2 * a ^ 2) (hD2 : sD ^ 2 = D) :
    ((a + d0 * b * c) / (rb * rc) +
        d0 * ((b + d1 * a * c) / (ra * rc)) * ((c + d2 * a * b) / (ra * rb))) /
      ((sD / (ra * rc)) * (sD / (ra * rb))) =
      (a + 2 * d0 * b * c + a * (-d1 * d2 * a ^ 2 + d0 * d2 * b ^ 2 + d0 * d1 * c ^ 2)) / D := by
  field_simp [hra, hrb, hrc, hsD, hD]
  linear_combination (a + d0 * b * c) * D * hra2 -
    (a + 2 * d0 * b * c + a * (-d1 * d2 * a ^ 2 + d0 * d2 * b ^ 2 + d0 * d1 * c ^ 2)) * hD2

private theorem sqrtDET_neg_comp_coord {a b c d0 d1 d2 ra rb rc sD D : ℝ}
    (hra : ra ≠ 0) (hrb : rb ≠ 0) (hrc : rc ≠ 0) (hsD : sD ≠ 0)
    (hra2 : ra ^ 2 = 1 - d1 * d2 * a ^ 2) (hD2 : sD ^ 2 = D)
    (hDdef : D = 1 - d1 * d2 * a ^ 2 - d0 * d2 * b ^ 2 - d0 * d1 * c ^ 2 -
      2 * d0 * d1 * d2 * a * b * c) :
    ((a + d0 * b * c) / (rb * rc) +
        -d0 * ((b + d1 * a * c) / (ra * rc)) * ((c + d2 * a * b) / (ra * rb))) /
      ((sD / (ra * rc)) * (sD / (ra * rb))) = a := by
  field_simp [hra, hrb, hrc, hsD]
  linear_combination (a + d0 * b * c) * hra2 - a * hD2 - a * hDdef

/-- Iterating `sqrtDET δ` twice recovers `discreteEulerTop δ`. -/
theorem sqrtDET_comp_self {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : 0 < detDenom δ x) :
    sqrtDET δ (sqrtDET δ x) = discreteEulerTop δ x := by
  have ⟨hs0, hs1, hs2⟩ := sqrtDET_sqrt_factors h0 h1 h2 hD
  have hr0p := (Real.sqrt_pos.2 h0).ne'; have hr1p := (Real.sqrt_pos.2 h1).ne'
  have hr2p := (Real.sqrt_pos.2 h2).ne'; have hDp := (Real.sqrt_pos.2 hD).ne'
  ext i; fin_cases i
  · change sqrtDET δ (sqrtDET δ x) 0 = discreteEulerTop δ x 0
    rw [sqrtDET_zero, hs1, hs2, sqrtDET_zero, sqrtDET_one, sqrtDET_two, discreteEulerTop_zero]
    exact sqrtDET_comp_coord hr0p hr1p hr2p hDp hD.ne' (Real.sq_sqrt h0.le) (Real.sq_sqrt hD.le)
  · change sqrtDET δ (sqrtDET δ x) 1 = discreteEulerTop δ x 1
    rw [sqrtDET_one, hs0, hs2, sqrtDET_zero, sqrtDET_one, sqrtDET_two, discreteEulerTop_one]
    convert sqrtDET_comp_coord (a := x 1) (b := x 0) (c := x 2) (d0 := δ 1) (d1 := δ 0) (d2 := δ 2)
      hr1p hr0p hr2p hDp hD.ne' (Real.sq_sqrt h1.le) (Real.sq_sqrt hD.le) using 1 <;> ring
  · change sqrtDET δ (sqrtDET δ x) 2 = discreteEulerTop δ x 2
    rw [sqrtDET_two, hs0, hs1, sqrtDET_zero, sqrtDET_one, sqrtDET_two, discreteEulerTop_two]
    convert sqrtDET_comp_coord (a := x 2) (b := x 0) (c := x 1) (d0 := δ 2) (d1 := δ 0) (d2 := δ 1)
      hr2p hr0p hr1p hDp hD.ne' (Real.sq_sqrt h2.le) (Real.sq_sqrt hD.le) using 1 <;> ring

/-- Reversing the sign of `δ` yields the inverse of `sqrtDET δ`. -/
theorem sqrtDET_neg_comp {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : 0 < detDenom δ x) :
    sqrtDET (-δ) (sqrtDET δ x) = x := by
  have ⟨hs0, hs1, hs2⟩ := sqrtDET_sqrt_factors h0 h1 h2 hD
  have hr0p := (Real.sqrt_pos.2 h0).ne'; have hr1p := (Real.sqrt_pos.2 h1).ne'
  have hr2p := (Real.sqrt_pos.2 h2).ne'; have hDp := (Real.sqrt_pos.2 hD).ne'
  have hDdef := detDenom_apply δ x
  ext i; fin_cases i
  · change sqrtDET (-δ) (sqrtDET δ x) 0 = x 0
    rw [sqrtDET_zero]; simp only [Pi.neg_apply, neg_mul_neg]
    rw [hs1, hs2, sqrtDET_zero, sqrtDET_one, sqrtDET_two]
    exact sqrtDET_neg_comp_coord hr0p hr1p hr2p hDp (Real.sq_sqrt h0.le) (Real.sq_sqrt hD.le) hDdef
  · change sqrtDET (-δ) (sqrtDET δ x) 1 = x 1
    rw [sqrtDET_one]; simp only [Pi.neg_apply, neg_mul_neg]
    rw [hs0, hs2, sqrtDET_zero, sqrtDET_one, sqrtDET_two]
    convert sqrtDET_neg_comp_coord (a := x 1) (b := x 0) (c := x 2) (d0 := δ 1) (d1 := δ 0)
      (d2 := δ 2) hr1p hr0p hr2p hDp (Real.sq_sqrt h1.le) (Real.sq_sqrt hD.le)
      (by linear_combination hDdef) using 1; ring
  · change sqrtDET (-δ) (sqrtDET δ x) 2 = x 2
    rw [sqrtDET_two]; simp only [Pi.neg_apply, neg_mul_neg]
    rw [hs0, hs1, sqrtDET_zero, sqrtDET_one, sqrtDET_two]
    convert sqrtDET_neg_comp_coord (a := x 2) (b := x 0) (c := x 1) (d0 := δ 2) (d1 := δ 0)
      (d2 := δ 1) hr2p hr0p hr1p hDp (Real.sq_sqrt h2.le) (Real.sq_sqrt hD.le)
      (by linear_combination hDdef) using 1; ring

/-- Expression of `invHalfA δ` as `z`-reflection of `sqrtDET δ`. -/
theorem invHalfA_eq_reflect_sqrtDET (δ x : Fin 3 → ℝ) :
    invHalfA δ x = ![sqrtDET δ x 0, sqrtDET δ x 1, -sqrtDET δ x 2] := by
  ext i; fin_cases i <;> simp

/-- Expression of `invHalfB δ` as `x`-reflection of `sqrtDET (-δ)`. -/
theorem invHalfB_eq_reflect_sqrtDET (δ x : Fin 3 → ℝ) :
    invHalfB δ x = ![-sqrtDET (-δ) x 0, sqrtDET (-δ) x 1, sqrtDET (-δ) x 2] := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, invHalfB_zero,
        invHalfB_one, invHalfB_two, sqrtDET_zero, sqrtDET_one, sqrtDET_two, cons_val_zero,
        cons_val_one, cons_val, Pi.neg_apply, neg_mul_neg]; ring

private theorem sqrtDET_reflect_z (δ x : Fin 3 → ℝ) :
    sqrtDET δ ![x 0, x 1, -x 2] = ![sqrtDET (-δ) x 0, sqrtDET (-δ) x 1, -sqrtDET (-δ) x 2] := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, sqrtDET_zero,
        sqrtDET_one, sqrtDET_two, cons_val_zero, cons_val_one, cons_val, Pi.neg_apply,
        neg_mul_neg, neg_sq]; ring

private theorem sqrtDET_reflect_x (δ x : Fin 3 → ℝ) :
    sqrtDET δ ![-x 0, x 1, x 2] = ![-sqrtDET (-δ) x 0, sqrtDET (-δ) x 1, sqrtDET (-δ) x 2] := by
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, sqrtDET_zero,
        sqrtDET_one, sqrtDET_two, cons_val_zero, cons_val_one, cons_val, Pi.neg_apply,
        neg_mul_neg, neg_sq]; ring

/-- Conservation of `F_1, F_2, F_3` under `invHalfA`. -/
theorem conservedF_invHalfA {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : detDenom δ x ≠ 0) :
    conservedF1 δ (invHalfA δ x) = conservedF1 δ x ∧
    conservedF2 δ (invHalfA δ x) = conservedF2 δ x ∧
    conservedF3 δ (invHalfA δ x) = conservedF3 δ x := by
  have ⟨hF1, hF2, hF3⟩ := conservedF_sqrtDET h0 h1 h2 hD; rw [invHalfA_eq_reflect_sqrtDET]
  exact ⟨by simpa [conservedF1_apply, neg_sq] using hF1,
    by simpa [conservedF2_apply, neg_sq] using hF2, by simpa [conservedF3_apply] using hF3⟩

/-- Conservation of `F_1, F_2, F_3` under `invHalfB`. -/
theorem conservedF_invHalfB {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : detDenom (-δ) x ≠ 0) :
    conservedF1 δ (invHalfB δ x) = conservedF1 δ x ∧
    conservedF2 δ (invHalfB δ x) = conservedF2 δ x ∧
    conservedF3 δ (invHalfB δ x) = conservedF3 δ x := by
  have ⟨hF1, hF2, hF3⟩ := conservedF_sqrtDET (δ := -δ) (by simpa using h0) (by simpa using h1)
    (by simpa using h2) hD
  simp only [conservedF1_neg_delta, conservedF2_neg_delta, conservedF3_neg_delta] at hF1 hF2 hF3
  rw [invHalfB_eq_reflect_sqrtDET]
  exact ⟨by simpa [conservedF1_apply] using hF1,
    by simpa [conservedF2_apply, neg_sq] using hF2, by simpa [conservedF3_apply, neg_sq] using hF3⟩

/-- Involutivity of `invHalfA δ`. -/
theorem invHalfA_involutive {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : 0 < detDenom δ x) :
    invHalfA δ (invHalfA δ x) = x := by
  rw [invHalfA_eq_reflect_sqrtDET, invHalfA_eq_reflect_sqrtDET, sqrtDET_reflect_z]
  ext i; fin_cases i <;> simp [congrFun (sqrtDET_neg_comp h0 h1 h2 hD) _]

/-- Involutivity of `invHalfB δ`. -/
theorem invHalfB_involutive {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : 0 < detDenom (-δ) x) :
    invHalfB δ (invHalfB δ x) = x := by
  have hinv := sqrtDET_neg_comp (δ := -δ) (by simpa using h0) (by simpa using h1)
    (by simpa using h2) hD
  rw [neg_neg] at hinv
  rw [invHalfB_eq_reflect_sqrtDET, invHalfB_eq_reflect_sqrtDET, sqrtDET_reflect_x]
  ext i; fin_cases i <;> simp [congrFun hinv _]

/-- Factorization of `discreteEulerTop δ` as `invHalfA (-δ) ∘ invHalfA δ`. -/
theorem invHalfA_neg_comp {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : 0 < detDenom δ x) :
    invHalfA (-δ) (invHalfA δ x) = discreteEulerTop δ x := by
  rw [invHalfA_eq_reflect_sqrtDET, invHalfA_eq_reflect_sqrtDET, sqrtDET_reflect_z, neg_neg]
  ext i; fin_cases i <;> simp [congrFun (sqrtDET_comp_self h0 h1 h2 hD) _]

/-- Factorization of `discreteEulerTop δ` as `invHalfB δ ∘ invHalfB (-δ)`. -/
theorem invHalfB_comp_neg {δ x : Fin 3 → ℝ}
    (h0 : 0 < 1 - δ 1 * δ 2 * x 0 ^ 2) (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2)
    (h2 : 0 < 1 - δ 0 * δ 1 * x 2 ^ 2) (hD : 0 < detDenom δ x) :
    invHalfB δ (invHalfB (-δ) x) = discreteEulerTop δ x := by
  rw [invHalfB_eq_reflect_sqrtDET, invHalfB_eq_reflect_sqrtDET, neg_neg, sqrtDET_reflect_x, neg_neg]
  ext i; fin_cases i <;> simp [congrFun (sqrtDET_comp_self h0 h1 h2 hD) _]

/-! ### Sign preservation along `discreteEulerTop` -/

/-- On Case (a) points (`F_2 > 1`), `discreteEulerTop δ` preserves the strict sign of `x 2`. -/
theorem x2_mul_discreteEulerTop_pos_of_caseA {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) (hF2 : 1 < conservedF2 δ x) (hD : 0 < detDenom δ x) :
    0 < x 2 * discreteEulerTop δ x 2 := by
  have step : ∀ {z : Fin 3 → ℝ}, 0 < 1 - δ 1 * δ 2 * z 0 ^ 2 → 0 < 1 - δ 0 * δ 2 * z 1 ^ 2 →
      1 < conservedF2 δ z → 0 < z 2 * sqrtDET δ z 2 := fun {z} hz0 hz1 hzF2 ↦ by
    rw [sqrtDET_two, ← mul_div_assoc]
    exact div_pos (x2_mul_add_pos_of_caseA h02 h12 hz1 hzF2)
      (mul_pos (Real.sqrt_pos.2 hz0) (Real.sqrt_pos.2 hz1))
  have ⟨hd0, hd2, _, _, _, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have ⟨hy0, hy1, _⟩ := sqrtDET_radicals_pos hd0 h1 hd2 hD
  have hxy := step hd0 h1 hF2
  have hyz := step hy0 hy1 (by rwa [(conservedF_sqrtDET hd0 h1 hd2 hD.ne').2.1])
  rw [congrFun (sqrtDET_comp_self hd0 h1 hd2 hD) 2] at hyz
  exact pos_of_mul_pos_right (by
    rw [show sqrtDET δ x 2 ^ 2 * (x 2 * discreteEulerTop δ x 2) =
      (x 2 * sqrtDET δ x 2) * (sqrtDET δ x 2 * discreteEulerTop δ x 2) by ring]
    exact mul_pos hxy hyz) (sq_nonneg _)

/-- On Case (b) points (`F_2 < 1`), `discreteEulerTop δ` preserves the strict sign of `x 0`. -/
theorem x0_mul_discreteEulerTop_pos_of_caseB {δ x : Fin 3 → ℝ}
    (h02 : 0 < δ 0 * δ 2) (h12 : δ 1 * δ 2 < 0) (h01 : δ 0 * δ 1 < 0)
    (h1 : 0 < 1 - δ 0 * δ 2 * x 1 ^ 2) (hF2 : conservedF2 δ x < 1) (hD : 0 < detDenom δ x) :
    0 < x 0 * discreteEulerTop δ x 0 := by
  have step : ∀ {z : Fin 3 → ℝ}, 0 < 1 - δ 0 * δ 2 * z 1 ^ 2 → 0 < 1 - δ 0 * δ 1 * z 2 ^ 2 →
      conservedF2 δ z < 1 → 0 < z 0 * sqrtDET δ z 0 := fun {z} hz1 hz2 hzF2 ↦ by
    rw [sqrtDET_zero, ← mul_div_assoc]
    exact div_pos (x0_mul_add_pos_of_caseB h02 h12 h01 hz1 hzF2)
      (mul_pos (Real.sqrt_pos.2 hz1) (Real.sqrt_pos.2 hz2))
  have ⟨hd0, hd2, _, _, _, _⟩ := conserved_facts_of_pair_signs h12 h01 h1
  have ⟨_, hy1, hy2⟩ := sqrtDET_radicals_pos hd0 h1 hd2 hD
  have hxy := step h1 hd2 hF2
  have hyz := step hy1 hy2 (by rwa [(conservedF_sqrtDET hd0 h1 hd2 hD.ne').2.1])
  rw [congrFun (sqrtDET_comp_self hd0 h1 hd2 hD) 0] at hyz
  exact pos_of_mul_pos_right (by
    rw [show sqrtDET δ x 0 ^ 2 * (x 0 * discreteEulerTop δ x 0) =
      (x 0 * sqrtDET δ x 0) * (sqrtDET δ x 0 * discreteEulerTop δ x 0) by ring]
    exact mul_pos hxy hyz) (sq_nonneg _)

end Papers.arxiv_2206_12003
