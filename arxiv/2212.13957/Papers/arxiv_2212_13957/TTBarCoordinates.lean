module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13957.ClassicalCharges
public import Papers.arxiv_2212_13957.ContoursCircumference

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamical TTbar Coordinate Transformation and Contour Relations

Formalization of Section 4.1 (`\eqref{eqn:w(x)}`–`\eqref{lasthope}`, Eqs. (4.1)–(4.25),
Figures `Diretto.png` and `Inverso.png`) of Aramini–Brizio–Negro–Tateo (`arXiv:2212.13957v1`)
under standard Lean axioms:

* Dynamical coordinate Jacobian `ttbJacobianT`, inverse `ttbJacobianTInv`, and determinant
  `ttbDelta` (`\eqref{eqn:w(x)}`–`\eqref{w:x}`).
* Independent complexified coordinates `(w, \bar w)` via `bivarFieldOneFormIntegral`,
  `pairChiralEnergy`, `pairAntiChiralEnergy`, `pairClassicalEnergy`, `pairClassicalMomentum`,
  open-contour 1-form pullback (`\eqref{eqn:Perint}`–`\eqref{x:w}`), and non-conjugacy
  `ttb_nonconjugate_contour_of_stress_ne` (`(T_2)^* - \bar T_2 ≠ 0`).
* 2D Wirtinger chain rules (`partialW`, `partialWBar`), exterior-derivative pullback
  `delZBar_bivarOneFormPullback_sub_delZ`, closedness preservation
  `deformed_stress_closed_of_ttbJacobian`, real-slice corollary
  `deformedStress_closed_of_shGSolution`, and non-conjugate witness
  `deformed_stress_closed_nonconjugate_witness`.
* Forward and inverse open-contour circumference and Minkowski-boost relations
  (`\eqref{eqn:R0}`–`\eqref{lasthope}`), including `tendsto_ttb_forward_from_wMapDiff` and
  `classical_ttb_boost_from_contours`.

## Formalization Notes
None.
-/

public section

open Complex Filter Matrix MeasureTheory Set TauCeti intervalIntegral
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2212_13957

/-! ### Section 4.1: Dynamical coordinate Jacobian and stress-energy pullback -/

section JacobianAndPullback

/-- Determinant factor `Δ = (1 + 2 t Θ₀)² - 4 t² T₂ \bar T₂` of the dynamical coordinate map. -/
def ttbDelta (t : ℝ) (T2 T2Bar Θ0 : ℂ) : ℂ :=
  (1 + 2 * (t : ℂ) * Θ0) ^ 2 - 4 * (t : ℂ) ^ 2 * T2 * T2Bar

/-- Forward transposed Jacobian matrix `J^T` mapping `(dx, d\bar x)` to `(dw, d\bar w)`. -/
noncomputable def ttbJacobianT (t : ℝ) (T2 T2Bar Θ0 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ttbDelta t T2 T2Bar Θ0)⁻¹ •
    !![1 + 2 * (t : ℂ) * Θ0, -2 * (t : ℂ) * T2Bar; -2 * (t : ℂ) * T2, 1 + 2 * (t : ℂ) * Θ0]

/-- Inverse transposed Jacobian matrix `(J^T)⁻¹` mapping `(dw, d\bar w)` to `(dx, d\bar x)`. -/
def ttbJacobianTInv (t : ℝ) (T2 T2Bar Θ0 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + 2 * (t : ℂ) * Θ0, 2 * (t : ℂ) * T2Bar; 2 * (t : ℂ) * T2, 1 + 2 * (t : ℂ) * Θ0]

lemma ttbDelta_def : ttbDelta = fun (t : ℝ) (T2 T2Bar Θ0 : ℂ) ↦
    (1 + 2 * (t : ℂ) * Θ0) ^ 2 - 4 * (t : ℂ) ^ 2 * T2 * T2Bar := by rfl
lemma ttbJacobianT_def : ttbJacobianT = fun (t : ℝ) (T2 T2Bar Θ0 : ℂ) ↦
    (ttbDelta t T2 T2Bar Θ0)⁻¹ • !![1 + 2 * (t : ℂ) * Θ0, -2 * (t : ℂ) * T2Bar;
      -2 * (t : ℂ) * T2, 1 + 2 * (t : ℂ) * Θ0] := by rfl
lemma ttbJacobianTInv_def : ttbJacobianTInv = fun (t : ℝ) (T2 T2Bar Θ0 : ℂ) ↦
    !![1 + 2 * (t : ℂ) * Θ0, 2 * (t : ℂ) * T2Bar;
      2 * (t : ℂ) * T2, 1 + 2 * (t : ℂ) * Θ0] := by rfl
@[simp] lemma ttbDelta_apply (t : ℝ) (T2 T2Bar Θ0 : ℂ) :
    ttbDelta t T2 T2Bar Θ0 = (1 + 2 * (t : ℂ) * Θ0) ^ 2 - 4 * (t : ℂ) ^ 2 * T2 * T2Bar := by rfl
lemma ttbDelta_zero (T2 T2Bar Θ0 : ℂ) : ttbDelta 0 T2 T2Bar Θ0 = 1 := by simp
@[simp] lemma ttbJacobianT_zero (T2 T2Bar Θ0 : ℂ) : ttbJacobianT 0 T2 T2Bar Θ0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ttbJacobianT_def]
@[simp] lemma ttbJacobianTInv_zero (T2 T2Bar Θ0 : ℂ) : ttbJacobianTInv 0 T2 T2Bar Θ0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ttbJacobianTInv_def]

/-- The determinant of `(J^T)⁻¹` equals `ttbDelta`. -/
theorem det_ttbJacobianTInv (t : ℝ) (T2 T2Bar Θ0 : ℂ) :
    (ttbJacobianTInv t T2 T2Bar Θ0).det = ttbDelta t T2 T2Bar Θ0 := by
  rw [ttbJacobianTInv_def, Matrix.det_fin_two_of, ttbDelta_apply]; ring

/-- The determinant of `J^T` equals `(ttbDelta)⁻¹` whenever `ttbDelta ≠ 0`. -/
theorem det_ttbJacobianT {t : ℝ} {T2 T2Bar Θ0 : ℂ} (hΔ : ttbDelta t T2 T2Bar Θ0 ≠ 0) :
    (ttbJacobianT t T2 T2Bar Θ0).det = (ttbDelta t T2 T2Bar Θ0)⁻¹ := by
  rw [ttbJacobianT_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of,
    show (1 + 2 * (t : ℂ) * Θ0) * (1 + 2 * (t : ℂ) * Θ0) -
      (-2 * (t : ℂ) * T2Bar) * (-2 * (t : ℂ) * T2) = ttbDelta t T2 T2Bar Θ0 by
        rw [ttbDelta_apply]; ring]
  field_simp [hΔ]

/-- Right inverse relation `J^T * (J^T)⁻¹ = 1` whenever `ttbDelta ≠ 0`. -/
theorem ttbJacobianT_mul_inv {t : ℝ} {T2 T2Bar Θ0 : ℂ} (hΔ : ttbDelta t T2 T2Bar Θ0 ≠ 0) :
    ttbJacobianT t T2 T2Bar Θ0 * ttbJacobianTInv t T2 T2Bar Θ0 = 1 := by
  rw [← Matrix.ext_iff]
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  all_goals simp only [ttbJacobianT_def, ttbJacobianTInv_def, Matrix.mul_apply, Matrix.smul_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    smul_eq_mul]
  · field_simp [hΔ]; rw [ttbDelta_apply]; ring
  · ring
  · ring
  · field_simp [hΔ]; rw [ttbDelta_apply]; ring

/-- Left inverse relation `(J^T)⁻¹ * J^T = 1` whenever `ttbDelta ≠ 0`. -/
theorem ttbJacobianTInv_mul {t : ℝ} {T2 T2Bar Θ0 : ℂ} (hΔ : ttbDelta t T2 T2Bar Θ0 ≠ 0) :
    ttbJacobianTInv t T2 T2Bar Θ0 * ttbJacobianT t T2 T2Bar Θ0 = 1 := by
  rw [← Matrix.ext_iff]
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  all_goals simp only [ttbJacobianT_def, ttbJacobianTInv_def, Matrix.mul_apply, Matrix.smul_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    smul_eq_mul]
  · field_simp [hΔ]; rw [ttbDelta_apply]; ring
  · ring
  · ring
  · field_simp [hΔ]; rw [ttbDelta_apply]; ring

/-- Explicit component expansion of `(dw, d\bar w) = J^T (dx, d\bar x)`. -/
theorem ttbJacobianT_mulVec (t : ℝ) (T2 T2Bar Θ0 dx dxBar : ℂ) :
    ttbJacobianT t T2 T2Bar Θ0 *ᵥ ![dx, dxBar] =
      ![(dx + 2 * (t : ℂ) * Θ0 * dx - 2 * (t : ℂ) * T2Bar * dxBar) / ttbDelta t T2 T2Bar Θ0,
        (dxBar + 2 * (t : ℂ) * Θ0 * dxBar - 2 * (t : ℂ) * T2 * dx) / ttbDelta t T2 T2Bar Θ0] := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [ttbJacobianT_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    div_eq_mul_inv]
  exact ⟨by ring, by ring⟩

/-- Deformed holomorphic stress-energy component `T₂(x, t) = T₂(w(x), 0) / Δ`. -/
noncomputable def deformedT2 (t : ℝ) (T2 T2Bar Θ0 : ℂ) : ℂ := T2 / ttbDelta t T2 T2Bar Θ0
/-- Deformed anti-holomorphic stress-energy component `\bar T₂(x, t) = \bar T₂(w(x), 0) / Δ`. -/
noncomputable def deformedT2Bar (t : ℝ) (T2 T2Bar Θ0 : ℂ) : ℂ := T2Bar / ttbDelta t T2 T2Bar Θ0
/-- Deformed trace component `Θ₀(x, t) = (Θ₀ + 2 t (Θ₀² - T₂ \bar T₂)) / Δ`. -/
noncomputable def deformedTheta0 (t : ℝ) (T2 T2Bar Θ0 : ℂ) : ℂ :=
  (Θ0 + 2 * (t : ℂ) * (Θ0 ^ 2 - T2 * T2Bar)) / ttbDelta t T2 T2Bar Θ0
lemma deformedT2_def :
    deformedT2 = fun (t : ℝ) T2 T2Bar Θ0 ↦ T2 / ttbDelta t T2 T2Bar Θ0 := by rfl
lemma deformedT2Bar_def :
    deformedT2Bar = fun (t : ℝ) T2 T2Bar Θ0 ↦ T2Bar / ttbDelta t T2 T2Bar Θ0 := by rfl
lemma deformedTheta0_def : deformedTheta0 = fun (t : ℝ) T2 T2Bar Θ0 ↦
    (Θ0 + 2 * (t : ℂ) * (Θ0 ^ 2 - T2 * T2Bar)) / ttbDelta t T2 T2Bar Θ0 := by rfl
@[simp] lemma deformedT2_apply (t : ℝ) (T2 T2Bar Θ0 : ℂ) :
    deformedT2 t T2 T2Bar Θ0 = T2 / ttbDelta t T2 T2Bar Θ0 := by rfl
@[simp] lemma deformedT2Bar_apply (t : ℝ) (T2 T2Bar Θ0 : ℂ) :
    deformedT2Bar t T2 T2Bar Θ0 = T2Bar / ttbDelta t T2 T2Bar Θ0 := by rfl
@[simp] lemma deformedTheta0_apply (t : ℝ) (T2 T2Bar Θ0 : ℂ) : deformedTheta0 t T2 T2Bar Θ0 =
    (Θ0 + 2 * (t : ℂ) * (Θ0 ^ 2 - T2 * T2Bar)) / ttbDelta t T2 T2Bar Θ0 := by rfl
lemma deformedT2_zero (T2 T2Bar Θ0 : ℂ) : deformedT2 0 T2 T2Bar Θ0 = T2 := by simp
lemma deformedT2Bar_zero (T2 T2Bar Θ0 : ℂ) : deformedT2Bar 0 T2 T2Bar Θ0 = T2Bar := by simp
lemma deformedTheta0_zero (T2 T2Bar Θ0 : ℂ) : deformedTheta0 0 T2 T2Bar Θ0 = Θ0 := by simp

/-- Chiral and anti-chiral 1-form pullback invariance under `(dw, d\bar w) = J^T (dx, d\bar x)`. -/
theorem ttb_oneForm_pullback {t : ℝ} {T2 T2Bar Θ0 dx dxBar dw dwBar : ℂ}
    (hw : ![dw, dwBar] = ttbJacobianT t T2 T2Bar Θ0 *ᵥ ![dx, dxBar]) :
    T2 * dw + Θ0 * dwBar =
        deformedT2 t T2 T2Bar Θ0 * dx + deformedTheta0 t T2 T2Bar Θ0 * dxBar ∧
      Θ0 * dw + T2Bar * dwBar =
        deformedTheta0 t T2 T2Bar Θ0 * dx + deformedT2Bar t T2 T2Bar Θ0 * dxBar := by
  rw [ttbJacobianT_mulVec] at hw
  have hdw := congrFun hw 0; have hdwB := congrFun hw 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdw hdwB
  rw [hdw, hdwB, deformedT2_apply, deformedT2Bar_apply, deformedTheta0_apply]
  exact ⟨by ring, by ring⟩

/-- Simplified forward differential coordinate relation in terms of the deformed stress tensor. -/
theorem ttb_dw_eq_dx_sub_deformed {t : ℝ} {T2 T2Bar Θ0 dx dxBar dw dwBar : ℂ}
    (hΔ : ttbDelta t T2 T2Bar Θ0 ≠ 0)
    (hw : ![dw, dwBar] = ttbJacobianT t T2 T2Bar Θ0 *ᵥ ![dx, dxBar]) :
    dw = dx - 2 * (t : ℂ) *
        (deformedTheta0 t T2 T2Bar Θ0 * dx + deformedT2Bar t T2 T2Bar Θ0 * dxBar) ∧
      dwBar = dxBar - 2 * (t : ℂ) *
        (deformedTheta0 t T2 T2Bar Θ0 * dxBar + deformedT2 t T2 T2Bar Θ0 * dx) := by
  rw [ttbJacobianT_mulVec] at hw
  have hdw := congrFun hw 0; have hdwB := congrFun hw 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdw hdwB
  rw [hdw, hdwB, deformedT2_apply, deformedT2Bar_apply, deformedTheta0_apply]
  exact ⟨by field_simp [hΔ]; rw [ttbDelta_apply]; ring,
    by field_simp [hΔ]; rw [ttbDelta_apply]; ring⟩

/-- Inverse differential coordinate relation `(dx, d\bar x)` in terms of `(dw, d\bar w)`. -/
theorem ttb_dx_eq_dw_add_undeformed {t : ℝ} {T2 T2Bar Θ0 dx dxBar dw dwBar : ℂ}
    (hΔ : ttbDelta t T2 T2Bar Θ0 ≠ 0)
    (hw : ![dw, dwBar] = ttbJacobianT t T2 T2Bar Θ0 *ᵥ ![dx, dxBar]) :
    dx = dw + 2 * (t : ℂ) * (Θ0 * dw + T2Bar * dwBar) ∧
      dxBar = dwBar + 2 * (t : ℂ) * (Θ0 * dwBar + T2 * dw) := by
  have hinv : ![dx, dxBar] = ttbJacobianTInv t T2 T2Bar Θ0 *ᵥ ![dw, dwBar] := by
    rw [hw, Matrix.mulVec_mulVec, ttbJacobianTInv_mul hΔ, Matrix.one_mulVec]
  have hdx := congrFun hinv 0; have hdxB := congrFun hinv 1
  simp only [ttbJacobianTInv_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdx hdxB
  exact ⟨by linear_combination hdx, by linear_combination hdxB⟩

/-- Non-conjugacy of transformed contour differentials `dw` and `d\bar w` when `t ≠ 0`, `dx ≠ 0`,
`(1 + 2 t Θ₀) / Δ` is real, and `conj (T₂ / Δ) ≠ \bar T₂ / Δ`. -/
theorem ttb_nonconjugate_contour_of_stress_ne {t : ℝ} {T2 T2Bar Θ0 dx dw dwBar : ℂ}
    (ht : t ≠ 0) (hdx : dx ≠ 0)
    (hreal : ((1 + 2 * (t : ℂ) * Θ0) / ttbDelta t T2 T2Bar Θ0).im = 0)
    (hne : conj (T2 / ttbDelta t T2 T2Bar Θ0) ≠ T2Bar / ttbDelta t T2 T2Bar Θ0)
    (hw : ![dw, dwBar] = ttbJacobianT t T2 T2Bar Θ0 *ᵥ ![dx, conj dx]) :
    dwBar ≠ conj dw := by
  rw [ttbJacobianT_mulVec] at hw
  have hdw := congrFun hw 0; have hdwB := congrFun hw 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdw hdwB
  set Δ := ttbDelta t T2 T2Bar Θ0; set a : ℂ := (1 + 2 * (t : ℂ) * Θ0) / Δ
  have ha : conj a = a := Complex.conj_eq_iff_im.mpr hreal
  have hdw' : dw = a * dx - 2 * (t : ℂ) * (T2Bar / Δ) * conj dx := by rw [hdw]; dsimp [a]; ring
  have hdwB' : dwBar = a * conj dx - 2 * (t : ℂ) * (T2 / Δ) * dx := by rw [hdwB]; dsimp [a]; ring
  intro heq
  have hdiff : dwBar - conj dw = -2 * (t : ℂ) * (T2 / Δ - conj (T2Bar / Δ)) * dx := by
    rw [hdwB', hdw']; simp only [map_sub, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_conj, ha]; ring
  rw [heq, sub_self] at hdiff
  have hzero := (mul_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_right hdx)).resolve_left
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht))
  have hconj := congrArg conj (sub_eq_zero.mp hzero)
  rw [Complex.conj_conj] at hconj; exact hne hconj

/-- Bivariate 1-form integral along an independent open curve pair `(γ, γBar)` on `[a, b]`. -/
noncomputable def bivarFieldOneFormIntegral (A B : ℂ × ℂ → ℂ) (γ γBar : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ s in a..b, (A (γ s, γBar s) * deriv γ s + B (γ s, γBar s) * deriv γBar s)
/-- Chiral classical energy on independent open contours `(γ, γBar)` over `[a, b]`. -/
noncomputable def pairChiralEnergy (M : ℝ) (T2 Θ0 : ℂ × ℂ → ℂ) (γ γBar : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((M : ℂ) / 4) * bivarFieldOneFormIntegral T2 Θ0 γ γBar a b
/-- Anti-chiral classical energy on independent open contours `(γ, γBar)` over `[a, b]`. -/
noncomputable def pairAntiChiralEnergy (M : ℝ) (T2Bar Θ0 : ℂ × ℂ → ℂ) (γ γBar : ℝ → ℂ)
    (a b : ℝ) : ℂ := ((M : ℂ) / 4) * bivarFieldOneFormIntegral Θ0 T2Bar γ γBar a b
/-- Classical total energy `E = \mathcal{E} + \bar{\mathcal{E}}` on independent open-contour
pairs `(γ₁, γ₁Bar)` and `(γ₂, γ₂Bar)`. -/
noncomputable def pairClassicalEnergy (M : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (γ1 γ1Bar : ℝ → ℂ)
    (a1 b1 : ℝ) (γ2 γ2Bar : ℝ → ℂ) (a2 b2 : ℝ) : ℂ :=
  pairChiralEnergy M T2 Θ0 γ1 γ1Bar a1 b1 + pairAntiChiralEnergy M T2Bar Θ0 γ2 γ2Bar a2 b2
/-- Classical total momentum `P = \mathcal{E} - \bar{\mathcal{E}}` on independent open-contour
pairs `(γ₁, γ₁Bar)` and `(γ₂, γ₂Bar)`. -/
noncomputable def pairClassicalMomentum (M : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (γ1 γ1Bar : ℝ → ℂ)
    (a1 b1 : ℝ) (γ2 γ2Bar : ℝ → ℂ) (a2 b2 : ℝ) : ℂ :=
  pairChiralEnergy M T2 Θ0 γ1 γ1Bar a1 b1 - pairAntiChiralEnergy M T2Bar Θ0 γ2 γ2Bar a2 b2

lemma bivarFieldOneFormIntegral_def : bivarFieldOneFormIntegral = fun A B γ γBar a b ↦
    ∫ s in a..b, (A (γ s, γBar s) * deriv γ s + B (γ s, γBar s) * deriv γBar s) := by rfl
lemma pairChiralEnergy_def : pairChiralEnergy = fun (M : ℝ) T2 Θ0 γ γBar a b ↦
    ((M : ℂ) / 4) * bivarFieldOneFormIntegral T2 Θ0 γ γBar a b := by rfl
lemma pairAntiChiralEnergy_def : pairAntiChiralEnergy = fun (M : ℝ) T2Bar Θ0 γ γBar a b ↦
    ((M : ℂ) / 4) * bivarFieldOneFormIntegral Θ0 T2Bar γ γBar a b := by rfl
lemma pairClassicalEnergy_def : pairClassicalEnergy =
    fun M T2 T2Bar Θ0 γ1 γ1Bar a1 b1 γ2 γ2Bar a2 b2 ↦ pairChiralEnergy M T2 Θ0 γ1 γ1Bar a1 b1 +
      pairAntiChiralEnergy M T2Bar Θ0 γ2 γ2Bar a2 b2 := by rfl
lemma pairClassicalMomentum_def : pairClassicalMomentum =
    fun M T2 T2Bar Θ0 γ1 γ1Bar a1 b1 γ2 γ2Bar a2 b2 ↦ pairChiralEnergy M T2 Θ0 γ1 γ1Bar a1 b1 -
      pairAntiChiralEnergy M T2Bar Θ0 γ2 γ2Bar a2 b2 := by rfl
@[simp] lemma bivarFieldOneFormIntegral_apply (A B : ℂ × ℂ → ℂ) (γ γBar : ℝ → ℂ) (a b : ℝ) :
    bivarFieldOneFormIntegral A B γ γBar a b =
      ∫ s in a..b, (A (γ s, γBar s) * deriv γ s + B (γ s, γBar s) * deriv γBar s) := by rfl
@[simp] lemma pairChiralEnergy_apply (M : ℝ) (T2 Θ0 : ℂ × ℂ → ℂ) (γ γBar : ℝ → ℂ) (a b : ℝ) :
    pairChiralEnergy M T2 Θ0 γ γBar a b =
      ((M : ℂ) / 4) * bivarFieldOneFormIntegral T2 Θ0 γ γBar a b := by rfl
@[simp] lemma pairAntiChiralEnergy_apply (M : ℝ) (T2Bar Θ0 : ℂ × ℂ → ℂ) (γ γBar : ℝ → ℂ)
    (a b : ℝ) : pairAntiChiralEnergy M T2Bar Θ0 γ γBar a b =
      ((M : ℂ) / 4) * bivarFieldOneFormIntegral Θ0 T2Bar γ γBar a b := by rfl
@[simp] lemma pairClassicalEnergy_apply (M : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (γ1 γ1Bar : ℝ → ℂ)
    (a1 b1 : ℝ) (γ2 γ2Bar : ℝ → ℂ) (a2 b2 : ℝ) :
    pairClassicalEnergy M T2 T2Bar Θ0 γ1 γ1Bar a1 b1 γ2 γ2Bar a2 b2 =
      pairChiralEnergy M T2 Θ0 γ1 γ1Bar a1 b1 +
        pairAntiChiralEnergy M T2Bar Θ0 γ2 γ2Bar a2 b2 := by rfl
@[simp] lemma pairClassicalMomentum_apply (M : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (γ1 γ1Bar : ℝ → ℂ)
    (a1 b1 : ℝ) (γ2 γ2Bar : ℝ → ℂ) (a2 b2 : ℝ) :
    pairClassicalMomentum M T2 T2Bar Θ0 γ1 γ1Bar a1 b1 γ2 γ2Bar a2 b2 =
      pairChiralEnergy M T2 Θ0 γ1 γ1Bar a1 b1 -
        pairAntiChiralEnergy M T2Bar Θ0 γ2 γ2Bar a2 b2 := by rfl

private lemma hasDerivAt_conj_comp {γ : ℝ → ℂ} {g' : ℂ} {s : ℝ} (h : HasDerivAt γ g' s) :
    HasDerivAt (fun t ↦ conj (γ t)) (conj g') s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  exact (continuous_conj.continuousAt.tendsto.comp h).congr fun t ↦ by simp [Complex.real_smul]

private lemma deriv_conj_fun (γ : ℝ → ℂ) (s : ℝ) :
    deriv (fun t ↦ conj (γ t)) s = conj (deriv γ s) := by
  by_cases h : DifferentiableAt ℝ γ s
  · exact (hasDerivAt_conj_comp h.hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun t ↦ conj (γ t)) s := fun hc ↦
      h (by simpa using (hasDerivAt_conj_comp hc.hasDerivAt).differentiableAt)
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hnc, map_zero]

private lemma deriv_eqOn_conj_uIoo {γ γBar : ℝ → ℂ} {a b : ℝ}
    (hγBar : ∀ s ∈ Set.uIcc a b, γBar s = conj (γ s)) {s : ℝ} (hs : s ∈ Set.uIoo a b) :
    deriv γBar s = conj (deriv γ s) := by
  rw [EqOn.deriv (fun t ht ↦ hγBar t (Set.Ioo_subset_Icc_self ht)) isOpen_Ioo hs, deriv_conj_fun]

/-- Real-slice identification between `pairChiralEnergy` and `arcChiralEnergy` when `T₂` and
`Θ₀` are independent of `\bar w` and `γBar = conj ∘ γ` on `[a, b]`. -/
theorem pairChiralEnergy_of_conj {M a b : ℝ} {T2 Θ0 : ℂ × ℂ → ℂ} {T2₀ Θ0₀ : ℂ → ℂ}
    {γ γBar : ℝ → ℂ} (hT2 : ∀ w wBar, T2 (w, wBar) = T2₀ w)
    (hΘ0 : ∀ w wBar, Θ0 (w, wBar) = Θ0₀ w) (hγBar : ∀ s ∈ Set.uIcc a b, γBar s = conj (γ s)) :
    pairChiralEnergy M T2 Θ0 γ γBar a b = arcChiralEnergy M T2₀ Θ0₀ γ a b := by
  rw [pairChiralEnergy_apply, bivarFieldOneFormIntegral_apply, arcChiralEnergy_apply,
    openOneFormIntegral_apply]
  exact congrArg _ (intervalIntegral.integral_congr_uIoo fun s hs ↦ by
    rw [hT2, hΘ0, deriv_eqOn_conj_uIoo hγBar hs])

/-- Real-slice identification between `pairAntiChiralEnergy` and `arcAntiChiralEnergy` when
`\bar T₂` and `Θ₀` are independent of `\bar w` and `γBar = conj ∘ γ` on `[a, b]`. -/
theorem pairAntiChiralEnergy_of_conj {M a b : ℝ} {T2Bar Θ0 : ℂ × ℂ → ℂ} {T2Bar₀ Θ0₀ : ℂ → ℂ}
    {γ γBar : ℝ → ℂ} (hT2Bar : ∀ w wBar, T2Bar (w, wBar) = T2Bar₀ w)
    (hΘ0 : ∀ w wBar, Θ0 (w, wBar) = Θ0₀ w) (hγBar : ∀ s ∈ Set.uIcc a b, γBar s = conj (γ s)) :
    pairAntiChiralEnergy M T2Bar Θ0 γ γBar a b = arcAntiChiralEnergy M T2Bar₀ Θ0₀ γ a b := by
  rw [pairAntiChiralEnergy_apply, bivarFieldOneFormIntegral_apply, arcAntiChiralEnergy_apply,
    openOneFormIntegral_apply]
  exact congrArg _ (intervalIntegral.integral_congr_uIoo fun s hs ↦ by
    rw [hT2Bar, hΘ0, deriv_eqOn_conj_uIoo hγBar hs])

/-- Deformed holomorphic stress-energy component `T₂(x, t)` for independent `(wMap, wBarMap)`. -/
noncomputable def deformedPairT2 (t : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ)
    (x : ℂ) : ℂ :=
  deformedT2 t (T2 (wMap x, wBarMap x)) (T2Bar (wMap x, wBarMap x)) (Θ0 (wMap x, wBarMap x))
/-- Deformed anti-holomorphic stress-energy component `\bar T₂(x, t)` for independent
`(wMap, wBarMap)`. -/
noncomputable def deformedPairT2Bar (t : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ)
    (x : ℂ) : ℂ :=
  deformedT2Bar t (T2 (wMap x, wBarMap x)) (T2Bar (wMap x, wBarMap x)) (Θ0 (wMap x, wBarMap x))
/-- Deformed trace component `Θ₀(x, t)` for independent `(wMap, wBarMap)`. -/
noncomputable def deformedPairTheta0 (t : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ)
    (x : ℂ) : ℂ :=
  deformedTheta0 t (T2 (wMap x, wBarMap x)) (T2Bar (wMap x, wBarMap x)) (Θ0 (wMap x, wBarMap x))
lemma deformedPairT2_def : deformedPairT2 = fun t T2 T2Bar Θ0 wMap wBarMap x ↦ deformedT2 t
    (T2 (wMap x, wBarMap x)) (T2Bar (wMap x, wBarMap x)) (Θ0 (wMap x, wBarMap x)) := by rfl
lemma deformedPairT2Bar_def : deformedPairT2Bar = fun t T2 T2Bar Θ0 wMap wBarMap x ↦ deformedT2Bar t
    (T2 (wMap x, wBarMap x)) (T2Bar (wMap x, wBarMap x)) (Θ0 (wMap x, wBarMap x)) := by rfl
lemma deformedPairTheta0_def : deformedPairTheta0 = fun t T2 T2Bar Θ0 wMap wBarMap x ↦
    deformedTheta0 t (T2 (wMap x, wBarMap x)) (T2Bar (wMap x, wBarMap x))
      (Θ0 (wMap x, wBarMap x)) := by rfl
@[simp] lemma deformedPairT2_apply (t : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ)
    (x : ℂ) : deformedPairT2 t T2 T2Bar Θ0 wMap wBarMap x = deformedT2 t (T2 (wMap x, wBarMap x))
      (T2Bar (wMap x, wBarMap x)) (Θ0 (wMap x, wBarMap x)) := by rfl
@[simp] lemma deformedPairT2Bar_apply (t : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ)
    (x : ℂ) : deformedPairT2Bar t T2 T2Bar Θ0 wMap wBarMap x = deformedT2Bar t
      (T2 (wMap x, wBarMap x)) (T2Bar (wMap x, wBarMap x)) (Θ0 (wMap x, wBarMap x)) := by rfl
@[simp] lemma deformedPairTheta0_apply (t : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ)
    (x : ℂ) : deformedPairTheta0 t T2 T2Bar Θ0 wMap wBarMap x = deformedTheta0 t
      (T2 (wMap x, wBarMap x)) (T2Bar (wMap x, wBarMap x)) (Θ0 (wMap x, wBarMap x)) := by rfl
lemma deformedPairT2_zero (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ) (x : ℂ) :
    deformedPairT2 0 T2 T2Bar Θ0 wMap wBarMap x = T2 (wMap x, wBarMap x) := by simp
lemma deformedPairT2Bar_zero (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ) (x : ℂ) :
    deformedPairT2Bar 0 T2 T2Bar Θ0 wMap wBarMap x = T2Bar (wMap x, wBarMap x) := by simp
lemma deformedPairTheta0_zero (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ) (x : ℂ) :
    deformedPairTheta0 0 T2 T2Bar Θ0 wMap wBarMap x = Θ0 (wMap x, wBarMap x) := by simp

/-- Open-contour 1-form pullback along `[a, b]` for independent `(wMap, wBarMap)` and `(γ, γBar)`
without closed-loop assumptions. -/
theorem intervalIntegral_ttb_oneForm_pullback (t a b : ℝ) (T2 T2Bar Θ0 : ℂ × ℂ → ℂ)
    (wMap wBarMap : ℂ → ℂ) (γ γBar : ℝ → ℂ)
    (hjac : ∀ s ∈ Set.uIcc a b,
      ![deriv (wMap ∘ γ) s, deriv (wBarMap ∘ γBar) s] =
        ttbJacobianT t (T2 (wMap (γ s), wBarMap (γBar s)))
          (T2Bar (wMap (γ s), wBarMap (γBar s)))
          (Θ0 (wMap (γ s), wBarMap (γBar s))) *ᵥ ![deriv γ s, deriv γBar s]) :
    (∫ s in a..b, (T2 (wMap (γ s), wBarMap (γBar s)) * deriv (wMap ∘ γ) s +
        Θ0 (wMap (γ s), wBarMap (γBar s)) * deriv (wBarMap ∘ γBar) s)) =
      (∫ s in a..b, (deformedT2 t (T2 (wMap (γ s), wBarMap (γBar s)))
          (T2Bar (wMap (γ s), wBarMap (γBar s))) (Θ0 (wMap (γ s), wBarMap (γBar s))) *
          deriv γ s + deformedTheta0 t (T2 (wMap (γ s), wBarMap (γBar s)))
          (T2Bar (wMap (γ s), wBarMap (γBar s))) (Θ0 (wMap (γ s), wBarMap (γBar s))) *
          deriv γBar s)) ∧
    (∫ s in a..b, (Θ0 (wMap (γ s), wBarMap (γBar s)) * deriv (wMap ∘ γ) s +
        T2Bar (wMap (γ s), wBarMap (γBar s)) * deriv (wBarMap ∘ γBar) s)) =
      (∫ s in a..b, (deformedTheta0 t (T2 (wMap (γ s), wBarMap (γBar s)))
          (T2Bar (wMap (γ s), wBarMap (γBar s))) (Θ0 (wMap (γ s), wBarMap (γBar s))) *
          deriv γ s + deformedT2Bar t (T2 (wMap (γ s), wBarMap (γBar s)))
          (T2Bar (wMap (γ s), wBarMap (γBar s))) (Θ0 (wMap (γ s), wBarMap (γBar s))) *
          deriv γBar s)) :=
  ⟨intervalIntegral.integral_congr fun s hs ↦ (ttb_oneForm_pullback (hjac s hs)).1,
    intervalIntegral.integral_congr fun s hs ↦ (ttb_oneForm_pullback (hjac s hs)).2⟩

/-- Open-contour equivalence between `w`-plane undeformed `pairChiralEnergy` /
`pairAntiChiralEnergy` along `(wMap ∘ γ, wBarMap ∘ γBar)` and `x`-plane deformed energies along
`(γ, γBar)` over `[a, b]` (no closed-loop assumption). -/
theorem pairChiral_and_antiChiralEnergy_pushforward_eq_deformed (M t a b : ℝ)
    (T2 T2Bar Θ0 : ℂ × ℂ → ℂ) (wMap wBarMap : ℂ → ℂ) (γ γBar : ℝ → ℂ)
    (hjac : ∀ s ∈ Set.uIcc a b,
      ![deriv (wMap ∘ γ) s, deriv (wBarMap ∘ γBar) s] =
        ttbJacobianT t (T2 (wMap (γ s), wBarMap (γBar s)))
          (T2Bar (wMap (γ s), wBarMap (γBar s)))
          (Θ0 (wMap (γ s), wBarMap (γBar s))) *ᵥ ![deriv γ s, deriv γBar s]) :
    pairChiralEnergy M T2 Θ0 (wMap ∘ γ) (wBarMap ∘ γBar) a b =
        pairChiralEnergy M
          (fun p ↦ deformedT2 t (T2 (wMap p.1, wBarMap p.2))
            (T2Bar (wMap p.1, wBarMap p.2)) (Θ0 (wMap p.1, wBarMap p.2)))
          (fun p ↦ deformedTheta0 t (T2 (wMap p.1, wBarMap p.2))
            (T2Bar (wMap p.1, wBarMap p.2)) (Θ0 (wMap p.1, wBarMap p.2)))
          γ γBar a b ∧
      pairAntiChiralEnergy M T2Bar Θ0 (wMap ∘ γ) (wBarMap ∘ γBar) a b =
        pairAntiChiralEnergy M
          (fun p ↦ deformedT2Bar t (T2 (wMap p.1, wBarMap p.2))
            (T2Bar (wMap p.1, wBarMap p.2)) (Θ0 (wMap p.1, wBarMap p.2)))
          (fun p ↦ deformedTheta0 t (T2 (wMap p.1, wBarMap p.2))
            (T2Bar (wMap p.1, wBarMap p.2)) (Θ0 (wMap p.1, wBarMap p.2)))
          γ γBar a b := by
  obtain ⟨h1, h2⟩ :=
    intervalIntegral_ttb_oneForm_pullback t a b T2 T2Bar Θ0 wMap wBarMap γ γBar hjac
  exact ⟨by simp only [pairChiralEnergy_apply, bivarFieldOneFormIntegral_apply,
      Function.comp_apply]; rw [h1],
    by simp only [pairAntiChiralEnergy_apply, bivarFieldOneFormIntegral_apply,
      Function.comp_apply]; rw [h2]⟩

/-- Deformed sinh-Gordon holomorphic stress-energy component `T₂(x, t)` on the `x`-plane. -/
noncomputable def deformedStressT2 (t : ℝ) (ηHat wMap : ℂ → ℂ) (x : ℂ) : ℂ :=
  deformedT2 t (stressT2 ηHat (wMap x)) (stressT2Bar ηHat (wMap x)) (stressTheta0 ηHat (wMap x))
/-- Deformed sinh-Gordon anti-holomorphic stress-energy component `\bar T₂(x, t)`. -/
noncomputable def deformedStressT2Bar (t : ℝ) (ηHat wMap : ℂ → ℂ) (x : ℂ) : ℂ :=
  deformedT2Bar t (stressT2 ηHat (wMap x)) (stressT2Bar ηHat (wMap x)) (stressTheta0 ηHat (wMap x))
/-- Deformed sinh-Gordon trace component `Θ₀(x, t)` on the `x`-plane. -/
noncomputable def deformedStressTheta0 (t : ℝ) (ηHat wMap : ℂ → ℂ) (x : ℂ) : ℂ :=
  deformedTheta0 t (stressT2 ηHat (wMap x)) (stressT2Bar ηHat (wMap x))
    (stressTheta0 ηHat (wMap x))
lemma deformedStressT2_def : deformedStressT2 = fun t ηHat wMap x ↦ deformedT2 t
    (stressT2 ηHat (wMap x)) (stressT2Bar ηHat (wMap x)) (stressTheta0 ηHat (wMap x)) := by rfl
lemma deformedStressT2Bar_def : deformedStressT2Bar = fun t ηHat wMap x ↦ deformedT2Bar t
    (stressT2 ηHat (wMap x)) (stressT2Bar ηHat (wMap x)) (stressTheta0 ηHat (wMap x)) := by rfl
lemma deformedStressTheta0_def : deformedStressTheta0 = fun t ηHat wMap x ↦ deformedTheta0 t
    (stressT2 ηHat (wMap x)) (stressT2Bar ηHat (wMap x)) (stressTheta0 ηHat (wMap x)) := by rfl
@[simp] lemma deformedStressT2_apply (t : ℝ) (ηHat wMap : ℂ → ℂ) (x : ℂ) :
    deformedStressT2 t ηHat wMap x = deformedT2 t (stressT2 ηHat (wMap x))
      (stressT2Bar ηHat (wMap x)) (stressTheta0 ηHat (wMap x)) := by rfl
@[simp] lemma deformedStressT2Bar_apply (t : ℝ) (ηHat wMap : ℂ → ℂ) (x : ℂ) :
    deformedStressT2Bar t ηHat wMap x = deformedT2Bar t (stressT2 ηHat (wMap x))
      (stressT2Bar ηHat (wMap x)) (stressTheta0 ηHat (wMap x)) := by rfl
@[simp] lemma deformedStressTheta0_apply (t : ℝ) (ηHat wMap : ℂ → ℂ) (x : ℂ) :
    deformedStressTheta0 t ηHat wMap x = deformedTheta0 t (stressT2 ηHat (wMap x))
      (stressT2Bar ηHat (wMap x)) (stressTheta0 ηHat (wMap x)) := by rfl

/-- Partial derivative with respect to the first complex coordinate `w`. -/
noncomputable def partialW (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := deriv (fun z : ℂ ↦ F (z, p.2)) p.1
/-- Partial derivative with respect to the second complex coordinate `\bar w`. -/
noncomputable def partialWBar (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  deriv (fun zBar : ℂ ↦ F (p.1, zBar)) p.2
lemma partialW_def : partialW = fun F p ↦ deriv (fun z : ℂ ↦ F (z, p.2)) p.1 := by rfl
lemma partialWBar_def : partialWBar = fun F p ↦ deriv (fun zBar : ℂ ↦ F (p.1, zBar)) p.2 := by rfl
@[simp] lemma partialW_apply (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    partialW F p = deriv (fun z : ℂ ↦ F (z, p.2)) p.1 := by rfl
@[simp] lemma partialWBar_apply (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    partialWBar F p = deriv (fun zBar : ℂ ↦ F (p.1, zBar)) p.2 := by rfl

private lemma partialW_eq_fderiv {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hF : DifferentiableAt ℂ F p) :
    partialW F p = fderiv ℂ F p (1, 0) := by
  rw [partialW_apply]
  simpa [Function.comp_def] using (hF.hasFDerivAt.comp p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasFDerivAt).hasDerivAt.deriv

private lemma partialWBar_eq_fderiv {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hF : DifferentiableAt ℂ F p) :
    partialWBar F p = fderiv ℂ F p (0, 1) := by
  rw [partialWBar_apply]
  simpa [Function.comp_def] using (hF.hasFDerivAt.comp p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasFDerivAt).hasDerivAt.deriv

private lemma fderiv_bivar_apply {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hF : DifferentiableAt ℂ F p)
    (u v : ℂ) : fderiv ℂ F p (u, v) = u * partialW F p + v * partialWBar F p := by
  have hsplit : (u, v) = u • ((1 : ℂ), (0 : ℂ)) + v • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    partialW_eq_fderiv hF, partialWBar_eq_fderiv hF]

/-- Holomorphic Wirtinger chain rule for `x ↦ F (wMap x, wBarMap x)`. -/
theorem delZ_comp_bivar {F : ℂ × ℂ → ℂ} {wMap wBarMap : ℂ → ℂ} {x : ℂ}
    (hF : DifferentiableAt ℂ F (wMap x, wBarMap x))
    (hw : DifferentiableAt ℝ wMap x) (hwBar : DifferentiableAt ℝ wBarMap x) :
    delZ (fun u ↦ F (wMap u, wBarMap u)) x =
      partialW F (wMap x, wBarMap x) * delZ wMap x +
        partialWBar F (wMap x, wBarMap x) * delZ wBarMap x := by
  have hcomp := (hF.hasFDerivAt.restrictScalars ℝ).comp x (hw.hasFDerivAt.prodMk hwBar.hasFDerivAt)
  rw [delZ_def, TauCeti.wirtingerDeriv_apply,
    show fderiv ℝ (fun u ↦ F (wMap u, wBarMap u)) x = _ from hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.prod_apply, fderiv_bivar_apply hF, smul_eq_mul]
  rw [delZ_def, delZ_def, TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul]; ring

/-- Anti-holomorphic Wirtinger chain rule for `x ↦ F (wMap x, wBarMap x)`. -/
theorem delZBar_comp_bivar {F : ℂ × ℂ → ℂ} {wMap wBarMap : ℂ → ℂ} {x : ℂ}
    (hF : DifferentiableAt ℂ F (wMap x, wBarMap x))
    (hw : DifferentiableAt ℝ wMap x) (hwBar : DifferentiableAt ℝ wBarMap x) :
    delZBar (fun u ↦ F (wMap u, wBarMap u)) x =
      partialW F (wMap x, wBarMap x) * delZBar wMap x +
        partialWBar F (wMap x, wBarMap x) * delZBar wBarMap x := by
  have hcomp := (hF.hasFDerivAt.restrictScalars ℝ).comp x (hw.hasFDerivAt.prodMk hwBar.hasFDerivAt)
  rw [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
    show fderiv ℝ (fun u ↦ F (wMap u, wBarMap u)) x = _ from hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.prod_apply, fderiv_bivar_apply hF, smul_eq_mul]
  rw [delZBar_def, delZBar_def, TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_eq_mul]; ring

/-- Exterior-derivative pullback identity for any bivariate 1-form `A(w, \bar w) dw + B(w, \bar w)
d\bar w` along independent `C²` planar maps `wMap, wBarMap : ℂ → ℂ`. -/
theorem delZBar_bivarOneFormPullback_sub_delZ {A B : ℂ × ℂ → ℂ} {wMap wBarMap : ℂ → ℂ} {x : ℂ}
    (hA : DifferentiableAt ℂ A (wMap x, wBarMap x))
    (hB : DifferentiableAt ℂ B (wMap x, wBarMap x))
    (hw : ContDiffAt ℝ 2 wMap x) (hwBar : ContDiffAt ℝ 2 wBarMap x) :
    delZBar (fun u ↦ A (wMap u, wBarMap u) * delZ wMap u +
        B (wMap u, wBarMap u) * delZ wBarMap u) x -
      delZ (fun u ↦ A (wMap u, wBarMap u) * delZBar wMap u +
        B (wMap u, wBarMap u) * delZBar wBarMap u) x =
      (partialWBar A (wMap x, wBarMap x) - partialW B (wMap x, wBarMap x)) *
        (delZ wMap x * delZBar wBarMap x - delZBar wMap x * delZ wBarMap x) := by
  have hw1 := hw.differentiableAt (by norm_num); have hwB1 := hwBar.differentiableAt (by norm_num)
  have hdz := differentiableAt_delZ_of_contDiffAt hw
  have hdzb := differentiableAt_delZBar_of_contDiffAt hw
  have hdwB := differentiableAt_delZ_of_contDiffAt hwBar
  have hdwBb := differentiableAt_delZBar_of_contDiffAt hwBar
  have hAw : DifferentiableAt ℝ (fun u ↦ A (wMap u, wBarMap u)) x :=
    (hA.restrictScalars ℝ).comp x (hw1.prodMk hwB1)
  have hBw : DifferentiableAt ℝ (fun u ↦ B (wMap u, wBarMap u)) x :=
    (hB.restrictScalars ℝ).comp x (hw1.prodMk hwB1)
  rw [delZBar_add (f := fun u ↦ A (wMap u, wBarMap u) * delZ wMap u)
      (g := fun u ↦ B (wMap u, wBarMap u) * delZ wBarMap u) (hAw.mul hdz) (hBw.mul hdwB),
    delZBar_mul hAw hdz, delZBar_mul hBw hdwB,
    delZ_add (f := fun u ↦ A (wMap u, wBarMap u) * delZBar wMap u)
      (g := fun u ↦ B (wMap u, wBarMap u) * delZBar wBarMap u) (hAw.mul hdzb) (hBw.mul hdwBb),
    delZ_mul hAw hdzb, delZ_mul hBw hdwBb, delZBar_comp_bivar hA hw1 hwB1,
    delZBar_comp_bivar hB hw1 hwB1, delZ_comp_bivar hA hw1 hwB1, delZ_comp_bivar hB hw1 hwB1,
    delZ_delZBar_comm hw, delZ_delZBar_comm hwBar]
  ring

/-- Closedness preservation of the deformed stress-energy 1-forms in `x`-coordinates for independent
`C²` coordinate maps `wMap, wBarMap : ℂ → ℂ` solving the dynamical coordinate Jacobian PDE. -/
theorem deformed_stress_closed_of_ttbJacobian {t : ℝ} {T2 T2Bar Θ0 : ℂ × ℂ → ℂ}
    {wMap wBarMap : ℂ → ℂ} {x : ℂ}
    (hT2 : DifferentiableAt ℂ T2 (wMap x, wBarMap x))
    (hT2Bar : DifferentiableAt ℂ T2Bar (wMap x, wBarMap x))
    (hΘ0 : DifferentiableAt ℂ Θ0 (wMap x, wBarMap x))
    (hw : ContDiffAt ℝ 2 wMap x) (hwBar : ContDiffAt ℝ 2 wBarMap x)
    (hjac_nhds : ∀ᶠ u in 𝓝 x,
      let p := (wMap u, wBarMap u)
      let Δ := ttbDelta t (T2 p) (T2Bar p) (Θ0 p)
      delZ wMap u = (1 + 2 * (t : ℂ) * Θ0 p) / Δ ∧
        delZBar wMap u = -2 * (t : ℂ) * T2Bar p / Δ ∧
        delZ wBarMap u = -2 * (t : ℂ) * T2 p / Δ ∧
        delZBar wBarMap u = (1 + 2 * (t : ℂ) * Θ0 p) / Δ)
    (hclosed1 : partialWBar T2 (wMap x, wBarMap x) = partialW Θ0 (wMap x, wBarMap x))
    (hclosed2 : partialW T2Bar (wMap x, wBarMap x) = partialWBar Θ0 (wMap x, wBarMap x)) :
    delZBar (deformedPairT2 t T2 T2Bar Θ0 wMap wBarMap) x =
        delZ (deformedPairTheta0 t T2 T2Bar Θ0 wMap wBarMap) x ∧
      delZ (deformedPairT2Bar t T2 T2Bar Θ0 wMap wBarMap) x =
        delZBar (deformedPairTheta0 t T2 T2Bar Θ0 wMap wBarMap) x := by
  have heq1 : deformedPairT2 t T2 T2Bar Θ0 wMap wBarMap =ᶠ[𝓝 x] fun u ↦
      T2 (wMap u, wBarMap u) * delZ wMap u + Θ0 (wMap u, wBarMap u) * delZ wBarMap u :=
    hjac_nhds.mono fun u ⟨h1, _, h3, _⟩ ↦ by simp [deformedPairT2_apply, h1, h3]; ring
  have heqΘ1 : deformedPairTheta0 t T2 T2Bar Θ0 wMap wBarMap =ᶠ[𝓝 x] fun u ↦
      T2 (wMap u, wBarMap u) * delZBar wMap u + Θ0 (wMap u, wBarMap u) * delZBar wBarMap u :=
    hjac_nhds.mono fun u ⟨_, h2, _, h4⟩ ↦ by simp [deformedPairTheta0_apply, h2, h4]; ring
  have heqΘ2 : deformedPairTheta0 t T2 T2Bar Θ0 wMap wBarMap =ᶠ[𝓝 x] fun u ↦
      Θ0 (wMap u, wBarMap u) * delZ wMap u + T2Bar (wMap u, wBarMap u) * delZ wBarMap u :=
    hjac_nhds.mono fun u ⟨h1, _, h3, _⟩ ↦ by simp [deformedPairTheta0_apply, h1, h3]; ring
  have heq2 : deformedPairT2Bar t T2 T2Bar Θ0 wMap wBarMap =ᶠ[𝓝 x] fun u ↦
      Θ0 (wMap u, wBarMap u) * delZBar wMap u + T2Bar (wMap u, wBarMap u) * delZBar wBarMap u :=
    hjac_nhds.mono fun u ⟨_, h2, _, h4⟩ ↦ by simp [deformedPairT2Bar_apply, h2, h4]; ring
  exact ⟨by rw [delZBar_congr_nhds heq1, delZ_congr_nhds heqΘ1, ← sub_eq_zero,
      delZBar_bivarOneFormPullback_sub_delZ hT2 hΘ0 hw hwBar, hclosed1, sub_self, zero_mul],
    by rw [delZ_congr_nhds heq2, delZBar_congr_nhds heqΘ2, eq_comm, ← sub_eq_zero,
      delZBar_bivarOneFormPullback_sub_delZ hΘ0 hT2Bar hw hwBar, ← hclosed2, sub_self, zero_mul]⟩

/-- Non-vacuous non-conjugate witness on all of `ℂ` (`t = 1 ≠ 0`, `T₂ = 1`, `\bar T₂ = 0`,
`Θ₀ = 0`, `wMap x = x`, `wBarMap x = conj x - 2 x`), satisfying every hypothesis of
`deformed_stress_closed_of_ttbJacobian` simultaneously with `conj (T₂ (0, 0)) ≠ \bar T₂ (0, 0)`
and `wBarMap x ≠ conj (wMap x)` for `x ≠ 0`. -/
theorem deformed_stress_closed_nonconjugate_witness (x : ℂ) :
    let t : ℝ := 1
    let T2 : ℂ × ℂ → ℂ := fun _ ↦ 1
    let T2Bar : ℂ × ℂ → ℂ := fun _ ↦ 0
    let Θ0 : ℂ × ℂ → ℂ := fun _ ↦ 0
    let wMap : ℂ → ℂ := fun u ↦ u
    let wBarMap : ℂ → ℂ := fun u ↦ conj u - 2 * u
    t ≠ 0 ∧ conj (T2 (0, 0)) ≠ T2Bar (0, 0) ∧ (x ≠ 0 → wBarMap x ≠ conj (wMap x)) ∧
      DifferentiableAt ℂ T2 (wMap x, wBarMap x) ∧ DifferentiableAt ℂ T2Bar (wMap x, wBarMap x) ∧
      DifferentiableAt ℂ Θ0 (wMap x, wBarMap x) ∧
      ContDiffAt ℝ 2 wMap x ∧ ContDiffAt ℝ 2 wBarMap x ∧
      (∀ u : ℂ,
        let p := (wMap u, wBarMap u)
        let Δ := ttbDelta t (T2 p) (T2Bar p) (Θ0 p)
        delZ wMap u = (1 + 2 * (t : ℂ) * Θ0 p) / Δ ∧
        delZBar wMap u = -2 * (t : ℂ) * T2Bar p / Δ ∧
        delZ wBarMap u = -2 * (t : ℂ) * T2 p / Δ ∧
        delZBar wBarMap u = (1 + 2 * (t : ℂ) * Θ0 p) / Δ) ∧
      partialWBar T2 (wMap x, wBarMap x) = partialW Θ0 (wMap x, wBarMap x) ∧
      partialW T2Bar (wMap x, wBarMap x) = partialWBar Θ0 (wMap x, wBarMap x) ∧
      delZBar (deformedPairT2 t T2 T2Bar Θ0 wMap wBarMap) x =
        delZ (deformedPairTheta0 t T2 T2Bar Θ0 wMap wBarMap) x ∧
      delZ (deformedPairT2Bar t T2 T2Bar Θ0 wMap wBarMap) x =
        delZBar (deformedPairTheta0 t T2 T2Bar Θ0 wMap wBarMap) x := by
  intro t T2 T2Bar Θ0 wMap wBarMap
  have hT2 : DifferentiableAt ℂ T2 (wMap x, wBarMap x) := differentiableAt_const _
  have hT2B : DifferentiableAt ℂ T2Bar (wMap x, wBarMap x) := differentiableAt_const _
  have hΘ0 : DifferentiableAt ℂ Θ0 (wMap x, wBarMap x) := differentiableAt_const _
  have hw : ContDiffAt ℝ 2 wMap x := (contDiffAt_id (𝕜 := ℂ)).restrict_scalars ℝ
  have hwB : ContDiffAt ℝ 2 wBarMap x :=
    conjCLE.contDiff.contDiffAt.sub ((contDiffAt_const (c := (2 : ℂ))).mul hw)
  have hdz_id (u : ℂ) : delZ (fun v : ℂ ↦ v) u = 1 := by
    rw [show (fun v : ℂ ↦ v) = id from rfl, delZ_of_differentiableAt_complex differentiableAt_id]
    simp
  have hdzb_id (u : ℂ) : delZBar (fun v : ℂ ↦ v) u = 0 :=
    delZBar_of_differentiableAt_complex differentiableAt_id
  have hjac (u : ℂ) :
      let p := (wMap u, wBarMap u); let Δ := ttbDelta t (T2 p) (T2Bar p) (Θ0 p)
      delZ wMap u = (1 + 2 * (t : ℂ) * Θ0 p) / Δ ∧ delZBar wMap u = -2 * (t : ℂ) * T2Bar p / Δ ∧
        delZ wBarMap u = -2 * (t : ℂ) * T2 p / Δ ∧
        delZBar wBarMap u = (1 + 2 * (t : ℂ) * Θ0 p) / Δ := by
    have h2v : DifferentiableAt ℝ (fun v : ℂ ↦ 2 * v) u :=
      (differentiableAt_id (𝕜 := ℝ)).const_mul (2 : ℂ)
    have hdz_c : delZ (fun v : ℂ ↦ conj v) u = 0 :=
      delZ_comp_conj_complex (f := id) differentiableAt_id
    have hdzb_c : delZBar (fun v : ℂ ↦ conj v) u = 1 := by
      simpa using delZBar_comp_conj_complex (f := id) (z := u) differentiableAt_id
    have hdz_wB : delZ wBarMap u = -2 := by
      change delZ (fun v ↦ conj v - 2 * v) u = -2
      rw [delZ_sub (f := fun v : ℂ ↦ conj v) (g := fun v : ℂ ↦ 2 * v)
        conjCLE.differentiableAt h2v, hdz_c, delZ_const_mul, hdz_id u]; ring
    have hdzb_wB : delZBar wBarMap u = 1 := by
      change delZBar (fun v ↦ conj v - 2 * v) u = 1
      rw [delZBar_sub (f := fun v : ℂ ↦ conj v) (g := fun v : ℂ ↦ 2 * v)
        conjCLE.differentiableAt h2v, hdzb_c, delZBar_const_mul, hdzb_id u]; ring
    simp [t, T2, T2Bar, Θ0, wMap, hdz_id u, hdzb_id u, hdz_wB, hdzb_wB]
  have hc1 : partialWBar T2 (wMap x, wBarMap x) = partialW Θ0 (wMap x, wBarMap x) := by
    simp [T2, Θ0]
  have hc2 : partialW T2Bar (wMap x, wBarMap x) = partialWBar Θ0 (wMap x, wBarMap x) := by
    simp [T2Bar, Θ0]
  obtain ⟨hres1, hres2⟩ :=
    deformed_stress_closed_of_ttbJacobian hT2 hT2B hΘ0 hw hwB (.of_forall hjac) hc1 hc2
  exact ⟨one_ne_zero, by simp [T2, T2Bar], fun hx0 heq ↦ hx0 (mul_left_cancel₀ two_ne_zero (by
    linear_combination -heq)), hT2, hT2B, hΘ0, hw, hwB, hjac, hc1, hc2, hres1, hres2⟩

private lemma fderiv_one_eq (f : ℂ → ℂ) (z : ℂ) : fderiv ℝ f z 1 = delZ f z + delZBar f z := by
  rw [← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv (g := f) (x := z) 1, delZ_def, delZBar_def]
private lemma fderiv_I_eq (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ f z I = I * delZ f z - I * delZBar f z := by
  have h := TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) z I
  rw [← delZ_def, ← delZBar_def, Complex.conj_I, smul_eq_mul, smul_eq_mul] at h
  linear_combination h
private lemma delZ_comp_real {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    delZ (fun u ↦ f (g u)) x = delZ f (g x) * delZ g x + delZBar f (g x) * conj (delZBar g x) := by
  rw [delZ_def, TauCeti.wirtingerDeriv_apply,
    show fderiv ℝ (fun u ↦ f (g u)) x = _ from (hf.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  simp only [smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, fderiv_one_eq g x,
    fderiv_I_eq g x, TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv
      (f := f) (g x), ← delZ_def, ← delZBar_def, map_add, map_sub, map_mul, Complex.conj_I]
  ring_nf; rw [I_sq]; ring
private lemma delZBar_comp_real {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    delZBar (fun u ↦ f (g u)) x =
      delZ f (g x) * delZBar g x + delZBar f (g x) * conj (delZ g x) := by
  rw [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
    show fderiv ℝ (fun u ↦ f (g u)) x = _ from (hf.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  simp only [smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, fderiv_one_eq g x,
    fderiv_I_eq g x, TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv
      (f := f) (g x), ← delZ_def, ← delZBar_def, map_add, map_sub, map_mul, Complex.conj_I]
  ring_nf; rw [I_sq]; ring
private lemma delZ_conj_real {h : ℂ → ℂ} {x : ℂ} (hh : DifferentiableAt ℝ h x) :
    delZ (fun u ↦ conj (h u)) x = conj (delZBar h x) := by
  have hc := (conjCLE.hasFDerivAt.comp x hh.hasFDerivAt).fderiv
  rw [delZ_def, TauCeti.wirtingerDeriv_apply, show fderiv ℝ (fun u ↦ conj (h u)) x = _ from hc]
  simp only [smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, fderiv_one_eq h x, fderiv_I_eq h x, map_add, map_sub, map_mul, Complex.conj_I]
  ring_nf; rw [I_sq]; ring
private lemma delZBar_conj_real {h : ℂ → ℂ} {x : ℂ} (hh : DifferentiableAt ℝ h x) :
    delZBar (fun u ↦ conj (h u)) x = conj (delZ h x) := by
  have hc := (conjCLE.hasFDerivAt.comp x hh.hasFDerivAt).fderiv
  rw [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
    show fderiv ℝ (fun u ↦ conj (h u)) x = _ from hc]
  simp only [smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, fderiv_one_eq h x, fderiv_I_eq h x, map_add, map_sub, map_mul, Complex.conj_I]
  ring_nf; rw [I_sq]; ring

/-- Real-slice exterior-derivative pullback identity for `A(w) dw + B(w) d\bar w` along a `C²`
planar map `wMap : ℂ → ℂ` with `\bar w = conj ∘ wMap`. -/
theorem delZBar_oneFormPullback_sub_delZ {A B wMap : ℂ → ℂ} {x : ℂ}
    (hA : DifferentiableAt ℝ A (wMap x)) (hB : DifferentiableAt ℝ B (wMap x))
    (hw : ContDiffAt ℝ 2 wMap x) :
    delZBar (fun u ↦ A (wMap u) * delZ wMap u + B (wMap u) * conj (delZBar wMap u)) x -
      delZ (fun u ↦ A (wMap u) * delZBar wMap u + B (wMap u) * conj (delZ wMap u)) x =
        (delZBar A (wMap x) - delZ B (wMap x)) *
          (delZ wMap x * conj (delZ wMap x) - delZBar wMap x * conj (delZBar wMap x)) := by
  have hw1 := hw.differentiableAt (by norm_num)
  have hdz := differentiableAt_delZ_of_contDiffAt hw
  have hdzb := differentiableAt_delZBar_of_contDiffAt hw
  have hAw : DifferentiableAt ℝ (fun u ↦ A (wMap u)) x := hA.comp x hw1
  have hBw : DifferentiableAt ℝ (fun u ↦ B (wMap u)) x := hB.comp x hw1
  have hcdz : DifferentiableAt ℝ (fun u ↦ conj (delZ wMap u)) x :=
    conjCLE.differentiableAt.comp x hdz
  have hcdzb : DifferentiableAt ℝ (fun u ↦ conj (delZBar wMap u)) x :=
    conjCLE.differentiableAt.comp x hdzb
  rw [delZBar_add (f := fun u ↦ A (wMap u) * delZ wMap u)
      (g := fun u ↦ B (wMap u) * conj (delZBar wMap u)) (hAw.mul hdz) (hBw.mul hcdzb),
    delZBar_mul hAw hdz, delZBar_mul hBw hcdzb,
    delZ_add (f := fun u ↦ A (wMap u) * delZBar wMap u)
      (g := fun u ↦ B (wMap u) * conj (delZ wMap u)) (hAw.mul hdzb) (hBw.mul hcdz),
    delZ_mul hAw hdzb, delZ_mul hBw hcdz, delZBar_comp_real hA hw1, delZBar_comp_real hB hw1,
    delZ_comp_real hA hw1, delZ_comp_real hB hw1, delZBar_conj_real hdzb, delZ_conj_real hdz,
    delZ_delZBar_comm hw]
  ring

/-- Real-slice closedness corollary for `deformedStressT2`, `deformedStressT2Bar`, and
`deformedStressTheta0` of a `C³` classical sinh-Gordon solution `ηHat` with
`\bar w = conj ∘ wMap`. -/
theorem deformedStress_closed_of_shGSolution {t : ℝ} {ηHat wMap : ℂ → ℂ} {U : Set ℂ} {x : ℂ}
    (hU : IsOpen U) (hη : ContDiffOn ℝ 3 ηHat U) (hsol : IsShGSolution ηHat U)
    (hwx : wMap x ∈ U) (hw : ContDiffAt ℝ 2 wMap x)
    (hjac_nhds : ∀ᶠ u in 𝓝 x,
      let Δ := ttbDelta t (stressT2 ηHat (wMap u)) (stressT2Bar ηHat (wMap u))
        (stressTheta0 ηHat (wMap u))
      delZ wMap u = (1 + 2 * (t : ℂ) * stressTheta0 ηHat (wMap u)) / Δ ∧
        delZBar wMap u = -2 * (t : ℂ) * stressT2Bar ηHat (wMap u) / Δ ∧
        conj (delZ wMap u) = (1 + 2 * (t : ℂ) * stressTheta0 ηHat (wMap u)) / Δ ∧
        conj (delZBar wMap u) = -2 * (t : ℂ) * stressT2 ηHat (wMap u) / Δ) :
    delZBar (deformedStressT2 t ηHat wMap) x = delZ (deformedStressTheta0 t ηHat wMap) x ∧
      delZ (deformedStressT2Bar t ηHat wMap) x = delZBar (deformedStressTheta0 t ηHat wMap) x := by
  have hη_at := hη.contDiffAt (hU.mem_nhds hwx)
  have hsol_at := eventually_of_mem (hU.mem_nhds hwx) ((isShGSolution_iff ηHat U).mp hsol)
  have hfd := hη_at.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hdw : ContDiffAt ℝ 2 (fun v ↦ delZ ηHat v) (wMap x) :=
    (((contDiffAt_const (c := (2 : ℂ)⁻¹)).smul
      ((hfd.clm_apply (contDiffAt_const (c := (1 : ℂ)))).sub
      ((contDiffAt_const (c := I)).smul (hfd.clm_apply (contDiffAt_const (c := I))))))
      ).congr_of_eventuallyEq (.of_forall fun v ↦ by simp [delZ_def, TauCeti.wirtingerDeriv_apply])
  have hdwb : ContDiffAt ℝ 2 (fun v ↦ delZBar ηHat v) (wMap x) := by
    simpa [delZBar_def] using
      hη_at.conjWirtingerDeriv_apply (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) 1
  have hT2_d : DifferentiableAt ℝ (stressT2 ηHat) (wMap x) :=
    (((hdw.differentiableAt (by norm_num)).pow 2).sub (differentiableAt_delZ_of_contDiffAt hdw)
      |>.const_mul (2 : ℂ)⁻¹).congr_of_eventuallyEq (.of_forall fun v ↦ by simp [schwarzianPot_def])
  have hT2B_d : DifferentiableAt ℝ (stressT2Bar ηHat) (wMap x) :=
    (((hdwb.differentiableAt (by norm_num)).pow 2).sub (differentiableAt_delZBar_of_contDiffAt hdwb)
      |>.const_mul (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun v ↦ by simp [schwarzianPotBar_def])
  have hΘ0_d : DifferentiableAt ℝ (stressTheta0 ηHat) (wMap x) :=
    ((((hη_at.differentiableAt (by norm_num)).const_mul (-2 : ℂ)).cexp).sub
      (differentiableAt_const 1)).congr_of_eventuallyEq (.of_forall fun v ↦ by simp)
  have heq1 : deformedStressT2 t ηHat wMap =ᶠ[𝓝 x] fun u ↦
      stressT2 ηHat (wMap u) * delZ wMap u + stressTheta0 ηHat (wMap u) * conj (delZBar wMap u) :=
    hjac_nhds.mono fun u ⟨h1, _, _, h4⟩ ↦ by simp [deformedStressT2_apply, h1, h4]; ring
  have heqΘ1 : deformedStressTheta0 t ηHat wMap =ᶠ[𝓝 x] fun u ↦
      stressT2 ηHat (wMap u) * delZBar wMap u + stressTheta0 ηHat (wMap u) * conj (delZ wMap u) :=
    hjac_nhds.mono fun u ⟨_, h2, h3, _⟩ ↦ by simp [deformedStressTheta0_apply, h2, h3]; ring
  have heqΘ2 : deformedStressTheta0 t ηHat wMap =ᶠ[𝓝 x] fun u ↦
      stressTheta0 ηHat (wMap u) * delZ wMap u +
        stressT2Bar ηHat (wMap u) * conj (delZBar wMap u) :=
    hjac_nhds.mono fun u ⟨h1, _, _, h4⟩ ↦ by simp [deformedStressTheta0_apply, h1, h4]; ring
  have heq2 : deformedStressT2Bar t ηHat wMap =ᶠ[𝓝 x] fun u ↦
      stressTheta0 ηHat (wMap u) * delZBar wMap u +
        stressT2Bar ηHat (wMap u) * conj (delZ wMap u) :=
    hjac_nhds.mono fun u ⟨_, h2, h3, _⟩ ↦ by simp [deformedStressT2Bar_apply, h2, h3]; ring
  exact ⟨by rw [delZBar_congr_nhds heq1, delZ_congr_nhds heqΘ1, ← sub_eq_zero,
      delZBar_oneFormPullback_sub_delZ hT2_d hΘ0_d hw,
      delZBar_stressT2_eq_delZ_stressTheta0 hη_at hsol_at, sub_self, zero_mul],
    by rw [delZ_congr_nhds heq2, delZBar_congr_nhds heqΘ2, eq_comm, ← sub_eq_zero,
      delZBar_oneFormPullback_sub_delZ hΘ0_d hT2B_d hw,
      ← delZ_stressT2Bar_eq_delZBar_stressTheta0 hη_at hsol_at, sub_self, zero_mul]⟩

end JacobianAndPullback

/-! ### Section 4.1 (cont.): Forward & inverse circumference contour relations -/

section CircumferenceRelations

/-- Open-contour integration of the simplified forward map for independent `(wMap, wBarMap)`
along `\bar{Γ}_1` (`(γ₂, γ₂Bar)` on `[a₂, b₂]`) and `Γ_1` (`(γ₁, γ₁Bar)` on `[a₁, b₁]`). -/
theorem intervalIntegral_ttb_forward_dw {t a₁ b₁ a₂ b₂ : ℝ} {T2 T2Bar Θ0 : ℂ × ℂ → ℂ}
    {wMap wBarMap : ℂ → ℂ} {γ₁ γ₁Bar γ₂ γ₂Bar : ℝ → ℂ}
    (hΔ₂ : ∀ s ∈ Set.uIcc a₂ b₂,
      ttbDelta t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
        (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) ≠ 0)
    (hjac₂ : ∀ s ∈ Set.uIcc a₂ b₂, ![deriv (wMap ∘ γ₂) s, deriv (wBarMap ∘ γ₂Bar) s] =
      ttbJacobianT t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
        (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *ᵥ
        ![deriv γ₂ s, deriv γ₂Bar s])
    (hi_dx₂ : IntervalIntegrable (deriv γ₂) volume a₂ b₂)
    (hi_bar₂ : IntervalIntegrable (fun s ↦
      deformedTheta0 t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
          (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *
          deriv γ₂ s +
        deformedT2Bar t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
          (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *
          deriv γ₂Bar s) volume a₂ b₂)
    (hΔ₁ : ∀ s ∈ Set.uIcc a₁ b₁,
      ttbDelta t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
        (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) ≠ 0)
    (hjac₁ : ∀ s ∈ Set.uIcc a₁ b₁, ![deriv (wMap ∘ γ₁) s, deriv (wBarMap ∘ γ₁Bar) s] =
      ttbJacobianT t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
        (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *ᵥ
        ![deriv γ₁ s, deriv γ₁Bar s])
    (hi_dxB₁ : IntervalIntegrable (deriv γ₁Bar) volume a₁ b₁)
    (hi_ch₁ : IntervalIntegrable (fun s ↦
      deformedT2 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
          (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *
          deriv γ₁ s +
        deformedTheta0 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
          (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *
          deriv γ₁Bar s) volume a₁ b₁) :
    (∫ s in a₂..b₂, deriv (wMap ∘ γ₂) s) = (∫ s in a₂..b₂, deriv γ₂ s) - 2 * (t : ℂ) *
        (∫ s in a₂..b₂, (deformedTheta0 t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
            (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *
            deriv γ₂ s +
          deformedT2Bar t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
            (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *
            deriv γ₂Bar s)) ∧
      (∫ s in a₁..b₁, deriv (wBarMap ∘ γ₁Bar) s) = (∫ s in a₁..b₁, deriv γ₁Bar s) - 2 * (t : ℂ) *
        (∫ s in a₁..b₁, (deformedT2 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
            (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *
            deriv γ₁ s +
          deformedTheta0 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
            (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *
            deriv γ₁Bar s)) :=
  ⟨by rw [intervalIntegral.integral_congr fun s hs ↦
        (ttb_dw_eq_dx_sub_deformed (hΔ₂ s hs) (hjac₂ s hs)).1,
      intervalIntegral.integral_sub hi_dx₂ (hi_bar₂.const_mul _),
      intervalIntegral.integral_const_mul],
   by rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hi_dxB₁ (hi_ch₁.const_mul _)]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        linear_combination (ttb_dw_eq_dx_sub_deformed (hΔ₁ s hs) (hjac₁ s hs)).2⟩

/-- Forward circumference and Minkowski-boost system `R₀ e^{∓ θ₀} = R + τ (E ∓ P)` derived from
the deformed contour integrals and `ttbScaleParam`. -/
theorem ttb_forward_circumference_rel {α M t R R₀ θ₀ IwBar Iw EChiral EBar E P : ℝ}
    (hM : M ≠ 0) (htan : Real.tan (Real.pi / (2 * α)) ≠ 0)
    (hR0_minus : M * R₀ * Real.exp (-θ₀) = 2 / Real.tan (Real.pi / (2 * α)) * IwBar)
    (hR0_plus : M * R₀ * Real.exp θ₀ = 2 / Real.tan (Real.pi / (2 * α)) * Iw)
    (hIwBar : IwBar = 1 / 2 * Real.tan (Real.pi / (2 * α)) * M * R - 8 / M * t * EBar)
    (hIw : Iw = 1 / 2 * Real.tan (Real.pi / (2 * α)) * M * R - 8 / M * t * EChiral)
    (hE : E = EChiral + EBar) (hP : P = EChiral - EBar) :
    R₀ * Real.exp (-θ₀) = R + ttbScaleParam α M t * (E - P) ∧
      R₀ * Real.exp θ₀ = R + ttbScaleParam α M t * (E + P) := by
  rw [ttbScaleParam_def]; rw [hIwBar] at hR0_minus; rw [hIw] at hR0_plus
  exact ⟨mul_left_cancel₀ hM (by rw [← mul_assoc, hR0_minus, hE, hP]; field_simp [hM, htan]; ring),
    mul_left_cancel₀ hM (by rw [← mul_assoc, hR0_plus, hE, hP]; field_simp [hM, htan]; ring)⟩

/-- Regularized `ρ → ∞` limit connecting `wMapDiff` and `tendsto_two_mul_wMapDiff` directly to the
forward circumference combinations `R + τ (E ∓ P)` built from `classicalEnergy` and
`classicalMomentum`. -/
theorem tendsto_ttb_forward_from_wMapDiff {α s M R t : ℝ} (hα : 1 < α) (hs : 0 < s)
    (hM : M ≠ 0) (hVol : M * R = odeImVolume α s) (ηHat : ℂ → ℂ)
    (C1 C1Bar : TauCeti.Contour.Cycle) :
    Tendsto (fun ρ : ℝ ↦ ((2 / (M * Real.tan (Real.pi / (2 * α))) : ℝ) : ℂ) *
        (wMapDiff α s ρ - ((8 / M * t : ℝ) : ℂ) *
          antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C1Bar)) atTop
      (𝓝 ((R : ℂ) + (ttbScaleParam α M t : ℂ) *
        (classicalEnergy M ηHat C1 C1Bar - classicalMomentum M ηHat C1 C1Bar))) ∧
    Tendsto (fun ρ : ℝ ↦ ((2 / (M * Real.tan (Real.pi / (2 * α))) : ℝ) : ℂ) *
        (conj (wMapDiff α s ρ) - ((8 / M * t : ℝ) : ℂ) *
          chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C1)) atTop
      (𝓝 ((R : ℂ) + (ttbScaleParam α M t : ℂ) *
        (classicalEnergy M ηHat C1 C1Bar + classicalMomentum M ηHat C1 C1Bar))) := by
  set T : ℝ := Real.tan (Real.pi / (2 * α))
  have htan : T ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by gcongr; linarith)).ne'
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have htanc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htan
  obtain ⟨hw1, hw2⟩ := tendsto_two_mul_wMapDiff hα hs
  change Tendsto _ atTop (𝓝 ((odeImVolume α s * T : ℝ) : ℂ)) at hw1 hw2
  set K : ℂ := ((2 / (M * T) : ℝ) : ℂ)
  have hstep {g : ℝ → ℂ} (c : ℂ)
      (hg : Tendsto (fun ρ ↦ 2 * g ρ) atTop (𝓝 ((odeImVolume α s * T : ℝ) : ℂ))) :
      Tendsto (fun ρ : ℝ ↦ K * (g ρ - ((8 / M * t : ℝ) : ℂ) * c)) atTop
        (𝓝 ((R : ℂ) + (ttbScaleParam α M t : ℂ) * (2 * c))) := by
    have hm := (tendsto_const_nhds (x := (2 : ℂ)⁻¹)).mul hg
    rw [← hVol, show (fun ρ : ℝ ↦ (2 : ℂ)⁻¹ * (2 * g ρ)) = g from funext fun _ ↦ by ring,
      show (2 : ℂ)⁻¹ * ((M * R * T : ℝ) : ℂ) = ((1 / 2 * T * (M * R) : ℝ) : ℂ) by
        push_cast; ring] at hm
    have hfin := (tendsto_const_nhds (x := K)).mul
      (hm.sub (tendsto_const_nhds (x := ((8 / M * t : ℝ) : ℂ) * c)))
    rwa [show K * (((1 / 2 * T * (M * R) : ℝ) : ℂ) - ((8 / M * t : ℝ) : ℂ) * c) =
        (R : ℂ) + (ttbScaleParam α M t : ℂ) * (2 * c) by
      rw [ttbScaleParam_def, show Real.tan (Real.pi / (2 * α)) = T from rfl]; dsimp [K]
      push_cast; field_simp [hMc, htanc]; ring] at hfin
  refine ⟨?_, ?_⟩
  · convert hstep (antiChiralEnergy M (stressT2Bar ηHat) (stressTheta0 ηHat) C1Bar) hw1 using 3
    rw [classicalEnergy_apply, classicalMomentum_apply]; ring
  · convert hstep (chiralEnergy M (stressT2 ηHat) (stressTheta0 ηHat) C1) hw2 using 3
    rw [classicalEnergy_apply, classicalMomentum_apply]; ring

/-- Minkowski-squared circumference identity `R₀² = (R + τ E)² - τ² P²` and hyperbolic components
from the forward exponential system. -/
theorem ttb_forward_radius_sq_and_hyperbolic {R τ E P R₀ θ₀ : ℝ}
    (h_minus : R₀ * Real.exp (-θ₀) = R + τ * (E - P))
    (h_plus : R₀ * Real.exp θ₀ = R + τ * (E + P)) :
    R₀ ^ 2 = (R + τ * E) ^ 2 - τ ^ 2 * P ^ 2 ∧
      R₀ * Real.cosh θ₀ = R + τ * E ∧ R₀ * Real.sinh θ₀ = τ * P := by
  have hexp : Real.exp (-θ₀) * Real.exp θ₀ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨?_, by rw [Real.cosh_eq]; linear_combination (h_plus + h_minus) / 2,
    by rw [Real.sinh_eq]; linear_combination (h_plus - h_minus) / 2⟩
  calc R₀ ^ 2 = (R₀ * Real.exp (-θ₀)) * (R₀ * Real.exp θ₀) := by linear_combination -R₀ ^ 2 * hexp
    _ = (R + τ * (E - P)) * (R + τ * (E + P)) := by rw [h_minus, h_plus]
    _ = (R + τ * E) ^ 2 - τ ^ 2 * P ^ 2 := by ring

/-- Logarithmic rapidity formula `θ₀ = (1/2) log ((R + τ (E + P)) / (R + τ (E - P)))`. -/
theorem ttb_forward_rapidity_log {R τ E P R₀ θ₀ : ℝ} (hR₀ : 0 < R₀)
    (h_minus : R₀ * Real.exp (-θ₀) = R + τ * (E - P))
    (h_plus : R₀ * Real.exp θ₀ = R + τ * (E + P)) :
    0 < R + τ * (E - P) ∧ 0 < R + τ * (E + P) ∧
      θ₀ = 1 / 2 * Real.log ((R + τ * (E + P)) / (R + τ * (E - P))) := by
  refine ⟨by rw [← h_minus]; positivity, by rw [← h_plus]; positivity, ?_⟩
  rw [← h_plus, ← h_minus, mul_div_mul_left _ _ hR₀.ne', ← Real.exp_sub, Real.log_exp]; ring

/-- Open-contour integration of the inverse coordinate map for independent `(xMap, xBarMap)`
along `\bar{C}_1` (`(c₂, c₂Bar)` on `[a₂, b₂]`) and `C_1` (`(c₁, c₁Bar)` on `[a₁, b₁]`). -/
theorem intervalIntegral_ttb_inverse_dx {t a₁ b₁ a₂ b₂ : ℝ} {T2 T2Bar Θ0 : ℂ × ℂ → ℂ}
    {xMap xBarMap : ℂ → ℂ} {c₁ c₁Bar c₂ c₂Bar : ℝ → ℂ}
    (hinv₂ : ∀ s ∈ Set.uIcc a₂ b₂, deriv (xMap ∘ c₂) s = deriv c₂ s + 2 * (t : ℂ) *
      (Θ0 (c₂ s, c₂Bar s) * deriv c₂ s + T2Bar (c₂ s, c₂Bar s) * deriv c₂Bar s))
    (hi_dw₂ : IntervalIntegrable (deriv c₂) volume a₂ b₂)
    (hi_bar₂ : IntervalIntegrable
      (fun s ↦ Θ0 (c₂ s, c₂Bar s) * deriv c₂ s + T2Bar (c₂ s, c₂Bar s) * deriv c₂Bar s)
      volume a₂ b₂)
    (hinv₁ : ∀ s ∈ Set.uIcc a₁ b₁, deriv (xBarMap ∘ c₁Bar) s = deriv c₁Bar s + 2 * (t : ℂ) *
      (T2 (c₁ s, c₁Bar s) * deriv c₁ s + Θ0 (c₁ s, c₁Bar s) * deriv c₁Bar s))
    (hi_dwB₁ : IntervalIntegrable (deriv c₁Bar) volume a₁ b₁)
    (hi_ch₁ : IntervalIntegrable
      (fun s ↦ T2 (c₁ s, c₁Bar s) * deriv c₁ s + Θ0 (c₁ s, c₁Bar s) * deriv c₁Bar s)
      volume a₁ b₁) :
    (∫ s in a₂..b₂, deriv (xMap ∘ c₂) s) = (∫ s in a₂..b₂, deriv c₂ s) + 2 * (t : ℂ) *
        (∫ s in a₂..b₂,
          (Θ0 (c₂ s, c₂Bar s) * deriv c₂ s + T2Bar (c₂ s, c₂Bar s) * deriv c₂Bar s)) ∧
      (∫ s in a₁..b₁, deriv (xBarMap ∘ c₁Bar) s) = (∫ s in a₁..b₁, deriv c₁Bar s) + 2 * (t : ℂ) *
        (∫ s in a₁..b₁,
          (T2 (c₁ s, c₁Bar s) * deriv c₁ s + Θ0 (c₁ s, c₁Bar s) * deriv c₁Bar s)) :=
  ⟨by rw [intervalIntegral.integral_congr hinv₂,
      intervalIntegral.integral_add hi_dw₂ (hi_bar₂.const_mul _),
      intervalIntegral.integral_const_mul],
    by rw [intervalIntegral.integral_congr hinv₁,
      intervalIntegral.integral_add hi_dwB₁ (hi_ch₁.const_mul _),
      intervalIntegral.integral_const_mul]⟩

/-- Inverse circumference and Minkowski-boost system `R e^{± θ₀} = R₀ - τ (E₀ ∓ P₀)` derived from
integrating the inverse coordinate map along `\bar{C}_1` and `C_1`. -/
theorem ttb_inverse_circumference_rel {α M t R R₀ θ₀ IxBar Ix EChiral₀ EBar₀ E₀ P₀ : ℝ}
    (hM : M ≠ 0) (htan : Real.tan (Real.pi / (2 * α)) ≠ 0)
    (hR_plus : 1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R * Real.exp θ₀ = IxBar)
    (hR_minus : 1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R * Real.exp (-θ₀) = Ix)
    (hIxBar : IxBar = 1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀ + 8 / M * t * EBar₀)
    (hIx : Ix = 1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀ + 8 / M * t * EChiral₀)
    (hE₀ : E₀ = EChiral₀ + EBar₀) (hP₀ : P₀ = EChiral₀ - EBar₀) :
    R * Real.exp θ₀ = R₀ - ttbScaleParam α M t * (E₀ - P₀) ∧
      R * Real.exp (-θ₀) = R₀ - ttbScaleParam α M t * (E₀ + P₀) := by
  rw [ttbScaleParam_def]; rw [hIxBar] at hR_plus; rw [hIx] at hR_minus
  have hfac : 1 / 2 * M * Real.tan (Real.pi / (2 * α)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hM) htan
  exact ⟨mul_left_cancel₀ hfac
      (by rw [← mul_assoc, hR_plus, hE₀, hP₀]; field_simp [hM, htan]; ring),
    mul_left_cancel₀ hfac
      (by rw [← mul_assoc, hR_minus, hE₀, hP₀]; field_simp [hM, htan]; ring)⟩

/-- Squared radius and hyperbolic identities from the inverse circumference system. -/
theorem ttb_inverse_radius_sq_and_hyperbolic {R τ R₀ θ₀ E₀ P₀ : ℝ}
    (h_plus : R * Real.exp θ₀ = R₀ - τ * (E₀ - P₀))
    (h_minus : R * Real.exp (-θ₀) = R₀ - τ * (E₀ + P₀)) :
    R ^ 2 = (R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2 ∧
      R * Real.cosh θ₀ = R₀ - τ * E₀ ∧ R * Real.sinh θ₀ = τ * P₀ := by
  have hexp : Real.exp θ₀ * Real.exp (-θ₀) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨?_, by rw [Real.cosh_eq]; linear_combination (h_plus + h_minus) / 2,
    by rw [Real.sinh_eq]; linear_combination (h_plus - h_minus) / 2⟩
  calc R ^ 2 = (R * Real.exp θ₀) * (R * Real.exp (-θ₀)) := by linear_combination -R ^ 2 * hexp
    _ = (R₀ - τ * (E₀ - P₀)) * (R₀ - τ * (E₀ + P₀)) := by rw [h_plus, h_minus]
    _ = (R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2 := by ring

private lemma tan_pi_div_two_mul_ne_zero {α : ℝ} (hα : 1 < α) :
    Real.tan (Real.pi / (2 * α)) ≠ 0 :=
  (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by gcongr; linarith)).ne'

private lemma integral_of_pair_energy {M : ℝ} (hM : M ≠ 0) {E P I1 I2 : ℂ}
    (hE : E = ((M : ℂ) / 4) * I1 + ((M : ℂ) / 4) * I2)
    (hP : P = ((M : ℂ) / 4) * I1 - ((M : ℂ) / 4) * I2) :
    I1 = (4 : ℂ) / (M : ℂ) * ((E + P) / 2) ∧ I2 = (4 : ℂ) / (M : ℂ) * ((E - P) / 2) := by
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  refine ⟨?_, ?_⟩ <;> [rw [hE, hP]; rw [hE, hP]] <;> field_simp [hMc] <;> ring

/-- Combined forward and inverse Minkowski-boost circumference system derived directly from
open-contour `pairClassicalEnergy` / `pairClassicalMomentum` and coordinate pullbacks. -/
theorem classical_ttb_boost_from_contours {α M t R R₀ θ₀ E P E₀ P₀ a₁ b₁ a₂ b₂ : ℝ}
    {T2 T2Bar Θ0 : ℂ × ℂ → ℂ} {wMap wBarMap xMap xBarMap : ℂ → ℂ}
    {γ₁ γ₁Bar γ₂ γ₂Bar c₁ c₁Bar c₂ c₂Bar : ℝ → ℂ}
    (hα : 1 < α) (hM : M ≠ 0)
    (hΔ₁ : ∀ s ∈ Set.uIcc a₁ b₁,
      ttbDelta t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
        (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) ≠ 0)
    (hjac₁ : ∀ s ∈ Set.uIcc a₁ b₁, ![deriv (wMap ∘ γ₁) s, deriv (wBarMap ∘ γ₁Bar) s] =
      ttbJacobianT t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
        (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *ᵥ
        ![deriv γ₁ s, deriv γ₁Bar s])
    (hi_dxB₁ : IntervalIntegrable (deriv γ₁Bar) volume a₁ b₁)
    (hi_ch₁ : IntervalIntegrable (fun s ↦
      deformedT2 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
          (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *
          deriv γ₁ s +
        deformedTheta0 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
          (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *
          deriv γ₁Bar s) volume a₁ b₁)
    (hΔ₂ : ∀ s ∈ Set.uIcc a₂ b₂,
      ttbDelta t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
        (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) ≠ 0)
    (hjac₂ : ∀ s ∈ Set.uIcc a₂ b₂, ![deriv (wMap ∘ γ₂) s, deriv (wBarMap ∘ γ₂Bar) s] =
      ttbJacobianT t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
        (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *ᵥ
        ![deriv γ₂ s, deriv γ₂Bar s])
    (hi_dx₂ : IntervalIntegrable (deriv γ₂) volume a₂ b₂)
    (hi_bar₂ : IntervalIntegrable (fun s ↦
      deformedTheta0 t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
          (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *
          deriv γ₂ s +
        deformedT2Bar t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
          (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *
          deriv γ₂Bar s) volume a₂ b₂)
    (hcirc_x₂ : (∫ s in a₂..b₂, deriv γ₂ s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R : ℝ) : ℂ))
    (hcirc_x₁ : (∫ s in a₁..b₁, deriv γ₁Bar s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R : ℝ) : ℂ))
    (hcirc_w₂ : ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
      (∫ s in a₂..b₂, deriv (wMap ∘ γ₂) s) = ((M * R₀ * Real.exp (-θ₀) : ℝ) : ℂ))
    (hcirc_w₁ : ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
      (∫ s in a₁..b₁, deriv (wBarMap ∘ γ₁Bar) s) = ((M * R₀ * Real.exp θ₀ : ℝ) : ℂ))
    (hE : (E : ℂ) = pairClassicalEnergy M T2 T2Bar Θ0
      (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) a₁ b₁ (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) a₂ b₂)
    (hP : (P : ℂ) = pairClassicalMomentum M T2 T2Bar Θ0
      (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) a₁ b₁ (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) a₂ b₂)
    (hinv₂ : ∀ s ∈ Set.uIcc a₂ b₂, deriv (xMap ∘ c₂) s = deriv c₂ s + 2 * (t : ℂ) *
      (Θ0 (c₂ s, c₂Bar s) * deriv c₂ s + T2Bar (c₂ s, c₂Bar s) * deriv c₂Bar s))
    (hi_dw₂ : IntervalIntegrable (deriv c₂) volume a₂ b₂)
    (hi_invBar₂ : IntervalIntegrable
      (fun s ↦ Θ0 (c₂ s, c₂Bar s) * deriv c₂ s + T2Bar (c₂ s, c₂Bar s) * deriv c₂Bar s)
      volume a₂ b₂)
    (hinv₁ : ∀ s ∈ Set.uIcc a₁ b₁, deriv (xBarMap ∘ c₁Bar) s = deriv c₁Bar s + 2 * (t : ℂ) *
      (T2 (c₁ s, c₁Bar s) * deriv c₁ s + Θ0 (c₁ s, c₁Bar s) * deriv c₁Bar s))
    (hi_dwB₁ : IntervalIntegrable (deriv c₁Bar) volume a₁ b₁)
    (hi_invCh₁ : IntervalIntegrable
      (fun s ↦ T2 (c₁ s, c₁Bar s) * deriv c₁ s + Θ0 (c₁ s, c₁Bar s) * deriv c₁Bar s)
      volume a₁ b₁)
    (hcirc_invW₂ : (∫ s in a₂..b₂, deriv c₂ s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀ : ℝ) : ℂ))
    (hcirc_invW₁ : (∫ s in a₁..b₁, deriv c₁Bar s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀ : ℝ) : ℂ))
    (hcirc_invX₂ : (∫ s in a₂..b₂, deriv (xMap ∘ c₂) s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R * Real.exp θ₀ : ℝ) : ℂ))
    (hcirc_invX₁ : (∫ s in a₁..b₁, deriv (xBarMap ∘ c₁Bar) s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R * Real.exp (-θ₀) : ℝ) : ℂ))
    (hE₀ : (E₀ : ℂ) = pairClassicalEnergy M T2 T2Bar Θ0 c₁ c₁Bar a₁ b₁ c₂ c₂Bar a₂ b₂)
    (hP₀ : (P₀ : ℂ) = pairClassicalMomentum M T2 T2Bar Θ0 c₁ c₁Bar a₁ b₁ c₂ c₂Bar a₂ b₂) :
    R₀ * Real.exp (-θ₀) = R + ttbScaleParam α M t * (E - P) ∧
      R₀ * Real.exp θ₀ = R + ttbScaleParam α M t * (E + P) ∧
      R * Real.exp θ₀ = R₀ - ttbScaleParam α M t * (E₀ - P₀) ∧
      R * Real.exp (-θ₀) = R₀ - ttbScaleParam α M t * (E₀ + P₀) := by
  have htan := tan_pi_div_two_mul_ne_zero hα
  obtain ⟨hdw₂, hdw₁⟩ :=
    intervalIntegral_ttb_forward_dw hΔ₂ hjac₂ hi_dx₂ hi_bar₂ hΔ₁ hjac₁ hi_dxB₁ hi_ch₁
  obtain ⟨hch₁, _⟩ := pairChiral_and_antiChiralEnergy_pushforward_eq_deformed M t a₁ b₁
    T2 T2Bar Θ0 wMap wBarMap γ₁ γ₁Bar hjac₁
  obtain ⟨_, hbar₂⟩ := pairChiral_and_antiChiralEnergy_pushforward_eq_deformed M t a₂ b₂
    T2 T2Bar Θ0 wMap wBarMap γ₂ γ₂Bar hjac₂
  simp only [pairClassicalEnergy_apply, pairClassicalMomentum_apply, pairChiralEnergy_apply,
    pairAntiChiralEnergy_apply, bivarFieldOneFormIntegral_apply] at hE hP hch₁ hbar₂ hE₀ hP₀
  rw [hch₁, hbar₂] at hE hP
  obtain ⟨hi₁_eq, hi₂_eq⟩ := integral_of_pair_energy hM hE hP
  rw [hcirc_x₂, hi₂_eq] at hdw₂; rw [hcirc_x₁, hi₁_eq] at hdw₁
  set IwBar : ℝ := 1 / 2 * Real.tan (Real.pi / (2 * α)) * M * R - 8 / M * t * ((E - P) / 2)
  set Iw : ℝ := 1 / 2 * Real.tan (Real.pi / (2 * α)) * M * R - 8 / M * t * ((E + P) / 2)
  have hf := ttb_forward_circumference_rel (IwBar := IwBar) (Iw := Iw) (E := E) (P := P) hM htan
    (Complex.ofReal_inj.mp (by rw [← hcirc_w₂, hdw₂]; dsimp [IwBar]; push_cast; ring))
    (Complex.ofReal_inj.mp (by rw [← hcirc_w₁, hdw₁]; dsimp [Iw]; push_cast; ring))
    rfl rfl (by ring) (by ring)
  obtain ⟨hdx₂, hdx₁⟩ :=
    intervalIntegral_ttb_inverse_dx hinv₂ hi_dw₂ hi_invBar₂ hinv₁ hi_dwB₁ hi_invCh₁
  obtain ⟨hi0₁_eq, hi0₂_eq⟩ := integral_of_pair_energy hM hE₀ hP₀
  rw [hcirc_invW₂, hi0₂_eq] at hdx₂; rw [hcirc_invW₁, hi0₁_eq] at hdx₁
  set IxBar : ℝ := 1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀ + 8 / M * t * ((E₀ - P₀) / 2)
  set Ix : ℝ := 1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀ + 8 / M * t * ((E₀ + P₀) / 2)
  have hi := ttb_inverse_circumference_rel (IxBar := IxBar) (Ix := Ix) (E₀ := E₀) (P₀ := P₀) hM
    htan (Complex.ofReal_inj.mp (by rw [← hcirc_invX₂, hdx₂]; dsimp [IxBar]; push_cast; ring))
    (Complex.ofReal_inj.mp (by rw [← hcirc_invX₁, hdx₁]; dsimp [Ix]; push_cast; ring))
    rfl rfl (by ring) (by ring)
  exact ⟨hf.1, hf.2, hi.1, hi.2⟩

/-- Doubling of the scaling parameter `s ↦ (s⁻, s⁺)` at fixed mass scale `M` (`Eq. (4.21)`):
setting `s⁻ = s₀ exp(-θ₀ / (α + 1))` and `s⁺ = s₀ exp(θ₀ / (α + 1))` yields
`(R(s⁻), R(s⁺)) = (R₀ exp(-θ₀), R₀ exp(+θ₀))`. -/
theorem ttb_volume_parameter_doubling {α M s₀ R₀ θ₀ : ℝ} (hα : -1 < α) (hs₀ : 0 < s₀)
    (hM : M ≠ 0) (hVol : M * R₀ = odeImVolume α s₀) :
    let sMinus := s₀ * Real.exp (-θ₀ / (α + 1))
    let sPlus := s₀ * Real.exp (θ₀ / (α + 1))
    odeImVolume α sMinus / M = R₀ * Real.exp (-θ₀) ∧
      odeImVolume α sPlus / M = R₀ * Real.exp θ₀ := by
  intro sMinus sPlus
  have hα1 : α + 1 ≠ 0 := by linarith
  have hscale (c : ℝ) : odeImVolume α (s₀ * Real.exp (c / (α + 1))) =
      odeImVolume α s₀ * Real.exp c := by
    rw [odeImVolume_def, odeImVolume_def,
      Real.mul_rpow hs₀.le (Real.exp_pos _).le, ← Real.exp_mul,
      show c / (α + 1) * (α + 1) = c by field_simp [hα1]]
    ring
  refine ⟨?_, ?_⟩
  · rw [show sMinus = s₀ * Real.exp ((-θ₀) / (α + 1)) by simp [sMinus, neg_div],
      hscale (-θ₀), ← hVol]; field_simp [hM]
  · rw [show sPlus = s₀ * Real.exp (θ₀ / (α + 1)) from rfl, hscale θ₀, ← hVol]
    field_simp [hM]

end CircumferenceRelations
end Papers.arxiv_2212_13957
