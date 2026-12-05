module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Huang, Hansol Park, "Optimal consensus
   control models on the sphere", arXiv:2208.05281, https://arxiv.org/abs/2208.05281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05281.Defs

import Papers.arxiv_2208_05281.WeakL2Compactness
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global Well-Posedness for the Controlled Second-Order Swarm Sphere Model

Global Carathéodory well-posedness, tangent-bundle invariance, and unconditional speed bounds
on `[0, T]` for the controlled second-order swarm sphere model from Hui Huang and Hansol Park,
*Optimal consensus control models on the sphere* (`arXiv:2208.05281`, Section 2.1, Eq. `(2.1)`).

## Main declarations

* `Papers.arxiv_2208_05281.secondOrder_existsUnique_global`: unconditional global existence,
  uniqueness, tangent-bundle invariance (`‖x_i(t)‖ = 1`, `⟪x_i(t), v_i(t)⟫ = 0`), and speed bound
  on `[0, T]` for `(2.1)` with `L²` controls.

## Source correspondence

* `optimal_consensus_HuPa.tex` (`arXiv:2208.05281`, Section 2.1):
  - Eq. `(2.1)`, `(2.3)`, `(2.5)`.
  - Unconditional global well-posedness building block for Theorem 2.1.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### Radial truncation and sphere-projection clamping -/

section TruncationHelpers

private noncomputable def truncRad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (y : E) : E :=
  if ‖y‖ ≤ R then y else (R / ‖y‖) • y

private lemma truncRad_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {y : E} (hy : ‖y‖ ≤ R) : truncRad R y = y := by
  simp [truncRad, hy]

private lemma norm_truncRad_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (y : E) : ‖truncRad R y‖ ≤ R := by
  unfold truncRad
  split_ifs with hy
  · exact hy
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR (not_le.mp hy)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']

private lemma norm_truncRad_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x y : E) : ‖truncRad R x - truncRad R y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · rw [truncRad_of_norm_le hx, truncRad_of_norm_le hy]
    linarith [norm_nonneg (x - y)]
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR (not_le.mp hy)
    rw [truncRad_of_norm_le hx]
    simp only [truncRad, hy, ↓reduceIte]
    have h1 : ‖y‖ - R ≤ ‖x - y‖ := by
      have : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        rw [norm_sub_rev]
        exact norm_le_insert' y x
      linarith
    have hdiff : x - (R / ‖y‖) • y = (x - y) + ((‖y‖ - R) / ‖y‖) • y := by
      have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
      calc x - (R / ‖y‖) • y
        _ = (x - y) + (1 - R / ‖y‖) • y := by module
        _ = (x - y) + ((‖y‖ - R) / ‖y‖) • y := by
            congr 2; field_simp [hy_ne]
    calc ‖x - (R / ‖y‖) • y‖
      _ = ‖(x - y) + ((‖y‖ - R) / ‖y‖) • y‖ := by rw [hdiff]
      _ ≤ ‖x - y‖ + ‖((‖y‖ - R) / ‖y‖) • y‖ := norm_add_le _ _
      _ = ‖x - y‖ + (‖y‖ - R) := by
          have hnn : 0 ≤ (‖y‖ - R) / ‖y‖ := div_nonneg (by linarith) hy_pos.le
          rw [norm_smul, Real.norm_of_nonneg hnn, div_mul_cancel₀ _ hy_pos.ne']
      _ ≤ 2 * ‖x - y‖ := by linarith
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR (not_le.mp hx)
    rw [truncRad_of_norm_le hy]
    simp only [truncRad, hx, ↓reduceIte]
    have h1 : ‖x‖ - R ≤ ‖x - y‖ := by
      have : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
        simpa only [add_sub_cancel] using norm_add_le y (x - y)
      linarith
    have hdiff : (R / ‖x‖) • x - y = (x - y) - ((‖x‖ - R) / ‖x‖) • x := by
      have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
      calc (R / ‖x‖) • x - y
        _ = (x - y) - (1 - R / ‖x‖) • x := by module
        _ = (x - y) - ((‖x‖ - R) / ‖x‖) • x := by
            congr 2; field_simp [hx_ne]
    calc ‖(R / ‖x‖) • x - y‖
      _ = ‖(x - y) - ((‖x‖ - R) / ‖x‖) • x‖ := by rw [hdiff]
      _ ≤ ‖x - y‖ + ‖((‖x‖ - R) / ‖x‖) • x‖ := norm_sub_le _ _
      _ = ‖x - y‖ + (‖x‖ - R) := by
          have hnn : 0 ≤ (‖x‖ - R) / ‖x‖ := div_nonneg (by linarith) hx_pos.le
          rw [norm_smul, Real.norm_of_nonneg hnn, div_mul_cancel₀ _ hx_pos.ne']
      _ ≤ 2 * ‖x - y‖ := by linarith
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR (not_le.mp hx)
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR (not_le.mp hy)
    simp only [truncRad, hx, hy, ↓reduceIte]
    have hdiff : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + ((R * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖)) • y := by
      have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
      have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
      calc (R / ‖x‖) • x - (R / ‖y‖) • y
        _ = (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by module
        _ = (R / ‖x‖) • (x - y) + ((R * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖)) • y := by
            congr 2; field_simp [hx_ne, hy_ne]
    calc ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖
      _ = ‖(R / ‖x‖) • (x - y) + ((R * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖)) • y‖ := by rw [hdiff]
      _ ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖((R * (‖y‖ - ‖x‖)) / (‖x‖ * ‖y‖)) • y‖ := norm_add_le _ _
      _ = (R / ‖x‖) * ‖x - y‖ + (R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖)) * ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
            norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hR,
            abs_of_nonneg (mul_nonneg hx_pos.le hy_pos.le : 0 ≤ ‖x‖ * ‖y‖)]
      _ ≤ 1 * ‖x - y‖ + 1 * ‖x - y‖ := by
          have hRx : R / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr (le_of_not_ge hx)
          have hcancel : (R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖)) * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by
            have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
            field_simp [hy_ne]
          rw [hcancel]
          have habs : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
            rw [abs_sub_comm]
            exact abs_norm_sub_norm_le x y
          exact add_le_add
            (mul_le_mul_of_nonneg_right hRx (norm_nonneg _))
            (mul_le_mul hRx habs (abs_nonneg _) zero_le_one)
      _ = 2 * ‖x - y‖ := by ring

private noncomputable def unitClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : E) : E :=
  if (1 / 2 : ℝ) ≤ ‖y‖ then (‖y‖ ^ 2)⁻¹ • y else (4 : ℝ) • y

private lemma unitClamp_of_half_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E} (hy : (1 / 2 : ℝ) ≤ ‖y‖) : unitClamp y = (‖y‖ ^ 2)⁻¹ • y := by
  simp only [unitClamp, hy, ↓reduceIte]

private lemma norm_unitClamp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : E) : ‖unitClamp y‖ ≤ 2 := by
  unfold unitClamp
  split_ifs with hy
  · have hy_pos : 0 < ‖y‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hy_pos.ne', mul_one]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [not_le.mp hy]

private lemma norm_unitClamp_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : ‖unitClamp x - unitClamp y‖ ≤ 12 * ‖x - y‖ := by
  by_cases hx : (1 / 2 : ℝ) ≤ ‖x‖ <;> by_cases hy : (1 / 2 : ℝ) ≤ ‖y‖
  · simp only [unitClamp, hx, hy, ↓reduceIte]
    have hx_pos : 0 < ‖x‖ := by linarith
    have hy_pos : 0 < ‖y‖ := by linarith
    have hdiff : (‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y =
        (‖x‖ ^ 2)⁻¹ • (x - y) + ((‖y‖ ^ 2 - ‖x‖ ^ 2) / (‖x‖ ^ 2 * ‖y‖ ^ 2)) • y := by
      have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
      have hy2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hy_pos.ne'
      calc (‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y
        _ = (‖x‖ ^ 2)⁻¹ • (x - y) + ((‖x‖ ^ 2)⁻¹ - (‖y‖ ^ 2)⁻¹) • y := by module
        _ = (‖x‖ ^ 2)⁻¹ • (x - y) + ((‖y‖ ^ 2 - ‖x‖ ^ 2) / (‖x‖ ^ 2 * ‖y‖ ^ 2)) • y := by
            congr 2; field_simp [hx2, hy2]
    have hx_inv2 : (‖x‖ ^ 2)⁻¹ ≤ 4 := by
      have : (1 / 4 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hy_inv : ‖y‖⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hx_inv : ‖x‖⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have habs_sq : |‖y‖ ^ 2 - ‖x‖ ^ 2| = |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) := by
      rw [show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ ‖y‖ + ‖x‖)]
    have hterm2 : (|‖y‖ ^ 2 - ‖x‖ ^ 2| / (‖x‖ ^ 2 * ‖y‖ ^ 2)) * ‖y‖ ≤ 8 * ‖x - y‖ := by
      rw [habs_sq]
      have hsimp : (|‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) / (‖x‖ ^ 2 * ‖y‖ ^ 2)) * ‖y‖ =
          |‖y‖ - ‖x‖| * (‖x‖⁻¹ ^ 2 + ‖x‖⁻¹ * ‖y‖⁻¹) := by
        have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
        have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
        field_simp [hx_ne, hy_ne]
      rw [hsimp]
      have habs : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
      have hfac : ‖x‖⁻¹ ^ 2 + ‖x‖⁻¹ * ‖y‖⁻¹ ≤ 8 := by
        nlinarith [inv_nonneg.mpr hx_pos.le, inv_nonneg.mpr hy_pos.le]
      calc |‖y‖ - ‖x‖| * (‖x‖⁻¹ ^ 2 + ‖x‖⁻¹ * ‖y‖⁻¹)
        _ ≤ ‖x - y‖ * (‖x‖⁻¹ ^ 2 + ‖x‖⁻¹ * ‖y‖⁻¹) :=
            mul_le_mul_of_nonneg_right habs (by positivity)
        _ ≤ ‖x - y‖ * 8 := mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
        _ = 8 * ‖x - y‖ := mul_comm _ _
    calc ‖(‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y‖
      _ = ‖(‖x‖ ^ 2)⁻¹ • (x - y) + ((‖y‖ ^ 2 - ‖x‖ ^ 2) / (‖x‖ ^ 2 * ‖y‖ ^ 2)) • y‖ := by
          rw [hdiff]
      _ ≤ ‖(‖x‖ ^ 2)⁻¹ • (x - y)‖ + ‖((‖y‖ ^ 2 - ‖x‖ ^ 2) / (‖x‖ ^ 2 * ‖y‖ ^ 2)) • y‖ :=
          norm_add_le _ _
      _ = (‖x‖ ^ 2)⁻¹ * ‖x - y‖ +
            (|‖y‖ ^ 2 - ‖x‖ ^ 2| / (‖x‖ ^ 2 * ‖y‖ ^ 2)) * ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
            norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2)]
      _ ≤ 4 * ‖x - y‖ + 8 * ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hx_inv2 (norm_nonneg _)) hterm2
      _ = 12 * ‖x - y‖ := by ring
  · simp only [unitClamp, hx, hy, ↓reduceIte]
    have hx_pos : 0 < ‖x‖ := by linarith
    have hy_lt : ‖y‖ < 1 / 2 := not_le.mp hy
    have h1 : ‖x‖ - 1 / 2 ≤ ‖x - y‖ := by
      have : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa only [add_sub_cancel] using norm_add_le y (x - y)
      linarith
    have hdiff : (‖x‖ ^ 2)⁻¹ • x - (4 : ℝ) • y =
        (4 : ℝ) • (x - y) + ((‖x‖ ^ 2)⁻¹ - 4) • x := by module
    have hcoeff : |((‖x‖ ^ 2)⁻¹ - 4)| * ‖x‖ = (2 * ‖x‖ + 1) * (2 * ‖x‖ - 1) / ‖x‖ := by
      have hx2_ge : (1 / 4 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
      have hle4 : (‖x‖ ^ 2)⁻¹ ≤ 4 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      rw [abs_of_nonpos (by linarith)]
      have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
      field_simp [hx_ne]
      ring
    calc ‖(‖x‖ ^ 2)⁻¹ • x - (4 : ℝ) • y‖
      _ = ‖(4 : ℝ) • (x - y) + ((‖x‖ ^ 2)⁻¹ - 4) • x‖ := by rw [hdiff]
      _ ≤ ‖(4 : ℝ) • (x - y)‖ + ‖((‖x‖ ^ 2)⁻¹ - 4) • x‖ := norm_add_le _ _
      _ = 4 * ‖x - y‖ + |((‖x‖ ^ 2)⁻¹ - 4)| * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, Real.norm_eq_abs]
      _ = 4 * ‖x - y‖ + (2 * ‖x‖ + 1) * (2 * ‖x‖ - 1) / ‖x‖ := by rw [hcoeff]
      _ ≤ 4 * ‖x - y‖ + 4 * (2 * ‖x‖ - 1) := by
          have hratio : (2 * ‖x‖ + 1) / ‖x‖ ≤ 4 := (div_le_iff₀ hx_pos).mpr (by linarith)
          rw [mul_div_right_comm]
          gcongr
          linarith
      _ ≤ 12 * ‖x - y‖ := by linarith
  · simp only [unitClamp, hx, hy, ↓reduceIte]
    have hy_pos : 0 < ‖y‖ := by linarith
    have hx_lt : ‖x‖ < 1 / 2 := not_le.mp hx
    have h1 : ‖y‖ - 1 / 2 ≤ ‖x - y‖ := by
      have : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        rw [norm_sub_rev]
        exact norm_le_insert' y x
      linarith
    have hdiff : (4 : ℝ) • x - (‖y‖ ^ 2)⁻¹ • y =
        (4 : ℝ) • (x - y) - ((‖y‖ ^ 2)⁻¹ - 4) • y := by module
    have hcoeff : |((‖y‖ ^ 2)⁻¹ - 4)| * ‖y‖ = (2 * ‖y‖ + 1) * (2 * ‖y‖ - 1) / ‖y‖ := by
      have hy2_ge : (1 / 4 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith
      have hle4 : (‖y‖ ^ 2)⁻¹ ≤ 4 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      rw [abs_of_nonpos (by linarith)]
      have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
      field_simp [hy_ne]
      ring
    calc ‖(4 : ℝ) • x - (‖y‖ ^ 2)⁻¹ • y‖
      _ = ‖(4 : ℝ) • (x - y) - ((‖y‖ ^ 2)⁻¹ - 4) • y‖ := by rw [hdiff]
      _ ≤ ‖(4 : ℝ) • (x - y)‖ + ‖((‖y‖ ^ 2)⁻¹ - 4) • y‖ := norm_sub_le _ _
      _ = 4 * ‖x - y‖ + |((‖y‖ ^ 2)⁻¹ - 4)| * ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, Real.norm_eq_abs]
      _ = 4 * ‖x - y‖ + (2 * ‖y‖ + 1) * (2 * ‖y‖ - 1) / ‖y‖ := by rw [hcoeff]
      _ ≤ 4 * ‖x - y‖ + 4 * (2 * ‖y‖ - 1) := by
          have hratio : (2 * ‖y‖ + 1) / ‖y‖ ≤ 4 := (div_le_iff₀ hy_pos).mpr (by linarith)
          rw [mul_div_right_comm]
          gcongr
          linarith
      _ ≤ 12 * ‖x - y‖ := by linarith
  · simp only [unitClamp, hx, hy, ↓reduceIte, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith [norm_nonneg (x - y)]

private lemma inner_unitClamp_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : E} (hy : (1 / 2 : ℝ) ≤ ‖y‖) : ⟪y, unitClamp y⟫_ℝ = 1 := by
  have hy_pos : 0 < ‖y‖ := by linarith
  rw [unitClamp_of_half_le hy, inner_smul_right, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero 2 hy_pos.ne')]

end TruncationHelpers

/-! ### Regularized second-order system and global Carathéodory well-posedness -/

section GlobalWellPosedness

private noncomputable def regSecondOrderVelRHS {N d : ℕ} (m γ κ B : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  let xHat := truncRad 2 (x i);
  let vHat := truncRad B (v i);
  let phiX := unitClamp xHat;
  -(‖vHat‖ ^ 2) • phiX - (γ / m) • vHat +
    ((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x j) - ⟪xHat, truncRad 2 (x j)⟫_ℝ • phiX)) +
    (u i t - ⟪u i t, xHat⟫_ℝ • phiX)

private lemma regSecondOrderVelRHS_eq_of_bounds {N d : ℕ} {m γ κ B : ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {x v : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, (1 / 2 : ℝ) ≤ ‖x i‖ ∧ ‖x i‖ ≤ 2) (hv : ∀ i, ‖v i‖ ≤ B) (i : Fin N) :
    regSecondOrderVelRHS m γ κ B u t x v i = secondOrderVelRHS m γ κ u t x v i := by
  dsimp only [regSecondOrderVelRHS]
  have hxHat : ∀ j, truncRad 2 (x j) = x j := fun j ↦ truncRad_of_norm_le (hx j).2
  have hvHat : truncRad B (v i) = v i := truncRad_of_norm_le (hv i)
  have hphi : unitClamp (x i) = (‖x i‖ ^ 2)⁻¹ • x i := unitClamp_of_half_le (hx i).1
  simp_rw [hxHat, hvHat, hphi, secondOrderVelRHS_apply, smul_smul, div_eq_mul_inv, mul_comm,
    mul_neg]

private lemma inner_regSecondOrderVelRHS_of_bounds {N d : ℕ} {m γ κ B : ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {x v : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, (1 / 2 : ℝ) ≤ ‖x i‖ ∧ ‖x i‖ ≤ 2) (hv : ∀ i, ‖v i‖ ≤ B) (i : Fin N) :
    ⟪x i, regSecondOrderVelRHS m γ κ B u t x v i⟫_ℝ =
      -(‖v i‖ ^ 2) - (γ / m) * ⟪x i, v i⟫_ℝ := by
  dsimp only [regSecondOrderVelRHS]
  have hxHat : ∀ j, truncRad 2 (x j) = x j := fun j ↦ truncRad_of_norm_le (hx j).2
  have hvHat : truncRad B (v i) = v i := truncRad_of_norm_le (hv i)
  have h1 : ⟪x i, unitClamp (x i)⟫_ℝ = 1 := inner_unitClamp_self (hx i).1
  simp only [hxHat, hvHat, inner_add_right, inner_sub_right, inner_smul_right, inner_sum, h1,
    mul_one, sub_self, Finset.sum_const_zero, mul_zero, add_zero]
  rw [real_inner_comm (u i t) (x i), sub_self, add_zero]

private abbrev CoordFn (N d : ℕ) := Fin N → EuclideanSpace ℝ (Fin d)

private abbrev PhaseState (N d : ℕ) := CoordFn N d × CoordFn N d

private noncomputable def regSecondOrderRHS {N d : ℕ} (m γ κ B : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (z : PhaseState N d) :
    PhaseState N d :=
  (z.2, regSecondOrderVelRHS m γ κ B u t z.1 z.2)

private lemma regSecondOrderVelRHS_lipschitz {N d : ℕ} {m γ κ B : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (z₁ z₂ : PhaseState N d) (i : Fin N) :
    ‖regSecondOrderVelRHS m γ κ B u t z₁.1 z₁.2 i -
      regSecondOrderVelRHS m γ κ B u t z₂.1 z₂.2 i‖ ≤
      (8 * B + 24 * B ^ 2 + 2 * (γ / m) + 114 * (|κ| / m) + 52 * ‖u i t‖) * ‖z₁ - z₂‖ := by
  set x₁ := z₁.1; set v₁ := z₁.2; set x₂ := z₂.1; set v₂ := z₂.2
  set xh₁ := truncRad 2 (x₁ i); set xh₂ := truncRad 2 (x₂ i)
  set vh₁ := truncRad B (v₁ i); set vh₂ := truncRad B (v₂ i)
  set ph₁ := unitClamp xh₁; set ph₂ := unitClamp xh₂
  have hxh₁ : ‖xh₁‖ ≤ 2 := norm_truncRad_le (by norm_num) _
  have hxh₂ : ‖xh₂‖ ≤ 2 := norm_truncRad_le (by norm_num) _
  have hvh₁ : ‖vh₁‖ ≤ B := norm_truncRad_le hB _
  have hvh₂ : ‖vh₂‖ ≤ B := norm_truncRad_le hB _
  have hph₁ : ‖ph₁‖ ≤ 2 := norm_unitClamp_le _
  have hph₂ : ‖ph₂‖ ≤ 2 := norm_unitClamp_le _
  have hxh_lip : ‖xh₁ - xh₂‖ ≤ 2 * ‖z₁ - z₂‖ :=
    (norm_truncRad_sub_le (by norm_num) _ _).trans
      (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (x₁ - x₂) i).trans (norm_fst_le (z₁ - z₂))) (by norm_num))
  have hvh_lip : ‖vh₁ - vh₂‖ ≤ 2 * ‖z₁ - z₂‖ :=
    (norm_truncRad_sub_le hB _ _).trans
      (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (v₁ - v₂) i).trans (norm_snd_le (z₁ - z₂))) (by norm_num))
  have hph_lip : ‖ph₁ - ph₂‖ ≤ 24 * ‖z₁ - z₂‖ :=
    (norm_unitClamp_sub_le _ _).trans (by linarith)
  have hterm1 : ‖-(‖vh₁‖ ^ 2) • ph₁ - -(‖vh₂‖ ^ 2) • ph₂‖ ≤
      (8 * B + 24 * B ^ 2) * ‖z₁ - z₂‖ := by
    have heq : -(‖vh₁‖ ^ 2) • ph₁ - -(‖vh₂‖ ^ 2) • ph₂ =
        (‖vh₂‖ ^ 2 - ‖vh₁‖ ^ 2) • ph₁ - (‖vh₂‖ ^ 2) • (ph₁ - ph₂) := by module
    calc ‖-(‖vh₁‖ ^ 2) • ph₁ - -(‖vh₂‖ ^ 2) • ph₂‖
      _ = ‖(‖vh₂‖ ^ 2 - ‖vh₁‖ ^ 2) • ph₁ - (‖vh₂‖ ^ 2) • (ph₁ - ph₂)‖ := by rw [heq]
      _ ≤ ‖(‖vh₂‖ ^ 2 - ‖vh₁‖ ^ 2) • ph₁‖ + ‖(‖vh₂‖ ^ 2) • (ph₁ - ph₂)‖ := norm_sub_le _ _
      _ = |‖vh₂‖ - ‖vh₁‖| * (‖vh₂‖ + ‖vh₁‖) * ‖ph₁‖ + ‖vh₂‖ ^ 2 * ‖ph₁ - ph₂‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            show ‖vh₂‖ ^ 2 - ‖vh₁‖ ^ 2 = (‖vh₂‖ - ‖vh₁‖) * (‖vh₂‖ + ‖vh₁‖) by ring,
            abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖vh₂‖ + ‖vh₁‖), norm_smul,
            Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ (2 * ‖z₁ - z₂‖) * (2 * B) * 2 + B ^ 2 * (24 * ‖z₁ - z₂‖) := by
          have habs : |‖vh₂‖ - ‖vh₁‖| ≤ 2 * ‖z₁ - z₂‖ := by
            rw [abs_sub_comm]; exact (abs_norm_sub_norm_le _ _).trans hvh_lip
          gcongr
          linarith
      _ = (8 * B + 24 * B ^ 2) * ‖z₁ - z₂‖ := by ring
  have hterm2 : ‖-((γ / m) • vh₁) - -((γ / m) • vh₂)‖ ≤ (2 * (γ / m)) * ‖z₁ - z₂‖ := by
    rw [neg_sub_neg, ← smul_sub, norm_smul, Real.norm_of_nonneg (div_nonneg hγ hm.le),
      norm_sub_rev]
    calc (γ / m) * ‖vh₁ - vh₂‖
      _ ≤ (γ / m) * (2 * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left hvh_lip (div_nonneg hγ hm.le)
      _ = (2 * (γ / m)) * ‖z₁ - z₂‖ := by ring
  have hterm3 :
      ‖((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x₁ j) - ⟪xh₁, truncRad 2 (x₁ j)⟫_ℝ • ph₁)) -
        ((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x₂ j) - ⟪xh₂, truncRad 2 (x₂ j)⟫_ℝ • ph₂))‖ ≤
      (114 * (|κ| / m)) * ‖z₁ - z₂‖ := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_div,
      abs_mul, abs_of_pos hm, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
    have hsum : ‖∑ j : Fin N,
        ((truncRad 2 (x₁ j) - ⟪xh₁, truncRad 2 (x₁ j)⟫_ℝ • ph₁) -
          (truncRad 2 (x₂ j) - ⟪xh₂, truncRad 2 (x₂ j)⟫_ℝ • ph₂))‖ ≤
        (N : ℝ) * (114 * ‖z₁ - z₂‖) := by
      calc ‖∑ j : Fin N, _‖
        _ ≤ ∑ j : Fin N,
              ‖(truncRad 2 (x₁ j) - ⟪xh₁, truncRad 2 (x₁ j)⟫_ℝ • ph₁) -
                (truncRad 2 (x₂ j) - ⟪xh₂, truncRad 2 (x₂ j)⟫_ℝ • ph₂)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin N, (114 * ‖z₁ - z₂‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            set yj₁ := truncRad 2 (x₁ j); set yj₂ := truncRad 2 (x₂ j)
            have hyj₁ : ‖yj₁‖ ≤ 2 := norm_truncRad_le (by norm_num) _
            have hyj₂ : ‖yj₂‖ ≤ 2 := norm_truncRad_le (by norm_num) _
            have hyj_lip : ‖yj₁ - yj₂‖ ≤ 2 * ‖z₁ - z₂‖ :=
              (norm_truncRad_sub_le (by norm_num) _ _).trans
                (mul_le_mul_of_nonneg_left
                  ((norm_le_pi_norm (x₁ - x₂) j).trans (norm_fst_le (z₁ - z₂))) (by norm_num))
            have heq : (yj₁ - ⟪xh₁, yj₁⟫_ℝ • ph₁) - (yj₂ - ⟪xh₂, yj₂⟫_ℝ • ph₂) =
                (yj₁ - yj₂) - ⟪xh₁ - xh₂, yj₁⟫_ℝ • ph₁ -
                  ⟪xh₂, yj₁ - yj₂⟫_ℝ • ph₁ - ⟪xh₂, yj₂⟫_ℝ • (ph₁ - ph₂) := by
              rw [inner_sub_left, inner_sub_right]; module
            calc ‖(yj₁ - ⟪xh₁, yj₁⟫_ℝ • ph₁) - (yj₂ - ⟪xh₂, yj₂⟫_ℝ • ph₂)‖
              _ = ‖(yj₁ - yj₂) - ⟪xh₁ - xh₂, yj₁⟫_ℝ • ph₁ -
                    ⟪xh₂, yj₁ - yj₂⟫_ℝ • ph₁ - ⟪xh₂, yj₂⟫_ℝ • (ph₁ - ph₂)‖ := by rw [heq]
              _ ≤ ‖(yj₁ - yj₂) - ⟪xh₁ - xh₂, yj₁⟫_ℝ • ph₁ - ⟪xh₂, yj₁ - yj₂⟫_ℝ • ph₁‖ +
                    ‖⟪xh₂, yj₂⟫_ℝ • (ph₁ - ph₂)‖ := norm_sub_le _ _
              _ ≤ ‖(yj₁ - yj₂) - ⟪xh₁ - xh₂, yj₁⟫_ℝ • ph₁‖ +
                    ‖⟪xh₂, yj₁ - yj₂⟫_ℝ • ph₁‖ + ‖⟪xh₂, yj₂⟫_ℝ • (ph₁ - ph₂)‖ := by
                  gcongr; exact norm_sub_le _ _
              _ ≤ ‖yj₁ - yj₂‖ + ‖⟪xh₁ - xh₂, yj₁⟫_ℝ • ph₁‖ +
                    ‖⟪xh₂, yj₁ - yj₂⟫_ℝ • ph₁‖ + ‖⟪xh₂, yj₂⟫_ℝ • (ph₁ - ph₂)‖ := by
                  gcongr; exact norm_sub_le _ _
              _ ≤ 2 * ‖z₁ - z₂‖ + (2 * ‖z₁ - z₂‖) * 2 * 2 +
                    2 * (2 * ‖z₁ - z₂‖) * 2 + 2 * 2 * (24 * ‖z₁ - z₂‖) := by
                  simp only [norm_smul, Real.norm_eq_abs]
                  gcongr
                  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hxh_lip hyj₁
                      (norm_nonneg _) (by positivity))
                  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hxh₂ hyj_lip
                      (norm_nonneg _) (by positivity))
                  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hxh₂ hyj₂
                      (norm_nonneg _) (by positivity))
              _ ≤ 114 * ‖z₁ - z₂‖ := by linarith [norm_nonneg (z₁ - z₂)]
        _ = (N : ℝ) * (114 * ‖z₁ - z₂‖) := by simp
    by_cases hN : (N : ℝ) = 0
    · simp only [hN, mul_zero, div_zero, zero_mul]
      positivity
    · calc |κ| / (m * N) * ‖∑ j : Fin N, _‖
        _ ≤ |κ| / (m * N) * ((N : ℝ) * (114 * ‖z₁ - z₂‖)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (114 * (|κ| / m)) * ‖z₁ - z₂‖ := by
            field_simp [hm.ne', hN]
  have hterm4 :
      ‖(u i t - ⟪u i t, xh₁⟫_ℝ • ph₁) - (u i t - ⟪u i t, xh₂⟫_ℝ • ph₂)‖ ≤
      (52 * ‖u i t‖) * ‖z₁ - z₂‖ := by
    have heq : (u i t - ⟪u i t, xh₁⟫_ℝ • ph₁) - (u i t - ⟪u i t, xh₂⟫_ℝ • ph₂) =
        -⟪u i t, xh₁ - xh₂⟫_ℝ • ph₁ - ⟪u i t, xh₂⟫_ℝ • (ph₁ - ph₂) := by
      rw [inner_sub_right]; module
    calc ‖(u i t - ⟪u i t, xh₁⟫_ℝ • ph₁) - (u i t - ⟪u i t, xh₂⟫_ℝ • ph₂)‖
      _ = ‖-⟪u i t, xh₁ - xh₂⟫_ℝ • ph₁ - ⟪u i t, xh₂⟫_ℝ • (ph₁ - ph₂)‖ := by rw [heq]
      _ ≤ ‖-⟪u i t, xh₁ - xh₂⟫_ℝ • ph₁‖ + ‖⟪u i t, xh₂⟫_ℝ • (ph₁ - ph₂)‖ := norm_sub_le _ _
      _ = |⟪u i t, xh₁ - xh₂⟫_ℝ| * ‖ph₁‖ + |⟪u i t, xh₂⟫_ℝ| * ‖ph₁ - ph₂‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ (‖u i t‖ * (2 * ‖z₁ - z₂‖)) * 2 + (‖u i t‖ * 2) * (24 * ‖z₁ - z₂‖) := by
          gcongr
          · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxh_lip
              (norm_nonneg _))
          · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxh₂
              (norm_nonneg _))
      _ = (52 * ‖u i t‖) * ‖z₁ - z₂‖ := by ring
  dsimp only [regSecondOrderVelRHS]
  have hsplit : (-(‖vh₁‖ ^ 2) • ph₁ - (γ / m) • vh₁ +
      ((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x₁ j) - ⟪xh₁, truncRad 2 (x₁ j)⟫_ℝ • ph₁)) +
      (u i t - ⟪u i t, xh₁⟫_ℝ • ph₁)) -
    (-(‖vh₂‖ ^ 2) • ph₂ - (γ / m) • vh₂ +
      ((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x₂ j) - ⟪xh₂, truncRad 2 (x₂ j)⟫_ℝ • ph₂)) +
      (u i t - ⟪u i t, xh₂⟫_ℝ • ph₂)) =
    (-(‖vh₁‖ ^ 2) • ph₁ - -(‖vh₂‖ ^ 2) • ph₂) +
    (-((γ / m) • vh₁) - -((γ / m) • vh₂)) +
    (((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x₁ j) - ⟪xh₁, truncRad 2 (x₁ j)⟫_ℝ • ph₁)) -
      ((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x₂ j) - ⟪xh₂, truncRad 2 (x₂ j)⟫_ℝ • ph₂))) +
    ((u i t - ⟪u i t, xh₁⟫_ℝ • ph₁) - (u i t - ⟪u i t, xh₂⟫_ℝ • ph₂)) := by abel
  rw [hsplit]
  calc ‖_‖
    _ ≤ ‖(-(‖vh₁‖ ^ 2) • ph₁ - -(‖vh₂‖ ^ 2) • ph₂) +
          (-((γ / m) • vh₁) - -((γ / m) • vh₂)) +
          (((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x₁ j) - ⟪xh₁, truncRad 2 (x₁ j)⟫_ℝ • ph₁)) -
            ((κ / (m * N)) • ∑ j : Fin N,
              (truncRad 2 (x₂ j) - ⟪xh₂, truncRad 2 (x₂ j)⟫_ℝ • ph₂)))‖ +
        ‖(u i t - ⟪u i t, xh₁⟫_ℝ • ph₁) - (u i t - ⟪u i t, xh₂⟫_ℝ • ph₂)‖ := norm_add_le _ _
    _ ≤ ‖(-(‖vh₁‖ ^ 2) • ph₁ - -(‖vh₂‖ ^ 2) • ph₂) +
          (-((γ / m) • vh₁) - -((γ / m) • vh₂))‖ +
        ‖((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x₁ j) - ⟪xh₁, truncRad 2 (x₁ j)⟫_ℝ • ph₁)) -
          ((κ / (m * N)) • ∑ j : Fin N,
            (truncRad 2 (x₂ j) - ⟪xh₂, truncRad 2 (x₂ j)⟫_ℝ • ph₂))‖ +
        ‖(u i t - ⟪u i t, xh₁⟫_ℝ • ph₁) - (u i t - ⟪u i t, xh₂⟫_ℝ • ph₂)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖-(‖vh₁‖ ^ 2) • ph₁ - -(‖vh₂‖ ^ 2) • ph₂‖ +
        ‖-((γ / m) • vh₁) - -((γ / m) • vh₂)‖ +
        ‖((κ / (m * N)) • ∑ j : Fin N, (truncRad 2 (x₁ j) - ⟪xh₁, truncRad 2 (x₁ j)⟫_ℝ • ph₁)) -
          ((κ / (m * N)) • ∑ j : Fin N,
            (truncRad 2 (x₂ j) - ⟪xh₂, truncRad 2 (x₂ j)⟫_ℝ • ph₂))‖ +
        ‖(u i t - ⟪u i t, xh₁⟫_ℝ • ph₁) - (u i t - ⟪u i t, xh₂⟫_ℝ • ph₂)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (8 * B + 24 * B ^ 2) * ‖z₁ - z₂‖ + (2 * (γ / m)) * ‖z₁ - z₂‖ +
        (114 * (|κ| / m)) * ‖z₁ - z₂‖ + (52 * ‖u i t‖) * ‖z₁ - z₂‖ := by gcongr
    _ = (8 * B + 24 * B ^ 2 + 2 * (γ / m) + 114 * (|κ| / m) + 52 * ‖u i t‖) * ‖z₁ - z₂‖ := by ring

private lemma integrableOn_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {A : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (∑ i ∈ s, f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact integrableOn_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (∑ i ∈ s, f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact aestronglyMeasurable_const
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {A : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pi_eq_sum_single {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Fin N → E) :
    f = ∑ i : Fin N, fun t ↦
      (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ E) i) (f t i) := by
  ext t j
  rw [Finset.sum_apply, Finset.sum_apply]
  have hterm : ∀ i : Fin N,
      ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ E) i) (f t i)) j =
        if j = i then f t i else 0 := fun i ↦ by
    simp [Pi.single_apply]
  simp_rw [hterm]
  simp

private lemma integrableOn_pi_of_components {N d : ℕ} {s : Set ℝ}
    {g : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, IntegrableOn (fun t ↦ g t i) s) :
    IntegrableOn g s := by
  rw [pi_eq_sum_single g]
  exact integrableOn_finset_sum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).integrable_comp (hg i)

private lemma aestronglyMeasurable_pi_of_components {N d : ℕ} {μ : Measure ℝ}
    {g : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, AEStronglyMeasurable (fun t ↦ g t i) μ) :
    AEStronglyMeasurable g μ := by
  rw [pi_eq_sum_single g]
  exact aestronglyMeasurable_finset_sum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).continuous.comp_aestronglyMeasurable
      (hg i)

private lemma isCaratheodoryLipschitzOn_regSecondOrderRHS {N d : ℕ} {m γ κ T B : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T) (hB : 0 ≤ B)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u) :
    ODE.IsCaratheodoryLipschitzOn (regSecondOrderRHS m γ κ B u) 0 T
      (fun t ↦ 1 + 8 * B + 24 * B ^ 2 + 2 * (γ / m) + 114 * (|κ| / m) +
        52 * ∑ i : Fin N, ‖u i t‖) := by
  let C₀ : ℝ := 1 + 8 * B + 24 * B ^ 2 + 2 * (γ / m) + 114 * (|κ| / m)
  let k : ℝ → ℝ := fun t ↦ C₀ + 52 * ∑ i : Fin N, ‖u i t‖
  have hu_int : ∀ i : Fin N, IntegrableOn (u i) (Icc 0 T) := fun i ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
      (intervalIntegrable_of_memLp_two hT.le ((isAdmissibleControl_iff T u).mp hu i))
  have hsum_int : IntegrableOn (fun t ↦ ∑ i : Fin N, ‖u i t‖) (Icc 0 T) := by
    convert integrableOn_finset_sum Finset.univ fun i _ ↦ (hu_int i).norm using 1
    funext t
    exact (Finset.sum_apply t Finset.univ fun i a ↦ ‖u i a‖).symm
  have hk_int : IntegrableOn k (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hsum_int.const_mul 52)
  have hk_nn : ∀ t, 0 ≤ k t := fun t ↦ by
    dsimp only [k, C₀]
    have hsum : 0 ≤ ∑ i : Fin N, ‖u i t‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    have hgm : 0 ≤ γ / m := div_nonneg hγ hm.le
    have hkm : 0 ≤ |κ| / m := div_nonneg (abs_nonneg κ) hm.le
    linarith
  have h0_eq : (fun t ↦ regSecondOrderRHS m γ κ B u t 0) =
      fun t ↦ ((0 : Fin N → EuclideanSpace ℝ (Fin d)), fun i ↦ u i t) := by
    funext t
    refine Prod.ext rfl (funext fun i ↦ ?_)
    change regSecondOrderVelRHS m γ κ B u t 0 0 i = u i t
    simp [regSecondOrderVelRHS, truncRad, unitClamp, hB]
  have h0_int : IntegrableOn (fun t ↦ regSecondOrderRHS m γ κ B u t 0) (Icc 0 T) := by
    rw [h0_eq]
    exact integrableOn_zero.prodMk (integrableOn_pi_of_components hu_int)
  refine ⟨hT.le, hk_int, Eventually.of_forall hk_nn, fun z ↦ ?_, h0_int,
    Eventually.of_forall fun t z₁ z₂ ↦ ?_⟩
  · refine aestronglyMeasurable_const.prodMk (aestronglyMeasurable_pi_of_components fun i ↦ ?_)
    dsimp only [regSecondOrderRHS, regSecondOrderVelRHS]
    have hu_meas : AEStronglyMeasurable (u i) (volume.restrict (Icc 0 T)) :=
      ((isAdmissibleControl_iff T u).mp hu i).aestronglyMeasurable
    have hinner_meas : AEStronglyMeasurable (fun t ↦ ⟪u i t, truncRad 2 (z.1 i)⟫_ℝ)
        (volume.restrict (Icc 0 T)) :=
      continuous_inner.comp_aestronglyMeasurable₂ hu_meas aestronglyMeasurable_const
    exact aestronglyMeasurable_const.add
      (hu_meas.sub (hinner_meas.smul aestronglyMeasurable_const))
  · rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖z₁.2 - z₂.2‖ ≤ 1 * ‖z₁ - z₂‖ := by rw [one_mul]; exact norm_snd_le (z₁ - z₂)
        _ ≤ k t * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right (by
            dsimp only [k, C₀]
            have : 0 ≤ ∑ i : Fin N, ‖u i t‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
            have : 0 ≤ B ^ 2 := sq_nonneg B
            have : 0 ≤ γ / m := div_nonneg hγ hm.le
            have : 0 ≤ |κ| / m := div_nonneg (abs_nonneg κ) hm.le
            linarith) (norm_nonneg _)
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (hk_nn t) (norm_nonneg _))]
      intro i
      refine (regSecondOrderVelRHS_lipschitz hm hγ hB u t z₁ z₂ i).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [k, C₀]
      have hle : ‖u i t‖ ≤ ∑ j : Fin N, ‖u j t‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j t)) (Finset.mem_univ i)
      linarith

private lemma integrableOn_secondOrderVelRHS_of_nonvanishing {N d : ℕ} {m γ κ T : ℝ}
    (hT : 0 ≤ T) {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hv_cont : ContinuousOn v (Icc 0 T))
    (hne : ∀ t ∈ Icc 0 T, ∀ i : Fin N, x t i ≠ 0) :
    IntegrableOn (fun t ↦ secondOrderVelRHS m γ κ u t (x t) (v t)) (Icc 0 T) := by
  refine integrableOn_pi_of_components fun i ↦ ?_
  have hu_int : IntegrableOn (u i) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (intervalIntegrable_of_memLp_two hT ((isAdmissibleControl_iff T u).mp hu i))
  have hu_meas : AEStronglyMeasurable (u i) (volume.restrict (Icc 0 T)) :=
    ((isAdmissibleControl_iff T u).mp hu i).aestronglyMeasurable
  have hxi_cont : ContinuousOn (fun t ↦ x t i) (Icc 0 T) :=
    (continuous_apply i).comp_continuousOn hx_cont
  have hvi_cont : ContinuousOn (fun t ↦ v t i) (Icc 0 T) :=
    (continuous_apply i).comp_continuousOn hv_cont
  obtain ⟨smin, hsmin_mem, hsmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT⟩ hxi_cont.norm
  set δ : ℝ := ‖x smin i‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hne smin hsmin_mem i)
  have hx_lo : ∀ t ∈ Icc 0 T, δ ≤ ‖x t i‖ := fun t ht ↦ hsmin ht
  have hnorm_ne : ∀ t ∈ Icc 0 T, ‖x t i‖ ^ 2 ≠ 0 := fun t ht ↦
    pow_ne_zero 2 (by linarith [hx_lo t ht])
  have hinv_cont : ContinuousOn (fun t ↦ (‖x t i‖ ^ 2)⁻¹) (Icc 0 T) :=
    (hxi_cont.norm.pow 2).inv₀ hnorm_ne
  have h1 : ContinuousOn (fun t ↦ -(‖v t i‖ ^ 2 / ‖x t i‖ ^ 2) • x t i - (γ / m) • v t i)
      (Icc 0 T) :=
    (((hvi_cont.norm.pow 2).div (hxi_cont.norm.pow 2) hnorm_ne).neg.smul hxi_cont).sub
      ((continuousOn_const (c := γ / m)).smul hvi_cont)
  have h2 : ContinuousOn
      (fun t ↦ (κ / (m * N)) • ∑ j : Fin N, (x t j - (⟪x t i, x t j⟫_ℝ / ‖x t i‖ ^ 2) • x t i))
      (Icc 0 T) :=
    (continuousOn_const (c := κ / (m * N))).smul (continuousOn_sum_finset Finset.univ fun j _ ↦ by
      have hxj_cont : ContinuousOn (fun t ↦ x t j) (Icc 0 T) :=
        (continuous_apply j).comp_continuousOn hx_cont
      exact hxj_cont.sub
        (((hxi_cont.inner (𝕜 := ℝ) hxj_cont).div (hxi_cont.norm.pow 2) hnorm_ne).smul hxi_cont))
  have h3_meas : AEStronglyMeasurable
      (fun t ↦ u i t - (⟪u i t, x t i⟫_ℝ / ‖x t i‖ ^ 2) • x t i) (volume.restrict (Icc 0 T)) :=
    hu_meas.sub
      (((continuous_inner.comp_aestronglyMeasurable₂ hu_meas
        (hxi_cont.aestronglyMeasurable measurableSet_Icc)).mul
        (hinv_cont.aestronglyMeasurable measurableSet_Icc)).smul
        (hxi_cont.aestronglyMeasurable measurableSet_Icc))
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxi_cont
  set Mx : ℝ := max Rx 0
  have h3 : IntegrableOn (fun t ↦ u i t - (⟪u i t, x t i⟫_ℝ / ‖x t i‖ ^ 2) • x t i) (Icc 0 T) := by
    refine (hu_int.norm.const_mul (1 + δ⁻¹ ^ 2 * Mx ^ 2)).mono' h3_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hxi_le : ‖x t i‖ ≤ Mx := (hRx t ht).trans (le_max_left Rx 0)
    have hinv_le : (‖x t i‖ ^ 2)⁻¹ ≤ δ⁻¹ ^ 2 := by
      have hsq : δ ^ 2 ≤ ‖x t i‖ ^ 2 := by nlinarith [hx_lo t ht]
      have hinv : (‖x t i‖ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
      exact hinv.trans_eq (inv_pow δ 2).symm
    calc ‖u i t - (⟪u i t, x t i⟫_ℝ / ‖x t i‖ ^ 2) • x t i‖
      _ ≤ ‖u i t‖ + ‖(⟪u i t, x t i⟫_ℝ / ‖x t i‖ ^ 2) • x t i‖ := norm_sub_le _ _
      _ = ‖u i t‖ + |⟪u i t, x t i⟫_ℝ| * (‖x t i‖ ^ 2)⁻¹ * ‖x t i‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖x t i‖),
            div_eq_mul_inv]
      _ ≤ ‖u i t‖ + (‖u i t‖ * Mx) * δ⁻¹ ^ 2 * Mx := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hxi_le (norm_nonneg _))
      _ = (1 + δ⁻¹ ^ 2 * Mx ^ 2) * ‖u i t‖ := by ring
  have hsum_eq : (fun t ↦ secondOrderVelRHS m γ κ u t (x t) (v t) i) =
      fun t ↦ (-(‖v t i‖ ^ 2 / ‖x t i‖ ^ 2) • x t i - (γ / m) • v t i) +
        (κ / (m * N)) • ∑ j : Fin N, (x t j - (⟪x t i, x t j⟫_ℝ / ‖x t i‖ ^ 2) • x t i) +
        (u i t - (⟪u i t, x t i⟫_ℝ / ‖x t i‖ ^ 2) • x t i) := by
    funext t; exact secondOrderVelRHS_apply m γ κ u t (x t) (v t) i
  rw [hsum_eq]
  exact (h1.integrableOn_Icc.add h2.integrableOn_Icc).add h3

private lemma isSecondOrderSol_iff_integral {N d : ℕ} {m γ κ T : ℝ}
    (hT : 0 ≤ T) {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsSecondOrderSol m γ κ T x₀ v₀ u x v ↔
      ContinuousOn x (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ i : Fin N, x t i ≠ 0) ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      (∀ t ∈ Icc 0 T, v t = v₀ + ∫ s in (0 : ℝ)..t, secondOrderVelRHS m γ κ u s (x s) (v s)) := by
  rw [isSecondOrderSol_iff]
  constructor
  · rintro ⟨hx_ac, hv_ac, hx0, hv0, hne, hderiv⟩
    have hx_cont : ContinuousOn x (Icc 0 T) := by
      have h := AbsolutelyContinuousOnInterval.continuousOn hx_ac; rwa [uIcc_of_le hT] at h
    have hv_cont : ContinuousOn v (Icc 0 T) := by
      have h := AbsolutelyContinuousOnInterval.continuousOn hv_ac; rwa [uIcc_of_le hT] at h
    have hv_int : IntegrableOn v (Icc 0 T) := hv_cont.integrableOn_Icc
    have hrhs_int : IntegrableOn (fun t ↦ secondOrderVelRHS m γ κ u t (x t) (v t)) (Icc 0 T) :=
      integrableOn_secondOrderVelRHS_of_nonvanishing hT hu hx_cont hv_cont hne
    have hxeq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := x) hT hv_int).mp ⟨hx_ac, hderiv.mono fun _ ht ↦ ht.1⟩
    have hveq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := v) hT hrhs_int).mp ⟨hv_ac, hderiv.mono fun _ ht ↦ ht.2⟩
    refine ⟨hx_cont, hv_cont, hne, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [← hx0]; exact hxeq t ht
    · rw [← hv0]; exact hveq t ht
  · rintro ⟨hx_cont, hv_cont, hne, hxeq, hveq⟩
    have hv_int : IntegrableOn v (Icc 0 T) := hv_cont.integrableOn_Icc
    have hrhs_int : IntegrableOn (fun t ↦ secondOrderVelRHS m γ κ u t (x t) (v t)) (Icc 0 T) :=
      integrableOn_secondOrderVelRHS_of_nonvanishing hT hu hx_cont hv_cont hne
    have hx0 : x 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hxeq 0 (left_mem_Icc.mpr hT)
    have hv0 : v 0 = v₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hveq 0 (left_mem_Icc.mpr hT)
    have hx_pair :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x) hT hv_int).mpr fun t ht ↦ by rw [hx0]; exact hxeq t ht
    have hv_pair :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := v) hT hrhs_int).mpr fun t ht ↦ by rw [hv0]; exact hveq t ht
    refine ⟨hx_pair.1, hv_pair.1, hx0, hv0, hne, ?_⟩
    filter_upwards [hx_pair.2, hv_pair.2] with t htx htv
    exact ⟨htx, htv⟩

private lemma smoothNorm_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : ℝ → E} {y' : E} {t ε : ℝ} (hε : 0 < ε) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ Real.sqrt (‖y s‖ ^ 2 + ε ^ 2))
      (⟪y t, y'⟫_ℝ / Real.sqrt (‖y t‖ ^ 2 + ε ^ 2)) t := by
  have hpos : 0 < ⟪y t, y t⟫_ℝ + ε ^ 2 := by
    rw [real_inner_self_eq_norm_sq]; positivity
  have hinner : HasDerivAt (fun s ↦ ⟪y s, y s⟫_ℝ + ε ^ 2) (2 * ⟪y t, y'⟫_ℝ) t := by
    refine ((hy.inner ℝ hy).add_const (ε ^ 2)).congr_deriv ?_
    rw [real_inner_comm y' (y t)]; ring
  have hnorm_sq : (fun s ↦ Real.sqrt (‖y s‖ ^ 2 + ε ^ 2)) =
      fun s ↦ Real.sqrt (⟪y s, y s⟫_ℝ + ε ^ 2) := by
    ext s; rw [real_inner_self_eq_norm_sq]
  rw [hnorm_sq]
  refine (hinner.sqrt hpos.ne').congr_deriv ?_
  rw [real_inner_self_eq_norm_sq]
  field_simp [hpos.ne']

private lemma smoothNorm_lipschitz {E : Type*} [NormedAddCommGroup E] (ε : ℝ) :
    LipschitzWith 1 (fun y : E ↦ Real.sqrt (‖y‖ ^ 2 + ε ^ 2)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hx_nn : 0 ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
  have hy_nn : 0 ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (‖x‖ ^ 2 + ε ^ 2) - Real.sqrt (‖y‖ ^ 2 + ε ^ 2)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hprod : ‖x‖ * ‖y‖ + ε ^ 2 ≤
        Real.sqrt (‖x‖ ^ 2 + ε ^ 2) * Real.sqrt (‖y‖ ^ 2 + ε ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff_sq : 0 ≤ ε ^ 2 * (‖x‖ - ‖y‖) ^ 2 := by positivity
      linarith [show (‖x‖ ^ 2 + ε ^ 2) * (‖y‖ ^ 2 + ε ^ 2) =
        (‖x‖ * ‖y‖ + ε ^ 2) ^ 2 + ε ^ 2 * (‖x‖ - ‖y‖) ^ 2 by ring]
    have habs_le : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    have hdiff : (‖x‖ - ‖y‖) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [← sq_abs (‖x‖ - ‖y‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    linarith [show ‖x‖ ^ 2 + ε ^ 2 + (‖y‖ ^ 2 + ε ^ 2) - 2 * (‖x‖ * ‖y‖ + ε ^ 2) =
      (‖x‖ - ‖y‖) ^ 2 by ring]
  rw [abs_le]
  constructor <;> nlinarith [norm_nonneg (x - y)]

private lemma ac_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪f t, g t⟫_ℝ) a b :=
  (AbsolutelyContinuousOnInterval.prodMk hf hg).comp_of_contDiffAt
    (φ := fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ) fun _ _ ↦ contDiff_inner.contDiffAt

private lemma proj_lipschitzWith (N d : ℕ) (i : Fin N) :
    LipschitzWith 1 (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_le_pi_norm (x - y) i

private lemma hasDerivAt_coord {N d : ℕ} {f : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {f' : Fin N → EuclideanSpace ℝ (Fin d)} {s : ℝ} (h : HasDerivAt f f' s) (i : Fin N) :
    HasDerivAt (fun r ↦ f r i) (f' i) s :=
  (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).hasFDerivAt.comp_hasDerivAt s h

private lemma ac_coord_subinterval {N d : ℕ} {T t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (ht : t ∈ Icc 0 t₀)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T) (i : Fin N) :
    AbsolutelyContinuousOnInterval (fun s ↦ x s i) 0 t :=
  (proj_lipschitzWith N d i).lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _)
    (AbsolutelyContinuousOnInterval.mono hx_ac
      (by rw [uIcc_of_le ht.1, uIcc_of_le (ht₀.1.trans ht₀.2)]
          exact Icc_subset_Icc_right (ht.2.trans ht₀.2)))

private lemma tangent_of_bounds_on_subinterval {N d : ℕ} {m γ κ T B t₀ : ℝ}
    (ht₀_mem : t₀ ∈ Icc 0 T)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsTangentConfig x₀ v₀)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T) (hv_ac : AbsolutelyContinuousOnInterval v 0 T)
    (hx0 : x 0 = x₀) (hv0 : v 0 = v₀)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 t₀),
      HasDerivAt x (v t) t ∧ HasDerivAt v (regSecondOrderVelRHS m γ κ B u t (x t) (v t)) t)
    (hbounds : ∀ t ∈ Icc 0 t₀, ∀ i : Fin N, (1 / 2 : ℝ) ≤ ‖x t i‖ ∧ ‖x t i‖ ≤ 2 ∧ ‖v t i‖ ≤ B) :
    ∀ t ∈ Icc 0 t₀, IsTangentConfig (x t) (v t) := by
  intro t ht
  rw [isTangentConfig_iff]
  intro i
  have hxt_sub : Icc 0 t ⊆ Icc 0 t₀ := Icc_subset_Icc_right ht.2
  have hxi_ac : AbsolutelyContinuousOnInterval (fun s ↦ x s i) 0 t :=
    ac_coord_subinterval ht₀_mem ht hx_ac i
  have hvi_ac : AbsolutelyContinuousOnInterval (fun s ↦ v s i) 0 t :=
    ac_coord_subinterval ht₀_mem ht hv_ac i
  have hφ_ac : AbsolutelyContinuousOnInterval
      (fun s ↦ ⟪x s i, v s i⟫_ℝ * Real.exp ((γ / m) * s)) 0 t := by
    have hinner_ac : AbsolutelyContinuousOnInterval (fun s ↦ ⟪x s i, v s i⟫_ℝ) 0 t :=
      ac_inner hxi_ac hvi_ac
    have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp ((γ / m) * s)) 0 t := by
      have hlin_lip : LipschitzWith ‖(ContinuousLinearMap.mul ℝ ℝ) (γ / m)‖₊
          (fun s : ℝ ↦ (γ / m) * s) :=
        (ContinuousLinearMap.mul ℝ ℝ (γ / m)).lipschitzWith
      have hlin_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (γ / m) * s) 0 t :=
        hlin_lip.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _)
          (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)
      exact AbsolutelyContinuousOnInterval.comp_of_contDiffAt hlin_ac
        (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
    exact AbsolutelyContinuousOnInterval.mul hinner_ac hexp_ac
  have hφ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      deriv (fun r ↦ ⟪x r i, v r i⟫_ℝ * Real.exp ((γ / m) * r)) s = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with s hs hst
    have hst₀ : s ∈ Icc 0 t₀ := hxt_sub hst
    have hxi_d : HasDerivAt (fun r ↦ x r i) (v s i) s := hasDerivAt_coord (hs hst₀).1 i
    have hvi_d :
        HasDerivAt (fun r ↦ v r i) (regSecondOrderVelRHS m γ κ B u s (x s) (v s) i) s :=
      hasDerivAt_coord (hs hst₀).2 i
    have hexp_d : HasDerivAt (fun r ↦ Real.exp ((γ / m) * r))
        ((γ / m) * Real.exp ((γ / m) * s)) s := by
      simpa only [id, mul_one, mul_comm] using ((hasDerivAt_id s).const_mul (γ / m)).exp
    have hd : HasDerivAt (fun r ↦ ⟪x r i, v r i⟫_ℝ * Real.exp ((γ / m) * r)) 0 s :=
      ((hxi_d.inner ℝ hvi_d).mul hexp_d).congr_deriv (by
        rw [real_inner_self_eq_norm_sq, inner_regSecondOrderVelRHS_of_bounds
          (fun j ↦ ⟨(hbounds s hst₀ j).1, (hbounds s hst₀ j).2.1⟩)
          (fun j ↦ (hbounds s hst₀ j).2.2) i]
        ring)
    exact hd.deriv
  have horth_all : ∀ s ∈ Icc 0 t, ⟪x s i, v s i⟫_ℝ = 0 := by
    intro s hs
    have hφs_ac : AbsolutelyContinuousOnInterval
        (fun r ↦ ⟪x r i, v r i⟫_ℝ * Real.exp ((γ / m) * r)) 0 s :=
      AbsolutelyContinuousOnInterval.mono hφ_ac
        (by rw [uIcc_of_le hs.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hs.2)
    have hsub_s : ⟪x s i, v s i⟫_ℝ * Real.exp ((γ / m) * s) -
        ⟪x 0 i, v 0 i⟫_ℝ * Real.exp ((γ / m) * 0) = 0 :=
      (AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hφs_ac).symm.trans
        ((intervalIntegral.integral_congr_ae_restrict (by
            rw [uIoc_of_le hs.1]
            exact ae_restrict_of_ae_restrict_of_subset
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hφ_deriv)).trans
          intervalIntegral.integral_zero)
    have h0 : ⟪x 0 i, v 0 i⟫_ℝ = 0 := by
      rw [hx0, hv0]; exact ((isTangentConfig_iff x₀ v₀).mp hinit i).2
    have hprod0 : ⟪x s i, v s i⟫_ℝ * Real.exp ((γ / m) * s) = 0 := by
      simpa only [h0, zero_mul, sub_zero] using hsub_s
    exact (mul_eq_zero.mp hprod0).resolve_right (Real.exp_ne_zero _)
  have hnorm_ac : AbsolutelyContinuousOnInterval (fun s ↦ ‖x s i‖ ^ 2) 0 t := by
    have heq : (fun s ↦ ‖x s i‖ ^ 2) = fun s ↦ ⟪x s i, x s i⟫_ℝ := by
      funext s; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact ac_inner hxi_ac hxi_ac
  have hnorm_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv (fun r ↦ ‖x r i‖ ^ 2) s = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with s hs hst
    have hxi_d : HasDerivAt (fun r ↦ x r i) (v s i) s := hasDerivAt_coord (hs (hxt_sub hst)).1 i
    have hd : HasDerivAt (fun r ↦ ‖x r i‖ ^ 2) (2 * ⟪x s i, v s i⟫_ℝ) s := by
      have heq : (fun r ↦ ‖x r i‖ ^ 2) = fun r ↦ ⟪x r i, x r i⟫_ℝ := by
        funext r; rw [real_inner_self_eq_norm_sq]
      rw [heq]
      refine (hxi_d.inner ℝ hxi_d).congr_deriv ?_
      rw [real_inner_comm (v s i) (x s i)]; ring
    rw [hd.deriv, horth_all s hst, mul_zero]
  have hnorm_sq1 : ‖x t i‖ ^ 2 = 1 := by
    have hsub1 : ‖x t i‖ ^ 2 - ‖x 0 i‖ ^ 2 = 0 :=
      (AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hnorm_ac).symm.trans
        ((intervalIntegral.integral_congr_ae_restrict (by
            rw [uIoc_of_le ht.1]
            exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hnorm_deriv)).trans
          intervalIntegral.integral_zero)
    have h0 : ‖x 0 i‖ = 1 := by
      rw [hx0]; exact ((isTangentConfig_iff x₀ v₀).mp hinit i).1
    rw [h0, one_pow] at hsub1
    linarith
  have hnorm1 : ‖x t i‖ = 1 := by nlinarith [norm_nonneg (x t i)]
  exact ⟨hnorm1, horth_all t ⟨ht.1, le_rfl⟩⟩

private lemma speed_bound_of_tangent_on_subinterval {N d : ℕ} {m γ κ T B t₀ : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T) (ht₀_mem : t₀ ∈ Icc 0 T)
    {v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hv_ac : AbsolutelyContinuousOnInterval v 0 T) (hv0 : v 0 = v₀)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 t₀),
      HasDerivAt x (v t) t ∧ HasDerivAt v (regSecondOrderVelRHS m γ κ B u t (x t) (v t)) t)
    (hbounds : ∀ t ∈ Icc 0 t₀, ∀ i : Fin N, (1 / 2 : ℝ) ≤ ‖x t i‖ ∧ ‖x t i‖ ≤ 2 ∧ ‖v t i‖ ≤ B)
    (htan : ∀ t ∈ Icc 0 t₀, IsTangentConfig (x t) (v t)) :
    ∀ t ∈ Icc 0 t₀, ∀ i : Fin N,
      ‖v t i‖ ≤ ‖v₀ i‖ + (|κ| / m) * t + ∫ s in (0 : ℝ)..t, ‖u i s‖ := by
  intro t ht i
  have hu_int : IntervalIntegrable (fun s ↦ ‖u i s‖) volume 0 t :=
    ((intervalIntegrable_of_memLp_two hT.le ((isAdmissibleControl_iff T u).mp hu i)).mono_set
      (by rw [uIcc_of_le hT.le, uIcc_of_le ht.1]
          exact Icc_subset_Icc_right (ht.2.trans ht₀_mem.2))).norm
  have hvi_ac : AbsolutelyContinuousOnInterval (fun s ↦ v s i) 0 t :=
    ac_coord_subinterval ht₀_mem ht hv_ac i
  have heps_bound : ∀ ε > 0,
      Real.sqrt (‖v t i‖ ^ 2 + ε ^ 2) ≤
        Real.sqrt (‖v₀ i‖ ^ 2 + ε ^ 2) + (|κ| / m) * t + ∫ s in (0 : ℝ)..t, ‖u i s‖ := by
    intro ε hε
    let η : ℝ → ℝ := fun s ↦ Real.sqrt (‖v s i‖ ^ 2 + ε ^ 2)
    have hη_ac : AbsolutelyContinuousOnInterval η 0 t :=
      (smoothNorm_lipschitz ε).lipschitzOnWith.comp_absolutelyContinuousOnInterval
        (mapsTo_univ _ _) hvi_ac
    have hη_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        deriv η s ≤ |κ| / m + ‖u i s‖ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with s hs hst
      have hst₀ : s ∈ Icc 0 t₀ := (Icc_subset_Icc_right ht.2) hst
      have hvi_d :
          HasDerivAt (fun r ↦ v r i) (regSecondOrderVelRHS m γ κ B u s (x s) (v s) i) s :=
        hasDerivAt_coord (hs hst₀).2 i
      rw [(smoothNorm_hasDerivAt hε hvi_d).deriv]
      have hdenom_pos : 0 < Real.sqrt (‖v s i‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hv_le_denom : ‖v s i‖ ≤ Real.sqrt (‖v s i‖ ^ 2 + ε ^ 2) := by
        calc ‖v s i‖ = Real.sqrt (‖v s i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (v s i))).symm
          _ ≤ Real.sqrt (‖v s i‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      rw [regSecondOrderVelRHS_eq_of_bounds
        (fun j ↦ ⟨(hbounds s hst₀ j).1, (hbounds s hst₀ j).2.1⟩)
        (fun j ↦ (hbounds s hst₀ j).2.2) i]
      have htan_s := (isTangentConfig_iff (x s) (v s)).mp (htan s hst₀)
      have hinner_eq : ⟪v s i, secondOrderVelRHS m γ κ u s (x s) (v s) i⟫_ℝ =
          -(γ / m) * ⟪v s i, v s i⟫_ℝ + (κ / (m * N)) * ∑ j : Fin N, ⟪v s i, x s j⟫_ℝ +
            ⟪v s i, u i s⟫_ℝ := by
        rw [secondOrderVelRHS_apply, inner_add_right, inner_add_right, inner_sub_right,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_sum,
          inner_sub_right, inner_smul_right]
        have hvx : ⟪v s i, x s i⟫_ℝ = 0 := by rw [real_inner_comm]; exact (htan_s i).2
        simp_rw [inner_sub_right, inner_smul_right, hvx, mul_zero, sub_zero]
        ring
      have hinner_le : ⟪v s i, secondOrderVelRHS m γ κ u s (x s) (v s) i⟫_ℝ ≤
          (|κ| / m + ‖u i s‖) * Real.sqrt (‖v s i‖ ^ 2 + ε ^ 2) := by
        rw [hinner_eq]
        have h1 : -(γ / m) * ⟪v s i, v s i⟫_ℝ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hγ hm.le))
            real_inner_self_nonneg
        have h2 : (κ / (m * N)) * ∑ j : Fin N, ⟪v s i, x s j⟫_ℝ ≤ (|κ| / m) * ‖v s i‖ := by
          by_cases hN : (N : ℝ) = 0
          · simp only [hN, mul_zero, div_zero, zero_mul]
            positivity
          · calc (κ / (m * N)) * ∑ j : Fin N, ⟪v s i, x s j⟫_ℝ
              _ ≤ |κ / (m * N)| * |∑ j : Fin N, ⟪v s i, x s j⟫_ℝ| := by
                  rw [← abs_mul]; exact le_abs_self _
              _ ≤ (|κ| / (m * N)) * ∑ j : Fin N, |⟪v s i, x s j⟫_ℝ| := by
                  rw [abs_div, abs_mul, abs_of_pos hm,
                    abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
                  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
              _ ≤ (|κ| / (m * N)) * ∑ _j : Fin N, ‖v s i‖ := by
                  gcongr with j _
                  calc |⟪v s i, x s j⟫_ℝ| ≤ ‖v s i‖ * ‖x s j‖ := abs_real_inner_le_norm _ _
                    _ = ‖v s i‖ := by rw [(htan_s j).1, mul_one]
              _ = (|κ| / m) * ‖v s i‖ := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp [hm.ne', hN]
        have h3 : ⟪v s i, u i s⟫_ℝ ≤ ‖v s i‖ * ‖u i s‖ :=
          (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        calc -(γ / m) * ⟪v s i, v s i⟫_ℝ + (κ / (m * N)) * ∑ j : Fin N, ⟪v s i, x s j⟫_ℝ +
              ⟪v s i, u i s⟫_ℝ
          _ ≤ 0 + (|κ| / m) * ‖v s i‖ + ‖v s i‖ * ‖u i s‖ := by gcongr
          _ = (|κ| / m + ‖u i s‖) * ‖v s i‖ := by ring
          _ ≤ (|κ| / m + ‖u i s‖) * Real.sqrt (‖v s i‖ ^ 2 + ε ^ 2) :=
              mul_le_mul_of_nonneg_left hv_le_denom (by positivity)
      exact (div_le_iff₀ hdenom_pos).mpr hinner_le
    have hdiff : η t - η 0 ≤ (|κ| / m) * t + ∫ s in (0 : ℝ)..t, ‖u i s‖ := by
      rw [← AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hη_ac]
      have hdom : (∫ s in (0 : ℝ)..t, (|κ| / m + ‖u i s‖)) =
          (|κ| / m) * t + ∫ s in (0 : ℝ)..t, ‖u i s‖ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hu_int,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rw [← hdom]
      exact intervalIntegral.integral_mono_ae_restrict ht.1
        (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hη_ac)
        (intervalIntegrable_const.add hu_int) hη_deriv
    have hη0 : η 0 = Real.sqrt (‖v₀ i‖ ^ 2 + ε ^ 2) := by simp [η, hv0]
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := min 1 δ
  have hε : 0 < ε := lt_min zero_lt_one hδ
  have hv_le_ε : ‖v t i‖ ≤ Real.sqrt (‖v t i‖ ^ 2 + ε ^ 2) := by
    calc ‖v t i‖ = Real.sqrt (‖v t i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (v t i))).symm
      _ ≤ Real.sqrt (‖v t i‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hv0_le_ε : Real.sqrt (‖v₀ i‖ ^ 2 + ε ^ 2) ≤ ‖v₀ i‖ + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (v₀ i)]
  linarith [heps_bound ε hε, min_le_right (1 : ℝ) δ]

private lemma bootstrap_bounds_and_tangent_of_reg_sol {N d : ℕ} {m γ κ T B : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hinit : IsTangentConfig x₀ v₀)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hu : IsAdmissibleControl T u)
    (hB_bound : ∀ i : Fin N,
      ‖v₀ i‖ + (|κ| / m) * T + Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) ≤ B - 1)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T) (hv_ac : AbsolutelyContinuousOnInterval v 0 T)
    (hx0 : x 0 = x₀) (hv0 : v 0 = v₀)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (v t) t ∧ HasDerivAt v (regSecondOrderVelRHS m γ κ B u t (x t) (v t)) t) :
    (∀ t ∈ Icc 0 T, ∀ i : Fin N, (1 / 2 : ℝ) < ‖x t i‖ ∧ ‖x t i‖ < 2 ∧ ‖v t i‖ < B) ∧
    (∀ t ∈ Icc 0 T, IsTangentConfig (x t) (v t)) ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin N,
      ‖v t i‖ ≤ ‖v₀ i‖ + (|κ| / m) * T +
        Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2)) := by
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn hx_ac; rwa [uIcc_of_le hT.le] at h
  have hv_cont : ContinuousOn v (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn hv_ac; rwa [uIcc_of_le hT.le] at h
  let badSet : Set ℝ :=
    {t ∈ Icc 0 T | ¬ ∀ i : Fin N, (1 / 2 : ℝ) < ‖x t i‖ ∧ ‖x t i‖ < 2 ∧ ‖v t i‖ < B}
  have hbad_empty : badSet = ∅ := by
    by_contra hne
    obtain ⟨t_hit, ht_hit⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let xExt : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := IccExtend hT.le (fun t : Icc 0 T ↦ x t.1)
    let vExt : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := IccExtend hT.le (fun t : Icc 0 T ↦ v t.1)
    have hxExt_cont : Continuous xExt :=
      Continuous.Icc_extend' (hx_cont.comp_continuous continuous_subtype_val Subtype.prop)
    have hvExt_cont : Continuous vExt :=
      Continuous.Icc_extend' (hv_cont.comp_continuous continuous_subtype_val Subtype.prop)
    let goodExt : Set ℝ :=
      {t : ℝ | ∀ i : Fin N, (1 / 2 : ℝ) < ‖xExt t i‖ ∧ ‖xExt t i‖ < 2 ∧ ‖vExt t i‖ < B}
    have hgood_open : IsOpen goodExt := by
      have heq : goodExt = ⋂ i ∈ (Finset.univ : Finset (Fin N)),
          (({t : ℝ | (1 / 2 : ℝ) < ‖xExt t i‖} ∩
            {t : ℝ | ‖xExt t i‖ < 2}) ∩
            {t : ℝ | ‖vExt t i‖ < B}) := by
        ext t; simp [goodExt, and_assoc]
      rw [heq]
      refine isOpen_biInter_finset fun i _ ↦ ((isOpen_lt continuous_const
        (continuous_norm.comp ((continuous_apply i).comp hxExt_cont))).inter
        (isOpen_lt (continuous_norm.comp ((continuous_apply i).comp hxExt_cont))
          continuous_const)).inter
        (isOpen_lt (continuous_norm.comp ((continuous_apply i).comp hvExt_cont))
          continuous_const)
    have hbad_eq : badSet = Icc 0 T ∩ goodExtᶜ := by
      ext t
      simp only [badSet, goodExt, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
      refine ⟨fun ⟨ht, hnot⟩ ↦ ⟨ht, fun hgood ↦ hnot fun i ↦ ?_⟩,
        fun ⟨ht, hnot⟩ ↦ ⟨ht, fun hgood ↦ hnot fun i ↦ ?_⟩⟩
      · have hgi := hgood i
        have hxE : xExt t = x t := IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ x s.1) ht
        have hvE : vExt t = v t := IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ v s.1) ht
        simpa only [hxE, hvE] using hgi
      · have hxE : xExt t = x t := IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ x s.1) ht
        have hvE : vExt t = v t := IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ v s.1) ht
        rw [hxE, hvE]
        exact hgood i
    have hbad_comp : IsCompact badSet := by
      rw [hbad_eq]; exact isCompact_Icc.inter_right hgood_open.isClosed_compl
    obtain ⟨t₀, ht₀_mem, ht₀_least⟩ := hbad_comp.exists_isLeast ⟨t_hit, ht_hit⟩
    have ht₀_ne0 : t₀ ≠ 0 := by
      intro h0
      subst h0
      refine ht₀_mem.2 fun i ↦ ?_
      have hxi0 : ‖x 0 i‖ = 1 := by
        rw [hx0]; exact ((isTangentConfig_iff x₀ v₀).mp hinit i).1
      have hvi0 : ‖v 0 i‖ ≤ B - 1 := by
        rw [hv0]
        have hnn1 : 0 ≤ (|κ| / m) * T := by positivity
        have hnn2 : 0 ≤ Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) := by
          positivity
        linarith [hB_bound i]
      exact ⟨by linarith, by linarith, by linarith⟩
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (Ne.symm ht₀_ne0)
    have hprev_good : ∀ t ∈ Ico 0 t₀, ∀ i : Fin N,
        (1 / 2 : ℝ) < ‖x t i‖ ∧ ‖x t i‖ < 2 ∧ ‖v t i‖ < B := by
      intro t ht
      by_contra hnot
      have hmem : t ∈ badSet := ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hnot⟩
      exact not_lt_of_ge (ht₀_least hmem) ht.2
    have hclosed_bounds : ∀ t ∈ Icc 0 t₀, ∀ i : Fin N,
        (1 / 2 : ℝ) ≤ ‖x t i‖ ∧ ‖x t i‖ ≤ 2 ∧ ‖v t i‖ ≤ B := by
      intro t ht i
      rcases ht.2.eq_or_lt with rfl | hlt
      · have ht_pos : 0 < t := ht₀_pos
        have : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot le_rfl
        have hev : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t :=
          eventually_nhdsWithin_iff.mpr
            (Filter.mem_of_superset (Ioi_mem_nhds ht_pos) fun s hs hlt ↦ ⟨hs.le, hlt⟩)
        have hx_tend : Tendsto (fun s ↦ ‖xExt s i‖) (𝓝[<] t) (𝓝 ‖xExt t i‖) :=
          ((continuous_norm.comp ((continuous_apply i).comp hxExt_cont)).tendsto t).mono_left
            nhdsWithin_le_nhds
        have hv_tend : Tendsto (fun s ↦ ‖vExt s i‖) (𝓝[<] t) (𝓝 ‖vExt t i‖) :=
          ((continuous_norm.comp ((continuous_apply i).comp hvExt_cont)).tendsto t).mono_left
            nhdsWithin_le_nhds
        have hx_eq : xExt t i = x t i :=
          congrFun (IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ x s.1) ht₀_mem.1) i
        have hv_eq : vExt t i = v t i :=
          congrFun (IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ v s.1) ht₀_mem.1) i
        refine ⟨?_, ?_, ?_⟩
        · rw [← hx_eq]
          refine ge_of_tendsto hx_tend (hev.mono fun s hs ↦ ?_)
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩
          dsimp only [xExt]
          rw [congrFun (IccExtend_of_mem hT.le (fun r : Icc 0 T ↦ x r.1) hsT) i]
          exact (hprev_good s hs i).1.le
        · rw [← hx_eq]
          refine le_of_tendsto hx_tend (hev.mono fun s hs ↦ ?_)
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩
          dsimp only [xExt]
          rw [congrFun (IccExtend_of_mem hT.le (fun r : Icc 0 T ↦ x r.1) hsT) i]
          exact (hprev_good s hs i).2.1.le
        · rw [← hv_eq]
          refine le_of_tendsto hv_tend (hev.mono fun s hs ↦ ?_)
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩
          dsimp only [vExt]
          rw [congrFun (IccExtend_of_mem hT.le (fun r : Icc 0 T ↦ v r.1) hsT) i]
          exact (hprev_good s hs i).2.2.le
      · have hg := hprev_good t ⟨ht.1, hlt⟩ i
        exact ⟨hg.1.le, hg.2.1.le, hg.2.2.le⟩
    have hderiv_sub :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht₀_mem.1.2) hderiv
    have htan₀ := tangent_of_bounds_on_subinterval ht₀_mem.1 hinit hx_ac hv_ac hx0 hv0
      hderiv_sub hclosed_bounds
    have hvel₀ := speed_bound_of_tangent_on_subinterval hm hγ hT ht₀_mem.1 hu hv_ac hv0
      hderiv_sub hclosed_bounds htan₀
    refine ht₀_mem.2 fun i ↦ ?_
    have hxt₀_norm : ‖x t₀ i‖ = 1 :=
      ((isTangentConfig_iff (x t₀) (v t₀)).mp (htan₀ t₀ (right_mem_Icc.mpr ht₀_mem.1.1)) i).1
    have hcs := intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq (le_refl 0) ht₀_mem.1.1
      ht₀_mem.1.2 ((isAdmissibleControl_iff T u).mp hu i)
    rw [sub_zero] at hcs
    have hvt₀_le : ‖v t₀ i‖ ≤ B - 1 := by
      calc ‖v t₀ i‖
        _ ≤ ‖v₀ i‖ + (|κ| / m) * t₀ + ∫ s in (0 : ℝ)..t₀, ‖u i s‖ :=
            hvel₀ t₀ (right_mem_Icc.mpr ht₀_mem.1.1) i
        _ ≤ ‖v₀ i‖ + (|κ| / m) * T +
              Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) := by
            have h1 : (|κ| / m) * t₀ ≤ (|κ| / m) * T :=
              mul_le_mul_of_nonneg_left ht₀_mem.1.2 (by positivity)
            have h2 : Real.sqrt t₀ * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) ≤
                Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht₀_mem.1.2) (Real.sqrt_nonneg _)
            linarith
        _ ≤ B - 1 := hB_bound i
    exact ⟨by linarith, by linarith, by linarith⟩
  have hgood_all : ∀ t ∈ Icc 0 T, ∀ i : Fin N,
      (1 / 2 : ℝ) < ‖x t i‖ ∧ ‖x t i‖ < 2 ∧ ‖v t i‖ < B := by
    intro t ht
    by_contra hnot
    have hmem : t ∈ badSet := ⟨ht, hnot⟩
    rw [hbad_empty] at hmem
    exact hmem
  have hclosed_all : ∀ t ∈ Icc 0 T, ∀ i : Fin N,
      (1 / 2 : ℝ) ≤ ‖x t i‖ ∧ ‖x t i‖ ≤ 2 ∧ ‖v t i‖ ≤ B :=
    fun t ht i ↦ ⟨(hgood_all t ht i).1.le, (hgood_all t ht i).2.1.le, (hgood_all t ht i).2.2.le⟩
  have htan_all := tangent_of_bounds_on_subinterval (right_mem_Icc.mpr hT.le) hinit hx_ac hv_ac
    hx0 hv0 hderiv hclosed_all
  have hvel_all := speed_bound_of_tangent_on_subinterval hm hγ hT (right_mem_Icc.mpr hT.le) hu
    hv_ac hv0 hderiv hclosed_all htan_all
  refine ⟨hgood_all, htan_all, fun t ht i ↦ ?_⟩
  have hcs := intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq (le_refl 0) ht.1 ht.2
    ((isAdmissibleControl_iff T u).mp hu i)
  rw [sub_zero] at hcs
  have h1 : (|κ| / m) * t ≤ (|κ| / m) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have h2 : Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) ≤
      Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (Real.sqrt_nonneg _)
  linarith [hvel_all t ht i]

/-- Unconditional global existence, uniqueness, tangent-bundle invariance, and speed bound on
`[0, T]` for the controlled second-order swarm sphere system `(2.1)`. -/
theorem secondOrder_existsUnique_global {N d : ℕ} {m γ κ T : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hT : 0 < T)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hinit : IsTangentConfig x₀ v₀)
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : IsAdmissibleControl T u) :
    ∃ x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsSecondOrderSol m γ κ T x₀ v₀ u x v ∧
      (∀ t ∈ Icc (0 : ℝ) T, IsTangentConfig (x t) (v t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N,
        ‖v t i‖ ≤ ‖v₀ i‖ + (|κ| / m) * T +
          Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2)) ∧
      ∀ x' v' : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
        IsSecondOrderSol m γ κ T x₀ v₀ u x' v' →
        EqOn x' x (Icc (0 : ℝ) T) ∧ EqOn v' v (Icc (0 : ℝ) T) := by
  let B : ℝ := 1 + ∑ i : Fin N,
    (‖v₀ i‖ + (|κ| / m) * T + Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2))
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hsum : 0 ≤ ∑ i : Fin N,
        (‖v₀ i‖ + (|κ| / m) * T + Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2)) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith
  have hB_bound : ∀ i : Fin N,
      ‖v₀ i‖ + (|κ| / m) * T + Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) ≤
        B - 1 := by
    intro i
    dsimp only [B]
    have hle := Finset.single_le_sum
      (f := fun j : Fin N ↦
        ‖v₀ j‖ + (|κ| / m) * T + Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u j s‖ ^ 2))
      (fun j _ ↦ by positivity) (Finset.mem_univ i)
    linarith
  have hf := isCaratheodoryLipschitzOn_regSecondOrderRHS (κ := κ) hm hγ hT hB_pos.le hu
  let z : ℝ → PhaseState N d := hf.forwardSol (x₀, v₀)
  let x : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ (z t).1
  let v : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ (z t).2
  have hz_ac := hf.absolutelyContinuousOnInterval_forwardSol (x₀, v₀)
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T :=
    (LipschitzWith.of_dist_le_mul fun p q : PhaseState N d ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        simpa only [Prod.fst_sub] using norm_fst_le (p - q))
      |>.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hz_ac
  have hv_ac : AbsolutelyContinuousOnInterval v 0 T :=
    (LipschitzWith.of_dist_le_mul fun p q : PhaseState N d ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        simpa only [Prod.snd_sub] using norm_snd_le (p - q))
      |>.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) hz_ac
  have hx0 : x 0 = x₀ := congrArg Prod.fst (hf.forwardSol_initial (x₀, v₀))
  have hv0 : v 0 = v₀ := congrArg Prod.snd (hf.forwardSol_initial (x₀, v₀))
  have hderiv_reg : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (v t) t ∧ HasDerivAt v (regSecondOrderVelRHS m γ κ B u t (x t) (v t)) t := by
    filter_upwards [hf.ae_hasDerivAt_forwardSol (x₀, v₀)] with t ht
    exact ⟨ht.fst, ht.snd⟩
  obtain ⟨hbounds, htan, hvel⟩ := bootstrap_bounds_and_tangent_of_reg_sol hm hγ hT hinit hu hB_bound
    hx_ac hv_ac hx0 hv0 hderiv_reg
  have hne : ∀ t ∈ Icc 0 T, ∀ i : Fin N, x t i ≠ 0 := fun t ht i ↦
    norm_ne_zero_iff.mp (by linarith [(hbounds t ht i).1])
  have hderiv_orig : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (v t) t ∧ HasDerivAt v (secondOrderVelRHS m γ κ u t (x t) (v t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_reg] with t ht ht_mem
    refine ⟨(ht ht_mem).1, ?_⟩
    have hrhs_eq : regSecondOrderVelRHS m γ κ B u t (x t) (v t) =
        secondOrderVelRHS m γ κ u t (x t) (v t) := by
      funext i
      exact regSecondOrderVelRHS_eq_of_bounds
        (fun j ↦ ⟨(hbounds t ht_mem j).1.le, (hbounds t ht_mem j).2.1.le⟩)
        (fun j ↦ (hbounds t ht_mem j).2.2.le) i
    rw [← hrhs_eq]
    exact (ht ht_mem).2
  refine ⟨x, v, (isSecondOrderSol_iff m γ κ T x₀ v₀ u x v).mpr
    ⟨hx_ac, hv_ac, hx0, hv0, hne, hderiv_orig⟩, htan, hvel, fun x' v' hsol' ↦ ?_⟩
  obtain ⟨hx'_ac, hv'_ac, hx'0, hv'0, hne', hderiv'⟩ :=
    (isSecondOrderSol_iff m γ κ T x₀ v₀ u x' v').mp hsol'
  have hx'_cont : ContinuousOn x' (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn hx'_ac; rwa [uIcc_of_le hT.le] at h
  have hv'_cont : ContinuousOn v' (Icc 0 T) := by
    have h := AbsolutelyContinuousOnInterval.continuousOn hv'_ac; rwa [uIcc_of_le hT.le] at h
  let badSet' : Set ℝ :=
    {t ∈ Icc 0 T | ¬ ∀ i : Fin N, (1 / 2 : ℝ) < ‖x' t i‖ ∧ ‖x' t i‖ < 2 ∧ ‖v' t i‖ < B}
  have hbad'_empty : badSet' = ∅ := by
    by_contra hne_bad
    obtain ⟨t_hit, ht_hit⟩ := Set.nonempty_iff_ne_empty.mpr hne_bad
    let xExt' : ℝ → Fin N → EuclideanSpace ℝ (Fin d) :=
      IccExtend hT.le (fun t : Icc 0 T ↦ x' t.1)
    let vExt' : ℝ → Fin N → EuclideanSpace ℝ (Fin d) :=
      IccExtend hT.le (fun t : Icc 0 T ↦ v' t.1)
    have hxExt'_cont : Continuous xExt' :=
      Continuous.Icc_extend' (hx'_cont.comp_continuous continuous_subtype_val Subtype.prop)
    have hvExt'_cont : Continuous vExt' :=
      Continuous.Icc_extend' (hv'_cont.comp_continuous continuous_subtype_val Subtype.prop)
    let goodExt' : Set ℝ :=
      {t : ℝ | ∀ i : Fin N, (1 / 2 : ℝ) < ‖xExt' t i‖ ∧ ‖xExt' t i‖ < 2 ∧ ‖vExt' t i‖ < B}
    have hgood'_open : IsOpen goodExt' := by
      have heq : goodExt' = ⋂ i ∈ (Finset.univ : Finset (Fin N)),
          (({t : ℝ | (1 / 2 : ℝ) < ‖xExt' t i‖} ∩
            {t : ℝ | ‖xExt' t i‖ < 2}) ∩
            {t : ℝ | ‖vExt' t i‖ < B}) := by
        ext t; simp [goodExt', and_assoc]
      rw [heq]
      refine isOpen_biInter_finset fun i _ ↦ ((isOpen_lt continuous_const
        (continuous_norm.comp ((continuous_apply i).comp hxExt'_cont))).inter
        (isOpen_lt (continuous_norm.comp ((continuous_apply i).comp hxExt'_cont))
          continuous_const)).inter
        (isOpen_lt (continuous_norm.comp ((continuous_apply i).comp hvExt'_cont))
          continuous_const)
    have hbad'_eq : badSet' = Icc 0 T ∩ goodExt'ᶜ := by
      ext t
      simp only [badSet', goodExt', mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
      refine ⟨fun ⟨ht, hnot⟩ ↦ ⟨ht, fun hgood ↦ hnot fun i ↦ ?_⟩,
        fun ⟨ht, hnot⟩ ↦ ⟨ht, fun hgood ↦ hnot fun i ↦ ?_⟩⟩
      · have hgi := hgood i
        have hxE : xExt' t = x' t := IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ x' s.1) ht
        have hvE : vExt' t = v' t := IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ v' s.1) ht
        simpa only [hxE, hvE] using hgi
      · have hxE : xExt' t = x' t := IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ x' s.1) ht
        have hvE : vExt' t = v' t := IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ v' s.1) ht
        rw [hxE, hvE]
        exact hgood i
    have hbad'_comp : IsCompact badSet' := by
      rw [hbad'_eq]; exact isCompact_Icc.inter_right hgood'_open.isClosed_compl
    obtain ⟨t₀, ht₀_mem, ht₀_least⟩ := hbad'_comp.exists_isLeast ⟨t_hit, ht_hit⟩
    have ht₀_ne0 : t₀ ≠ 0 := fun h0 ↦ ht₀_mem.2 fun i ↦ by
      subst h0
      have hxi0 : ‖x' 0 i‖ = 1 := by rw [hx'0]; exact ((isTangentConfig_iff x₀ v₀).mp hinit i).1
      have hvi0 : ‖v' 0 i‖ ≤ B - 1 := by
        rw [hv'0]
        have hnn1 : 0 ≤ (|κ| / m) * T := by positivity
        have hnn2 : 0 ≤ Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) := by positivity
        linarith [hB_bound i]
      exact ⟨by linarith, by linarith, by linarith⟩
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (Ne.symm ht₀_ne0)
    have hprev'_good : ∀ t ∈ Ico 0 t₀, ∀ i : Fin N,
        (1 / 2 : ℝ) < ‖x' t i‖ ∧ ‖x' t i‖ < 2 ∧ ‖v' t i‖ < B := fun t ht ↦ by
      by_contra hnot
      exact not_lt_of_ge (ht₀_least ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hnot⟩) ht.2
    have hclosed'_bounds : ∀ t ∈ Icc 0 t₀, ∀ i : Fin N,
        (1 / 2 : ℝ) ≤ ‖x' t i‖ ∧ ‖x' t i‖ ≤ 2 ∧ ‖v' t i‖ ≤ B := by
      intro t ht i
      rcases ht.2.eq_or_lt with rfl | hlt
      · have ht_pos : 0 < t := ht₀_pos
        have : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot le_rfl
        have hev : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t :=
          eventually_nhdsWithin_iff.mpr
            (Filter.mem_of_superset (Ioi_mem_nhds ht_pos) fun s hs hlt ↦ ⟨hs.le, hlt⟩)
        have hev_all : ∀ᶠ s in 𝓝[<] t,
            (1 / 2 : ℝ) ≤ ‖xExt' s i‖ ∧ ‖xExt' s i‖ ≤ 2 ∧ ‖vExt' s i‖ ≤ B :=
          hev.mono fun s hs ↦ by
            have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩
            dsimp only [xExt', vExt']
            rw [congrFun (IccExtend_of_mem hT.le (fun r : Icc 0 T ↦ x' r.1) hsT) i,
              congrFun (IccExtend_of_mem hT.le (fun r : Icc 0 T ↦ v' r.1) hsT) i]
            have hg := hprev'_good s hs i
            exact ⟨hg.1.le, hg.2.1.le, hg.2.2.le⟩
        have hx_tend : Tendsto (fun s ↦ ‖xExt' s i‖) (𝓝[<] t) (𝓝 ‖xExt' t i‖) :=
          ((continuous_norm.comp ((continuous_apply i).comp hxExt'_cont)).tendsto t).mono_left
            nhdsWithin_le_nhds
        have hv_tend : Tendsto (fun s ↦ ‖vExt' s i‖) (𝓝[<] t) (𝓝 ‖vExt' t i‖) :=
          ((continuous_norm.comp ((continuous_apply i).comp hvExt'_cont)).tendsto t).mono_left
            nhdsWithin_le_nhds
        have hx_eq : xExt' t i = x' t i :=
          congrFun (IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ x' s.1) ht₀_mem.1) i
        have hv_eq : vExt' t i = v' t i :=
          congrFun (IccExtend_of_mem hT.le (fun s : Icc 0 T ↦ v' s.1) ht₀_mem.1) i
        refine ⟨?_, ?_, ?_⟩
        · rw [← hx_eq]; exact ge_of_tendsto hx_tend (hev_all.mono fun _ h ↦ h.1)
        · rw [← hx_eq]; exact le_of_tendsto hx_tend (hev_all.mono fun _ h ↦ h.2.1)
        · rw [← hv_eq]; exact le_of_tendsto hv_tend (hev_all.mono fun _ h ↦ h.2.2)
      · have hg := hprev'_good t ⟨ht.1, hlt⟩ i
        exact ⟨hg.1.le, hg.2.1.le, hg.2.2.le⟩
    have hderiv'_sub_reg : ∀ᵐ t ∂volume.restrict (Icc 0 t₀),
        HasDerivAt x' (v' t) t ∧
          HasDerivAt v' (regSecondOrderVelRHS m γ κ B u t (x' t) (v' t)) t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv'] with t ht ht_mem
      have htT : t ∈ Icc 0 T := Icc_subset_Icc_right ht₀_mem.1.2 ht_mem
      refine ⟨(ht htT).1, ?_⟩
      have hrhs_eq : regSecondOrderVelRHS m γ κ B u t (x' t) (v' t) =
          secondOrderVelRHS m γ κ u t (x' t) (v' t) := by
        funext i
        exact regSecondOrderVelRHS_eq_of_bounds
          (fun j ↦ ⟨(hclosed'_bounds t ht_mem j).1, (hclosed'_bounds t ht_mem j).2.1⟩)
          (fun j ↦ (hclosed'_bounds t ht_mem j).2.2) i
      rw [hrhs_eq]
      exact (ht htT).2
    have htan₀' := tangent_of_bounds_on_subinterval ht₀_mem.1 hinit hx'_ac hv'_ac hx'0 hv'0
      hderiv'_sub_reg hclosed'_bounds
    have hvel₀' := speed_bound_of_tangent_on_subinterval hm hγ hT ht₀_mem.1 hu hv'_ac hv'0
      hderiv'_sub_reg hclosed'_bounds htan₀'
    refine ht₀_mem.2 fun i ↦ ?_
    have hxt₀_norm : ‖x' t₀ i‖ = 1 :=
      ((isTangentConfig_iff (x' t₀) (v' t₀)).mp (htan₀' t₀ (right_mem_Icc.mpr ht₀_mem.1.1)) i).1
    have hcs := intervalIntegral_norm_le_sqrt_mul_sqrt_integral_sq (le_refl 0) ht₀_mem.1.1
      ht₀_mem.1.2 ((isAdmissibleControl_iff T u).mp hu i)
    rw [sub_zero] at hcs
    have hvt₀_le : ‖v' t₀ i‖ ≤ B - 1 := by
      calc ‖v' t₀ i‖
        _ ≤ ‖v₀ i‖ + (|κ| / m) * t₀ + ∫ s in (0 : ℝ)..t₀, ‖u i s‖ :=
            hvel₀' t₀ (right_mem_Icc.mpr ht₀_mem.1.1) i
        _ ≤ ‖v₀ i‖ + (|κ| / m) * T +
              Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) := by
            have h1 : (|κ| / m) * t₀ ≤ (|κ| / m) * T :=
              mul_le_mul_of_nonneg_left ht₀_mem.1.2 (by positivity)
            have h2 : Real.sqrt t₀ * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) ≤
                Real.sqrt T * Real.sqrt (∫ s in (0 : ℝ)..T, ‖u i s‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht₀_mem.1.2) (Real.sqrt_nonneg _)
            linarith
        _ ≤ B - 1 := hB_bound i
    exact ⟨by linarith, by linarith, by linarith⟩
  have hgood'_all : ∀ t ∈ Icc 0 T, ∀ i : Fin N,
      (1 / 2 : ℝ) < ‖x' t i‖ ∧ ‖x' t i‖ < 2 ∧ ‖v' t i‖ < B := by
    intro t ht
    by_contra hnot
    have hmem : t ∈ badSet' := ⟨ht, hnot⟩
    rw [hbad'_empty] at hmem
    exact hmem
  have hderiv'_reg : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x' (v' t) t ∧
        HasDerivAt v' (regSecondOrderVelRHS m γ κ B u t (x' t) (v' t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv'] with t ht ht_mem
    refine ⟨(ht ht_mem).1, ?_⟩
    have hrhs_eq : regSecondOrderVelRHS m γ κ B u t (x' t) (v' t) =
        secondOrderVelRHS m γ κ u t (x' t) (v' t) := by
      funext i
      exact regSecondOrderVelRHS_eq_of_bounds
        (fun j ↦ ⟨(hgood'_all t ht_mem j).1.le, (hgood'_all t ht_mem j).2.1.le⟩)
        (fun j ↦ (hgood'_all t ht_mem j).2.2.le) i
    rw [hrhs_eq]
    exact (ht ht_mem).2
  let z' : ℝ → PhaseState N d := fun t ↦ (x' t, v' t)
  have hz'_cont : ContinuousOn z' (Icc 0 T) := hx'_cont.prodMk hv'_cont
  have hv'_int : IntegrableOn v' (Icc 0 T) := hv'_cont.integrableOn_Icc
  have hrhs'_int :
      IntegrableOn (fun t ↦ regSecondOrderVelRHS m γ κ B u t (x' t) (v' t)) (Icc 0 T) :=
    (ContinuousLinearMap.snd ℝ (CoordFn N d) (CoordFn N d)).integrable_comp
      (hf.integrableOn_comp hz'_cont)
  have hx'_int_eq : ∀ t ∈ Icc 0 T, x' t = x₀ + ∫ s in (0 : ℝ)..t, v' s := fun t ht ↦ by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := x') hT.le hv'_int).mp ⟨hx'_ac, hderiv'_reg.mono fun _ h ↦ h.1⟩ t ht
    rwa [hx'0] at h
  have hv'_int_eq : ∀ t ∈ Icc 0 T,
      v' t = v₀ + ∫ s in (0 : ℝ)..t, regSecondOrderVelRHS m γ κ B u s (x' s) (v' s) :=
    fun t ht ↦ by
      have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := v') hT.le hrhs'_int).mp ⟨hv'_ac, hderiv'_reg.mono fun _ h ↦ h.2⟩ t ht
      rwa [hv'0] at h
  have hz'_sol : ∀ t ∈ Icc 0 T,
      z' t = (x₀, v₀) + ∫ s in (0 : ℝ)..t, regSecondOrderRHS m γ κ B u s (z' s) :=
    fun t ht ↦ by
      have hz'_ii :
          IntervalIntegrable (fun s ↦ regSecondOrderRHS m γ κ B u s (z' s)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hf.integrableOn_comp hz'_cont).mono_set (Icc_subset_Icc_right ht.2))
      have h1 : (∫ s in (0 : ℝ)..t, regSecondOrderRHS m γ κ B u s (z' s)).1 =
          ∫ s in (0 : ℝ)..t, v' s :=
        ((ContinuousLinearMap.fst ℝ (CoordFn N d) (CoordFn N d)).intervalIntegral_comp_comm
          hz'_ii).symm
      have h2 : (∫ s in (0 : ℝ)..t, regSecondOrderRHS m γ κ B u s (z' s)).2 =
          ∫ s in (0 : ℝ)..t, regSecondOrderVelRHS m γ κ B u s (x' s) (v' s) :=
        ((ContinuousLinearMap.snd ℝ (CoordFn N d) (CoordFn N d)).intervalIntegral_comp_comm
          hz'_ii).symm
      exact Prod.ext
        (by change x' t = x₀ + (∫ s in (0 : ℝ)..t, regSecondOrderRHS m γ κ B u s (z' s)).1
            rw [h1]; exact hx'_int_eq t ht)
        (by change v' t = v₀ + (∫ s in (0 : ℝ)..t, regSecondOrderRHS m γ κ B u s (z' s)).2
            rw [h2]; exact hv'_int_eq t ht)
  have hz'_eq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := (x₀, v₀)) hz'_cont hz'_sol
  exact ⟨fun t ht ↦ congrArg Prod.fst (hz'_eq ht), fun t ht ↦ congrArg Prod.snd (hz'_eq ht)⟩

end GlobalWellPosedness

end Papers.arxiv_2208_05281
