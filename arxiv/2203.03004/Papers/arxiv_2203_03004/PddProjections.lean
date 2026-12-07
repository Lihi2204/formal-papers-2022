module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua
   Pan, Yansha Deng, Arumugam Nallanathan, "Low-Complexity Beamforming Design for IRS-Aided NOMA
   Communication System with Imperfect CSI", arXiv:2203.03004 (v2),
   https://arxiv.org/abs/2203.03004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_03004.PddFormulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Projections for Tbar, Wbar, and abar with Errata Repairs

Formalization of Steps 5–6 of Algorithm 1 in `arXiv:2203.03004v2`: the `Tbar` constraint
projection (`|tBar_22|^2 ≤ |tBar_11|^2`) together with real and complex counterexamples to
equation (33) and the repaired radial phase-aligned projection `tBarOpt`; Footnote 1 Euclidean
ball projection `ballProj` and `wBarUpdate`; and the unit-circle projection for `abar` together
with the negative-coordinate counterexample to equations (35)-(36) and the repaired `circleProj`.

## Main declarations

* `Papers.arxiv_2203_03004.tBarLiteralCand1`, `Papers.arxiv_2203_03004.tBarLiteralCand2`,
  `Papers.arxiv_2203_03004.tBarLiteral`,
  `Papers.arxiv_2203_03004.tBar_literal_real_counterexample`,
  `Papers.arxiv_2203_03004.tBar_literal_complex_counterexample`,
  `Papers.arxiv_2203_03004.tBarOpt`, `Papers.arxiv_2203_03004.tBarOpt_feasible`,
  `Papers.arxiv_2203_03004.tBarOpt_isMin`.
* `Papers.arxiv_2203_03004.ballProj`, `Papers.arxiv_2203_03004.ballProj_eq_self`,
  `Papers.arxiv_2203_03004.ballProj_norm_le`, `Papers.arxiv_2203_03004.ballProj_isMin`,
  `Papers.arxiv_2203_03004.wBarUpdate`, `Papers.arxiv_2203_03004.wBarUpdate_feasible`,
  `Papers.arxiv_2203_03004.wBarUpdate_isMin`.
* `Papers.arxiv_2203_03004.aBar1Literal`, `Papers.arxiv_2203_03004.aBar2Literal`,
  `Papers.arxiv_2203_03004.circleProj`, `Papers.arxiv_2203_03004.circleProj_norm_sq`,
  `Papers.arxiv_2203_03004.aBar_literal_neg_counterexample`,
  `Papers.arxiv_2203_03004.aBar_literal_isMin_of_pos`,
  `Papers.arxiv_2203_03004.circleProj_isMin`.

## Source correspondence

* Section III.A (`main.tex:512-540`): equations (33)-(36) and
  Footnote 1.

## Formalization Notes

* **Auxiliary `Tbar` update (eq. (33), `main.tex:513-524`)**: When `|y_11|^2 < |y_22|^2`, the
  first candidate repeats `(y_11 - y_22)/2` in entry `(2,2)` (failing even on real diagonal
  matrices), and real-linear projections fail for complex entries. Repaired via radial
  phase-aligned projection `tBarOpt`.
* **Auxiliary `abar` update (eqs. (35)-(36), `main.tex:537-538`)**: Taking the nonnegative
  square root yields the antipodal point `-z / ‖z‖` whenever `z_1 < 0` (and divides by zero at
  `z_1 = 0`). Repaired via general circle projection `circleProj`.
-/

public section

noncomputable section

open Complex
open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2203_03004

/-! ### 1. Projection onto `|tBar_{22}|^2 ≤ |tBar_{11}|^2`, Errata, and `tBarOpt` -/

/-- First literal candidate matrix for `Tbar` when `|y_11|^2 < |y_22|^2`. -/
def tBarLiteralCand1 (Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fin2Mat ((Y 0 0 - Y 1 1) / 2) (Y 0 1) (Y 1 0) ((Y 0 0 - Y 1 1) / 2)

/-- Definitional unfolding of `tBarLiteralCand1`. -/
theorem tBarLiteralCand1_def (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    tBarLiteralCand1 Y =
      fin2Mat ((Y 0 0 - Y 1 1) / 2) (Y 0 1) (Y 1 0) ((Y 0 0 - Y 1 1) / 2) :=
  (rfl)

/-- Second literal candidate matrix for `Tbar` when `|y_11|^2 < |y_22|^2`. -/
def tBarLiteralCand2 (Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fin2Mat ((Y 0 0 + Y 1 1) / 2) (Y 0 1) (Y 1 0) ((Y 0 0 + Y 1 1) / 2)

/-- Definitional unfolding of `tBarLiteralCand2`. -/
theorem tBarLiteralCand2_def (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    tBarLiteralCand2 Y =
      fin2Mat ((Y 0 0 + Y 1 1) / 2) (Y 0 1) (Y 1 0) ((Y 0 0 + Y 1 1) / 2) :=
  (rfl)

/-- Literal piecewise `Tbar` update rule from the source text. -/
def tBarLiteral (Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if ‖Y 1 1‖ ^ 2 ≤ ‖Y 0 0‖ ^ 2 then Y
  else if frobNormSq2x2 (Y - tBarLiteralCand1 Y) ≤ frobNormSq2x2 (Y - tBarLiteralCand2 Y) then
    tBarLiteralCand1 Y
  else tBarLiteralCand2 Y

/-- Definitional unfolding of `tBarLiteral`. -/
theorem tBarLiteral_def (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    tBarLiteral Y =
      if ‖Y 1 1‖ ^ 2 ≤ ‖Y 0 0‖ ^ 2 then Y
      else if frobNormSq2x2 (Y - tBarLiteralCand1 Y) ≤ frobNormSq2x2 (Y - tBarLiteralCand2 Y) then
        tBarLiteralCand1 Y
      else tBarLiteralCand2 Y :=
  (rfl)

/-- **Case 1 Erratum (`Tbar`, real diagonal counterexample)**: for `Y = diag(-1, 2)`, both
literal candidates have strictly larger squared Frobenius distance to `Y` than `diag(-3/2, 3/2)`.
-/
theorem tBar_literal_real_counterexample :
    let Y : Matrix (Fin 2) (Fin 2) ℂ := fin2Mat (-1) 0 0 2
    let TBest : Matrix (Fin 2) (Fin 2) ℂ := fin2Mat (-3 / 2) 0 0 (3 / 2)
    ‖Y 0 0‖ ^ 2 < ‖Y 1 1‖ ^ 2 ∧
      ‖TBest 1 1‖ ^ 2 ≤ ‖TBest 0 0‖ ^ 2 ∧
      frobNormSq2x2 (Y - TBest) < frobNormSq2x2 (Y - tBarLiteralCand1 Y) ∧
      frobNormSq2x2 (Y - TBest) < frobNormSq2x2 (Y - tBarLiteralCand2 Y) ∧
      frobNormSq2x2 (Y - TBest) < frobNormSq2x2 (Y - tBarLiteral Y) := by
  dsimp only
  set Y : Matrix (Fin 2) (Fin 2) ℂ := fin2Mat (-1) 0 0 2
  set TBest : Matrix (Fin 2) (Fin 2) ℂ := fin2Mat (-3 / 2) 0 0 (3 / 2)
  have hlt : ‖Y 0 0‖ ^ 2 < ‖Y 1 1‖ ^ 2 := by
    simp only [Y, fin2Mat_00, fin2Mat_11, norm_neg, norm_one]; norm_num
  have hfeas : ‖TBest 1 1‖ ^ 2 ≤ ‖TBest 0 0‖ ^ 2 := by
    simp only [TBest, fin2Mat_00, fin2Mat_11]; norm_num
  have hbest : frobNormSq2x2 (Y - TBest) = 1 / 2 := by
    simp only [frobNormSq2x2_def, Fin.sum_univ_two, Matrix.sub_apply, Y, TBest, fin2Mat_00,
      fin2Mat_01, fin2Mat_10, fin2Mat_11, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat,
      Complex.im_ofNat]
    norm_num
  have hc1 : frobNormSq2x2 (Y - tBarLiteralCand1 Y) = 25 / 2 := by
    simp only [frobNormSq2x2_def, Fin.sum_univ_two, Matrix.sub_apply, tBarLiteralCand1_def, Y,
      fin2Mat_00, fin2Mat_01, fin2Mat_10, fin2Mat_11, sub_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hc2 : frobNormSq2x2 (Y - tBarLiteralCand2 Y) = 9 / 2 := by
    simp only [frobNormSq2x2_def, Fin.sum_univ_two, Matrix.sub_apply, tBarLiteralCand2_def, Y,
      fin2Mat_00, fin2Mat_01, fin2Mat_10, fin2Mat_11, add_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hlit : tBarLiteral Y = tBarLiteralCand2 Y := by
    rw [tBarLiteral_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt)),
      ite_eq_right_iff.mpr (fun h ↦ by linarith)]
  rw [hlit]
  exact ⟨hlt, hfeas, by linarith, by linarith, by linarith⟩

/-- **Case 1 Erratum (`Tbar`, complex counterexample)**: for `Y = diag(1, 2i)`, both `(y11 +
y22)/2` and the sign-corrected `diag((y11 - y22)/2, (y22 - y11)/2)` have distance `5/2` while
`diag(3/2, (3/2)i)` achieves distance `1/2`. -/
theorem tBar_literal_complex_counterexample :
    let Y : Matrix (Fin 2) (Fin 2) ℂ := fin2Mat 1 0 0 (2 * Complex.I)
    let TBest : Matrix (Fin 2) (Fin 2) ℂ := fin2Mat (3 / 2) 0 0 (3 / 2 * Complex.I)
    let TMinusFix : Matrix (Fin 2) (Fin 2) ℂ :=
      fin2Mat ((Y 0 0 - Y 1 1) / 2) (Y 0 1) (Y 1 0) ((Y 1 1 - Y 0 0) / 2)
    ‖Y 0 0‖ ^ 2 < ‖Y 1 1‖ ^ 2 ∧
      ‖TBest 1 1‖ ^ 2 ≤ ‖TBest 0 0‖ ^ 2 ∧
      frobNormSq2x2 (Y - TBest) < frobNormSq2x2 (Y - TMinusFix) ∧
      frobNormSq2x2 (Y - TBest) < frobNormSq2x2 (Y - tBarLiteralCand2 Y) := by
  dsimp only
  set Y : Matrix (Fin 2) (Fin 2) ℂ := fin2Mat 1 0 0 (2 * Complex.I)
  set TBest : Matrix (Fin 2) (Fin 2) ℂ := fin2Mat (3 / 2) 0 0 (3 / 2 * Complex.I)
  set TMinusFix : Matrix (Fin 2) (Fin 2) ℂ :=
    fin2Mat ((Y 0 0 - Y 1 1) / 2) (Y 0 1) (Y 1 0) ((Y 1 1 - Y 0 0) / 2)
  have hlt : ‖Y 0 0‖ ^ 2 < ‖Y 1 1‖ ^ 2 := by
    simp only [Y, fin2Mat_00, fin2Mat_11, norm_one, norm_mul, Complex.norm_I, mul_one]; norm_num
  have hfeas : ‖TBest 1 1‖ ^ 2 ≤ ‖TBest 0 0‖ ^ 2 := by
    simp only [TBest, fin2Mat_00, fin2Mat_11, norm_mul, Complex.norm_I, mul_one]; norm_num
  have hbest : frobNormSq2x2 (Y - TBest) = 1 / 2 := by
    simp only [frobNormSq2x2_def, Fin.sum_univ_two, Matrix.sub_apply, Y, TBest, fin2Mat_00,
      fin2Mat_01, fin2Mat_10, fin2Mat_11, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hminus : frobNormSq2x2 (Y - TMinusFix) = 5 / 2 := by
    simp only [frobNormSq2x2_def, Fin.sum_univ_two, Matrix.sub_apply, TMinusFix, Y, fin2Mat_00,
      fin2Mat_01, fin2Mat_10, fin2Mat_11, sub_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  have hplus : frobNormSq2x2 (Y - tBarLiteralCand2 Y) = 5 / 2 := by
    simp only [frobNormSq2x2_def, Fin.sum_univ_two, Matrix.sub_apply, tBarLiteralCand2_def, Y,
      fin2Mat_00, fin2Mat_01, fin2Mat_10, fin2Mat_11, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
  exact ⟨hlt, hfeas, by linarith, by linarith⟩

/-- Repaired radial phase-aligned projection onto
`{TBar | ‖TBar 1 1‖ ^ 2 ≤ ‖TBar 0 0‖ ^ 2}`. -/
def tBarOpt (Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if ‖Y 1 1‖ ^ 2 ≤ ‖Y 0 0‖ ^ 2 then Y
  else
    let r : ℝ := (‖Y 0 0‖ + ‖Y 1 1‖) / 2
    let u00 : ℂ := if Y 0 0 = 0 then (r : ℂ) else ((r / ‖Y 0 0‖ : ℝ) : ℂ) * Y 0 0
    let u11 : ℂ := ((r / ‖Y 1 1‖ : ℝ) : ℂ) * Y 1 1
    fin2Mat u00 (Y 0 1) (Y 1 0) u11

/-- Definitional unfolding of `tBarOpt`. -/
theorem tBarOpt_def (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    tBarOpt Y =
      if ‖Y 1 1‖ ^ 2 ≤ ‖Y 0 0‖ ^ 2 then Y
      else
        let r : ℝ := (‖Y 0 0‖ + ‖Y 1 1‖) / 2
        let u00 : ℂ := if Y 0 0 = 0 then (r : ℂ) else ((r / ‖Y 0 0‖ : ℝ) : ℂ) * Y 0 0
        let u11 : ℂ := ((r / ‖Y 1 1‖ : ℝ) : ℂ) * Y 1 1
        fin2Mat u00 (Y 0 1) (Y 1 0) u11 :=
  (rfl)

/-- `tBarOpt Y` always satisfies the effective-channel ordering constraint. -/
theorem tBarOpt_feasible (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖tBarOpt Y 1 1‖ ^ 2 ≤ ‖tBarOpt Y 0 0‖ ^ 2 := by
  rw [tBarOpt_def]
  split_ifs with h h0
  · exact h
  · have hy11 : 0 < ‖Y 1 1‖ := norm_pos_iff.mpr fun hz ↦ by
      have hlt : ‖Y 0 0‖ ^ 2 < ‖Y 1 1‖ ^ 2 := not_le.mp h
      simp [hz] at hlt; linarith [sq_nonneg ‖Y 0 0‖]
    set r : ℝ := (‖Y 0 0‖ + ‖Y 1 1‖) / 2
    have hr : 0 ≤ r := by dsimp only [r]; positivity
    have hu00 : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr]
    have hu11 : ‖((r / ‖Y 1 1‖ : ℝ) : ℂ) * Y 1 1‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr hy11.le),
        div_mul_cancel₀ _ hy11.ne']
    simp only [fin2Mat_00, fin2Mat_11, hu00, hu11, le_refl]
  · have hy00 : 0 < ‖Y 0 0‖ := norm_pos_iff.mpr h0
    have hy11 : 0 < ‖Y 1 1‖ := norm_pos_iff.mpr fun hz ↦ by
      have hlt : ‖Y 0 0‖ ^ 2 < ‖Y 1 1‖ ^ 2 := not_le.mp h
      simp [hz] at hlt; linarith [sq_nonneg ‖Y 0 0‖]
    set r : ℝ := (‖Y 0 0‖ + ‖Y 1 1‖) / 2
    have hr : 0 ≤ r := by dsimp only [r]; positivity
    have hu00 : ‖((r / ‖Y 0 0‖ : ℝ) : ℂ) * Y 0 0‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr hy00.le),
        div_mul_cancel₀ _ hy00.ne']
    have hu11 : ‖((r / ‖Y 1 1‖ : ℝ) : ℂ) * Y 1 1‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr hy11.le),
        div_mul_cancel₀ _ hy11.ne']
    simp only [fin2Mat_00, fin2Mat_11, hu00, hu11, le_refl]

private lemma norm_sub_radial_sq (y : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖y - (if y = 0 then (r : ℂ) else ((r / ‖y‖ : ℝ) : ℂ) * y)‖ ^ 2 = (‖y‖ - r) ^ 2 := by
  by_cases h0 : y = 0
  · simp [h0, Complex.norm_real, Real.norm_of_nonneg hr]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h0)]
    have hy : 0 < ‖y‖ := norm_pos_iff.mpr h0
    have hfac : y - ((r / ‖y‖ : ℝ) : ℂ) * y = ((1 - r / ‖y‖ : ℝ) : ℂ) * y := by
      push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hy.ne']

/-- `tBarOpt Y` globally minimizes `‖Y - TBar‖_F^2` over `‖TBar 1 1‖ ^ 2 ≤ ‖TBar 0 0‖ ^ 2`.
-/
theorem tBarOpt_isMin (Y TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (hfeas : ‖TBar 1 1‖ ^ 2 ≤ ‖TBar 0 0‖ ^ 2) :
    frobNormSq2x2 (Y - tBarOpt Y) ≤ frobNormSq2x2 (Y - TBar) := by
  by_cases hle : ‖Y 1 1‖ ^ 2 ≤ ‖Y 0 0‖ ^ 2
  · have heq : tBarOpt Y = Y := by rw [tBarOpt_def]; split_ifs; rfl
    rw [heq, sub_self, frobNormSq2x2_def, frobNormSq2x2_def]
    simp only [Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hlt_sq : ‖Y 0 0‖ ^ 2 < ‖Y 1 1‖ ^ 2 := not_le.mp hle
    have hlt_norm : ‖Y 0 0‖ < ‖Y 1 1‖ := by
      nlinarith [norm_nonneg (Y 0 0), norm_nonneg (Y 1 1)]
    have hfeas_norm : ‖TBar 1 1‖ ≤ ‖TBar 0 0‖ := by
      nlinarith [norm_nonneg (TBar 0 0), norm_nonneg (TBar 1 1)]
    have hy11 : Y 1 1 ≠ 0 := fun hz ↦ by simp [hz] at hlt_sq; linarith [sq_nonneg ‖Y 0 0‖]
    set r : ℝ := (‖Y 0 0‖ + ‖Y 1 1‖) / 2
    have hr : 0 ≤ r := by dsimp only [r]; positivity
    have hopt_val : frobNormSq2x2 (Y - tBarOpt Y) = (‖Y 1 1‖ - ‖Y 0 0‖) ^ 2 / 2 := by
      have ht : tBarOpt Y = fin2Mat
          (if Y 0 0 = 0 then (r : ℂ) else ((r / ‖Y 0 0‖ : ℝ) : ℂ) * Y 0 0)
          (Y 0 1) (Y 1 0) (((r / ‖Y 1 1‖ : ℝ) : ℂ) * Y 1 1) := by
        rw [tBarOpt_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hle)]
      rw [ht]
      simp only [frobNormSq2x2_def, Fin.sum_univ_two, Matrix.sub_apply, fin2Mat_00, fin2Mat_01,
        fin2Mat_10, fin2Mat_11, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, zero_add]
      have hd00 := norm_sub_radial_sq (Y 0 0) hr
      have hd11 := norm_sub_radial_sq (Y 1 1) hr
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hy11)] at hd11
      rw [hd00, hd11]
      dsimp only [r]; ring
    have hlow00 : (‖Y 0 0‖ - ‖TBar 0 0‖) ^ 2 ≤ ‖Y 0 0 - TBar 0 0‖ ^ 2 := by
      rw [← sq_abs (‖Y 0 0‖ - ‖TBar 0 0‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
    have hlow11 : (‖Y 1 1‖ - ‖TBar 1 1‖) ^ 2 ≤ ‖Y 1 1 - TBar 1 1‖ ^ 2 := by
      rw [← sq_abs (‖Y 1 1‖ - ‖TBar 1 1‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
    have h1 : 0 ≤ (‖TBar 0 0‖ - ‖TBar 1 1‖) * (‖Y 1 1‖ - ‖Y 0 0‖) :=
      mul_nonneg (sub_nonneg.mpr hfeas_norm) (sub_nonneg.mpr hlt_norm.le)
    have hpoly : 2 * ((‖Y 0 0‖ - ‖TBar 0 0‖) ^ 2 + (‖Y 1 1‖ - ‖TBar 1 1‖) ^ 2) -
        (‖Y 1 1‖ - ‖Y 0 0‖) ^ 2 =
        (‖TBar 0 0‖ + ‖TBar 1 1‖ - ‖Y 0 0‖ - ‖Y 1 1‖) ^ 2 + (‖TBar 0 0‖ - ‖TBar 1 1‖) ^ 2 +
          2 * ((‖TBar 0 0‖ - ‖TBar 1 1‖) * (‖Y 1 1‖ - ‖Y 0 0‖)) := by ring
    have hge_half : (‖Y 1 1‖ - ‖Y 0 0‖) ^ 2 / 2 ≤
        (‖Y 0 0‖ - ‖TBar 0 0‖) ^ 2 + (‖Y 1 1‖ - ‖TBar 1 1‖) ^ 2 := by
      linarith [sq_nonneg (‖TBar 0 0‖ + ‖TBar 1 1‖ - ‖Y 0 0‖ - ‖Y 1 1‖),
        sq_nonneg (‖TBar 0 0‖ - ‖TBar 1 1‖)]
    rw [hopt_val, frobNormSq2x2_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hnn01 : 0 ≤ ‖(Y - TBar) 0 1‖ ^ 2 := sq_nonneg _
    have hnn10 : 0 ≤ ‖(Y - TBar) 1 0‖ ^ 2 := sq_nonneg _
    simp only [Matrix.sub_apply] at hnn01 hnn10 ⊢
    linarith

/-! ### 2. Closed-Ball Projection and `Wbar` Update -/

/-- Euclidean projection onto the origin-centered closed ball `{P | ‖P‖ ≤ R}` using the
zero-safe denominator `‖T‖ + max 0 (R - ‖T‖)`. -/
def ballProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) (x : E) : E :=
  (R / (‖x‖ + max 0 (R - ‖x‖))) • x

/-- Definitional unfolding of `ballProj`. -/
theorem ballProj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (x : E) :
    ballProj R x = (R / (‖x‖ + max 0 (R - ‖x‖))) • x :=
  (rfl)

/-- For `0 < R`, `ballProj R x` equals `x` whenever `‖x‖ ≤ R`. -/
theorem ballProj_eq_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    ballProj R x = x := by
  rw [ballProj_def, max_eq_right (sub_nonneg.mpr hx)]
  have hden : ‖x‖ + (R - ‖x‖) = R := by ring
  rw [hden, div_self hR.ne', one_smul]

/-- For `0 < R`, `ballProj R x` lies in the closed ball of radius `R`. -/
theorem ballProj_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x : E) :
    ‖ballProj R x‖ ≤ R := by
  by_cases hx : ‖x‖ ≤ R
  · rw [ballProj_eq_self hR hx]; exact hx
  · have hlt : R < ‖x‖ := not_le.mp hx
    have hxpos : 0 < ‖x‖ := lt_trans hR hlt
    rw [ballProj_def, max_eq_left (sub_nonpos.mpr hlt.le), add_zero, norm_smul,
      Real.norm_of_nonneg (div_nonneg hR.le hxpos.le), div_mul_cancel₀ _ hxpos.ne']

/-- For `0 < R`, `ballProj R x` minimizes Euclidean distance to `x` over `{p | ‖p‖ ≤ R}`. -/
theorem ballProj_isMin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (x p : E) (hp : ‖p‖ ≤ R) :
    ‖x - ballProj R x‖ ≤ ‖x - p‖ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [ballProj_eq_self hR hx, sub_self, norm_zero]; exact norm_nonneg _
  · have hlt : R < ‖x‖ := not_le.mp hx
    have hxpos : 0 < ‖x‖ := lt_trans hR hlt
    have hproj : ballProj R x = (R / ‖x‖) • x := by
      rw [ballProj_def, max_eq_left (sub_nonpos.mpr hlt.le), add_zero]
    rw [hproj]
    set xOpt : E := (R / ‖x‖) • x
    have hsub : x - xOpt = ((‖x‖ - R) / ‖x‖) • x := by
      dsimp only [xOpt]
      rw [show x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x from by rw [sub_smul, one_smul]]
      congr 1; field_simp [hxpos.ne']
    have hsq : ‖x - p‖ ^ 2 - ‖x - xOpt‖ ^ 2 =
        ‖xOpt - p‖ ^ 2 + 2 * inner ℝ (x - xOpt) (xOpt - p) := by
      have heq : x - p = (x - xOpt) + (xOpt - p) := by abel
      rw [heq, norm_add_sq_real]; ring
    have hinner : 0 ≤ inner ℝ (x - xOpt) (xOpt - p) := by
      rw [hsub, real_inner_smul_left, inner_sub_right]
      have hxp : inner ℝ x p ≤ R * ‖x‖ :=
        le_trans (real_inner_le_norm x p) (by nlinarith [norm_nonneg x])
      have hxxOpt : inner ℝ x xOpt = R * ‖x‖ := by
        dsimp only [xOpt]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hxpos.ne']
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hlt.le) hxpos.le) (by linarith)
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖xOpt - p‖]) (norm_nonneg _)

/-- Closed-form `Wbar` update via Frobenius ball projection of `(y1, y2)` onto radius `√P`. -/
def wBarUpdate {N : ℕ} (P : ℝ) (y1 y2 : Fin N → ℂ) : (Fin N → ℂ) × (Fin N → ℂ) :=
  let r : ℝ := Real.sqrt P
  let nrm : ℝ := Real.sqrt (vecNormSq y1 + vecNormSq y2)
  let scale : ℝ := r / (nrm + max 0 (r - nrm))
  (scale • y1, scale • y2)

/-- Definitional unfolding of `wBarUpdate`. -/
theorem wBarUpdate_def {N : ℕ} (P : ℝ) (y1 y2 : Fin N → ℂ) :
    wBarUpdate P y1 y2 =
      let r : ℝ := Real.sqrt P
      let nrm : ℝ := Real.sqrt (vecNormSq y1 + vecNormSq y2)
      let scale : ℝ := r / (nrm + max 0 (r - nrm))
      (scale • y1, scale • y2) :=
  (rfl)

private lemma pair_lp_norm_sq {N : ℕ} (u1 u2 : Fin N → ℂ) :
    ‖WithLp.toLp 2 (Sum.elim u1 u2)‖ ^ 2 = vecNormSq u1 + vecNormSq u2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, vecNormSq_def]

/-- For `0 < P`, `wBarUpdate P y1 y2` satisfies `vecNormSq u1 + vecNormSq u2 ≤ P`. -/
theorem wBarUpdate_feasible {N : ℕ} {P : ℝ} (hP : 0 < P) (y1 y2 : Fin N → ℂ) :
    vecNormSq (wBarUpdate P y1 y2).1 + vecNormSq (wBarUpdate P y1 y2).2 ≤ P := by
  set r : ℝ := Real.sqrt P
  have hr : 0 < r := Real.sqrt_pos.mpr hP
  set yLp : EuclideanSpace ℂ (Fin N ⊕ Fin N) := WithLp.toLp 2 (Sum.elim y1 y2)
  have hnrm : ‖yLp‖ = Real.sqrt (vecNormSq y1 + vecNormSq y2) := by
    rw [← Real.sqrt_sq (norm_nonneg yLp), pair_lp_norm_sq]
  have hproj : ballProj r yLp =
      WithLp.toLp 2 (Sum.elim (wBarUpdate P y1 y2).1 (wBarUpdate P y1 y2).2) := by
    ext i
    rcases i with i | i <;>
      simp [ballProj_def, wBarUpdate_def, r, yLp, hnrm, Complex.real_smul]
  have hnorm := ballProj_norm_le hr yLp
  rw [hproj] at hnorm
  have hsq : ‖WithLp.toLp 2 (Sum.elim (wBarUpdate P y1 y2).1 (wBarUpdate P y1 y2).2)‖ ^ 2 ≤
      r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [pair_lp_norm_sq, Real.sq_sqrt hP.le] at hsq
  exact hsq

/-- For `0 < P`, `wBarUpdate P y1 y2` minimizes `‖y1 - u1‖^2 + ‖y2 - u2‖^2` over all feasible
`(u1, u2)` with `vecNormSq u1 + vecNormSq u2 ≤ P`. -/
theorem wBarUpdate_isMin {N : ℕ} {P : ℝ} (hP : 0 < P) (y1 y2 u1 u2 : Fin N → ℂ)
    (hfeas : vecNormSq u1 + vecNormSq u2 ≤ P) :
    vecNormSq (y1 - (wBarUpdate P y1 y2).1) + vecNormSq (y2 - (wBarUpdate P y1 y2).2) ≤
      vecNormSq (y1 - u1) + vecNormSq (y2 - u2) := by
  set r : ℝ := Real.sqrt P
  have hr : 0 < r := Real.sqrt_pos.mpr hP
  set yLp : EuclideanSpace ℂ (Fin N ⊕ Fin N) := WithLp.toLp 2 (Sum.elim y1 y2)
  set uLp : EuclideanSpace ℂ (Fin N ⊕ Fin N) := WithLp.toLp 2 (Sum.elim u1 u2)
  have hnrm : ‖yLp‖ = Real.sqrt (vecNormSq y1 + vecNormSq y2) := by
    rw [← Real.sqrt_sq (norm_nonneg yLp), pair_lp_norm_sq]
  have hproj : ballProj r yLp =
      WithLp.toLp 2 (Sum.elim (wBarUpdate P y1 y2).1 (wBarUpdate P y1 y2).2) := by
    ext i
    rcases i with i | i <;>
      simp [ballProj_def, wBarUpdate_def, r, yLp, hnrm, Complex.real_smul]
  have hu : ‖uLp‖ ≤ r := by
    rw [← Real.sqrt_sq (norm_nonneg uLp), pair_lp_norm_sq]
    exact Real.sqrt_le_sqrt hfeas
  have hsq : ‖yLp - ballProj r yLp‖ ^ 2 ≤ ‖yLp - uLp‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ballProj_isMin hr yLp uLp hu) 2
  have hdiff1 : yLp - ballProj r yLp =
      WithLp.toLp 2 (Sum.elim (y1 - (wBarUpdate P y1 y2).1) (y2 - (wBarUpdate P y1 y2).2)) := by
    rw [hproj]; ext i; rcases i with i | i <;> simp [yLp]
  have hdiff2 : yLp - uLp = WithLp.toLp 2 (Sum.elim (y1 - u1) (y2 - u2)) := by
    ext i; rcases i with i | i <;> simp [yLp, uLp]
  rw [hdiff1, hdiff2, pair_lp_norm_sq, pair_lp_norm_sq] at hsq
  exact hsq

/-! ### 3. Unit-Circle Projection for `abar`, Erratum Counterexample, and `circleProj` -/

/-- Literal formula for `αBar_1` from the source text. -/
def aBar1Literal (z1 z2 : ℝ) : ℝ :=
  Real.sqrt (1 / (1 + (z2 / z1) ^ 2))

/-- Definitional unfolding of `aBar1Literal`. -/
theorem aBar1Literal_def (z1 z2 : ℝ) :
    aBar1Literal z1 z2 = Real.sqrt (1 / (1 + (z2 / z1) ^ 2)) :=
  (rfl)

/-- Literal formula for `αBar_2` from the source text. -/
def aBar2Literal (z1 z2 : ℝ) : ℝ :=
  (z2 / z1) * aBar1Literal z1 z2

/-- Definitional unfolding of `aBar2Literal`. -/
theorem aBar2Literal_def (z1 z2 : ℝ) :
    aBar2Literal z1 z2 = (z2 / z1) * aBar1Literal z1 z2 :=
  (rfl)

/-- Repaired Euclidean projection onto the unit circle `αBar1 ^ 2 + αBar2 ^ 2 = 1`. -/
def circleProj (z1 z2 : ℝ) : ℝ × ℝ :=
  if z1 = 0 ∧ z2 = 0 then (1, 0)
  else
    let r := Real.sqrt (z1 ^ 2 + z2 ^ 2)
    (z1 / r, z2 / r)

/-- Definitional unfolding of `circleProj`. -/
theorem circleProj_def (z1 z2 : ℝ) :
    circleProj z1 z2 =
      if z1 = 0 ∧ z2 = 0 then (1, 0)
      else
        let r := Real.sqrt (z1 ^ 2 + z2 ^ 2)
        (z1 / r, z2 / r) :=
  (rfl)

/-- Every point returned by `circleProj` lies on the unit circle. -/
theorem circleProj_norm_sq (z1 z2 : ℝ) :
    (circleProj z1 z2).1 ^ 2 + (circleProj z1 z2).2 ^ 2 = 1 := by
  rw [circleProj_def]
  split_ifs with h
  · norm_num
  · have hpos : 0 < z1 ^ 2 + z2 ^ 2 := by
      rcases not_and_or.mp h with hz1 | hz2
      · linarith [sq_pos_iff.mpr hz1, sq_nonneg z2]
      · linarith [sq_pos_iff.mpr hz2, sq_nonneg z1]
    set r := Real.sqrt (z1 ^ 2 + z2 ^ 2)
    have hr : r ^ 2 = z1 ^ 2 + z2 ^ 2 := Real.sq_sqrt hpos.le
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    dsimp only; field_simp [hr_ne]; linarith

private lemma aBarLiteral_eq_signed {z1 z2 : ℝ} (hz1 : z1 ≠ 0) :
    let r := Real.sqrt (z1 ^ 2 + z2 ^ 2)
    aBar1Literal z1 z2 = |z1| / r ∧ aBar2Literal z1 z2 = (z2 / z1) * (|z1| / r) := by
  have hfrac : 1 / (1 + (z2 / z1) ^ 2) = z1 ^ 2 / (z1 ^ 2 + z2 ^ 2) := by field_simp [hz1]
  have h1 : aBar1Literal z1 z2 = |z1| / Real.sqrt (z1 ^ 2 + z2 ^ 2) := by
    rw [aBar1Literal_def, hfrac, Real.sqrt_div (sq_nonneg z1), Real.sqrt_sq_eq_abs]
  exact ⟨h1, by rw [aBar2Literal_def, h1]⟩

private lemma circle_dist_diff {z1 z2 b1 b2 : ℝ} (hpos : 0 < z1 ^ 2 + z2 ^ 2)
    (hb : b1 ^ 2 + b2 ^ 2 = 1) :
    let r := Real.sqrt (z1 ^ 2 + z2 ^ 2)
    ((z1 - b1) ^ 2 + (z2 - b2) ^ 2) - ((z1 - z1 / r) ^ 2 + (z2 - z2 / r) ^ 2) =
      r * ((b1 - z1 / r) ^ 2 + (b2 - z2 / r) ^ 2) := by
  intro r
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = z1 ^ 2 + z2 ^ 2 := Real.sq_sqrt hpos.le
  have h1 : (b1 - z1 / r) ^ 2 + (b2 - z2 / r) ^ 2 =
      2 - 2 * (z1 * b1 + z2 * b2) / r := by
    field_simp [hr.ne']; nlinarith [hb, hr2]
  have h2 : ((z1 - b1) ^ 2 + (z2 - b2) ^ 2) - ((z1 - z1 / r) ^ 2 + (z2 - z2 / r) ^ 2) =
      r * (2 - 2 * (z1 * b1 + z2 * b2) / r) := by
    field_simp [hr.ne']; nlinarith [hb, hr2]
  rw [h2, ← h1]

/-- **Case 1 Erratum (`abar`, negative-`z1` counterexample)**: whenever `z1 < 0`, the literal
formula produces the antipodal point `-z / ‖z‖` instead of `z / ‖z‖`, yielding strictly larger
squared distance to `(z1, z2)`. -/
theorem aBar_literal_neg_counterexample {z1 z2 : ℝ} (hz1 : z1 < 0) :
    let r := Real.sqrt (z1 ^ 2 + z2 ^ 2)
    aBar1Literal z1 z2 = -z1 / r ∧
      aBar2Literal z1 z2 = -z2 / r ∧
      (z1 - z1 / r) ^ 2 + (z2 - z2 / r) ^ 2 <
        (z1 - aBar1Literal z1 z2) ^ 2 + (z2 - aBar2Literal z1 z2) ^ 2 := by
  intro r
  obtain ⟨h1, h2⟩ := aBarLiteral_eq_signed hz1.ne
  have hpos : 0 < z1 ^ 2 + z2 ^ 2 := by linarith [sq_pos_iff.mpr hz1.ne, sq_nonneg z2]
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  rw [abs_of_neg hz1] at h1 h2
  have h2' : aBar2Literal z1 z2 = -z2 / r := by
    rw [h2]; dsimp only [r]; field_simp [hz1.ne, hr.ne']
  refine ⟨h1, h2', ?_⟩
  rw [h1, h2']
  have hdiff : ((z1 - -z1 / r) ^ 2 + (z2 - -z2 / r) ^ 2) -
      ((z1 - z1 / r) ^ 2 + (z2 - z2 / r) ^ 2) = 4 * (z1 ^ 2 + z2 ^ 2) / r := by
    field_simp [hr.ne']; ring
  have hgt : 0 < 4 * (z1 ^ 2 + z2 ^ 2) / r := div_pos (mul_pos (by norm_num) hpos) hr
  dsimp only [r] at hdiff hgt; linarith

/-- When `0 < z1`, the literal `abar` update agrees with `z / ‖z‖` and uniquely minimizes the
squared distance `(z1 - b1)^2 + (z2 - b2)^2` over the unit circle. -/
theorem aBar_literal_isMin_of_pos {z1 z2 : ℝ} (hz1 : 0 < z1) (b1 b2 : ℝ)
    (hb : b1 ^ 2 + b2 ^ 2 = 1) :
    let r := Real.sqrt (z1 ^ 2 + z2 ^ 2)
    aBar1Literal z1 z2 = z1 / r ∧
      aBar2Literal z1 z2 = z2 / r ∧
      (z1 - aBar1Literal z1 z2) ^ 2 + (z2 - aBar2Literal z1 z2) ^ 2 ≤
        (z1 - b1) ^ 2 + (z2 - b2) ^ 2 ∧
      ((z1 - aBar1Literal z1 z2) ^ 2 + (z2 - aBar2Literal z1 z2) ^ 2 =
        (z1 - b1) ^ 2 + (z2 - b2) ^ 2 → b1 = aBar1Literal z1 z2 ∧ b2 = aBar2Literal z1 z2) := by
  intro r
  obtain ⟨h1, h2⟩ := aBarLiteral_eq_signed hz1.ne'
  have hpos : 0 < z1 ^ 2 + z2 ^ 2 := by linarith [sq_pos_iff.mpr hz1.ne', sq_nonneg z2]
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  rw [abs_of_pos hz1] at h1 h2
  have h2' : aBar2Literal z1 z2 = z2 / r := by
    rw [h2]; dsimp only [r]; field_simp [hz1.ne', hr.ne']
  have hdiff := circle_dist_diff hpos hb
  refine ⟨h1, h2', ?_, ?_⟩
  · rw [h1, h2']
    have hnn : 0 ≤ r * ((b1 - z1 / r) ^ 2 + (b2 - z2 / r) ^ 2) := by positivity
    dsimp only [r] at hdiff hnn ⊢; linarith
  · intro heq
    rw [h1, h2'] at heq ⊢
    dsimp only [r] at hdiff heq hr ⊢
    have hzero : Real.sqrt (z1 ^ 2 + z2 ^ 2) *
        ((b1 - z1 / Real.sqrt (z1 ^ 2 + z2 ^ 2)) ^ 2 +
          (b2 - z2 / Real.sqrt (z1 ^ 2 + z2 ^ 2)) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hrz | hsum
    · exact absurd hrz hr.ne'
    · have hnn1 : 0 ≤ (b1 - z1 / Real.sqrt (z1 ^ 2 + z2 ^ 2)) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ (b2 - z2 / Real.sqrt (z1 ^ 2 + z2 ^ 2)) ^ 2 := sq_nonneg _
      have hb1 : (b1 - z1 / Real.sqrt (z1 ^ 2 + z2 ^ 2)) ^ 2 = 0 := by linarith
      have hb2 : (b2 - z2 / Real.sqrt (z1 ^ 2 + z2 ^ 2)) ^ 2 = 0 := by linarith
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hb1), sub_eq_zero.mp (sq_eq_zero_iff.mp hb2)⟩

/-- General optimality of `circleProj z1 z2` for all `(z1, z2) ∈ ℝ^2` over the unit circle. -/
theorem circleProj_isMin (z1 z2 b1 b2 : ℝ) (hb : b1 ^ 2 + b2 ^ 2 = 1) :
    (z1 - (circleProj z1 z2).1) ^ 2 + (z2 - (circleProj z1 z2).2) ^ 2 ≤
      (z1 - b1) ^ 2 + (z2 - b2) ^ 2 := by
  rw [circleProj_def]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp only [zero_sub, neg_sq, one_pow, zero_pow two_ne_zero, add_zero]; linarith
  · have hpos : 0 < z1 ^ 2 + z2 ^ 2 := by
      rcases not_and_or.mp h with hz1 | hz2
      · linarith [sq_pos_iff.mpr hz1, sq_nonneg z2]
      · linarith [sq_pos_iff.mpr hz2, sq_nonneg z1]
    have hr : 0 ≤ Real.sqrt (z1 ^ 2 + z2 ^ 2) := Real.sqrt_nonneg _
    have hdiff := circle_dist_diff hpos hb
    have hnn : 0 ≤ Real.sqrt (z1 ^ 2 + z2 ^ 2) *
        ((b1 - z1 / Real.sqrt (z1 ^ 2 + z2 ^ 2)) ^ 2 +
          (b2 - z2 / Real.sqrt (z1 ^ 2 + z2 ^ 2)) ^ 2) := by positivity
    dsimp only at hdiff hnn ⊢; linarith

end Papers.arxiv_2203_03004
