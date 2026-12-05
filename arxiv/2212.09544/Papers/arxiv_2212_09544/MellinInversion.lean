module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MellinInversion
public import Papers.arxiv_2212_09544.BetaTwoAndMellin
public import Papers.arxiv_2212_09544.DSDPrior

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Mellin Inversion and Bromwich Representations for `₂ℱ₀` and DSD Priors

Formalizes the vertical-line integrability (`Complex.VerticalIntegrable`) and Bromwich inverse
Mellin transform (`mellinInv`) representations used in the proofs of Proposition 3.1
(`3_Balanced_priors.tex` lines 96–102, `\eqref{eq:mellin_inv}`) and Theorem 3.1
(`3_Balanced_priors.tex` lines 158–165, `\eqref{eq:mellin_inv}`), together with the
Mellin–Barnes representation of Kummer's confluent hypergeometric function `U` (DLMF 13.4.17) and
Mellin-transform uniqueness for the DSD prior multiplicative convolution equation
(`\eqref{eq:inteqth}`), of Gardini, Greco, and Trivisano (`arXiv:2212.09544v1`) under standard
Lean axioms.

## Main results

* `verticalIntegrable_mellin_twoF0PDFReal`, `mellinInv_mellin_twoF0PDFReal`,
  `mellinInv_twoF0PDFReal`, `mellinInv_kummerU_barnes`: vertical strip integrability and
  Bromwich inversion for the `₂ℱ₀(α, β / b, p, q)` mixture density and Kummer's `U`.
* `verticalIntegrable_mellin_dsdPDFReal`, `mellinInv_mellin_dsdPDFReal`,
  `mellinInv_dsdPDFReal`: vertical strip integrability and Bromwich inversion for the DSD prior
  density `f_{σ²}^{DSD}`.
* `dsdPDFReal_unique_solution_of_mellin`, `dsdPDFReal_unique_solution_of_mellinMulConv`:
  pointwise uniqueness at continuity points for any Mellin-transformable solution of the DSD
  prior integral equation.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2212_09544

/-! ### 1. Vertical strip integrability of Gamma products and ratios -/

private lemma vertical_shift_add_sub_one (c σ t : ℝ) :
    (c : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 =
      ((c + σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
  push_cast
  ring

private lemma vertical_shift_sub_add_one (q σ t : ℝ) :
    (q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1 =
      ((q - σ + 1 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

private lemma differentiableAt_vertical_gamma_add {c σ : ℝ} (hc : 0 < c + σ - 1) (t : ℝ) :
    DifferentiableAt ℂ Complex.Gamma
      ((c : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) := by
  refine Complex.differentiableAt_Gamma _ fun m hm ↦ ?_
  have hre := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
    Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma differentiableAt_vertical_gamma_sub {q σ : ℝ} (hq : 0 < q - σ + 1) (t : ℝ) :
    DifferentiableAt ℂ Complex.Gamma
      ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1) := by
  refine Complex.differentiableAt_Gamma _ fun m hm ↦ ?_
  have hre := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
    Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma continuous_vertical_line (σ : ℝ) :
    Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
  continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)

private lemma continuous_vertical_gamma_add {c σ : ℝ} (hc : 0 < c + σ - 1) :
    Continuous (fun t : ℝ ↦
      Complex.Gamma ((c : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) := by
  have harg : Continuous (fun t : ℝ ↦
      (c : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) :=
    (continuous_const.add (continuous_vertical_line σ)).sub continuous_const
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  exact ContinuousAt.comp (g := Complex.Gamma)
    (differentiableAt_vertical_gamma_add hc t).continuousAt (harg.continuousAt (x := t))

private lemma continuous_vertical_gamma_sub {q σ : ℝ} (hq : 0 < q - σ + 1) :
    Continuous (fun t : ℝ ↦
      Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1)) := by
  have harg : Continuous (fun t : ℝ ↦
      (q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1) :=
    (continuous_const.sub (continuous_vertical_line σ)).add continuous_const
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  exact ContinuousAt.comp (g := Complex.Gamma)
    (differentiableAt_vertical_gamma_sub hq t).continuousAt (harg.continuousAt (x := t))

private lemma continuous_twoF0_gamma_vertical
    {α β b p q σ : ℝ} (hβ : 0 < β) (hb : 0 < b)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) :
    Continuous (fun t : ℝ ↦
      ((b / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
        Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
        Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
        Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1) /
        (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ))) := by
  have hα_pos : 0 < α + σ - 1 := by linarith [le_max_right (1 - p) (1 - α)]
  have hp_pos : 0 < p + σ - 1 := by linarith [le_max_left (1 - p) (1 - α)]
  have hq_pos : 0 < q - σ + 1 := by linarith
  have hbase_ne : ((b / β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hline := continuous_vertical_line σ
  have hcpow : Continuous (fun t : ℝ ↦
      ((b / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    exact ((hline.sub continuous_const).continuousAt (x := t)).const_cpow (Or.inl hbase_ne)
  exact (((hcpow.mul (continuous_vertical_gamma_add hα_pos)).mul
    (continuous_vertical_gamma_add hp_pos)).mul
    (continuous_vertical_gamma_sub hq_pos)).div_const _

private lemma verticalIntegrable_gamma_twoF0_kernel
    {α β b p q σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) :
    Complex.VerticalIntegrable (fun z : ℂ ↦
      ((b / β : ℝ) : ℂ) ^ (z - 1) * Complex.Gamma ((α : ℂ) + z - 1) *
        Complex.Gamma ((p : ℂ) + z - 1) * Complex.Gamma ((q : ℂ) - z + 1) /
        (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ))) σ := by
  rw [Complex.VerticalIntegrable]
  have hα_pos : 0 < α + σ - 1 := by linarith [le_max_right (1 - p) (1 - α)]
  have hp_pos : 0 < p + σ - 1 := by linarith [le_max_left (1 - p) (1 - α)]
  have hq_pos : 0 < q - σ + 1 := by linarith
  have hq_ne_neg : ∀ n : ℕ, q - σ + 1 ≠ -(n : ℝ) := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨C₀, hC₀⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow hq_ne_neg 1
  let C : ℝ := max C₀ 0
  let M : ℝ := (b / β) ^ (σ - 1) * Real.Gamma (α + σ - 1) * Real.Gamma (p + σ - 1) * C /
    ‖Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ)‖
  have hM_nonneg : 0 ≤ M := by
    have : 0 < b / β := by positivity
    have : 0 < Real.Gamma (α + σ - 1) := Real.Gamma_pos_of_pos hα_pos
    have : 0 < Real.Gamma (p + σ - 1) := Real.Gamma_pos_of_pos hp_pos
    have : 0 ≤ C := le_max_right C₀ 0
    positivity
  refine (integrable_inv_one_add_sq.const_mul M).mono'
    (continuous_twoF0_gamma_vertical hβ hb hσ_bot hσ_top).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_mul]
  have h1 : ‖((b / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ =
      (b / β) ^ (σ - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [Complex.sub_re]
  have h2 : ‖Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤
      Real.Gamma (α + σ - 1) := by
    rw [vertical_shift_add_sub_one]
    exact (Complex.norm_Gamma_le_Gamma_re (by simpa using hα_pos)).trans_eq (by simp)
  have h3 : ‖Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤
      Real.Gamma (p + σ - 1) := by
    rw [vertical_shift_add_sub_one]
    exact (Complex.norm_Gamma_le_Gamma_re (by simpa using hp_pos)).trans_eq (by simp)
  have h4 : ‖Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤
      C * (1 + t ^ 2)⁻¹ := by
    rw [vertical_shift_sub_add_one]
    have h := hC₀ (-t)
    simp only [pow_one, neg_sq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
      (inv_nonneg.mpr (by positivity)))
  have hden_pos : 0 < ‖Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ)‖ := by
    rw [norm_pos_iff]
    exact mul_ne_zero
      (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa using hα))
        (Complex.Gamma_ne_zero_of_re_pos (by simpa using hp)))
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using hq))
  calc ‖((b / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ *
        ‖Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ *
        ‖Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ *
        ‖Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1)‖ /
        ‖Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ)‖
      ≤ (b / β) ^ (σ - 1) * Real.Gamma (α + σ - 1) * Real.Gamma (p + σ - 1) *
          (C * (1 + t ^ 2)⁻¹) /
          ‖Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ)‖ := by
        rw [h1]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
            (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)) hden_pos.le
    _ = M * (1 + t ^ 2)⁻¹ := by
        dsimp only [M]
        ring

/-- Vertical-line integrability of the Mellin transform of `twoF0PDFReal α (β / b) p q` along
every vertical line `Re(z) = σ` in the strip `max (1 - p) (1 - α) < σ < 1 + q`. -/
theorem verticalIntegrable_mellin_twoF0PDFReal
    {α β b p q σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) :
    Complex.VerticalIntegrable
      (mellin (fun x : ℝ ↦ (twoF0PDFReal α (β / b) p q x : ℂ))) σ := by
  refine (verticalIntegrable_gamma_twoF0_kernel hα hβ hb hp hq hσ_bot hσ_top).congr
    (Eventually.of_forall fun t ↦ ?_)
  refine (mellin_twoF0PDFReal hα hβ hb hp hq ?_ ?_).symm
  · simpa using hσ_bot
  · simpa using hσ_top

private lemma continuous_dsd_gamma_vertical
    {α β αTilde βTilde b p q σ : ℝ}
    (hβ : 0 < β) (hβT : 0 < βTilde) (hb : 0 < b) (hαT_pos : 0 < αTilde + σ - 1)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) :
    Continuous (fun t : ℝ ↦
      ((b * βTilde / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
        ((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ) *
        Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
        Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
        Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1) /
        Complex.Gamma ((αTilde : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) := by
  have hα_pos : 0 < α + σ - 1 := by linarith [le_max_right (1 - p) (1 - α)]
  have hp_pos : 0 < p + σ - 1 := by linarith [le_max_left (1 - p) (1 - α)]
  have hq_pos : 0 < q - σ + 1 := by linarith
  have hbase_ne : ((b * βTilde / β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hline := continuous_vertical_line σ
  have hcpow : Continuous (fun t : ℝ ↦
      ((b * βTilde / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    exact ((hline.sub continuous_const).continuousAt (x := t)).const_cpow (Or.inl hbase_ne)
  refine ((((hcpow.mul continuous_const).mul (continuous_vertical_gamma_add hα_pos)).mul
    (continuous_vertical_gamma_add hp_pos)).mul
    (continuous_vertical_gamma_sub hq_pos)).div
    (continuous_vertical_gamma_add hαT_pos) fun t ↦ ?_
  exact Complex.Gamma_ne_zero_of_re_pos (by simpa using hαT_pos)

private lemma verticalIntegrable_gamma_dsd_kernel
    {α β αTilde βTilde b p q σ : ℝ}
    (hβ : 0 < β) (hβT : 0 < βTilde) (hb : 0 < b) (hpαT : p ≤ αTilde)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) :
    Complex.VerticalIntegrable (fun z : ℂ ↦
      ((b * βTilde / β : ℝ) : ℂ) ^ (z - 1) *
        ((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ) *
        Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
        Complex.Gamma ((q : ℂ) - z + 1) / Complex.Gamma ((αTilde : ℂ) + z - 1)) σ := by
  rw [Complex.VerticalIntegrable]
  have hα_pos : 0 < α + σ - 1 := by linarith [le_max_right (1 - p) (1 - α)]
  have hp_pos : 0 < p + σ - 1 := by linarith [le_max_left (1 - p) (1 - α)]
  have hq_pos : 0 < q - σ + 1 := by linarith
  have hq_ne_neg : ∀ n : ℕ, q - σ + 1 ≠ -(n : ℝ) := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨C₀, hC₀⟩ := Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow hq_ne_neg 1
  obtain ⟨c₁, c₂, hc₁, hc₂, hstirl⟩ :=
    Complex.exists_vertical_Gamma_div_bounds (p + σ - 1) (αTilde + σ - 1)
  have hcont :=
    continuous_dsd_gamma_vertical (αTilde := αTilde) hβ hβT hb (by linarith) hσ_bot hσ_top
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn hcont.continuousOn
  let C : ℝ := max C₀ 0
  let c₀ : ℝ := |Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q)|
  let K₁ : ℝ := (b * βTilde / β) ^ (σ - 1) * c₀ * Real.Gamma (α + σ - 1) * c₂ * C
  let K : ℝ := max K₁ (2 * max M₀ 0)
  have hK_nonneg : 0 ≤ K := le_trans (by positivity) (le_max_right _ _)
  refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t ↦ ?_
  by_cases ht1 : 1 ≤ |t|
  · have hrew :
        ((b * βTilde / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
          ((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ) *
          Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
          Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
          Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1) /
          Complex.Gamma ((αTilde : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) =
        ((b * βTilde / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
          ((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ) *
          Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
          (Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) /
            Complex.Gamma ((αTilde : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)) *
          Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1) := by ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul]
    have h1 : ‖((b * βTilde / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ =
        (b * βTilde / β) ^ (σ - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp [Complex.sub_re]
    have h2 : ‖((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ)‖ =
        c₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h3 : ‖Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤
        Real.Gamma (α + σ - 1) := by
      rw [vertical_shift_add_sub_one]
      exact (Complex.norm_Gamma_le_Gamma_re (by simpa using hα_pos)).trans_eq (by simp)
    have h4 : ‖Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) /
        Complex.Gamma ((αTilde : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤ c₂ := by
      rw [vertical_shift_add_sub_one, vertical_shift_add_sub_one]
      have hst := (hstirl t ht1).2
      have hexp : (p + σ - 1) - (αTilde + σ - 1) ≤ 0 := by linarith
      have hrpow : |t| ^ ((p + σ - 1) - (αTilde + σ - 1)) ≤ 1 := by
        calc |t| ^ ((p + σ - 1) - (αTilde + σ - 1))
            ≤ |t| ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hexp
          _ = 1 := Real.rpow_zero |t|
      exact hst.trans (by simpa using mul_le_mul_of_nonneg_left hrpow hc₂.le)
    have h5 : ‖Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤
        C * (1 + t ^ 2)⁻¹ := by
      rw [vertical_shift_sub_add_one]
      have h := hC₀ (-t)
      simp only [pow_one, neg_sq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
        (inv_nonneg.mpr (by positivity)))
    have hA_pos : 0 < b * βTilde / β := by positivity
    have hΓα_pos : 0 < Real.Gamma (α + σ - 1) := Real.Gamma_pos_of_pos hα_pos
    have hc₀_nn : 0 ≤ c₀ := abs_nonneg _
    have hC_nn : 0 ≤ C := le_max_right C₀ 0
    have hprod1 :
        ‖((b * βTilde / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ *
          ‖((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ)‖ *
          ‖Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤
        (b * βTilde / β) ^ (σ - 1) * c₀ * Real.Gamma (α + σ - 1) := by
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hprod2 :
        ‖((b * βTilde / β : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ *
          ‖((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ)‖ *
          ‖Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ *
          ‖Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1) /
            Complex.Gamma ((αTilde : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ *
          ‖Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤
        K₁ * (1 + t ^ 2)⁻¹ := by
      calc _ ≤ ((b * βTilde / β) ^ (σ - 1) * c₀ * Real.Gamma (α + σ - 1)) * c₂ *
              (C * (1 + t ^ 2)⁻¹) :=
            mul_le_mul (mul_le_mul hprod1 h4 (norm_nonneg _) (by positivity)) h5
              (norm_nonneg _) (by positivity)
        _ = K₁ * (1 + t ^ 2)⁻¹ := by dsimp only [K₁]; ring
    exact hprod2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (inv_nonneg.mpr (by positivity)))
  · push Not at ht1
    have ht_mem : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ht1.le
    have hsq : 1 + t ^ 2 ≤ 2 := by nlinarith [ht_mem.1, ht_mem.2]
    have hpos_den : 0 < 1 + t ^ 2 := by positivity
    have h1_le : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hpos_den]
      exact hsq
    calc ‖_‖ ≤ M₀ := hM₀ t ht_mem
      _ ≤ max M₀ 0 := le_max_left M₀ 0
      _ = max M₀ 0 * 1 := (mul_one _).symm
      _ ≤ max M₀ 0 * (2 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h1_le (le_max_right M₀ 0)
      _ = (2 * max M₀ 0) * (1 + t ^ 2)⁻¹ := by ring
      _ ≤ K * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hpos_den.le)

/-- Vertical-line integrability of the Mellin transform of the DSD prior density along every
vertical line `Re(z) = σ` in the strip `max (1 - p) (1 - α) < σ < 1 + q`. -/
theorem verticalIntegrable_mellin_dsdPDFReal
    {α β αTilde βTilde b p q σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) :
    Complex.VerticalIntegrable
      (mellin (fun s : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q s : ℂ))) σ := by
  refine (verticalIntegrable_gamma_dsd_kernel hβ hβT hb hpαT hσ_bot hσ_top).congr
    (Eventually.of_forall fun t ↦ ?_)
  refine ((hasMellin_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT ?_ ?_).2).symm
  · simpa using hσ_bot
  · simpa using hσ_top

/-! ### 2. Bromwich inversion of the `₂ℱ₀` mixture density and Kummer's `U` -/

/-- Mellin inversion identity `mellinInv σ (mellin f) x = f x` for the `₂ℱ₀(α, β / b, p, q)`
mixture density at every `x > 0` and every `σ ∈ (max(1 - p, 1 - α), 1 + q)`. -/
theorem mellinInv_mellin_twoF0PDFReal
    {α β b p q σ x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) (hx : 0 < x) :
    mellinInv σ (mellin (fun y : ℝ ↦ (twoF0PDFReal α (β / b) p q y : ℂ))) x =
      (twoF0PDFReal α (β / b) p q x : ℂ) := by
  have hconv : MellinConvergent
      (fun y : ℝ ↦ (twoF0PDFReal α (β / b) p q y : ℂ)) (σ : ℂ) :=
    mellinConvergent_twoF0PDFReal hα hβ hb hp hq (by simpa using hσ_bot) (by simpa using hσ_top)
  have hvert := verticalIntegrable_mellin_twoF0PDFReal hα hβ hb hp hq hσ_bot hσ_top
  have hcont : ContinuousAt (fun y : ℝ ↦ (twoF0PDFReal α (β / b) p q y : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp
      ((continuousOn_twoF0PDFReal_Ioi hα (div_pos hβ hb) hp hq x hx).continuousAt
        (Ioi_mem_nhds hx))
  exact mellinInv_mellin_eq σ (fun y : ℝ ↦ (twoF0PDFReal α (β / b) p q y : ℂ))
    hx hconv hvert hcont

/-- Explicit Bromwich integral representation of the `₂ℱ₀(α, β / b, p, q)` mixture density on
`(0, ∞)` for any contour `Re(z) = σ ∈ (max(1 - p, 1 - α), 1 + q)`. -/
theorem mellinInv_twoF0PDFReal
    {α β b p q σ x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) (hx : 0 < x) :
    mellinInv σ (fun z : ℂ ↦
      ((b / β : ℝ) : ℂ) ^ (z - 1) * Complex.Gamma ((α : ℂ) + z - 1) *
        Complex.Gamma ((p : ℂ) + z - 1) * Complex.Gamma ((q : ℂ) - z + 1) /
        (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ))) x =
      (twoF0PDFReal α (β / b) p q x : ℂ) := by
  rw [← mellinInv_mellin_twoF0PDFReal hα hβ hb hp hq hσ_bot hσ_top hx]
  dsimp only [mellinInv]
  congr 2
  ext y
  congr 1
  refine (mellin_twoF0PDFReal hα hβ hb hp hq ?_ ?_).symm
  · simpa using hσ_bot
  · simpa using hσ_top

/-- Mellin–Barnes integral representation of Kummer's confluent hypergeometric function `U`
(DLMF 13.4.17) on `(0, ∞)` for `max(1 - p, 1 - α) < σ < 1 + q`. -/
theorem mellinInv_kummerU_barnes
    {α p q σ w : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) (hw : 0 < w) :
    mellinInv σ (fun z : ℂ ↦
      Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
        Complex.Gamma ((q : ℂ) - z + 1)) w =
      ((Real.Gamma (α + q) * Real.Gamma (p + q) * w ^ (α - 1) *
        (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) (w : ℂ)).re : ℝ) : ℂ) := by
  have hinv := mellinInv_twoF0PDFReal hα one_pos one_pos hp hq hσ_bot hσ_top hw
  simp only [div_one, Complex.ofReal_one, Complex.one_cpow, one_mul] at hinv
  rw [twoF0PDFReal_of_pos hα one_pos hp hq hw] at hinv
  simp only [one_mul, mul_one] at hinv
  let C : ℂ := Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ)
  have hC_ne : C ≠ 0 := mul_ne_zero
    (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa using hα))
      (Complex.Gamma_ne_zero_of_re_pos (by simpa using hp)))
    (Complex.Gamma_ne_zero_of_re_pos (by simpa using hq))
  have hC_real : C = ((Real.Gamma α * Real.Gamma p * Real.Gamma q : ℝ) : ℂ) := by
    dsimp only [C]
    simp only [Complex.ofReal_mul, Complex.Gamma_ofReal]
  have hlin : C * mellinInv σ (fun z : ℂ ↦
      Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
        Complex.Gamma ((q : ℂ) - z + 1) / C) w =
      mellinInv σ (fun z : ℂ ↦
        Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
          Complex.Gamma ((q : ℂ) - z + 1)) w := by
    dsimp only [mellinInv]
    have hsmul1 : C * ((1 / (2 * Real.pi)) •
        ∫ y : ℝ, (w : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) •
          (Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) - 1) *
            Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) - 1) *
            Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (y : ℂ) * Complex.I) + 1) / C)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (C * ∫ y : ℝ, (w : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) •
            (Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) - 1) *
              Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) - 1) *
              Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (y : ℂ) * Complex.I) + 1) / C)) := by
      rw [Complex.real_smul]
      ring
    rw [hsmul1, ← integral_const_mul, Complex.real_smul]
    congr 2
    ext y
    rw [smul_eq_mul, smul_eq_mul]
    calc C * ((w : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) - 1) *
            Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) - 1) *
            Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (y : ℂ) * Complex.I) + 1) / C))
        = (w : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) *
            ((Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) - 1) *
              Complex.Gamma ((p : ℂ) + ((σ : ℂ) + (y : ℂ) * Complex.I) - 1) *
              Complex.Gamma ((q : ℂ) - ((σ : ℂ) + (y : ℂ) * Complex.I) + 1)) * (C / C)) := by
          ring
      _ = _ := by rw [div_self hC_ne, mul_one]
  rw [← hlin, hinv, hC_real]
  rw [← Complex.ofReal_mul]
  congr 1
  have hG_ne : Real.Gamma α * Real.Gamma p * Real.Gamma q ≠ 0 := by
    have := Real.Gamma_pos_of_pos hα
    have := Real.Gamma_pos_of_pos hp
    have := Real.Gamma_pos_of_pos hq
    positivity
  field_simp

/-! ### 3. Bromwich inversion and Mellin uniqueness for the DSD prior -/

/-- Mellin inversion identity `mellinInv σ (mellin f) s = f s` for the DSD prior density
`dsdPDFReal α β αTilde βTilde b p q` at every `s > 0` and every
`σ ∈ (max(1 - p, 1 - α), 1 + q)`. -/
theorem mellinInv_mellin_dsdPDFReal
    {α β αTilde βTilde b p q σ s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) (hs : 0 < s) :
    mellinInv σ
        (mellin (fun u : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q u : ℂ))) s =
      (dsdPDFReal α β αTilde βTilde b p q s : ℂ) := by
  have hconv : MellinConvergent
      (fun u : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q u : ℂ)) (σ : ℂ) :=
    (hasMellin_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT
      (by simpa using hσ_bot) (by simpa using hσ_top)).1
  have hvert := verticalIntegrable_mellin_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT hσ_bot hσ_top
  have hcont : ContinuousAt
      (fun u : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q u : ℂ)) s :=
    Complex.continuous_ofReal.continuousAt.comp
      ((continuousOn_dsdPDFReal_Ioi hα hβ hαT hβT hb hp hq s hs).continuousAt
        (Ioi_mem_nhds hs))
  exact mellinInv_mellin_eq σ
    (fun u : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q u : ℂ)) hs hconv hvert hcont

/-- Explicit Bromwich integral representation of the DSD prior density on `(0, ∞)` for any
contour `Re(z) = σ ∈ (max(1 - p, 1 - α), 1 + q)`. -/
theorem mellinInv_dsdPDFReal
    {α β αTilde βTilde b p q σ s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) (hs : 0 < s) :
    mellinInv σ (fun z : ℂ ↦
      ((b * βTilde / β : ℝ) : ℂ) ^ (z - 1) *
        ((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ) *
        Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
        Complex.Gamma ((q : ℂ) - z + 1) / Complex.Gamma ((αTilde : ℂ) + z - 1)) s =
      (dsdPDFReal α β αTilde βTilde b p q s : ℂ) := by
  rw [← mellinInv_mellin_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT hσ_bot hσ_top hs]
  dsimp only [mellinInv]
  congr 2
  ext y
  congr 1
  refine ((hasMellin_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT ?_ ?_).2).symm
  · simpa using hσ_bot
  · simpa using hσ_top

/-- **Mellin-transform uniqueness for the DSD prior**: any real-valued function `g` whose
Mellin transform converges at `σ ∈ (max(1 - p, 1 - α), 1 + q)` and satisfies the product
relation `𝓜[Gamma(α̃, β̃)](z) · 𝓜[g](z) = 𝓜[₂ℱ₀(α, β / b, p, q)](z)` along the vertical
line `z = σ + i t` agrees with `dsdPDFReal α β αTilde βTilde b p q s` at every `s > 0` where
`g` is continuous. -/
theorem dsdPDFReal_unique_solution_of_mellin
    {α β αTilde βTilde b p q σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q)
    {g : ℝ → ℝ}
    (hg_conv : MellinConvergent (fun s : ℝ ↦ (g s : ℂ)) (σ : ℂ))
    (hg_eq : ∀ t : ℝ,
      mellin (fun x : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde x : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) *
        mellin (fun s : ℝ ↦ (g s : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) =
      mellin (fun v : ℝ ↦ (twoF0PDFReal α (β / b) p q v : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I))
    {s : ℝ} (hs : 0 < s) (hg_cont : ContinuousAt g s) :
    g s = dsdPDFReal α β αTilde βTilde b p q s := by
  have hm_line : ∀ t : ℝ,
      mellin (fun u : ℝ ↦ (g u : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) =
        mellin (fun u : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q u : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hz_bot : max (1 - p) (1 - α) < z.re := by simpa [z] using hσ_bot
    have hz_top : z.re < 1 + q := by simpa [z] using hσ_top
    have hz_αT : 1 - αTilde < z.re := by
      have : 1 - p < z.re := (le_max_left (1 - p) (1 - α)).trans_lt hz_bot
      linarith
    have hm_gam := (hasMellin_gammaPDFReal hβT hz_αT).2
    have hm_dsd := (hasMellin_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT hz_bot hz_top).2
    have hm_2f0 := mellin_twoF0PDFReal hα hβ hb hp hq hz_bot hz_top
    have hm_prod := hg_eq t
    change mellin (fun x : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde x : ℂ)) z *
        mellin (fun u : ℝ ↦ (g u : ℂ)) z =
      mellin (fun v : ℝ ↦ (twoF0PDFReal α (β / b) p q v : ℂ)) z at hm_prod
    have hgam_ne :
        mellin (fun x : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde x : ℂ)) z ≠ 0 := by
      rw [hm_gam]
      have hβ_ne : (βTilde : ℂ) ^ (1 - z) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hβT.ne'))
      have hΓ_num : Complex.Gamma ((αTilde : ℂ) + z - 1) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp [Complex.add_re, Complex.sub_re]; linarith)
      have hΓ_den : Complex.Gamma (αTilde : ℂ) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simpa using hαT)
      exact div_ne_zero (mul_ne_zero hβ_ne hΓ_num) hΓ_den
    have hm_dsd_prod :
        mellin (fun x : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde x : ℂ)) z *
          mellin (fun u : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q u : ℂ)) z =
        mellin (fun v : ℝ ↦ (twoF0PDFReal α (β / b) p q v : ℂ)) z := by
      rw [hm_gam, hm_dsd, hm_2f0]
      have hβ_ne : (βTilde : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβT.ne'
      have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      have hβ_real_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      have hΓαT_ne : Complex.Gamma (αTilde : ℂ) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simpa using hαT)
      have hΓαTz_ne : Complex.Gamma ((αTilde : ℂ) + z - 1) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp [Complex.add_re, Complex.sub_re]; linarith)
      have hcpow : (βTilde : ℂ) ^ (1 - z) * ((b * βTilde / β : ℝ) : ℂ) ^ (z - 1) =
          ((b / β : ℝ) : ℂ) ^ (z - 1) := by
        have harg : (b * βTilde / β : ℝ) = βTilde * (b / β) := by ring
        rw [harg, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hβT.le (by positivity),
          ← mul_assoc, ← Complex.cpow_add _ _ hβ_ne,
          show (1 - z) + (z - 1) = 0 by ring, Complex.cpow_zero, one_mul]
      have hΓ_real :
          ((Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q) : ℝ) : ℂ) =
            Complex.Gamma (αTilde : ℂ) /
              (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ)) := by
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.Gamma_ofReal]
      rw [hΓ_real]
      calc ((βTilde : ℂ) ^ (1 - z) * Complex.Gamma ((αTilde : ℂ) + z - 1) /
              Complex.Gamma (αTilde : ℂ)) *
            (((b * βTilde / β : ℝ) : ℂ) ^ (z - 1) *
              (Complex.Gamma (αTilde : ℂ) /
                (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ))) *
              Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
              Complex.Gamma ((q : ℂ) - z + 1) / Complex.Gamma ((αTilde : ℂ) + z - 1))
          = ((βTilde : ℂ) ^ (1 - z) * ((b * βTilde / β : ℝ) : ℂ) ^ (z - 1)) *
              (Complex.Gamma (αTilde : ℂ) / Complex.Gamma (αTilde : ℂ)) *
              (Complex.Gamma ((αTilde : ℂ) + z - 1) / Complex.Gamma ((αTilde : ℂ) + z - 1)) *
              (Complex.Gamma ((α : ℂ) + z - 1) * Complex.Gamma ((p : ℂ) + z - 1) *
                Complex.Gamma ((q : ℂ) - z + 1) /
                (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ))) := by
            ring
        _ = ((b / β : ℝ) : ℂ) ^ (z - 1) * Complex.Gamma ((α : ℂ) + z - 1) *
              Complex.Gamma ((p : ℂ) + z - 1) * Complex.Gamma ((q : ℂ) - z + 1) /
              (Complex.Gamma (α : ℂ) * Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ)) := by
            rw [hcpow, div_self hΓαT_ne, div_self hΓαTz_ne, mul_one, mul_one]
            ring
    exact mul_left_cancel₀ hgam_ne (hm_prod.trans hm_dsd_prod.symm)
  have hg_vert : Complex.VerticalIntegrable (mellin (fun u : ℝ ↦ (g u : ℂ))) σ :=
    (verticalIntegrable_mellin_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT hσ_bot hσ_top).congr
      (Eventually.of_forall fun t ↦ (hm_line t).symm)
  have hg_cont' : ContinuousAt (fun u : ℝ ↦ (g u : ℂ)) s :=
    Complex.continuous_ofReal.continuousAt.comp hg_cont
  have hinv_g := mellinInv_mellin_eq σ (fun u : ℝ ↦ (g u : ℂ)) hs hg_conv hg_vert hg_cont'
  have hinv_eq :
      mellinInv σ (mellin (fun u : ℝ ↦ (g u : ℂ))) s =
        mellinInv σ (mellin (fun u : ℝ ↦ (dsdPDFReal α β αTilde βTilde b p q u : ℂ))) s := by
    dsimp only [mellinInv]
    congr 2
    ext t
    rw [hm_line t]
  have hcomplex : (g s : ℂ) = (dsdPDFReal α β αTilde βTilde b p q s : ℂ) :=
    hinv_g.symm.trans (hinv_eq.trans
      (mellinInv_mellin_dsdPDFReal hα hβ hαT hβT hb hp hq hpαT hσ_bot hσ_top hs))
  exact Complex.ofReal_injective hcomplex

/-- **Fredholm integral equation uniqueness for the DSD prior**: any real-valued function `g`
whose Mellin transform converges along the vertical line `Re(z) = σ ∈ (max(1 - p, 1 - α), 1 + q)`
and which solves the multiplicative convolution equation
`∫₀^∞ s⁻¹ f_{V*|σ²}(v / s) g(s) ds = f_𝒱(v)` for all `v > 0` equals
`dsdPDFReal α β αTilde βTilde b p q s` at every `s > 0` where `g` is continuous. -/
theorem dsdPDFReal_unique_solution_of_mellinMulConv
    {α β αTilde βTilde b p q σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q)
    {g : ℝ → ℝ}
    (hg_conv : ∀ t : ℝ,
      MellinConvergent (fun s : ℝ ↦ (g s : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I))
    (hg_inteq : ∀ v : ℝ, 0 < v →
      MeasureTheory.mellinMulConv
        (fun x : ℝ ↦ (ProbabilityTheory.gammaPDFReal αTilde βTilde x : ℂ))
        (fun s : ℝ ↦ (g s : ℂ)) v =
        (twoF0PDFReal α (β / b) p q v : ℂ))
    {s : ℝ} (hs : 0 < s) (hg_cont : ContinuousAt g s) :
    g s = dsdPDFReal α β αTilde βTilde b p q s := by
  have hg_conv0 : MellinConvergent (fun u : ℝ ↦ (g u : ℂ)) (σ : ℂ) := by
    simpa using hg_conv 0
  refine dsdPDFReal_unique_solution_of_mellin hα hβ hαT hβT hb hp hq hpαT hσ_bot hσ_top
    hg_conv0 (fun t ↦ ?_) hs hg_cont
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hz_αT : 1 - αTilde < z.re := by
    have : 1 - p < z.re := (le_max_left (1 - p) (1 - α)).trans_lt (by simpa [z] using hσ_bot)
    linarith
  have hm_conv := mellin_mulConv_eq_mul
    (mellinConvergent_gammaPDFReal hαT hβT hz_αT) (hg_conv t)
  rw [← hm_conv]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  simp only [smul_eq_mul, hg_inteq v hv]
  rfl

end Papers.arxiv_2212_09544
