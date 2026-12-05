module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius, "The sharp form of the
   Kolmogorov–Rogozin inequality and a conjecture of Leader–Radcliffe", arXiv:2201.09861,
   https://arxiv.org/abs/2201.09861, DOI: https://doi.org/10.1112/blms.13132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Skellam.Basic

import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Skellam.Transforms

/-!
# Symmetric Skellam Fourier Representation and Mattner–Roos Upper Bounds

This module formalizes the Fourier integral representation of `(skellamMeasure r r).real {0, 1}`,
the Mattner–Roos Gaussian upper bounds `≤ 1 / √(π * r) ≤ √(2 / (π * r))`, and the Mattner–Roos
single-variable Padé/level-set integral comparison lemma.

## Main declarations

* `Papers.arxiv_2201_09861.measureReal_mem_zero_one_eq_setIntegral_Icc_of_charFun_real`,
  `Papers.arxiv_2201_09861.charFun_map_intCast_skellamMeasure_diag`,
  `Papers.arxiv_2201_09861.skellamMeasure_real_zero_one_eq_intervalIntegral`,
  `Papers.arxiv_2201_09861.skellamMeasure_real_zero_one_eq_setIntegral_Icc`.
* `Papers.arxiv_2201_09861.sqrt_pi_mul_skellamMeasure_real_zero_one_le_one`,
  `Papers.arxiv_2201_09861.skellamMeasure_real_zero_one_le_one_div_sqrt_pi_mul`,
  `Papers.arxiv_2201_09861.skellamMeasure_real_zero_one_le_sqrt_two_div_pi_mul`.
* `Papers.arxiv_2201_09861.setIntegral_Icc_one_add_cos_mul_abs_rpow_le`.

## Source correspondence

Corresponds to `KolmRogArxiv.tex` (`arXiv:2201.09861v1`):
Corollary  (lines 166–170) and Section 6 (lines 323–330), proving the cited
Mattner–Roos (2007) bounds (`1 / √(π r)` and `√(2 / (π r))`).

## Formalization Notes

In `KolmRogArxiv.tex` (`arXiv:2201.09861v1`, lines 168–169), `\lambda` denotes the common Poisson
mean `r`, whereas Mattner–Roos write `\lambda = 2 r` for the Skellam variance; thus `1 / √(π r)`
holds and implies `√(2 / (π r))`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_09861

/-! ### 1. Compact Fourier Representation of `skellamMeasure r r` on `{0, 1}` -/

private lemma measureReal_mem_zero_one_eq_intervalIntegral_of_charFun_real
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_even : ∀ t, φ (-t) = φ t)
    (hchar : ∀ t, charFun (P.map (fun ω ↦ (Y ω : ℝ))) t = (φ t : ℂ)) :
    P.real {ω | Y ω ∈ ({0, 1} : Set ℤ)} =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (1 + Real.cos t) * φ t := by
  have hset : {ω : Ω | Y ω ∈ ({0, 1} : Set ℤ)} = {ω | Y ω = 0} ∪ {ω | Y ω = 1} := by ext ω; simp
  have hdisj : Disjoint {ω : Ω | Y ω = 0} {ω | Y ω = 1} :=
    Set.disjoint_left.mpr fun ω h0 h1 ↦ by simp only [Set.mem_ofPred_eq] at h0 h1; omega
  rw [hset, measureReal_union hdisj (hY (measurableSet_singleton 1)),
    measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun_re P hY 0,
    measureReal_eq_inv_two_pi_mul_intervalIntegral_charFun_re P hY 1]
  have hint0 : (∫ t in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (t : ℂ) * ((0 : ℤ) : ℂ)) *
      charFun (P.map (fun ω ↦ (Y ω : ℝ))) t).re = ∫ t in (-Real.pi)..Real.pi, φ t := by
    have hcongr : (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * ((0 : ℤ) : ℂ)) *
        charFun (P.map (fun ω ↦ (Y ω : ℝ))) t) = fun t : ℝ ↦ (φ t : ℂ) := by ext t; simp [hchar t]
    have hcontC : Continuous (fun t : ℝ ↦ (φ t : ℂ)) := Complex.continuous_ofReal.comp hφ_cont
    rw [hcongr, ← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm
      Complex.reCLM (hcontC.intervalIntegrable (μ := volume) _ _)]; rfl
  have hint1 : (∫ t in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (t : ℂ) * ((1 : ℤ) : ℂ)) *
      charFun (P.map (fun ω ↦ (Y ω : ℝ))) t).re =
      ∫ t in (-Real.pi)..Real.pi, Real.cos t * φ t := by
    have hcontC : Continuous (fun t : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * ((1 : ℤ) : ℂ)) * (φ t : ℂ)) := by fun_prop
    have hcongr : (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * ((1 : ℤ) : ℂ)) *
        charFun (P.map (fun ω ↦ (Y ω : ℝ))) t) =
        fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * ((1 : ℤ) : ℂ)) * (φ t : ℂ) := by
      ext t; rw [hchar t]
    rw [hcongr, ← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm
      Complex.reCLM (hcontC.intervalIntegrable (μ := volume) _ _)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.reCLM_apply, Int.cast_one, mul_one]
    have hexp : Complex.exp (-Complex.I * (t : ℂ)) = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp, Complex.exp_mul_I, Complex.mul_re]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hcos_cont : Continuous (fun t : ℝ ↦ Real.cos t * φ t) := by fun_prop
  rw [hint0, hint1, ← mul_add,
    ← intervalIntegral.integral_add (hφ_cont.intervalIntegrable (μ := volume) _ _)
      (hcos_cont.intervalIntegrable (μ := volume) _ _),
    intervalIntegral.integral_congr fun t _ ↦ show φ t + Real.cos t * φ t =
      (1 + Real.cos t) * φ t by ring]
  let g : ℝ → ℝ := fun t ↦ (1 + Real.cos t) * φ t
  have hg_cont : Continuous g := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hg_cont.intervalIntegrable (μ := volume) 0 Real.pi)
  have hneg : ∫ t in (-Real.pi)..(0 : ℝ), g t = ∫ t in (0 : ℝ)..Real.pi, g t := by
    have hcomp := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := Real.pi)
    rw [neg_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; rw [Real.cos_neg, hφ_even t]
  have heven : (∫ t in (-Real.pi)..Real.pi, (1 + Real.cos t) * φ t) =
      2 * ∫ t in (0 : ℝ)..Real.pi, (1 + Real.cos t) * φ t := by
    change ∫ t in (-Real.pi)..Real.pi, g t = 2 * ∫ t in (0 : ℝ)..Real.pi, g t
    rw [← hsplit, hneg, two_mul]
  rw [heven]; ring

/-- Fourier integral representation on `[0, π]` of `P(Y ∈ {0, 1})` for an integer-valued
random variable `Y` with continuous even real characteristic function `φ`. -/
theorem measureReal_mem_zero_one_eq_setIntegral_Icc_of_charFun_real
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℤ} (hY : Measurable Y) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_even : ∀ t, φ (-t) = φ t)
    (hchar : ∀ t, charFun (P.map (fun ω ↦ (Y ω : ℝ))) t = (φ t : ℂ)) :
    P.real {ω | Y ω ∈ ({0, 1} : Set ℤ)} =
      (1 / Real.pi) * ∫ t in Set.Icc (0 : ℝ) Real.pi, (1 + Real.cos t) * φ t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (μ := volume) Real.pi_nonneg]
  exact measureReal_mem_zero_one_eq_intervalIntegral_of_charFun_real P hY hφ_cont hφ_even hchar

/-- Characteristic function of the symmetric real-cast Skellam law `skellamMeasure r r`:
`charFun ((skellamMeasure r r).map Int.cast) t = exp (-2 * r * (1 - cos t))`. -/
theorem charFun_map_intCast_skellamMeasure_diag (r : ℝ≥0) (t : ℝ) :
    charFun ((TauCeti.Probability.skellamMeasure r r).map (Int.cast : ℤ → ℝ)) t =
      ((Real.exp (-2 * (r : ℝ) * (1 - Real.cos t)) : ℝ) : ℂ) := by
  rw [TauCeti.Probability.charFun_map_intCast_skellamMeasure, Complex.ofReal_exp]; congr 1
  have hneg : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
  simp only [Complex.cos_neg, Complex.sin_neg]; ring

/-- Interval-integral Fourier representation of `(skellamMeasure r r).real ({0, 1} : Set ℤ)`. -/
theorem skellamMeasure_real_zero_one_eq_intervalIntegral (r : ℝ≥0) :
    (TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ) =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
        (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t)) :=
  measureReal_mem_zero_one_eq_intervalIntegral_of_charFun_real
    (TauCeti.Probability.skellamMeasure r r) measurable_id (by fun_prop)
    (fun t ↦ by simp [Real.cos_neg]) (fun t ↦ charFun_map_intCast_skellamMeasure_diag r t)

/-- Compact Fourier representation of `(skellamMeasure r r).real ({0, 1} : Set ℤ)`. -/
theorem skellamMeasure_real_zero_one_eq_setIntegral_Icc (r : ℝ≥0) :
    (TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ) =
      (1 / Real.pi) * ∫ t in Set.Icc (0 : ℝ) Real.pi,
        (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (μ := volume) Real.pi_nonneg]
  exact skellamMeasure_real_zero_one_eq_intervalIntegral r

/-! ### 2. Mattner–Roos Gaussian Upper Bounds for `skellamMeasure r r` -/

/-- Sharp Mattner–Roos Gaussian upper bound `(skellamMeasure r r).real {0, 1} ≤ 1 / √(π * r)`
for every positive Poisson rate `0 < r`. -/
theorem skellamMeasure_real_zero_one_le_one_div_sqrt_pi_mul {r : ℝ≥0} (hr : 0 < r) :
    (TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ) ≤
      1 / Real.sqrt (Real.pi * (r : ℝ)) := by
  have hr_real : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  rw [skellamMeasure_real_zero_one_eq_intervalIntegral]
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t)) ≤
        4 * (Real.exp (-(4 * (r : ℝ)) * (Real.sin (t / 2)) ^ 2) *
          (Real.cos (t / 2) * (1 / 2))) := fun t ht ↦ by
    have hcos_nonneg : 0 ≤ Real.cos (t / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    have hcos_le : Real.cos (t / 2) ≤ 1 := Real.cos_le_one (t / 2)
    have h2 := Real.cos_two_mul (t / 2); have hsq := Real.cos_sq_add_sin_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    have h1cos_le : 1 + Real.cos t ≤ 2 * Real.cos (t / 2) := by nlinarith
    rw [show 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 by linarith,
      show -2 * (r : ℝ) * (2 * Real.sin (t / 2) ^ 2) =
        -(4 * (r : ℝ)) * Real.sin (t / 2) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right h1cos_le (Real.exp_pos _).le).trans_eq (by ring)
  have hint_le : (∫ t in (0 : ℝ)..Real.pi,
      (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t))) ≤
      4 * ∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (-(4 * (r : ℝ)) * u ^ 2) := by
    have hf_cont : Continuous (fun t : ℝ ↦
        (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t))) := by fun_prop
    have hg_cont : Continuous (fun t : ℝ ↦ 4 * (Real.exp (-(4 * (r : ℝ)) *
        (Real.sin (t / 2)) ^ 2) * (Real.cos (t / 2) * (1 / 2)))) := by fun_prop
    have hmono := intervalIntegral.integral_mono_on Real.pi_nonneg
      (hf_cont.intervalIntegrable (μ := volume) _ _)
      (hg_cont.intervalIntegrable (μ := volume) _ _) hpoint
    rw [intervalIntegral.integral_const_mul] at hmono; refine hmono.trans_eq (congrArg (4 * ·) ?_)
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi)
      (f := fun t : ℝ ↦ Real.sin (t / 2)) (f' := fun t : ℝ ↦ Real.cos (t / 2) * (1 / 2))
      (g := fun u : ℝ ↦ Real.exp (-(4 * (r : ℝ)) * u ^ 2))
      (fun t _ ↦ (((hasDerivAt_id' t).div_const 2).sin).congr_deriv (by ring))
      (Continuous.continuousOn (by fun_prop)) (by fun_prop)
    simpa [Function.comp_def, Real.sin_zero, Real.sin_pi_div_two] using hsub
  have hgauss_le : (∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (-(4 * (r : ℝ)) * u ^ 2)) ≤
      Real.sqrt (Real.pi / (4 * (r : ℝ))) / 2 := by
    rw [intervalIntegral.integral_of_le (μ := volume) zero_le_one,
      ← integral_gaussian_Ioi (4 * (r : ℝ))]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq (by positivity)).integrableOn
      (ae_of_all _ fun u ↦ (Real.exp_pos _).le) (Filter.Eventually.of_forall fun u hu ↦ hu.1)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
        (1 + Real.cos t) * Real.exp (-2 * (r : ℝ) * (1 - Real.cos t))
    _ ≤ (1 / Real.pi) * (4 * (Real.sqrt (Real.pi / (4 * (r : ℝ))) / 2)) := by
      gcongr; exact hint_le.trans (mul_le_mul_of_nonneg_left hgauss_le (by positivity))
    _ = 1 / Real.sqrt (Real.pi * (r : ℝ)) := by
      rw [Real.sqrt_div hpi_pos.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4), hsqrt4,
        Real.sqrt_mul hpi_pos.le]
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
      have hsr_ne : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_real).ne'
      have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
      field_simp; linarith

/-- Unconditional multiplicative Mattner–Roos bound
`√(π * r) * (skellamMeasure r r).real {0, 1} ≤ 1` for all `r : ℝ≥0`. -/
theorem sqrt_pi_mul_skellamMeasure_real_zero_one_le_one (r : ℝ≥0) :
    Real.sqrt (Real.pi * (r : ℝ)) *
      (TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ) ≤ 1 := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with rfl | hr
  · simp
  · exact (le_div_iff₀' (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (NNReal.coe_pos.mpr hr)))).mp
      (skellamMeasure_real_zero_one_le_one_div_sqrt_pi_mul hr)

/-- Mattner–Roos Gaussian upper bound `(skellamMeasure r r).real {0, 1} ≤ √(2 / (π * r))`
(Mattner–Roos 2007, Lemma 1.4). -/
theorem skellamMeasure_real_zero_one_le_sqrt_two_div_pi_mul {r : ℝ≥0} (hr : 0 < r) :
    (TauCeti.Probability.skellamMeasure r r).real ({0, 1} : Set ℤ) ≤
      Real.sqrt (2 / (Real.pi * (r : ℝ))) := by
  refine (skellamMeasure_real_zero_one_le_one_div_sqrt_pi_mul hr).trans ?_
  rw [one_div, ← Real.sqrt_inv, ← one_div]
  exact Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (by norm_num) (mul_nonneg Real.pi_pos.le r.coe_nonneg))


/-! #### Analytic Helpers for the Mattner–Roos Single-Variable Integral Inequality -/

private lemma exp_neg_ge_pade {y : ℝ} (hy : 0 ≤ y) :
    (6 - 2 * y) / (6 + 4 * y + y ^ 2) ≤ Real.exp (-y) := by
  let f₀ : ℝ → ℝ := fun x ↦ (6 - 2 * x) * Real.exp x - (6 + 4 * x + x ^ 2)
  let f₁ : ℝ → ℝ := fun x ↦ (4 - 2 * x) * Real.exp x - (4 + 2 * x)
  let f₂ : ℝ → ℝ := fun x ↦ (2 - 2 * x) * Real.exp x - 2
  have hd₂ : ∀ x : ℝ, HasDerivAt f₂ (-2 * x * Real.exp x) x := fun x ↦
    ((((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)).mul
      (Real.hasDerivAt_exp x)).sub_const 2).congr_deriv (by simp; ring)
  have hd₁ : ∀ x : ℝ, HasDerivAt f₁ (f₂ x) x := fun x ↦
    ((((hasDerivAt_const x (4 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)).mul
      (Real.hasDerivAt_exp x)).sub
      ((hasDerivAt_const x (4 : ℝ)).add ((hasDerivAt_id' x).const_mul 2))).congr_deriv
      (by dsimp only [f₂]; simp; ring)
  have hd₀ : ∀ x : ℝ, HasDerivAt f₀ (f₁ x) x := fun x ↦
    ((((hasDerivAt_const x (6 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)).mul
      (Real.hasDerivAt_exp x)).sub
      (((hasDerivAt_const x (6 : ℝ)).add ((hasDerivAt_id' x).const_mul 4)).add
        ((hasDerivAt_id' x).pow 2))).congr_deriv (by dsimp only [f₁]; simp; ring)
  have hnonpos_of_deriv : ∀ g g' : ℝ → ℝ, Continuous g → (∀ x, HasDerivAt g (g' x) x) →
      (∀ x ∈ Set.Ici (0 : ℝ), g' x ≤ 0) → g 0 = 0 → ∀ x ∈ Set.Ici (0 : ℝ), g x ≤ 0 :=
    fun g g' hgc hgd hg' hg0 x hx ↦
      ((antitoneOn_of_deriv_nonpos (convex_Ici 0) hgc.continuousOn
        (fun z _ ↦ (hgd z).differentiableAt.differentiableWithinAt) fun z hz ↦ by
          rw [(hgd z).deriv]; exact hg' z (interior_subset hz))
        (Set.mem_Ici.mpr le_rfl) hx hx).trans_eq hg0
  have hf₂ : ∀ x ∈ Set.Ici (0 : ℝ), f₂ x ≤ 0 := hnonpos_of_deriv f₂ _ (by fun_prop) hd₂
    (fun x (hx : 0 ≤ x) ↦ by nlinarith [Real.exp_pos x]) (by simp [f₂])
  have hf₁ : ∀ x ∈ Set.Ici (0 : ℝ), f₁ x ≤ 0 :=
    hnonpos_of_deriv f₁ f₂ (by fun_prop) hd₁ hf₂ (by simp [f₁])
  have hle : (6 - 2 * y) * Real.exp y ≤ 6 + 4 * y + y ^ 2 := sub_nonpos.mp
    (hnonpos_of_deriv f₀ f₁ (by fun_prop) hd₀ hf₁ (by simp [f₀]) y hy)
  rw [Real.exp_neg, div_le_iff₀ (by positivity)]
  exact (le_inv_mul_iff₀' (Real.exp_pos y)).mpr (by linarith)

private lemma sqrt_cube_sub_sqrt_cube_ge {A B : ℝ} (hB : 0 ≤ B) (hAB : B ≤ A) :
    (A - B) * Real.sqrt (A + (5 / 4) * B) ≤ Real.sqrt A ^ 3 - Real.sqrt B ^ 3 := by
  let u := Real.sqrt A; let v := Real.sqrt B
  have hu : 0 ≤ u := Real.sqrt_nonneg A; have hv : 0 ≤ v := Real.sqrt_nonneg B
  have huv : v ≤ u := Real.sqrt_le_sqrt hAB; have hsub : 0 ≤ u - v := sub_nonneg.mpr huv
  have hquad : (u + v) * Real.sqrt (u ^ 2 + (5 / 4) * v ^ 2) ≤ u ^ 2 + u * v + v ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hid : (u ^ 2 + u * v + v ^ 2) ^ 2 - (u + v) ^ 2 * (u ^ 2 + (5 / 4) * v ^ 2) =
        (1 / 4) * v ^ 2 * (3 * u + v) * (u - v) := by ring
    have hdiff : 0 ≤ (u ^ 2 + u * v + v ^ 2) ^ 2 - (u + v) ^ 2 * (u ^ 2 + (5 / 4) * v ^ 2) := by
      rw [hid]; positivity
    linarith
  calc (A - B) * Real.sqrt (A + (5 / 4) * B)
    _ = (u - v) * ((u + v) * Real.sqrt (u ^ 2 + (5 / 4) * v ^ 2)) := by
      rw [← Real.sq_sqrt (hB.trans hAB), ← Real.sq_sqrt hB]; ring
    _ ≤ (u - v) * (u ^ 2 + u * v + v ^ 2) := mul_le_mul_of_nonneg_left hquad hsub
    _ = u ^ 3 - v ^ 3 := by ring

private lemma quasiconcave_cubic_ge_of_endpoints {u₁ u u₂ B₀ C M : ℝ}
    (hu₁ : 0 < u₁) (hu₁u : u₁ ≤ u) (huu₂ : u ≤ u₂) (hM : 0 ≤ M)
    (h1 : M ≤ u₁ ^ 2 * (B₀ - C * u₁)) (h2 : M ≤ u₂ ^ 2 * (B₀ - C * u₂)) :
    M ≤ u ^ 2 * (B₀ - C * u) := by
  rcases eq_or_lt_of_le (hu₁u.trans huu₂) with h_eq | h_lt
  · obtain rfl : u = u₁ := le_antisymm (huu₂.trans h_eq.symm.le) hu₁u; exact h1
  · have hu₂ : 0 < u₂ := hu₁.trans h_lt
    have hid : u₁ ^ 2 * u₂ ^ 2 * (u₂ - u₁) * (u ^ 2 * (B₀ - C * u) - M) =
        u ^ 2 * u₂ ^ 2 * (u₂ - u) * (u₁ ^ 2 * (B₀ - C * u₁) - M) +
          u ^ 2 * u₁ ^ 2 * (u - u₁) * (u₂ ^ 2 * (B₀ - C * u₂) - M) +
          M * (u₂ - u₁) * (u - u₁) * (u₂ - u) * (u * (u₁ + u₂) + u₁ * u₂) := by ring
    have hpos_coef : 0 < u₁ ^ 2 * u₂ ^ 2 * (u₂ - u₁) := by
      have : 0 < u₂ - u₁ := sub_pos.mpr h_lt; positivity
    have hrhs_nonneg : 0 ≤ u₁ ^ 2 * u₂ ^ 2 * (u₂ - u₁) * (u ^ 2 * (B₀ - C * u) - M) := by
      rw [hid]
      have d1 := sub_nonneg.mpr huu₂; have d2 := sub_nonneg.mpr hu₁u
      have d3 := sub_nonneg.mpr h_lt.le; have d4 := sub_nonneg.mpr h1
      have d5 := sub_nonneg.mpr h2; have hu0 := hu₁.trans_le hu₁u; positivity
    linarith [nonneg_of_mul_nonneg_right hrhs_nonneg hpos_coef]

private lemma pade_cubic_bound {y r_inv : ℝ} (hy0 : 0 < y) (hy2 : y < 2)
    (hr1 : 1 ≤ r_inv) (hr2 : r_inv ≤ 2 / y) :
    let alo := (6 - 2 * y) / (6 + 4 * y + y ^ 2)
    0 < alo ∧ 0 < y - 1 + alo ∧ 0 ≤ 9 / 2 - (1 - alo + (5 / 4) * y) * r_inv ∧
      y * (1 - alo) ^ 3 ≤ (1 + alo) * (y - 1 + alo) ^ 2 *
        (r_inv ^ 2 * (9 / 2 - (1 - alo + (5 / 4) * y) * r_inv)) := by
  intro alo; let D := 6 + 4 * y + y ^ 2
  have hD_pos : 0 < D := by positivity
  have halo_def : alo = (6 - 2 * y) / D := rfl
  have halo_pos : 0 < alo := div_pos (by linarith) hD_pos
  have hzy : 0 < 2 - y := sub_pos.mpr hy2
  have hy1alo : y - 1 + alo = y ^ 2 * (3 + y) / D := by
    rw [halo_def]; dsimp only [D]; field_simp; ring
  have h1malo : 1 - alo = y * (6 + y) / D := by rw [halo_def]; dsimp only [D]; field_simp; ring
  have h1palo : 1 + alo = (12 + 2 * y + y ^ 2) / D := by
    rw [halo_def]; dsimp only [D]; field_simp; ring
  have hy1alo_pos : 0 < y - 1 + alo := by rw [hy1alo]; positivity
  let C := 1 - alo + (5 / 4) * y
  have hP1 : 4 * D * (6 + y) ^ 3 ≤
      (12 + 2 * y + y ^ 2) * (3 + y) ^ 2 * (108 + 18 * y - 6 * y ^ 2 - 5 * y ^ 3) := by
    have hid : (12 + 2 * y + y ^ 2) * (3 + y) ^ 2 * (108 + 18 * y - 6 * y ^ 2 - 5 * y ^ 3) -
        4 * D * (6 + y) ^ 3 = (6480 * (2 - y) ^ 7 + 56592 * y * (2 - y) ^ 6 +
        209520 * y ^ 2 * (2 - y) ^ 5 + 422592 * y ^ 3 * (2 - y) ^ 4 +
        492464 * y ^ 4 * (2 - y) ^ 3 + 317872 * y ^ 5 * (2 - y) ^ 2 +
        92368 * y ^ 6 * (2 - y) + 3136 * y ^ 7) / 128 := by dsimp only [D]; ring
    have hdiff : 0 ≤ (12 + 2 * y + y ^ 2) * (3 + y) ^ 2 *
        (108 + 18 * y - 6 * y ^ 2 - 5 * y ^ 3) - 4 * D * (6 + y) ^ 3 := by rw [hid]; positivity
    linarith
  have hP2 : y * D * (6 + y) ^ 3 ≤ 8 * (12 + 2 * y + y ^ 2) * (3 + y) ^ 3 := by
    have hid : 8 * (12 + 2 * y + y ^ 2) * (3 + y) ^ 3 - y * D * (6 + y) ^ 3 =
      (2592 * (2 - y) ^ 6 + 19008 * y * (2 - y) ^ 5 + 56160 * y ^ 2 * (2 - y) ^ 4 +
        84000 * y ^ 3 * (2 - y) ^ 3 + 64672 * y ^ 4 * (2 - y) ^ 2 +
        22048 * y ^ 5 * (2 - y) + 1568 * y ^ 6) / 64 := by dsimp only [D]; ring
    have hdiff : 0 ≤ 8 * (12 + 2 * y + y ^ 2) * (3 + y) ^ 3 - y * D * (6 + y) ^ 3 := by
      rw [hid]; positivity
    linarith
  let M_val := (6 + y) ^ 3 / ((12 + 2 * y + y ^ 2) * (3 + y) ^ 2)
  have hM_nonneg : 0 ≤ M_val := by positivity
  have hend1 : M_val ≤ 1 ^ 2 * (9 / 2 - C * 1) := by
    have h92 : 9 / 2 - C * 1 = (108 + 18 * y - 6 * y ^ 2 - 5 * y ^ 3) / (4 * D) := by
      dsimp only [C]; rw [halo_def]; dsimp only [D]; field_simp; ring
    rw [one_pow, one_mul, h92]; dsimp only [M_val]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hend2 : M_val ≤ (2 / y) ^ 2 * (9 / 2 - C * (2 / y)) := by
    have h92 : (2 / y) ^ 2 * (9 / 2 - C * (2 / y)) = 8 * (3 + y) / (y * D) := by
      dsimp only [C]; rw [halo_def]; dsimp only [D]; field_simp; ring
    rw [h92]; dsimp only [M_val]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hqc := quasiconcave_cubic_ge_of_endpoints zero_lt_one hr1 hr2 hM_nonneg hend1 hend2
  have hr_pos : 0 < r_inv := zero_lt_one.trans_le hr1
  have h92_nonneg : 0 ≤ 9 / 2 - C * r_inv :=
    nonneg_of_mul_nonneg_right (hM_nonneg.trans hqc) (by positivity : 0 < r_inv ^ 2)
  refine ⟨halo_pos, hy1alo_pos, h92_nonneg, ?_⟩
  change y * (1 - alo) ^ 3 ≤ (1 + alo) * (y - 1 + alo) ^ 2 * (r_inv ^ 2 * (9 / 2 - C * r_inv))
  rw [h1malo, h1palo, hy1alo]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hqc
    (by positivity : 0 ≤ ((12 + 2 * y + y ^ 2) / D) * (y ^ 2 * (3 + y) / D) ^ 2))
  apply le_of_eq; dsimp only [M_val]; field_simp

private lemma levelSet_algebraic_bound {q S : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hS0 : 0 < S) (hS2 : S < 2) (hx2 : (1 + Real.exp (-q * S)) / q < 2) :
    (2 / (3 * Real.sqrt ((1 + Real.exp (-q * S)) / q))) *
        Real.sqrt (2 - (1 + Real.exp (-q * S)) / q) ^ 3 ≤
      (2 / (3 * Real.sqrt S)) *
        (Real.sqrt (2 - (1 - Real.exp (-q * S)) / q) ^ 3 - Real.sqrt (2 - S) ^ 3) := by
  let y := q * S; have hy0 : 0 < y := mul_pos hq0 hS0; have hy2 : y < 2 := by nlinarith
  let a := Real.exp (-y); have ha0 : 0 < a := Real.exp_pos (-y)
  let r_inv := 1 / q; have hr_pos : 0 < r_inv := div_pos zero_lt_one hq0
  have hr1 : 1 ≤ r_inv := one_le_one_div hq0 hq1
  have hS_eq : S = r_inv * y := by dsimp only [r_inv, y]; field_simp
  have hr2 : r_inv ≤ 2 / y := (le_div_iff₀ hy0).mpr (by linarith [hS2, hS_eq])
  let x₁ := (1 - a) / q; let x₂ := (1 + a) / q
  have hx₁_eq : x₁ = r_inv * (1 - a) := by dsimp only [x₁, r_inv]; ring
  have hx₂_eq : x₂ = r_inv * (1 + a) := by dsimp only [x₂, r_inv]; ring
  have hx₂_pos : 0 < x₂ := div_pos (by linarith) hq0
  have hx₂_lt2 : x₂ < 2 := by simpa only [x₂, a, y, neg_mul] using hx2
  have hx₁_le_S : x₁ ≤ S := by
    rw [hx₁_eq, hS_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-y)]) hr_pos.le
  let A := 2 - x₁; let B := 2 - S
  have hdiff_cube := sqrt_cube_sub_sqrt_cube_ge (sub_pos.mpr hS2).le (sub_le_sub_left hx₁_le_S 2)
  suffices hmul : Real.sqrt S * Real.sqrt (2 - x₂) ^ 3 ≤
      Real.sqrt x₂ * ((A - B) * Real.sqrt (A + (5 / 4) * B)) by
    have htarget := hmul.trans (mul_le_mul_of_nonneg_left hdiff_cube (Real.sqrt_nonneg x₂))
    have hgoal : (2 / (3 * Real.sqrt x₂)) * Real.sqrt (2 - x₂) ^ 3 ≤
        (2 / (3 * Real.sqrt S)) * (Real.sqrt A ^ 3 - Real.sqrt B ^ 3) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀
        (by positivity : 0 < 3 * Real.sqrt x₂) (by positivity : 0 < 3 * Real.sqrt S)]; linarith
    simpa only [x₁, x₂, A, B, a, y, neg_mul] using hgoal
  obtain ⟨halo_pos, hy1alo_pos, h92_r_nonneg, hmain_alo⟩ := pade_cubic_bound hy0 hy2 hr1 hr2
  let alo := (6 - 2 * y) / (6 + 4 * y + y ^ 2); let C := 1 - alo + (5 / 4) * y
  change 0 < alo at halo_pos; change 0 < y - 1 + alo at hy1alo_pos
  change 0 ≤ 9 / 2 - C * r_inv at h92_r_nonneg
  change y * (1 - alo) ^ 3 ≤ (1 + alo) * (y - 1 + alo) ^ 2 * (r_inv ^ 2 * (9 / 2 - C * r_inv))
    at hmain_alo
  have ha_ge_alo : alo ≤ a := exp_neg_ge_pade hy0.le
  have h2mx₂_pos : 0 < 2 - x₂ := sub_pos.mpr hx₂_lt2
  have h2mx₂_le : 2 - x₂ ≤ 1 - alo := by
    rw [hx₂_eq]
    linarith [(add_le_add_right ha_ge_alo 1).trans
      ((one_mul (1 + a)).symm.le.trans (mul_le_mul_of_nonneg_right hr1 (by linarith)))]
  have hAB_comb_ge : 9 / 2 - C * r_inv ≤ A + (5 / 4) * B := by
    have hEq : A + (5 / 4) * B = 9 / 2 - (1 - a + (5 / 4) * y) * r_inv := by
      dsimp only [A, B]; rw [hx₁_eq, hS_eq]; ring
    rw [hEq]
    linarith [mul_le_mul_of_nonneg_right (show 1 - a + (5 / 4) * y ≤ C by dsimp only [C]; linarith)
      hr_pos.le]
  have hAB_comb_nonneg : 0 ≤ A + (5 / 4) * B := h92_r_nonneg.trans hAB_comb_ge
  have hAB_diff_ge : r_inv * (y - 1 + alo) ≤ A - B := by
    have hEq : A - B = r_inv * (y - 1 + a) := by dsimp only [A, B]; rw [hx₁_eq, hS_eq]; ring
    rw [hEq]; exact mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
  have hAB_diff_nonneg : 0 ≤ A - B := (mul_pos hr_pos hy1alo_pos).le.trans hAB_diff_ge
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hS0.le, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt h2mx₂_pos.le,
    mul_pow, mul_pow, Real.sq_sqrt hx₂_pos.le, Real.sq_sqrt hAB_comb_nonneg]
  calc S * (2 - x₂) ^ 3
    _ ≤ (r_inv * y) * (1 - alo) ^ 3 := by
      rw [hS_eq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2mx₂_pos.le h2mx₂_le 3)
        (mul_pos hr_pos hy0).le
    _ = r_inv * (y * (1 - alo) ^ 3) := by ring
    _ ≤ r_inv * ((1 + alo) * (y - 1 + alo) ^ 2 * (r_inv ^ 2 * (9 / 2 - C * r_inv))) :=
      mul_le_mul_of_nonneg_left hmain_alo hr_pos.le
    _ = (r_inv * (1 + alo)) * (r_inv * (y - 1 + alo)) ^ 2 * (9 / 2 - C * r_inv) := by ring
    _ ≤ x₂ * ((A - B) ^ 2 * (A + (5 / 4) * B)) := by
      have hx₂_ge : r_inv * (1 + alo) ≤ x₂ := by
        rw [hx₂_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
      have hsq_ge := pow_le_pow_left₀ (mul_pos hr_pos hy1alo_pos).le hAB_diff_ge 2
      have hp1 := mul_le_mul hx₂_ge hsq_ge (by positivity) hx₂_pos.le
      linarith [mul_le_mul hp1 hAB_comb_ge h92_r_nonneg (by positivity)]

private lemma hasDerivAt_neg_cos_half_cube (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(4 * Real.sqrt 2 / 3) * Real.cos (s / 2) ^ 3)
      (2 * Real.sqrt 2 * Real.cos (t / 2) ^ 2 * Real.sin (t / 2)) t :=
  ((((hasDerivAt_id' t).div_const 2).cos.pow 3).const_mul
    (-(4 * Real.sqrt 2 / 3))).congr_deriv (by simp; ring)

private lemma deriv_neg_cos_half_cube_eq_on_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    2 * Real.sqrt 2 * Real.cos (t / 2) ^ 2 * Real.sin (t / 2) =
      (1 + Real.cos t) * Real.sqrt (1 - Real.cos t) := by
  have hsin_nonneg : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
  have h2 := Real.cos_two_mul (t / 2); have hsq := Real.cos_sq_add_sin_sq (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h2
  have h1cos : 2 * Real.cos (t / 2) ^ 2 = 1 + Real.cos t := by linarith
  have h1mcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by linarith
  rw [h1mcos, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_sq hsin_nonneg, ← h1cos]; ring

private lemma cos_half_cube_arccos {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    (4 * Real.sqrt 2 / 3) * Real.cos (Real.arccos (1 - x) / 2) ^ 3 =
      (2 / 3) * Real.sqrt (2 - x) ^ 3 := by
  let t := Real.arccos (1 - x)
  have ht0 : 0 ≤ t := Real.arccos_nonneg (1 - x)
  have htpi : t ≤ Real.pi := Real.arccos_le_pi (1 - x)
  have hcos_nonneg : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcost : Real.cos t = 1 - x := Real.cos_arccos (by linarith) (by linarith)
  have h2 := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring, hcost] at h2
  have hsq : Real.cos (t / 2) ^ 2 = (2 - x) / 2 := by linarith
  have hcos_eq : Real.cos (t / 2) = Real.sqrt (2 - x) / Real.sqrt 2 := by
    rw [← Real.sqrt_div (by linarith), ← hsq, Real.sqrt_sq hcos_nonneg]
  change (4 * Real.sqrt 2 / 3) * Real.cos (t / 2) ^ 3 = (2 / 3) * Real.sqrt (2 - x) ^ 3
  have hs2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [Real.sq_sqrt (by positivity)]
  rw [hcos_eq, div_pow, hs2]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp; ring

private lemma setIntegral_one_add_cos_Icc_arccos_pi_le {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    (∫ t in Set.Icc (Real.arccos (1 - x)) Real.pi, (1 + Real.cos t)) ≤
      (2 / (3 * Real.sqrt x)) * Real.sqrt (2 - x) ^ 3 := by
  let t₂ := Real.arccos (1 - x)
  have ht₂_le : t₂ ≤ Real.pi := Real.arccos_le_pi (1 - x)
  have ht₂_nonneg : 0 ≤ t₂ := Real.arccos_nonneg (1 - x)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (μ := volume) ht₂_le]
  have hpoint : ∀ t ∈ Set.Icc t₂ Real.pi,
      1 + Real.cos t ≤
        (1 / Real.sqrt x) * (2 * Real.sqrt 2 * Real.cos (t / 2) ^ 2 * Real.sin (t / 2)) := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ht₂_nonneg.trans ht.1, ht.2⟩
    rw [deriv_neg_cos_half_cube_eq_on_Icc ht_Icc]
    have hcos_le := Real.strictAntiOn_cos.antitoneOn ⟨ht₂_nonneg, ht₂_le⟩ ht_Icc ht.1
    have hcost₂ : Real.cos t₂ = 1 - x := Real.cos_arccos (by linarith) (by linarith)
    have hdiv : 1 ≤ (1 / Real.sqrt x) * Real.sqrt (1 - Real.cos t) := by
      rw [one_div_mul_eq_div, one_le_div (Real.sqrt_pos.mpr hx0)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc 1 + Real.cos t = (1 + Real.cos t) * 1 := (mul_one _).symm
      _ ≤ (1 + Real.cos t) * ((1 / Real.sqrt x) * Real.sqrt (1 - Real.cos t)) :=
        mul_le_mul_of_nonneg_left hdiv (by linarith [Real.neg_one_le_cos t])
      _ = (1 / Real.sqrt x) * ((1 + Real.cos t) * Real.sqrt (1 - Real.cos t)) := by ring
  have hf_cont : Continuous (fun t : ℝ ↦ 1 + Real.cos t) := by fun_prop
  have hg_cont : Continuous (fun t : ℝ ↦
      (1 / Real.sqrt x) * (2 * Real.sqrt 2 * Real.cos (t / 2) ^ 2 * Real.sin (t / 2))) := by
    fun_prop
  have hmono := intervalIntegral.integral_mono_on ht₂_le
    (hf_cont.intervalIntegrable (μ := volume) _ _)
    (hg_cont.intervalIntegrable (μ := volume) _ _) hpoint
  rw [intervalIntegral.integral_const_mul] at hmono; refine hmono.trans_eq ?_
  have hd_cont : Continuous (fun t : ℝ ↦
      2 * Real.sqrt 2 * Real.cos (t / 2) ^ 2 * Real.sin (t / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₂) (b := Real.pi)
    (fun t _ ↦ hasDerivAt_neg_cos_half_cube t) (hd_cont.intervalIntegrable (μ := volume) _ _),
    Real.cos_pi_div_two]
  have hval := cos_half_cube_arccos hx0.le hx2.le; dsimp only [t₂] at *
  have hsub_eq : -(4 * Real.sqrt 2 / 3) * 0 ^ 3 -
      -(4 * Real.sqrt 2 / 3) * Real.cos (Real.arccos (1 - x) / 2) ^ 3 =
      (2 / 3) * Real.sqrt (2 - x) ^ 3 := by linarith [hval]
  rw [hsub_eq]; ring

private lemma setIntegral_one_add_cos_Ioc_arccos_ge {x₁ S : ℝ}
    (hx₁0 : 0 < x₁) (hx₁S : x₁ ≤ S) (hS2 : S < 2) :
    (2 / (3 * Real.sqrt S)) * (Real.sqrt (2 - x₁) ^ 3 - Real.sqrt (2 - S) ^ 3) ≤
      ∫ t in Set.Ioc (Real.arccos (1 - x₁)) (Real.arccos (1 - S)), (1 + Real.cos t) := by
  let t₁ := Real.arccos (1 - x₁); let tS := Real.arccos (1 - S)
  have ht₁_le_tS : t₁ ≤ tS := Real.antitone_arccos (by linarith)
  have ht₁_nonneg : 0 ≤ t₁ := Real.arccos_nonneg (1 - x₁)
  have htS_le_pi : tS ≤ Real.pi := Real.arccos_le_pi (1 - S)
  rw [← intervalIntegral.integral_of_le (μ := volume) ht₁_le_tS]
  have hS0 : 0 < S := hx₁0.trans_le hx₁S
  have hpoint : ∀ t ∈ Set.Icc t₁ tS,
      (1 / Real.sqrt S) * (2 * Real.sqrt 2 * Real.cos (t / 2) ^ 2 * Real.sin (t / 2)) ≤
        1 + Real.cos t := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) Real.pi := ⟨ht₁_nonneg.trans ht.1, ht.2.trans htS_le_pi⟩
    rw [deriv_neg_cos_half_cube_eq_on_Icc ht_Icc]
    have hcos_ge :=
      Real.strictAntiOn_cos.antitoneOn ht_Icc ⟨ht₁_nonneg.trans ht₁_le_tS, htS_le_pi⟩ ht.2
    have hcostS : Real.cos tS = 1 - S := Real.cos_arccos (by linarith) (by linarith)
    have hdiv : (1 / Real.sqrt S) * Real.sqrt (1 - Real.cos t) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr hS0)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc (1 / Real.sqrt S) * ((1 + Real.cos t) * Real.sqrt (1 - Real.cos t))
      _ = (1 + Real.cos t) * ((1 / Real.sqrt S) * Real.sqrt (1 - Real.cos t)) := by ring
      _ ≤ (1 + Real.cos t) * 1 :=
        mul_le_mul_of_nonneg_left hdiv (by linarith [Real.neg_one_le_cos t])
      _ = 1 + Real.cos t := mul_one _
  have hf_cont : Continuous (fun t : ℝ ↦
      (1 / Real.sqrt S) * (2 * Real.sqrt 2 * Real.cos (t / 2) ^ 2 * Real.sin (t / 2))) := by
    fun_prop
  have hg_cont : Continuous (fun t : ℝ ↦ 1 + Real.cos t) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on ht₁_le_tS
    (hf_cont.intervalIntegrable (μ := volume) _ _)
    (hg_cont.intervalIntegrable (μ := volume) _ _) hpoint
  rw [intervalIntegral.integral_const_mul] at hmono; refine le_trans ?_ hmono; apply le_of_eq
  have hd_cont : Continuous (fun t : ℝ ↦
      2 * Real.sqrt 2 * Real.cos (t / 2) ^ 2 * Real.sin (t / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₁) (b := tS)
    (fun t _ ↦ hasDerivAt_neg_cos_half_cube t) (hd_cont.intervalIntegrable (μ := volume) _ _)]
  have hv1 := cos_half_cube_arccos hx₁0.le (hx₁S.trans hS2.le)
  have hvS := cos_half_cube_arccos hS0.le hS2.le; dsimp only [t₁, tS] at *
  have hdiff_eq : -(4 * Real.sqrt 2 / 3) * Real.cos (Real.arccos (1 - S) / 2) ^ 3 -
      -(4 * Real.sqrt 2 / 3) * Real.cos (Real.arccos (1 - x₁) / 2) ^ 3 =
      (2 / 3) * (Real.sqrt (2 - x₁) ^ 3 - Real.sqrt (2 - S) ^ 3) := by linarith [hv1, hvS]
  rw [hdiff_eq]; ring

private lemma levelSet_integral_one_add_cos_le {q S : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hS0 : 0 < S) :
    (∫ t in {t ∈ Set.Icc (0 : ℝ) Real.pi | Real.exp (-q * S) ≤ |1 - q * (1 - Real.cos t)|},
        (1 + Real.cos t)) ≤
      ∫ t in {t ∈ Set.Icc (0 : ℝ) Real.pi | 1 - Real.cos t ≤ S}, (1 + Real.cos t) := by
  let a := Real.exp (-q * S); let x₁ := (1 - a) / q; let x₂ := (1 + a) / q
  have ha0 : 0 < a := Real.exp_pos (-q * S)
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hx₁0 : 0 < x₁ := div_pos (by linarith) hq0
  have hx₁_lt_x₂ : x₁ < x₂ := div_lt_div_of_pos_right (by linarith) hq0
  have hx₁S : x₁ ≤ S :=
    (div_le_iff₀ hq0).mpr (by linarith [Real.add_one_le_exp (-q * S)])
  let A₁ : Set ℝ := Set.Icc (0 : ℝ) Real.pi ∩ {t : ℝ | 1 - Real.cos t ≤ x₁}
  let A₂ : Set ℝ := Set.Icc (0 : ℝ) Real.pi ∩ {t : ℝ | x₂ ≤ 1 - Real.cos t}
  let B : Set ℝ := Set.Icc (0 : ℝ) Real.pi ∩ {t : ℝ | 1 - Real.cos t ≤ S}
  have hB_def : {t ∈ Set.Icc (0 : ℝ) Real.pi | 1 - Real.cos t ≤ S} = B := rfl
  have hA_eq : {t ∈ Set.Icc (0 : ℝ) Real.pi | a ≤ |1 - q * (1 - Real.cos t)|} = A₁ ∪ A₂ := by
    ext t; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, A₁, A₂, le_abs]
    exact ⟨fun ⟨ht, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨ht, (le_div_iff₀ hq0).mpr (by linarith)⟩)
      (fun h2 ↦ Or.inr ⟨ht, (div_le_iff₀ hq0).mpr (by linarith)⟩),
      fun h ↦ h.elim (fun ⟨ht, h1⟩ ↦ ⟨ht, Or.inl (by linarith [(le_div_iff₀ hq0).mp h1])⟩)
        (fun ⟨ht, h2⟩ ↦ ⟨ht, Or.inr (by linarith [(div_le_iff₀ hq0).mp h2])⟩)⟩
  have h1mcos_cont : Continuous (fun t : ℝ ↦ 1 - Real.cos t) := by fun_prop
  have hm_A₁ : MeasurableSet A₁ :=
    measurableSet_Icc.inter (isClosed_le h1mcos_cont continuous_const).measurableSet
  have hm_A₂ : MeasurableSet A₂ :=
    measurableSet_Icc.inter (isClosed_le continuous_const h1mcos_cont).measurableSet
  have hm_B : MeasurableSet B :=
    measurableSet_Icc.inter (isClosed_le h1mcos_cont continuous_const).measurableSet
  have hdisj_A : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
    simp only [A₁, A₂, mem_inter_iff, mem_ofPred_eq] at ht1 ht2; linarith [ht1.2, ht2.2, hx₁_lt_x₂]
  have hB_eq : B = A₁ ∪ (B \ A₁) :=
    (Set.union_sdiff_cancel (show A₁ ⊆ B from fun t ht ↦ ⟨ht.1, ht.2.trans hx₁S⟩)).symm
  have hf_int : IntegrableOn (fun t : ℝ ↦ 1 + Real.cos t) (Set.Icc (0 : ℝ) Real.pi) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  rw [hB_def]
  change (∫ t in {t ∈ Set.Icc (0 : ℝ) Real.pi | a ≤ |1 - q * (1 - Real.cos t)|},
      (1 + Real.cos t)) ≤ ∫ t in B, (1 + Real.cos t)
  rw [hA_eq, setIntegral_union hdisj_A hm_A₂
      (hf_int.mono_set fun _ h ↦ h.1) (hf_int.mono_set fun _ h ↦ h.1),
    hB_eq, setIntegral_union disjoint_sdiff_self_right (hm_B.diff hm_A₁)
      (hf_int.mono_set fun _ h ↦ h.1) (hf_int.mono_set fun _ h ↦ h.1.1)]
  suffices hrem : (∫ t in A₂, (1 + Real.cos t)) ≤ ∫ t in B \ A₁, (1 + Real.cos t) by linarith
  by_cases hx₂_ge : 2 ≤ x₂
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      simp only [A₂, mem_inter_iff, mem_ofPred_eq] at ht; linarith [Real.neg_one_le_cos t, ht.2]]
    exact setIntegral_nonneg (hm_B.diff hm_A₁) fun t _ ↦ by linarith [Real.neg_one_le_cos t]
  · push Not at hx₂_ge
    by_cases hS_ge : 2 ≤ S
    · refine setIntegral_mono_set (hf_int.mono_set fun _ h ↦ h.1.1)
        (ae_of_all _ fun t ↦ by simp only [Pi.zero_apply]; linarith [Real.neg_one_le_cos t])
        (Filter.Eventually.of_forall fun t ht ↦ ?_)
      simp only [A₁, A₂, B, mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_and, not_le] at ht ⊢
      exact ⟨⟨ht.1, by linarith [Real.neg_one_le_cos t]⟩, fun _ ↦ by linarith [ht.2, hx₁_lt_x₂]⟩
    · push Not at hS_ge
      have hA₂_eq : A₂ = Set.Icc (Real.arccos (1 - x₂)) Real.pi := by
        ext t; simp only [A₂, mem_inter_iff, mem_ofPred_eq, mem_Icc]
        refine ⟨fun ⟨⟨ht0, htpi⟩, hx⟩ ↦ ⟨?_, htpi⟩, fun ⟨ht1, htpi⟩ ↦ ?_⟩
        · have h1 := Real.antitone_arccos (show Real.cos t ≤ 1 - x₂ by linarith)
          rwa [Real.arccos_cos ht0 htpi] at h1
        · have ht0 := (Real.arccos_nonneg (1 - x₂)).trans ht1
          have hcos := Real.strictAntiOn_cos.antitoneOn
            ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨ht0, htpi⟩ ht1
          rw [Real.cos_arccos (by linarith) (by linarith)] at hcos; exact ⟨⟨ht0, htpi⟩, by linarith⟩
      have hBA₁_eq : B \ A₁ = Set.Ioc (Real.arccos (1 - x₁)) (Real.arccos (1 - S)) := by
        ext t
        simp only [B, A₁, mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ioc, not_and,
          not_le]
        refine ⟨fun ⟨⟨⟨ht0, htpi⟩, hS⟩, hnot⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ?_⟩
        · have hx1_lt := hnot ⟨ht0, htpi⟩
          have hstrict := Real.strictAntiOn_arccos
            ⟨by linarith [Real.neg_one_le_cos t], Real.cos_le_one t⟩
            ⟨by linarith, by linarith⟩ (show Real.cos t < 1 - x₁ by linarith)
          have hant := Real.antitone_arccos (show 1 - S ≤ Real.cos t by linarith)
          rw [Real.arccos_cos ht0 htpi] at hstrict hant; exact ⟨hstrict, hant⟩
        · have ht0 := (Real.arccos_nonneg (1 - x₁)).trans ht1.le
          have htpi := ht2.trans (Real.arccos_le_pi (1 - S))
          refine ⟨⟨⟨ht0, htpi⟩, ?_⟩, fun _ ↦ ?_⟩
          · have hcos := Real.strictAntiOn_cos.antitoneOn
              ⟨ht0, htpi⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ht2
            rw [Real.cos_arccos (by linarith) (by linarith)] at hcos; linarith
          · have hcos := Real.strictAntiOn_cos
              ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨ht0, htpi⟩ ht1
            rw [Real.cos_arccos (by linarith) (by linarith)] at hcos; linarith
      rw [hA₂_eq, hBA₁_eq]
      exact (setIntegral_one_add_cos_Icc_arccos_pi_le (div_pos (by linarith) hq0) hx₂_ge).trans
        ((levelSet_algebraic_bound hq0 hq1 hS0 hS_ge hx₂_ge).trans
          (setIntegral_one_add_cos_Ioc_arccos_ge hx₁0 hx₁S hS_ge))

private lemma setIntegral_Ioi_ite_le_exp {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) :
    (∫ S in Set.Ioi (0 : ℝ), if c ≤ S then R * Real.exp (-R * S) else 0) = Real.exp (-R * c) := by
  have hind : ∀ S ∈ Set.Ioi (0 : ℝ), (if c ≤ S then R * Real.exp (-R * S) else 0) =
      (Set.Ici c).indicator (fun s ↦ R * Real.exp (-R * s)) S := fun S _ ↦ by
    split_ifs with hS
    · exact (Set.indicator_of_mem (show S ∈ Set.Ici c from hS)
        (fun s : ℝ ↦ R * Real.exp (-R * s))).symm
    · exact (Set.indicator_of_notMem (show S ∉ Set.Ici c from hS)
        (fun s : ℝ ↦ R * Real.exp (-R * s))).symm
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ici]
  have hinter_int : (∫ S in Set.Ioi (0 : ℝ) ∩ Set.Ici c, R * Real.exp (-R * S)) =
      ∫ S in Set.Ioi c, R * Real.exp (-R * S) := by
    by_cases hc0 : c = 0
    · subst hc0; rw [show Set.Ioi (0 : ℝ) ∩ Set.Ici 0 = Set.Ioi 0 by ext x; simp]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [show Set.Ioi (0 : ℝ) ∩ Set.Ici c = Set.Ici c by
          ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ici]
          exact ⟨And.right, fun hx ↦ ⟨hc_pos.trans_le hx, hx⟩⟩,
        MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [hinter_int, integral_const_mul, integral_exp_mul_Ioi (by linarith : -R < 0) c]
  have hR_ne : R ≠ 0 := hR.ne'; field_simp

private lemma layerCake_rpow_eq_setIntegral_Ioi {b q R : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hq0 : 0 < q) (hR : 0 < R) :
    b ^ (R / q) =
      ∫ S in Set.Ioi (0 : ℝ), if Real.exp (-q * S) ≤ b then R * Real.exp (-R * S) else 0 := by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · rw [Real.zero_rpow (div_pos hR hq0).ne']
    exact (setIntegral_eq_zero_of_forall_eq_zero fun S _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Real.exp_pos _))).symm
  · let c := -Real.log b / q
    have hc_nonneg : 0 ≤ c := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hb0 hb1)) hq0.le
    have hcongr : ∀ S ∈ Set.Ioi (0 : ℝ),
        (if Real.exp (-q * S) ≤ b then R * Real.exp (-R * S) else 0) =
          if c ≤ S then R * Real.exp (-R * S) else 0 := fun S _ ↦ by
      have hiff : Real.exp (-q * S) ≤ b ↔ c ≤ S := by
        rw [← Real.log_le_log_iff (Real.exp_pos _) hb_pos, Real.log_exp]
        dsimp only [c]; rw [div_le_iff₀ hq0]; constructor <;> intro h <;> linarith
      by_cases hS : c ≤ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hS) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hS h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hS,
          ite_eq_right_iff.mpr fun h ↦ absurd h hS]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_Ioi_ite_le_exp hc_nonneg hR, Real.rpow_def_of_pos hb_pos]
    congr 1; dsimp only [c]; field_simp

/-- Mattner–Roos single-variable integral comparison on `[0, π]` bounding
`∫ (1 + cos t) |1 - q (1 - cos t)| ^ (R / q)` by `∫ (1 + cos t) exp (-R (1 - cos t))`. -/
theorem setIntegral_Icc_one_add_cos_mul_abs_rpow_le {q R : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hR : 0 < R) :
    (∫ t in Set.Icc (0 : ℝ) Real.pi, (1 + Real.cos t) * |1 - q * (1 - Real.cos t)| ^ (R / q)) ≤
      ∫ t in Set.Icc (0 : ℝ) Real.pi, (1 + Real.cos t) * Real.exp (-R * (1 - Real.cos t)) := by
  let μI := volume.restrict (Set.Icc (0 : ℝ) Real.pi); let μS := volume.restrict (Set.Ioi (0 : ℝ))
  let D : ℝ × ℝ → ℝ := fun p ↦ (1 + Real.cos p.1) * (R * Real.exp (-R * p.2))
  have hf_int : Integrable (fun t : ℝ ↦ 1 + Real.cos t) μI :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have hD_int := hf_int.mul_prod ((integrableOn_exp_mul_Ioi (by linarith : -R < 0) 0).const_mul R)
  let E₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | Real.exp (-q * p.2) ≤ |1 - q * (1 - Real.cos p.1)|}
  let E₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 - Real.cos p.1 ≤ p.2}
  have hK₁_int : Integrable (E₁.indicator D) (μI.prod μS) :=
    hD_int.indicator (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hK₂_int : Integrable (E₂.indicator D) (μI.prod μS) :=
    hD_int.indicator (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hlhs_eq : (∫ t in Set.Icc (0 : ℝ) Real.pi,
      (1 + Real.cos t) * |1 - q * (1 - Real.cos t)| ^ (R / q)) =
      ∫ t, ∫ S, E₁.indicator D (t, S) ∂μS ∂μI := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    have hb1 : |1 - q * (1 - Real.cos t)| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t],
        by nlinarith [Real.neg_one_le_cos t, Real.cos_le_one t]⟩
    rw [layerCake_rpow_eq_setIntegral_Ioi (abs_nonneg _) hb1 hq0 hR]
    change (1 + Real.cos t) * (∫ S in Set.Ioi (0 : ℝ),
      if Real.exp (-q * S) ≤ |1 - q * (1 - Real.cos t)| then R * Real.exp (-R * S) else 0) =
      ∫ S in Set.Ioi (0 : ℝ), E₁.indicator D (t, S)
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun S _ ↦ ?_
    split_ifs with hmem
    · rw [Set.indicator_of_mem (show (t, S) ∈ E₁ from hmem)]
    · rw [Set.indicator_of_notMem (show (t, S) ∉ E₁ from hmem), mul_zero]
  have hrhs_eq : (∫ t in Set.Icc (0 : ℝ) Real.pi,
      (1 + Real.cos t) * Real.exp (-R * (1 - Real.cos t))) =
      ∫ t, ∫ S, E₂.indicator D (t, S) ∂μS ∂μI := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [← setIntegral_Ioi_ite_le_exp (by linarith [Real.cos_le_one t]) hR]
    change (1 + Real.cos t) *
        (∫ S in Set.Ioi (0 : ℝ), if 1 - Real.cos t ≤ S then R * Real.exp (-R * S) else 0) =
      ∫ S in Set.Ioi (0 : ℝ), E₂.indicator D (t, S)
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun S _ ↦ ?_
    split_ifs with hmem
    · rw [Set.indicator_of_mem (show (t, S) ∈ E₂ from hmem)]
    · rw [Set.indicator_of_notMem (show (t, S) ∉ E₂ from hmem), mul_zero]
  rw [hlhs_eq, MeasureTheory.integral_integral_swap (f := fun t S ↦ E₁.indicator D (t, S)) hK₁_int,
    hrhs_eq, MeasureTheory.integral_integral_swap (f := fun t S ↦ E₂.indicator D (t, S)) hK₂_int]
  change (∫ S in Set.Ioi (0 : ℝ), ∫ t, E₁.indicator D (t, S) ∂μI) ≤
    ∫ S in Set.Ioi (0 : ℝ), ∫ t, E₂.indicator D (t, S) ∂μI
  refine setIntegral_mono_on hK₁_int.integral_prod_right hK₂_int.integral_prod_right
    measurableSet_Ioi fun S hS ↦ ?_
  have hslice : ∀ (E : Set (ℝ × ℝ)) (F : Set ℝ), MeasurableSet F →
      (∀ t, (t, S) ∈ E ↔ t ∈ F) →
      (∫ t, E.indicator D (t, S) ∂μI) = (R * Real.exp (-R * S)) *
        ∫ t in {t ∈ Set.Icc (0 : ℝ) Real.pi | t ∈ F}, (1 + Real.cos t) := by
    intro E F hmF hiff
    have heqF : (fun t : ℝ ↦ E.indicator D (t, S)) =
        fun t : ℝ ↦ (R * Real.exp (-R * S)) * F.indicator (fun u ↦ 1 + Real.cos u) t := by
      ext t; by_cases ht : t ∈ F
      · rw [Set.indicator_of_mem ((hiff t).mpr ht), Set.indicator_of_mem ht]; dsimp only [D]; ring
      · rw [Set.indicator_of_notMem (mt (hiff t).mp ht), Set.indicator_of_notMem ht, mul_zero]
    change (∫ t in Set.Icc (0 : ℝ) Real.pi, E.indicator D (t, S)) = _
    rw [heqF, integral_const_mul, setIntegral_indicator hmF]; congr 1
  rw [hslice E₁ {t | Real.exp (-q * S) ≤ |1 - q * (1 - Real.cos t)|}
      (isClosed_le continuous_const (by fun_prop)).measurableSet (fun _ ↦ Iff.rfl),
    hslice E₂ {t | 1 - Real.cos t ≤ S}
      (isClosed_le (by fun_prop : Continuous fun t : ℝ ↦ 1 - Real.cos t)
        continuous_const).measurableSet (fun _ ↦ Iff.rfl)]
  exact mul_le_mul_of_nonneg_left (levelSet_integral_one_add_cos_le hq0 hq1 hS) (by positivity)


end Papers.arxiv_2201_09861
