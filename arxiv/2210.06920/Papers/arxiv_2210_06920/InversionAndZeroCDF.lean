module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density and distribution function of a strictly stable law in the vicinity of
   zero", arXiv:2210.06920 (v1), https://arxiv.org/abs/2210.06920, DOI:
   https://doi.org/10.3390/math10203861. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06920.Defs

import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Fourier Inversion Formulas, Cauchy Specializations, and Values at Zero

Formalizes the Fourier inversion identities (`eq:InverseFormula`), the asymmetric Cauchy density
and cumulative distribution function at `α = 1` (`eq:gx_a1`, `eq:Gx_a1`), the density at zero
`g(0, α, θ)`, and the cumulative distribution function at zero `G(0, α, θ) = (1 - θ) / 2`
(`eq:G_x=0`) for strictly stable laws in Zolotarev's parameterization "C".

## Main declarations

* `Papers.arxiv_2210_06920.integrable_exp_mul_strictlyStableCF`: integrability of the Fourier
  inversion integrand `t ↦ exp (-i t x) ĝ(t, α, θ, 1)`.
* `Papers.arxiv_2210_06920.strictlyStablePDF_eq_fourier_inversion`: two-sided Fourier inversion
  formula for `g(x, α, θ)`.
* `Papers.arxiv_2210_06920.strictlyStablePDF_eq_halfline_neg_theta`,
  `Papers.arxiv_2210_06920.strictlyStablePDF_eq_halfline_pos_theta`: half-line real-part
  inversion formulas (`eq:InverseFormula`).
* `Papers.arxiv_2210_06920.strictlyStablePDF_one`,
  `Papers.arxiv_2210_06920.strictlyStableCDF_one`: Cauchy density and CDF at `α = 1` (`eq:gx_a1`,
  `eq:Gx_a1`).
* `Papers.arxiv_2210_06920.strictlyStablePDF_zero`: exact value `g(0, α, θ)`.
* `Papers.arxiv_2210_06920.strictlyStableCDF_zero`: exact value `G(0, α, θ) = (1 - θ) / 2`
  (`eq:G_x=0`).

## Source correspondence

* `SLAsymptotics_v3_eng.tex` (`arXiv:2210.06920v1`):
  - Lemma `\label{eq:InverseFormula}` (lines 41–50): `integrable_exp_mul_strictlyStableCF`,
    `strictlyStablePDF_eq_fourier_inversion`, `strictlyStablePDF_eq_halfline_neg_theta`,
    `strictlyStablePDF_eq_halfline_pos_theta`.
  - Section 2 (`\label{eq:gx_a1}`, lines 62–80): `strictlyStablePDF_one`,
    `strictlyStableCDF_one`, `strictlyStablePDF_zero`.
  - Eq. `\label{eq:G_x=0}` (lines 81–84): `strictlyStableCDF_zero`.

## Formalization Notes

* The Fourier inversion formulas, Cauchy density/CDF formulas, and `strictlyStablePDF_zero`
  are established in the nondegenerate regime `¬(α = 1 ∧ |θ| = 1)`; at `α = 1, θ = ±1`,
  `strictlyStableMeasure 1 (±1) 1` is `Measure.dirac (±1)`, whereas `strictlyStableCDF_zero`
  (`G(0, α, θ) = (1 - θ) / 2`) holds for all admissible `(α, θ)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2210_06920

private lemma complex_integral_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

/-! ### Fourier Inversion Formulas -/

/-- Integrability of the Fourier inversion integrand `t ↦ exp (-i t x) ĝ(t, α, θ, 1)` for
nondegenerate admissible parameters. -/
theorem integrable_exp_mul_strictlyStableCF {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (x : ℝ) :
    Integrable (fun t : ℝ ↦
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α θ 1) := by
  have hcf : Integrable (charFun (strictlyStableMeasure α θ 1)) := by
    rw [strictlyStableMeasure_def]
    exact TauCeti.Probability.integrable_charFun_stableMeasure α (cParamSkew α θ)
      (cParamScale_pos h hdeg one_pos) (cParamLoc α θ 1)
  have hmul := (Measure.integrable_cexp_mul_charFun_iff (μ := strictlyStableMeasure α θ 1) x).2 hcf
  refine hmul.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [charFun_strictlyStableMeasure h one_pos t]
  congr 2
  ring

/-- Two-sided Fourier inversion formula for the strictly stable density `g(x, α, θ)`,
together with integrability of the inversion integrand. -/
theorem strictlyStablePDF_eq_fourier_inversion {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (x : ℝ) :
    Integrable (fun t : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α θ 1) ∧
      strictlyStablePDF α θ x =
        (2 * π)⁻¹ *
          (∫ t : ℝ,
            Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α θ 1).re := by
  refine ⟨integrable_exp_mul_strictlyStableCF h hdeg x, ?_⟩
  rw [strictlyStablePDF_def, TauCeti.Probability.stablePDFReal_def,
    ← strictlyStableMeasure_def, Measure.charFunDensity_def]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [charFun_strictlyStableMeasure h one_pos t]
  congr 2
  ring

private lemma integral_re_eq_two_mul_Ioi {f : ℝ → ℂ} (hf : Integrable f)
    (hsymm : ∀ t : ℝ, (f (-t)).re = (f t).re) :
    (∫ t : ℝ, f t).re = 2 * (∫ t in Ioi (0 : ℝ), f t).re := by
  have hsplit : (∫ t : ℝ, f t) = (∫ t in Iic (0 : ℝ), f t) + (∫ t in Ioi (0 : ℝ), f t) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf.integrableOn hf.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hneg : (∫ t in Iic (0 : ℝ), f t) = ∫ t in Ioi (0 : ℝ), f (-t) := by
    have h1 := (integral_comp_neg_Ioi (0 : ℝ) f).symm
    rwa [neg_zero] at h1
  have hfn : IntegrableOn (fun t : ℝ ↦ f (-t)) (Ioi (0 : ℝ)) := by
    have h1 : Integrable (fun t : ℝ ↦ f (-t)) := hf.comp_neg
    exact h1.integrableOn
  rw [hsplit, hneg, Complex.add_re,
    complex_integral_re hfn, complex_integral_re hf.integrableOn]
  have hcongr : (∫ t in Ioi (0 : ℝ), (f (-t)).re) = ∫ t in Ioi (0 : ℝ), (f t).re :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hsymm t
  rw [hcongr]
  ring

/-- Second half-line Fourier inversion formula in `\label{eq:InverseFormula}`. -/
theorem strictlyStablePDF_eq_halfline_pos_theta {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (x : ℝ) :
    strictlyStablePDF α θ x =
      π⁻¹ *
        (∫ t in Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α θ 1).re := by
  obtain ⟨hf, hinv⟩ := strictlyStablePDF_eq_fourier_inversion h hdeg x
  rw [hinv]
  have hre := integral_re_eq_two_mul_Ioi hf fun t ↦ by
    have hconj :
        Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) * (x : ℂ)) * strictlyStableCF (-t) α θ 1 =
          starRingEnd ℂ
            (Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α θ 1) := by
      rw [strictlyStableCF_neg_t, map_mul, ← Complex.exp_conj]
      congr 2
      simp only [Complex.ofReal_neg, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj, Complex.conj_re]
  rw [hre]
  have hpi : (2 * π)⁻¹ * 2 = π⁻¹ := by
    field_simp [Real.pi_ne_zero]
  linear_combination
    (∫ t in Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α θ 1).re * hpi

/-- First half-line Fourier inversion formula in `\label{eq:InverseFormula}`. -/
theorem strictlyStablePDF_eq_halfline_neg_theta {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (x : ℝ) :
    strictlyStablePDF α θ x =
      π⁻¹ *
        (∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α (-θ) 1).re := by
  rw [strictlyStablePDF_eq_halfline_pos_theta h hdeg x]
  congr 1
  have hcongr :
      (∫ t in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α (-θ) 1) =
      ∫ t in Ioi (0 : ℝ),
        starRingEnd ℂ
          (Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α θ 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [strictlyStableCF_neg_theta, map_mul, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hcongr, integral_conj, Complex.conj_re]

/-! ### Asymmetric Cauchy Specializations at `α = 1` -/

private lemma isAdmissibleParam_one {θ : ℝ} (hθ_gt : -1 < θ) (hθ_lt : θ < 1) :
    IsAdmissibleParam 1 θ := by
  rw [isAdmissibleParam_iff]
  refine ⟨zero_lt_one, one_le_two, ?_⟩
  norm_num [abs_le]
  exact ⟨hθ_gt.le, hθ_lt.le⟩

private lemma nondeg_one {θ : ℝ} (hθ_gt : -1 < θ) (hθ_lt : θ < 1) :
    ¬((1 : ℝ) = 1 ∧ |θ| = 1) := by
  rintro ⟨_, habs⟩
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with rfl | rfl <;> linarith

/-- Asymmetric Cauchy probability density at `α = 1`. -/
theorem strictlyStablePDF_one {θ : ℝ} (hθ_gt : -1 < θ) (hθ_lt : θ < 1) (x : ℝ) :
    strictlyStablePDF 1 θ x =
      Real.cos (π * θ / 2) / (π * (x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1)) := by
  have hadm := isAdmissibleParam_one hθ_gt hθ_lt
  have hdeg := nondeg_one hθ_gt hθ_lt
  rw [strictlyStablePDF_eq_halfline_neg_theta hadm hdeg x]
  let c : ℂ := Complex.I * (x : ℂ) - Complex.exp (Complex.I * ((π / 2 * θ : ℝ) : ℂ))
  have hc_re : c.re < 0 := by
    have hcos : 0 < Real.cos (π / 2 * 1 * θ) := hadm.cos_pi_half_mul_pos hdeg
    rw [mul_one] at hcos
    have hre : c.re = -Real.cos (π / 2 * θ) := by
      dsimp only [c]
      rw [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, show Complex.I * ((π / 2 * θ : ℝ) : ℂ) =
          ((π / 2 * θ : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith
  have hint :
      (∫ t in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t 1 (-θ) 1) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (c * (t : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [strictlyStableCF_pos_t ht 1 (-θ) 1, ← Complex.exp_add]
    congr 1
    dsimp only [c]
    simp only [Real.rpow_one, Complex.ofReal_one]
    have hexp_eq :
        Complex.exp (-Complex.I * ((π / 2 * 1 * -θ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((π / 2 * θ : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [hexp_eq]
    ring
  rw [hint, integral_exp_mul_complex_Ioi hc_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div]
  have hnegc :
      -c = (Real.cos (π / 2 * θ) : ℂ) + ((Real.sin (π / 2 * θ) - x : ℝ) : ℂ) * Complex.I := by
    dsimp only [c]
    rw [show Complex.I * ((π / 2 * θ : ℝ) : ℂ) = ((π / 2 * θ : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [← inv_neg, hnegc]
  set a : ℝ := Real.cos (π / 2 * θ)
  set b : ℝ := Real.sin (π / 2 * θ) - x
  have hinv_re : (((a : ℂ) + (b : ℂ) * Complex.I)⁻¹).re = a / (a ^ 2 + b ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, sub_self, add_zero, mul_one,
      zero_add, sq]
  rw [hinv_re]
  have harg : π / 2 * θ = π * θ / 2 := by ring
  have hdenom : a ^ 2 + b ^ 2 = x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1 := by
    dsimp only [a, b]
    rw [harg]
    calc
      Real.cos (π * θ / 2) ^ 2 + (Real.sin (π * θ / 2) - x) ^ 2
          = x ^ 2 - 2 * x * Real.sin (π * θ / 2) +
              (Real.sin (π * θ / 2) ^ 2 + Real.cos (π * θ / 2) ^ 2) := by ring
      _ = x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1 := by rw [Real.sin_sq_add_cos_sq]
  have ha_eq : a = Real.cos (π * θ / 2) := by
    dsimp only [a]; rw [harg]
  have hden_pos : 0 < x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1 := by
    rw [← hdenom]
    have ha_pos : 0 < a := by
      dsimp only [a]
      simpa using hadm.cos_pi_half_mul_pos hdeg
    positivity
  rw [hdenom, ha_eq]
  field_simp [Real.pi_ne_zero, hden_pos.ne']

/-- Asymmetric Cauchy cumulative distribution function at `α = 1`. -/
theorem strictlyStableCDF_one {θ : ℝ} (hθ_gt : -1 < θ) (hθ_lt : θ < 1) (x : ℝ) :
    strictlyStableCDF 1 θ x =
      1 / 2 + π⁻¹ * Real.arctan ((x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)) := by
  have hadm := isAdmissibleParam_one hθ_gt hθ_lt
  have hdeg := nondeg_one hθ_gt hθ_lt
  have hcos : 0 < Real.cos (π / 2 * θ) := by
    simpa using hadm.cos_pi_half_mul_pos hdeg
  let γ : ℝ≥0 := Real.toNNReal (Real.cos (π / 2 * θ))
  have hγ_ne : γ ≠ 0 := (Real.toNNReal_pos.mpr hcos).ne'
  have hγ_coe : (γ : ℝ) = Real.cos (π / 2 * θ) := Real.coe_toNNReal _ hcos.le
  rw [strictlyStableCDF_def, strictlyStableMeasure_one, one_mul, one_mul,
    TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero _ hγ_ne x, hγ_coe]
  ring

/-! ### Density and Cumulative Distribution Function at Zero -/

/-- Exact value of the strictly stable density at `x = 0`:
`g(0, α, θ) = π⁻¹ cos(π θ / 2) Γ(1 / α + 1)`. -/
theorem strictlyStablePDF_zero {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) :
    strictlyStablePDF α θ 0 = π⁻¹ * Real.cos (π * θ / 2) * Real.Gamma (1 / α + 1) := by
  rw [strictlyStablePDF_eq_halfline_neg_theta h hdeg 0]
  have hα := h.alpha_pos
  have hαne := h.alpha_ne_zero
  let z : ℂ := Complex.exp (Complex.I * ((π / 2 * α * θ : ℝ) : ℂ))
  have hzre : 0 < z.re := by
    have hcos := h.cos_pi_half_mul_pos hdeg
    have hre : z.re = Real.cos (π / 2 * α * θ) := by
      dsimp only [z]
      rw [show Complex.I * ((π / 2 * α * θ : ℝ) : ℂ) =
        ((π / 2 * α * θ : ℝ) : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.add_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rwa [hre]
  have hsubst :
      (∫ t in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (t : ℂ) * ((0 : ℝ) : ℂ)) * strictlyStableCF t α (-θ) 1) =
      ((α⁻¹ : ℝ) : ℂ) *
        ∫ u in Ioi (0 : ℝ), Complex.exp (-(z * (u : ℂ))) * ((u ^ (α⁻¹ - 1) : ℝ) : ℂ) := by
    let φ : ℝ → ℝ := fun u ↦ u ^ α⁻¹
    have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun u hu v hv huv ↦ by
      have hu' : (φ u) ^ α = u := Real.rpow_inv_rpow (le_of_lt hu) hαne
      have hv' : (φ v) ^ α = v := Real.rpow_inv_rpow (le_of_lt hv) hαne
      rw [← hu', ← hv', huv]
    have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (α⁻¹ * u ^ (α⁻¹ - 1)) (Ioi (0 : ℝ)) u :=
      fun u (hu : 0 < u) ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).hasDerivWithinAt
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext t
      simp only [mem_image, mem_Ioi, φ]
      refine ⟨?_, fun ht ↦ ⟨t ^ α, Real.rpow_pos_of_pos ht α, Real.rpow_rpow_inv ht.le hαne⟩⟩
      rintro ⟨u, hu, rfl⟩
      exact Real.rpow_pos_of_pos hu _
    let g : ℝ → ℂ := fun t ↦
      Complex.exp (Complex.I * (t : ℂ) * ((0 : ℝ) : ℂ)) * strictlyStableCF t α (-θ) 1
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj g
    rw [hφ_img] at himg
    rw [himg, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hφ_pos : 0 < φ u := Real.rpow_pos_of_pos hu _
    have habs : |α⁻¹ * u ^ (α⁻¹ - 1)| = α⁻¹ * u ^ (α⁻¹ - 1) :=
      abs_of_pos (mul_pos (inv_pos.mpr hα) (Real.rpow_pos_of_pos hu _))
    rw [habs, Complex.real_smul]
    dsimp only [g, φ]
    rw [strictlyStableCF_pos_t hφ_pos α (-θ) 1, Real.rpow_inv_rpow hu.le hαne]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_one]
    have hexp :
        Complex.exp (-1 * (u : ℂ) * Complex.exp (-Complex.I * ((π / 2 * α * -θ : ℝ) : ℂ))) =
          Complex.exp (-(z * (u : ℂ))) := by
      congr 1
      have hz_eq : Complex.exp (-Complex.I * ((π / 2 * α * -θ : ℝ) : ℂ)) = z := by
        dsimp only [z]
        congr 1
        push_cast
        ring
      rw [hz_eq]
      ring
    rw [hexp, Complex.ofReal_mul]
    ring
  rw [hsubst, Complex.integral_exp_neg_mul_rpow_eq (inv_pos.mpr hα) hzre]
  have hab := abs_lt.mp (h.abs_pi_half_mul_lt hdeg)
  have hlog : Complex.log z = Complex.I * ((π / 2 * α * θ : ℝ) : ℂ) := by
    dsimp only [z]
    rw [show Complex.I * ((π / 2 * α * θ : ℝ) : ℂ) = ((π / 2 * α * θ : ℝ) : ℂ) * Complex.I by ring]
    exact Complex.log_exp (by simp; linarith [pi_pos]) (by simp; linarith [pi_pos])
  rw [hlog]
  have harg : -((α⁻¹ : ℝ) : ℂ) * (Complex.I * ((π / 2 * α * θ : ℝ) : ℂ)) =
      ((-(π * θ / 2) : ℝ) : ℂ) * Complex.I := by
    have hreal : -(α⁻¹ * (π / 2 * α * θ)) = -(π * θ / 2) := by
      field_simp [hαne]
    calc
      -((α⁻¹ : ℝ) : ℂ) * (Complex.I * ((π / 2 * α * θ : ℝ) : ℂ))
          = ((-(α⁻¹ * (π / 2 * α * θ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = ((-(π * θ / 2) : ℝ) : ℂ) * Complex.I := by rw [hreal]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg]
  have hre_prod :
      (((α⁻¹ : ℝ) : ℂ) *
        ((((Real.cos (π * θ / 2) : ℝ) : ℂ) +
          ((Real.sin (-(π * θ / 2)) : ℝ) : ℂ) * Complex.I) *
        (Real.Gamma α⁻¹ : ℂ))).re =
      α⁻¹ * Real.cos (π * θ / 2) * Real.Gamma α⁻¹ := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, sub_self, add_zero, zero_mul, sub_zero,
      mul_one, zero_add]
    ring
  rw [hre_prod]
  have hgam : α⁻¹ * Real.Gamma α⁻¹ = Real.Gamma (1 / α + 1) := by
    rw [one_div, Real.Gamma_add_one (inv_ne_zero hαne)]
  calc
    π⁻¹ * (α⁻¹ * Real.cos (π * θ / 2) * Real.Gamma α⁻¹)
        = π⁻¹ * Real.cos (π * θ / 2) * (α⁻¹ * Real.Gamma α⁻¹) := by ring
    _ = π⁻¹ * Real.cos (π * θ / 2) * Real.Gamma (1 / α + 1) := by rw [hgam]

/-! ### Abel Regularization and CDF at Zero -/

private lemma frullani_exp_sin_div {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.sin (b * u) / u = Real.arctan (b / a) := by
  let F : ℝ → ℝ := fun β ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.sin (β * u) / u
  let G : ℝ → ℝ := fun β ↦ Real.arctan (β / a)
  have hmeas : ∀ β : ℝ,
      AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (-a * u) * Real.sin (β * u) / u)
        (volume.restrict (Ioi (0 : ℝ))) := fun β ↦
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn.div
      continuousOn_id (fun _ hu ↦ ne_of_gt hu)).aestronglyMeasurable measurableSet_Ioi
  have hdom_F : ∀ β : ℝ, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖Real.exp (-a * u) * Real.sin (β * u) / u‖ ≤ |β| * Real.exp (-a * u) := fun β ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hu,
      div_le_iff₀ hu]
    calc
      Real.exp (-a * u) * |Real.sin (β * u)|
          ≤ Real.exp (-a * u) * |β * u| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_pos _).le
      _ = |β| * Real.exp (-a * u) * u := by rw [abs_mul, abs_of_pos hu]; ring
  have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u)) (Ioi (0 : ℝ)) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (0 : ℝ)
  have hint_F : ∀ β : ℝ,
      IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.sin (β * u) / u) (Ioi (0 : ℝ)) :=
    fun β ↦ (hexp_int.const_mul |β|).mono' (hmeas β) (hdom_F β)
  have hderiv_F : ∀ β : ℝ, HasDerivAt F (a / (a ^ 2 + β ^ 2)) β := fun β ↦ by
    have hs : Metric.ball β 1 ∈ 𝓝 β := Metric.ball_mem_nhds β one_pos
    have hF_meas : ∀ᶠ γ in 𝓝 β,
        AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (-a * u) * Real.sin (γ * u) / u)
          (volume.restrict (Ioi (0 : ℝ))) := Eventually.of_forall hmeas
    have hf'_meas : AEStronglyMeasurable
        (fun u : ℝ ↦ Real.exp (-a * u) * Real.cos (β * u)) (volume.restrict (Ioi (0 : ℝ))) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    have hbound : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ γ ∈ Metric.ball β 1,
        ‖Real.exp (-a * u) * Real.cos (γ * u)‖ ≤ Real.exp (-a * u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ γ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hdiff : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ∀ γ ∈ Metric.ball β 1,
        HasDerivAt (fun w : ℝ ↦ Real.exp (-a * u) * Real.sin (w * u) / u)
          (Real.exp (-a * u) * Real.cos (γ * u)) γ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) γ _
      have h1 : HasDerivAt (fun w : ℝ ↦ w * u) u γ := by
        simpa using (hasDerivAt_id γ).mul_const u
      have h2 : HasDerivAt (fun w : ℝ ↦ Real.sin (w * u)) (Real.cos (γ * u) * u) γ :=
        h1.sin
      have h3 := (h2.const_mul (Real.exp (-a * u))).div_const u
      have hval : Real.exp (-a * u) * (Real.cos (γ * u) * u) / u =
          Real.exp (-a * u) * Real.cos (γ * u) := by
        field_simp [hu.ne']
      rwa [hval] at h3
    have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas (hint_F β)
      hf'_meas hbound hexp_int hdiff).2
    have hcos_eval :
        ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.cos (β * u) = a / (a ^ 2 + β ^ 2) := by
      let z : ℂ := -(a : ℂ) + (β : ℂ) * Complex.I
      have hzre : z.re < 0 := by
        simp [z, ha]
      have hcexp := integral_exp_mul_complex_Ioi hzre 0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div] at hcexp
      have heq_re :
          (∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.cos (β * u)) =
            (∫ u in Ioi (0 : ℝ), Complex.exp (z * (u : ℂ))).re := by
        have hint_c := integrableOn_exp_mul_complex_Ioi hzre 0
        rw [complex_integral_re hint_c]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        have hzmul : z * (u : ℂ) = ((-a * u : ℝ) : ℂ) + ((β * u : ℝ) : ℂ) * Complex.I := by
          dsimp only [z]; push_cast; ring
        rw [hzmul, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.I_re, Complex.I_im, mul_zero, sub_self, add_zero, zero_mul, sub_zero]
      rw [heq_re, hcexp, ← inv_neg]
      have hnegz : -z = (a : ℂ) + ((-β : ℝ) : ℂ) * Complex.I := by
        dsimp only [z]; push_cast; ring
      rw [hnegz, Complex.inv_re, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, sub_self, add_zero, mul_one,
        zero_add, sq]
      ring
    rwa [hcos_eval] at hparam
  have hderiv_G : ∀ β : ℝ, HasDerivAt G (a / (a ^ 2 + β ^ 2)) β := fun β ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ w / a) a⁻¹ β := by
      simpa [one_div] using (hasDerivAt_id β).div_const a
    have h2 : HasDerivAt G (1 / (1 + (β / a) ^ 2) * a⁻¹) β := by
      simpa [G] using h1.arctan
    have hval : 1 / (1 + (β / a) ^ 2) * a⁻¹ = a / (a ^ 2 + β ^ 2) := by
      have hne : a ^ 2 + β ^ 2 ≠ 0 := by positivity
      field_simp [ha.ne', hne]
    rwa [hval] at h2
  let H : ℝ → ℝ := fun w ↦ F w - G w
  have hdiff_zero : ∀ β : ℝ, HasDerivAt H 0 β := fun β ↦ by
    have hsub := (hderiv_F β).sub (hderiv_G β)
    rw [sub_self] at hsub
    exact hsub
  have hconst : H b = H 0 := is_const_of_deriv_eq_zero
    (fun w ↦ (hdiff_zero w).differentiableAt) (fun w ↦ (hdiff_zero w).deriv) b 0
  have hF0 : F 0 = 0 := by
    simp [F]
  have hG0 : G 0 = 0 := by
    simp [G]
  dsimp only [H] at hconst
  linarith

private lemma integral_strictlyStableCF_im_div_t {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) :
    (∫ t in Ioi (0 : ℝ), (strictlyStableCF t α θ 1).im / t) = π / 2 * θ := by
  have hα := h.alpha_pos
  have hαne := h.alpha_ne_zero
  let a : ℝ := Real.cos (π / 2 * α * θ)
  let b : ℝ := Real.sin (π / 2 * α * θ)
  have ha : 0 < a := h.cos_pi_half_mul_pos hdeg
  let φ : ℝ → ℝ := fun u ↦ u ^ α⁻¹
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun u hu v hv huv ↦ by
    have hu' : (φ u) ^ α = u := Real.rpow_inv_rpow (le_of_lt hu) hαne
    have hv' : (φ v) ^ α = v := Real.rpow_inv_rpow (le_of_lt hv) hαne
    rw [← hu', ← hv', huv]
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (α⁻¹ * u ^ (α⁻¹ - 1)) (Ioi (0 : ℝ)) u :=
    fun u (hu : 0 < u) ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).hasDerivWithinAt
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi, φ]
    refine ⟨?_, fun ht ↦ ⟨t ^ α, Real.rpow_pos_of_pos ht α, Real.rpow_rpow_inv ht.le hαne⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact Real.rpow_pos_of_pos hu _
  let g : ℝ → ℝ := fun t ↦ (strictlyStableCF t α θ 1).im / t
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj g
  rw [hφ_img] at himg
  have hsubst :
      (∫ t in Ioi (0 : ℝ), g t) =
        α⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) * Real.sin (b * u) / u := by
    rw [himg, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hφ_pos : 0 < φ u := Real.rpow_pos_of_pos hu _
    have habs : |α⁻¹ * u ^ (α⁻¹ - 1)| = α⁻¹ * u ^ (α⁻¹ - 1) :=
      abs_of_pos (mul_pos (inv_pos.mpr hα) (Real.rpow_pos_of_pos hu _))
    rw [habs, smul_eq_mul]
    dsimp only [g, φ]
    have him : (strictlyStableCF (u ^ α⁻¹) α θ 1).im = Real.exp (-a * u) * Real.sin (b * u) := by
      rw [strictlyStableCF_eq_exp_re_im, abs_of_pos hφ_pos, Real.sign_of_pos hφ_pos,
        Real.rpow_inv_rpow hu.le hαne, one_mul, mul_one, Complex.exp_add, ← Complex.ofReal_exp,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, zero_add, neg_mul, a, b]
      rw [mul_comm u, mul_comm u]
    rw [him]
    have hpow : u ^ (α⁻¹ - 1) / u ^ α⁻¹ = u⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hu.le, ← Real.rpow_add hu,
        show α⁻¹ - 1 + -α⁻¹ = -1 by ring, Real.rpow_neg_one]
    calc
      α⁻¹ * u ^ (α⁻¹ - 1) * (Real.exp (-a * u) * Real.sin (b * u) / u ^ α⁻¹)
          = α⁻¹ * (Real.exp (-a * u) * Real.sin (b * u)) * (u ^ (α⁻¹ - 1) / u ^ α⁻¹) := by ring
      _ = α⁻¹ * (Real.exp (-a * u) * Real.sin (b * u)) * u⁻¹ := by rw [hpow]
      _ = α⁻¹ * (Real.exp (-a * u) * Real.sin (b * u) / u) := by ring
  dsimp only [g] at hsubst
  rw [hsubst, frullani_exp_sin_div ha b]
  have htan : b / a = Real.tan (π / 2 * α * θ) := (Real.tan_eq_sin_div_cos _).symm
  have hab := abs_lt.mp (h.abs_pi_half_mul_lt hdeg)
  have harctan : Real.arctan (b / a) = π / 2 * α * θ :=
    Real.arctan_eq_of_tan_eq htan.symm hab
  rw [harctan]
  field_simp [hαne]

private lemma integrableOn_strictlyStableCF_im_div_t {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) :
    IntegrableOn (fun t : ℝ ↦ ‖(strictlyStableCF t α θ 1).im‖ / t) (Ioi (0 : ℝ)) := by
  have hα := h.alpha_pos
  let a : ℝ := Real.cos (π / 2 * α * θ)
  let b : ℝ := |Real.sin (π / 2 * α * θ)|
  have ha : 0 < a := h.cos_pi_half_mul_pos hdeg
  have hdom : IntegrableOn (fun t : ℝ ↦ b * (t ^ (α - 1) * Real.exp (-a * t ^ α)))
      (Ioi (0 : ℝ)) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := α) (s := α - 1) (b := a)
      (by linarith : -1 < α - 1) hα ha
    exact h1.const_mul b
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ‖(strictlyStableCF t α θ 1).im‖ / t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Complex.continuous_im.comp (continuous_strictlyStableCF hα θ 1)).norm.continuousOn.div
      continuousOn_id (fun _ ht ↦ ne_of_gt ht)).aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have him : (strictlyStableCF t α θ 1).im =
      Real.exp (-a * t ^ α) * Real.sin (t ^ α * Real.sin (π / 2 * α * θ)) := by
    rw [strictlyStableCF_eq_exp_re_im, abs_of_pos ht, Real.sign_of_pos ht, one_mul, mul_one,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, zero_add, neg_mul, a]
    rw [mul_comm (t ^ α) (Real.cos _)]
  rw [Real.norm_eq_abs, abs_div, abs_norm, Real.norm_eq_abs, him, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos ht, div_le_iff₀ ht]
  have hsin_le : |Real.sin (t ^ α * Real.sin (π / 2 * α * θ))| ≤ t ^ α * b := by
    calc
      |Real.sin (t ^ α * Real.sin (π / 2 * α * θ))|
          ≤ |t ^ α * Real.sin (π / 2 * α * θ)| := Real.abs_sin_le_abs
      _ = t ^ α * b := by rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht α)]
  have hpow : t ^ (α - 1) * t = t ^ α := by
    have hadd := Real.rpow_add ht (α - 1) 1
    rw [Real.rpow_one, show α - 1 + 1 = α by ring] at hadd
    exact hadd.symm
  calc
    Real.exp (-a * t ^ α) * |Real.sin (t ^ α * Real.sin (π / 2 * α * θ))|
        ≤ Real.exp (-a * t ^ α) * (t ^ α * b) :=
          mul_le_mul_of_nonneg_left hsin_le (Real.exp_pos _).le
    _ = b * ((t ^ (α - 1) * t) * Real.exp (-a * t ^ α)) := by rw [hpow]; ring
    _ = b * (t ^ (α - 1) * Real.exp (-a * t ^ α)) * t := by ring

private lemma abel_integral_eq_halfline {α θ eps : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (heps : 0 < eps) :
    ∫ x in Iic (0 : ℝ), Real.exp (eps * x) * strictlyStablePDF α θ x =
      π⁻¹ * ∫ t in Ioi (0 : ℝ),
        (eps * (strictlyStableCF t α θ 1).re - t * (strictlyStableCF t α θ 1).im) /
          (eps ^ 2 + t ^ 2) := by
  have hcf_int : Integrable (fun t : ℝ ↦ strictlyStableCF t α θ 1) := by
    simpa using integrable_exp_mul_strictlyStableCF h hdeg 0
  let F_prod : ℝ → ℝ → ℂ := fun x t ↦
    ((Real.exp (eps * x) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) *
      strictlyStableCF t α θ 1
  have hprod_int :
      Integrable (Function.uncurry F_prod) ((volume.restrict (Iic (0 : ℝ))).prod volume) := by
    refine ((integrableOn_exp_mul_Iic heps 0).mul_prod hcf_int.norm).mono' ?_
      (ae_of_all _ fun p ↦ ?_)
    · exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).mul
        (Complex.continuous_exp.comp (((continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp continuous_fst))))).mul
        ((continuous_strictlyStableCF h.alpha_pos θ 1).comp continuous_snd)).aestronglyMeasurable
    · dsimp only [Function.uncurry, F_prod]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp, show (-Complex.I * (p.2 : ℂ) * (p.1 : ℂ)).re = 0 by simp,
        Real.exp_zero, mul_one]
  have hrew :
      (∫ x in Iic (0 : ℝ), Real.exp (eps * x) * strictlyStablePDF α θ x) =
      (2 * π)⁻¹ * (∫ x in Iic (0 : ℝ), ∫ t : ℝ, F_prod x t).re := by
    have hcongr :
        (∫ x in Iic (0 : ℝ), Real.exp (eps * x) * strictlyStablePDF α θ x) =
        ∫ x in Iic (0 : ℝ), (2 * π)⁻¹ * (∫ t : ℝ, F_prod x t).re := by
      refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
      rw [(strictlyStablePDF_eq_fourier_inversion h hdeg x).2]
      have hmul :
          (∫ t : ℝ, F_prod x t) =
          (Real.exp (eps * x) : ℂ) *
            ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t α θ 1 := by
        dsimp only [F_prod]
        simp_rw [mul_assoc]
        exact MeasureTheory.integral_const_mul _ _
      rw [hmul, Complex.re_ofReal_mul]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul]
    congr 1
    exact (complex_integral_re hprod_int.integral_prod_left).symm
  rw [hrew, integral_integral_swap hprod_int]
  have hinner :
      (∫ t : ℝ, ∫ x in Iic (0 : ℝ), F_prod x t) =
      ∫ t : ℝ, strictlyStableCF t α θ 1 / ((eps : ℂ) - Complex.I * (t : ℂ)) := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    let a_c : ℂ := (eps : ℂ) - Complex.I * (t : ℂ)
    have hare : 0 < a_c.re := by simp [a_c, heps]
    have hxcongr :
        (∫ x in Iic (0 : ℝ), F_prod x t) =
        (∫ x in Iic (0 : ℝ), Complex.exp (a_c * (x : ℂ))) * strictlyStableCF t α θ 1 := by
      rw [← MeasureTheory.integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
      dsimp only [F_prod]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; dsimp only [a_c]; push_cast; ring
    rw [hxcongr, integral_exp_mul_complex_Iic hare 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, a_c]
    ring
  rw [hinner]
  let f : ℝ → ℂ := fun t ↦ strictlyStableCF t α θ 1 / ((eps : ℂ) - Complex.I * (t : ℂ))
  have hf_int : Integrable f := by
    refine (hcf_int.norm.const_mul eps⁻¹).mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · refine ((continuous_strictlyStableCF h.alpha_pos θ 1).div (by fun_prop) fun t h0 ↦ ?_)
        |>.aestronglyMeasurable
      have hre := congr_arg Complex.re h0
      simp at hre
      linarith
    · dsimp only [f]
      rw [norm_div]
      have hle : eps ≤ ‖(eps : ℂ) - Complex.I * (t : ℂ)‖ := by
        calc
          eps = |((eps : ℂ) - Complex.I * (t : ℂ)).re| := by simp [abs_of_pos heps]
          _ ≤ ‖(eps : ℂ) - Complex.I * (t : ℂ)‖ := Complex.abs_re_le_norm _
      exact (div_le_div_of_nonneg_left (norm_nonneg _) heps hle).trans_eq (by ring)
  have hf_symm : ∀ t : ℝ, (f (-t)).re = (f t).re := fun t ↦ by
    dsimp only [f]
    have hconj :
        strictlyStableCF (-t) α θ 1 / ((eps : ℂ) - Complex.I * ((-t : ℝ) : ℂ)) =
          starRingEnd ℂ (strictlyStableCF t α θ 1 / ((eps : ℂ) - Complex.I * (t : ℂ))) := by
      rw [strictlyStableCF_neg_t, map_div₀]
      congr 1
      simp only [Complex.ofReal_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, Complex.conj_re]
  change (2 * π)⁻¹ * (∫ t : ℝ, f t).re = _
  rw [integral_re_eq_two_mul_Ioi hf_int hf_symm, complex_integral_re hf_int.integrableOn]
  have hre_pt :
      (∫ t in Ioi (0 : ℝ), (f t).re) =
      ∫ t in Ioi (0 : ℝ),
        (eps * (strictlyStableCF t α θ 1).re - t * (strictlyStableCF t α θ 1).im) /
          (eps ^ 2 + t ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [f]
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.sub_im, Complex.mul_im, mul_zero, sub_zero,
      zero_add, zero_sub, neg_neg, sq]
    ring
  rw [hre_pt]
  have hpi : (2 * π)⁻¹ * 2 = π⁻¹ := by
    field_simp [Real.pi_ne_zero]
  linear_combination
    (∫ t in Ioi (0 : ℝ),
      (eps * (strictlyStableCF t α θ 1).re - t * (strictlyStableCF t α θ 1).im) /
        (eps ^ 2 + t ^ 2)) * hpi

private lemma tendsto_abel_re_part {α θ : ℝ} (h : IsAdmissibleParam α θ) :
    Tendsto
      (fun eps : ℝ ↦
        π⁻¹ * ∫ t in Ioi (0 : ℝ),
          eps * (strictlyStableCF t α θ 1).re / (eps ^ 2 + t ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hsub_eq : ∀ eps : ℝ, 0 < eps →
      (∫ t in Ioi (0 : ℝ), eps * (strictlyStableCF t α θ 1).re / (eps ^ 2 + t ^ 2)) =
        ∫ s in Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ * (strictlyStableCF (eps * s) α θ 1).re := by
    intro eps heps
    let φ : ℝ → ℝ := fun s ↦ eps * s
    have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun s₁ _ s₂ _ hs ↦ mul_left_cancel₀ heps.ne' hs
    have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ eps (Ioi (0 : ℝ)) s := fun s _ ↦ by
      simpa using ((hasDerivAt_id s).const_mul eps).hasDerivWithinAt
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext t
      simp only [mem_image, mem_Ioi, φ]
      refine ⟨?_, fun ht ↦ ⟨eps⁻¹ * t, mul_pos (inv_pos.mpr heps) ht,
        mul_inv_cancel_left₀ heps.ne' t⟩⟩
      rintro ⟨s, hs, rfl⟩
      exact mul_pos heps hs
    let g : ℝ → ℝ := fun t ↦ eps * (strictlyStableCF t α θ 1).re / (eps ^ 2 + t ^ 2)
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hφ_deriv hφ_inj g
    rw [hφ_img] at himg
    rw [himg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [abs_of_pos heps, smul_eq_mul]
    dsimp only [g, φ]
    have hden : eps ^ 2 + (eps * s) ^ 2 = eps ^ 2 * (1 + s ^ 2) := by ring
    have hpos_den : 1 + s ^ 2 ≠ 0 := by positivity
    rw [hden]
    field_simp [heps.ne', hpos_den]
  have htend_s :
      Tendsto
        (fun eps : ℝ ↦
          ∫ s in Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ * (strictlyStableCF (eps * s) α θ 1).re)
        (𝓝[>] (0 : ℝ)) (𝓝 (π / 2)) := by
    have hval : π / 2 = ∫ s in Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ * (1 : ℝ) := by
      simp [integral_Ioi_inv_one_add_sq]
    rw [hval]
    have hmeas_re : ∀ eps : ℝ,
        AEStronglyMeasurable (fun s : ℝ ↦ (1 + s ^ 2)⁻¹ * (strictlyStableCF (eps * s) α θ 1).re)
          (volume.restrict (Ioi (0 : ℝ))) := fun eps ↦ by
      have hc1 : Continuous (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) :=
        (continuous_const.add (continuous_id.pow 2)).inv₀ fun s ↦
          (add_pos_of_pos_of_nonneg one_pos (sq_nonneg s)).ne'
      have hc2 : Continuous (fun s : ℝ ↦ (strictlyStableCF (eps * s) α θ 1).re) :=
        Complex.continuous_re.comp ((continuous_strictlyStableCF h.alpha_pos θ 1).comp
          (continuous_const.mul continuous_id))
      exact (hc1.mul hc2).aestronglyMeasurable
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ (1 + s ^ 2)⁻¹)
      (Eventually.of_forall hmeas_re) ?_ integrable_inv_one_add_sq.integrableOn ?_
    · filter_upwards [self_mem_nhdsWithin] with eps _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hre_le : |(strictlyStableCF (eps * s) α θ 1).re| ≤ 1 := by
        calc
          |(strictlyStableCF (eps * s) α θ 1).re|
              ≤ ‖strictlyStableCF (eps * s) α θ 1‖ := Complex.abs_re_le_norm _
          _ = Real.exp (-(1 * |eps * s| ^ α * Real.cos (π / 2 * α * θ))) :=
                norm_strictlyStableCF _ _ _ _
          _ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) α))
                  h.cos_pi_half_mul_nonneg))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1 + s ^ 2)⁻¹)]
      exact mul_le_of_le_one_right (by positivity) hre_le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hc : Tendsto (fun eps : ℝ ↦ (strictlyStableCF (eps * s) α θ 1).re)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have h0 : (strictlyStableCF 0 α θ 1).re = 1 := by
          rw [strictlyStableCF_zero h.alpha_ne_zero]; simp
        conv_rhs => rw [← h0]
        have hmul0 : Tendsto (fun eps : ℝ ↦ eps * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [zero_mul] using
            ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const s
        exact ((Complex.continuous_re.comp
          (continuous_strictlyStableCF h.alpha_pos θ 1)).tendsto 0).comp hmul0
      exact tendsto_const_nhds.mul hc
  have hmul_pi := htend_s.const_mul π⁻¹
  rw [show π⁻¹ * (π / 2) = 1 / 2 by field_simp [Real.pi_ne_zero]] at hmul_pi
  refine hmul_pi.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  rw [hsub_eq eps heps]

private lemma tendsto_abel_im_part {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) :
    Tendsto
      (fun eps : ℝ ↦
        π⁻¹ * ∫ t in Ioi (0 : ℝ),
          t * (strictlyStableCF t α θ 1).im / (eps ^ 2 + t ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (θ / 2)) := by
  have htend_im :
      Tendsto
        (fun eps : ℝ ↦
          ∫ t in Ioi (0 : ℝ), t * (strictlyStableCF t α θ 1).im / (eps ^ 2 + t ^ 2))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in Ioi (0 : ℝ), (strictlyStableCF t α θ 1).im / t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ ‖(strictlyStableCF t α θ 1).im‖ / t)
      (Eventually.of_forall fun eps ↦
        (((continuous_id.mul (Complex.continuous_im.comp
          (continuous_strictlyStableCF h.alpha_pos θ 1))).continuousOn).div
          ((continuous_const.add (continuous_id.pow 2)).continuousOn)
          (fun t (ht : 0 < t) ↦ (add_pos_of_nonneg_of_pos (sq_nonneg eps)
            (sq_pos_of_pos ht)).ne')).aestronglyMeasurable measurableSet_Ioi)
      ?_ (integrableOn_strictlyStableCF_im_div_t h hdeg) ?_
    · filter_upwards [self_mem_nhdsWithin] with eps _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht,
        abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg eps) (sq_pos_of_pos ht)), Real.norm_eq_abs]
      have hden : t ^ 2 ≤ eps ^ 2 + t ^ 2 := by nlinarith [sq_nonneg eps]
      calc
        t * |(strictlyStableCF t α θ 1).im| / (eps ^ 2 + t ^ 2)
            ≤ t * |(strictlyStableCF t α θ 1).im| / t ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht) hden
        _ = |(strictlyStableCF t α θ 1).im| / t := by field_simp [ht.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hden : Tendsto (fun eps : ℝ ↦ eps ^ 2 + t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (t ^ 2)) := by
        simpa [zero_pow two_ne_zero, zero_add] using
          (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).pow 2).add
            (tendsto_const_nhds (x := t ^ 2))
      have hdiv := tendsto_const_nhds (x := t * (strictlyStableCF t α θ 1).im) |>.div hden
        (sq_pos_of_pos ht).ne'
      have hsimp : t * (strictlyStableCF t α θ 1).im / t ^ 2 =
          (strictlyStableCF t α θ 1).im / t := by
        field_simp [ht.ne']
      rwa [hsimp] at hdiv
  rw [integral_strictlyStableCF_im_div_t h hdeg] at htend_im
  have hmul_pi := htend_im.const_mul π⁻¹
  rwa [show π⁻¹ * (π / 2 * θ) = θ / 2 by field_simp [Real.pi_ne_zero]] at hmul_pi

private theorem strictlyStableCDF_zero_of_nondeg {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) :
    strictlyStableCDF α θ 0 = (1 - θ) / 2 := by
  have hcdf_eq : strictlyStableCDF α θ 0 = ∫ x in Iic (0 : ℝ), strictlyStablePDF α θ x := by
    rw [strictlyStableCDF_def, strictlyStableMeasure_def, funext (strictlyStablePDF_def α θ)]
    exact TauCeti.Probability.cdf_stableMeasure_eq_integral ⟨h.alpha_pos, h.alpha_le_two⟩
      (abs_cParamSkew_le_one h) (cParamScale_pos h hdeg one_pos) 0
  have htend_lhs :
      Tendsto (fun eps : ℝ ↦ ∫ x in Iic (0 : ℝ), Real.exp (eps * x) * strictlyStablePDF α θ x)
        (𝓝[>] (0 : ℝ)) (𝓝 (strictlyStableCDF α θ 0)) := by
    rw [hcdf_eq]
    refine tendsto_integral_filter_of_dominated_convergence (strictlyStablePDF α θ)
      (Eventually.of_forall fun eps ↦
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_strictlyStablePDF α θ)).aestronglyMeasurable)
      ?_ (integrable_strictlyStablePDF α θ).integrableOn ?_
    · filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x (hx : x ≤ 0)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (strictlyStablePDF_nonneg α θ x)]
      have hexp_le : Real.exp (eps * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos heps.le hx)
      exact mul_le_of_le_one_left (strictlyStablePDF_nonneg α θ x) hexp_le
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
      have hmul0 : Tendsto (fun eps : ℝ ↦ eps * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [zero_mul] using
          ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const x
      have h1 : Tendsto (fun eps : ℝ ↦ Real.exp (eps * x)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hcomp := (Real.continuous_exp.tendsto 0).comp hmul0
        rwa [Real.exp_zero] at hcomp
      simpa [one_mul] using h1.mul_const (strictlyStablePDF α θ x)
  have htend_rhs :
      Tendsto (fun eps : ℝ ↦ ∫ x in Iic (0 : ℝ), Real.exp (eps * x) * strictlyStablePDF α θ x)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 - θ) / 2)) := by
    have hsub := (tendsto_abel_re_part h).sub (tendsto_abel_im_part h hdeg)
    rw [show (1 : ℝ) / 2 - θ / 2 = (1 - θ) / 2 by ring] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    rw [abel_integral_eq_halfline h hdeg heps]
    have hint1 : IntegrableOn (fun t : ℝ ↦ eps * (strictlyStableCF t α θ 1).re / (eps ^ 2 + t ^ 2))
        (Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ eps⁻¹ * ‖strictlyStableCF t α θ 1‖) (Ioi (0 : ℝ)) :=
        ((integrable_exp_mul_strictlyStableCF h hdeg 0).norm.congr
          (ae_of_all _ fun t ↦ by simp)).integrableOn.const_mul eps⁻¹
      refine hdom.mono'
        ((((continuous_const.mul (Complex.continuous_re.comp
          (continuous_strictlyStableCF h.alpha_pos θ 1))).continuousOn).div
          ((continuous_const.add (continuous_id.pow 2)).continuousOn)
          (fun t _ ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos heps)
            (sq_nonneg t)).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos heps,
        abs_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos heps) (sq_nonneg t))]
      have hden : eps ^ 2 ≤ eps ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
      calc
        eps * |(strictlyStableCF t α θ 1).re| / (eps ^ 2 + t ^ 2)
            ≤ eps * ‖strictlyStableCF t α θ 1‖ / eps ^ 2 := by
              refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos heps) hden
              exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) heps.le
        _ = eps⁻¹ * ‖strictlyStableCF t α θ 1‖ := by field_simp [heps.ne']
    have hint2 : IntegrableOn (fun t : ℝ ↦ t * (strictlyStableCF t α θ 1).im / (eps ^ 2 + t ^ 2))
        (Ioi (0 : ℝ)) := by
      refine (integrableOn_strictlyStableCF_im_div_t h hdeg).mono'
        ((((continuous_id.mul (Complex.continuous_im.comp
          (continuous_strictlyStableCF h.alpha_pos θ 1))).continuousOn).div
          ((continuous_const.add (continuous_id.pow 2)).continuousOn)
          (fun t (ht : 0 < t) ↦ (add_pos_of_nonneg_of_pos (sq_nonneg eps)
            (sq_pos_of_pos ht)).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht,
        abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg eps) (sq_pos_of_pos ht)), Real.norm_eq_abs]
      have hden : t ^ 2 ≤ eps ^ 2 + t ^ 2 := by nlinarith [sq_nonneg eps]
      calc
        t * |(strictlyStableCF t α θ 1).im| / (eps ^ 2 + t ^ 2)
            ≤ t * |(strictlyStableCF t α θ 1).im| / t ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht) hden
        _ = |(strictlyStableCF t α θ 1).im| / t := by field_simp [ht.ne']
    have hsplit :
        (∫ t in Ioi (0 : ℝ),
          (eps * (strictlyStableCF t α θ 1).re - t * (strictlyStableCF t α θ 1).im) /
            (eps ^ 2 + t ^ 2)) =
        (∫ t in Ioi (0 : ℝ), eps * (strictlyStableCF t α θ 1).re / (eps ^ 2 + t ^ 2)) -
          ∫ t in Ioi (0 : ℝ), t * (strictlyStableCF t α θ 1).im / (eps ^ 2 + t ^ 2) := by
      simp_rw [sub_div]
      exact integral_sub hint1 hint2
    rw [hsplit]
    ring
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Exact value of the strictly stable cumulative distribution function at `x = 0`: `G(0, α, θ)
= (1 - θ) / 2` for every admissible `(α, θ)`. -/
theorem strictlyStableCDF_zero {α θ : ℝ} (h : IsAdmissibleParam α θ) :
    strictlyStableCDF α θ 0 = (1 - θ) / 2 := by
  by_cases hdeg : α = 1 ∧ |θ| = 1
  · rcases hdeg with ⟨rfl, habs⟩
    rcases abs_eq zero_le_one |>.mp habs with rfl | rfl
    · have hs : cParamScale 1 1 1 = 0 := by simp [cParamScale_one]
      have hl : cParamLoc 1 1 1 = 1 := by simp [cParamLoc_one]
      rw [strictlyStableCDF_def, strictlyStableMeasure_def, cParamSkew_one, hs, hl,
        TauCeti.Probability.cdf_stableMeasure_zero_scale ⟨zero_lt_one, one_le_two⟩
          (by norm_num)]
      norm_num
    · have hs : cParamScale 1 (-1) 1 = 0 := by simp [cParamScale_one]
      have hl : cParamLoc 1 (-1) 1 = -1 := by simp [cParamLoc_one]
      rw [strictlyStableCDF_def, strictlyStableMeasure_def, cParamSkew_one, hs, hl,
        TauCeti.Probability.cdf_stableMeasure_zero_scale ⟨zero_lt_one, one_le_two⟩
          (by norm_num)]
      norm_num
  · exact strictlyStableCDF_zero_of_nondeg h hdeg

end Papers.arxiv_2210_06920
