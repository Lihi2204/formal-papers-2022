module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etera R. Livine, "Quantum Uncertainty as an
   Intrinsic Clock", arXiv:2212.09442 (v1), https://arxiv.org/abs/2212.09442, DOI:
   https://doi.org/10.1088/1751-8121/ad06fc. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09442.Defs
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

/-!
# Gaussian Wavepacket Dynamics and Uncertainty Principle

Formalization of Section 4 (*Quantum uncertainty dynamics*, `QuantumUncertainty-reboot.tex:615-755`)
of Etera R. Livine, *"Quantum Uncertainty as an Intrinsic Clock"* (`arXiv:2212.09442v1`).
-/

public section

namespace Papers.arxiv_2212_09442

open MeasureTheory Filter PaperLib
open scoped SchwartzMap Topology

/-! ### 1. Gaussian Wavepacket in Schwartz Space and `L²` Normalization -/

private lemma gaussianWidthA_eq (ħ a b : ℝ) : gaussianWidthA ħ a b =
    ((1 / (4 * a ^ 2) : ℝ) : ℂ) - Complex.I * ((b / (2 * ħ * a) : ℝ) : ℂ) := by
  rw [gaussianWidthA_def]; by_cases ha : a = 0 <;> by_cases hħ : ħ = 0 <;>
    simp [ha, hħ]; field_simp [ha, hħ]; ring

private lemma gaussianNormFactor_sq_mul {α : ℝ} (hα : 0 < α) :
    (gaussianNormFactor α) ^ 2 * (α * Real.sqrt (2 * Real.pi)) = 1 := by
  rw [gaussianNormFactor_apply, div_pow, one_pow, Real.sq_sqrt (by positivity),
    one_div_mul_cancel (by positivity)]

private lemma planeWave_hasTemperateGrowth (ħ N γ p : ℝ) : Function.HasTemperateGrowth
    (fun x : ℝ ↦ (N : ℂ) * Complex.exp (Complex.I * (γ : ℂ) +
      Complex.I * (x : ℂ) * (p : ℂ) / (ħ : ℂ))) := by
  rw [show (fun x : ℝ ↦ (N : ℂ) * Complex.exp (Complex.I * (γ : ℂ) +
      Complex.I * (x : ℂ) * (p : ℂ) / (ħ : ℂ))) = fun x : ℝ ↦
      ((N : ℂ) * Complex.exp (Complex.I * (γ : ℂ))) * Complex.exp (((((p / ħ) •
        ContinuousLinearMap.id ℝ ℝ) x : ℝ) : ℂ) * Complex.I) from funext fun x ↦ by
    rw [Complex.exp_add, ← mul_assoc]; congr 2
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; push_cast; ring]
  exact (Function.HasTemperateGrowth.const _).mul (Complex.hasTemperateGrowth_exp_mul_I.comp
    ((p / ħ) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)

/-- Gaussian wavepacket `ψ_G(x) = N e^{i γ} e^{i x p / ħ} e^{-A(x - q)^2}` as a canonical
Schwartz function `𝓢(ℝ, ℂ)`, where `A = gaussianWidthA ħ α β` and `0 < α`. -/
noncomputable def gaussianWavepacket (ħ N γ q p α β : ℝ) (hα : 0 < α) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (N : ℂ) * Complex.exp (Complex.I * (γ : ℂ) +
      Complex.I * (x : ℂ) * (p : ℂ) / (ħ : ℂ)))
    ((SchwartzMap.gaussian (V := ℝ) (by rw [gaussianWidthA_re]; positivity :
      0 < (gaussianWidthA ħ α β).re)).compSubConstCLM ℂ q)

/-- Definitional unfolding of `gaussianWavepacket`. -/
theorem gaussianWavepacket_def (ħ N γ q p α β : ℝ) (hα : 0 < α) :
    gaussianWavepacket ħ N γ q p α β hα =
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (N : ℂ) * Complex.exp (Complex.I * (γ : ℂ) +
          Complex.I * (x : ℂ) * (p : ℂ) / (ħ : ℂ)))
        ((SchwartzMap.gaussian (V := ℝ) (by rw [gaussianWidthA_re]; positivity :
          0 < (gaussianWidthA ħ α β).re)).compSubConstCLM ℂ q) := by rfl

/-- Pointwise evaluation formula for `gaussianWavepacket`. -/
@[simp] theorem gaussianWavepacket_apply (ħ N γ q p α β : ℝ) (hα : 0 < α) (x : ℝ) :
    gaussianWavepacket ħ N γ q p α β hα x = (N : ℂ) * Complex.exp (Complex.I * γ) *
      Complex.exp (Complex.I * (x * p / ħ)) *
      Complex.exp (-gaussianWidthA ħ α β * (x - q) ^ 2) := by
  rw [gaussianWavepacket_def,
    SchwartzMap.smulLeftCLM_apply_apply (planeWave_hasTemperateGrowth ħ N γ p),
    SchwartzMap.compSubConstCLM_apply, SchwartzMap.gaussian_apply, smul_eq_mul, Complex.exp_add,
    show ((‖x - q‖ : ℝ) : ℂ) ^ 2 = ((x : ℂ) - (q : ℂ)) ^ 2 by
      rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring,
    show Complex.I * (x : ℂ) * (p : ℂ) / (ħ : ℂ) =
      Complex.I * ((x : ℂ) * (p : ℂ) / (ħ : ℂ)) by ring]; ring

private lemma norm_sq_gaussianWavepacket (ħ N γ q p α β : ℝ) (hα : 0 < α) (x : ℝ) :
    ‖gaussianWavepacket ħ N γ q p α β hα x‖ ^ 2 =
      N ^ 2 * Real.exp (-(1 / (2 * α ^ 2)) * (x - q) ^ 2) := by
  have h1 (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  have hre : (-gaussianWidthA ħ α β * ((x : ℂ) - (q : ℂ)) ^ 2).re =
      -(1 / (4 * α ^ 2)) * (x - q) ^ 2 := by
    rw [show -gaussianWidthA ħ α β * ((x : ℂ) - (q : ℂ)) ^ 2 = -gaussianWidthA ħ α β *
      (((x - q) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal, Complex.neg_re,
      gaussianWidthA_re]
  rw [gaussianWavepacket_apply, show (x : ℂ) * (p : ℂ) / (ħ : ℂ) = ((x * p / ħ : ℝ) : ℂ)
      by push_cast; ring, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    h1 γ, h1 (x * p / ħ), mul_one, mul_one, Complex.norm_exp, hre, mul_pow, sq_abs,
    ← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma gaussian_centered_int1 {b : ℝ} : ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hneg := integral_neg_eq_self (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) volume
  rw [show (fun x : ℝ ↦ (-x) * Real.exp (-b * (-x) ^ 2)) = fun x : ℝ ↦
      -(x * Real.exp (-b * x ^ 2)) by ext x; simp only [neg_sq, neg_mul], integral_neg] at hneg
  linarith

private lemma gaussian_centered_int2 {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
    (SchwartzMap.gaussian (V := ℝ) (b := (b : ℂ)) (by simpa using hb))
  have htend (f : Filter ℝ) (hf : f ≤ cocompact ℝ) :
      Tendsto (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) f (𝓝 0) := by
    have hg (x : ℝ) : (g x).re = x * Real.exp (-b * x ^ 2) := by
      rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
        SchwartzMap.gaussian_apply, smul_eq_mul, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.ofReal_re]
    simpa [Function.comp_def, hg] using
      (Complex.continuous_re.continuousAt.tendsto.comp (g.tendsto_cocompact.mono_left hf))
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) :=
    ((SchwartzMap.gaussian (V := ℝ) (b := (b : ℂ)) (by simpa using hb)).integrable_pow_mul
      volume 2).congr (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.gaussian_apply,
      Complex.norm_exp, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re])
  have hzero := integral_of_hasDerivAt_of_tendsto (f' := fun x : ℝ ↦ Real.exp (-b * x ^ 2) -
      2 * b * (x ^ 2 * Real.exp (-b * x ^ 2)))
    (fun x ↦ ((hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_mul (-b)).exp)).congr_deriv
      (by ring)) ((integrable_exp_neg_mul_sq hb).sub' (hint2.const_mul (2 * b)))
    (htend atBot atBot_le_cocompact) (htend atTop atTop_le_cocompact)
  rw [integral_sub (integrable_exp_neg_mul_sq hb) (hint2.const_mul (2 * b)), integral_const_mul,
    integral_gaussian b, sub_zero, sub_eq_zero] at hzero
  rw [hzero, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity : (2 * b : ℝ) ≠ 0), one_mul]

/-- `L²` norm squared of the unnormalized Gaussian wavepacket equals `N ^ 2 * α * √(2 * π)`. -/
theorem normSqIntegral_gaussianWavepacket (ħ N γ q p α β : ℝ) (hα : 0 < α) :
    normSqIntegral (gaussianWavepacket ħ N γ q p α β hα) = N ^ 2 * α * Real.sqrt (2 * Real.pi) := by
  rw [normSqIntegral_apply]; simp_rw [norm_sq_gaussianWavepacket]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp
      (-(1 / (2 * α ^ 2)) * y ^ 2)) q, integral_gaussian,
    show Real.pi / (1 / (2 * α ^ 2)) = α ^ 2 * (2 * Real.pi) by field_simp,
    Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]; ring

/-- The normalized Gaussian wavepacket with `N = gaussianNormFactor α` has unit `L²` norm. -/
theorem normSqIntegral_gaussianWavepacket_normalized (ħ γ q p α β : ℝ) (hα : 0 < α) :
    normSqIntegral (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) = 1 := by
  rw [normSqIntegral_gaussianWavepacket, mul_assoc]; exact gaussianNormFactor_sq_mul hα

/-! ### 2. Expectation Values and Heisenberg / Robertson–Schrödinger Uncertainty -/

private lemma conj_mul_self_eq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', Complex.ofReal_pow]
private lemma smul_sub_const_tg (q : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ ((x - q : ℝ) : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal.comp
    (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const q))
private lemma conj_schwartz_integrable (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) * g x) :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ)
    (f.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)) g).integrable
private lemma conj_deriv_integrable (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * deriv ψ x) :=
  (conj_schwartz_integrable ψ (SchwartzMap.derivCLM ℂ ℂ ψ)).congr
    (ae_of_all _ fun x ↦ by simp only [SchwartzMap.derivCLM_apply])
private lemma x_conj_deriv_integrable (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)) :=
  (conj_schwartz_integrable ψ (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
    (SchwartzMap.derivCLM ℂ ℂ ψ))).congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
      SchwartzMap.derivCLM_apply, smul_eq_mul]; ring)
private lemma re_neg_I_hbar_conj_deriv_integrable (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).re) := by
  simpa only [RCLike.re_to_complex] using
    ((conj_deriv_integrable ψ).const_mul (-Complex.I * (ħ : ℂ))).re
private lemma re_x_neg_I_hbar_conj_deriv_integrable (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) : Integrable
    (fun x : ℝ ↦ x * (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).re) := by
  refine ((x_conj_deriv_integrable ψ).const_mul (-Complex.I * (ħ : ℂ))).re.congr
    (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [show -Complex.I * (ħ : ℂ) * ((x : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)) =
    (x : ℂ) * (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)) by ring]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
private lemma schwartz_norm_sq_integrable (ψ : 𝓢(ℝ, ℂ)) : Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) := by
  rw [show (fun x : ℝ ↦ ‖ψ x‖ ^ 2) = fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * ψ x).re from
    funext fun x ↦ by rw [conj_mul_self_eq, Complex.ofReal_re]]
  exact (conj_schwartz_integrable ψ ψ).re
private lemma schwartz_poly_norm_sq_integrable (ψ : 𝓢(ℝ, ℂ)) {P : ℝ → ℝ}
    (hP : Function.HasTemperateGrowth (fun x : ℝ ↦ (P x : ℂ))) :
    Integrable (fun x : ℝ ↦ P x * ‖ψ x‖ ^ 2) := by
  let pψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (P x : ℂ)) ψ
  rw [show (fun x : ℝ ↦ P x * ‖ψ x‖ ^ 2) = fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * pψ x).re from
    funext fun x ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul, mul_left_comm,
      conj_mul_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]]
  exact (conj_schwartz_integrable ψ pψ).re
private lemma integral_re_neg_I_hbar_conj_deriv (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).re = expP ħ ψ := by
  simp_rw [← Complex.reCLM_apply]
  rw [Complex.reCLM.integral_comp_comm ((conj_deriv_integrable ψ).const_mul _),
    integral_const_mul, Complex.reCLM_apply, ← expP_apply]

private lemma expD_eq_integral_x_mul_re (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    expD ħ ψ = ∫ x : ℝ, x * (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).re := by
  rw [expD_apply, ← integral_const_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    ((Integrable.fun_add ((x_conj_deriv_integrable ψ).const_mul 2) (conj_schwartz_integrable ψ ψ)
      |>.const_mul (-Complex.I * (ħ : ℂ) / 2)).congr (ae_of_all _ fun x ↦ by dsimp only; ring))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hid : (-Complex.I * (ħ : ℂ) / 2) * (starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x)) =
      (x : ℂ) * (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)) +
        Complex.I * ((-ħ / 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_add, conj_mul_self_eq]; push_cast; ring
  have hI0 : (Complex.I * ((-ħ / 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [Complex.reCLM_apply, hid, Complex.add_re, Complex.re_ofReal_mul, hI0, add_zero]

private lemma gaussian_quad_moment_integral (ħ γ q p : ℝ) {α : ℝ} (hα : 0 < α) (β c₀ c₁ c₂ : ℝ) :
    let ψ := gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα
    ∫ x : ℝ, (c₀ + c₁ * (x - q) + c₂ * (x - q) ^ 2) * ‖ψ x‖ ^ 2 = c₀ + c₂ * α ^ 2 := by
  intro ψ
  have hshift (f : ℝ → ℝ) : ∫ x : ℝ, f (x - q) * ‖ψ x‖ ^ 2 =
      (gaussianNormFactor α) ^ 2 * ∫ y : ℝ, f y * Real.exp (-(1 / (2 * α ^ 2)) * y ^ 2) := by
    simp_rw [ψ, norm_sq_gaussianWavepacket, ← mul_assoc, mul_comm _ ((gaussianNormFactor α) ^ 2),
      mul_assoc, integral_const_mul,
      integral_sub_right_eq_self (fun y : ℝ ↦ f y * Real.exp (-(1 / (2 * α ^ 2)) * y ^ 2)) q]
  have hint0 : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1 := by
    rw [← normSqIntegral_apply]; exact normSqIntegral_gaussianWavepacket_normalized ħ γ q p α β hα
  have hint2 : ∫ x : ℝ, (x - q) ^ 2 * ‖ψ x‖ ^ 2 = α ^ 2 := by
    rw [hshift (fun y ↦ y ^ 2), gaussian_centered_int2 (by positivity : 0 < 1 / (2 * α ^ 2)),
      show Real.pi / (1 / (2 * α ^ 2)) = α ^ 2 * (2 * Real.pi) by field_simp,
      show 1 / (2 * (1 / (2 * α ^ 2))) = α ^ 2 by field_simp, Real.sqrt_mul (sq_nonneg α),
      Real.sqrt_sq hα.le, ← mul_assoc, mul_comm ((gaussianNormFactor α) ^ 2) (α ^ 2), mul_assoc,
      gaussianNormFactor_sq_mul hα, mul_one]
  have hint_c2 : Integrable (fun x : ℝ ↦ c₂ * ((x - q) ^ 2 * ‖ψ x‖ ^ 2)) :=
    ((schwartz_poly_norm_sq_integrable ψ (P := fun x ↦ (x - q) ^ 2)
      (Complex.hasTemperateGrowth_ofReal.comp ((Function.HasTemperateGrowth.id'.sub
        (Function.HasTemperateGrowth.const q)).pow 2))).congr
      (ae_of_all _ fun _ ↦ rfl)).const_mul c₂
  rw [show (fun x : ℝ ↦ (c₀ + c₁ * (x - q) + c₂ * (x - q) ^ 2) * ‖ψ x‖ ^ 2) = fun x : ℝ ↦
      (c₀ * ‖ψ x‖ ^ 2 + c₁ * ((x - q) * ‖ψ x‖ ^ 2)) + c₂ * ((x - q) ^ 2 * ‖ψ x‖ ^ 2)
      from funext fun x ↦ by ring,
    integral_add (Integrable.fun_add ((schwartz_norm_sq_integrable ψ).const_mul c₀)
      ((schwartz_poly_norm_sq_integrable ψ (smul_sub_const_tg q)).const_mul c₁)) hint_c2,
    integral_add ((schwartz_norm_sq_integrable ψ).const_mul c₀)
      ((schwartz_poly_norm_sq_integrable ψ (smul_sub_const_tg q)).const_mul c₁),
    integral_const_mul, integral_const_mul, integral_const_mul, hint0,
    show ∫ x : ℝ, (x - q) * ‖ψ x‖ ^ 2 = 0 by
      rw [hshift (fun y ↦ y), gaussian_centered_int1, mul_zero], hint2]; ring

private lemma hasDerivAt_gaussianWavepacket_x (ħ N γ q p α β : ℝ) (hα : 0 < α) (x : ℝ) :
    HasDerivAt (gaussianWavepacket ħ N γ q p α β hα)
      ((Complex.I * ((p : ℂ) / (ħ : ℂ)) - 2 * gaussianWidthA ħ α β * ((x : ℂ) - (q : ℂ))) *
        gaussianWavepacket ħ N γ q p α β hα x) x := by
  rw [show ⇑(gaussianWavepacket ħ N γ q p α β hα) = fun t : ℝ ↦ (N : ℂ) * Complex.exp
      (Complex.I * (γ : ℂ)) * (Complex.exp (Complex.I * ((t : ℂ) * (p : ℂ) / (ħ : ℂ))) *
      Complex.exp (-gaussianWidthA ħ α β * ((t : ℂ) - (q : ℂ)) ^ 2))
      from funext fun t ↦ by rw [gaussianWavepacket_apply, mul_assoc]]
  exact ((((((hasDerivAt_id' x).ofReal_comp.mul_const (p : ℂ)).div_const (ħ : ℂ)).const_mul
    Complex.I).cexp.mul ((((hasDerivAt_id' x).ofReal_comp.sub_const (q : ℂ)).pow 2).const_mul
    (-gaussianWidthA ħ α β)).cexp).const_mul ((N : ℂ) * Complex.exp (Complex.I * (γ : ℂ)))
    ).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)

/-- Position expectation value `⟨x̂⟩ = q` on the normalized Gaussian wavepacket. -/
theorem expX_gaussianWavepacket (ħ γ q p α β : ℝ) (hα : 0 < α) :
    expX (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) = q := by
  rw [expX_apply]; have h := gaussian_quad_moment_integral ħ γ q p hα β q 1 0
  simp only [one_mul, zero_mul, add_zero] at h; convert h using 3 with x; ring

/-- Quadratic position expectation value `⟨x̂²⟩ = q ^ 2 + α ^ 2` on the normalized Gaussian
wavepacket. -/
theorem expX2_gaussianWavepacket (ħ γ q p α β : ℝ) (hα : 0 < α) :
    expX2 (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) = q ^ 2 + α ^ 2 := by
  rw [expX2_apply]; have h := gaussian_quad_moment_integral ħ γ q p hα β (q ^ 2) (2 * q) 1
  simp only [one_mul] at h; convert h using 3 with x; ring

private lemma neg_I_hbar_mul_conj_deriv_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (γ q p : ℝ)
    {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    let ψ := gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα
    (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).re =
      (p + (β / α) * (x - q)) * ‖ψ x‖ ^ 2 := by
  intro ψ
  have hmul : -Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x) = (-Complex.I * (ħ : ℂ) *
      (Complex.I * ((p : ℂ) / (ħ : ℂ)) - 2 * gaussianWidthA ħ α β * ((x : ℂ) - (q : ℂ)))) *
      ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [(hasDerivAt_gaussianWavepacket_x ħ _ γ q p α β hα x).deriv, ← conj_mul_self_eq]; ring
  rw [hmul, Complex.re_mul_ofReal, mul_sub, Complex.sub_re, show -Complex.I * (ħ : ℂ) *
      (Complex.I * ((p : ℂ) / (ħ : ℂ))) = (p : ℂ) by rw [show -Complex.I * (ħ : ℂ) * (Complex.I *
      ((p : ℂ) / (ħ : ℂ))) = (-(Complex.I * Complex.I)) * ((ħ : ℂ) * ((p : ℂ) / (ħ : ℂ))) by ring,
      Complex.I_mul_I, neg_neg, one_mul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hħ)],
    Complex.ofReal_re, show -Complex.I * (ħ : ℂ) * (2 * gaussianWidthA ħ α β * ((x : ℂ) -
      (q : ℂ))) = ((2 * ħ * (x - q) : ℝ) : ℂ) * (-Complex.I * gaussianWidthA ħ α β) by
      push_cast; ring, Complex.re_ofReal_mul, show (-Complex.I * gaussianWidthA ħ α β).re =
      (gaussianWidthA ħ α β).im by simp [Complex.mul_re], gaussianWidthA_im ħ hα.ne' β]
  field_simp [hħ, hα.ne']; ring

/-- Momentum expectation value `⟨p̂⟩ = p` on the normalized Gaussian wavepacket when `ħ ≠ 0`. -/
theorem expP_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (γ q p : ℝ) {α : ℝ} (hα : 0 < α)
    (β : ℝ) : expP ħ (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) = p := by
  let ψ := gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα
  rw [← integral_re_neg_I_hbar_conj_deriv ħ ψ]
  simp_rw [ψ, neg_I_hbar_mul_conj_deriv_gaussianWavepacket hħ γ q p hα β]
  simpa using gaussian_quad_moment_integral ħ γ q p hα β p (β / α) 0

/-- Quadratic momentum expectation value `⟨p̂²⟩ = p^2 + β^2 + ħ^2 / (4 α^2)` on the
normalized Gaussian wavepacket when `ħ ≠ 0`. -/
theorem expP2_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (γ q p : ℝ) {α : ℝ} (hα : 0 < α)
    (β : ℝ) : expP2 ħ (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) =
      p ^ 2 + β ^ 2 + ħ ^ 2 / (4 * α ^ 2) := by
  let ψ := gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα
  rw [expP2_apply, ← integral_const_mul]
  have hpt (x : ℝ) : ħ ^ 2 * ‖deriv ψ x‖ ^ 2 = (p ^ 2 + 2 * p * (β / α) * (x - q) +
      (β ^ 2 / α ^ 2 + ħ ^ 2 / (4 * α ^ 4)) * (x - q) ^ 2) * ‖ψ x‖ ^ 2 := by
    have hhd : (ħ : ℂ) * deriv ψ x = ((-(ħ / (2 * α ^ 2)) * (x - q) : ℝ) +
        Complex.I * (p + (β / α) * (x - q) : ℝ)) * ψ x := by
      rw [(hasDerivAt_gaussianWavepacket_x ħ _ γ q p α β hα x).deriv, ← mul_assoc,
        gaussianWidthA_eq]; push_cast; field_simp [hħ, hα.ne']; ring
    rw [show ħ ^ 2 * ‖deriv ψ x‖ ^ 2 = ‖(ħ : ℂ) * deriv ψ x‖ ^ 2 by rw [norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs], hhd, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]; ring
  dsimp only [ψ] at hpt; simp_rw [hpt]
  rw [gaussian_quad_moment_integral ħ γ q p hα β (p ^ 2) (2 * p * (β / α))
    (β ^ 2 / α ^ 2 + ħ ^ 2 / (4 * α ^ 4))]; field_simp [hα.ne']; ring

/-- Symmetrized dilation expectation value `⟨D̂⟩ = p * q + α * β` on the normalized Gaussian
wavepacket when `ħ ≠ 0`. -/
theorem expD_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (γ q p : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    expD ħ (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) = p * q + α * β := by
  rw [expD_eq_integral_x_mul_re]; simp_rw [neg_I_hbar_mul_conj_deriv_gaussianWavepacket hħ ..]
  rw [show p * q + α * β = p * q + (β / α) * α ^ 2 by field_simp [hα.ne'],
    ← gaussian_quad_moment_integral ħ γ q p hα β (p * q) (p + q * (β / α)) (β / α)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); field_simp [hα.ne']; ring

/-- Position variance `Var(x̂) = α ^ 2` on the normalized Gaussian wavepacket. -/
theorem expVarX_gaussianWavepacket (ħ γ q p : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    expVarX (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) = α ^ 2 := by
  rw [expVarX_apply, expX2_gaussianWavepacket, expX_gaussianWavepacket]; ring

/-- Momentum variance `Var(p̂) = β ^ 2 + ħ ^ 2 / (4 α ^ 2)` on the normalized Gaussian wavepacket
when `ħ ≠ 0`. -/
theorem expVarP_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (γ q p : ℝ) {α : ℝ} (hα : 0 < α)
    (β : ℝ) : expVarP ħ (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) =
      β ^ 2 + ħ ^ 2 / (4 * α ^ 2) := by
  rw [expVarP_apply, expP2_gaussianWavepacket hħ, expP_gaussianWavepacket hħ]; ring

/-- Uncertainty product `δx · δp = √(α² β² + ħ² / 4)` on the normalized Gaussian wavepacket when
`ħ ≠ 0`. -/
theorem uncertainty_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (γ q p : ℝ) {α : ℝ} (hα : 0 < α)
    (β : ℝ) : let ψ := gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα
    Real.sqrt (expVarX ψ) * Real.sqrt (expVarP ħ ψ) = Real.sqrt (α ^ 2 * β ^ 2 + ħ ^ 2 / 4) := by
  intro ψ; rw [expVarX_gaussianWavepacket, expVarP_gaussianWavepacket hħ,
    ← Real.sqrt_mul (sq_nonneg α)]; congr 1; field_simp [hα.ne']

private lemma schwartz_pos_var_integral (ψ : 𝓢(ℝ, ℂ)) (hnorm : normSqIntegral ψ = 1) :
    ∫ x : ℝ, ‖((x - expX ψ : ℝ) : ℂ) * ψ x‖ ^ 2 = expVarX ψ := by
  let q := expX ψ
  have hx1 := schwartz_poly_norm_sq_integrable ψ Complex.hasTemperateGrowth_ofReal
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2 * ‖ψ x‖ ^ 2) := schwartz_poly_norm_sq_integrable ψ
    (Complex.hasTemperateGrowth_ofReal.comp (Function.HasTemperateGrowth.id'.pow 2))
  change ∫ x : ℝ, ‖((x - q : ℝ) : ℂ) * ψ x‖ ^ 2 = expVarX ψ
  simp_rw [show ∀ x : ℝ, ‖((x - q : ℝ) : ℂ) * ψ x‖ ^ 2 = x ^ 2 * ‖ψ x‖ ^ 2 - 2 * q *
    (x * ‖ψ x‖ ^ 2) + q ^ 2 * ‖ψ x‖ ^ 2 from fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring]
  rw [integral_add (Integrable.sub' hx2 (hx1.const_mul (2 * q)))
      ((schwartz_norm_sq_integrable ψ).const_mul (q ^ 2)), integral_sub hx2
    (hx1.const_mul (2 * q)), integral_const_mul, integral_const_mul, ← expX2_apply, ← expX_apply,
    ← normSqIntegral_apply, hnorm, expVarX_apply]
  change expX2 ψ - 2 * q * q + q ^ 2 * 1 = expX2 ψ - q ^ 2; ring

private lemma schwartz_mom_var_integral (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (hnorm : normSqIntegral ψ = 1) :
    ∫ x : ℝ, ‖-Complex.I * (ħ : ℂ) * deriv ψ x - (expP ħ ψ : ℂ) * ψ x‖ ^ 2 = expVarP ħ ψ := by
  let p := expP ħ ψ
  have hpt (x : ℝ) : ‖-Complex.I * (ħ : ℂ) * deriv ψ x - (p : ℂ) * ψ x‖ ^ 2 = ħ ^ 2 *
      ‖deriv ψ x‖ ^ 2 - 2 * p * (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).re +
      p ^ 2 * ‖ψ x‖ ^ 2 := by
    let w : ℂ := -Complex.I * (ħ : ℂ) * deriv ψ x - (p : ℂ) * ψ x
    have hid : starRingEnd ℂ w * w = ((ħ ^ 2 * ‖deriv ψ x‖ ^ 2 + p ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) -
        (p : ℂ) * (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x) +
          starRingEnd ℂ (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x))) := by
      simp only [w, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_neg,
        Complex.conj_conj]; push_cast; simp only [← Complex.conj_mul']
      linear_combination -(ħ : ℂ) ^ 2 * (starRingEnd ℂ (deriv ψ x) * deriv ψ x) * Complex.I_sq
    rw [show ‖w‖ ^ 2 = (starRingEnd ℂ w * w).re by rw [conj_mul_self_eq, Complex.ofReal_re],
      hid, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re,
      Complex.conj_re]; ring
  have hi1 : Integrable (fun x : ℝ ↦ ħ ^ 2 * ‖deriv ψ x‖ ^ 2) :=
    ((schwartz_norm_sq_integrable (SchwartzMap.derivCLM ℂ ℂ ψ)).congr
      (ae_of_all _ fun x ↦ by simp only [SchwartzMap.derivCLM_apply])).const_mul (ħ ^ 2)
  have hi2 := (re_neg_I_hbar_conj_deriv_integrable ħ ψ).const_mul (2 * p)
  change ∫ x : ℝ, ‖-Complex.I * (ħ : ℂ) * deriv ψ x - (p : ℂ) * ψ x‖ ^ 2 = expVarP ħ ψ
  simp_rw [hpt]; rw [integral_add (Integrable.sub' hi1 hi2)
    ((schwartz_norm_sq_integrable ψ).const_mul (p ^ 2)), integral_sub hi1 hi2, integral_const_mul,
    integral_const_mul, integral_re_neg_I_hbar_conj_deriv, integral_const_mul, ← expP2_apply,
    ← normSqIntegral_apply, hnorm, expVarP_apply]
  change expP2 ħ ψ - 2 * p * p + p ^ 2 * 1 = expP2 ħ ψ - p ^ 2; ring

private lemma schwartz_commutator_re_integral (ψ : 𝓢(ℝ, ℂ)) (q : ℝ) :
    ∫ x : ℝ, (x - q) * (starRingEnd ℂ (ψ x) * deriv ψ x).re = -(1 / 2 : ℝ) * normSqIntegral ψ := by
  let f : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((x - q : ℝ) : ℂ)) ψ
  let ψbar : 𝓢(ℝ, ℂ) := ψ.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hf (x : ℝ) : f x = ((x - q : ℝ) : ℂ) * ψ x :=
    SchwartzMap.smulLeftCLM_apply_apply (smul_sub_const_tg q) ψ x
  have hψbar (x : ℝ) : ψbar x = starRingEnd ℂ (ψ x) := by simp [ψbar, SchwartzMap.postcompCLM_apply]
  have hdf (x : ℝ) : deriv f x = ψ x + ((x - q : ℝ) : ℂ) * deriv ψ x := by
    have hd : HasDerivAt (fun t : ℝ ↦ ((t - q : ℝ) : ℂ) * ψ t)
        (1 * ψ x + ((x - q : ℝ) : ℂ) * deriv ψ x) x := by
      convert (((hasDerivAt_id' x).sub_const q).ofReal_comp).mul (ψ.hasDerivAt x) using 1
    rw [show (⇑f) = fun t : ℝ ↦ ((t - q : ℝ) : ℂ) * ψ t from funext hf, hd.deriv, one_mul]
  have hdψbar (x : ℝ) : deriv ψbar x = starRingEnd ℂ (deriv ψ x) := by
    rw [show (⇑ψbar) = ⇑Complex.conjCLE ∘ ⇑ψ from funext hψbar,
      (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (ψ.hasDerivAt x)).deriv]; rfl
  have hi1 : Integrable (fun x : ℝ ↦ ψbar x * deriv f x) :=
    (conj_schwartz_integrable ψ (SchwartzMap.derivCLM ℂ ℂ f)).congr
      (ae_of_all _ fun x ↦ by simp_rw [hψbar, SchwartzMap.derivCLM_apply])
  have hi2 : Integrable (fun x : ℝ ↦ deriv ψbar x * f x) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) (SchwartzMap.derivCLM ℂ ℂ ψbar) f
      ).integrable.congr (ae_of_all _ fun x ↦ by simp [SchwartzMap.derivCLM_apply])
  have hlhs (x : ℝ) : (ψbar x * deriv f x).re =
      ‖ψ x‖ ^ 2 + (x - q) * (starRingEnd ℂ (ψ x) * deriv ψ x).re := by
    rw [hψbar, hdf, mul_add, Complex.add_re, conj_mul_self_eq, Complex.ofReal_re, ← mul_assoc,
      mul_comm (starRingEnd ℂ (ψ x)) _, mul_assoc, Complex.re_ofReal_mul]
  have hrhs (x : ℝ) : (deriv ψbar x * f x).re = (x - q) * (starRingEnd ℂ (ψ x) * deriv ψ x).re := by
    rw [hdψbar, hf, show starRingEnd ℂ (deriv ψ x) * (((x - q : ℝ) : ℂ) * ψ x) = ((x - q : ℝ) : ℂ)
      * starRingEnd ℂ (starRingEnd ℂ (ψ x) * deriv ψ x) by rw [map_mul, Complex.conj_conj]; ring,
      Complex.re_ofReal_mul, Complex.conj_re]
  have hibp := congrArg Complex.re (SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul ψbar f)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi1, Complex.neg_re,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi2] at hibp
  simp_rw [Complex.reCLM_apply, hlhs, hrhs] at hibp
  rw [integral_add (schwartz_norm_sq_integrable ψ) (hi2.re.congr (ae_of_all _ fun x ↦ by
    dsimp only; exact hrhs x)), ← normSqIntegral_apply] at hibp; linarith

/-- **Robertson–Schrödinger uncertainty inequality** for any normalized Schwartz wavepacket
`ψ : 𝓢(ℝ, ℂ)`: `(⟨D̂⟩ - ⟨x̂⟩⟨p̂⟩)² + ħ² / 4 ≤ Var(x̂) · Var(p̂)`. -/
theorem robertsonSchrodinger_uncertainty (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (hnorm : normSqIntegral ψ = 1) :
    (expD ħ ψ - expX ψ * expP ħ ψ) ^ 2 + ħ ^ 2 / 4 ≤ expVarX ψ * expVarP ħ ψ := by
  let q := expX ψ; let p := expP ħ ψ
  let u : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((x - q : ℝ) : ℂ)) ψ
  let v : 𝓢(ℝ, ℂ) := (-Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ ψ - (p : ℂ) • ψ
  have hu (x : ℝ) : u x = ((x - q : ℝ) : ℂ) * ψ x :=
    SchwartzMap.smulLeftCLM_apply_apply (smul_sub_const_tg q) ψ x
  have hv (x : ℝ) : v x = -Complex.I * (ħ : ℂ) * deriv ψ x - (p : ℂ) * ψ x := by
    simp [v, SchwartzMap.derivCLM_apply, mul_assoc]
  have huv (x : ℝ) : starRingEnd ℂ (u x) * v x = ((x - q : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ) *
      (starRingEnd ℂ (ψ x) * deriv ψ x)) - ((p * ((x - q) * ‖ψ x‖ ^ 2) : ℝ) : ℂ) := by
    rw [hu, hv, map_mul, Complex.conj_ofReal]; push_cast; rw [← Complex.conj_mul' (ψ x)]; ring
  let c : ℂ := ∫ x : ℝ, starRingEnd ℂ (u x) * v x
  have hc_re : c.re = expD ħ ψ - q * p := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (conj_schwartz_integrable u v)]
    have hidX : ∫ x : ℝ, (x - q) * ‖ψ x‖ ^ 2 = 0 := by
      rw [show (fun x : ℝ ↦ (x - q) * ‖ψ x‖ ^ 2) = fun x : ℝ ↦ x * ‖ψ x‖ ^ 2 - q * ‖ψ x‖ ^ 2
          by ext x; ring, integral_sub (schwartz_poly_norm_sq_integrable ψ
          Complex.hasTemperateGrowth_ofReal) ((schwartz_norm_sq_integrable ψ).const_mul q),
        integral_const_mul, ← expX_apply, ← normSqIntegral_apply, hnorm]; change q - q * 1 = 0; ring
    have hpt (x : ℝ) : (starRingEnd ℂ (u x) * v x).re = (x * (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ
        (ψ x) * deriv ψ x)).re - q * (-Complex.I * (ħ : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)).re)
        - p * ((x - q) * ‖ψ x‖ ^ 2) := by
      rw [huv, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
    simp_rw [Complex.reCLM_apply, hpt]
    rw [integral_sub
      (Integrable.sub' (re_x_neg_I_hbar_conj_deriv_integrable ħ ψ)
        ((re_neg_I_hbar_conj_deriv_integrable ħ ψ).const_mul q))
      ((schwartz_poly_norm_sq_integrable ψ (smul_sub_const_tg q)).const_mul p),
      integral_sub (re_x_neg_I_hbar_conj_deriv_integrable ħ ψ)
        ((re_neg_I_hbar_conj_deriv_integrable ħ ψ).const_mul q),
      ← expD_eq_integral_x_mul_re, integral_const_mul,
      integral_re_neg_I_hbar_conj_deriv, integral_const_mul, hidX, mul_zero, sub_zero]
  have hc_im : c.im = ħ / 2 := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (conj_schwartz_integrable u v)]
    have hpt (x : ℝ) : (starRingEnd ℂ (u x) * v x).im =
        -ħ * ((x - q) * (starRingEnd ℂ (ψ x) * deriv ψ x).re) := by
      rw [huv, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
      simp [Complex.mul_im]; ring
    simp_rw [Complex.imCLM_apply, hpt, integral_const_mul, schwartz_commutator_re_integral ψ q,
      hnorm]; ring
  have hcs : ‖c‖ ^ 2 ≤ (∫ x : ℝ, ‖u x‖ ^ 2) * (∫ x : ℝ, ‖v x‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_norm (𝕜 := ℂ) (u.toLp 2 volume) (v.toLp 2 volume)) 2
    have hL2 (w : 𝓢(ℝ, ℂ)) : ‖w.toLp 2 volume‖ ^ 2 = ∫ x : ℝ, ‖w x‖ ^ 2 := by
      rw [w.norm_toLp' (by norm_num) (by norm_num)]; simp only [ENNReal.toReal_ofNat]
      norm_num [← Real.sqrt_eq_rpow]; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [mul_pow, show inner ℂ (u.toLp 2 volume) (v.toLp 2 volume) = c by
      rw [SchwartzMap.inner_toL2_toL2_eq u v volume]; simp_rw [RCLike.inner_apply']; rfl,
      hL2 u, hL2 v] at hsq; exact hsq
  have hc_norm : ‖c‖ ^ 2 = (expD ħ ψ - q * p) ^ 2 + ħ ^ 2 / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc_re, hc_im]; ring
  have hu_norm : ∫ x : ℝ, ‖u x‖ ^ 2 = expVarX ψ := by
    simp_rw [hu]; exact schwartz_pos_var_integral ψ hnorm
  have hv_norm : ∫ x : ℝ, ‖v x‖ ^ 2 = expVarP ħ ψ := by
    simp_rw [hv]; exact schwartz_mom_var_integral ħ ψ hnorm
  rw [← hc_norm, ← hu_norm, ← hv_norm]; exact hcs

/-- **Heisenberg uncertainty principle** `|ħ| / 2 ≤ √Var(x̂) · √Var(p̂)` for any normalized
Schwartz wavepacket `ψ : 𝓢(ℝ, ℂ)`. -/
theorem heisenberg_uncertainty (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (hnorm : normSqIntegral ψ = 1) :
    |ħ| / 2 ≤ Real.sqrt (expVarX ψ) * Real.sqrt (expVarP ħ ψ) := by
  have hle : ħ ^ 2 / 4 ≤ expVarX ψ * expVarP ħ ψ := by
    linarith [robertsonSchrodinger_uncertainty ħ ψ hnorm, sq_nonneg (expD ħ ψ - expX ψ * expP ħ ψ)]
  have hsqrt := Real.sqrt_le_sqrt hle
  have h_abs : Real.sqrt (ħ ^ 2 / 4) = |ħ| / 2 := by
    rw [show ħ ^ 2 / 4 = (|ħ| / 2) ^ 2 by rw [div_pow, sq_abs]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hvarX_nonneg : 0 ≤ expVarX ψ := by
    rw [← schwartz_pos_var_integral ψ hnorm]; exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [h_abs, Real.sqrt_mul hvarX_nonneg] at hsqrt
  exact hsqrt

/-- Heisenberg uncertainty inequality `|ħ| / 2 ≤ δx · δp` for normalized Gaussian wavepackets. -/
theorem heisenberg_gaussianWavepacket (ħ γ q p : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    let ψ := gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα
    |ħ| / 2 ≤ Real.sqrt (expVarX ψ) * Real.sqrt (expVarP ħ ψ) :=
  heisenberg_uncertainty ħ _ (normSqIntegral_gaussianWavepacket_normalized ħ γ q p α β hα)

/-! ### 3. Exact Schrödinger PDE ↔ Gaussian ODEs and Ermakov–Clock Reduction -/

private noncomputable def gaussTimeCoeff (ħ q α β q' p' α' β' γ' y : ℝ) : ℂ :=
  (((-α' / (2 * α) : ℝ) : ℂ) + Complex.I * (γ' : ℂ) +
    Complex.I * (((y : ℂ) + (q : ℂ)) * (p' : ℂ) / (ħ : ℂ)) -
    (((-α' / (2 * α ^ 3) : ℝ) : ℂ) - Complex.I * (((β' * α - β * α') /
      (2 * ħ * α ^ 2) : ℝ) : ℂ)) * (y : ℂ) ^ 2 + 2 * gaussianWidthA ħ α β * (q' : ℂ) * (y : ℂ))

private def isGaussianODEAt (ħ m ω_t q p α β q' p' α' β' γ' : ℝ) : Prop :=
  q' = p / m ∧ p' = -m * ω_t ^ 2 * q ∧ α' = β / m ∧
    β' = -m * ω_t ^ 2 * α + ħ ^ 2 / (4 * m * α ^ 3) ∧
    γ' = -((p ^ 2 / (2 * m) - (1 / 2 : ℝ) * m * ω_t ^ 2 * q ^ 2)) / ħ - ħ / (4 * m * α ^ 2)

private lemma hasDerivAt_gaussianNormFactor {α : ℝ → ℝ} {t : ℝ} (hαt : 0 < α t)
    (hαd : DifferentiableAt ℝ α t) : HasDerivAt (fun s ↦ gaussianNormFactor (α s))
      (-(deriv α t / (2 * α t)) * gaussianNormFactor (α t)) t := by
  have hu : 0 < α t * Real.sqrt (2 * Real.pi) := mul_pos hαt (Real.sqrt_pos.mpr (by positivity))
  rw [show (fun s ↦ gaussianNormFactor (α s)) = fun s ↦ (Real.sqrt (α s * Real.sqrt
      (2 * Real.pi)))⁻¹ from funext fun s ↦ by rw [gaussianNormFactor_apply, one_div]]
  refine (((Real.hasDerivAt_sqrt hu.ne').comp t (hαd.hasDerivAt.mul_const _)).inv
    (Real.sqrt_ne_zero'.mpr hu)).congr_deriv ?_; dsimp only [Function.comp_def]
  rw [gaussianNormFactor_apply, Real.sq_sqrt hu.le]
  field_simp [hαt.ne', Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi) |>.ne',
    Real.sqrt_ne_zero'.mpr hu]

private lemma hasDerivAt_gaussianWavepacket_t {ħ : ℝ} (hħ : ħ ≠ 0) {q p α β γ : ℝ → ℝ}
    {t : ℝ} (hαt : 0 < α t) (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t)
    (hαd : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t)
    (hγ : DifferentiableAt ℝ γ t) (x : ℝ) :
    let ψ_raw := fun s y : ℝ ↦ (gaussianNormFactor (α s) : ℂ) *
      Complex.exp (Complex.I * (γ s : ℂ)) * Complex.exp (Complex.I * ((y : ℂ) * (p s : ℂ) /
      (ħ : ℂ))) * Complex.exp (-gaussianWidthA ħ (α s) (β s) * ((y : ℂ) - (q s : ℂ)) ^ 2)
    HasDerivAt (fun s ↦ ψ_raw s x) (gaussTimeCoeff ħ (q t) (α t) (β t) (deriv q t) (deriv p t)
      (deriv α t) (deriv β t) (deriv γ t) (x - q t) * ψ_raw t x) t := by
  intro ψ_raw
  have hdA_re : HasDerivAt (fun s ↦ 1 / (4 * (α s) ^ 2)) (-deriv α t / (2 * (α t) ^ 3)) t := by
    rw [show (fun s ↦ 1 / (4 * (α s) ^ 2)) = fun s ↦ (4 * (α s) ^ 2)⁻¹ by ext s; rw [one_div]]
    have hd4 : HasDerivAt (fun s ↦ 4 * (α s) ^ 2) (8 * α t * deriv α t) t :=
      ((hαd.hasDerivAt.fun_pow 2).const_mul 4).congr_deriv (by simp [Nat.cast_ofNat]; ring)
    exact (hd4.inv (by positivity)).congr_deriv (by field_simp [hαt.ne']; ring)
  have hdA_im : HasDerivAt (fun s ↦ β s / (2 * ħ * α s))
      ((deriv β t * α t - β t * deriv α t) / (2 * ħ * (α t) ^ 2)) t :=
    (hβ.hasDerivAt.div (hαd.hasDerivAt.const_mul (2 * ħ))
      (by positivity : 2 * ħ * α t ≠ 0)).congr_deriv (by field_simp [hħ, hαt.ne'])
  let dA : ℂ := ((-deriv α t / (2 * (α t) ^ 3) : ℝ) : ℂ) -
    Complex.I * (((deriv β t * α t - β t * deriv α t) / (2 * ħ * (α t) ^ 2) : ℝ) : ℂ)
  have hdA : HasDerivAt (fun s ↦ gaussianWidthA ħ (α s) (β s)) dA t := by
    rw [show (fun s ↦ gaussianWidthA ħ (α s) (β s)) = fun s ↦ ((1 / (4 * (α s) ^ 2) : ℝ) : ℂ) -
      Complex.I * ((β s / (2 * ħ * α s) : ℝ) : ℂ) from funext fun s ↦ gaussianWidthA_eq ..]
    exact hdA_re.ofReal_comp.sub (hdA_im.ofReal_comp.const_mul Complex.I)
  have hdq : HasDerivAt (fun s ↦ ((x : ℂ) - (q s : ℂ)) ^ 2)
      (-2 * ((deriv q t : ℝ) : ℂ) * ((x : ℂ) - (q t : ℂ))) t :=
    (((hasDerivAt_const t (x : ℂ)).sub hq.hasDerivAt.ofReal_comp).pow 2).congr_deriv
      (by simp only [Pi.sub_apply]; push_cast; ring)
  have hexp_t : HasDerivAt
      (fun s ↦ Complex.exp (-gaussianWidthA ħ (α s) (β s) * ((x : ℂ) - (q s : ℂ)) ^ 2))
      ((-dA * ((x : ℂ) - (q t : ℂ)) ^ 2 -
        gaussianWidthA ħ (α t) (β t) * (-2 * ((deriv q t : ℝ) : ℂ) * ((x : ℂ) - (q t : ℂ)))) *
        Complex.exp (-gaussianWidthA ħ (α t) (β t) * ((x : ℂ) - (q t : ℂ)) ^ 2)) t := by
    refine ((hdA.neg.mul hdq).cexp).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.mul_apply]; ring
  exact (((((hasDerivAt_gaussianNormFactor hαt hαd).ofReal_comp.mul
    (hγ.hasDerivAt.ofReal_comp.const_mul Complex.I).cexp).mul
    (((hp.hasDerivAt.ofReal_comp.const_mul (x : ℂ)).div_const (ħ : ℂ)).const_mul
      Complex.I).cexp).mul hexp_t)).congr_deriv (by
    dsimp only [ψ_raw, Pi.mul_apply, gaussTimeCoeff, dA]; push_cast; ring)

private lemma eq_of_mul_sub_eq_zero {a b c : ℝ} (ha : a ≠ 0) (h : a * (b - c) = 0) : b = c :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)

private lemma schrodinger_gaussian_pointwise_iff {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    {ω_t q q' p p' α α' β β' γ' : ℝ} (hαt : 0 < α) :
    (∀ y : ℝ, Complex.I * (ħ : ℂ) * gaussTimeCoeff ħ q α β q' p' α' β' γ' y =
      -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * (-2 * gaussianWidthA ħ α β +
        (Complex.I * ((p : ℂ) / (ħ : ℂ)) - 2 * gaussianWidthA ħ α β * (y : ℂ)) ^ 2) +
        (1 / 2 : ℂ) * (m : ℂ) * ((ω_t : ℂ) ^ 2) * (((y : ℂ) + (q : ℂ)) ^ 2)) ↔
      isGaussianODEAt ħ m ω_t q p α β q' p' α' β' γ' := by
  let re₀ := -ħ * γ' - q * p' - (p ^ 2 / (2 * m) + 1 / 2 * m * ω_t ^ 2 * q ^ 2 +
    ħ ^ 2 / (4 * m * α ^ 2))
  let im₀ := -ħ * α' / (2 * α) + ħ * β / (2 * m * α)
  let re₁ := -p' + β * q' / α - (p * β / (m * α) + m * ω_t ^ 2 * q)
  let im₁ := ħ * q' / (2 * α ^ 2) - ħ * p / (2 * m * α ^ 2)
  let re₂ := -β' / (2 * α) + β * α' / (2 * α ^ 2) - (-ħ ^ 2 / (8 * m * α ^ 4) +
    β ^ 2 / (2 * m * α ^ 2) + 1 / 2 * m * ω_t ^ 2)
  let im₂ := ħ * α' / (2 * α ^ 3) - ħ * β / (2 * m * α ^ 3)
  let c₀ : ℂ := (re₀ : ℂ) + Complex.I * (im₀ : ℂ)
  let c₁ : ℂ := (re₁ : ℂ) + Complex.I * (im₁ : ℂ)
  let c₂ : ℂ := (re₂ : ℂ) + Complex.I * (im₂ : ℂ)
  have hpoly (y : ℝ) : Complex.I * (ħ : ℂ) * gaussTimeCoeff ħ q α β q' p' α' β' γ' y -
      (-((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * (-2 * gaussianWidthA ħ α β +
        (Complex.I * ((p : ℂ) / (ħ : ℂ)) - 2 * gaussianWidthA ħ α β * (y : ℂ)) ^ 2) +
        (1 / 2 : ℂ) * (m : ℂ) * ((ω_t : ℂ) ^ 2) * (((y : ℂ) + (q : ℂ)) ^ 2)) =
      c₀ + c₁ * (y : ℂ) + c₂ * (y : ℂ) ^ 2 := by
    dsimp only [gaussTimeCoeff]; rw [gaussianWidthA_eq]
    simp only [c₀, c₁, c₂, re₀, im₀, re₁, im₁, re₂, im₂]
    push_cast; field_simp [hħ.ne', hm.ne', hαt.ne']; ring_nf; rw [Complex.I_sq]; ring
  have hquad : (∀ y : ℝ, c₀ + c₁ * (y : ℂ) + c₂ * (y : ℂ) ^ 2 = 0) ↔
      (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) := by
    refine ⟨fun h ↦ ?_, fun ⟨hc0, hc1, hc2⟩ y ↦ by simp [hc0, hc1, hc2]⟩
    have h0 := h 0; have h1 := h 1; have hm1 := h (-1)
    simp only [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, mul_zero, mul_one,
      mul_neg, add_zero, neg_sq, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0 h1 hm1
    exact ⟨h0, by linear_combination (h1 - hm1) / 2, by linear_combination (h1 + hm1) / 2 - h0⟩
  have hcomp : (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ↔
      (re₀ = 0 ∧ im₀ = 0 ∧ re₁ = 0 ∧ im₁ = 0 ∧ re₂ = 0 ∧ im₂ = 0) := by
    have hreim (a b : ℝ) : (a : ℂ) + Complex.I * (b : ℂ) = 0 ↔ a = 0 ∧ b = 0 := by
      simp [Complex.ext_iff, Complex.mul_re, Complex.mul_im]
    simp only [c₀, c₁, c₂, hreim, and_assoc]
  have halg : (re₀ = 0 ∧ im₀ = 0 ∧ re₁ = 0 ∧ im₁ = 0 ∧ re₂ = 0 ∧ im₂ = 0) ↔
      isGaussianODEAt ħ m ω_t q p α β q' p' α' β' γ' := by
    dsimp only [isGaussianODEAt]; constructor
    · rintro ⟨hre0, him0, hre1, him1, hre2, _⟩
      dsimp [re₀, im₀, re₁, im₁, re₂, im₂] at hre0 him0 hre1 him1 hre2
      have hq' : q' = p / m := eq_of_mul_sub_eq_zero hħ.ne'
        (by field_simp [hm.ne', hαt.ne'] at him1 ⊢; ring_nf at him1 ⊢; linarith)
      have hα' : α' = β / m := eq_of_mul_sub_eq_zero hħ.ne'
        (by field_simp [hm.ne', hαt.ne'] at him0 ⊢; ring_nf at him0 ⊢; linarith)
      have hp' : p' = -m * ω_t ^ 2 * q := eq_of_mul_sub_eq_zero (mul_ne_zero hm.ne' hαt.ne')
        (by rw [hq'] at hre1; field_simp [hm.ne', hαt.ne'] at hre1 ⊢; ring_nf at hre1 ⊢; linarith)
      have hβ' : β' = -m * ω_t ^ 2 * α + ħ ^ 2 / (4 * m * α ^ 3) := eq_of_mul_sub_eq_zero
        (by positivity : 4 * m * α ^ 3 ≠ 0)
        (by rw [hα'] at hre2; field_simp [hm.ne', hαt.ne'] at hre2 ⊢; ring_nf at hre2 ⊢; linarith)
      have hγ' : γ' = -((p ^ 2 / (2 * m) - (1 / 2 : ℝ) * m * ω_t ^ 2 * q ^ 2)) / ħ -
          ħ / (4 * m * α ^ 2) := eq_of_mul_sub_eq_zero hħ.ne' (by
        rw [hp'] at hre0; field_simp [hħ.ne', hm.ne', hαt.ne'] at hre0 ⊢; ring_nf at hre0 ⊢
        linarith)
      exact ⟨hq', hp', hα', hβ', hγ'⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · dsimp [re₀, im₀, re₁, im₁, re₂, im₂]; field_simp [hħ.ne', hm.ne', hαt.ne']; ring
  exact (forall_congr' fun y ↦ by rw [← sub_eq_zero, hpoly y]).trans
    (hquad.trans (hcomp.trans halg))

private lemma isSchrodingerSolOn_gaussian_pointwise_iff {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    {ω q p α β γ : ℝ → ℝ} {I : Set ℝ} (hα : ∀ t ∈ I, 0 < α t) {ψ : ℝ → ℝ → ℂ}
    (hψ_t : ∀ t ∈ I, ∀ x : ℝ, HasDerivAt (fun s ↦ ψ s x) (gaussTimeCoeff ħ (q t) (α t) (β t)
      (deriv q t) (deriv p t) (deriv α t) (deriv β t) (deriv γ t) (x - q t) * ψ t x) t)
    (hψ_x : ∀ t ∈ I, ∀ x : ℝ, ψ t x ≠ 0 ∧
      HasDerivAt (ψ t) ((Complex.I * ((p t : ℂ) / (ħ : ℂ)) -
        2 * gaussianWidthA ħ (α t) (β t) * ((x : ℂ) - (q t : ℂ))) * ψ t x) x ∧
      HasDerivAt (deriv (ψ t)) ((-2 * gaussianWidthA ħ (α t) (β t) +
        (Complex.I * ((p t : ℂ) / (ħ : ℂ)) -
          2 * gaussianWidthA ħ (α t) (β t) * ((x : ℂ) - (q t : ℂ))) ^ 2) * ψ t x) x) :
    IsSchrodingerSolOn ħ m ω ψ I ↔ ∀ t ∈ I, isGaussianODEAt ħ m (ω t) (q t) (p t) (α t) (β t)
      (deriv q t) (deriv p t) (deriv α t) (deriv β t) (deriv γ t) := by
  rw [isSchrodingerSolOn_iff]
  refine forall₂_congr fun t ht ↦ Iff.trans ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    (schrodinger_gaussian_pointwise_iff hħ hm (hα t ht))
  · obtain ⟨_, _, _, hpde⟩ := h (y + q t); obtain ⟨hne, _, hdxx⟩ := hψ_x t ht (y + q t)
    rw [(hψ_t t ht (y + q t)).deriv, hdxx.deriv, add_sub_cancel_right] at hpde
    apply mul_right_cancel₀ hne; push_cast at hpde ⊢; linear_combination hpde
  · obtain ⟨_, hdx, hdxx⟩ := hψ_x t ht x
    refine ⟨(hψ_t t ht x).differentiableAt, hdx.differentiableAt, hdxx.differentiableAt, ?_⟩
    rw [(hψ_t t ht x).deriv, hdxx.deriv]
    have hy := congrArg (· * ψ t x) (h (x - q t)); push_cast at hy ⊢; linear_combination hy

private lemma hasDerivAt_gaussianWavepacket_xx (ħ N : ℝ) (hN : N ≠ 0) (γ q p : ℝ)
    {α : ℝ} (hα : 0 < α) (β x : ℝ) :
    let ψ := gaussianWavepacket ħ N γ q p α β hα
    ψ x ≠ 0 ∧ HasDerivAt ψ ((Complex.I * ((p : ℂ) / (ħ : ℂ)) -
        2 * gaussianWidthA ħ α β * ((x : ℂ) - (q : ℂ))) * ψ x) x ∧
      HasDerivAt (deriv ψ) ((-2 * gaussianWidthA ħ α β + (Complex.I * ((p : ℂ) / (ħ : ℂ)) -
        2 * gaussianWidthA ħ α β * ((x : ℂ) - (q : ℂ))) ^ 2) * ψ x) x := by
  intro ψ
  have hne : ψ x ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h0; rw [norm_sq_gaussianWavepacket] at hnorm
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_eq_zero,
      sq_eq_zero_iff] at hnorm; exact hnorm.elim hN (Real.exp_pos _).ne'
  refine ⟨hne, hasDerivAt_gaussianWavepacket_x ħ N γ q p α β hα x, ?_⟩
  rw [show deriv (⇑ψ) = fun t : ℝ ↦ (Complex.I * ((p : ℂ) / (ħ : ℂ)) -
      2 * gaussianWidthA ħ α β * ((t : ℂ) - (q : ℂ))) * ψ t from
    funext fun t ↦ (hasDerivAt_gaussianWavepacket_x ħ N γ q p α β hα t).deriv]
  convert ((hasDerivAt_const x (Complex.I * ((p : ℂ) / (ħ : ℂ)))).sub
    (((hasDerivAt_id' x).ofReal_comp.sub_const (q : ℂ)).const_mul
      (2 * gaussianWidthA ħ α β))).mul
    (hasDerivAt_gaussianWavepacket_x ħ N γ q p α β hα x) using 1
  simp only [Pi.sub_apply]; push_cast; ring

/-- Exact equivalence between solving the 1D harmonic Schrödinger PDE on `I` and the Gaussian
parameter ODE system for `q`, `p`, `α`, `β`, `γ`. -/
theorem isSchrodingerSolOn_gaussianWavepacket_iff {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    {ω q p α β γ : ℝ → ℝ} {I : Set ℝ} (hq : ∀ t ∈ I, DifferentiableAt ℝ q t)
    (hp : ∀ t ∈ I, DifferentiableAt ℝ p t) (hαd : ∀ t ∈ I, DifferentiableAt ℝ α t)
    (hβ : ∀ t ∈ I, DifferentiableAt ℝ β t) (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t)
    (hα : ∀ t : ℝ, 0 < α t) :
    IsSchrodingerSolOn ħ m ω
      (fun t x ↦ gaussianWavepacket ħ (gaussianNormFactor (α t)) (γ t) (q t) (p t)
        (α t) (β t) (hα t) x) I ↔
      ∀ t ∈ I, deriv q t = p t / m ∧ deriv p t = -m * (ω t) ^ 2 * q t ∧
        deriv α t = β t / m ∧
        deriv β t = -m * (ω t) ^ 2 * α t + ħ ^ 2 / (4 * m * (α t) ^ 3) ∧
        deriv γ t = -((p t) ^ 2 / (2 * m) - (1 / 2 : ℝ) * m * (ω t) ^ 2 * (q t) ^ 2) / ħ -
          ħ / (4 * m * (α t) ^ 2) := by
  refine (isSchrodingerSolOn_gaussian_pointwise_iff hħ hm (fun t _ ↦ hα t) (fun t ht x ↦ ?_)
    (fun t _ x ↦ hasDerivAt_gaussianWavepacket_xx ħ (gaussianNormFactor (α t))
      (by rw [gaussianNormFactor_apply]; have := hα t; positivity)
      (γ t) (q t) (p t) (hα t) (β t) x)).trans (Iff.of_eq rfl)
  simpa only [gaussianWavepacket_apply, Complex.ofReal_div, Complex.ofReal_mul] using
    hasDerivAt_gaussianWavepacket_t hħ.ne' (hα t) (hq t ht) (hp t ht) (hαd t ht)
      (hβ t ht) (hγ t ht) x

/-- Local version of `isSchrodingerSolOn_gaussianWavepacket_iff` on an open set `I`, requiring
`0 < α t` only on `I`. -/
theorem isSchrodingerSolOn_gaussianWavepacket_iff_of_eqOn {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    {ω q p α β γ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hq : ∀ t ∈ I, DifferentiableAt ℝ q t)
    (hp : ∀ t ∈ I, DifferentiableAt ℝ p t) (hαd : ∀ t ∈ I, DifferentiableAt ℝ α t)
    (hβ : ∀ t ∈ I, DifferentiableAt ℝ β t) (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t)
    (hα : ∀ t ∈ I, 0 < α t) {ψ : ℝ → ℝ → ℂ}
    (hψ : ∀ t (ht : t ∈ I) (x : ℝ), ψ t x =
      gaussianWavepacket ħ (gaussianNormFactor (α t)) (γ t) (q t) (p t) (α t) (β t)
        (hα t ht) x) :
    IsSchrodingerSolOn ħ m ω ψ I ↔
      ∀ t ∈ I, deriv q t = p t / m ∧ deriv p t = -m * (ω t) ^ 2 * q t ∧
        deriv α t = β t / m ∧
        deriv β t = -m * (ω t) ^ 2 * α t + ħ ^ 2 / (4 * m * (α t) ^ 3) ∧
        deriv γ t = -((p t) ^ 2 / (2 * m) - (1 / 2 : ℝ) * m * (ω t) ^ 2 * (q t) ^ 2) / ħ -
          ħ / (4 * m * (α t) ^ 2) := by
  refine (isSchrodingerSolOn_gaussian_pointwise_iff hħ hm hα (fun t ht x ↦ ?_)
    (fun t ht x ↦ ?_)).trans (Iff.of_eq rfl)
  · have hev : (fun s ↦ ψ s x) =ᶠ[𝓝 t] fun s ↦ (gaussianNormFactor (α s) : ℂ) *
        Complex.exp (Complex.I * (γ s : ℂ)) * Complex.exp (Complex.I * ((x : ℂ) * (p s : ℂ) /
        (ħ : ℂ))) * Complex.exp (-gaussianWidthA ħ (α s) (β s) * ((x : ℂ) - (q s : ℂ)) ^ 2) :=
      Eventually.mono (hI.mem_nhds ht) fun s hs ↦ by
        dsimp only; rw [hψ s hs x, gaussianWavepacket_apply]
    simpa only [hψ t ht x, gaussianWavepacket_apply, Complex.ofReal_div, Complex.ofReal_mul] using
      (hasDerivAt_gaussianWavepacket_t hħ.ne' (hα t ht) (hq t ht) (hp t ht) (hαd t ht)
        (hβ t ht) (hγ t ht) x).congr_of_eventuallyEq hev
  · rw [show ψ t = ⇑(gaussianWavepacket ħ (gaussianNormFactor (α t)) (γ t) (q t) (p t)
      (α t) (β t) (hα t ht)) from funext (hψ t ht)]
    exact hasDerivAt_gaussianWavepacket_xx ħ (gaussianNormFactor (α t))
      (by rw [gaussianNormFactor_apply]; have := hα t ht; positivity)
      (γ t) (q t) (p t) (hα t ht) (β t) x

/-- On an open set `I`, the `(q, p)` Gaussian ODE subsystem implies that `q` solves the linear
auxiliary Hill ODE `q'' + ω² q = 0`. -/
theorem isHillLinearSolOn_of_gaussianODE {m : ℝ} (hm : m ≠ 0) {ω q p : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hq : ∀ t ∈ I, DifferentiableAt ℝ q t) (hp : ∀ t ∈ I, DifferentiableAt ℝ p t)
    (hdq : ∀ t ∈ I, deriv q t = p t / m) (hdp : ∀ t ∈ I, deriv p t = -m * (ω t) ^ 2 * q t) :
    ODE.IsHillLinearSolOn (fun t ↦ (ω t) ^ 2) q I := by
  rw [ODE.isHillLinearSolOn_iff]; intro t ht
  have hd : HasDerivAt (deriv q) (deriv p t / m) t := ((hp t ht).hasDerivAt.div_const
    m).congr_of_eventuallyEq (Eventually.mono (hI.mem_nhds ht) fun s hs ↦ hdq s hs)
  refine ⟨hq t ht, hd.differentiableAt, ?_⟩; rw [hd.deriv, hdp t ht]; field_simp [hm]; ring

/-- On an open set `I`, the `(α, β)` Gaussian ODE subsystem implies that `α` solves the
Ermakov–Pinney ODE `α'' + ω² α = (ħ / (2 m))² α⁻³`. -/
theorem isErmakovSolOn_of_gaussianODE {ħ m : ℝ} (hm : m ≠ 0) {ω α β : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hα : ∀ t ∈ I, α t ≠ 0) (hαd : ∀ t ∈ I, DifferentiableAt ℝ α t)
    (hβ : ∀ t ∈ I, DifferentiableAt ℝ β t) (hdα : ∀ t ∈ I, deriv α t = β t / m)
    (hdβ : ∀ t ∈ I, deriv β t = -m * (ω t) ^ 2 * α t + ħ ^ 2 / (4 * m * (α t) ^ 3)) :
    ODE.IsErmakovSolOn (fun t ↦ (ω t) ^ 2) ((ħ / (2 * m)) ^ 2) α I := by
  rw [ODE.isErmakovSolOn_iff]; intro t ht
  have hd : HasDerivAt (deriv α) (deriv β t / m) t := ((hβ t ht).hasDerivAt.div_const
    m).congr_of_eventuallyEq (Eventually.mono (hI.mem_nhds ht) fun s hs ↦ hdα s hs)
  refine ⟨hα t ht, hαd t ht, hd.differentiableAt, ?_⟩
  rw [hd.deriv, hdβ t ht, zpow_neg, zpow_ofNat]; field_simp [hm, hα t ht]; ring

/-- The synchronizing clock `synchroClock α t₀ t` is `4` times the integral of `Re(A)` along the
Gaussian trajectory. -/
theorem synchroClock_eq_integral_gaussianWidthA_re (ħ : ℝ) (α β : ℝ → ℝ) (t₀ t : ℝ) :
    synchroClock α t₀ t = ∫ s in t₀..t, 4 * (gaussianWidthA ħ (α s) (β s)).re := by
  rw [synchroClock_apply]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [gaussianWidthA_re, zpow_neg, zpow_ofNat]; by_cases h0 : α s = 0 <;> simp [h0]
  field_simp [h0]

/-! ### 4. Doubled Classical Phase Space and Effective Hamiltonian -/

section DoubledPhaseSpace

open TauCeti.SymplecticForm ContinuousLinearMap

private lemma hasFDerivAt_coord_q (z : (ℝ × ℝ) × (ℝ × ℝ)) : HasFDerivAt
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.1.1) ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) z :=
  (hasFDerivAt_fst (p := z)).fst
private lemma hasFDerivAt_coord_p (z : (ℝ × ℝ) × (ℝ × ℝ)) : HasFDerivAt
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.1.2) ((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) z :=
  (hasFDerivAt_fst (p := z)).snd
private lemma hasFDerivAt_coord_alpha (z : (ℝ × ℝ) × (ℝ × ℝ)) : HasFDerivAt
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.2.1) ((fst ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) z :=
  (hasFDerivAt_snd (p := z)).fst
private lemma hasFDerivAt_coord_beta (z : (ℝ × ℝ) × (ℝ × ℝ)) : HasFDerivAt
    (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.2.2) ((snd ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) z :=
  (hasFDerivAt_snd (p := z)).snd
private lemma hvf_coord_p (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm.hamiltonianVectorField (fun w ↦ w.1.2) z = ((1, 0), (0, 0)) := by
  rw [eq_comm, eq_hamiltonianVectorField_iff, (hasFDerivAt_coord_p z).fderiv]
  intro v; simp [doubledSymplecticForm_apply]
private lemma hvf_coord_alpha (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm.hamiltonianVectorField (fun w ↦ w.2.1) z = ((0, 0), (0, -1)) := by
  rw [eq_comm, eq_hamiltonianVectorField_iff, (hasFDerivAt_coord_alpha z).fderiv]
  intro v; simp [doubledSymplecticForm_apply]
private lemma hvf_coord_beta (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm.hamiltonianVectorField (fun w ↦ w.2.2) z = ((0, 0), (1, 0)) := by
  rw [eq_comm, eq_hamiltonianVectorField_iff, (hasFDerivAt_coord_beta z).fderiv]
  intro v; simp [doubledSymplecticForm_apply]

/-- Canonical doubled Poisson bracket `{q, p} = 1` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
theorem doubledSymplecticForm_poissonBracket_q_p (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm.poissonBracket (fun w ↦ w.1.1) (fun w ↦ w.1.2) z = 1 := by
  rw [poissonBracket_eq_fderiv, hvf_coord_p, (hasFDerivAt_coord_q z).fderiv]; simp

/-- Canonical doubled Poisson bracket `{α, β} = 1` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
theorem doubledSymplecticForm_poissonBracket_alpha_beta (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm.poissonBracket (fun w ↦ w.2.1) (fun w ↦ w.2.2) z = 1 := by
  rw [poissonBracket_eq_fderiv, hvf_coord_beta, (hasFDerivAt_coord_alpha z).fderiv]; simp

/-- Vanishing cross Poisson bracket `{q, α} = 0` on the doubled phase space. -/
theorem doubledSymplecticForm_poissonBracket_q_alpha (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm.poissonBracket (fun w ↦ w.1.1) (fun w ↦ w.2.1) z = 0 := by
  rw [poissonBracket_eq_fderiv, hvf_coord_alpha, (hasFDerivAt_coord_q z).fderiv]; simp

/-- Vanishing cross Poisson bracket `{q, β} = 0` on the doubled phase space. -/
theorem doubledSymplecticForm_poissonBracket_q_beta (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm.poissonBracket (fun w ↦ w.1.1) (fun w ↦ w.2.2) z = 0 := by
  rw [poissonBracket_eq_fderiv, hvf_coord_beta, (hasFDerivAt_coord_q z).fderiv]; simp

/-- Vanishing cross Poisson bracket `{p, α} = 0` on the doubled phase space. -/
theorem doubledSymplecticForm_poissonBracket_p_alpha (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm.poissonBracket (fun w ↦ w.1.2) (fun w ↦ w.2.1) z = 0 := by
  rw [poissonBracket_eq_fderiv, hvf_coord_alpha, (hasFDerivAt_coord_p z).fderiv]; simp

/-- Vanishing cross Poisson bracket `{p, β} = 0` on the doubled phase space. -/
theorem doubledSymplecticForm_poissonBracket_p_beta (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm.poissonBracket (fun w ↦ w.1.2) (fun w ↦ w.2.2) z = 0 := by
  rw [poissonBracket_eq_fderiv, hvf_coord_beta, (hasFDerivAt_coord_p z).fderiv]; simp

/-- Fréchet derivative of the effective doubled Hamiltonian `doubledEffHam ħ m ω_t` at any point
with `m ≠ 0` and `z.2.1 ≠ 0`. -/
theorem hasFDerivAt_doubledEffHam (ħ : ℝ) {m : ℝ} (hm : m ≠ 0) (ω_t : ℝ)
    {z : (ℝ × ℝ) × (ℝ × ℝ)} (hα : z.2.1 ≠ 0) :
    HasFDerivAt (doubledEffHam ħ m ω_t)
      ((m * ω_t ^ 2 * z.1.1) • ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        (z.1.2 / m) • ((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        (m * ω_t ^ 2 * z.2.1 - ħ ^ 2 / (4 * m * z.2.1 ^ 3)) •
          ((fst ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        (z.2.2 / m) • ((snd ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) z := by
  have hsum := ((((hasFDerivAt_coord_p z).pow 2).const_mul (1 / (2 * m))).add
    (((hasFDerivAt_coord_q z).pow 2).const_mul ((1 / 2 : ℝ) * m * ω_t ^ 2))).add
      ((((hasFDerivAt_coord_beta z).pow 2).const_mul (1 / (2 * m))).add
        (((hasFDerivAt_coord_alpha z).pow 2).const_mul ((1 / 2 : ℝ) * m * ω_t ^ 2))) |>.add
    (((hasDerivAt_inv (by positivity : 8 * m * z.2.1 ^ 2 ≠ 0)).comp_hasFDerivAt z
      (((hasFDerivAt_coord_alpha z).pow 2).const_mul (8 * m))).const_mul (ħ ^ 2))
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
  · simp only [Pi.add_apply, doubledEffHam_apply, classicalHarmonicHam_apply, effQuantumHam_apply,
      Function.comp_def, div_eq_mul_inv, mul_inv]; ring
  · apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, comp_apply, coe_fst', coe_snd', smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hm, hα]; ring

/-- The Hamiltonian vector field of `doubledEffHam ħ m ω_t` with respect to `doubledSymplecticForm`
at `((q, p), (α, β))` (`m ≠ 0`, `α ≠ 0`) equals
`((p / m, -m * ω_t^2 * q), (β / m, -m * ω_t^2 * α + ħ^2 / (4 * m * α^3)))`. -/
theorem hamiltonianVectorField_doubledEffHam (ħ : ℝ) {m : ℝ} (hm : m ≠ 0) (ω_t : ℝ)
    {z : (ℝ × ℝ) × (ℝ × ℝ)} (hα : z.2.1 ≠ 0) :
    doubledSymplecticForm.hamiltonianVectorField (doubledEffHam ħ m ω_t) z =
      ((z.1.2 / m, -m * ω_t ^ 2 * z.1.1),
        (z.2.2 / m, -m * ω_t ^ 2 * z.2.1 + ħ ^ 2 / (4 * m * z.2.1 ^ 3))) := by
  rw [eq_comm, eq_hamiltonianVectorField_iff, (hasFDerivAt_doubledEffHam ħ hm ω_t hα).fderiv]
  intro v; simp [doubledSymplecticForm_apply]; ring

/-- A differentiable trajectory `t ↦ ((q t, p t), (α t, β t))` is an integral curve of the
Hamiltonian vector field of `doubledEffHam ħ m (ω t)` if and only if `(q, p, α, β)` satisfies the
Gaussian parameter ODEs. -/
theorem hasDerivAt_doubledTrajectory_iff_gaussianODE {ħ m : ℝ} (hm : m ≠ 0) (ω q p α β : ℝ → ℝ)
    {t : ℝ} (hα : α t ≠ 0) (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t)
    (hαd : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) :
    HasDerivAt (fun s ↦ ((q s, p s), (α s, β s)))
      (doubledSymplecticForm.hamiltonianVectorField (doubledEffHam ħ m (ω t))
        ((q t, p t), (α t, β t))) t ↔
      deriv q t = p t / m ∧ deriv p t = -m * (ω t) ^ 2 * q t ∧
        deriv α t = β t / m ∧
        deriv β t = -m * (ω t) ^ 2 * α t + ħ ^ 2 / (4 * m * (α t) ^ 3) := by
  rw [hamiltonianVectorField_doubledEffHam ħ hm (ω t) hα]
  have hd : HasDerivAt (fun s ↦ ((q s, p s), (α s, β s)))
      ((deriv q t, deriv p t), (deriv α t, deriv β t)) t :=
    (hq.hasDerivAt.prodMk hp.hasDerivAt).prodMk (hαd.hasDerivAt.prodMk hβ.hasDerivAt)
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ by rwa [← h1, ← h2, ← h3, ← h4]⟩
  have heq := h.unique hd; simp only [Prod.mk.injEq] at heq
  exact ⟨heq.1.1.symm, heq.1.2.symm, heq.2.1.symm, heq.2.2.symm⟩

end DoubledPhaseSpace

end Papers.arxiv_2212_09442
