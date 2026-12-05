module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Husain, Friedrich Littmann,
   "Concentration inequalities for Paley-Wiener spaces", arXiv:2210.10029,
   https://arxiv.org/abs/2210.10029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Papers.arxiv_2210_10029.Basic

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Auxiliary Kernel `g_τ` and Fourier Transform Properties

Construction and analytic properties of the compactly supported kernel `g_τ` and its Fourier
transform `ĝ_τ` from Section 3 of Husain and Littmann,
*Concentration inequalities for Paley–Wiener spaces* (`arXiv:2210.10029`):
* `gTau`, `gTau_eq_cos_sub_cos`, `continuous_gTau`, `abs_gTau_le` (eq. (5) & Corollary 1 (1))
* `gTauHat`, `fourier_gTau`, `contDiff_gTauHat`, `deriv_gTauHat_t_add_tau`,
  `deriv_gTauHat_t_add_tau_pos` (Proposition 1, `\label{first-partials}`)
* `strictMonoOn_gTauHat_zero`, `tendsto_gTauHat_zero_atTop`, `tendsto_gTauHat_diag_atTop`,
  `gTauHat_zero_zero_gt`, `gTauHat_one_one_gt`, `deriv2_gTauHat`, `concaveOn_gTauHat`,
  `gTauHat_ge_gTauHat_diag`, `gTauHat_pos_on_Icc`, `convexOn_inv_gTauHat` (Corollary 1 (2)–(3))

## Source correspondence (`Reconstruction_theorems_v4.tex`)
* Section 3 (eq. (5), line 197): `gTau`, `gTau_eq_cos_sub_cos`, `continuous_gTau`.
* Proposition 1 (`\label{first-partials}`, lines 210–248): `deriv_gTauHat_t_add_tau`,
  `deriv_gTauHat_t_add_tau_pos` (exact `2 / π` factor and `π(t + τ)` limits from line 245).
* Corollary 1 (`\label{pt-two}`, `\label{pt-three}`, `\label{pt-four}`, `\label{gk-2nd}`,
  lines 250–292): `abs_gTau_le`, `strictMonoOn_gTauHat_zero`, `tendsto_gTauHat_zero_atTop`,
  `gTauHat_zero_zero_gt`, `gTauHat_one_one_gt`, `deriv2_gTauHat`, `concaveOn_gTauHat`,
  `convexOn_inv_gTauHat`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Real FourierTransform Interval RealInnerProductSpace

namespace Papers.arxiv_2210_10029

/-! ### 1. Definition and Basic Properties of the Kernel `g_τ` -/

/-- The one-dimensional compactly supported kernel `g_τ` supported on `[-1, 1]`. -/
@[expose] def gTau (τ x : ℝ) : ℝ :=
  indicator (Icc (-1 : ℝ) 1)
    (fun u ↦ (1 - |u|) * (2 * τ + 1) * Real.sinc (π * (2 * τ + 1) * u) * Real.sinc (π * u)) x

theorem gTau_def (τ x : ℝ) :
    gTau τ x = indicator (Icc (-1 : ℝ) 1)
      (fun u ↦ (1 - |u|) * (2 * τ + 1) * Real.sinc (π * (2 * τ + 1) * u) *
        Real.sinc (π * u)) x := rfl

theorem gTau_eq_of_mem_Icc {τ x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    gTau τ x = (1 - |x|) * (2 * τ + 1) * Real.sinc (π * (2 * τ + 1) * x) * Real.sinc (π * x) :=
  indicator_of_mem hx _

theorem gTau_eq_zero_of_notMem_Icc {τ x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) : gTau τ x = 0 :=
  indicator_of_notMem hx _

@[simp] theorem gTau_zero (τ : ℝ) : gTau τ 0 = 2 * τ + 1 := by
  rw [gTau_eq_of_mem_Icc ⟨by norm_num, by norm_num⟩]; simp

@[simp] theorem gTau_neg (τ x : ℝ) : gTau τ (-x) = gTau τ x := by
  have hmem : -x ∈ Icc (-1 : ℝ) 1 ↔ x ∈ Icc (-1 : ℝ) 1 := by
    simp only [mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [gTau_eq_of_mem_Icc (hmem.mpr hx), gTau_eq_of_mem_Icc hx]; simp [abs_neg, Real.sinc_neg]
  · rw [gTau_eq_zero_of_notMem_Icc (fun h ↦ hx (hmem.mp h)), gTau_eq_zero_of_notMem_Icc hx]

/-- Trigonometric quotient representation of `g_τ(x)` on `[-1, 1] \ {0}`. -/
theorem gTau_eq_cos_sub_cos {τ x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    gTau τ x = -2 * (1 - |x|) * (Real.cos (2 * π * (τ + 1) * x) - Real.cos (2 * π * τ * x)) /
      (4 * π ^ 2 * x ^ 2) := by
  rw [gTau_eq_of_mem_Icc hx]
  have hcos : Real.cos (2 * π * (τ + 1) * x) - Real.cos (2 * π * τ * x) =
      -2 * Real.sin (π * (2 * τ + 1) * x) * Real.sin (π * x) := by
    have h := Real.cos_sub_cos (2 * π * (τ + 1) * x) (2 * π * τ * x)
    have ha : (2 * π * (τ + 1) * x + 2 * π * τ * x) / 2 = π * (2 * τ + 1) * x := by ring
    have hs : (2 * π * (τ + 1) * x - 2 * π * τ * x) / 2 = π * x := by ring
    rwa [ha, hs] at h
  rw [hcos, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx0)]
  by_cases hτ : 2 * τ + 1 = 0
  · simp [hτ]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hτ) hx0)]
    field_simp [Real.pi_ne_zero, hx0, hτ]; ring

/-- `g_τ` is continuous on `ℝ`. -/
theorem continuous_gTau (τ : ℝ) : Continuous (gTau τ) := by
  let raw : ℝ → ℝ := fun u ↦
    (1 - |u|) * (2 * τ + 1) * Real.sinc (π * (2 * τ + 1) * u) * Real.sinc (π * u)
  have hraw : Continuous raw := by dsimp [raw]; fun_prop
  have hm1 : raw (-1) = 0 := by simp [raw]
  have hp1 : raw 1 = 0 := by simp [raw]
  have heq : gTau τ = fun x : ℝ ↦ raw (max (-1) (min 1 x)) := by
    ext x
    rcases lt_or_ge x (-1) with hlt | hge
    · rw [gTau_eq_zero_of_notMem_Icc (by simp [hlt.not_ge]),
        min_eq_right (by linarith), max_eq_left hlt.le, hm1]
    · rcases le_or_gt x 1 with hle | hgt
      · rw [gTau_eq_of_mem_Icc ⟨hge, hle⟩, min_eq_right hle, max_eq_right hge]
      · rw [gTau_eq_zero_of_notMem_Icc (by simp [hgt.not_ge]),
          min_eq_left hgt.le, max_eq_right (by norm_num), hp1]
  rw [heq]; exact hraw.comp (continuous_const.max (continuous_const.min continuous_id))

theorem support_gTau_subset (τ : ℝ) : Function.support (gTau τ) ⊆ Icc (-1 : ℝ) 1 :=
  Set.support_indicator_subset

theorem hasCompactSupport_gTau (τ : ℝ) : HasCompactSupport (gTau τ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_gTau_subset τ)

theorem integrable_gTau (τ : ℝ) : Integrable (fun x : ℝ ↦ (gTau τ x : ℂ)) volume :=
  (Complex.continuous_ofReal.comp (continuous_gTau τ)).integrable_of_hasCompactSupport
    ((hasCompactSupport_gTau τ).comp_left Complex.ofReal_zero)

/-- **Corollary 1 (1)**: `|g_τ(x)| ≤ 2τ + 1 = g_τ(0)` for all `τ ≥ -1/2` and `x ∈ ℝ`. -/
theorem abs_gTau_le {τ : ℝ} (hτ : -1 / 2 ≤ τ) (x : ℝ) : |gTau τ x| ≤ 2 * τ + 1 := by
  have hnonneg : 0 ≤ 2 * τ + 1 := by linarith
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [gTau_eq_of_mem_Icc hx, abs_mul, abs_mul, abs_mul]
    have h1 : abs (1 - |x|) ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mpr hx))]; linarith [abs_nonneg x]
    have h2 : |2 * τ + 1| = 2 * τ + 1 := abs_of_nonneg hnonneg
    have h3 : |Real.sinc (π * (2 * τ + 1) * x)| ≤ 1 := Real.abs_sinc_le_one _
    have h4 : |Real.sinc (π * x)| ≤ 1 := Real.abs_sinc_le_one _
    rw [h2]
    have h12 : abs (1 - |x|) * (2 * τ + 1) ≤ 1 * (2 * τ + 1) :=
      mul_le_mul_of_nonneg_right h1 hnonneg
    have h123 : abs (1 - |x|) * (2 * τ + 1) * |Real.sinc (π * (2 * τ + 1) * x)| ≤
        1 * (2 * τ + 1) * 1 :=
      mul_le_mul h12 h3 (abs_nonneg _) (by positivity)
    calc abs (1 - |x|) * (2 * τ + 1) * |Real.sinc (π * (2 * τ + 1) * x)| * |Real.sinc (π * x)|
        ≤ 1 * (2 * τ + 1) * 1 * 1 := mul_le_mul h123 h4 (abs_nonneg _) (by positivity)
      _ = 2 * τ + 1 := by ring
  · rw [gTau_eq_zero_of_notMem_Icc hx, abs_zero]; exact hnonneg

/-! ### 2. Fourier Transform `ĝ_τ` and Closed-Form Antiderivative -/

/-- The real-valued Fourier transform `ĝ_τ(t) = Re (𝓕 g_τ t)`. -/
@[expose] def gTauHat (τ t : ℝ) : ℝ := (𝓕 (fun x : ℝ ↦ (gTau τ x : ℂ)) t).re

theorem gTauHat_def (τ t : ℝ) : gTauHat τ t = (𝓕 (fun x : ℝ ↦ (gTau τ x : ℂ)) t).re := rfl

private lemma integrable_fourier_gTau (τ t : ℝ) :
    Integrable (fun x : ℝ ↦ 𝐞 (-⟪x, t⟫) • (gTau τ x : ℂ)) volume := by
  have h1 : Integrable (fun x : ℝ ↦ (𝐞 (-⟪x, t⟫) : ℂ) * (gTau τ x : ℂ)) volume :=
    (integrable_gTau τ).bdd_mul (c := 1) (by fun_prop)
      (Eventually.of_forall fun _ ↦ le_of_eq (Circle.norm_coe _))
  simpa only [Circle.smul_def, smul_eq_mul] using h1

/-- Because `g_τ` is real and even, its Fourier transform is purely real and equals `ĝ_τ(t)`. -/
theorem fourier_gTau (τ t : ℝ) : 𝓕 (fun x : ℝ ↦ (gTau τ x : ℂ)) t = (gTauHat τ t : ℂ) := by
  rw [gTauHat_def]; refine Complex.ext rfl ?_
  rw [Complex.ofReal_im, Real.fourier_eq]
  have him : (∫ x : ℝ, 𝐞 (-⟪x, t⟫) • (gTau τ x : ℂ)).im =
      ∫ x : ℝ, (𝐞 (-⟪x, t⟫) • (gTau τ x : ℂ)).im :=
    (integral_im (integrable_fourier_gTau τ t)).symm
  rw [him]
  have hodd : ∀ x : ℝ,
      (𝐞 (-⟪-x, t⟫) • (gTau τ (-x) : ℂ)).im = -(𝐞 (-⟪x, t⟫) • (gTau τ x : ℂ)).im := by
    intro x
    rw [gTau_neg, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      Real.fourierChar_apply, Real.fourierChar_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm t, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, Complex.exp_ofReal_mul_I_im]
    rw [show 2 * π * -(-x * t) = -(2 * π * -(x * t)) by ring, Real.sin_neg]; ring
  have hcov := integral_neg_eq_self (μ := volume)
    (fun x : ℝ ↦ (𝐞 (-⟪x, t⟫) • (gTau τ x : ℂ)).im)
  simp_rw [hodd, MeasureTheory.integral_neg] at hcov; linarith

/-- Cosine integral representation `ĝ_τ(t) = 2 ∫_0^1 g_τ(x) cos(2π x t) dx`. -/
theorem gTauHat_eq_two_mul_integral (τ t : ℝ) :
    gTauHat τ t = 2 * ∫ x in (0 : ℝ)..1, gTau τ x * Real.cos (2 * π * x * t) := by
  rw [gTauHat_def, Real.fourier_eq]
  have hre : (∫ x : ℝ, 𝐞 (-⟪x, t⟫) • (gTau τ x : ℂ)).re =
      ∫ x : ℝ, gTau τ x * Real.cos (2 * π * x * t) := by
    have hre' : (∫ x : ℝ, 𝐞 (-⟪x, t⟫) • (gTau τ x : ℂ)).re =
        ∫ x : ℝ, (𝐞 (-⟪x, t⟫) • (gTau τ x : ℂ)).re :=
      (integral_re (integrable_fourier_gTau τ t)).symm
    rw [hre']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm t, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
    rw [show 2 * π * -(x * t) = -(2 * π * x * t) by ring, Real.cos_neg, mul_comm]
  rw [hre]
  have hcompl : ∀ x ∉ Ioc (-1 : ℝ) 1, gTau τ x * Real.cos (2 * π * x * t) = 0 := by
    intro x hx
    by_cases hIcc : x ∈ Icc (-1 : ℝ) 1
    · have hxm1 : x = -1 := le_antisymm (by
        by_contra hgt; exact hx ⟨lt_of_not_ge hgt, hIcc.2⟩) hIcc.1
      subst hxm1; simp [gTau_eq_of_mem_Icc]
    · simp [gTau_eq_zero_of_notMem_Icc hIcc]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint_full :
      IntervalIntegrable (fun x : ℝ ↦ gTau τ x * Real.cos (2 * π * x * t)) volume (-1) 1 :=
    ((continuous_gTau τ).mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals
    (hint_full.mono_set (uIcc_subset_uIcc_left (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)))
    (hint_full.mono_set (uIcc_subset_uIcc_right (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)))]
  have hleft : ∫ x in (-1 : ℝ)..0, gTau τ x * Real.cos (2 * π * x * t) =
      ∫ x in (0 : ℝ)..1, gTau τ x * Real.cos (2 * π * x * t) := by
    have h := integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun x : ℝ ↦ gTau τ x * Real.cos (2 * π * x * t))
    simp only [neg_zero, gTau_neg] at h; rw [← h]
    refine integral_congr fun x _ ↦ ?_
    rw [show 2 * π * -x * t = -(2 * π * x * t) by ring, Real.cos_neg]
  rw [hleft]; ring

@[simp]
theorem gTauHat_neg (τ t : ℝ) : gTauHat τ (-t) = gTauHat τ t := by
  rw [gTauHat_eq_two_mul_integral, gTauHat_eq_two_mul_integral]
  congr 1
  refine integral_congr fun x _ ↦ ?_
  rw [show 2 * π * x * -t = -(2 * π * x * t) by ring, Real.cos_neg]

/-! ### 3. Closed-Form Antiderivative Representation of `ĝ_τ(t)` -/

private lemma one_sub_cos_two_mul (u : ℝ) : 1 - Real.cos (2 * u) = 2 * Real.sin u ^ 2 := by
  rw [Real.cos_two_mul', Real.cos_sq']; ring

/-- Antiderivative building block `F(a)` for `ĝ_τ(t)`. -/
def kernelAtom (a : ℝ) : ℝ :=
  (a / π) * Real.sineIntegral (2 * π * a) -
    Real.modifiedCosineIntegral (2 * π * a) / (2 * π ^ 2) -
    (1 - Real.cos (2 * π * a)) / (2 * π ^ 2)

/-- Derivative `F'(a) = (Si(2πa) - (1 - cos(2πa))/(2πa)) / π` of `kernelAtom`. -/
def kernelAtomDeriv (a : ℝ) : ℝ :=
  Real.sineIntegral (2 * π * a) / π - (1 - Real.cos (2 * π * a)) / (2 * π ^ 2 * a)

theorem kernelAtom_zero : kernelAtom 0 = 0 := by simp [kernelAtom]

theorem kernelAtom_neg (a : ℝ) : kernelAtom (-a) = kernelAtom a := by
  simp only [kernelAtom, mul_neg, neg_div, Real.sineIntegral_neg,
    Real.modifiedCosineIntegral_neg, Real.cos_neg]; ring

theorem kernelAtomDeriv_zero : kernelAtomDeriv 0 = 0 := by simp [kernelAtomDeriv]

theorem kernelAtomDeriv_neg (a : ℝ) : kernelAtomDeriv (-a) = -kernelAtomDeriv a := by
  simp only [kernelAtomDeriv, mul_neg, Real.sineIntegral_neg, neg_div, Real.cos_neg, div_neg]; ring

theorem hasDerivAt_kernelAtom (a : ℝ) : HasDerivAt kernelAtom (kernelAtomDeriv a) a := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s / π) * Real.sineIntegral (2 * π * s))
      ((1 / π) * Real.sineIntegral (2 * π * a) + (a / π) * (Real.sinc (2 * π * a) * (2 * π))) a :=
    (((hasDerivAt_id a).div_const π).mul
      ((Real.hasDerivAt_sineIntegral (2 * π * a)).comp a
        ((hasDerivAt_id a).const_mul (2 * π)))).congr_deriv
      (by dsimp only [Function.comp_def, id_eq]; ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.modifiedCosineIntegral (2 * π * s) / (2 * π ^ 2))
      ((((1 - Real.cos (2 * π * a)) / (2 * π * a)) * (2 * π)) / (2 * π ^ 2)) a :=
    (((Real.hasDerivAt_modifiedCosineIntegral (2 * π * a)).comp a
      ((hasDerivAt_id a).const_mul (2 * π))).div_const (2 * π ^ 2)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ ↦ (1 - Real.cos (2 * π * s)) / (2 * π ^ 2))
      ((Real.sin (2 * π * a) * (2 * π)) / (2 * π ^ 2)) a :=
    (((hasDerivAt_const a (1 : ℝ)).sub ((Real.hasDerivAt_cos (2 * π * a)).comp a
      ((hasDerivAt_id a).const_mul (2 * π)))).div_const (2 * π ^ 2)).congr_deriv (by ring)
  refine ((h1.sub h2).sub h3).congr_deriv ?_
  unfold kernelAtomDeriv
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha)]
    field_simp [Real.pi_ne_zero, ha]; ring

theorem hasDerivAt_kernelAtomDeriv (a : ℝ) :
    HasDerivAt kernelAtomDeriv (Real.sinc (π * a) ^ 2) a := by
  by_cases ha : a = 0
  · subst ha; rw [hasDerivAt_iff_tendsto_slope]
    have hsi_d : HasDerivAt (fun s : ℝ ↦ Real.sineIntegral (2 * π * s) / π) 2 0 := by
      refine (((Real.hasDerivAt_sineIntegral (2 * π * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * π))).div_const π).congr_deriv ?_
      simp only [mul_zero, Real.sinc_zero]; field_simp [Real.pi_ne_zero]
    have hlim1 := hasDerivAt_iff_tendsto_slope.mp hsi_d
    have hlim2 : Tendsto (fun h : ℝ ↦ Real.sinc (π * h) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      have hc : Continuous fun h : ℝ ↦ Real.sinc (π * h) ^ 2 := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hslope : slope kernelAtomDeriv 0 =ᶠ[𝓝[≠] 0]
        fun h : ℝ ↦ slope (fun s : ℝ ↦ Real.sineIntegral (2 * π * s) / π) 0 h -
          Real.sinc (π * h) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := hh
      rw [slope_def_field, slope_def_field, kernelAtomDeriv_zero, sub_zero, kernelAtomDeriv,
        Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hh0),
        show 2 * π * h = 2 * (π * h) by ring, one_sub_cos_two_mul]
      simp only [mul_zero, Real.sineIntegral_zero, zero_div, sub_zero]
      field_simp [Real.pi_ne_zero, hh0]
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using (hlim1.sub hlim2).congr' hslope.symm
  · have h1 : HasDerivAt (fun s : ℝ ↦ Real.sineIntegral (2 * π * s) / π)
        ((Real.sinc (2 * π * a) * (2 * π)) / π) a :=
      (((Real.hasDerivAt_sineIntegral (2 * π * a)).comp a
        ((hasDerivAt_id a).const_mul (2 * π))).div_const π).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - Real.cos (2 * π * s)) / (2 * π ^ 2 * s))
        (((Real.sin (2 * π * a) * (2 * π)) * (2 * π ^ 2 * a) -
            (1 - Real.cos (2 * π * a)) * (2 * π ^ 2)) / (2 * π ^ 2 * a) ^ 2) a := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (2 * π * s))
          (Real.sin (2 * π * a) * (2 * π)) a :=
        ((hasDerivAt_const a (1 : ℝ)).sub ((Real.hasDerivAt_cos (2 * π * a)).comp a
          ((hasDerivAt_id a).const_mul (2 * π)))).congr_deriv (by ring)
      exact hnum.div (by simpa using (hasDerivAt_id a).const_mul (2 * π ^ 2))
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 Real.pi_ne_zero)) ha)
    refine (h1.sub h2).congr_deriv ?_
    rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha),
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ha),
      show 2 * π * a = 2 * (π * a) by ring, one_sub_cos_two_mul]
    field_simp [Real.pi_ne_zero, ha]; ring

private def kernelAtomIntegrand (a x : ℝ) : ℝ :=
  (1 - x) * (2 * π ^ 2 * a ^ 2) * Real.sinc (π * a * x) ^ 2

private lemma kernelAtomIntegrand_eq (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    kernelAtomIntegrand a x = ((1 - x) / x ^ 2) * (1 - Real.cos (2 * π * a * x)) := by
  dsimp only [kernelAtomIntegrand]
  rw [show 2 * π * a * x = 2 * (π * a * x) by ring, one_sub_cos_two_mul]
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero ha) hx)]
    field_simp [Real.pi_ne_zero, ha, hx]

private lemma kernelAtom_eq_integral (a : ℝ) :
    kernelAtom a = (1 / (2 * π ^ 2)) * ∫ x in (0 : ℝ)..1, kernelAtomIntegrand a x := by
  let G : ℝ → ℝ := fun s ↦ (1 / (2 * π ^ 2)) * ∫ x in (0 : ℝ)..1, kernelAtomIntegrand s x
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (kernelAtomDeriv s) s := by
    intro s
    let F : ℝ → ℝ → ℝ := fun r x ↦ (1 / (2 * π ^ 2)) * kernelAtomIntegrand r x
    let F' : ℝ → ℝ → ℝ := fun r x ↦
      (1 / (2 * π ^ 2)) * ((1 - x) * ((2 * π) ^ 2 * r * Real.sinc (2 * π * r * x)))
    have hB_bound : ∀ᵐ x ∂volume,
        x ∈ Ι (0 : ℝ) 1 → ∀ r ∈ Metric.ball s 1, ‖F' r x‖ ≤ 2 * (|s| + 1) := by
      refine ae_of_all volume fun x hx r hr ↦ ?_
      rw [uIoc_of_le zero_le_one] at hx; rw [Metric.mem_ball, Real.dist_eq] at hr
      have hr_abs : |r| ≤ |s| + 1 := by linarith [abs_sub_abs_le_abs_sub r s]
      have hx1 : |1 - x| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π ^ 2)),
        abs_of_pos (by positivity : (0 : ℝ) < (2 * π) ^ 2)]
      calc (1 / (2 * π ^ 2)) * (|1 - x| * ((2 * π) ^ 2 * |r| * |Real.sinc (2 * π * r * x)|))
          ≤ (1 / (2 * π ^ 2)) * (1 * ((2 * π) ^ 2 * (|s| + 1) * 1)) := by
            have := Real.abs_sinc_le_one (2 * π * r * x); gcongr
        _ = 2 * (|s| + 1) := by field_simp [Real.pi_ne_zero]
    have hdiff : ∀ᵐ x ∂volume,
        x ∈ Ι (0 : ℝ) 1 → ∀ r ∈ Metric.ball s 1, HasDerivAt (fun u ↦ F u x) (F' r x) r := by
      refine ae_of_all volume fun x hx r _ ↦ ?_
      rw [uIoc_of_le zero_le_one] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have heq_f : (fun u : ℝ ↦ F u x) =
          fun u ↦ (1 / (2 * π ^ 2)) * (((1 - x) / x ^ 2) * (1 - Real.cos (2 * π * u * x))) := by
        ext u; dsimp only [F]; rw [kernelAtomIntegrand_eq u hx0]
      rw [heq_f]
      have hc := (Real.hasDerivAt_cos (2 * π * r * x)).comp r
        (((hasDerivAt_id r).const_mul (2 * π)).mul_const x)
      refine ((((hasDerivAt_const r (1 : ℝ)).sub hc).const_mul ((1 - x) / x ^ 2)).const_mul
        (1 / (2 * π ^ 2))).congr_deriv ?_
      dsimp only [F', Function.comp_def, id_eq]
      by_cases hr : r = 0
      · subst hr; simp
      · rw [Real.sinc_of_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hr) hx0)]
        field_simp [Real.pi_ne_zero, hr, hx0]; ring
    have hparam := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := F') (bound := fun _ ↦ 2 * (|s| + 1)) (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall fun r ↦
        (by unfold F kernelAtomIntegrand; fun_prop : Continuous (F r)).aestronglyMeasurable)
      ((by unfold F kernelAtomIntegrand; fun_prop : Continuous (F s)).intervalIntegrable 0 1)
      ((by unfold F'; fun_prop : Continuous (F' s)).aestronglyMeasurable)
      hB_bound intervalIntegrable_const hdiff).2
    have hGeval : G = fun r ↦ ∫ x in (0 : ℝ)..1, F r x := by
      ext r; dsimp only [G, F]; rw [intervalIntegral.integral_const_mul]
    rw [hGeval]; refine hparam.congr_deriv ?_
    dsimp only [F', kernelAtomDeriv]; rw [intervalIntegral.integral_const_mul]
    by_cases hs : s = 0
    · subst hs; simp
    · have hi1 : IntervalIntegrable (fun x : ℝ ↦ ((2 * π) ^ 2 * s) * Real.sinc (2 * π * s * x))
          volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦ ((2 * π) ^ 2 * s) * Real.sinc (2 * π * s * x))
          |>.intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun x : ℝ ↦ 2 * π * Real.sin (2 * π * s * x))
          volume 0 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦ 2 * π * Real.sin (2 * π * s * x))
          |>.intervalIntegrable 0 1
      have hcongr : (fun x : ℝ ↦ (1 - x) * ((2 * π) ^ 2 * s * Real.sinc (2 * π * s * x))) =
          fun x ↦ ((2 * π) ^ 2 * s) * Real.sinc (2 * π * s * x) -
            2 * π * Real.sin (2 * π * s * x) := by
        ext x; by_cases hx : x = 0
        · subst hx; simp
        · rw [Real.sinc_of_ne_zero
            (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hs) hx)]
          field_simp [Real.pi_ne_zero, hs, hx]
      have hsi : ((2 * π) ^ 2 * s) * ∫ x in (0 : ℝ)..1, Real.sinc (2 * π * s * x) =
          2 * π * Real.sineIntegral (2 * π * s) := by
        rw [Real.sineIntegral_eq_integral_unit]
        have hcongr' : ∫ x in (0 : ℝ)..1, (2 * π * s) * Real.sinc (2 * π * s * x) =
            ∫ t in (0 : ℝ)..1, Real.sin (2 * π * s * t) / t := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx _
          have hx0 : x ≠ 0 := by simpa using hx
          rw [Real.sinc_of_ne_zero
            (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hs) hx0)]
          field_simp [Real.pi_ne_zero, hs, hx0]
        calc ((2 * π) ^ 2 * s) * ∫ x in (0 : ℝ)..1, Real.sinc (2 * π * s * x)
            = (2 * π) * ((2 * π * s) * ∫ x in (0 : ℝ)..1, Real.sinc (2 * π * s * x)) := by ring
          _ = (2 * π) * ∫ x in (0 : ℝ)..1, (2 * π * s) * Real.sinc (2 * π * s * x) := by
              rw [intervalIntegral.integral_const_mul]
          _ = 2 * π * ∫ t in (0 : ℝ)..1, Real.sin (2 * π * s * t) / t := by rw [hcongr']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ -Real.cos (2 * π * s * x) / s)
        (fun x _ ↦ (((Real.hasDerivAt_cos (2 * π * s * x)).comp x
          ((hasDerivAt_id x).const_mul (2 * π * s))).neg.div_const s).congr_deriv
          (by field_simp [hs])) hi2
      have hsin_int : ∫ x in (0 : ℝ)..1, 2 * π * Real.sin (2 * π * s * x) =
          (1 - Real.cos (2 * π * s)) / s := by
        rw [hftc, mul_one, mul_zero, Real.cos_zero]
        field_simp [hs]; ring
      rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        hsi, hsin_int]
      field_simp [Real.pi_ne_zero]
  have hdiff_d : ∀ s : ℝ, HasDerivAt (fun r ↦ kernelAtom r - G r) 0 s := fun s ↦ by
    simpa [Pi.sub_def, sub_self] using (hasDerivAt_kernelAtom s).sub (hG_deriv s)
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ kernelAtom r - G r)
    (f' := fun _ ↦ (0 : ℝ)) (fun s _ ↦ hdiff_d s) (continuous_const.intervalIntegrable 0 a)
  simp only [intervalIntegral.integral_zero] at hftc0
  have h0 : kernelAtom 0 - G 0 = 0 := by simp [G, kernelAtomIntegrand, kernelAtom_zero]
  linarith

theorem gTauHat_eq_closedForm (τ t : ℝ) :
    gTauHat τ t =
      kernelAtom (t + τ + 1) - kernelAtom (t + τ) +
        kernelAtom (t - τ - 1) - kernelAtom (t - τ) := by
  rw [gTauHat_eq_two_mul_integral, kernelAtom_eq_integral, kernelAtom_eq_integral,
    kernelAtom_eq_integral, kernelAtom_eq_integral]
  have hi : ∀ a : ℝ, IntervalIntegrable (kernelAtomIntegrand a) volume 0 1 := fun a ↦
    (by unfold kernelAtomIntegrand; fun_prop :
      Continuous (kernelAtomIntegrand a)).intervalIntegrable _ _
  rw [← mul_sub, ← mul_add, ← mul_sub,
    ← intervalIntegral.integral_sub (hi _) (hi _),
    ← intervalIntegral.integral_add ((hi _).sub (hi _)) (hi _),
    ← intervalIntegral.integral_sub (((hi _).sub (hi _)).add (hi _)) (hi _),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx hxmem
  have hx0 : x ≠ 0 := by simpa using hx
  rw [uIoc_of_le zero_le_one] at hxmem
  rw [gTau_eq_cos_sub_cos ⟨by linarith [hxmem.1], hxmem.2⟩ hx0, kernelAtomIntegrand_eq _ hx0,
    kernelAtomIntegrand_eq _ hx0, kernelAtomIntegrand_eq _ hx0, kernelAtomIntegrand_eq _ hx0,
    abs_of_pos hxmem.1]
  have hprod1 : 2 * Real.cos (2 * π * (τ + 1) * x) * Real.cos (2 * π * x * t) =
      Real.cos (2 * π * (t + τ + 1) * x) + Real.cos (2 * π * (t - τ - 1) * x) := by
    have h := Real.cos_add_cos (2 * π * (t + τ + 1) * x) (2 * π * (t - τ - 1) * x)
    rw [show (2 * π * (t + τ + 1) * x + 2 * π * (t - τ - 1) * x) / 2 = 2 * π * x * t by ring,
      show (2 * π * (t + τ + 1) * x - 2 * π * (t - τ - 1) * x) / 2 =
        2 * π * (τ + 1) * x by ring] at h
    linarith
  have hprod2 : 2 * Real.cos (2 * π * τ * x) * Real.cos (2 * π * x * t) =
      Real.cos (2 * π * (t + τ) * x) + Real.cos (2 * π * (t - τ) * x) := by
    have h := Real.cos_add_cos (2 * π * (t + τ) * x) (2 * π * (t - τ) * x)
    rw [show (2 * π * (t + τ) * x + 2 * π * (t - τ) * x) / 2 = 2 * π * x * t by ring,
      show (2 * π * (t + τ) * x - 2 * π * (t - τ) * x) / 2 = 2 * π * τ * x by ring] at h
    linarith
  have hnum : (Real.cos (2 * π * (τ + 1) * x) - Real.cos (2 * π * τ * x)) *
      Real.cos (2 * π * x * t) =
      ((Real.cos (2 * π * (t + τ + 1) * x) + Real.cos (2 * π * (t - τ - 1) * x)) -
        (Real.cos (2 * π * (t + τ) * x) + Real.cos (2 * π * (t - τ) * x))) / 2 := by
    linarith
  calc 2 * (-2 * (1 - x) * (Real.cos (2 * π * (τ + 1) * x) - Real.cos (2 * π * τ * x)) /
        (4 * π ^ 2 * x ^ 2) * Real.cos (2 * π * x * t))
      = -(1 - x) / (π ^ 2 * x ^ 2) *
          ((Real.cos (2 * π * (τ + 1) * x) - Real.cos (2 * π * τ * x)) *
            Real.cos (2 * π * x * t)) := by ring
    _ = -(1 - x) / (π ^ 2 * x ^ 2) *
          (((Real.cos (2 * π * (t + τ + 1) * x) + Real.cos (2 * π * (t - τ - 1) * x)) -
            (Real.cos (2 * π * (t + τ) * x) + Real.cos (2 * π * (t - τ) * x))) / 2) := by
        rw [hnum]
    _ = (1 / (2 * π ^ 2)) *
          (((1 - x) / x ^ 2 * (1 - Real.cos (2 * π * (t + τ + 1) * x)) -
            (1 - x) / x ^ 2 * (1 - Real.cos (2 * π * (t + τ) * x))) +
            (1 - x) / x ^ 2 * (1 - Real.cos (2 * π * (t - τ - 1) * x)) -
            (1 - x) / x ^ 2 * (1 - Real.cos (2 * π * (t - τ) * x))) := by
        field_simp [Real.pi_ne_zero, hx0]; ring

theorem contDiff_sinc (n : WithTop ℕ∞) : ContDiff ℝ n Real.sinc := by
  rw [Real.sinc_eq_dslope, contDiff_iff_contDiffAt]
  exact fun _ ↦ (Real.analyticAt_sin.dslope 0).contDiffAt

private lemma contDiff_kernelAtom : ContDiff ℝ 2 kernelAtom := by
  have h2 : ContDiff ℝ 2 (fun a : ℝ ↦ Real.sinc (π * a) ^ 2) :=
    ((contDiff_sinc 2).comp (contDiff_const.mul contDiff_id)).pow 2
  have h1 : ContDiff ℝ 3 kernelAtomDeriv :=
    (contDiff_succ_iff_deriv (n := 2)).mpr ⟨fun a ↦ (hasDerivAt_kernelAtomDeriv a).differentiableAt,
      fun h ↦ absurd h (by decide),
      by simpa only [funext fun a ↦ (hasDerivAt_kernelAtomDeriv a).deriv] using h2⟩
  have h0 : ContDiff ℝ 4 kernelAtom :=
    (contDiff_succ_iff_deriv (n := 3)).mpr ⟨fun a ↦ (hasDerivAt_kernelAtom a).differentiableAt,
      fun h ↦ absurd h (by decide),
      by simpa only [funext fun a ↦ (hasDerivAt_kernelAtom a).deriv] using h1⟩
  exact h0.of_le (by norm_num)

/-- `(t, τ) ↦ ĝ_τ(t)` is `C^2` on `ℝ × ℝ`. -/
theorem contDiff_gTauHat : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ gTauHat p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ gTauHat p.1 p.2) =
      fun p ↦ kernelAtom (p.2 + p.1 + 1) - kernelAtom (p.2 + p.1) +
        kernelAtom (p.2 - p.1 - 1) - kernelAtom (p.2 - p.1) :=
    funext fun p ↦ gTauHat_eq_closedForm p.1 p.2
  rw [heq]
  exact (((contDiff_kernelAtom.comp (by fun_prop)).sub
    (contDiff_kernelAtom.comp (by fun_prop))).add
    (contDiff_kernelAtom.comp (by fun_prop))).sub
    (contDiff_kernelAtom.comp (by fun_prop))

/-! ### 4. Proposition 1: Sum of First Partial Derivatives -/

theorem hasDerivAt_gTauHat_fst (τ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gTauHat τ s)
      (kernelAtomDeriv (t + τ + 1) - kernelAtomDeriv (t + τ) +
        kernelAtomDeriv (t - τ - 1) - kernelAtomDeriv (t - τ)) t := by
  rw [show (fun s : ℝ ↦ gTauHat τ s) =
      fun s ↦ kernelAtom (s + τ + 1) - kernelAtom (s + τ) +
        kernelAtom (s - τ - 1) - kernelAtom (s - τ) from funext (gTauHat_eq_closedForm τ)]
  have hd := (((hasDerivAt_kernelAtom (t + τ + 1)).comp t
      (((hasDerivAt_id' t).add_const τ).add_const 1)).sub
      ((hasDerivAt_kernelAtom (t + τ)).comp t ((hasDerivAt_id' t).add_const τ))).add
    (((hasDerivAt_kernelAtom (t - τ - 1)).comp t (((hasDerivAt_id' t).sub_const τ).sub_const 1)).sub
      ((hasDerivAt_kernelAtom (t - τ)).comp t ((hasDerivAt_id' t).sub_const τ)))
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]; ring
  · rw [show t + τ + 1 = 1 + t + τ by ring, show t - τ - 1 = -1 + t - τ by ring]; ring

theorem hasDerivAt_gTauHat_snd (τ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gTauHat s t)
      (kernelAtomDeriv (t + τ + 1) - kernelAtomDeriv (t + τ) -
        kernelAtomDeriv (t - τ - 1) + kernelAtomDeriv (t - τ)) τ := by
  rw [show (fun s : ℝ ↦ gTauHat s t) =
      fun s ↦ kernelAtom (t + s + 1) - kernelAtom (t + s) +
        kernelAtom (t - s - 1) - kernelAtom (t - s) from funext fun s ↦ gTauHat_eq_closedForm s t]
  have hd := (((hasDerivAt_kernelAtom (t + τ + 1)).comp τ
      (((hasDerivAt_id' τ).const_add t).add_const 1)).sub
      ((hasDerivAt_kernelAtom (t + τ)).comp τ ((hasDerivAt_id' τ).const_add t))).add
    (((hasDerivAt_kernelAtom (t - τ - 1)).comp τ
      (((hasDerivAt_id' τ).const_sub t).sub_const 1)).sub
      ((hasDerivAt_kernelAtom (t - τ)).comp τ ((hasDerivAt_id' τ).const_sub t)))
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply]; ring
  · rw [show t + τ + 1 = 1 + t + τ by ring, show t - τ - 1 = -1 + t - τ by ring]; ring

private lemma two_mul_kernelAtomDeriv_sub_eq_integral (a : ℝ) :
    2 * (kernelAtomDeriv (a + 1) - kernelAtomDeriv a) =
      (2 / π) * ∫ u in (π * a)..(π * (a + 1)), Real.sinc u ^ 2 := by
  have hftc : kernelAtomDeriv (a + 1) - kernelAtomDeriv a =
      ∫ s in a..(a + 1), Real.sinc (π * s) ^ 2 :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_kernelAtomDeriv s)
      ((Real.continuous_sinc.comp (by fun_prop)).pow 2 |>.intervalIntegrable _ _)).symm
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.sinc u ^ 2) Real.pi_ne_zero (a := a) (b := a + 1)
  rw [hftc, hsub, smul_eq_mul]; field_simp [Real.pi_ne_zero]

theorem two_mul_kernelAtomDeriv_sub_pos (a : ℝ) :
    0 < 2 * (kernelAtomDeriv (a + 1) - kernelAtomDeriv a) := by
  rw [two_mul_kernelAtomDeriv_sub_eq_integral]
  refine mul_pos (by positivity [Real.pi_pos]) ?_
  let m : ℝ := π * a + π / 2
  refine intervalIntegral.integral_pos (by nlinarith [Real.pi_pos])
    ((Real.continuous_sinc.pow 2).continuousOn) (fun _ _ ↦ sq_nonneg _) ?_
  by_cases hsinc : Real.sinc m ≠ 0
  · exact ⟨m, ⟨by dsimp [m]; linarith [Real.pi_pos], by dsimp [m]; linarith [Real.pi_pos]⟩,
      sq_pos_of_ne_zero hsinc⟩
  · push Not at hsinc
    have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, Real.sinc_zero] at hsinc; exact one_ne_zero hsinc
    have hsinm : Real.sin m = 0 :=
      (div_eq_zero_iff.mp (by rwa [Real.sinc_of_ne_zero hm0] at hsinc)).resolve_right hm0
    have hcosm_sq : Real.cos m ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq m; rw [hsinm] at h; linarith
    have hsinm' : Real.sin (m + π / 4) ≠ 0 := by
      rw [Real.sin_add, hsinm, zero_mul, zero_add, Real.sin_pi_div_four]
      exact mul_ne_zero (fun hc0 ↦ by rw [hc0] at hcosm_sq; norm_num at hcosm_sq) (by positivity)
    have hm'0 : m + π / 4 ≠ 0 := fun h0 ↦ hsinm' (by rw [h0, Real.sin_zero])
    refine ⟨m + π / 4, ⟨by dsimp [m]; linarith [Real.pi_pos], by dsimp [m]; linarith [Real.pi_pos]⟩,
      sq_pos_of_ne_zero ?_⟩
    rw [Real.sinc_of_ne_zero hm'0]; exact div_ne_zero hsinm' hm'0

/-- **Proposition 1**: for all `t, τ ∈ ℝ`,
`(∂/∂t) ĝ_τ(t) + (∂/∂τ) ĝ_τ(t) = (2 / π) ∫_{π(t+τ)}^{π(t+τ+1)} (sin u / u)² du`. -/
theorem deriv_gTauHat_t_add_tau (t τ : ℝ) :
    deriv (fun s : ℝ ↦ gTauHat τ s) t + deriv (fun s : ℝ ↦ gTauHat s t) τ =
      (2 / π) * ∫ u in (π * (t + τ))..(π * (t + τ + 1)), Real.sin u ^ 2 / u ^ 2 := by
  rw [(hasDerivAt_gTauHat_fst τ t).deriv, (hasDerivAt_gTauHat_snd τ t).deriv,
    show (kernelAtomDeriv (t + τ + 1) - kernelAtomDeriv (t + τ) +
        kernelAtomDeriv (t - τ - 1) - kernelAtomDeriv (t - τ)) +
      (kernelAtomDeriv (t + τ + 1) - kernelAtomDeriv (t + τ) -
        kernelAtomDeriv (t - τ - 1) + kernelAtomDeriv (t - τ)) =
      2 * (kernelAtomDeriv (t + τ + 1) - kernelAtomDeriv (t + τ)) by ring,
    two_mul_kernelAtomDeriv_sub_eq_integral]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu _
  have hu0 : u ≠ 0 := by simpa using hu
  rw [Real.sinc_of_ne_zero hu0, div_pow]

/-- Strict positivity of the directional sum `(∂/∂t) ĝ_τ(t) + (∂/∂τ) ĝ_τ(t) > 0` for all `t, τ`. -/
theorem deriv_gTauHat_t_add_tau_pos (t τ : ℝ) :
    0 < deriv (fun s : ℝ ↦ gTauHat τ s) t + deriv (fun s : ℝ ↦ gTauHat s t) τ := by
  rw [(hasDerivAt_gTauHat_fst τ t).deriv, (hasDerivAt_gTauHat_snd τ t).deriv,
    show (kernelAtomDeriv (t + τ + 1) - kernelAtomDeriv (t + τ) +
        kernelAtomDeriv (t - τ - 1) - kernelAtomDeriv (t - τ)) +
      (kernelAtomDeriv (t + τ + 1) - kernelAtomDeriv (t + τ) -
        kernelAtomDeriv (t - τ - 1) + kernelAtomDeriv (t - τ)) =
      2 * (kernelAtomDeriv (t + τ + 1) - kernelAtomDeriv (t + τ)) by ring]
  exact two_mul_kernelAtomDeriv_sub_pos (t + τ)


end Papers.arxiv_2210_10029
