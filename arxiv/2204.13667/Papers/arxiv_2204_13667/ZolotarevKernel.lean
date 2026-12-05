module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_13667.DistinguishedLog
public import Papers.arxiv_2204_13667.LevyKernels

import PaperLib.Probability.LevyProcess.LevyKhintchine
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.MeasureTheory.Measure.LevyConvergence

/-!
# Zolotarev Kernels, QID Spectral Theory, and Rational Infinite Divisibility

Zolotarev's Fourier–Stieltjes kernel representation, the
Lévy–Khinchine–Zolotarev characteristic exponent, quasi-infinitely divisible (QID) spectral pairs
`(γ, G)`, `τ`-invariance, uniqueness of spectral pairs, convolution powers of distribution
functions, backward 1D Lévy–Khinchine realization, rational infinite divisibility (`F * F⁻ = F⁺`),
and the Bernoulli QID witness for `arXiv:2204.13667v1` (Sections 1 & 4).

## Main declarations

* `Papers.arxiv_2204_13667.zolotarevSupport`, `Papers.arxiv_2204_13667.zolotarevU`,
  `Papers.arxiv_2204_13667.zolotarevRho`, `Papers.arxiv_2204_13667.zolotarevV`,
  `Papers.arxiv_2204_13667.zolotarevW`, `Papers.arxiv_2204_13667.zolotarevReducedKernel`,
  `Papers.arxiv_2204_13667.zolotarevKernel`,
  `Papers.arxiv_2204_13667.stieltjesSetIntegral_zolotarevW`.
* `Papers.arxiv_2204_13667.zolotarevExponent`, `Papers.arxiv_2204_13667.HasQIDSpectralPair`,
  `Papers.arxiv_2204_13667.IsQuasiInfinitelyDivisibleCdf`,
  `Papers.arxiv_2204_13667.HasQIDSpectralPair.change_tau`,
  `Papers.arxiv_2204_13667.HasQIDSpectralPair.unique`.
* `Papers.arxiv_2204_13667.convCdf`, `Papers.arxiv_2204_13667.convPowCdf`,
  `Papers.arxiv_2204_13667.IsInfinitelyDivisibleCdf`,
  `Papers.arxiv_2204_13667.exists_isInfinitelyDivisibleCdf_of_monotone_spectral`,
  `Papers.arxiv_2204_13667.HasQIDSpectralPair.exists_infinitelyDivisible_factorization`,
  `Papers.arxiv_2204_13667.bernoulliCdf`,
  `Papers.arxiv_2204_13667.exists_quasiInfinitelyDivisible_not_infinitelyDivisible`.

## Source correspondence

* `arXiv:2204.13667v1`, Section 1 (`\label{def_ReprLevyKhinchine}`, `main.tex` lines 114–121) and
  Section 4 (`\label{lm_UVW}`, `main.tex` lines 520–585, 617–619, 668, 718–756).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

/-! ### Zolotarev kernels -/

/-- The compact Zolotarev support interval `A_{t,τ} = {s : ℝ | |s| ≤ max |t| τ}`. -/
def zolotarevSupport (t τ : ℝ) : Set ℝ := {s : ℝ | |s| ≤ max |t| τ}
theorem zolotarevSupport_def (t τ : ℝ) : zolotarevSupport t τ = {s : ℝ | |s| ≤ max |t| τ} := (rfl)
@[simp, grind =] theorem mem_zolotarevSupport {t τ s : ℝ} :
    s ∈ zolotarevSupport t τ ↔ |s| ≤ max |t| τ := Iff.rfl

/-- Identification of `zolotarevSupport t τ` with `[-max |t| τ, max |t| τ]`. -/
theorem zolotarevSupport_eq_Icc (t τ : ℝ) :
    zolotarevSupport t τ = Set.Icc (-max |t| τ) (max |t| τ) := by
  ext s; simp [zolotarevSupport, abs_le]

/-- Measurability of `zolotarevSupport t τ`. -/
theorem measurableSet_zolotarevSupport (t τ : ℝ) : MeasurableSet (zolotarevSupport t τ) := by
  rw [zolotarevSupport_eq_Icc]; exact measurableSet_Icc

/-- Discrete Zolotarev step combination. -/
noncomputable def zolotarevU (t τ s : ℝ) : ℝ :=
  stepCdf t s - stepCdf 0 s - (t / (2 * τ)) * (stepCdf τ s - stepCdf (-τ) s)
theorem zolotarevU_def (t τ s : ℝ) : zolotarevU t τ s =
    stepCdf t s - stepCdf 0 s - (t / (2 * τ)) * (stepCdf τ s - stepCdf (-τ) s) := (rfl)

/-- Piecewise-linear Zolotarev density. -/
noncomputable def zolotarevRho (t τ s : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (|s - t| - |s| - (t / (2 * τ)) * (|s - τ| - |s + τ|))
theorem zolotarevRho_def (t τ s : ℝ) : zolotarevRho t τ s =
    -(1 / 2 : ℝ) * (|s - t| - |s| - (t / (2 * τ)) * (|s - τ| - |s + τ|)) := (rfl)

/-- Absolutely continuous Zolotarev component `V_{t,τ}(s) = ∫_{(-∞, s]} ρ_{t,τ}(y) dy`. -/
noncomputable def zolotarevV (t τ s : ℝ) : ℝ := ∫ y in Set.Iic s, zolotarevRho t τ y
theorem zolotarevV_def (t τ s : ℝ) :
    zolotarevV t τ s = ∫ y in Set.Iic s, zolotarevRho t τ y := (rfl)

/-- Combined Zolotarev integrator `W_{t,τ} = U_{t,τ} + V_{t,τ}`. -/
noncomputable def zolotarevW (t τ s : ℝ) : ℝ := zolotarevU t τ s + zolotarevV t τ s
theorem zolotarevW_def (t τ s : ℝ) : zolotarevW t τ s = zolotarevU t τ s + zolotarevV t τ s := (rfl)

/-- Reduced Zolotarev kernel `φ_{t,τ}(x)`, continuously extended at `x = 0` by `-t^2 / 2`. -/
noncomputable def zolotarevReducedKernel (t τ x : ℝ) : ℂ :=
  if x = 0 then -((t : ℂ) ^ 2 / 2) else (Complex.exp (↑t * ↑x * Complex.I) - 1 -
    ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) * ((1 / x ^ 2 : ℝ) : ℂ)
theorem zolotarevReducedKernel_def (t τ x : ℝ) : zolotarevReducedKernel t τ x =
    if x = 0 then -((t : ℂ) ^ 2 / 2) else (Complex.exp (↑t * ↑x * Complex.I) - 1 -
      ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) * ((1 / x ^ 2 : ℝ) : ℂ) := (rfl)
@[simp, grind =] theorem zolotarevReducedKernel_zero (t τ : ℝ) :
    zolotarevReducedKernel t τ 0 = -((t : ℂ) ^ 2 / 2) := by simp [zolotarevReducedKernel]
@[grind =] theorem zolotarevReducedKernel_of_ne_zero {t τ x : ℝ} (hx : x ≠ 0) :
    zolotarevReducedKernel t τ x = (Complex.exp (↑t * ↑x * Complex.I) - 1 -
      ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) * ((1 / x ^ 2 : ℝ) : ℂ) := by
  simp [zolotarevReducedKernel, hx]

/-- Full Zolotarev–Lévy–Khinchine kernel, continuously extended at `x = 0` by `-t^2 / 2`. -/
noncomputable def zolotarevKernel (t τ x : ℝ) : ℂ :=
  if x = 0 then -((t : ℂ) ^ 2 / 2) else (Complex.exp (↑t * ↑x * Complex.I) - 1 -
    ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) * (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ)
theorem zolotarevKernel_def (t τ x : ℝ) : zolotarevKernel t τ x =
    if x = 0 then -((t : ℂ) ^ 2 / 2) else (Complex.exp (↑t * ↑x * Complex.I) - 1 -
      ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) * (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) :=
  (rfl)
@[simp, grind =] theorem zolotarevKernel_zero (t τ : ℝ) :
    zolotarevKernel t τ 0 = -((t : ℂ) ^ 2 / 2) := by simp [zolotarevKernel]
@[grind =] theorem zolotarevKernel_of_ne_zero {t τ x : ℝ} (hx : x ≠ 0) : zolotarevKernel t τ x =
    (Complex.exp (↑t * ↑x * Complex.I) - 1 - ((t / τ : ℝ) : ℂ) * Complex.I *
      (Real.sin (τ * x) : ℂ)) * (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) := by simp [zolotarevKernel, hx]
@[simp, grind =] theorem zolotarevKernel_zero_left (τ x : ℝ) : zolotarevKernel 0 τ x = 0 := by
  by_cases hx : x = 0 <;> simp [zolotarevKernel, hx]

private lemma zolotarevKernel_eq_add_reduced (t τ x : ℝ) : zolotarevKernel t τ x =
    (Complex.exp (↑t * ↑x * Complex.I) - 1 -
      ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) + zolotarevReducedKernel t τ x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [zolotarevKernel_of_ne_zero hx, zolotarevReducedKernel_of_ne_zero hx,
      show (((1 + x ^ 2) / x ^ 2 : ℝ) : ℂ) = 1 + ((1 / x ^ 2 : ℝ) : ℂ) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx]; ring]; ring

/-- Real part identity `(zolotarevKernel t τ x).re = -cosineLevyKernel t x`. -/
theorem re_zolotarevKernel (t τ x : ℝ) : (zolotarevKernel t τ x).re = -cosineLevyKernel t x := by
  by_cases hx : x = 0
  · subst hx; rw [zolotarevKernel_zero, cosineLevyKernel_zero,
      show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  · rw [zolotarevKernel_of_ne_zero hx, cosineLevyKernel_of_ne_zero hx,
      show ↑t * ↑x * Complex.I = ↑(t * x) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.mul_im, Complex.sub_im,
      Complex.add_im]; ring

/-- Vanishing imaginary part `(zolotarevKernel τ τ x).im = 0` for `0 < τ`. -/
theorem im_zolotarevKernel_self {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (zolotarevKernel τ τ x).im = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [zolotarevKernel_zero,
      show -((τ : ℂ) ^ 2 / 2) = ((-((τ : ℝ) ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_im]
  · rw [zolotarevKernel_of_ne_zero hx, div_self hτ.ne',
      show ↑τ * ↑x * Complex.I = ↑(τ * x) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_one, one_mul, Complex.mul_im, Complex.sub_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]; ring

/-- Support vanishing of `zolotarevU` and `zolotarevRho` outside `zolotarevSupport t τ`. -/
theorem zolotarevU_and_zolotarevRho_eq_zero_of_notMem {τ : ℝ} (hτ : 0 < τ) (t : ℝ) {s : ℝ}
    (hs : s ∉ zolotarevSupport t τ) : zolotarevU t τ s = 0 ∧ zolotarevRho t τ s = 0 := by
  rw [mem_zolotarevSupport, not_le] at hs; have hτ_ne : τ ≠ 0 := hτ.ne'
  have ht_le : |t| ≤ max |t| τ := le_max_left _ _; have hτ_le : τ ≤ max |t| τ := le_max_right _ _
  rcases lt_abs.mp hs with hs_gt | hs_lt
  · have hst : t < s := (le_abs_self t).trans_lt (ht_le.trans_lt hs_gt)
    have hs0 : 0 < s := hτ.trans (hτ_le.trans_lt hs_gt)
    refine ⟨by simp [zolotarevU, stepCdf_of_le hst.le, stepCdf_of_le hs0.le,
        stepCdf_of_le (hτ_le.trans_lt hs_gt).le, stepCdf_of_le (by linarith : -τ ≤ s)], ?_⟩
    rw [zolotarevRho, abs_of_pos (by linarith), abs_of_pos hs0, abs_of_pos (by linarith),
      abs_of_pos (by linarith)]; field_simp; ring
  · have hst : s < t := by linarith [neg_abs_le t]
    have hs0 : s < 0 := by linarith
    refine ⟨by simp [zolotarevU, stepCdf_of_lt hst, stepCdf_of_lt hs0,
        stepCdf_of_lt (by linarith : s < τ), stepCdf_of_lt (by linarith : s < -τ)], ?_⟩
    rw [zolotarevRho, abs_of_neg (by linarith), abs_of_neg hs0, abs_of_neg (by linarith),
      abs_of_neg (by linarith)]; field_simp; ring

/-- Continuity of `zolotarevRho t τ` on `ℝ`. -/
@[fun_prop] theorem continuous_zolotarevRho (t τ : ℝ) : Continuous (zolotarevRho t τ) := by
  unfold zolotarevRho; fun_prop

private lemma abs_zolotarevRho_le {τ : ℝ} (hτ : 0 < τ) (t s : ℝ) : |zolotarevRho t τ s| ≤ |t| := by
  have h1 : |(|s - t| - |s|)| ≤ |t| := (abs_abs_sub_abs_le_abs_sub (s - t) s).trans_eq (by simp)
  have h2 : |(|s - τ| - |s + τ|)| ≤ 2 * τ := (abs_abs_sub_abs_le_abs_sub (s - τ) (s + τ)).trans_eq
    (by rw [show s - τ - (s + τ) = -(2 * τ) by ring, abs_neg, abs_of_pos (by positivity)])
  rw [zolotarevRho, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h3 := abs_sub (|s - t| - |s|) (t / (2 * τ) * (|s - τ| - |s + τ|))
  rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * τ)] at h3
  linarith [(mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ |t| / (2 * τ))).trans_eq
    (div_mul_cancel₀ |t| (by positivity))]

/-- Global Lebesgue integrability of `zolotarevRho t τ` for `0 < τ`. -/
theorem integrable_zolotarevRho {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Integrable (zolotarevRho t τ) volume :=
  (continuous_zolotarevRho t τ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (by rw [zolotarevSupport_eq_Icc]; exact isCompact_Icc) fun _ hs ↦
      by_contra fun hnot ↦ hs (zolotarevU_and_zolotarevRho_eq_zero_of_notMem hτ t hnot).2)

/-- Membership of `zolotarevU t τ` in `IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_zolotarevU (t τ : ℝ) : IsRightContBVZeroAtBot (zolotarevU t τ) :=
  show IsRightContBVZeroAtBot ((stepCdf t - stepCdf 0) -
    fun s ↦ (t / (2 * τ)) * ((stepCdf τ - stepCdf (-τ)) s)) from
    ((isRightContBVZeroAtBot_stepCdf t).sub (isRightContBVZeroAtBot_stepCdf 0)).sub
      (((isRightContBVZeroAtBot_stepCdf τ).sub (isRightContBVZeroAtBot_stepCdf (-τ))).const_mul _)

private lemma signedMeasure_ext_of_Iic_local {μ ν : SignedMeasure ℝ}
    (h : ∀ x : ℝ, μ (Set.Iic x) = ν (Set.Iic x)) : μ = ν := by
  have hadd (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (s : Set ℝ) :
      ((μ₁ + μ₂) s).toReal = μ₁.real s + μ₂.real s := by
    simp [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measureReal_def]
  have heq : μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart =
      ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart :=
    Measure.ext_of_Iic _ _ fun x ↦ (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)).mp <| by
        have hx := h x; rw [μ.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic,
          ν.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic] at hx
        rw [hadd, hadd]; linarith
  ext s hs; rw [μ.apply_eq_posPart_real_sub_negPart_real hs,
    ν.apply_eq_posPart_real_sub_negPart_real hs]
  have hs' := congr_arg (fun ρ : Measure ℝ ↦ (ρ s).toReal) heq; simp only [hadd] at hs'; linarith
private lemma isRightContBVZeroAtBot_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsRightContBVZeroAtBot (fun x ↦ μ.real (Set.Iic x)) ∧
      Monotone (fun x ↦ μ.real (Set.Iic x)) := by
  refine ⟨?_, fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (measure_ne_top μ _)⟩
  by_cases hμ : μ Set.univ = 0
  · exact (funext fun _ ↦ by simp [Measure.measure_univ_eq_zero.mp hμ] :
      (fun x ↦ μ.real (Set.Iic x)) = 0) ▸ .zero
  · let ρ : Measure ℝ := (μ Set.univ)⁻¹ • μ
    have : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_mul_cancel hμ (measure_ne_top μ _)]⟩
    have hne : (μ Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μ _⟩
    have heq : (fun x ↦ μ.real (Set.Iic x)) = fun x ↦ μ.real Set.univ * cdf ρ x := funext fun x ↦ by
      simp [ρ, cdf_eq_real, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
        mul_inv_cancel₀ hne]
    exact heq ▸ (isRightContBVZeroAtBot_of_isCdf (isCdf_cdf ρ)).const_mul (μ.real Set.univ)
private lemma stieltjesIntegral_measureReal_Iic_sub (μp μn : Measure ℝ) [IsFiniteMeasure μp]
    [IsFiniteMeasure μn] {ψ : ℝ → ℂ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) :
    stieltjesIntegral (fun x ↦ μp.real (Set.Iic x) - μn.real (Set.Iic x)) ψ =
      (∫ x, ψ x ∂μp) - ∫ x, ψ x ∂μn := by
  have hmeas (μ : Measure ℝ) [IsFiniteMeasure μ] :
      ((isRightContBVZeroAtBot_measureReal_Iic μ).1.toStieltjesFunction
        (isRightContBVZeroAtBot_measureReal_Iic μ).2).measure = μ := by
    let S := (isRightContBVZeroAtBot_measureReal_Iic μ).1.toStieltjesFunction
      (isRightContBVZeroAtBot_measureReal_Iic μ).2
    have ht : Tendsto S atBot (nhds 0) := by
      rw [IsRightContBVZeroAtBot.coe_toStieltjesFunction]
      exact (isRightContBVZeroAtBot_measureReal_Iic μ).1.3
    exact Measure.ext_of_Iic _ _ fun x ↦ by
      rw [S.measure_Iic ht x, IsRightContBVZeroAtBot.coe_toStieltjesFunction, sub_zero,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hint (W : ℝ → ℝ) : (signedStieltjesMeasure W).Integrable ψ :=
    integrable_signedStieltjesMeasure_of_bound W hψ.aestronglyMeasurable C hC
  rw [show (fun x ↦ μp.real (Set.Iic x) - μn.real (Set.Iic x)) =
      (fun x ↦ μp.real (Set.Iic x)) - fun x ↦ μn.real (Set.Iic x) from rfl,
    stieltjesIntegral_sub_left (isRightContBVZeroAtBot_measureReal_Iic μp).1
      (isRightContBVZeroAtBot_measureReal_Iic μn).1 (hint _) (hint _),
    stieltjesIntegral_eq_integral_of_monotone (isRightContBVZeroAtBot_measureReal_Iic μp).1
      (isRightContBVZeroAtBot_measureReal_Iic μp).2 ψ,
    stieltjesIntegral_eq_integral_of_monotone (isRightContBVZeroAtBot_measureReal_Iic μn).1
      (isRightContBVZeroAtBot_measureReal_Iic μn).2 ψ, hmeas μp, hmeas μn]
private lemma max_zero_sub_max_neg (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total r 0 with h | h <;> simp [h]
private lemma zolotarevV_eq_measureReal_sub {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    let μp := volume.withDensity (fun y ↦ ENNReal.ofReal (max (zolotarevRho t τ y) 0))
    let μn := volume.withDensity (fun y ↦ ENNReal.ofReal (max (-zolotarevRho t τ y) 0))
    IsFiniteMeasure μp ∧ IsFiniteMeasure μn ∧
      ∀ s : ℝ, zolotarevV t τ s = μp.real (Set.Iic s) - μn.real (Set.Iic s) := by
  have hint := integrable_zolotarevRho hτ t
  have hp_int : Integrable (fun y ↦ max (zolotarevRho t τ y) 0) volume := hint.pos_part
  have hn_int : Integrable (fun y ↦ max (-zolotarevRho t τ y) 0) volume := hint.neg.pos_part
  refine ⟨isFiniteMeasure_withDensity_ofReal hp_int.2,
    isFiniteMeasure_withDensity_ofReal hn_int.2, fun s ↦ ?_⟩
  have hreal_eq (g : ℝ → ℝ) (hg : Integrable g volume) (hnn : ∀ y, 0 ≤ g y) :
      (volume.withDensity (fun y ↦ ENNReal.ofReal (g y))).real (Set.Iic s) =
        ∫ y in Set.Iic s, g y := by
    rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hg.aestronglyMeasurable.restrict]
  rw [zolotarevV_def, hreal_eq _ hp_int (fun _ ↦ le_max_right _ _),
    hreal_eq _ hn_int (fun _ ↦ le_max_right _ _),
    ← integral_sub hp_int.integrableOn hn_int.integrableOn]
  exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ (max_zero_sub_max_neg _).symm

/-- Membership of `zolotarevV t τ` in `IsRightContBVZeroAtBot` for `0 < τ`. -/
theorem isRightContBVZeroAtBot_zolotarevV {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    IsRightContBVZeroAtBot (zolotarevV t τ) := by
  obtain ⟨_, _, heq⟩ := zolotarevV_eq_measureReal_sub hτ t
  exact funext heq ▸ (isRightContBVZeroAtBot_measureReal_Iic _).1.sub
    (isRightContBVZeroAtBot_measureReal_Iic _).1

/-- Identification of `signedStieltjesMeasure (zolotarevV t τ)` with `volume.withDensityᵥ`. -/
theorem signedStieltjesMeasure_zolotarevV {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    signedStieltjesMeasure (zolotarevV t τ) = volume.withDensityᵥ (zolotarevRho t τ) :=
  signedMeasure_ext_of_Iic_local fun x ↦ by
    rw [signedStieltjesMeasure_Iic (isRightContBVZeroAtBot_zolotarevV hτ t) x,
      withDensityᵥ_apply (integrable_zolotarevRho hτ t) measurableSet_Iic, zolotarevV_def]

/-- Membership of `zolotarevW t τ` in `IsRightContBVZeroAtBot` for `0 < τ`. -/
theorem isRightContBVZeroAtBot_zolotarevW {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    IsRightContBVZeroAtBot (zolotarevW t τ) :=
  (isRightContBVZeroAtBot_zolotarevU t τ).add (isRightContBVZeroAtBot_zolotarevV hτ t)

private lemma stieltjesSetIntegral_eq_indicator {A : Set ℝ} (hA : MeasurableSet A) (W : ℝ → ℝ)
    (φ : ℝ → ℂ) : stieltjesSetIntegral W A φ = stieltjesIntegral W (A.indicator φ) := by
  simp [stieltjesSetIntegral_def, stieltjesIntegral_def, integral_indicator hA]
private lemma exp_sub_exp_neg_eq_two_I_sin (y : ℝ) :
    Complex.exp (↑y * Complex.I) - Complex.exp (-(↑y * Complex.I)) =
      2 * Complex.I * (Real.sin y : ℂ) := by
  rw [show -(↑y * Complex.I) = ↑(-y) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]; simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring

/-- First Zolotarev Fourier–Stieltjes representation. -/
theorem stieltjesSetIntegral_zolotarevU {τ : ℝ} (hτ : 0 < τ) (t x : ℝ) :
    stieltjesSetIntegral (zolotarevU t τ) (zolotarevSupport t τ)
        (fun s ↦ Complex.exp (↑s * ↑x * Complex.I)) =
      Complex.exp (↑t * ↑x * Complex.I) - 1 -
        ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ) := by
  let A := zolotarevSupport t τ; have hA : MeasurableSet A := measurableSet_zolotarevSupport t τ
  let ψ : ℝ → ℂ := A.indicator (fun s ↦ Complex.exp (↑s * ↑x * Complex.I))
  have hψ_meas : Measurable ψ := (Continuous.measurable (by fun_prop)).indicator hA
  have hψ_int (W : ℝ → ℝ) : (signedStieltjesMeasure W).Integrable ψ :=
    integrable_signedStieltjesMeasure_of_bound W hψ_meas.aestronglyMeasurable 1 fun s ↦
      (norm_indicator_le_norm_self _ s).trans
        (by simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (s * x)).le)
  rw [stieltjesSetIntegral_eq_indicator hA, show zolotarevU t τ = (stepCdf t - stepCdf 0) -
      fun s ↦ (t / (2 * τ)) * ((stepCdf τ - stepCdf (-τ)) s) from rfl,
    stieltjesIntegral_sub_left ((isRightContBVZeroAtBot_stepCdf t).sub
      (isRightContBVZeroAtBot_stepCdf 0))
      (((isRightContBVZeroAtBot_stepCdf τ).sub (isRightContBVZeroAtBot_stepCdf (-τ))).const_mul _)
      (hψ_int _) (hψ_int _),
    stieltjesIntegral_sub_left (isRightContBVZeroAtBot_stepCdf t) (isRightContBVZeroAtBot_stepCdf 0)
      (hψ_int _) (hψ_int _),
    stieltjesIntegral_const_mul_left ((isRightContBVZeroAtBot_stepCdf τ).sub
      (isRightContBVZeroAtBot_stepCdf (-τ))) _ (hψ_int _),
    stieltjesIntegral_sub_left (isRightContBVZeroAtBot_stepCdf τ)
      (isRightContBVZeroAtBot_stepCdf (-τ)) (hψ_int _) (hψ_int _)]
  have htA : t ∈ A := mem_zolotarevSupport.mpr (le_max_left |t| τ)
  have h0A : (0 : ℝ) ∈ A := by simp [A, hτ.le]
  have hτA : τ ∈ A := by simp [A, abs_of_pos hτ]
  have hnτA : -τ ∈ A := by simp [A, abs_of_pos hτ]
  simp only [stieltjesIntegral_stepCdf hψ_meas, ψ, indicator_of_mem htA, indicator_of_mem h0A,
    indicator_of_mem hτA, indicator_of_mem hnτA]
  rw [show ↑τ * ↑x * Complex.I = ↑(τ * x) * Complex.I by push_cast; ring,
    show ↑(-τ) * ↑x * Complex.I = -(↑(τ * x) * Complex.I) by push_cast; ring,
    exp_sub_exp_neg_eq_two_I_sin]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']
private lemma intervalIntegral_abs_sub_mul_exp {R a x : ℝ} (ha : a ∈ Set.Icc (-R) R) :
    ∫ s in -R..R, ((|s - a| : ℝ) : ℂ) * Complex.exp (↑s * ↑x * Complex.I) =
      if x = 0 then ((R ^ 2 + a ^ 2 : ℝ) : ℂ)
      else ((((R - a) / (Complex.I * ↑x) + 1 / (x : ℂ) ^ 2) * Complex.exp (↑R * ↑x * Complex.I)) +
        (((-R - a) / (Complex.I * ↑x) + 1 / (x : ℂ) ^ 2) * Complex.exp (↑(-R) * ↑x * Complex.I))) -
        (2 / (x : ℂ) ^ 2) * Complex.exp (↑a * ↑x * Complex.I) := by
  have hcont : Continuous (fun s : ℝ ↦ ((|s - a| : ℝ) : ℂ) * Complex.exp (↑s * ↑x * Complex.I)) :=
    by fun_prop
  have hleft : ∫ s in -R..a, ((|s - a| : ℝ) : ℂ) * Complex.exp (↑s * ↑x * Complex.I) =
      ∫ s in -R..a, (-(s - a : ℂ)) * Complex.exp (↑s * ↑x * Complex.I) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ha.1] at hs
      rw [abs_of_nonpos (by linarith [hs.2]), Complex.ofReal_neg, Complex.ofReal_sub]
  have hright : ∫ s in a..R, ((|s - a| : ℝ) : ℂ) * Complex.exp (↑s * ↑x * Complex.I) =
      ∫ s in a..R, (s - a : ℂ) * Complex.exp (↑s * ↑x * Complex.I) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ha.2] at hs; rw [abs_of_nonneg (by linarith [hs.1]), Complex.ofReal_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-R) a) (hcont.intervalIntegrable a R), hleft, hright]
  by_cases hx : x = 0
  · subst hx; simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      mul_one]
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ (((u - a) ^ 2 / 2 : ℝ) : ℂ)) (s - a : ℂ) s := by
      simpa [Complex.ofReal_sub] using
        ((((hasDerivAt_id' s).sub_const a).pow 2).div_const 2).ofReal_comp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ ((hd s).neg).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) (-R) a),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (Continuous.intervalIntegrable (by fun_prop) a R)]
    simp only [Pi.neg_apply]; push_cast; ring
  · simp only [hx, ↓reduceIte]; have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    let P : ℝ → ℂ := fun u ↦
      (((u : ℂ) - a) / (Complex.I * ↑x) + 1 / (x : ℂ) ^ 2) * Complex.exp (↑u * ↑x * Complex.I)
    have hP_deriv (s : ℝ) :
        HasDerivAt P (((s : ℂ) - a) * Complex.exp (↑s * ↑x * Complex.I)) s := by
      have hd1 : HasDerivAt (fun u : ℝ ↦ ((u : ℂ) - a) / (Complex.I * ↑x) + 1 / (x : ℂ) ^ 2)
          (1 / (Complex.I * ↑x)) s := by
        simpa using (((hasDerivAt_id' s).ofReal_comp.sub_const (a : ℂ)).div_const
          (Complex.I * ↑x)).add_const (1 / (x : ℂ) ^ 2)
      have hd2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (↑u * ↑x * Complex.I))
          (Complex.exp (↑s * ↑x * Complex.I) * (↑x * Complex.I)) s := by
        simpa [mul_assoc] using (((hasDerivAt_id' s).ofReal_comp.mul_const (↑x * Complex.I)).cexp)
      convert hd1.mul hd2 using 1; field_simp [hxc, Complex.I_ne_zero]
      linear_combination -Complex.I_sq
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ ((hP_deriv s).neg).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) (-R) a),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP_deriv s)
        (Continuous.intervalIntegrable (by fun_prop) a R)]
    simp only [P, Pi.neg_apply, sub_self, zero_div, zero_add, Complex.ofReal_neg]; ring

/-- Explicit Fourier transform of `zolotarevRho t τ` over `zolotarevSupport t τ` (`0 < τ`). -/
theorem setIntegral_exp_mul_zolotarevRho {τ : ℝ} (hτ : 0 < τ) (t x : ℝ) :
    ∫ s in zolotarevSupport t τ, Complex.exp (↑s * ↑x * Complex.I) * (zolotarevRho t τ s : ℂ) =
      zolotarevReducedKernel t τ x := by
  set R : ℝ := max |t| τ; have hR_pos : 0 < R := hτ.trans_le (le_max_right _ _)
  rw [zolotarevSupport_eq_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have htR : t ∈ Set.Icc (-R) R := abs_le.mp (le_max_left |t| τ)
  have h0R : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
  have hτR : τ ∈ Set.Icc (-R) R := abs_le.mp (by rw [abs_of_pos hτ]; exact le_max_right _ _)
  have hnτR : -τ ∈ Set.Icc (-R) R := abs_le.mp (by simp [abs_of_pos hτ, R])
  have hint (a : ℝ) :
      IntervalIntegrable (fun s : ℝ ↦ ((|s - a| : ℝ) : ℂ) * Complex.exp (↑s * ↑x * Complex.I))
        volume (-R) R := Continuous.intervalIntegrable (by fun_prop) (-R) R
  have hrew : (fun s : ℝ ↦ Complex.exp (↑s * ↑x * Complex.I) * (zolotarevRho t τ s : ℂ)) =
      fun s : ℝ ↦ -(1 / 2 : ℂ) * ((((|s - t| : ℝ) : ℂ) * Complex.exp (↑s * ↑x * Complex.I) -
        ((|s - 0| : ℝ) : ℂ) * Complex.exp (↑s * ↑x * Complex.I)) -
        ((t / (2 * τ) : ℝ) : ℂ) * (((|s - τ| : ℝ) : ℂ) * Complex.exp (↑s * ↑x * Complex.I) -
          ((|s - (-τ)| : ℝ) : ℂ) * Complex.exp (↑s * ↑x * Complex.I))) := funext fun s ↦ by
    simp only [zolotarevRho, sub_zero, sub_neg_eq_add]; push_cast; ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hint t).sub (hint 0)) (((hint τ).sub (hint (-τ))).const_mul _),
    intervalIntegral.integral_sub (hint t) (hint 0), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hint τ) (hint (-τ)),
    intervalIntegral_abs_sub_mul_exp htR, intervalIntegral_abs_sub_mul_exp h0R,
    intervalIntegral_abs_sub_mul_exp hτR, intervalIntegral_abs_sub_mul_exp hnτR]
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  by_cases hx : x = 0
  · subst hx; simp only [↓reduceIte, zolotarevReducedKernel_zero]; push_cast; field_simp [hτc]; ring
  · simp only [hx, ↓reduceIte, zolotarevReducedKernel_of_ne_zero hx]
    have hsin_eq : Complex.I * (Real.sin (τ * x) : ℂ) =
        (Complex.exp (↑τ * ↑x * Complex.I) - Complex.exp (-(↑τ * ↑x * Complex.I))) / 2 := by
      have h := exp_sub_exp_neg_eq_two_I_sin (τ * x)
      rw [show ↑(τ * x) * Complex.I = ↑τ * ↑x * Complex.I by push_cast; ring] at h
      linear_combination -(1 / 2 : ℂ) * h
    rw [show ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ) =
      ((t / τ : ℝ) : ℂ) * (Complex.I * (Real.sin (τ * x) : ℂ)) by ring, hsin_eq]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_inv,
      Complex.ofReal_pow, one_div, neg_mul]
    field_simp [hτc, Complex.ofReal_ne_zero.mpr hx, Complex.I_ne_zero]; ring

/-- Second Zolotarev Fourier–Stieltjes representation. -/
theorem stieltjesSetIntegral_zolotarevV {τ : ℝ} (hτ : 0 < τ) (t x : ℝ) :
    stieltjesSetIntegral (zolotarevV t τ) (zolotarevSupport t τ)
        (fun s ↦ Complex.exp (↑s * ↑x * Complex.I)) = zolotarevReducedKernel t τ x := by
  let A := zolotarevSupport t τ; have hA : MeasurableSet A := measurableSet_zolotarevSupport t τ
  let φ : ℝ → ℂ := fun s ↦ Complex.exp (↑s * ↑x * Complex.I); let ψ : ℝ → ℂ := A.indicator φ
  have hψ_meas : Measurable ψ := (Continuous.measurable (by fun_prop)).indicator hA
  have hψ_bnd : ∀ s, ‖ψ s‖ ≤ 1 := fun s ↦ (norm_indicator_le_norm_self φ s).trans
    (by simpa [φ, Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (s * x)).le)
  obtain ⟨_, _, heq⟩ := zolotarevV_eq_measureReal_sub hτ t
  let gp : ℝ → ℝ := fun y ↦ max (zolotarevRho t τ y) 0
  let gn : ℝ → ℝ := fun y ↦ max (-zolotarevRho t τ y) 0
  rw [stieltjesSetIntegral_eq_indicator hA, funext heq,
    stieltjesIntegral_measureReal_Iic_sub _ _ hψ_meas hψ_bnd,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_prod (g : ℝ → ℝ) (hg : Integrable g volume) :
      Integrable (fun s ↦ g s • ψ s) volume :=
    Integrable.mono' hg.norm (hg.aestronglyMeasurable.smul hψ_meas.aestronglyMeasurable)
      (ae_of_all _ fun s ↦ by
        rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hψ_bnd s))
  have hp_s : (fun s ↦ (ENNReal.ofReal (gp s)).toReal • ψ s) = fun s ↦ gp s • ψ s :=
    funext fun s ↦ by rw [ENNReal.toReal_ofReal (le_max_right _ _)]
  have hn_s : (fun s ↦ (ENNReal.ofReal (gn s)).toReal • ψ s) = fun s ↦ gn s • ψ s :=
    funext fun s ↦ by rw [ENNReal.toReal_ofReal (le_max_right _ _)]
  change (∫ s, (ENNReal.ofReal (gp s)).toReal • ψ s) - ∫ s, (ENNReal.ofReal (gn s)).toReal • ψ s = _
  rw [hp_s, hn_s, ← integral_sub (hint_prod gp (integrable_zolotarevRho hτ t).pos_part)
    (hint_prod gn (integrable_zolotarevRho hτ t).neg.pos_part),
    ← setIntegral_exp_mul_zolotarevRho hτ t x, ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ A
  · simp only [ψ, indicator_of_mem hs, Complex.real_smul, gp, gn]
    have hm : ((max (zolotarevRho t τ s) 0 : ℝ) : ℂ) - ((max (-zolotarevRho t τ s) 0 : ℝ) : ℂ) =
        (zolotarevRho t τ s : ℂ) := by exact_mod_cast max_zero_sub_max_neg (zolotarevRho t τ s)
    linear_combination hm * φ s
  · simp [ψ, hs]

/-- Combined Zolotarev Fourier–Stieltjes representation. -/
theorem stieltjesSetIntegral_zolotarevW {τ : ℝ} (hτ : 0 < τ) (t x : ℝ) :
    stieltjesSetIntegral (zolotarevW t τ) (zolotarevSupport t τ)
        (fun s ↦ Complex.exp (↑s * ↑x * Complex.I)) = zolotarevKernel t τ x := by
  have hint (W : ℝ → ℝ) :
      (signedStieltjesMeasure W).Integrable (fun s : ℝ ↦ Complex.exp (↑s * ↑x * Complex.I)) :=
    integrable_signedStieltjesMeasure_of_bound W (Continuous.aestronglyMeasurable (by fun_prop)) 1
      fun s ↦ by simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (s * x)).le
  rw [show zolotarevW t τ = zolotarevU t τ + zolotarevV t τ from rfl,
    stieltjesSetIntegral_add_left (isRightContBVZeroAtBot_zolotarevU t τ)
      (isRightContBVZeroAtBot_zolotarevV hτ t) (measurableSet_zolotarevSupport t τ)
      (hint _) (hint _), stieltjesSetIntegral_zolotarevU hτ t x,
    stieltjesSetIntegral_zolotarevV hτ t x, zolotarevKernel_eq_add_reduced]

/-- Joint continuity of `(t, x) ↦ zolotarevReducedKernel t τ x` on `ℝ × ℝ` for `0 < τ`. -/
theorem continuous_zolotarevReducedKernel_uncurry {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : ℝ × ℝ ↦ zolotarevReducedKernel p.1 τ p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  set T : ℝ := |t₀| + 1; set R : ℝ := max T τ
  have hR_nonneg : 0 ≤ R := hτ.le.trans (le_max_right _ _)
  have hcont_int : Continuous (fun p : ℝ × ℝ ↦
      ∫ s in -R..R, Complex.exp (↑s * ↑p.2 * Complex.I) * (zolotarevRho p.1 τ s : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold zolotarevRho; fun_prop) (-R) R
  refine (hcont_int.continuousAt (x := (t₀, x₀))).congr_of_eventuallyEq ?_
  have hopen : IsOpen {p : ℝ × ℝ | |p.1| < T} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  filter_upwards [hopen.mem_nhds (by dsimp [T]; linarith)] with ⟨t, x⟩ (ht : |t| < T)
  rw [← setIntegral_exp_mul_zolotarevRho hτ t x,
    intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (fun s hs ↦ abs_le.mp ((mem_zolotarevSupport.mp hs).trans (max_le_max ht.le le_rfl)))
    fun s hs ↦ by rw [(zolotarevU_and_zolotarevRho_eq_zero_of_notMem hτ t hs.2).2]; simp).symm

/-- Pointwise continuity of `zolotarevReducedKernel t τ` on `ℝ` for `0 < τ`. -/
@[fun_prop] theorem continuous_zolotarevReducedKernel {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Continuous (zolotarevReducedKernel t τ) :=
  (continuous_zolotarevReducedKernel_uncurry hτ).comp (Continuous.prodMk_right t)

/-- Joint continuity of `(t, x) ↦ zolotarevKernel t τ x` on `ℝ × ℝ` for `0 < τ`. -/
theorem continuous_zolotarevKernel_uncurry {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : ℝ × ℝ ↦ zolotarevKernel p.1 τ p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ zolotarevKernel p.1 τ p.2) = fun p : ℝ × ℝ ↦
      (Complex.exp (↑p.1 * ↑p.2 * Complex.I) - 1 -
        ((p.1 / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * p.2) : ℂ)) +
        zolotarevReducedKernel p.1 τ p.2 from
      funext fun ⟨t, x⟩ ↦ zolotarevKernel_eq_add_reduced t τ x]
  exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (↑p.1 * ↑p.2 * Complex.I) - 1 -
    ((p.1 / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * p.2) : ℂ)).add
      (continuous_zolotarevReducedKernel_uncurry hτ)

/-- Pointwise continuity of `zolotarevKernel t τ` on `ℝ` for `0 < τ`. -/
@[fun_prop] theorem continuous_zolotarevKernel {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Continuous (zolotarevKernel t τ) :=
  (continuous_zolotarevKernel_uncurry hτ).comp (Continuous.prodMk_right t)

/-- Explicit uniform norm bound on `zolotarevReducedKernel t τ x` for `0 < τ`. -/
theorem norm_zolotarevReducedKernel_le {τ : ℝ} (hτ : 0 < τ) (t x : ℝ) :
    ‖zolotarevReducedKernel t τ x‖ ≤ 2 * max |t| τ * |t| := by
  rw [← setIntegral_exp_mul_zolotarevRho hτ t x, zolotarevSupport_eq_Icc]
  have hR : 0 ≤ max |t| τ := hτ.le.trans (le_max_right _ _)
  refine (norm_setIntegral_le_of_norm_le_const (C := |t|) measure_Icc_lt_top fun s _ ↦ ?_).trans_eq
    (by rw [Real.volume_real_Icc_of_le (by linarith)]; ring)
  rw [norm_mul, show ‖Complex.exp (↑s * ↑x * Complex.I)‖ = 1 by
    simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (s * x), one_mul,
    Complex.norm_real, Real.norm_eq_abs]; exact abs_zolotarevRho_le hτ t s

/-- Global boundedness of `Set.range (zolotarevReducedKernel t τ)` for `0 < τ`. -/
theorem isBounded_range_zolotarevReducedKernel {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Bornology.IsBounded (Set.range (zolotarevReducedKernel t τ)) :=
  Metric.isBounded_iff_subset_closedBall (c := (0 : ℂ)).mpr
    ⟨2 * max |t| τ * |t|, by rintro _ ⟨x, rfl⟩; simpa using norm_zolotarevReducedKernel_le hτ t x⟩

/-- Explicit uniform norm bound on `zolotarevKernel t τ x` for `0 < τ`. -/
theorem norm_zolotarevKernel_le {τ : ℝ} (hτ : 0 < τ) (t x : ℝ) :
    ‖zolotarevKernel t τ x‖ ≤ 2 * max |t| τ * |t| + 2 + |t| / τ := by
  rw [zolotarevKernel_eq_add_reduced]
  have hexp : ‖Complex.exp (↑t * ↑x * Complex.I)‖ = 1 := by
    simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (t * x)
  have hsin : ‖((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)‖ ≤ |t| / τ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hτ,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have h1 : ‖Complex.exp (↑t * ↑x * Complex.I) - 1 -
      ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)‖ ≤ 2 + |t| / τ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hsin).trans_eq
      (by rw [hexp, norm_one]; ring))
  linarith [norm_add_le (Complex.exp (↑t * ↑x * Complex.I) - 1 -
    ((t / τ : ℝ) : ℂ) * Complex.I * (Real.sin (τ * x) : ℂ)) (zolotarevReducedKernel t τ x),
    norm_zolotarevReducedKernel_le hτ t x]

/-- Global boundedness of `Set.range (zolotarevKernel t τ)` for `0 < τ`. -/
theorem isBounded_range_zolotarevKernel {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Bornology.IsBounded (Set.range (zolotarevKernel t τ)) :=
  Metric.isBounded_iff_subset_closedBall (c := (0 : ℂ)).mpr ⟨2 * max |t| τ * |t| + 2 + |t| / τ,
    by rintro _ ⟨x, rfl⟩; simpa using norm_zolotarevKernel_le hτ t x⟩

/-- Fubini representation `∫ zolotarevKernel t τ x dG(x) = ∫_{A_{t,τ}} fourierStieltjes G s dW`. -/
theorem stieltjesIntegral_zolotarevKernel_eq {τ : ℝ} (hτ : 0 < τ) (G : ℝ → ℝ) (t : ℝ) :
    stieltjesIntegral G (zolotarevKernel t τ) =
      stieltjesSetIntegral (zolotarevW t τ) (zolotarevSupport t τ) (fourierStieltjes G) := by
  conv_lhs => rw [show zolotarevKernel t τ = fun (x : ℝ) ↦ stieltjesSetIntegral (zolotarevW t τ)
      (zolotarevSupport t τ) (fun s ↦ Complex.exp (↑s * ↑x * Complex.I)) from
    funext fun x ↦ (stieltjesSetIntegral_zolotarevW hτ t x).symm]
  rw [show fourierStieltjes G =
      fun (s : ℝ) ↦ stieltjesIntegral G (fun x ↦ Complex.exp (↑s * ↑x * Complex.I)) from
    funext (fourierStieltjes_def G)]
  exact stieltjesIntegral_stieltjesSetIntegral_swap G (zolotarevW t τ) (zolotarevSupport t τ)
    (Φ := fun s x ↦ Complex.exp (↑s * ↑x * Complex.I)) (by fun_prop)
    (Metric.isBounded_iff_subset_closedBall (c := (0 : ℂ)).mpr ⟨1, by
      rintro _ ⟨⟨s, x⟩, rfl⟩
      simpa [Complex.ofReal_mul] using (Complex.norm_exp_ofReal_mul_I (s * x)).le⟩)

/-! ### Zolotarev exponent, QID spectral pairs, `τ`-invariance, and uniqueness -/

/-- The Lévy–Khinchine–Zolotarev characteristic exponent. -/
noncomputable def zolotarevExponent (τ γ : ℝ) (G : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.I * (t : ℂ) * (γ : ℂ) + stieltjesIntegral G (zolotarevKernel t τ)
theorem zolotarevExponent_def (τ γ : ℝ) (G : ℝ → ℝ) (t : ℝ) : zolotarevExponent τ γ G t =
    Complex.I * (t : ℂ) * (γ : ℂ) + stieltjesIntegral G (zolotarevKernel t τ) := (rfl)
@[simp, grind =] theorem zolotarevExponent_zero (τ γ : ℝ) (G : ℝ → ℝ) :
    zolotarevExponent τ γ G 0 = 0 := by simp [zolotarevExponent_def, stieltjesIntegral_def]

private lemma integrable_zolotarevKernel {τ : ℝ} (hτ : 0 < τ) (G : ℝ → ℝ) (t : ℝ) :
    (signedStieltjesMeasure G).Integrable (zolotarevKernel t τ) :=
  integrable_signedStieltjesMeasure_of_continuous_bounded G (continuous_zolotarevKernel hτ t)
    (isBounded_range_zolotarevKernel hτ t)

/-- Continuity of `zolotarevExponent τ γ G` on `ℝ` for `0 < τ`. -/
@[fun_prop] theorem continuous_zolotarevExponent {τ : ℝ} (hτ : 0 < τ) (γ : ℝ) (G : ℝ → ℝ) :
    Continuous (zolotarevExponent τ γ G) := by
  have hint_cont (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Continuous (fun t : ℝ ↦ ∫ x, zolotarevKernel t τ x ∂μ) := by
    rw [continuous_iff_continuousAt]; intro t₀
    set R : ℝ := |t₀| + 1; set M : ℝ := 2 * max R τ * R + 2 + R / τ
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M)
      (Eventually.of_forall fun t ↦ (continuous_zolotarevKernel hτ t).aestronglyMeasurable)
      (Filter.mem_of_superset (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦
        ae_of_all μ fun x ↦ (norm_zolotarevKernel_le hτ t x).trans <| by
          have hd : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          have htR : |t| ≤ R := by linarith [abs_sub_abs_le_abs_sub t t₀]
          have hmax : max |t| τ ≤ max R τ := max_le_max htR le_rfl
          have hmul : 2 * max |t| τ * |t| ≤ 2 * max R τ * R :=
            mul_le_mul (by linarith) htR (abs_nonneg t) (by positivity)
          change _ ≤ 2 * max R τ * R + 2 + R / τ
          linarith [div_le_div_of_nonneg_right htR hτ.le])
      (integrable_const M) (ae_of_all μ fun x ↦
        ((continuous_zolotarevKernel_uncurry hτ).comp (Continuous.prodMk_left x)).continuousAt)
  rw [show zolotarevExponent τ γ G = fun (t : ℝ) ↦ Complex.I * (t : ℂ) * (γ : ℂ) +
      ((∫ x, zolotarevKernel t τ x ∂(signedStieltjesMeasure G).toJordanDecomposition.posPart) -
        (∫ x, zolotarevKernel t τ x ∂(signedStieltjesMeasure G).toJordanDecomposition.negPart))
    from funext fun t ↦ by rw [zolotarevExponent_def, stieltjesIntegral_def]]
  exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.I * (t : ℂ) * (γ : ℂ)).add
    ((hint_cont _).sub (hint_cont _))

/-- Real part `(zolotarevExponent τ γ G t).re = -stieltjesIntegralReal G (cosineLevyKernel t)`. -/
theorem re_zolotarevExponent {τ : ℝ} (hτ : 0 < τ) (γ : ℝ) (G : ℝ → ℝ) (t : ℝ) :
    (zolotarevExponent τ γ G t).re = -stieltjesIntegralReal G (cosineLevyKernel t) := by
  rw [zolotarevExponent_def, Complex.add_re,
    re_stieltjesIntegral (integrable_zolotarevKernel hτ G t),
    show (Complex.I * (t : ℂ) * (γ : ℂ)).re = 0 by simp, zero_add,
    show (fun x ↦ (zolotarevKernel t τ x).re) = fun x ↦ (-1 : ℝ) * cosineLevyKernel t x from
      funext fun x ↦ by rw [re_zolotarevKernel]; ring, stieltjesIntegralReal_const_mul]; ring

/-- Imaginary part normalization `(zolotarevExponent τ γ G τ).im = τ * γ` at `t = τ > 0`. -/
theorem im_zolotarevExponent_self {τ : ℝ} (hτ : 0 < τ) (γ : ℝ) (G : ℝ → ℝ) :
    (zolotarevExponent τ γ G τ).im = τ * γ := by
  rw [zolotarevExponent_def, Complex.add_im,
    im_stieltjesIntegral (integrable_zolotarevKernel hτ G τ),
    show (Complex.I * (τ : ℂ) * (γ : ℂ)).im = τ * γ by simp, funext (im_zolotarevKernel_self hτ),
    show (fun _ : ℝ ↦ (0 : ℝ)) = fun x ↦ (0 : ℝ) * x from funext fun _ ↦ by ring,
    stieltjesIntegralReal_const_mul, zero_mul, add_zero]

/-- Second-difference representation. -/
theorem zolotarevExponent_secondDiff {τ : ℝ} (hτ : 0 < τ) (γ : ℝ) (G : ℝ → ℝ) (t s : ℝ) :
    zolotarevExponent τ γ G t -
        (1 / 2 : ℂ) * (zolotarevExponent τ γ G (t - s) + zolotarevExponent τ γ G (t + s)) =
      stieltjesIntegral G
        (fun x ↦ Complex.exp (↑t * ↑x * Complex.I) * (cosineLevyKernel s x : ℂ)) := by
  have hint_t := integrable_zolotarevKernel hτ G t
  have hint_m := integrable_zolotarevKernel hτ G (t - s)
  have hint_p := integrable_zolotarevKernel hτ G (t + s)
  have hsum := stieltjesIntegral_add hint_m hint_p
  have hmul := stieltjesIntegral_const_mul G (1 / 2 : ℂ)
    (zolotarevKernel (t - s) τ + zolotarevKernel (t + s) τ)
  have hsub := stieltjesIntegral_sub hint_t (φ₂ := fun x ↦
    (1 / 2 : ℂ) * (zolotarevKernel (t - s) τ + zolotarevKernel (t + s) τ) x)
    ((hint_m.add hint_p).smul (1 / 2 : ℂ))
  have hcomb : zolotarevExponent τ γ G t -
      (1 / 2 : ℂ) * (zolotarevExponent τ γ G (t - s) + zolotarevExponent τ γ G (t + s)) =
      stieltjesIntegral G (fun x ↦ zolotarevKernel t τ x -
        (1 / 2 : ℂ) * (zolotarevKernel (t - s) τ x + zolotarevKernel (t + s) τ x)) := by
    rw [zolotarevExponent_def, zolotarevExponent_def, zolotarevExponent_def]
    simp only [Pi.add_apply] at hsub hmul
    change stieltjesIntegral G (fun x ↦ zolotarevKernel t τ x -
      (1 / 2 : ℂ) * (zolotarevKernel (t - s) τ x + zolotarevKernel (t + s) τ x)) = _ at hsub
    push_cast; linear_combination (1 / 2 : ℂ) * hsum + hmul - hsub
  rw [hcomb]; congr 1; funext x; by_cases hx : x = 0
  · subst hx; simp [zolotarevKernel_zero, cosineLevyKernel_zero]; ring
  · simp only [zolotarevKernel_of_ne_zero hx, cosineLevyKernel_of_ne_zero hx]
    have hexp (u : ℝ) : Complex.exp (↑(t + u) * ↑x * Complex.I) =
        Complex.exp (↑t * ↑x * Complex.I) * Complex.exp (↑u * ↑x * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcos : (Real.cos (s * x) : ℂ) =
        (Complex.exp (↑(-s) * ↑x * Complex.I) + Complex.exp (↑s * ↑x * Complex.I)) / 2 := by
      rw [show ↑(-s) * ↑x * Complex.I = ↑(-(s * x)) * Complex.I by push_cast; ring,
        show ↑s * ↑x * Complex.I = ↑(s * x) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
    rw [show t - s = t + -s by ring, hexp (-s), hexp s]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_neg] at hcos ⊢
    rw [hcos]; field_simp [Complex.ofReal_ne_zero.mpr hτ.ne', Complex.ofReal_ne_zero.mpr hx]; ring

/-- Laplace inversion identity recovering `fourierStieltjes G t`. -/
theorem integral_zolotarevExponent_secondDiff_mul_exp_neg {τ : ℝ} (hτ : 0 < τ) (γ : ℝ)
    (G : ℝ → ℝ) (t : ℝ) : ∫ s in Set.Ioi (0 : ℝ), (zolotarevExponent τ γ G t -
      (1 / 2 : ℂ) * (zolotarevExponent τ γ G (t - s) + zolotarevExponent τ γ G (t + s))) *
      (Real.exp (-s) : ℂ) = fourierStieltjes G t := by
  simp_rw [zolotarevExponent_secondDiff hτ γ G t]
  let Φ : ℝ → ℝ → ℂ := fun s x ↦
    (Real.exp (-s) : ℂ) * (Complex.exp (↑t * ↑x * Complex.I) * (cosineLevyKernel s x : ℂ))
  simp_rw [show ∀ s : ℝ,
      stieltjesIntegral G (fun x ↦ Complex.exp (↑t * ↑x * Complex.I) * (cosineLevyKernel s x : ℂ)) *
        (Real.exp (-s) : ℂ) = stieltjesIntegral G (fun x ↦ Φ s x) from
    fun s ↦ by rw [mul_comm, ← stieltjesIntegral_const_mul]]
  have hprod_int (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (Function.uncurry Φ) ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) := by
    have hcont : Continuous (Function.uncurry Φ) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst.neg)).mul
        ((Complex.continuous_exp.comp ((continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp continuous_cosineLevyKernel_uncurry))
    refine (((integrableOn_sq_add_const_mul_exp_neg 4).const_mul (1 / 2)).mul_prod
      (integrable_const (1 : ℝ))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun ⟨s, x⟩ ↦ ?_)
    have hexp : ‖Complex.exp (↑t * ↑x * Complex.I)‖ = 1 := by
      simpa [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I (t * x)
    simp only [Function.uncurry, Φ, norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (cosineLevyKernel_nonneg s x)]
    exact (mul_le_mul_of_nonneg_left (cosineLevyKernel_le s x) (Real.exp_nonneg _)).trans_eq
      (by ring)
  rw [integral_stieltjesIntegral_swap (volume.restrict (Set.Ioi (0 : ℝ))) G
    (hprod_int _) (hprod_int _)]
  have hinner (x : ℝ) : ∫ s in Set.Ioi (0 : ℝ), Φ s x = Complex.exp (↑t * ↑x * Complex.I) := by
    rw [show (fun s : ℝ ↦ Φ s x) = fun s : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I) *
        ((cosineLevyKernel s x * Real.exp (-s) : ℝ) : ℂ) from
      funext fun s ↦ by simp only [Φ, Complex.ofReal_mul]; ring,
      integral_const_mul, integral_complex_ofReal, integral_cosineLevyKernel_mul_exp_neg,
      Complex.ofReal_one, mul_one]
  simp_rw [hinner]; exact (fourierStieltjes_def G t).symm

/-- Distribution function `F` has Zolotarev spectral pair `(γ, G)` at `τ > 0`. -/
structure HasQIDSpectralPair (τ : ℝ) (F : ℝ → ℝ) (γ : ℝ) (G : ℝ → ℝ) : Prop where
  /-- Positivity of the Zolotarev centering parameter `τ`. -/
  pos_tau : 0 < τ
  /-- `F` is a cumulative distribution function. -/
  isCdf : IsCdf F
  /-- `G` belongs to $\mathbf{V}$ (`IsRightContBVZeroAtBot`). -/
  bv_spectral : IsRightContBVZeroAtBot G
  /-- Lévy–Khinchine–Zolotarev formula `charFunCdf F t = exp (zolotarevExponent τ γ G t)`. -/
  charFunCdf_eq : ∀ t : ℝ, charFunCdf F t = Complex.exp (zolotarevExponent τ γ G t)
theorem hasQIDSpectralPair_def (τ : ℝ) (F : ℝ → ℝ) (γ : ℝ) (G : ℝ → ℝ) :
    HasQIDSpectralPair τ F γ G ↔ 0 < τ ∧ IsCdf F ∧ IsRightContBVZeroAtBot G ∧
      ∀ t : ℝ, charFunCdf F t = Complex.exp (zolotarevExponent τ γ G t) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩
@[simp, grind =] theorem hasQIDSpectralPair_iff {τ : ℝ} {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ} :
    HasQIDSpectralPair τ F γ G ↔ 0 < τ ∧ IsCdf F ∧ IsRightContBVZeroAtBot G ∧
      ∀ t : ℝ, charFunCdf F t = Complex.exp (zolotarevExponent τ γ G t) :=
  hasQIDSpectralPair_def τ F γ G

/-- Quasi-infinitely divisible cumulative distribution functions. -/
def IsQuasiInfinitelyDivisibleCdf (F : ℝ → ℝ) : Prop := ∃ γ G, HasQIDSpectralPair 1 F γ G
theorem isQuasiInfinitelyDivisibleCdf_def (F : ℝ → ℝ) :
    IsQuasiInfinitelyDivisibleCdf F ↔ ∃ γ G, HasQIDSpectralPair 1 F γ G := Iff.rfl

/-- Every QID characteristic function is everywhere nonvanishing on `ℝ`. -/
theorem HasQIDSpectralPair.charFunCdf_ne_zero {τ : ℝ} {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (h : HasQIDSpectralPair τ F γ G) (t : ℝ) : charFunCdf F t ≠ 0 := by
  rw [h.charFunCdf_eq t]; exact Complex.exp_ne_zero _

/-- Distinguished logarithm identity. -/
theorem HasQIDSpectralPair.distinguishedLog_charFunCdf_eq {τ : ℝ} {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (h : HasQIDSpectralPair τ F γ G) (t : ℝ) :
    distinguishedLog (charFunCdf F) t = zolotarevExponent τ γ G t :=
  (congrFun (eq_distinguishedLog_of_continuous_of_exp_eq
    (continuous_zolotarevExponent h.pos_tau γ G) (zolotarevExponent_zero τ γ G)
    (fun s ↦ (h.charFunCdf_eq s).symm)) t).symm

/-- Global lower bound on `‖charFunCdf F t‖`. -/
theorem HasQIDSpectralPair.norm_charFunCdf_ge {τ : ℝ} {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (h : HasQIDSpectralPair τ F γ G) (t : ℝ) :
    Real.exp (-(t ^ 2 / 2 + 2) * totalVariationReal G) ≤ ‖charFunCdf F t‖ := by
  rw [h.charFunCdf_eq t, Complex.norm_exp, re_zolotarevExponent h.pos_tau, Real.exp_le_exp]
  have hnorm := norm_stieltjesIntegral_le_mul_totalVariationReal h.bv_spectral
    (φ := fun x ↦ (cosineLevyKernel t x : ℂ)) (C := t ^ 2 / 2 + 2) fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (cosineLevyKernel_nonneg t x)]
      exact cosineLevyKernel_le t x
  rw [stieltjesIntegral_ofReal, Complex.norm_real, Real.norm_eq_abs] at hnorm
  linarith [(abs_le.mp hnorm).2]

private lemma zolotarevKernel_sub_tau {τ₀ τ : ℝ} (t x : ℝ) :
    zolotarevKernel t τ₀ x - zolotarevKernel t τ x =
      Complex.I * (t : ℂ) * (((zolotarevKernel 1 τ₀ x - zolotarevKernel 1 τ x).im : ℝ) : ℂ) := by
  have h1 : zolotarevKernel t τ₀ x - zolotarevKernel t τ x =
      (t : ℂ) * (zolotarevKernel 1 τ₀ x - zolotarevKernel 1 τ x) := by
    by_cases hx : x = 0 <;> simp only [hx, ↓reduceIte, zolotarevKernel, one_div] <;> push_cast <;>
      ring
  have him : zolotarevKernel 1 τ₀ x - zolotarevKernel 1 τ x =
      Complex.I * (((zolotarevKernel 1 τ₀ x - zolotarevKernel 1 τ x).im : ℝ) : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (zolotarevKernel 1 τ₀ x - zolotarevKernel 1 τ x)]
    simp [Complex.sub_re, re_zolotarevKernel, mul_comm]
  conv_lhs => rw [h1, him]
  ring

/-- Centering-scale invariance: changing `τ₀ > 0` to `τ > 0` preserves `G`. -/
theorem HasQIDSpectralPair.change_tau {τ₀ τ : ℝ} {F : ℝ → ℝ} {γ₀ : ℝ} {G : ℝ → ℝ}
    (h : HasQIDSpectralPair τ₀ F γ₀ G) (hτ : 0 < τ) : ∃ γ : ℝ, HasQIDSpectralPair τ F γ G := by
  let d : ℝ → ℝ := fun x ↦ (zolotarevKernel 1 τ₀ x - zolotarevKernel 1 τ x).im
  refine ⟨γ₀ + stieltjesIntegralReal G d, hτ, h.isCdf, h.bv_spectral, fun t ↦ ?_⟩
  rw [h.charFunCdf_eq t]; congr 1
  have hdiff : stieltjesIntegral G (zolotarevKernel t τ₀) -
      stieltjesIntegral G (zolotarevKernel t τ) =
      Complex.I * (t : ℂ) * (stieltjesIntegralReal G d : ℂ) := by
    rw [← stieltjesIntegral_sub (integrable_zolotarevKernel h.pos_tau G t)
      (integrable_zolotarevKernel hτ G t),
      show zolotarevKernel t τ₀ - zolotarevKernel t τ = fun x ↦ (Complex.I * (t : ℂ)) * (d x : ℂ)
        from funext fun x ↦ by simpa [Pi.sub_apply, d, mul_assoc] using zolotarevKernel_sub_tau t x,
      stieltjesIntegral_const_mul, stieltjesIntegral_ofReal]
  rw [zolotarevExponent_def, zolotarevExponent_def, Complex.ofReal_add]; linear_combination hdiff

/-- Any `HasQIDSpectralPair τ F γ G` implies `IsQuasiInfinitelyDivisibleCdf F`. -/
theorem HasQIDSpectralPair.isQuasiInfinitelyDivisibleCdf {τ : ℝ} {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (h : HasQIDSpectralPair τ F γ G) : IsQuasiInfinitelyDivisibleCdf F :=
  let ⟨γ₁, h₁⟩ := h.change_tau zero_lt_one; ⟨γ₁, G, h₁⟩

/-- Equivalence of `IsQuasiInfinitelyDivisibleCdf F` with spectral pairs at every `τ > 0`. -/
theorem isQuasiInfinitelyDivisibleCdf_iff_forall_tau {F : ℝ → ℝ} :
    IsQuasiInfinitelyDivisibleCdf F ↔ ∀ τ : ℝ, 0 < τ → ∃ γ G, HasQIDSpectralPair τ F γ G :=
  ⟨fun ⟨_, G, h₀⟩ _ hτ ↦ let ⟨γ, h⟩ := h₀.change_tau hτ; ⟨γ, G, h⟩, fun h ↦ h 1 zero_lt_one⟩

/-- Equivalence of `IsQuasiInfinitelyDivisibleCdf F` with a spectral pair at some `τ > 0`. -/
theorem isQuasiInfinitelyDivisibleCdf_iff_exists_tau {F : ℝ → ℝ} :
    IsQuasiInfinitelyDivisibleCdf F ↔ ∃ τ γ G, HasQIDSpectralPair τ F γ G :=
  ⟨fun ⟨γ, G, h⟩ ↦ ⟨1, γ, G, h⟩, fun ⟨_, _, _, h⟩ ↦ h.isQuasiInfinitelyDivisibleCdf⟩

/-- Uniqueness of the QID spectral pair `(γ, G)` at fixed `τ > 0`. -/
theorem HasQIDSpectralPair.unique {τ : ℝ} {F : ℝ → ℝ} {γ₁ γ₂ : ℝ} {G₁ G₂ : ℝ → ℝ}
    (h₁ : HasQIDSpectralPair τ F γ₁ G₁) (h₂ : HasQIDSpectralPair τ F γ₂ G₂) :
    γ₁ = γ₂ ∧ G₁ = G₂ := by
  have hexp_eq : ∀ t : ℝ, zolotarevExponent τ γ₁ G₁ t = zolotarevExponent τ γ₂ G₂ t := fun t ↦ by
    rw [← h₁.distinguishedLog_charFunCdf_eq t, ← h₂.distinguishedLog_charFunCdf_eq t]
  have him := congr_arg Complex.im (hexp_eq τ)
  rw [im_zolotarevExponent_self h₁.pos_tau, im_zolotarevExponent_self h₁.pos_tau] at him
  refine ⟨mul_left_cancel₀ h₁.pos_tau.ne' him,
    h₁.bv_spectral.eq_of_fourierStieltjes_eq h₂.bv_spectral fun t ↦ ?_⟩
  rw [← integral_zolotarevExponent_secondDiff_mul_exp_neg h₁.pos_tau γ₁ G₁ t,
    ← integral_zolotarevExponent_secondDiff_mul_exp_neg h₁.pos_tau γ₂ G₂ t]; simp_rw [hexp_eq]

/-! ### Infinite divisibility, backward Lévy–Khinchine, rational ID, and Bernoulli QID witness -/

/-- Convolution `F₁ * F₂` of two cumulative distribution functions. -/
noncomputable def convCdf (F₁ F₂ : ℝ → ℝ) : ℝ → ℝ :=
  @dite _ (IsCdf F₁ ∧ IsCdf F₂) (Classical.propDecidable _)
    (fun h ↦ fun x ↦ cdf ((cdfProbabilityMeasure h.1 : Measure ℝ) ∗
      (cdfProbabilityMeasure h.2 : Measure ℝ)) x) (fun _ ↦ 0)
theorem convCdf_def (F₁ F₂ : ℝ → ℝ) : convCdf F₁ F₂ = @dite _ (IsCdf F₁ ∧ IsCdf F₂)
    (Classical.propDecidable _) (fun h ↦ fun x ↦ cdf ((cdfProbabilityMeasure h.1 : Measure ℝ) ∗
      (cdfProbabilityMeasure h.2 : Measure ℝ)) x) (fun _ ↦ 0) := (rfl)

/-- Explicit formula for `convCdf F₁ F₂` when `IsCdf F₁` and `IsCdf F₂`. -/
theorem convCdf_of_isCdf {F₁ F₂ : ℝ → ℝ} (h₁ : IsCdf F₁) (h₂ : IsCdf F₂) :
    convCdf F₁ F₂ = fun x ↦ cdf ((cdfProbabilityMeasure h₁ : Measure ℝ) ∗
      (cdfProbabilityMeasure h₂ : Measure ℝ)) x := by classical exact dite_eq_left ⟨h₁, h₂⟩
private lemma cdfProbabilityMeasure_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (cdfProbabilityMeasure (isCdf_cdf ν) : Measure ℝ) = ν := by
  let S := (isCdf_cdf ν).toStieltjesFunction
  have htend : Tendsto S atBot (nhds 0) := by
    rw [IsCdf.coe_toStieltjesFunction]; exact (isCdf_cdf ν).tendsto_atBot
  exact Measure.ext_of_Iic _ _ fun x ↦ by
    rw [coe_cdfProbabilityMeasure, S.measure_Iic htend x, IsCdf.coe_toStieltjesFunction, sub_zero,
      cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
private lemma convCdf_cdf (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    convCdf (fun x ↦ cdf μ₁ x) (fun x ↦ cdf μ₂ x) = fun x ↦ cdf (μ₁ ∗ μ₂) x := by
  rw [convCdf_of_isCdf (isCdf_cdf μ₁) (isCdf_cdf μ₂), cdfProbabilityMeasure_cdf,
    cdfProbabilityMeasure_cdf]

/-- Convolution of two cumulative distribution functions is a cumulative distribution function. -/
theorem isCdf_convCdf {F₁ F₂ : ℝ → ℝ} (h₁ : IsCdf F₁) (h₂ : IsCdf F₂) :
    IsCdf (convCdf F₁ F₂) := by rw [convCdf_of_isCdf h₁ h₂]; exact isCdf_cdf _

/-- Multiplicativity of characteristic functions under `convCdf`. -/
theorem charFunCdf_convCdf {F₁ F₂ : ℝ → ℝ} (h₁ : IsCdf F₁) (h₂ : IsCdf F₂) (t : ℝ) :
    charFunCdf (convCdf F₁ F₂) t = charFunCdf F₁ t * charFunCdf F₂ t := by
  rw [convCdf_of_isCdf h₁ h₂, charFunCdf_eq_charFun (isCdf_cdf _), cdfProbabilityMeasure_cdf,
    MeasureTheory.charFun_conv, ← charFunCdf_eq_charFun h₁, ← charFunCdf_eq_charFun h₂]

/-- Iterated `n`-fold convolution power `F^{*n}`. -/
noncomputable def convPowCdf (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => stepCdf 0
  | n + 1 => convCdf (convPowCdf F n) F
@[simp, grind =] theorem convPowCdf_zero (F : ℝ → ℝ) : convPowCdf F 0 = stepCdf 0 := (rfl)
@[simp, grind =] theorem convPowCdf_succ (F : ℝ → ℝ) (n : ℕ) :
    convPowCdf F (n + 1) = convCdf (convPowCdf F n) F := (rfl)

/-- Every `n`-fold convolution power of a CDF is a CDF. -/
theorem isCdf_convPowCdf {F : ℝ → ℝ} (hF : IsCdf F) : ∀ n : ℕ, IsCdf (convPowCdf F n)
  | 0 => isCdf_stepCdf 0
  | n + 1 => isCdf_convCdf (isCdf_convPowCdf hF n) hF

/-- Characteristic function power identity `charFunCdf (convPowCdf F n) t = (charFunCdf F t)^n`. -/
theorem charFunCdf_convPowCdf {F : ℝ → ℝ} (hF : IsCdf F) (n : ℕ) (t : ℝ) :
    charFunCdf (convPowCdf F n) t = charFunCdf F t ^ n := by
  induction n with
  | zero => simp [charFunCdf_def]
  | succ n ih => rw [convPowCdf_succ, charFunCdf_convCdf (isCdf_convPowCdf hF n) hF, ih, pow_succ]
private lemma isProbabilityMeasure_convolutionPower (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ n : ℕ, IsProbabilityMeasure (μ.convolutionPower n)
  | 0 => by rw [Measure.convolutionPower_zero]; infer_instance
  | n + 1 => by
      let := isProbabilityMeasure_convolutionPower μ n
      rw [Measure.convolutionPower_succ]; infer_instance
private lemma convPowCdf_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ n : ℕ, convPowCdf (fun x ↦ cdf μ x) n = fun x ↦ cdf (μ.convolutionPower n) x
  | 0 => by simp [stepCdf_def]
  | n + 1 => by
      let := isProbabilityMeasure_convolutionPower μ n
      rw [convPowCdf_succ, convPowCdf_cdf μ n, convCdf_cdf, Measure.convolutionPower_succ,
        Measure.conv_comm]

/-- Infinite divisibility of a cumulative distribution function `F`. -/
def IsInfinitelyDivisibleCdf (F : ℝ → ℝ) : Prop :=
  IsCdf F ∧ ∀ n : ℕ, 1 ≤ n → ∃ F_n : ℝ → ℝ, IsCdf F_n ∧ convPowCdf F_n n = F
theorem isInfinitelyDivisibleCdf_def (F : ℝ → ℝ) : IsInfinitelyDivisibleCdf F ↔
    IsCdf F ∧ ∀ n : ℕ, 1 ≤ n → ∃ F_n : ℝ → ℝ, IsCdf F_n ∧ convPowCdf F_n n = F := Iff.rfl
private noncomputable abbrev eucl1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 x
private lemma eucl1_norm_sq (x : ℝ) : ‖eucl1 x‖ ^ 2 = x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [eucl1]
private lemma eucl1_inner (x y : ℝ) : ⟪eucl1 x, eucl1 y⟫ = x * y := by
  rw [EuclideanSpace.inner_single_left]; simp [eucl1]
private lemma charFun_map_proj0 (ρ : Measure (EuclideanSpace ℝ (Fin 1))) (t : ℝ) :
    MeasureTheory.charFun (ρ.map (EuclideanSpace.proj (0 : Fin 1))) t =
      MeasureTheory.charFun ρ (eucl1 t) := by
  rw [charFun_apply_real, charFun_apply,
    integral_map (EuclideanSpace.proj 0).continuous.measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  congr 1; funext z
  rw [show ⟪z, eucl1 t⟫ = t * EuclideanSpace.proj (0 : Fin 1) z by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp]; push_cast; ring

/-- Backward one-dimensional Lévy–Khinchine realization: for any
`0 < τ`, `γ : ℝ`, and monotone `G` in `IsRightContBVZeroAtBot`, there exists an infinitely
divisible cumulative distribution function `F` with Zolotarev spectral pair `(γ, G)`. -/
theorem exists_isInfinitelyDivisibleCdf_of_monotone_spectral {τ : ℝ} (hτ : 0 < τ) (γ : ℝ)
    {G : ℝ → ℝ} (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G) :
    ∃ F : ℝ → ℝ, IsInfinitelyDivisibleCdf F ∧ HasQIDSpectralPair τ F γ G := by
  let μG : Measure ℝ := (hG.toStieltjesFunction hmono).measure
  let μGc : Measure ℝ := μG.restrict ({0}ᶜ)
  let dens : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + x ^ 2) / x ^ 2)
  have heucl_meas : Measurable eucl1 := (show eucl1 = fun x : ℝ ↦
    x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by ext x i; fin_cases i; simp [eucl1]) ▸
      (continuous_id.smul continuous_const).measurable
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := (μGc.withDensity dens).map eucl1
  have hμGc_zero : μGc {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0), Set.inter_compl_self, measure_empty]
  have hν_levy : IsLevyMeasure ν := by
    rw [isLevyMeasure_iff]
    have h0_pre : eucl1 ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1))) = {0} := Set.ext fun x ↦
      ⟨fun h ↦ by simpa [eucl1] using congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h,
        fun h ↦ by simp [Set.mem_singleton_iff.mp h, eucl1]⟩
    refine ⟨by rw [Measure.map_apply heucl_meas (measurableSet_singleton 0), h0_pre,
      withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_eq_zero.mpr hμGc_zero,
      lintegral_zero_measure], ?_⟩
    rw [lintegral_map (by fun_prop) heucl_meas,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal 2) fun x ↦ ?_).trans_lt
      (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
    simp only [Pi.mul_apply, eucl1_norm_sq, dens,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + x ^ 2) / x ^ 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : x = 0
    · simp [hx]
    · rcases le_or_gt (x ^ 2) 1 with hle | hgt
      · rw [min_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]; linarith
      · rw [min_eq_right hgt.le, mul_one, div_le_iff₀ (sq_pos_of_ne_zero hx)]; linarith
  have hint_lk (t : ℝ) : Integrable
      (fun x ↦ ((1 + x ^ 2) / x ^ 2) • levyKhintchineKernel (eucl1 t) (eucl1 x)) μGc := by
    have hνt := integrable_levyKhintchineKernel hν_levy (eucl1 t)
    have hm := (integrable_map_measure hνt.aestronglyMeasurable heucl_meas.aemeasurable).mp hνt
    exact ((integrable_withDensity_iff_integrable_smul' (f := dens) (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hm).congr
      (ae_of_all _ fun x ↦ by dsimp [dens]; rw [ENNReal.toReal_ofReal (by positivity)])
  let bShift : ℝ → ℝ := fun x ↦ (zolotarevKernel 1 τ x).im -
    (levyKhintchineKernel (eucl1 1) (eucl1 x)).im * ((1 + x ^ 2) / x ^ 2)
  have hbShift_int : Integrable bShift μGc :=
    (Integrable.of_bound ((Complex.continuous_im.comp
        (continuous_zolotarevKernel hτ 1)).aestronglyMeasurable) (2 * max |1| τ * |1| + 2 + |1| / τ)
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le ((Complex.abs_im_le_norm _).trans
        (norm_zolotarevKernel_le hτ 1 x)))).sub <|
      (Complex.imCLM.integrable_comp (hint_lk 1)).congr (ae_of_all _ fun x ↦ by
        dsimp; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          mul_comm])
  let b : ℝ := γ + ∫ x, bShift x ∂μGc
  let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ : Fin 1 ↦ μG.real {0})
  let trip : LevyTriplet 1 := ⟨eucl1 b, Q, Matrix.PosSemidef.diagonal fun _ ↦ measureReal_nonneg,
    ν, hν_levy⟩
  have hexp_eq (t : ℝ) : levyKhintchineExponent trip (eucl1 t) = zolotarevExponent τ γ G t := by
    rw [levyKhintchineExponent_def, zolotarevExponent_def,
      stieltjesIntegral_eq_integral_of_monotone hG hmono]
    have hzk_int : Integrable (zolotarevKernel t τ) μG :=
      Integrable.of_bound (continuous_zolotarevKernel hτ t).aestronglyMeasurable
        (2 * max |t| τ * |t| + 2 + |t| / τ) (ae_of_all _ fun x ↦ norm_zolotarevKernel_le hτ t x)
    rw [← integral_add_compl (measurableSet_singleton 0) hzk_int]
    have h0_part : ∫ x in ({0} : Set ℝ), zolotarevKernel t τ x ∂μG =
        -(((1 / 2 : ℝ) * ((eucl1 t).ofLp ⬝ᵥ Q.mulVec (eucl1 t).ofLp) : ℝ) : ℂ) := by
      rw [setIntegral_congr_fun (g := fun _ ↦ -((t : ℂ) ^ 2 / 2)) (measurableSet_singleton 0)
        fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, zolotarevKernel_zero], setIntegral_const,
        Complex.real_smul]
      simp only [Q, eucl1, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_one, PiLp.ofLp_single,
        Pi.single_eq_same]; push_cast; ring
    have hν_part : ∫ z, levyKhintchineKernel (eucl1 t) z ∂ν =
        ∫ x, ((1 + x ^ 2) / x ^ 2) • levyKhintchineKernel (eucl1 t) (eucl1 x) ∂μGc := by
      rw [integral_map heucl_meas.aemeasurable
          (integrable_levyKhintchineKernel hν_levy (eucl1 t)).aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1; funext x; rw [ENNReal.toReal_ofReal (by positivity)]
    have hc_part : ∫ x, zolotarevKernel t τ x ∂μGc =
        (∫ x, ((1 + x ^ 2) / x ^ 2) • levyKhintchineKernel (eucl1 t) (eucl1 x) ∂μGc) +
          Complex.I * (t : ℂ) * ((∫ x, bShift x ∂μGc : ℝ) : ℂ) := by
      have hint_bs : Integrable (fun x ↦ Complex.I * (t : ℂ) * (bShift x : ℂ)) μGc :=
        hbShift_int.ofReal.const_mul (Complex.I * (t : ℂ))
      have hae : zolotarevKernel t τ =ᵐ[μGc] fun x ↦
          ((1 + x ^ 2) / x ^ 2) • levyKhintchineKernel (eucl1 t) (eucl1 x) +
            Complex.I * (t : ℂ) * (bShift x : ℂ) := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨{0}ᶜ, by rw [mem_ae_iff, compl_compl]; exact hμGc_zero, fun x (hx_ne : x ≠ 0) ↦ ?_⟩
        simp only [bShift, zolotarevKernel_of_ne_zero hx_ne, levyKhintchineKernel_def, eucl1_inner,
          eucl1_norm_sq, mul_one, Complex.ofReal_one, one_mul, Complex.real_smul]
        rw [show ↑t * ↑x * Complex.I = ↑(t * x) * Complex.I by push_cast; ring,
          show (↑(x * t) : ℂ) * Complex.I = ↑(t * x) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]; push_cast; ring
      rw [integral_congr_ae hae, integral_add (hint_lk t) hint_bs, integral_const_mul,
        integral_complex_ofReal]
    change (⟪eucl1 b, eucl1 t⟫ : ℂ) * Complex.I -
      (((1 / 2 : ℝ) * ((eucl1 t).ofLp ⬝ᵥ Q.mulVec (eucl1 t).ofLp) : ℝ) : ℂ) +
      ∫ z, levyKhintchineKernel (eucl1 t) z ∂ν = _
    rw [eucl1_inner, hν_part, h0_part, show (∫ x in ({0} : Set ℝ)ᶜ, zolotarevKernel t τ x ∂μG) =
      ∫ x, zolotarevKernel t τ x ∂μGc from rfl, hc_part]; dsimp [b]; push_cast; ring
  let Preal : ℝ≥0 → Measure ℝ := fun s ↦
    (levyKhintchineSemigroup trip s).map (EuclideanSpace.proj (0 : Fin 1))
  have hsemigroup : IsConvSemigroup Preal := (isConvSemigroup_levyKhintchineSemigroup trip).map
    (EuclideanSpace.proj (0 : Fin 1)).toAddMonoidHom
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  refine ⟨fun x ↦ cdf (Preal 1) x, ⟨isCdf_cdf (Preal 1), fun n hn ↦ ?_⟩,
    ⟨hτ, isCdf_cdf (Preal 1), hG, fun t ↦ ?_⟩⟩
  · let c : ℝ≥0 := (n : ℝ≥0)⁻¹; let := hsemigroup.isProbabilityMeasure c
    have hpow := (hsemigroup.scale c).natCast_eq_convolutionPower n; simp only [mul_one] at hpow
    refine ⟨fun x ↦ cdf (Preal c) x, isCdf_cdf (Preal c), ?_⟩
    rw [convPowCdf_cdf (Preal c) n, ← hpow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  · let := hsemigroup.isProbabilityMeasure 1
    rw [charFunCdf_eq_charFun (isCdf_cdf (Preal 1)), cdfProbabilityMeasure_cdf, charFun_map_proj0,
      charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul, hexp_eq]

/-- Rational infinite divisibility: `F * F_neg = F_pos` for ID laws. -/
theorem HasQIDSpectralPair.exists_infinitelyDivisible_factorization {τ : ℝ} {F : ℝ → ℝ}
    {γ γ_pos γ_neg : ℝ} {G G_pos G_neg : ℝ → ℝ} (h : HasQIDSpectralPair τ F γ G)
    (hdecomp : IsMonotoneBVDecomp G G_pos G_neg) (hγ : γ = γ_pos - γ_neg) :
    ∃ F_pos F_neg : ℝ → ℝ, IsInfinitelyDivisibleCdf F_pos ∧ IsInfinitelyDivisibleCdf F_neg ∧
      HasQIDSpectralPair τ F_pos γ_pos G_pos ∧ HasQIDSpectralPair τ F_neg γ_neg G_neg ∧
      convCdf F F_neg = F_pos ∧
      ∀ t : ℝ, charFunCdf F t = charFunCdf F_pos t / charFunCdf F_neg t := by
  obtain ⟨F_pos, hid_pos, h_pos⟩ := exists_isInfinitelyDivisibleCdf_of_monotone_spectral h.pos_tau
    γ_pos hdecomp.bv_pos hdecomp.monotone_pos
  obtain ⟨F_neg, hid_neg, h_neg⟩ := exists_isInfinitelyDivisibleCdf_of_monotone_spectral h.pos_tau
    γ_neg hdecomp.bv_neg hdecomp.monotone_neg
  have hmul (t : ℝ) : charFunCdf F t * charFunCdf F_neg t = charFunCdf F_pos t := by
    rw [h.charFunCdf_eq t, h_neg.charFunCdf_eq t, h_pos.charFunCdf_eq t, ← Complex.exp_add]
    congr 1; rw [zolotarevExponent_def, zolotarevExponent_def, zolotarevExponent_def,
      show G = G_pos - G_neg from funext hdecomp.eq_sub, hγ,
      stieltjesIntegral_sub_left hdecomp.bv_pos hdecomp.bv_neg
        (integrable_zolotarevKernel h.pos_tau G_pos t)
        (integrable_zolotarevKernel h.pos_tau G_neg t)]; push_cast; ring
  exact ⟨F_pos, F_neg, hid_pos, hid_neg, h_pos, h_neg,
    eq_of_charFunCdf_eq (isCdf_convCdf h.isCdf h_neg.isCdf) h_pos.isCdf fun t ↦ by
      rw [charFunCdf_convCdf h.isCdf h_neg.isCdf t, hmul t],
    fun t ↦ (eq_div_iff (h_neg.charFunCdf_ne_zero t)).mpr (hmul t)⟩

/-- Bernoulli distribution function `bernoulliCdf a x = (1 - a) * 1_0(x) + a * 1_1(x)`. -/
noncomputable def bernoulliCdf (a x : ℝ) : ℝ := (1 - a) * stepCdf 0 x + a * stepCdf 1 x
theorem bernoulliCdf_def (a x : ℝ) :
    bernoulliCdf a x = (1 - a) * stepCdf 0 x + a * stepCdf 1 x := (rfl)

/-- For every `a ∈ [0, 1]`, `bernoulliCdf a` is a cumulative distribution function. -/
theorem isCdf_bernoulliCdf {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : IsCdf (bernoulliCdf a) := by
  refine isCdf_iff.mpr ⟨fun x y hxy ↦ add_le_add
      (mul_le_mul_of_nonneg_left ((isCdf_stepCdf 0).monotone hxy) (by linarith [ha.2]))
      (mul_le_mul_of_nonneg_left ((isCdf_stepCdf 1).monotone hxy) ha.1),
    fun x ↦ (((isCdf_stepCdf 0).continuousWithinAt_Ici x).const_smul (1 - a)).add
      (((isCdf_stepCdf 1).continuousWithinAt_Ici x).const_smul a), ?_, ?_⟩
  · change Tendsto (fun x ↦ (1 - a) * stepCdf 0 x + a * stepCdf 1 x) atBot (nhds 0); simpa using
      ((isCdf_stepCdf 0).tendsto_atBot.const_mul (1 - a)).add
        ((isCdf_stepCdf 1).tendsto_atBot.const_mul a)
  · change Tendsto (fun x ↦ (1 - a) * stepCdf 0 x + a * stepCdf 1 x) atTop (nhds 1); simpa using
      ((isCdf_stepCdf 0).tendsto_atTop.const_mul (1 - a)).add
        ((isCdf_stepCdf 1).tendsto_atTop.const_mul a)

/-- Characteristic function `charFunCdf (bernoulliCdf a) t = (1 - a) + a * e^{it}`. -/
theorem charFunCdf_bernoulliCdf (a t : ℝ) :
    charFunCdf (bernoulliCdf a) t = (1 - a : ℂ) + (a : ℂ) * Complex.exp (↑t * Complex.I) := by
  rw [charFunCdf_def, show bernoulliCdf a =
      (fun x ↦ (1 - a) * stepCdf 0 x) + (fun x ↦ a * stepCdf 1 x) from rfl,
    fourierStieltjes_add ((isRightContBVZeroAtBot_stepCdf 0).const_mul (1 - a))
      ((isRightContBVZeroAtBot_stepCdf 1).const_mul a) t,
    fourierStieltjes_const_mul (isRightContBVZeroAtBot_stepCdf 0) (1 - a) t,
    fourierStieltjes_const_mul (isRightContBVZeroAtBot_stepCdf 1) a t,
    fourierStieltjes_stepCdf, fourierStieltjes_stepCdf]; simp

/-- Signed atom weight of the Zolotarev spectral measure of `bernoulliCdf a` at `k + 1`. -/
noncomputable def bernoulliAtomWeight (a : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((a / (1 - a)) ^ (k + 1) / (k + 1 : ℝ)) *
    (((k + 1 : ℝ) ^ 2) / (1 + (k + 1 : ℝ) ^ 2))
theorem bernoulliAtomWeight_def (a : ℝ) (k : ℕ) : bernoulliAtomWeight a k =
    (-1 : ℝ) ^ k * ((a / (1 - a)) ^ (k + 1) / (k + 1 : ℝ)) *
      (((k + 1 : ℝ) ^ 2) / (1 + (k + 1 : ℝ) ^ 2)) := (rfl)
private lemma summable_abs_bernoulliAtomWeight {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Summable (fun k : ℕ ↦ |bernoulliAtomWeight a k|) := by
  set r : ℝ := a / (1 - a); have hr0 : 0 ≤ r := div_nonneg ha.1.le (by linarith [ha.2])
  have hr1 : r < 1 := (div_lt_one (by linarith [ha.2])).mpr (by linarith [ha.2])
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective)
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  rw [bernoulliAtomWeight, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (by positivity)), abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
    |>.trans (div_le_self (pow_nonneg hr0 _) hk1)

/-- Canonical Zolotarev shift parameter of `bernoulliCdf a` at `τ = 1` for `a ∈ (0, 1/2)`. -/
noncomputable def bernoulliDrift (a : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * ((a / (1 - a)) ^ (k + 1) / (k + 1 : ℝ)) * Real.sin (k + 1 : ℝ)
theorem bernoulliDrift_def (a : ℝ) : bernoulliDrift a =
    ∑' k : ℕ, (-1 : ℝ) ^ k * ((a / (1 - a)) ^ (k + 1) / (k + 1 : ℝ)) * Real.sin (k + 1 : ℝ) := (rfl)

/-- Signed geometric spectral function `G` of `bernoulliCdf a` (`a ∈ (0, 1/2)`). -/
noncomputable def bernoulliSpectralG (a x : ℝ) : ℝ :=
  (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (max (bernoulliAtomWeight a k) 0) •
    Measure.dirac (k + 1 : ℝ)).real (Set.Iic x) -
  (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (max (-bernoulliAtomWeight a k) 0) •
    Measure.dirac (k + 1 : ℝ)).real (Set.Iic x)
theorem bernoulliSpectralG_def (a x : ℝ) : bernoulliSpectralG a x =
    (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (max (bernoulliAtomWeight a k) 0) •
      Measure.dirac (k + 1 : ℝ)).real (Set.Iic x) -
    (Measure.sum fun k : ℕ ↦ ENNReal.ofReal (max (-bernoulliAtomWeight a k) 0) •
      Measure.dirac (k + 1 : ℝ)).real (Set.Iic x) := (rfl)
private noncomputable abbrev bernoulliDiracSum (w : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (w k) • Measure.dirac (k + 1 : ℝ)
private lemma isFiniteMeasure_bernoulliDiracSum {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) : IsFiniteMeasure (bernoulliDiracSum w) := by
  refine ⟨?_⟩; rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]
  exact ENNReal.ofReal_lt_top
private lemma summable_bernoulliParts {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Summable (fun k ↦ max (bernoulliAtomWeight a k) 0) ∧
      Summable (fun k ↦ max (-bernoulliAtomWeight a k) 0) :=
  ⟨Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)) (summable_abs_bernoulliAtomWeight ha),
    Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)) (summable_abs_bernoulliAtomWeight ha)⟩

/-- Explicit QID spectral-pair theorem for `bernoulliCdf a` (`a ∈ (0, 1/2)`) at `τ = 1`. -/
theorem hasQIDSpectralPair_bernoulliCdf {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasQIDSpectralPair 1 (bernoulliCdf a) (bernoulliDrift a) (bernoulliSpectralG a) := by
  have hw_abs := summable_abs_bernoulliAtomWeight ha
  obtain ⟨hwp_sum, hwn_sum⟩ := summable_bernoulliParts ha
  let wp := fun k ↦ max (bernoulliAtomWeight a k) 0
  let wn := fun k ↦ max (-bernoulliAtomWeight a k) 0
  let μp := bernoulliDiracSum wp; let μn := bernoulliDiracSum wn
  let := isFiniteMeasure_bernoulliDiracSum (fun _ ↦ le_max_right _ _) hwp_sum
  let := isFiniteMeasure_bernoulliDiracSum (fun _ ↦ le_max_right _ _) hwn_sum
  refine ⟨zero_lt_one, isCdf_bernoulliCdf ⟨ha.1.le, by linarith [ha.2]⟩,
    (isRightContBVZeroAtBot_measureReal_Iic μp).1.sub
      (isRightContBVZeroAtBot_measureReal_Iic μn).1, fun t ↦ ?_⟩
  set M := 2 * max |t| 1 * |t| + 2 + |t| / 1
  have hint_st : stieltjesIntegral (bernoulliSpectralG a) (zolotarevKernel t 1) =
      ∑' k : ℕ, (bernoulliAtomWeight a k : ℂ) * zolotarevKernel t 1 (k + 1 : ℝ) := by
    rw [show bernoulliSpectralG a = fun x ↦ μp.real (Set.Iic x) - μn.real (Set.Iic x) from rfl,
      stieltjesIntegral_measureReal_Iic_sub μp μn
        (continuous_zolotarevKernel zero_lt_one t).measurable
        (norm_zolotarevKernel_le zero_lt_one t),
      integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
      integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
    have hs_dir (w : ℕ → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw : Summable w) :
        Summable (fun k : ℕ ↦ (ENNReal.ofReal (w k)).toReal • zolotarevKernel t 1 (k + 1 : ℝ)) :=
      Summable.of_norm_bounded (hw.mul_right M) fun k ↦ by
        rw [ENNReal.toReal_ofReal (hw_nn k), norm_smul, Real.norm_of_nonneg (hw_nn k)]
        exact mul_le_mul_of_nonneg_left (norm_zolotarevKernel_le zero_lt_one t _) (hw_nn k)
    rw [← Summable.tsum_sub (hs_dir wp (fun _ ↦ le_max_right _ _) hwp_sum)
      (hs_dir wn (fun _ ↦ le_max_right _ _) hwn_sum)]
    congr 1; funext k; rw [ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, Complex.real_smul]
    have hm : ((wp k : ℝ) : ℂ) - ((wn k : ℝ) : ℂ) = (bernoulliAtomWeight a k : ℂ) := by
      exact_mod_cast max_zero_sub_max_neg (bernoulliAtomWeight a k)
    linear_combination hm * zolotarevKernel t 1 (k + 1 : ℝ)
  set r : ℝ := a / (1 - a); have ha1 : 0 < 1 - a := by linarith [ha.2]
  have hr0 : 0 ≤ r := div_nonneg ha.1.le ha1.le
  have hr1 : r < 1 := (div_lt_one ha1).mpr (by linarith [ha.2])
  have hdr_sum : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * (r ^ (k + 1) / (k + 1 : ℝ)) *
      Real.sin (k + 1 : ℝ)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).comp_injective
      Nat.succ_injective) fun k ↦ by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (by positivity))]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
          (div_le_self (pow_nonneg hr0 _) hk1)
  have hlog_series (w : ℂ) (hw : ‖w‖ < 1) :
      HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * w ^ (k + 1) / (k + 1 : ℂ)) (Complex.log (1 + w)) := by
    have hs := (Complex.hasSum_taylorSeries_neg_log' (z := -w) (by simpa using hw)).neg
    rw [sub_neg_eq_add, neg_neg] at hs
    exact hs.congr_fun fun k ↦ by rw [neg_pow w (k + 1), pow_succ]; ring
  let z : ℂ := (r : ℂ) * Complex.exp (↑t * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I t,
      mul_one]; exact hr1
  have hr_norm : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hterm_eq (k : ℕ) : Complex.I * (t : ℂ) *
        (((-1 : ℝ) ^ k * (r ^ (k + 1) / (k + 1 : ℝ)) * Real.sin (k + 1 : ℝ) : ℝ) : ℂ) +
      (bernoulliAtomWeight a k : ℂ) * zolotarevKernel t 1 (k + 1 : ℝ) =
      (-1 : ℂ) ^ k * z ^ (k + 1) / (k + 1 : ℂ) -
        (-1 : ℂ) ^ k * (r : ℂ) ^ (k + 1) / (k + 1 : ℂ) := by
    have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    have hkc : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast hk_ne
    have h1k : (1 + ((k : ℂ) + 1) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (1 + (k + 1 : ℝ) ^ 2) ≠ 0)
    have hz_pow : z ^ (k + 1) = (r : ℂ) ^ (k + 1) * Complex.exp (↑t * ↑(k + 1 : ℝ) * Complex.I) :=
      by dsimp [z]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    rw [zolotarevKernel_of_ne_zero hk_ne, bernoulliAtomWeight, hz_pow, div_one, one_mul]
    simp only [r, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast]; field_simp [hkc, h1k]; ring
  have hs_left1 : Summable (fun k : ℕ ↦ Complex.I * (t : ℂ) *
      (((-1 : ℝ) ^ k * (r ^ (k + 1) / (k + 1 : ℝ)) * Real.sin (k + 1 : ℝ) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.summable hdr_sum).mul_left (Complex.I * (t : ℂ))
  have hs_left2 : Summable (fun k : ℕ ↦
      (bernoulliAtomWeight a k : ℂ) * zolotarevKernel t 1 (k + 1 : ℝ)) :=
    Summable.of_norm_bounded (hw_abs.mul_right M) fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_zolotarevKernel_le zero_lt_one t _) (abs_nonneg _)
  have hsum_dr_c : Complex.I * (t : ℂ) * (bernoulliDrift a : ℂ) = ∑' k : ℕ, Complex.I * (t : ℂ) *
      (((-1 : ℝ) ^ k * (r ^ (k + 1) / (k + 1 : ℝ)) * Real.sin (k + 1 : ℝ) : ℝ) : ℂ) := by
    rw [bernoulliDrift_def, Complex.ofReal_tsum, ← tsum_mul_left]
  have hexp_val : zolotarevExponent 1 (bernoulliDrift a) (bernoulliSpectralG a) t =
      Complex.log (1 + z) - Complex.log (1 + (r : ℂ)) := by
    rw [zolotarevExponent_def, hsum_dr_c, hint_st, ← hs_left1.tsum_add hs_left2]
    simp_rw [hterm_eq]; exact ((hlog_series z hz_norm).sub (hlog_series (r : ℂ) hr_norm)).tsum_eq
  have h1z_ne : 1 + z ≠ 0 := fun h0 ↦ by
    linarith [show ‖z‖ = 1 by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]]
  have h1r_ne : 1 + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + r : ℝ) ≠ 0)
  rw [hexp_val, Complex.exp_sub, Complex.exp_log h1z_ne, Complex.exp_log h1r_ne,
    charFunCdf_bernoulliCdf]; dsimp [z, r]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [show (1 - (a : ℂ)) ≠ 0 by exact_mod_cast ha1.ne', h1r_ne]; ring

/-- For every `a ∈ (0, 1/2)`, `bernoulliCdf a` is quasi-infinitely divisible. -/
theorem isQuasiInfinitelyDivisibleCdf_bernoulliCdf {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsQuasiInfinitelyDivisibleCdf (bernoulliCdf a) :=
  ⟨bernoulliDrift a, bernoulliSpectralG a, hasQIDSpectralPair_bernoulliCdf ha⟩

/-- The spectral function `bernoulliSpectralG a` (`a ∈ (0, 1/2)`) has nonzero negative variation. -/
theorem hahnJordanNeg_bernoulliSpectralG_ne_zero {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    hahnJordanNeg (bernoulliSpectralG a) ≠ 0 := by
  intro hzero; have hG_bv := (hasQIDSpectralPair_bernoulliCdf ha).bv_spectral
  have hmono_G : Monotone (bernoulliSpectralG a) :=
    (funext fun x ↦ by rw [hG_bv.eq_hahnJordanPos_sub_hahnJordanNeg x, hzero, Pi.zero_apply,
      sub_zero] : bernoulliSpectralG a = hahnJordanPos (bernoulliSpectralG a)) ▸
      monotone_hahnJordanPos _
  obtain ⟨hwp_sum, hwn_sum⟩ := summable_bernoulliParts ha
  let wp := fun k ↦ max (bernoulliAtomWeight a k) 0
  let wn := fun k ↦ max (-bernoulliAtomWeight a k) 0
  let μp := bernoulliDiracSum wp; let μn := bernoulliDiracSum wn
  let := isFiniteMeasure_bernoulliDiracSum (fun _ ↦ le_max_right _ _) hwp_sum
  let := isFiniteMeasure_bernoulliDiracSum (fun _ ↦ le_max_right _ _) hwn_sum
  have hIoc (μ : Measure ℝ) [IsFiniteMeasure μ] :
      μ.real (Set.Iic 2) - μ.real (Set.Iic 1) = μ.real (Set.Ioc 1 2) := by
    have hd : Disjoint (Set.Iic (1 : ℝ)) (Set.Ioc 1 2) :=
      Set.disjoint_left.mpr fun _ (h1 : _ ≤ 1) (h2 : _ ∧ _) ↦ not_lt_of_ge h1 h2.1
    rw [← Iic_union_Ioc_eq_Iic (by norm_num : (1 : ℝ) ≤ 2),
      measureReal_union hd measurableSet_Ioc (measure_ne_top μ _) (measure_ne_top μ _)]; ring
  have hmem_iff (k : ℕ) : (k + 1 : ℝ) ∈ Set.Ioc (1 : ℝ) 2 ↔ k = 1 := by
    rcases k with _ | _ | k <;> [norm_num; norm_num; exact iff_of_false
      (fun ⟨_, h2⟩ ↦ by push_cast at h2; linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega)]
  have hw1_neg : bernoulliAtomWeight a 1 < 0 := by
    have hr_pos : 0 < a / (1 - a) := div_pos ha.1 (by linarith [ha.2])
    simp only [bernoulliAtomWeight, pow_one, neg_mul, one_mul]; nlinarith [sq_pos_of_pos hr_pos]
  have hp0 : μp.real (Set.Ioc 1 2) = 0 := by
    rw [measureReal_def, Measure.sum_apply _ measurableSet_Ioc]
    have hz : (∑' k : ℕ, (ENNReal.ofReal (wp k) • Measure.dirac (k + 1 : ℝ)) (Set.Ioc 1 2)) = 0 :=
      tsum_eq_zero_iff.mpr fun k ↦ by
        rw [smul_apply, Measure.dirac_apply' _ measurableSet_Ioc]
        by_cases hk : k = 1
        · subst hk; simp [wp, max_eq_right hw1_neg.le]
        · simp [Set.indicator_of_notMem (mt (hmem_iff k).mp hk)]
    rw [hz, ENNReal.toReal_zero]
  have hn_pos : 0 < μn.real (Set.Ioc 1 2) := by
    have hge : ENNReal.ofReal (-bernoulliAtomWeight a 1) ≤ μn (Set.Ioc 1 2) := by
      rw [Measure.sum_apply _ measurableSet_Ioc]; refine le_trans ?_ (le_tsum _ (1 : ℕ))
      rw [smul_apply, Measure.dirac_apply' _ measurableSet_Ioc,
        Set.indicator_of_mem (by norm_num : ((1 : ℕ) + 1 : ℝ) ∈ Set.Ioc (1 : ℝ) 2)]
      simp [wn, max_eq_left (neg_pos.mpr hw1_neg).le]
    rw [measureReal_def]
    exact lt_of_lt_of_le (by rw [ENNReal.toReal_ofReal (neg_pos.mpr hw1_neg).le]; linarith)
      (ENNReal.toReal_mono (measure_ne_top μn _) hge)
  have hdiff : bernoulliSpectralG a 2 - bernoulliSpectralG a 1 =
      μp.real (Set.Ioc 1 2) - μn.real (Set.Ioc 1 2) := by
    change (μp.real (Set.Iic 2) - μn.real (Set.Iic 2)) -
      (μp.real (Set.Iic 1) - μn.real (Set.Iic 1)) = _; linarith [hIoc μp, hIoc μn]
  linarith [sub_nonneg.mpr (hmono_G (by norm_num : (1 : ℝ) ≤ 2))]

/-- Non-degenerate Bernoulli distributions (`a ∈ (0, 1)`) are NOT infinitely divisible. -/
theorem not_isInfinitelyDivisibleCdf_bernoulliCdf {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ IsInfinitelyDivisibleCdf (bernoulliCdf a) := by
  rintro ⟨_, hdiv⟩; obtain ⟨F₂, hF₂, hpow⟩ := hdiv 2 (by norm_num)
  let μ : Measure ℝ := (cdfProbabilityMeasure hF₂ : Measure ℝ); let ρ : Measure ℝ := μ ∗ μ
  have hcdf : (cdf ρ : ℝ → ℝ) = bernoulliCdf a := by
    change (fun x ↦ cdf ρ x) = bernoulliCdf a; rw [← convCdf_of_isCdf hF₂ hF₂]
    refine eq_of_charFunCdf_eq (isCdf_convCdf hF₂ hF₂) (isCdf_bernoulliCdf ⟨ha.1.le, ha.2.le⟩)
      fun t ↦ ?_
    rw [charFunCdf_convCdf hF₂ hF₂, ← sq, ← charFunCdf_convPowCdf hF₂ 2 t, hpow]
  have hρ_Iic (x : ℝ) : ρ.real (Set.Iic x) = bernoulliCdf a x := by rw [← cdf_eq_real, hcdf]
  have hρ_zero {s : Set ℝ} (h : ρ.real s = 0) : ρ s = 0 :=
    ((ENNReal.toReal_eq_zero_iff (ρ s)).mp h).resolve_right (measure_ne_top ρ s)
  have hconv_prod {s : Set ℝ} (hs : MeasurableSet s) :
      ρ s = (μ.prod μ) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) := by
    dsimp only [ρ]; rw [Measure.conv, Measure.map_apply measurable_add hs]
  have hsq_zero {t s : Set ℝ} (hs : MeasurableSet s)
      (hsub : t ×ˢ t ⊆ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) (hρs : ρ s = 0) : μ t = 0 :=
    mul_self_eq_zero.mp (le_antisymm
      (by rw [← Measure.prod_prod, ← hρs, hconv_prod hs]; exact measure_mono hsub) bot_le)
  have hIio_eq : Set.Iio (0 : ℝ) = ⋃ q : {q : ℚ // (q : ℝ) < 0}, Set.Iic (q.1 : ℝ) :=
    Set.ext fun x ↦ ⟨fun hx ↦ let ⟨q, hxq, hq0⟩ := exists_rat_btwn hx
      Set.mem_iUnion.mpr ⟨⟨q, hq0⟩, hxq.le⟩,
      fun h ↦ let ⟨q, hxq⟩ := Set.mem_iUnion.mp h; (Set.mem_Iic.mp hxq).trans_lt q.2⟩
  have hρ_lt0 : ρ (Set.Iio 0) = 0 := by
    rw [hIio_eq]; refine measure_iUnion_null fun q ↦ hρ_zero ?_
    rw [hρ_Iic]; simp [bernoulliCdf, stepCdf_of_lt q.2, stepCdf_of_lt (q.2.trans zero_lt_one)]
  have hIoi_real (u : ℝ) : ρ.real (Set.Ioi u) = 1 - ρ.real (Set.Iic u) := by
    have hd : Disjoint (Set.Iic u) (Set.Ioi u) :=
      Set.disjoint_left.mpr fun _ (h1 : _ ≤ u) (h2 : u < _) ↦ not_lt_of_ge h1 h2
    have huniv : ρ.real Set.univ = 1 := by simp [measureReal_def]
    rw [← Iic_union_Ioi (a := u), measureReal_union hd measurableSet_Ioi
      (measure_ne_top ρ _) (measure_ne_top ρ _)] at huniv; linarith
  have hρ_gt1 : ρ (Set.Ioi 1) = 0 := hρ_zero (by rw [hIoi_real 1, hρ_Iic]; simp [bernoulliCdf])
  have hρ_mid : ρ (Set.Ioc 0 (1 / 2)) = 0 := hρ_zero <| by
    have hd : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 (1 / 2)) :=
      Set.disjoint_left.mpr fun _ (h1 : _ ≤ 0) (h2 : _ ∧ _) ↦ not_lt_of_ge h1 h2.1
    have hu := measureReal_union hd measurableSet_Ioc (measure_ne_top ρ _) (measure_ne_top ρ _)
    rw [Iic_union_Ioc_eq_Iic (by norm_num : (0 : ℝ) ≤ 1 / 2), hρ_Iic, hρ_Iic] at hu
    simp only [bernoulliCdf, stepCdf_of_le le_rfl, stepCdf_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      stepCdf_of_lt (by norm_num : (1 / 2 : ℝ) < 1), stepCdf_of_lt zero_lt_one] at hu; linarith
  have hμ_lt0 : μ (Set.Iio 0) = 0 := hsq_zero measurableSet_Iio
    (by rintro ⟨x, y⟩ ⟨hx, hy⟩; simp only [Set.mem_preimage, Set.mem_Iio] at *; linarith) hρ_lt0
  have hμ_gt : μ (Set.Ioi (1 / 2)) = 0 := hsq_zero measurableSet_Ioi
    (by rintro ⟨x, y⟩ ⟨hx, hy⟩; simp only [Set.mem_preimage, Set.mem_Ioi] at *; linarith) hρ_gt1
  have hmul_zero : μ {0} * μ (Set.Ioc 0 (1 / 2)) = 0 := le_antisymm
    (by rw [← Measure.prod_prod, ← hρ_mid, hconv_prod measurableSet_Ioc]
        exact measure_mono (by rintro ⟨x, y⟩ ⟨rfl, hy0, hy1⟩; exact ⟨by linarith, by linarith⟩))
    bot_le
  rcases mul_eq_zero.mp hmul_zero with hμ0 | hμmid
  · have hμ_le0 : μ (Set.Iic 0) = 0 := by rw [← Set.Iio_union_right, measure_union_null hμ_lt0 hμ0]
    have hρ0 : ρ (Set.Iic 0) = 0 := by
      rw [hconv_prod measurableSet_Iic]
      refine measure_mono_null (t := (Set.Iic 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic 0))
        (fun p (hxy : p.1 + p.2 ≤ 0) ↦ (le_or_gt p.1 0).elim (fun hx ↦ Or.inl ⟨hx, trivial⟩)
          fun hx ↦ Or.inr ⟨trivial, Set.mem_Iic.mpr (by linarith)⟩)
        (measure_union_null (by rw [Measure.prod_prod, hμ_le0, zero_mul])
          (by rw [Measure.prod_prod, hμ_le0, mul_zero]))
    have hval := hρ_Iic 0; simp [hρ0, measureReal_def, bernoulliCdf] at hval; linarith [ha.2]
  · have hcompl : μ ({0}ᶜ) = 0 := measure_mono_null
      (t := Set.Iio 0 ∪ Set.Ioc 0 (1 / 2) ∪ Set.Ioi (1 / 2))
      (fun x hx ↦ (lt_trichotomy x 0).elim (Or.inl ∘ Or.inl) fun h ↦ h.elim (False.elim ∘ hx)
        fun hx0 ↦ (le_or_gt x (1 / 2)).elim (fun hle ↦ Or.inl (Or.inr ⟨hx0, hle⟩)) Or.inr)
      (measure_union_null (measure_union_null hμ_lt0 hμmid) hμ_gt)
    have hρ1 : ρ (Set.Ioi 0) = 0 := by
      rw [hconv_prod measurableSet_Ioi]
      refine measure_mono_null (t := ({0}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ {0}ᶜ)) ?_
        (measure_union_null (by rw [Measure.prod_prod, hcompl, zero_mul])
          (by rw [Measure.prod_prod, hcompl, mul_zero]))
      rintro ⟨x, y⟩ (hxy : 0 < x + y)
      exact if hx : x = 0 then Or.inr ⟨trivial, fun (hy : y = 0) ↦ by linarith⟩
        else Or.inl ⟨hx, trivial⟩
    have hval := hIoi_real 0; rw [hρ_Iic] at hval
    simp [hρ1, measureReal_def, bernoulliCdf] at hval; linarith [ha.1]

/-- Strictness of `ID ⊂ QID`: a QID distribution function that is not ID. -/
theorem exists_quasiInfinitelyDivisible_not_infinitelyDivisible :
    ∃ F : ℝ → ℝ, IsQuasiInfinitelyDivisibleCdf F ∧ ¬ IsInfinitelyDivisibleCdf F :=
  ⟨bernoulliCdf (1 / 3), isQuasiInfinitelyDivisibleCdf_bernoulliCdf (by norm_num),
    not_isInfinitelyDivisibleCdf_bernoulliCdf (by norm_num)⟩

end Papers.arxiv_2204_13667
