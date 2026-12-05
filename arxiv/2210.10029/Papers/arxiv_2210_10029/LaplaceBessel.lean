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

public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.Analysis.SpecialFunctions.BesselIntegral
public import PaperLib.Analysis.SpecialFunctions.BesselProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2210_10029.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# Ball Indicator Fourier Transform and Laplace–Bessel Reciprocal Representation

Foundational radial Fourier and Laplace-transform components from Section 4 of
Husain and Littmann, *Concentration inequalities for Paley–Wiener spaces* (`arXiv:2210.10029`):

* `ballKernel d α`: the indicator function `χ_{B(0, α)}` of the open Euclidean ball of radius `α`
  in `EuclideanSpace ℝ (Fin d)`, together with its `L¹` integrability and exact Fourier transform
  `𝓕 (ballKernel d α) 0 = |B(0, α)|` and
  `𝓕 (ballKernel d α) ξ = α^(d/2) J_{d/2}(2π α ‖ξ‖) / ‖ξ‖^(d/2)` for `ξ ≠ 0` (`1 ≤ d`, `0 < α`).
* `exists_laplace_besselJNormalized_inv` and `exists_laplace_rpow_div_besselJ` (Lemma 1):
  for every `p > -1`, there exists a measurable, nonnegative, integrable function `G : ℝ → ℝ`
  supported on `(-∞, 0)` such that
  `2^p Γ(p + 1) / besselJNormalized p (x^2) = ∫_{-∞}^0 exp(-x^2 t) G(t) dt` for `|x| < j_p(1)`,
  and `x^p / J_p(x) = ∫_{-∞}^0 exp(-x^2 t) G(t) dt` for `0 < x < j_p(1)`.

## Main declarations

* `Papers.«arxiv-2210.10029».ballKernel`,
  `Papers.«arxiv-2210.10029».measurable_ballKernel`,
  `Papers.«arxiv-2210.10029».support_ballKernel_subset`,
  `Papers.«arxiv-2210.10029».abs_ballKernel_le_one`,
  `Papers.«arxiv-2210.10029».integrable_ballKernel`,
  `Papers.«arxiv-2210.10029».volume_real_ball_zero`,
  `Papers.«arxiv-2210.10029».fourier_ballKernel_zero`,
  `Papers.«arxiv-2210.10029».fourier_ballKernel_ne_zero`
* `Papers.«arxiv-2210.10029».exists_laplace_besselJNormalized_inv`,
  `Papers.«arxiv-2210.10029».exists_laplace_rpow_div_besselJ`

## Source correspondence (`Reconstruction_theorems_v4.tex`)

* Section 4 (lines 350–357): `ballKernel`, `fourier_ballKernel_zero`, `fourier_ballKernel_ne_zero`.
* Section 4, Lemma 1 (`\label{recip}`, lines 365–389): `exists_laplace_besselJNormalized_inv`,
  `exists_laplace_rpow_div_besselJ`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Convolution ENNReal FourierTransform Real RealInnerProductSpace Topology

namespace Papers.arxiv_2210_10029

/-! ### 1. Euclidean Ball Indicator Kernel and Its Fourier Transform -/

/-- The indicator function `g_α(x) = χ_{B(0, α)}(x)` of the open ball of radius `α` centered at
the origin in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def ballKernel (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α).indicator 1 x

theorem ballKernel_def (d : ℕ) (α : ℝ) :
    ballKernel d α = (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α).indicator 1 := rfl

@[simp]
theorem ballKernel_apply (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballKernel d α x = (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α).indicator 1 x := rfl

theorem ballKernel_nonneg (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ballKernel d α x :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem ballKernel_le_one (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballKernel d α x ≤ 1 := by
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α <;> simp [ballKernel, hx]

theorem abs_ballKernel_le_one (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |ballKernel d α x| ≤ 1 := by
  rw [abs_of_nonneg (ballKernel_nonneg d α x)]
  exact ballKernel_le_one d α x

theorem measurable_ballKernel (d : ℕ) (α : ℝ) : Measurable (ballKernel d α) :=
  measurable_const.indicator measurableSet_ball

theorem support_ballKernel_subset (d : ℕ) (α : ℝ) :
    Function.support (ballKernel d α) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α :=
  support_indicator_subset

theorem integrable_ballKernel (d : ℕ) (α : ℝ) : Integrable (ballKernel d α) volume :=
  (integrableOn_const (hs := isBounded_ball.measure_lt_top.ne) (hC := by simp)).integrable_indicator
    measurableSet_ball

theorem integrable_ballKernel_complex (d : ℕ) (α : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) volume :=
  (integrable_ballKernel d α).ofReal

/-- Volume of the Euclidean ball `B(0, α) ⊆ EuclideanSpace ℝ (Fin d)` for `0 < α`. -/
theorem volume_real_ball_zero (d : ℕ) {α : ℝ} (hα : 0 < α) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α) =
      (√π ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * α ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) α = univ := by
      ext x; simp [Subsingleton.elim x 0, hα]
    have hmp := PiLp.volume_preserving_toLp (Fin 0)
    have hpi : (univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 ↦ (univ : Set ℝ)) := by
      ext u; simp
    have hvol : volume (univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet, preimage_univ, hpi,
        volume_pi_pi]
      simp
    rw [huniv, Measure.real, hvol]
    simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hα.le,
      ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- Value at the origin of the Fourier transform of `ballKernel d α`. -/
theorem fourier_ballKernel_zero (d : ℕ) (α : ℝ) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) 0 =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α) : ℂ) := by
  rw [Real.fourier_eq]
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
      𝐞 (-⟪x, (0 : EuclideanSpace ℝ (Fin d))⟫) • (ballKernel d α x : ℂ)) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α).indicator (fun _ ↦ (1 : ℂ)) := by
    ext x
    rw [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, ballKernel_def]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α <;> simp [hx]
  rw [hfun, integral_indicator measurableSet_ball, setIntegral_const, Complex.real_smul, mul_one]

private lemma fourier_ballKernel_finOne {α : ℝ} (hα : 0 < α)
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ≠ 0) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (ballKernel 1 α x : ℂ)) ξ =
      ((α ^ ((1 : ℝ) / 2) * Real.besselJ ((1 : ℝ) / 2) (2 * π * α * ‖ξ‖) /
        ‖ξ‖ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
  have hξ0 : ξ 0 ≠ 0 := fun h0 ↦ hξ (by ext i; fin_cases i; exact h0)
  have hnorm_ξ : ‖ξ‖ = |ξ 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  have heq_1d : 𝓕 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (ballKernel 1 α x : ℂ)) ξ =
      ∫ t in (-α)..α, Complex.exp (-2 * π * Complex.I * (t : ℂ) * (ξ 0 : ℂ)) := by
    simp only [Real.fourier_eq', smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    have hmp := PiLp.volume_preserving_toLp (Fin 1)
    have h1 : ∫ x : EuclideanSpace ℝ (Fin 1),
          Complex.exp (-2 * π * Complex.I * (⟪x, ξ⟫ : ℂ)) * (ballKernel 1 α x : ℂ) =
        ∫ u : Fin 1 → ℝ,
          Complex.exp (-2 * π * Complex.I * (⟪WithLp.toLp 2 u, ξ⟫ : ℂ)) *
            (ballKernel 1 α (WithLp.toLp 2 u) : ℂ) :=
      (hmp.integral_comp
        ((PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin 1 ↦ ℝ)).symm.toHomeomorph.isOpenEmbedding.measurableEmbedding)
        _).symm
    have hmp2 := (volume_preserving_funUnique (Fin 1) ℝ).symm
    have h2 : ∫ u : Fin 1 → ℝ,
          Complex.exp (-2 * π * Complex.I * (⟪WithLp.toLp 2 u, ξ⟫ : ℂ)) *
            (ballKernel 1 α (WithLp.toLp 2 u) : ℂ) =
        ∫ t : ℝ, Complex.exp (-2 * π * Complex.I * (t : ℂ) * (ξ 0 : ℂ)) *
          ((Ioo (-α) α).indicator (fun _ ↦ (1 : ℂ)) t) := by
      refine (hmp2.integral_comp' _).symm.trans ?_
      congr 1 with t
      have huniq : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t = (fun _ : Fin 1 ↦ t) := by
        ext i; fin_cases i; rfl
      rw [huniq]
      have ht_norm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ = |t| := by
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      have hmem : WithLp.toLp 2 (fun _ : Fin 1 ↦ t) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) α ↔ t ∈ Ioo (-α) α := by
        rw [mem_ball_zero_iff, ht_norm, abs_lt, mem_Ioo]
      have hinner : (⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ t), ξ⟫ : ℂ) = (t : ℂ) * (ξ 0 : ℂ) := by
        simp [PiLp.inner_apply, mul_comm]
      by_cases hm : t ∈ Ioo (-α) α
      · have hm' : WithLp.toLp 2 (fun _ : Fin 1 ↦ t) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) α := hmem.mpr hm
        simp [ballKernel, hm, hm', hinner, mul_assoc]
      · have hm' : WithLp.toLp 2 (fun _ : Fin 1 ↦ t) ∉
            Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) α := fun h ↦ hm (hmem.mp h)
        simp [ballKernel, hm, hm']
    have h1'' : ∫ v : EuclideanSpace ℝ (Fin 1),
          Complex.exp (-2 * π * (⟪v, ξ⟫ : ℂ) * Complex.I) * (ballKernel 1 α v : ℂ) =
        ∫ u : Fin 1 → ℝ,
          Complex.exp (-2 * π * Complex.I * (⟪WithLp.toLp 2 u, ξ⟫ : ℂ)) *
            (ballKernel 1 α (WithLp.toLp 2 u) : ℂ) := by
      calc ∫ v : EuclideanSpace ℝ (Fin 1),
            Complex.exp (-2 * π * (⟪v, ξ⟫ : ℂ) * Complex.I) * (ballKernel 1 α v : ℂ)
          = ∫ v : EuclideanSpace ℝ (Fin 1),
              Complex.exp (-2 * π * Complex.I * (⟪v, ξ⟫ : ℂ)) * (ballKernel 1 α v : ℂ) := by
            congr 1 with v; ring_nf
        _ = _ := h1
    rw [h1'', h2]
    have hfun : (fun t : ℝ ↦ Complex.exp (-2 * π * Complex.I * (t : ℂ) * (ξ 0 : ℂ)) *
          ((Ioo (-α) α).indicator (fun _ ↦ (1 : ℂ)) t)) =
        (Ioo (-α) α).indicator
          (fun t : ℝ ↦ Complex.exp (-2 * π * Complex.I * (t : ℂ) * (ξ 0 : ℂ))) := by
      ext t; by_cases ht : t ∈ Ioo (-α) α <;> simp [ht]
    rw [hfun, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
  let c : ℂ := -2 * π * Complex.I * (ξ 0 : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hξ0)
  have hftc : ∫ t in (-α)..α, Complex.exp (c * (t : ℂ)) =
      (Complex.exp (c * (α : ℂ)) - Complex.exp (c * ((-α : ℝ) : ℂ))) / c := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
      (f' := fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) (c * 1) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
        simpa [mul_one, mul_div_cancel_right₀ _ hc_ne] using (hd.cexp.div_const c))
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ))).intervalIntegrable
        (-α) α)
    rw [h, sub_div]
  have hsin_eq : (Complex.exp (c * (α : ℂ)) - Complex.exp (c * ((-α : ℝ) : ℂ))) / c =
      ((Real.sin (2 * π * α * |ξ 0|) / (π * |ξ 0|) : ℝ) : ℂ) := by
    have h1 : c * (α : ℂ) = (((-(2 * π * α * ξ 0)) : ℝ) : ℂ) * Complex.I := by
      dsimp [c]; push_cast; ring
    have h2 : c * ((-α : ℝ) : ℂ) = ((2 * π * α * ξ 0 : ℝ) : ℂ) * Complex.I := by
      dsimp [c]; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnum : ((Real.cos (2 * π * α * ξ 0) : ℂ) + -(Real.sin (2 * π * α * ξ 0) : ℂ) * Complex.I) -
        ((Real.cos (2 * π * α * ξ 0) : ℂ) + (Real.sin (2 * π * α * ξ 0) : ℂ) * Complex.I) =
        -2 * Complex.I * (Real.sin (2 * π * α * ξ 0) : ℂ) := by ring
    rw [hnum]
    rcases lt_or_gt_of_ne hξ0 with hlt | hgt
    · have habs : |ξ 0| = -ξ 0 := abs_of_neg hlt
      rw [habs, show 2 * π * α * -ξ 0 = -(2 * π * α * ξ 0) by ring, Real.sin_neg]
      dsimp [c]; push_cast; field_simp [Real.pi_ne_zero, hξ0, Complex.I_ne_zero]
    · have habs : |ξ 0| = ξ 0 := abs_of_pos hgt
      rw [habs]
      dsimp [c]; push_cast; field_simp [Real.pi_ne_zero, hξ0, Complex.I_ne_zero]
  have hy : 0 < 2 * π * α * ‖ξ‖ := by positivity
  have hbessel : α ^ ((1 : ℝ) / 2) * Real.besselJ ((1 : ℝ) / 2) (2 * π * α * ‖ξ‖) /
      ‖ξ‖ ^ ((1 : ℝ) / 2) = Real.sin (2 * π * α * |ξ 0|) / (π * |ξ 0|) := by
    rw [Real.besselJ_one_half hy, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hnorm_ξ]
    have hsq : √α * √(2 / (π * (2 * π * α * |ξ 0|))) / √|ξ 0| = 1 / (π * |ξ 0|) := by
      have hden : √|ξ 0| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hξ0)).ne'
      have hsq2 : √|ξ 0| * √|ξ 0| = |ξ 0| := Real.mul_self_sqrt (abs_nonneg _)
      rw [div_eq_iff hden, ← Real.sqrt_mul hα.le,
        show α * (2 / (π * (2 * π * α * |ξ 0|))) = (1 / (π * √|ξ 0|)) ^ 2 by
          rw [sq, div_mul_div_comm, one_mul,
            show π * √|ξ 0| * (π * √|ξ 0|) = π * π * (√|ξ 0| * √|ξ 0|) by ring, hsq2]
          field_simp [Real.pi_ne_zero, hα.ne', abs_ne_zero.mpr hξ0],
        Real.sqrt_sq (by positivity), div_mul_eq_mul_div, one_mul,
        div_eq_div_iff (by positivity) (by positivity), one_mul]
      calc π * |ξ 0| = π * (√|ξ 0| * √|ξ 0|) := by rw [hsq2]
        _ = √|ξ 0| * (π * √|ξ 0|) := by ring
    calc √α * (√(2 / (π * (2 * π * α * |ξ 0|))) * Real.sin (2 * π * α * |ξ 0|)) / √|ξ 0|
        = (√α * √(2 / (π * (2 * π * α * |ξ 0|))) / √|ξ 0|) * Real.sin (2 * π * α * |ξ 0|) := by
          ring
      _ = 1 / (π * |ξ 0|) * Real.sin (2 * π * α * |ξ 0|) := by rw [hsq]
      _ = Real.sin (2 * π * α * |ξ 0|) / (π * |ξ 0|) := by ring
  rw [heq_1d]
  have hfun_c : (fun t : ℝ ↦ Complex.exp (-2 * π * Complex.I * (t : ℂ) * (ξ 0 : ℂ))) =
      fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) := by
    ext t; dsimp [c]; ring_nf
  rw [hfun_c, hftc, hsin_eq, hbessel]

private lemma hasDerivAt_rpow_mul_besselJ {ν c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ (c * t) ^ ν * Real.besselJ ν (c * t))
      (c * (c * r) ^ ν * Real.besselJ (ν - 1) (c * r)) r := by
  have hy : 0 < c * r := mul_pos hc hr
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c r := by
    simpa using (hasDerivAt_id' r).const_mul c
  have hpow : HasDerivAt (fun t : ℝ ↦ (c * t) ^ ν) (ν * (c * r) ^ (ν - 1) * c) r :=
    (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hy.ne')).comp r hlin
  have hbes : HasDerivAt (fun t : ℝ ↦ Real.besselJ ν (c * t))
      ((ν / (c * r) * Real.besselJ ν (c * r) - Real.besselJ (ν + 1) (c * r)) * c) r :=
    (Real.hasDerivAt_besselJ ν hy).comp r hlin
  refine (hpow.mul hbes).congr_deriv ?_
  have hrec := Real.two_mul_self_mul_besselJ ν (c * r)
  have hrpow_split : (c * r) ^ ν = (c * r) ^ (ν - 1) * (c * r) := by
    rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
  rw [hrpow_split]
  have hJ_split : ν / (c * r) * Real.besselJ ν (c * r) - Real.besselJ (ν + 1) (c * r) =
      Real.besselJ (ν - 1) (c * r) - ν / (c * r) * Real.besselJ ν (c * r) := by
    field_simp [hy.ne']
    linarith
  rw [hJ_split]
  field_simp [hy.ne']
  ring

private lemma integral_besselJ_sub_one_mul_rpow {ν c α : ℝ} (hν : 1 / 2 < ν) (hc : 0 < c)
    (hα : 0 < α) :
    ∫ r in (0 : ℝ)..α, Real.besselJ (ν - 1) (c * r) * r ^ ν =
      α ^ ν * Real.besselJ ν (c * α) / c := by
  let F : ℝ → ℝ := fun t ↦ (c * t) ^ ν * Real.besselJ ν (c * t) / (c ^ (ν + 1))
  let g : ℝ → ℝ := fun t ↦ Real.besselJ (ν - 1) (c * t) * t ^ ν
  have hg_cont : ContinuousOn g (Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ Real.besselJ (ν - 1) (c * t)) (Ioi 0) :=
      fun t ht ↦ ((Real.hasDerivAt_besselJ (ν - 1) (mul_pos hc ht)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ ↦ t ^ ν) (Ioi 0) :=
      fun t ht ↦ (Real.continuousAt_rpow_const t ν (Or.inl (mem_Ioi.mp ht).ne')).continuousWithinAt
    exact h1.mul h2
  have hg_bound : ∀ t : ℝ, 0 < t → |g t| ≤
      (c / 2) ^ (ν - 1) / Real.Gamma ν * t ^ (2 * ν - 1) := fun t ht ↦ by
    have hct : 0 < c * t := mul_pos hc ht
    have hJ := Real.abs_besselJ_le_div_Gamma (ν := ν - 1) (by linarith) hct
    rw [sub_add_cancel] at hJ
    dsimp [g]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    have hpow1 : (c * t / 2) ^ (ν - 1) = (c / 2) ^ (ν - 1) * t ^ (ν - 1) := by
      rw [show c * t / 2 = (c / 2) * t by ring, Real.mul_rpow (by positivity) ht.le]
    have hpow2 : t ^ (ν - 1) * t ^ ν = t ^ (2 * ν - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc |Real.besselJ (ν - 1) (c * t)| * t ^ ν
        ≤ ((c * t / 2) ^ (ν - 1) / Real.Gamma ν) * t ^ ν := by gcongr
      _ = (c / 2) ^ (ν - 1) / Real.Gamma ν * (t ^ (ν - 1) * t ^ ν) := by rw [hpow1]; ring
      _ = (c / 2) ^ (ν - 1) / Real.Gamma ν * t ^ (2 * ν - 1) := by rw [hpow2]
  have hint_g : IntervalIntegrable g volume 0 α := by
    have hdom : IntervalIntegrable
        (fun t : ℝ ↦ (c / 2) ^ (ν - 1) / Real.Gamma ν * t ^ (2 * ν - 1)) volume 0 α :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hα.le] at hdom ⊢
    refine hdom.mono' ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact hg_bound t ht.1
  have hftc : ∀ ε : ℝ, 0 < ε → ε < α → ∫ t in ε..α, g t = F α - F ε := fun ε hε0 hεα ↦ by
    have hε_mem : ε ∈ uIcc 0 α := Set.mem_uIcc.mpr (Or.inl ⟨hε0.le, hεα.le⟩)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
      (hint_g.mono_set (uIcc_subset_uIcc hε_mem right_mem_uIcc))
    have ht0 : 0 < t := hε0.trans_le (uIcc_of_le hεα.le ▸ ht).1
    refine ((hasDerivAt_rpow_mul_besselJ hc ht0).div_const (c ^ (ν + 1))).congr_deriv ?_
    dsimp [g]
    rw [Real.mul_rpow hc.le ht0.le, Real.rpow_add_one hc.ne']
    field_simp [hc.ne', (Real.rpow_pos_of_pos hc ν).ne']
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ t in ε..α, g t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..α, g t)) := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ t in ε..α, g t) (uIcc 0 α) :=
      (intervalIntegral.continuousOn_primitive_interval' hint_g right_mem_uIcc).neg.congr
        fun ε _ ↦ intervalIntegral.integral_symm α ε
    refine (hcont 0 left_mem_uIcc).tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT hα] with x hx
    exact Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2.le⟩)
  have hlim_F : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun t : ℝ ↦
        (c ^ ν * ((c / 2) ^ ν / Real.Gamma (ν + 1)) / c ^ (ν + 1)) * t ^ (2 * ν))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hct : 0 < c * t := mul_pos hc ht
      have hJ := Real.abs_besselJ_le_div_Gamma (ν := ν) (by linarith) hct
      rw [Real.norm_eq_abs]
      dsimp [F]
      have hpow1 : (c * t / 2) ^ ν = (c / 2) ^ ν * t ^ ν := by
        rw [show c * t / 2 = (c / 2) * t by ring, Real.mul_rpow (by positivity) ht.le]
      have hpow2 : (c * t) ^ ν = c ^ ν * t ^ ν := Real.mul_rpow hc.le ht.le
      have hpow3 : t ^ ν * t ^ ν = t ^ (2 * ν) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      calc |(c * t) ^ ν * Real.besselJ ν (c * t) / c ^ (ν + 1)|
          = (c * t) ^ ν * |Real.besselJ ν (c * t)| / c ^ (ν + 1) := by
            rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hct _),
              abs_of_pos (Real.rpow_pos_of_pos hc _)]
        _ ≤ (c * t) ^ ν * ((c * t / 2) ^ ν / Real.Gamma (ν + 1)) / c ^ (ν + 1) := by gcongr
        _ = (c ^ ν * ((c / 2) ^ ν / Real.Gamma (ν + 1)) / c ^ (ν + 1)) * (t ^ ν * t ^ ν) := by
            rw [hpow1, hpow2]; ring
        _ = (c ^ ν * ((c / 2) ^ ν / Real.Gamma (ν + 1)) / c ^ (ν + 1)) * t ^ (2 * ν) := by
            rw [hpow3]
    · have hp : Tendsto (fun t : ℝ ↦ t ^ (2 * ν)) (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.continuousAt_rpow_const 0 (2 * ν) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at h
        exact h.mono_left nhdsWithin_le_nhds
      simpa using hp.const_mul _
  have hint_eq : ∫ t in (0 : ℝ)..α, g t = F α - 0 := tendsto_nhds_unique
    (hlim_int.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hα] with ε hε using hftc ε hε.1 hε.2))
    (tendsto_const_nhds.sub hlim_F)
  rw [hint_eq, sub_zero]
  dsimp [F]
  rw [Real.mul_rpow hc.le hα.le, Real.rpow_add_one hc.ne']
  field_simp [hc.ne', (Real.rpow_pos_of_pos hc ν).ne']

/-- Fourier transform of the Euclidean ball indicator `ballKernel d α` at nonzero frequencies
`ξ ≠ 0` (`1 ≤ d`, `0 < α`):
`𝓕 (ballKernel d α) ξ = α^(d/2) * J_{d/2}(2π α ‖ξ‖) / ‖ξ‖^(d/2)`. -/
theorem fourier_ballKernel_ne_zero {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) ξ =
      ((α ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * π * α * ‖ξ‖) /
        ‖ξ‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
  by_cases hd1 : d = 1
  · subst hd1
    simpa only [Nat.cast_one] using fourier_ballKernel_finOne hα hξ
  · have hd2 : 2 ≤ d := by omega
    let g : ℝ → ℂ := fun r ↦ if r < α then 1 else 0
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ (ballKernel d α x : ℂ)) = fun x ↦ g ‖x‖ := by
      ext x
      by_cases hx : ‖x‖ < α
      · have hb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α := by simpa using hx
        simp [ballKernel, g, hb, hx]
      · have hb : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) α := by simpa using hx
        simp [ballKernel, g, hb, hx]
    have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) volume := by
      rw [← hfun]
      exact integrable_ballKernel_complex d α
    rw [hfun, MeasureTheory.fourier_radial hd2 hg_int hξ]
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hc : 0 < 2 * π * ‖ξ‖ := by positivity
    have hν : 1 / 2 < (d : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hint_eq : (∫ r in Ioi (0 : ℝ),
        g r * (Real.besselJ (((d : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
          ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
        ((∫ r in (0 : ℝ)..α,
          Real.besselJ (((d : ℝ) / 2) - 1) ((2 * π * ‖ξ‖) * r) * r ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
      have hsub : (∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ (((d : ℝ) - 2) / 2) (2 * π * r * ‖ξ‖) : ℂ) *
            ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
          ∫ r in Ioi (0 : ℝ),
            (Ioc 0 α).indicator
              (fun r : ℝ ↦ ((Real.besselJ (((d : ℝ) / 2) - 1) ((2 * π * ‖ξ‖) * r) *
                r ^ ((d : ℝ) / 2) : ℝ) : ℂ)) r := by
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        have hae_ne : ∀ᵐ r ∂volume, r ≠ α := ae_iff.mpr (by simp [measure_singleton])
        filter_upwards [hae_ne] with r hne (hr : 0 < r)
        have hord : ((d : ℝ) - 2) / 2 = (d : ℝ) / 2 - 1 := by ring
        have harg : 2 * π * r * ‖ξ‖ = (2 * π * ‖ξ‖) * r := by ring
        by_cases hlt : r < α
        · have hmem : r ∈ Ioc 0 α := ⟨hr, hlt.le⟩
          simp [g, hlt, hmem, hord, harg]
        · have hgt : α < r := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
          have hnmem : r ∉ Ioc 0 α := fun h ↦ hgt.not_ge h.2
          simp [g, hlt, hnmem]
      rw [hsub, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Ioc_inter_Ioi, max_self, ← intervalIntegral.integral_of_le hα.le,
        intervalIntegral.integral_ofReal]
    rw [hint_eq, integral_besselJ_sub_one_mul_rpow hν hc hα, ← Complex.ofReal_mul]
    congr 1
    have hord_pow : -(((d : ℝ) - 2) / 2) = 1 - (d : ℝ) / 2 := by ring
    have harg_a : (2 * π * ‖ξ‖) * α = 2 * π * α * ‖ξ‖ := by ring
    have hξ_split : ‖ξ‖ ^ (1 - (d : ℝ) / 2) = ‖ξ‖ * (‖ξ‖ ^ ((d : ℝ) / 2))⁻¹ := by
      rw [Real.rpow_sub hξ_pos, Real.rpow_one, div_eq_mul_inv]
    rw [hord_pow, harg_a, hξ_split]
    field_simp [Real.pi_ne_zero, hξ_pos.ne', (Real.rpow_pos_of_pos hξ_pos _).ne']

/-! ### 2. Laplace–Bessel Reciprocal Representation (Lemma 1) -/

private def expDensity (a s : ℝ) : ℝ :=
  (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ a * Real.exp (-a * t)) s

private lemma measurable_expDensity (a : ℝ) : Measurable (expDensity a) :=
  (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).indicator
    measurableSet_Ici

private lemma expDensity_nonneg {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : 0 ≤ expDensity a s :=
  indicator_nonneg (fun _ _ ↦ mul_nonneg ha (Real.exp_pos _).le) s

private lemma expDensity_eq_zero_of_neg (a : ℝ) {s : ℝ} (hs : s < 0) : expDensity a s = 0 :=
  indicator_of_notMem (notMem_Ici.mpr hs) _

private lemma integrable_expDensity {a : ℝ} (ha : 0 < a) : Integrable (expDensity a) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ a * Real.exp (-a * t)) (Ici 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul a
  exact h1.integrable_indicator measurableSet_Ici

private lemma exp_mul_expDensity_eq (a y : ℝ) :
    (fun s : ℝ ↦ Real.exp (y * s) * expDensity a s) =
      (Ici (0 : ℝ)).indicator (fun s : ℝ ↦ a * Real.exp (-(a - y) * s)) := by
  ext s
  by_cases hs : s ∈ Ici (0 : ℝ)
  · simp only [expDensity, indicator_of_mem hs]
    rw [← mul_assoc, mul_comm (Real.exp (y * s)) a, mul_assoc, ← Real.exp_add]
    congr 2; ring
  · simp [expDensity, hs]

private lemma integrable_exp_mul_expDensity {a y : ℝ} (hy : y < a) :
    Integrable (fun s : ℝ ↦ Real.exp (y * s) * expDensity a s) volume := by
  rw [exp_mul_expDensity_eq]
  have hOn : IntegrableOn (fun s : ℝ ↦ a * Real.exp (-(a - y) * s)) (Ici 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hy)) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul a
  exact hOn.integrable_indicator measurableSet_Ici

private lemma integral_exp_mul_expDensity {a y : ℝ} (ha : 0 < a) (hy : y < a) :
    ∫ s : ℝ, Real.exp (y * s) * expDensity a s = (1 - y / a)⁻¹ := by
  have hneg : -(a - y) < 0 := neg_lt_zero.mpr (sub_pos.mpr hy)
  rw [exp_mul_expDensity_eq, integral_indicator measurableSet_Ici,
    ← setIntegral_congr_set Ioi_ae_eq_Ici, integral_const_mul, integral_exp_mul_Ioi hneg 0]
  simp only [mul_zero, Real.exp_zero, neg_div, one_div]
  have h1 : a * -(-(a - y))⁻¹ = a / (a - y) := by
    rw [neg_inv, neg_neg, ← div_eq_mul_inv]
  have h2 : (1 - y / a)⁻¹ = a / (a - y) := by
    rw [one_sub_div ha.ne', inv_div]
  rw [h1, h2]

private lemma fourier_expDensity {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun s : ℝ ↦ (expDensity a s : ℂ)) ξ =
      (1 + 2 * π * Complex.I * (ξ : ℂ) / (a : ℂ))⁻¹ := by
  let z : ℂ := -((a : ℂ) + 2 * π * Complex.I * (ξ : ℂ))
  have hz_re : z.re < 0 := by simp [z, ha]
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hz_re
    exact lt_irrefl 0 hz_re
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hfun : (fun s : ℝ ↦ 𝐞 (-⟪s, ξ⟫) • (expDensity a s : ℂ)) =
      (Ici (0 : ℝ)).indicator (fun s : ℝ ↦ (a : ℂ) * Complex.exp (z * (s : ℂ))) := by
    ext s
    by_cases hs : s ∈ Ici (0 : ℝ)
    · simp only [expDensity, indicator_of_mem hs, Circle.smul_def, smul_eq_mul,
        Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_exp, RCLike.inner_apply,
        conj_trivial]
      rw [← mul_assoc, mul_comm _ (a : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2; dsimp [z]; push_cast; ring
    · simp [expDensity, hs]
  rw [Real.fourier_eq, hfun, integral_indicator measurableSet_Ici,
    ← setIntegral_congr_set Ioi_ae_eq_Ici, integral_const_mul,
    integral_exp_mul_complex_Ioi hz_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  dsimp [z]
  field_simp [ha_ne, hz_ne]

private def besselZeroSq (p : ℝ) (k : ℕ) : ℝ :=
  (Real.besselJOrderZero p (k + 1)) ^ 2

private lemma besselZeroSq_pos {p : ℝ} (hp : -1 < p) (k : ℕ) : 0 < besselZeroSq p k :=
  sq_pos_of_pos (Real.besselJOrderZero_pos hp (Nat.succ_pos k))

private lemma besselZeroSq_zero_le {p : ℝ} (hp : -1 < p) (k : ℕ) :
    besselZeroSq p 0 ≤ besselZeroSq p k :=
  pow_le_pow_left₀ (Real.besselJOrderZero_pos hp le_rfl).le
    ((Real.strictMono_besselJOrderZero hp).monotone (Nat.succ_pos k)) 2

private def convExpDensity (p : ℝ) : ℕ → ℝ → ℝ
  | 0 => expDensity (besselZeroSq p 0)
  | N + 1 => convExpDensity p N ⋆[mul ℝ ℝ] expDensity (besselZeroSq p (N + 1))

private lemma convExpDensity_nonneg {p : ℝ} (hp : -1 < p) (N : ℕ) (s : ℝ) :
    0 ≤ convExpDensity p N s := by
  induction N generalizing s with
  | zero => exact expDensity_nonneg (besselZeroSq_pos hp 0).le s
  | succ N ih =>
    simp only [convExpDensity]
    exact integral_nonneg fun u ↦
      mul_nonneg (ih u) (expDensity_nonneg (besselZeroSq_pos hp (N + 1)).le (s - u))

private lemma convExpDensity_eq_zero_of_neg (p : ℝ) (N : ℕ) {s : ℝ} (hs : s < 0) :
    convExpDensity p N s = 0 := by
  induction N generalizing s with
  | zero => exact expDensity_eq_zero_of_neg _ hs
  | succ N ih =>
    simp only [convExpDensity]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [mul_apply', Pi.zero_apply]
    rcases lt_or_ge u 0 with hu | hu
    · rw [ih hu, zero_mul]
    · rw [expDensity_eq_zero_of_neg _ (by linarith), mul_zero]

private lemma measurable_convExpDensity (p : ℝ) (N : ℕ) :
    Measurable (convExpDensity p N) := by
  induction N with
  | zero => exact measurable_expDensity _
  | succ N ih =>
    simp only [convExpDensity]
    have hm : Measurable (fun q : ℝ × ℝ ↦
        (mul ℝ ℝ) (convExpDensity p N q.2) (expDensity (besselZeroSq p (N + 1)) (q.1 - q.2))) := by
      simp only [mul_apply']
      exact (ih.comp measurable_snd).mul
        ((measurable_expDensity _).comp (measurable_fst.sub measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable

private lemma integrable_convExpDensity {p : ℝ} (hp : -1 < p) (N : ℕ) :
    Integrable (convExpDensity p N) volume := by
  induction N with
  | zero => exact integrable_expDensity (besselZeroSq_pos hp 0)
  | succ N ih =>
    exact ih.integrable_convolution (mul ℝ ℝ) (integrable_expDensity (besselZeroSq_pos hp (N + 1)))

private lemma integrable_convExpDensity_slice {p : ℝ} (hp : -1 < p) (N : ℕ) (s : ℝ) :
    Integrable (fun t : ℝ ↦
      convExpDensity p N t * expDensity (besselZeroSq p (N + 1)) (s - t)) volume := by
  let a := besselZeroSq p (N + 1)
  have ha : 0 < a := besselZeroSq_pos hp (N + 1)
  refine ((integrable_convExpDensity hp N).const_mul a).mono' ?_ ?_
  · exact ((measurable_convExpDensity p N).mul
      ((measurable_expDensity a).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards with t
    have hnn : 0 ≤ convExpDensity p N t * expDensity a (s - t) :=
      mul_nonneg (convExpDensity_nonneg hp N t) (expDensity_nonneg ha.le _)
    have hle : expDensity a (s - t) ≤ a := by
      by_cases hs : s - t ∈ Ici (0 : ℝ)
      · simp only [expDensity, indicator_of_mem hs]
        exact mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hs]))
      · simp [expDensity, hs, ha.le]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (convExpDensity_nonneg hp N t)

private lemma fourier_convExpDensity {p : ℝ} (hp : -1 < p) (N : ℕ) (ξ : ℝ) :
    𝓕 (fun s : ℝ ↦ (convExpDensity p N s : ℂ)) ξ =
      (∏ k ∈ Finset.range (N + 1),
        (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)))⁻¹ := by
  induction N with
  | zero =>
    rw [Finset.range_one, Finset.prod_singleton]
    exact fourier_expDensity (besselZeroSq_pos hp 0) ξ
  | succ N ih =>
    have hfun : (fun s : ℝ ↦ (convExpDensity p (N + 1) s : ℂ)) =
        (fun s : ℝ ↦ (convExpDensity p N s : ℂ)) ⋆[mul ℂ ℂ]
          (fun s : ℝ ↦ (expDensity (besselZeroSq p (N + 1)) s : ℂ)) := by
      ext s
      have hcomp := Complex.ofRealCLM.integral_comp_comm (integrable_convExpDensity_slice hp N s)
      simp only [Complex.ofRealCLM_apply] at hcomp
      simp only [convExpDensity, convolution_def, mul_apply', ← Complex.ofReal_mul]
      rw [← hcomp]
    have hconv_f := Real.fourier_mul_convolution_eq (R := ℂ)
      (Integrable.ofReal (integrable_convExpDensity hp N) :
        Integrable (fun s : ℝ ↦ (convExpDensity p N s : ℂ)) volume)
      (Integrable.ofReal (integrable_expDensity (besselZeroSq_pos hp (N + 1))) :
        Integrable (fun s : ℝ ↦ (expDensity (besselZeroSq p (N + 1)) s : ℂ)) volume) (ξ := ξ)
    rw [hfun]
    refine hconv_f.trans ?_
    change 𝓕 (fun s : ℝ ↦ (convExpDensity p N s : ℂ)) ξ *
      𝓕 (fun s : ℝ ↦ (expDensity (besselZeroSq p (N + 1)) s : ℂ)) ξ = _
    rw [ih, fourier_expDensity (besselZeroSq_pos hp (N + 1)) ξ,
      show N + 1 + 1 = (N + 1) + 1 from rfl,
      Finset.prod_range_succ
        (fun k ↦ 1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)) (N + 1),
      mul_inv_rev, mul_comm]

private lemma norm_fourier_convExpDensity_le {p : ℝ} (hp : -1 < p) {N : ℕ} (hN : 1 ≤ N)
    (ξ : ℝ) :
    ‖𝓕 (fun s : ℝ ↦ (convExpDensity p N s : ℂ)) ξ‖ ≤
      (1 + (2 * π / besselZeroSq p 1) ^ 2 * ξ ^ 2)⁻¹ := by
  have hfac_ge : ∀ k : ℕ, 1 ≤ ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)‖ := by
    intro k
    have hsq : 1 ≤ ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)).re = 1 := by
        simp [Complex.div_ofReal_re]
      have him : (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)).im =
          2 * π * ξ / besselZeroSq p k := by
        simp [Complex.div_ofReal_im]
      rw [hre, him]
      nlinarith [sq_nonneg (2 * π * ξ / besselZeroSq p k)]
    nlinarith [norm_nonneg (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ))]
  have hprod_ge :
      ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 0 : ℂ)‖ *
        ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖ ≤
      ∏ k ∈ Finset.range (N + 1),
        ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)‖ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction m with
    | zero =>
      simp [Finset.prod_range_succ]
    | succ m ihm =>
      rw [show 1 + (m + 1) + 1 = (1 + m + 1) + 1 from by omega, Finset.prod_range_succ]
      calc ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 0 : ℂ)‖ *
              ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖
          = (‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 0 : ℂ)‖ *
              ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖) * 1 := (mul_one _).symm
        _ ≤ (∏ k ∈ Finset.range (1 + m + 1),
              ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)‖) *
            ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p (1 + m + 1) : ℂ)‖ :=
            mul_le_mul (ihm (by omega)) (hfac_ge (1 + m + 1)) zero_le_one
              (Finset.prod_nonneg fun k _ ↦ norm_nonneg _)
  have ha01 : besselZeroSq p 0 ≤ besselZeroSq p 1 := besselZeroSq_zero_le hp 1
  have ha0 : 0 < besselZeroSq p 0 := besselZeroSq_pos hp 0
  have ha1 : 0 < besselZeroSq p 1 := besselZeroSq_pos hp 1
  have h1_le_0 : ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖ ≤
      ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 0 : ℂ)‖ := by
    have hsq : ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖ ^ 2 ≤
        ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 0 : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      have hre1 : (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)).re = 1 := by
        simp [Complex.div_ofReal_re]
      have him1 : (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)).im =
          2 * π * ξ / besselZeroSq p 1 := by
        simp [Complex.div_ofReal_im]
      have hre0 : (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 0 : ℂ)).re = 1 := by
        simp [Complex.div_ofReal_re]
      have him0 : (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 0 : ℂ)).im =
          2 * π * ξ / besselZeroSq p 0 := by
        simp [Complex.div_ofReal_im]
      rw [hre1, him1, hre0, him0]
      have hdiv : |2 * π * ξ / besselZeroSq p 1| ≤ |2 * π * ξ / besselZeroSq p 0| := by
        rw [abs_div, abs_div, abs_of_pos ha1, abs_of_pos ha0]
        exact div_le_div_of_nonneg_left (abs_nonneg _) ha0 ha01
      have hsq_div : (2 * π * ξ / besselZeroSq p 1) ^ 2 ≤ (2 * π * ξ / besselZeroSq p 0) ^ 2 := by
        rw [← sq_abs (2 * π * ξ / besselZeroSq p 1), ← sq_abs (2 * π * ξ / besselZeroSq p 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsq1 : 1 + (2 * π / besselZeroSq p 1) ^ 2 * ξ ^ 2 =
      ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre1 : (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)).re = 1 := by
      simp [Complex.div_ofReal_re]
    have him1 : (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)).im =
        2 * π * ξ / besselZeroSq p 1 := by
      simp [Complex.div_ofReal_im]
    rw [hre1, him1]
    ring
  rw [fourier_convExpDensity hp N ξ, norm_inv, norm_prod, hsq1]
  refine inv_anti₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hfac_ge 1))) ?_
  calc ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖ ^ 2
      = ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖ *
          ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖ := sq _
    _ ≤ ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 0 : ℂ)‖ *
          ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p 1 : ℂ)‖ := by gcongr
    _ ≤ ∏ k ∈ Finset.range (N + 1),
          ‖1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)‖ := hprod_ge

private lemma integrable_fourierMaj {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : ℝ ↦ (1 + c ^ 2 * ξ ^ 2)⁻¹) volume := by
  refine (integrable_inv_one_add_mul_sq hc.ne').congr (Eventually.of_forall fun ξ ↦ ?_)
  ring_nf

private lemma continuous_and_bdd_convExpDensity {p : ℝ} (hp : -1 < p) :
    ∀ {N : ℕ}, 1 ≤ N →
      Continuous (convExpDensity p N) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |convExpDensity p N s| ≤ M
  | 0, h0 => absurd h0 (by omega)
  | 1, _ => by
    let a₀ := besselZeroSq p 0
    let a₁ := besselZeroSq p 1
    have ha₀ : 0 < a₀ := besselZeroSq_pos hp 0
    have ha₁ : 0 < a₁ := besselZeroSq_pos hp 1
    have ha01 : a₀ ≤ a₁ := besselZeroSq_zero_le hp 1
    have hformula : ∀ s : ℝ, convExpDensity p 1 s =
        if s ≤ 0 then 0 else a₀ * a₁ * Real.exp (-a₀ * s) *
          ∫ u in (0 : ℝ)..s, Real.exp ((a₀ - a₁) * u) := by
      intro s
      rcases le_or_gt s 0 with hs | hs
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        rcases eq_or_lt_of_le hs with rfl | hlt
        · rw [convExpDensity, convolution_def]
          simp only [mul_apply']
          refine integral_eq_zero_of_ae ?_
          have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := ae_iff.mpr (by simp)
          filter_upwards [hae] with u hu
          rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
          · dsimp [convExpDensity]
            rw [expDensity_eq_zero_of_neg _ hu_neg, zero_mul]
          · rw [expDensity_eq_zero_of_neg (besselZeroSq p 1) (by linarith), mul_zero]; rfl
        · exact convExpDensity_eq_zero_of_neg p 1 hlt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs), convExpDensity, convolution_def]
        simp only [mul_apply']
        rw [← integral_sub_left_eq_self
          (fun u : ℝ ↦ convExpDensity p 0 u * expDensity (besselZeroSq p (0 + 1)) (s - u))
          volume s]
        simp only [sub_sub_cancel]
        have hae : (fun u : ℝ ↦ convExpDensity p 0 (s - u) *
              expDensity (besselZeroSq p (0 + 1)) u) =ᵐ[volume]
            (Ioc 0 s).indicator
              (fun u : ℝ ↦ a₀ * a₁ * Real.exp (-a₀ * s) * Real.exp ((a₀ - a₁) * u)) := by
          have hae0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := ae_iff.mpr (by simp)
          filter_upwards [hae0] with u hu0
          by_cases hu : u ∈ Ioc 0 s
          · have hsu : s - u ∈ Ici (0 : ℝ) := sub_nonneg.mpr hu.2
            have hu1 : u ∈ Ici (0 : ℝ) := hu.1.le
            simp only [convExpDensity, expDensity, a₀, a₁, indicator_of_mem hsu,
              indicator_of_mem hu1, indicator_of_mem hu]
            have hexp : Real.exp (-besselZeroSq p 0 * (s - u)) *
                  Real.exp (-besselZeroSq p 1 * u) =
                Real.exp (-besselZeroSq p 0 * s) *
                  Real.exp ((besselZeroSq p 0 - besselZeroSq p 1) * u) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc besselZeroSq p 0 * Real.exp (-besselZeroSq p 0 * (s - u)) *
                  (besselZeroSq p 1 * Real.exp (-besselZeroSq p 1 * u))
                = besselZeroSq p 0 * besselZeroSq p 1 *
                    (Real.exp (-besselZeroSq p 0 * (s - u)) *
                      Real.exp (-besselZeroSq p 1 * u)) := by ring
              _ = besselZeroSq p 0 * besselZeroSq p 1 * Real.exp (-besselZeroSq p 0 * s) *
                    Real.exp ((besselZeroSq p 0 - besselZeroSq p 1) * u) := by rw [hexp]; ring
          · have hnot : u ∉ Ioc 0 s := hu
            simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
            simp only [indicator_of_notMem hnot]
            rcases hu with hu_le | hus
            · rw [expDensity_eq_zero_of_neg _ (lt_of_le_of_ne hu_le hu0), mul_zero]
            · dsimp [convExpDensity]
              rw [expDensity_eq_zero_of_neg _ (sub_neg.mpr hus), zero_mul]
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul]
    have hcont : Continuous (convExpDensity p 1) := by
      have heq : convExpDensity p 1 = fun s : ℝ ↦
          if s ≤ 0 then 0 else a₀ * a₁ * Real.exp (-a₀ * s) *
            ∫ u in (0 : ℝ)..s, Real.exp ((a₀ - a₁) * u) := funext hformula
      rw [heq]
      have hprim : Continuous (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, Real.exp ((a₀ - a₁) * u)) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (by fun_prop : Continuous fun u : ℝ ↦
            Real.exp ((a₀ - a₁) * u)).intervalIntegrable a b) 0
      refine Continuous.if_le continuous_const
        ((by fun_prop : Continuous fun s : ℝ ↦ a₀ * a₁ * Real.exp (-a₀ * s)).mul hprim)
        (continuous_id : Continuous fun s : ℝ ↦ s)
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
        (fun s hs0 ↦ by simp [hs0])
    refine ⟨hcont, a₁, ha₁.le, fun s ↦ ?_⟩
    rw [abs_of_nonneg (convExpDensity_nonneg hp 1 s), hformula s]
    split_ifs with hs
    · exact ha₁.le
    · push Not at hs
      have hint_le : ∫ u in (0 : ℝ)..s, Real.exp ((a₀ - a₁) * u) ≤ s := by
        calc ∫ u in (0 : ℝ)..s, Real.exp ((a₀ - a₁) * u)
            ≤ ∫ _u in (0 : ℝ)..s, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on hs.le
                ((by fun_prop : Continuous fun u : ℝ ↦
                  Real.exp ((a₀ - a₁) * u)).intervalIntegrable 0 s)
                (continuous_const.intervalIntegrable 0 s) fun u hu ↦ ?_
              rw [Real.exp_le_one_iff]
              nlinarith [hu.1]
          _ = s := by simp
      have hexp_le : a₀ * s * Real.exp (-a₀ * s) ≤ 1 := by
        have h1 : a₀ * s + 1 ≤ Real.exp (a₀ * s) := by
          linarith [Real.add_one_le_exp (a₀ * s)]
        have h2 : a₀ * s ≤ Real.exp (a₀ * s) := by linarith
        rw [show -a₀ * s = -(a₀ * s) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_one (Real.exp_pos _)]
        exact h2
      calc a₀ * a₁ * Real.exp (-a₀ * s) * ∫ u in (0 : ℝ)..s, Real.exp ((a₀ - a₁) * u)
          ≤ a₀ * a₁ * Real.exp (-a₀ * s) * s := by gcongr
        _ = a₁ * (a₀ * s * Real.exp (-a₀ * s)) := by ring
        _ ≤ a₁ * 1 := by gcongr
        _ = a₁ := mul_one _
  | N + 2, _ => by
    obtain ⟨hcont_N, M, hM_nn, hM_bdd⟩ :=
      continuous_and_bdd_convExpDensity hp (by omega : 1 ≤ N + 1)
    let a := besselZeroSq p (N + 2)
    have ha : 0 < a := besselZeroSq_pos hp (N + 2)
    have hcont : Continuous (convExpDensity p (N + 2)) := by
      have heq : convExpDensity p (N + 2) =
          fun s : ℝ ↦ ∫ u : ℝ, convExpDensity p (N + 1) (s - u) * expDensity a u := by
        ext s
        dsimp [a]
        rw [show N + 2 = (N + 1) + 1 from rfl, convExpDensity, convolution_def]
        simp only [mul_apply']
        rw [← integral_sub_left_eq_self
          (fun u : ℝ ↦ convExpDensity p (N + 1) u * expDensity (besselZeroSq p (N + 1 + 1)) (s - u))
          volume s]
        simp only [sub_sub_cancel]
      rw [heq]
      refine continuous_of_dominated (bound := fun u : ℝ ↦ M * expDensity a u)
        (fun s ↦ ?_) (fun s ↦ ?_) ((integrable_expDensity ha).const_mul M)
        (Eventually.of_forall fun u ↦ ?_)
      · exact ((hcont_N.comp (continuous_const.sub continuous_id)).measurable.mul
          (measurable_expDensity a)).aestronglyMeasurable
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expDensity_nonneg ha.le u)]
        exact mul_le_mul_of_nonneg_right (hM_bdd (s - u)) (expDensity_nonneg ha.le u)
      · exact (hcont_N.comp (continuous_id.sub continuous_const)).mul continuous_const
    refine ⟨hcont, M, hM_nn, fun s ↦ ?_⟩
    rw [abs_of_nonneg (convExpDensity_nonneg hp (N + 2) s),
      show N + 2 = (N + 1) + 1 from rfl, convExpDensity, convolution_def]
    simp only [mul_apply']
    rw [← integral_sub_left_eq_self
      (fun u : ℝ ↦ convExpDensity p (N + 1) u * expDensity (besselZeroSq p (N + 1 + 1)) (s - u))
      volume s]
    simp only [sub_sub_cancel]
    have hint_one : ∫ u : ℝ, expDensity a u = 1 := by
      simpa using integral_exp_mul_expDensity ha (y := 0) ha
    calc ∫ u : ℝ, convExpDensity p (N + 1) (s - u) * expDensity a u
        ≤ ∫ u : ℝ, M * expDensity a u := by
          refine integral_mono
            (by
              refine ((integrable_expDensity ha).const_mul M).mono' ?_ ?_
              · exact ((hcont_N.comp (continuous_const.sub continuous_id)).measurable.mul
                  (measurable_expDensity a)).aestronglyMeasurable
              · filter_upwards with u
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expDensity_nonneg ha.le u)]
                exact mul_le_mul_of_nonneg_right (hM_bdd (s - u)) (expDensity_nonneg ha.le u))
            ((integrable_expDensity ha).const_mul M) fun u ↦ ?_
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM_bdd (s - u)))
            (expDensity_nonneg ha.le u)
      _ = M * ∫ u : ℝ, expDensity a u := integral_const_mul M _
      _ = M := by rw [hint_one, mul_one]

private lemma convExpDensity_eq_fourierInv {p : ℝ} (hp : -1 < p) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    (convExpDensity p N s : ℂ) =
      𝓕⁻ (fun ξ : ℝ ↦ 𝓕 (fun t : ℝ ↦ (convExpDensity p N t : ℂ)) ξ) s := by
  have hcont : Continuous (fun t : ℝ ↦ (convExpDensity p N t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_and_bdd_convExpDensity hp hN).1
  have hint : Integrable (fun t : ℝ ↦ (convExpDensity p N t : ℂ)) volume :=
    Integrable.ofReal (integrable_convExpDensity hp N)
  have hf_int : Integrable (fun ξ : ℝ ↦ 𝓕 (fun t : ℝ ↦ (convExpDensity p N t : ℂ)) ξ) volume := by
    refine (integrable_fourierMaj
      (div_pos (mul_pos two_pos Real.pi_pos) (besselZeroSq_pos hp 1))).mono' ?_ ?_
    · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
        hint).aestronglyMeasurable
    · filter_upwards with ξ
      exact norm_fourier_convExpDensity_le hp hN ξ
  exact congrFun (hcont.fourierInv_fourier_eq hint hf_int).symm s

private lemma integrable_exp_mul_convExpDensity {p y : ℝ} (hp : -1 < p)
    (hy : y < besselZeroSq p 0) (N : ℕ) :
    Integrable (fun s : ℝ ↦ Real.exp (y * s) * convExpDensity p N s) volume := by
  induction N with
  | zero => exact integrable_exp_mul_expDensity hy
  | succ N ih =>
    let a := besselZeroSq p (N + 1)
    have ha : 0 < a := besselZeroSq_pos hp (N + 1)
    have hya : y < a := hy.trans_le (besselZeroSq_zero_le hp (N + 1))
    have hconv := Integrable.integrable_convolution (mul ℝ ℝ) ih
      (integrable_exp_mul_expDensity hya)
    refine hconv.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [convExpDensity, convolution_def, convolution_def, ← integral_const_mul]
    simp only [mul_apply']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    rw [show y * s = y * u + y * (s - u) by ring, Real.exp_add]
    ring

private lemma integral_exp_mul_convExpDensity {p y : ℝ} (hp : -1 < p)
    (hy : y < besselZeroSq p 0) (N : ℕ) :
    ∫ s : ℝ, Real.exp (y * s) * convExpDensity p N s =
      ∏ k ∈ Finset.range (N + 1), (1 - y / besselZeroSq p k)⁻¹ := by
  induction N with
  | zero =>
    rw [Finset.range_one, Finset.prod_singleton]
    exact integral_exp_mul_expDensity (besselZeroSq_pos hp 0) hy
  | succ N ih =>
    let a := besselZeroSq p (N + 1)
    have ha : 0 < a := besselZeroSq_pos hp (N + 1)
    have hya : y < a := hy.trans_le (besselZeroSq_zero_le hp (N + 1))
    have h1 := integrable_exp_mul_expDensity hya
    have hconv_eq : (fun s : ℝ ↦ Real.exp (y * s) * convExpDensity p (N + 1) s) =
        (fun s : ℝ ↦ Real.exp (y * s) * convExpDensity p N s) ⋆[mul ℝ ℝ]
          (fun s : ℝ ↦ Real.exp (y * s) * expDensity a s) := by
      ext s
      rw [convExpDensity, convolution_def, convolution_def, ← integral_const_mul]
      simp only [mul_apply']
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      rw [show y * s = y * u + y * (s - u) by ring, Real.exp_add]
      ring
    rw [hconv_eq, integral_convolution (mul ℝ ℝ)
      (integrable_exp_mul_convExpDensity hp hy N) h1,
      ih, integral_exp_mul_expDensity ha hya, show N + 1 + 1 = (N + 1) + 1 from rfl,
      Finset.prod_range_succ (fun k ↦ (1 - y / besselZeroSq p k)⁻¹) (N + 1)]
    simp only [mul_apply', a]

private lemma norm_besselJNormalized_ge_one_of_re_nonpos {p : ℝ} (hp : -1 < p) {z : ℂ}
    (hz : z.re ≤ 0) :
    1 ≤ ‖Complex.besselJNormalized (p : ℂ) z‖ := by
  have hprod := Complex.hasProd_besselJNormalized hp z
  refine ge_of_tendsto hprod.norm (Eventually.of_forall fun s ↦ ?_)
  simp only [norm_prod]
  calc (1 : ℝ) = ∏ _k ∈ s, (1 : ℝ) := by simp
    _ ≤ ∏ k ∈ s, ‖1 - z / ((Real.besselJOrderZero p (k + 1) : ℂ) ^ 2)‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun k _ ↦ by
          have hak : 0 < besselZeroSq p k := besselZeroSq_pos hp k
          have hcast : ((Real.besselJOrderZero p (k + 1) : ℂ) ^ 2) = (besselZeroSq p k : ℂ) := by
            dsimp [besselZeroSq]; push_cast; ring
          rw [hcast]
          have hre : (1 - z / (besselZeroSq p k : ℂ)).re = 1 - z.re / besselZeroSq p k := by
            simp [Complex.div_ofReal_re]
          have h1 : 1 ≤ (1 - z / (besselZeroSq p k : ℂ)).re := by
            rw [hre]
            have : z.re / besselZeroSq p k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hak.le
            linarith
          exact h1.trans (Complex.re_le_norm _)

private lemma besselJNormalized_ne_zero_of_re_lt {p : ℝ} (hp : -1 < p) {z : ℂ}
    (hz : z.re < besselZeroSq p 0) :
    Complex.besselJNormalized (p : ℂ) z ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := (Complex.besselJNormalized_eq_zero_iff hp z).mp h0
  have hre : z.re = besselZeroSq p k := by
    have := congrArg Complex.re hk
    simpa [besselZeroSq, sq, ← Complex.ofReal_mul] using this
  linarith [besselZeroSq_zero_le hp k]

/-- **Laplace–Bessel reciprocal representation (normalized entire factor)**: for every real
`p > -1`, there exists a measurable, nonnegative, integrable function `G : ℝ → ℝ` supported on
`(-∞, 0)` such that for every `x : ℝ` with `|x| < Real.besselJOrderZero p 1`,
`2 ^ p * Real.Gamma (p + 1) / Real.besselJNormalized p (x ^ 2) = ∫ t in Iic 0, exp (-x^2 t) * G t`
and `t ↦ exp (-x^2 t) * G t` is integrable on `Iic 0`. -/
theorem exists_laplace_besselJNormalized_inv {p : ℝ} (hp : -1 < p) :
    ∃ G : ℝ → ℝ,
      Measurable G ∧
      (∀ t : ℝ, 0 ≤ G t) ∧
      (∀ t : ℝ, 0 ≤ t → G t = 0) ∧
      Integrable G volume ∧
      (∀ x : ℝ, |x| < Real.besselJOrderZero p 1 →
        IntegrableOn (fun t : ℝ ↦ Real.exp (-x ^ 2 * t) * G t) (Iic (0 : ℝ))) ∧
      ∀ x : ℝ, |x| < Real.besselJOrderZero p 1 →
        2 ^ p * Real.Gamma (p + 1) / Real.besselJNormalized p (x ^ 2) =
          ∫ t in Iic (0 : ℝ), Real.exp (-x ^ 2 * t) * G t := by
  let c_maj : ℝ := 2 * π / besselZeroSq p 1
  have hc_maj : 0 < c_maj := div_pos (mul_pos two_pos Real.pi_pos) (besselZeroSq_pos hp 1)
  let M : ℝ → ℝ := fun ξ ↦ (1 + c_maj ^ 2 * ξ ^ 2)⁻¹
  have hM_int : Integrable M volume := integrable_fourierMaj hc_maj
  have hfc_conv : ∀ N : ℕ,
      Continuous (fun ξ : ℝ ↦ 𝓕 (fun t : ℝ ↦ (convExpDensity p (N + 1) t : ℂ)) ξ) := fun N ↦
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      (Integrable.ofReal (integrable_convExpDensity hp (N + 1)))
  let f : ℝ → ℝ := fun s ↦
    (𝓕⁻ (fun ξ : ℝ ↦ (Complex.besselJNormalized (p : ℂ) (-2 * π * Complex.I * (ξ : ℂ)))⁻¹) s).re
  have hf_lim : ∀ s : ℝ, Tendsto (fun N : ℕ ↦ convExpDensity p (N + 1) s) atTop (𝓝 (f s)) := by
    intro s
    have hdom : Tendsto
        (fun N : ℕ ↦ 𝓕⁻ (fun ξ : ℝ ↦ 𝓕 (fun t : ℝ ↦ (convExpDensity p (N + 1) t : ℂ)) ξ) s)
        atTop
        (𝓝 (𝓕⁻ (fun ξ : ℝ ↦
          (Complex.besselJNormalized (p : ℂ) (-2 * π * Complex.I * (ξ : ℂ)))⁻¹) s)) := by
      simp_rw [Real.fourierInv_eq]
      refine tendsto_integral_of_dominated_convergence M (fun N ↦ ?_) hM_int (fun N ↦ ?_) ?_
      · exact ((by fun_prop : Continuous fun ξ : ℝ ↦ 𝐞 ⟪ξ, s⟫).smul
          (hfc_conv N)).aestronglyMeasurable
      · filter_upwards with ξ
        rw [Circle.norm_smul]
        exact norm_fourier_convExpDensity_le hp (by omega) ξ
      · filter_upwards with ξ
        have hprod := Complex.hasProd_besselJNormalized hp (-2 * π * Complex.I * (ξ : ℂ))
        have hfin : Tendsto
            (fun N : ℕ ↦ ∏ k ∈ Finset.range (N + 2),
              (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)))
            atTop (𝓝 (Complex.besselJNormalized (p : ℂ) (-2 * π * Complex.I * (ξ : ℂ)))) := by
          have hshift := hprod.tendsto_prod_nat.comp (tendsto_add_atTop_nat 2)
          refine hshift.congr fun N ↦ ?_
          dsimp [Function.comp_apply, besselZeroSq]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          push_cast; ring
        have hne : Complex.besselJNormalized (p : ℂ) (-2 * π * Complex.I * (ξ : ℂ)) ≠ 0 := by
          have hge := norm_besselJNormalized_ge_one_of_re_nonpos hp
            (z := -2 * π * Complex.I * (ξ : ℂ)) (by simp)
          intro h0; rw [h0, norm_zero] at hge; linarith
        have hinv := hfin.inv₀ hne
        have hrew : (fun N : ℕ ↦
            𝐞 ⟪ξ, s⟫ • 𝓕 (fun t : ℝ ↦ (convExpDensity p (N + 1) t : ℂ)) ξ) =
            fun N : ℕ ↦ 𝐞 ⟪ξ, s⟫ • (∏ k ∈ Finset.range (N + 2),
              (1 + 2 * π * Complex.I * (ξ : ℂ) / (besselZeroSq p k : ℂ)))⁻¹ := by
          ext N; rw [fourier_convExpDensity hp (N + 1) ξ]
        rw [hrew]
        exact tendsto_const_nhds.smul hinv
    have hre := (Complex.continuous_re.tendsto _).comp hdom
    refine hre.congr fun N ↦ ?_
    dsimp [Function.comp_apply]
    rw [← convExpDensity_eq_fourierInv hp (by omega : 1 ≤ N + 1) s, Complex.ofReal_re]
  have hf_meas : Measurable f :=
    measurable_of_tendsto_metrizable (fun N ↦ measurable_convExpDensity p (N + 1))
      (tendsto_pi_nhds.mpr hf_lim)
  have hf_nonneg : ∀ s : ℝ, 0 ≤ f s := fun s ↦
    ge_of_tendsto' (hf_lim s) fun N ↦ convExpDensity_nonneg hp (N + 1) s
  have hf_neg : ∀ s : ℝ, s < 0 → f s = 0 := fun s hs ↦
    tendsto_nhds_unique (hf_lim s)
      (tendsto_const_nhds.congr fun N ↦ (convExpDensity_eq_zero_of_neg p (N + 1) hs).symm)
  let C₀ : ℝ := ∫ ξ : ℝ, M ξ
  have hf_bdd : ∀ s : ℝ, f s ≤ C₀ := fun s ↦ by
    refine le_of_tendsto' (hf_lim s) fun N ↦ ?_
    have h1 : ((convExpDensity p (N + 1) s : ℂ)) =
        𝓕⁻ (fun ξ : ℝ ↦ 𝓕 (fun t : ℝ ↦ (convExpDensity p (N + 1) t : ℂ)) ξ) s :=
      convExpDensity_eq_fourierInv hp (by omega) s
    have h2 : convExpDensity p (N + 1) s ≤
        ‖𝓕⁻ (fun ξ : ℝ ↦ 𝓕 (fun t : ℝ ↦ (convExpDensity p (N + 1) t : ℂ)) ξ) s‖ := by
      rw [← h1, Complex.norm_real, Real.norm_of_nonneg (convExpDensity_nonneg hp (N + 1) s)]
    refine h2.trans ?_
    rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hM_int fun ξ ↦ ?_)
    · refine hM_int.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
      · exact ((by fun_prop : Continuous fun ξ : ℝ ↦ 𝐞 ⟪ξ, s⟫).smul
          (hfc_conv N)).norm.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_norm, Circle.norm_smul]
        exact norm_fourier_convExpDensity_le hp (by omega) ξ
    · rw [Circle.norm_smul]
      exact norm_fourier_convExpDensity_le hp (by omega) ξ
  have hprod_tendsto : ∀ z : ℂ, z.re < besselZeroSq p 0 →
      Tendsto (fun N : ℕ ↦ (∏ k ∈ Finset.range (N + 2),
        (1 - z / ((Real.besselJOrderZero p (k + 1) : ℂ) ^ 2)))⁻¹)
        atTop (𝓝 (Complex.besselJNormalized (p : ℂ) z)⁻¹) := by
    intro z hz
    exact ((Complex.hasProd_besselJNormalized hp z).tendsto_prod_nat.comp
      (tendsto_add_atTop_nat 2)).inv₀ (besselJNormalized_ne_zero_of_re_lt hp hz)
  have hlaplace_neg : ∀ z : ℂ, z.re < 0 →
      (∫ s in Ici (0 : ℝ), Complex.exp (z * (s : ℂ)) * (f s : ℂ)) =
        (Complex.besselJNormalized (p : ℂ) z)⁻¹ := by
    intro z hz
    have hdom_int : IntegrableOn (fun s : ℝ ↦ C₀ * Real.exp (z.re * s)) (Ici 0) :=
      ((integrableOn_exp_mul_Ioi hz 0).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C₀
    have hexp_one : ∀ (a : ℝ), 0 < a →
        Integrable (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) * (expDensity a s : ℂ)) volume ∧
        (∫ s : ℝ, Complex.exp (z * (s : ℂ)) * (expDensity a s : ℂ)) =
          (1 - z / (a : ℂ))⁻¹ := by
      intro a ha
      have hza_re : (z - (a : ℂ)).re < 0 := by simp; linarith
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hfun : (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) * (expDensity a s : ℂ)) =
          (Ici (0 : ℝ)).indicator
            (fun s : ℝ ↦ (a : ℂ) * Complex.exp ((z - (a : ℂ)) * (s : ℂ))) := by
        ext s
        by_cases hs : s ∈ Ici (0 : ℝ)
        · simp only [expDensity, indicator_of_mem hs, Complex.ofReal_mul, Complex.ofReal_exp]
          rw [← mul_assoc, mul_comm _ (a : ℂ), mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        · simp [expDensity, hs]
      refine ⟨?_, ?_⟩
      · rw [hfun]
        have hOn : IntegrableOn
            (fun s : ℝ ↦ (a : ℂ) * Complex.exp ((z - (a : ℂ)) * (s : ℂ))) (Ici 0) :=
          ((integrableOn_exp_mul_complex_Ioi hza_re 0).congr_set_ae
            Ioi_ae_eq_Ici.symm).const_mul (a : ℂ)
        exact hOn.integrable_indicator measurableSet_Ici
      · rw [hfun, integral_indicator measurableSet_Ici, ← setIntegral_congr_set Ioi_ae_eq_Ici,
          integral_const_mul, integral_exp_mul_complex_Ioi hza_re 0]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        have h1 : (a : ℂ) * (-1 / (z - (a : ℂ))) = (a : ℂ) / ((a : ℂ) - z) := by
          rw [neg_div, one_div, ← inv_neg, neg_sub, ← div_eq_mul_inv]
        have h2 : (1 - z / (a : ℂ))⁻¹ = (a : ℂ) / ((a : ℂ) - z) := by
          rw [one_sub_div ha_ne, inv_div]
        rw [h1, h2]
    have hfin_int : ∀ M_n : ℕ,
        Integrable (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) * (convExpDensity p M_n s : ℂ)) volume ∧
        (∫ s : ℝ, Complex.exp (z * (s : ℂ)) * (convExpDensity p M_n s : ℂ)) =
          (∏ k ∈ Finset.range (M_n + 1),
            (1 - z / ((Real.besselJOrderZero p (k + 1) : ℂ) ^ 2)))⁻¹ := by
      intro M_n
      induction M_n with
      | zero =>
        rw [Finset.range_one, Finset.prod_singleton]
        simpa [convExpDensity, besselZeroSq] using hexp_one _ (besselZeroSq_pos hp 0)
      | succ M_n ih =>
        obtain ⟨ih1, ih2⟩ := ih
        obtain ⟨h1_int, h1_eq⟩ := hexp_one _ (besselZeroSq_pos hp (M_n + 1))
        have hconv_eq :
            (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) * (convExpDensity p (M_n + 1) s : ℂ)) =
              (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) * (convExpDensity p M_n s : ℂ)) ⋆[mul ℂ ℂ]
                (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) *
                  (expDensity (besselZeroSq p (M_n + 1)) s : ℂ)) := by
          ext s
          have hcomp :=
            Complex.ofRealCLM.integral_comp_comm (integrable_convExpDensity_slice hp M_n s)
          simp only [Complex.ofRealCLM_apply] at hcomp
          rw [convExpDensity, convolution_def, convolution_def]
          simp only [mul_apply']
          rw [← hcomp, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only
          have hexp : Complex.exp (z * (s : ℂ)) =
              Complex.exp (z * (u : ℂ)) * Complex.exp (z * ((s - u : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [Complex.ofReal_mul, hexp]; ring
        refine ⟨hconv_eq ▸ Integrable.integrable_convolution (mul ℂ ℂ) ih1 h1_int, ?_⟩
        rw [hconv_eq, integral_convolution (mul ℂ ℂ) ih1 h1_int, ih2, h1_eq]
        simp only [mul_apply', besselZeroSq]
        push_cast
        rw [show M_n + 1 + 1 = (M_n + 1) + 1 from rfl,
          Finset.prod_range_succ
            (fun k ↦ 1 - z / ((Real.besselJOrderZero p (k + 1) : ℂ) ^ 2)) (M_n + 1),
          mul_inv_rev, mul_comm]
    have hdom_tendsto : Tendsto
        (fun N : ℕ ↦ ∫ s in Ici (0 : ℝ),
          Complex.exp (z * (s : ℂ)) * (convExpDensity p (N + 1) s : ℂ))
        atTop (𝓝 (∫ s in Ici (0 : ℝ), Complex.exp (z * (s : ℂ)) * (f s : ℂ))) := by
      refine tendsto_integral_of_dominated_convergence (fun s : ℝ ↦ C₀ * Real.exp (z.re * s))
        (fun N ↦ ((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (z * (s : ℂ))).measurable.mul
          (Complex.measurable_ofReal.comp
            (measurable_convExpDensity p (N + 1)))).aestronglyMeasurable)
        hdom_int (fun N ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
        rw [norm_mul, Complex.norm_exp,
          show (z * (s : ℂ)).re = z.re * s by simp,
          Complex.norm_real, Real.norm_of_nonneg (convExpDensity_nonneg hp (N + 1) s),
          mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : ((convExpDensity p (N + 1) s : ℂ)) =
            𝓕⁻ (fun ξ : ℝ ↦ 𝓕 (fun t : ℝ ↦ (convExpDensity p (N + 1) t : ℂ)) ξ) s :=
          convExpDensity_eq_fourierInv hp (by omega) s
        have h2 : convExpDensity p (N + 1) s ≤
            ‖𝓕⁻ (fun ξ : ℝ ↦ 𝓕 (fun t : ℝ ↦ (convExpDensity p (N + 1) t : ℂ)) ξ) s‖ := by
          rw [← h1, Complex.norm_real, Real.norm_of_nonneg (convExpDensity_nonneg hp (N + 1) s)]
        refine h2.trans ?_
        rw [Real.fourierInv_eq]
        refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hM_int fun ξ ↦ ?_)
        · refine hM_int.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
          · exact ((by fun_prop : Continuous fun ξ : ℝ ↦ 𝐞 ⟪ξ, s⟫).smul
              (hfc_conv N)).norm.aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_norm, Circle.norm_smul]
            exact norm_fourier_convExpDensity_le hp (by omega) ξ
        · rw [Circle.norm_smul]
          exact norm_fourier_convExpDensity_le hp (by omega) ξ
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with s _
        exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (hf_lim s))
    have hseq_eq : (fun N : ℕ ↦ ∫ s in Ici (0 : ℝ),
          Complex.exp (z * (s : ℂ)) * (convExpDensity p (N + 1) s : ℂ)) =
        fun N : ℕ ↦ (∏ k ∈ Finset.range (N + 2),
          (1 - z / ((Real.besselJOrderZero p (k + 1) : ℂ) ^ 2)))⁻¹ := by
      ext N
      have hzero : ∫ s in Iio (0 : ℝ),
          Complex.exp (z * (s : ℂ)) * (convExpDensity p (N + 1) s : ℂ) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s < 0) ↦ ?_
        rw [convExpDensity_eq_zero_of_neg p (N + 1) hs, Complex.ofReal_zero, mul_zero]
      have hsplit := integral_add_compl (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))
        (hfin_int (N + 1)).1
      rw [compl_Ici, hzero, add_zero] at hsplit
      rw [hsplit, (hfin_int (N + 1)).2]
    rw [hseq_eq] at hdom_tendsto
    exact tendsto_nhds_unique hdom_tendsto
      (hprod_tendsto z (hz.trans (besselZeroSq_pos hp 0)))
  have hfatou : ∀ y : ℝ, y < besselZeroSq p 0 →
      Integrable (fun s : ℝ ↦ Real.exp (y * s) * f s) volume := by
    intro y hy
    have hmeas : Measurable (fun s : ℝ ↦ Real.exp (y * s) * f s) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hf_meas
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hliminf : (∫⁻ s : ℝ, ‖Real.exp (y * s) * f s‖ₑ) ≤
        liminf (fun N : ℕ ↦ ∫⁻ s : ℝ, ‖Real.exp (y * s) * convExpDensity p (N + 1) s‖ₑ) atTop := by
      refine (lintegral_liminf_le' (fun N ↦
        ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          (measurable_convExpDensity p (N + 1))).eNorm.aemeasurable)).trans_eq' ?_
      refine lintegral_congr fun s ↦ ?_
      have ht : Tendsto (fun N : ℕ ↦ ‖Real.exp (y * s) * convExpDensity p (N + 1) s‖ₑ)
          atTop (𝓝 ‖Real.exp (y * s) * f s‖ₑ) :=
        (continuous_eNorm.tendsto _).comp (tendsto_const_nhds.mul (hf_lim s))
      change liminf (fun N : ℕ ↦ ‖Real.exp (y * s) * convExpDensity p (N + 1) s‖ₑ) atTop =
        ‖Real.exp (y * s) * f s‖ₑ
      exact ht.liminf_eq
    have hterm_eq : ∀ N : ℕ,
        (∫⁻ s : ℝ, ‖Real.exp (y * s) * convExpDensity p (N + 1) s‖ₑ) =
          ENNReal.ofReal (∏ k ∈ Finset.range (N + 2), (1 - y / besselZeroSq p k)⁻¹) := by
      intro N
      have hnn : ∀ s : ℝ, 0 ≤ Real.exp (y * s) * convExpDensity p (N + 1) s := fun s ↦
        mul_nonneg (Real.exp_pos _).le (convExpDensity_nonneg hp (N + 1) s)
      simp_rw [Real.eNorm_eq_ofReal (hnn _)]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_convExpDensity hp hy (N + 1))
        (Eventually.of_forall hnn), integral_exp_mul_convExpDensity hp hy (N + 1)]
    have hprod_real : Tendsto
        (fun N : ℕ ↦ ∏ k ∈ Finset.range (N + 2), (1 - y / besselZeroSq p k)⁻¹)
        atTop (𝓝 ((Real.besselJNormalized p y)⁻¹)) := by
      have hlim_eq : ((Complex.besselJNormalized (p : ℂ) (y : ℂ))⁻¹).re =
          (Real.besselJNormalized p y)⁻¹ := by
        have him : (Complex.besselJNormalized (p : ℂ) (y : ℂ)).im = 0 :=
          Complex.besselJNormalized_ofReal_im p y
        rw [Real.besselJNormalized_eq_re, Complex.inv_re, Complex.normSq_apply,
          him, mul_zero, add_zero, div_self_mul_self']
      rw [← hlim_eq]
      have hc : Tendsto (fun N : ℕ ↦ ((∏ k ∈ Finset.range (N + 2),
          (1 - (y : ℂ) / ((Real.besselJOrderZero p (k + 1) : ℂ) ^ 2)))⁻¹).re)
          atTop (𝓝 ((Complex.besselJNormalized (p : ℂ) (y : ℂ))⁻¹).re) :=
        (Complex.continuous_re.tendsto _).comp (hprod_tendsto (y : ℂ) (by simpa using hy))
      refine hc.congr fun N ↦ ?_
      have hcast : (∏ k ∈ Finset.range (N + 2),
            (1 - (y : ℂ) / ((Real.besselJOrderZero p (k + 1) : ℂ) ^ 2)))⁻¹ =
          ((∏ k ∈ Finset.range (N + 2), (1 - y / besselZeroSq p k)⁻¹ : ℝ) : ℂ) := by
        dsimp [besselZeroSq]; push_cast; rw [Finset.prod_inv_distrib]
      rw [hcast, Complex.ofReal_re]
    have hliminf_lt : liminf (fun N : ℕ ↦
        ∫⁻ s : ℝ, ‖Real.exp (y * s) * convExpDensity p (N + 1) s‖ₑ) atTop < ⊤ := by
      simp_rw [hterm_eq]
      have ht_enorm := (ENNReal.continuous_ofReal.tendsto _).comp hprod_real
      change liminf (ENNReal.ofReal ∘ fun N : ℕ ↦
        ∏ k ∈ Finset.range (N + 2), (1 - y / besselZeroSq p k)⁻¹) atTop < ⊤
      rw [ht_enorm.liminf_eq]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hliminf hliminf_lt
  have hlaplace_real : ∀ y : ℝ, y < besselZeroSq p 0 →
      ∫ s in Ici (0 : ℝ), Real.exp (y * s) * f s = (Real.besselJNormalized p y)⁻¹ := by
    intro y hy
    let y₀ : ℝ := (max y 0 + besselZeroSq p 0) / 2
    have hy_lt : y < y₀ := by dsimp [y₀]; linarith [le_max_left y 0]
    have hy₀_pos : 0 < y₀ := by
      have h0 : 0 ≤ max y 0 := le_max_right y 0
      have hb := besselZeroSq_pos hp 0
      dsimp [y₀]; linarith
    have hy₀_lt : y₀ < besselZeroSq p 0 := by
      have hmax : max y 0 < besselZeroSq p 0 := max_lt hy (besselZeroSq_pos hp 0)
      dsimp [y₀]; linarith
    have hint_y₀ : IntegrableOn (fun s : ℝ ↦ Real.exp (y₀ * s) * f s) (Ici 0) :=
      (hfatou y₀ hy₀_lt).integrableOn
    let U : Set ℂ := {z : ℂ | z.re < y₀}
    have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
    have hU_conv : Convex ℝ U := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change z₁.re < y₀ at hz₁
      change z₂.re < y₀ at hz₂
      change (a • z₁ + b • z₂).re < y₀
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hz₂
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · rw [add_zero] at hab; subst hab; simpa using hz₁
        · nlinarith [(show a * z₁.re < a * y₀ from mul_lt_mul_of_pos_left hz₁ ha_pos),
            (show b * z₂.re < b * y₀ from mul_lt_mul_of_pos_left hz₂ hb_pos)]
    let L : ℂ → ℂ := fun z ↦ ∫ s in Ici (0 : ℝ), Complex.exp (z * (s : ℂ)) * (f s : ℂ)
    have hL_diff : DifferentiableOn ℂ L U := by
      intro z₀ hz₀
      change z₀.re < y₀ at hz₀
      let δ : ℝ := (y₀ - z₀.re) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr hz₀)
      let η : ℝ := δ
      have hη : 0 < η := hδ
      have hbound_int : IntegrableOn (fun s : ℝ ↦ η⁻¹ * (Real.exp (y₀ * s) * f s)) (Ici 0) :=
        hint_y₀.const_mul η⁻¹
      have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ici (0 : ℝ)))
        (F := fun z : ℂ ↦ fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) * (f s : ℂ))
        (F' := fun z : ℂ ↦ fun s : ℝ ↦ (s : ℂ) * Complex.exp (z * (s : ℂ)) * (f s : ℂ))
        (s := Metric.ball z₀ δ) (ball_mem_nhds z₀ hδ)
        (Eventually.of_forall fun z ↦
          ((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (z * (s : ℂ))).measurable.mul
            (Complex.measurable_ofReal.comp hf_meas)).aestronglyMeasurable)
        (hint_y₀.mono'
          ((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (z₀ * (s : ℂ))).measurable.mul
            (Complex.measurable_ofReal.comp hf_meas)).aestronglyMeasurable
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s)
            rw [norm_mul, Complex.norm_exp, show (z₀ * (s : ℂ)).re = z₀.re * s by simp,
              Complex.norm_real, Real.norm_of_nonneg (hf_nonneg s)]
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz₀.le hs)) (hf_nonneg s)))
        (((Complex.measurable_ofReal.comp measurable_id).mul
          (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (z₀ * (s : ℂ))).measurable).mul
          (Complex.measurable_ofReal.comp hf_meas)).aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ici] with s (hs : 0 ≤ s) z hz
          rw [Metric.mem_ball, dist_eq_norm] at hz
          have hz_re : z.re ≤ y₀ - η := by
            have hre_sub : z.re - z₀.re ≤ ‖z - z₀‖ := by simpa using Complex.re_le_norm (z - z₀)
            dsimp [η, δ] at hz ⊢; linarith
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs,
            Complex.norm_exp, show (z * (s : ℂ)).re = z.re * s by simp,
            Complex.norm_real, Real.norm_of_nonneg (hf_nonneg s)]
          have hs_exp : s * Real.exp (-η * s) ≤ η⁻¹ := by
            have h1 : η * s ≤ Real.exp (η * s) := by linarith [Real.add_one_le_exp (η * s)]
            have h2 : s ≤ Real.exp (η * s) * η⁻¹ :=
              (le_mul_inv_iff₀ hη).mpr (by linarith [mul_comm η s])
            rw [show -η * s = -(η * s) by ring, Real.exp_neg]
            exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr
              (by linarith [mul_comm η⁻¹ (Real.exp (η * s))])
          have hexp_split : Real.exp (z.re * s) ≤ Real.exp (-η * s) * Real.exp (y₀ * s) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr
              (by nlinarith [mul_le_mul_of_nonneg_right hz_re hs])
          calc s * Real.exp (z.re * s) * f s
              ≤ s * (Real.exp (-η * s) * Real.exp (y₀ * s)) * f s := by gcongr; exact hf_nonneg s
            _ = (s * Real.exp (-η * s)) * (Real.exp (y₀ * s) * f s) := by ring
            _ ≤ η⁻¹ * (Real.exp (y₀ * s) * f s) := by
                gcongr; exact mul_nonneg (Real.exp_pos _).le (hf_nonneg s))
        hbound_int
        (Eventually.of_forall fun s z _ ↦ by
          have hd1 : HasDerivAt (fun w : ℂ ↦ w * (s : ℂ)) (1 * (s : ℂ)) z :=
            (hasDerivAt_id' z).mul_const (s : ℂ)
          refine ((hd1.cexp).mul_const (f s : ℂ)).congr_deriv (by ring))
      exact hd.2.differentiableAt.differentiableWithinAt
    let H : ℂ → ℂ := fun z ↦ Complex.besselJNormalized (p : ℂ) z * L z - 1
    have hH_an : AnalyticOnNhd ℂ H U := fun z hz ↦
      ((Complex.analyticAt_besselJNormalized (p : ℂ) z).mul
        ((hL_diff.analyticOnNhd hU_open) z hz)).sub analyticAt_const
    let z_lim : ℂ := ((-1 : ℝ) : ℂ)
    have hz_lim_mem : z_lim ∈ U := by change ((-1 : ℝ) : ℂ).re < y₀; simp; linarith
    let seq : ℕ → ℂ := fun m ↦ ((-1 - ((m : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝 z_lim) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ one_div ((m : ℝ) + 1)
      have h1 : Tendsto (fun m : ℕ ↦ -1 - ((m : ℝ) + 1)⁻¹) atTop (𝓝 (-1 : ℝ)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hinv
      exact (Complex.continuous_ofReal.tendsto _).comp h1
    have hseq_ne : ∀ m : ℕ, seq m ≠ z_lim := fun m heq ↦ by
      have hreal : -1 - ((m : ℝ) + 1)⁻¹ = -1 := Complex.ofReal_injective heq
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hfreq : ∃ᶠ z in 𝓝[≠] z_lim, H z = 0 := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Eventually.of_forall hseq_ne)).frequently (Frequently.of_forall fun m ↦ ?_)
      have hm_re : (seq m).re < 0 := by
        change -1 - ((m : ℝ) + 1)⁻¹ < 0
        have : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
        linarith
      have hm_lt : (seq m).re < besselZeroSq p 0 := hm_re.trans (besselZeroSq_pos hp 0)
      dsimp [H, L]
      rw [hlaplace_neg (seq m) hm_re,
        mul_inv_cancel₀ (besselJNormalized_ne_zero_of_re_lt hp hm_lt), sub_self]
    have hy_mem : (y : ℂ) ∈ U := by change ((y : ℂ)).re < y₀; simpa using hy_lt
    have hHy : H (y : ℂ) = 0 :=
      hH_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conv.isPreconnected
        hz_lim_mem hfreq hy_mem
    have hmul1 : Complex.besselJNormalized (p : ℂ) (y : ℂ) * L (y : ℂ) = 1 := sub_eq_zero.mp hHy
    have hLy_re : (L (y : ℂ)).re = ∫ s in Ici (0 : ℝ), Real.exp (y * s) * f s := by
      dsimp [L]
      have hfun : (fun s : ℝ ↦ Complex.exp ((y : ℂ) * (s : ℂ)) * (f s : ℂ)) =
          fun s : ℝ ↦ ((Real.exp (y * s) * f s : ℝ) : ℂ) := by
        ext s; push_cast; ring
      have h1 := Complex.reCLM.integral_comp_comm
        (Integrable.ofReal ((hfatou y hy).integrableOn (s := Ici (0 : ℝ))))
      rw [hfun, ← Complex.reCLM_apply]
      exact h1.symm.trans rfl
    have hmul_re := congrArg Complex.re hmul1
    rw [Complex.mul_re, Complex.besselJNormalized_ofReal_im, zero_mul, sub_zero,
      ← Real.besselJNormalized_eq_re, hLy_re, Complex.one_re] at hmul_re
    exact eq_inv_of_mul_eq_one_right (by linear_combination hmul_re)
  let c_norm : ℝ := 2 ^ p * Real.Gamma (p + 1)
  have hc_norm : 0 < c_norm := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.Gamma_pos_of_pos (by linarith))
  have hx_sq : ∀ x : ℝ, |x| < Real.besselJOrderZero p 1 → x ^ 2 < besselZeroSq p 0 := fun x hx ↦ by
    dsimp [besselZeroSq]; rw [← sq_abs x]; exact pow_lt_pow_left₀ hx (abs_nonneg x) (by norm_num)
  have h_int_pos : ∀ x : ℝ, |x| < Real.besselJOrderZero p 1 →
      Integrable (fun s : ℝ ↦ c_norm * (Real.exp (x ^ 2 * s) * f s)) volume := fun x hx ↦
    (hfatou (x ^ 2) (hx_sq x hx)).const_mul c_norm
  refine ⟨fun t : ℝ ↦ if t < 0 then c_norm * f (-t) else 0,
    Measurable.ite measurableSet_Iio (measurable_const.mul (hf_meas.comp measurable_neg))
      measurable_const,
    fun t ↦ by dsimp only; split_ifs; exacts [mul_nonneg hc_norm.le (hf_nonneg (-t)), le_rfl],
    fun t ht ↦ by dsimp only; rw [ite_eq_right_iff]; exact fun hlt ↦ absurd ht (not_le.mpr hlt),
    ?_, ?_, ?_⟩
  · have hf_int : Integrable f volume := by simpa using hfatou 0 (besselZeroSq_pos hp 0)
    have hfun : (fun t : ℝ ↦ if t < 0 then c_norm * f (-t) else 0) =
        (Iio (0 : ℝ)).indicator (fun t : ℝ ↦ c_norm * f (-t)) := by
      ext t; simp [indicator, mem_Iio]
    rw [hfun]
    exact ((hf_int.comp_neg).const_mul c_norm).integrableOn.integrable_indicator measurableSet_Iio
  · intro x hx
    rw [← integrableOn_congr_set_ae Iio_ae_eq_Iic]
    refine ((h_int_pos x hx).comp_neg.integrableOn).congr_fun
      (fun t (ht : t < 0) ↦ ?_) measurableSet_Iio
    simp only [ht, ↓reduceIte]
    have heq : -x ^ 2 * t = x ^ 2 * (-t) := by ring
    rw [heq]; ring
  · intro x hx
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    have h_congr : ∫ t in Iio (0 : ℝ),
        Real.exp (-x ^ 2 * t) * (if t < 0 then c_norm * f (-t) else 0) =
        ∫ t in Iio (0 : ℝ), c_norm * (Real.exp (x ^ 2 * (-t)) * f (-t)) := by
      refine setIntegral_congr_fun measurableSet_Iio fun t (ht : t < 0) ↦ ?_
      simp only [ht, ↓reduceIte]
      have heq : -x ^ 2 * t = x ^ 2 * (-t) := by ring
      rw [heq]; ring
    rw [h_congr, ← integral_indicator measurableSet_Iio]
    have h_ind : (Iio (0 : ℝ)).indicator
          (fun t : ℝ ↦ c_norm * (Real.exp (x ^ 2 * (-t)) * f (-t))) =
        fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
          (fun s : ℝ ↦ c_norm * (Real.exp (x ^ 2 * s) * f s)) (-t) := by
      ext t
      by_cases ht : t < 0
      · have hnt : 0 < -t := neg_pos.mpr ht
        simp [indicator, mem_Iio, mem_Ioi, ht, hnt]
      · have hnt : ¬ (0 < -t) := by linarith
        simp [indicator, mem_Iio, mem_Ioi, ht, hnt]
    rw [h_ind, integral_neg_eq_self _, integral_indicator measurableSet_Ioi,
      setIntegral_congr_set Ioi_ae_eq_Ici, integral_const_mul,
      hlaplace_real (x ^ 2) (hx_sq x hx), div_eq_mul_inv]

/-- **Lemma 1** (`\label{recip}`): for every `p > -1`, there exists a measurable, nonnegative,
integrable function `G : ℝ → ℝ` supported on `(-∞, 0)` such that
`x^p / J_p(x) = ∫_{-∞}^0 exp(-x^2 t) G(t) dt` for all `0 < x < j_p(1)` and
`|x|^p / J_p(|x|) = ∫_{-∞}^0 exp(-x^2 t) G(t) dt` for all `x ∈ (-j_p(1), j_p(1)) \ {0}`. -/
theorem exists_laplace_rpow_div_besselJ {p : ℝ} (hp : -1 < p) :
    ∃ G : ℝ → ℝ,
      Measurable G ∧
      (∀ t : ℝ, 0 ≤ G t) ∧
      (∀ t : ℝ, 0 ≤ t → G t = 0) ∧
      Integrable G volume ∧
      (∀ x : ℝ, 0 < x → x < Real.besselJOrderZero p 1 →
        x ^ p / Real.besselJ p x = ∫ t in Iic (0 : ℝ), Real.exp (-x ^ 2 * t) * G t) ∧
      ∀ x : ℝ, |x| < Real.besselJOrderZero p 1 → x ≠ 0 →
        |x| ^ p / Real.besselJ p |x| = ∫ t in Iic (0 : ℝ), Real.exp (-x ^ 2 * t) * G t := by
  obtain ⟨G, hG_meas, hG_nn, hG_zero, hG_int, _, hG_eq⟩ := exists_laplace_besselJNormalized_inv hp
  have hpos_id : ∀ y : ℝ, 0 < y → y < Real.besselJOrderZero p 1 →
      y ^ p / Real.besselJ p y = ∫ t in Iic (0 : ℝ), Real.exp (-y ^ 2 * t) * G t := by
    intro y hy0 hy1
    have hy_abs : |y| < Real.besselJOrderZero p 1 := by rwa [abs_of_pos hy0]
    have hJ := Real.besselJ_eq_rpow_mul_besselJNormalized hp y
    have hpow : (y / 2) ^ p = y ^ p / 2 ^ p := Real.div_rpow hy0.le zero_le_two p
    have hJ_pos := Real.besselJ_pos_of_pos_of_lt_first_zero hp hy0 hy1
    have hF_pos : 0 < Real.besselJNormalized p (y ^ 2) := by
      have hG_pos := Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)
      have h2_pos := Real.rpow_pos_of_pos (half_pos hy0) p
      rw [hJ] at hJ_pos
      exact (mul_pos_iff_of_pos_left (div_pos h2_pos hG_pos)).mp hJ_pos
    rw [← hG_eq y hy_abs, hJ, hpow]
    field_simp [(Real.rpow_pos_of_pos two_pos p).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)).ne', hF_pos.ne']
  refine ⟨G, hG_meas, hG_nn, hG_zero, hG_int, hpos_id, fun x hx hne ↦ ?_⟩
  have h := hpos_id |x| (abs_pos.mpr hne) hx; rwa [sq_abs] at h
end Papers.arxiv_2210_10029
end
