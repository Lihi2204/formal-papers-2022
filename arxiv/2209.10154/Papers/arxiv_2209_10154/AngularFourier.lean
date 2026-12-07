module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruy Coimbra Charão and Ryo Ikehata, "Asymptotic profile of L^2-norm of solutions for wave
equations with critical log-damping", arXiv:2209.10154 (v2), https://arxiv.org/abs/2209.10154.
Original paper copyright (c) 2022 Ruy Coimbra Charão and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Angular-frequency Fourier transform, $L^{1,1}$ decomposition, and Sobolev spaces

This module provides the angular-frequency Fourier transform
`Papers.arxiv_2209_10154.angularFourier` on `L^2(ℝ^n; ℂ)`, matching the PDE normalization
$$\hat{f}(\xi) = \int_{\mathbb{R}^n} e^{-i \langle x, \xi \rangle} f(x)\,dx$$
by rescaling Mathlib's `MeasureTheory.Lp.fourierTransformₗᵢ` by `(2 * π)⁻¹`. It also formalizes
the weighted `L^{1,1}` norm, Ikehata's initial-data decomposition, bounded `L^2` Fourier multipliers
in angular frequency, characterizations of Mathlib's Bessel-potential spaces `H^{1}` and `H^{2}`,
the distributional Laplacian on `H^{2}`, and the angular-frequency `H^{1}` inner-product space
`Papers.arxiv_2209_10154.H1Ang` equivalent to `H^{1}(ℝ^n)`.

## Main declarations

* `Papers.arxiv_2209_10154.lpDilate`: scaling `f ↦ (ξ ↦ f (c • ξ))` as a continuous linear
  equivalence on `L^2(ℝ^n; ℂ)`, with `Papers.arxiv_2209_10154.coeFn_lpDilate`,
  `Papers.arxiv_2209_10154.lpDilate_symm`, and `Papers.arxiv_2209_10154.norm_lpDilate`.
* `Papers.arxiv_2209_10154.angularFourier`: the angular-frequency Fourier transform on
  `L^2(ℝ^n; ℂ)`, with Plancherel identities `Papers.arxiv_2209_10154.norm_angularFourier`,
  `Papers.arxiv_2209_10154.norm_angularFourier_symm`,
  `Papers.arxiv_2209_10154.integral_norm_sq_angularFourier`,
  `Papers.arxiv_2209_10154.norm_sub_angularFourier_symm_sq`,
  `Papers.arxiv_2209_10154.norm_sub_angularFourier_symm_eq`, and
  `Papers.arxiv_2209_10154.inner_angularFourier`.
* `Papers.arxiv_2209_10154.angularFourierIntegral`,
  `Papers.arxiv_2209_10154.coeFn_angularFourier_of_integrable`,
  `Papers.arxiv_2209_10154.norm_angularFourierIntegral_le`: agreement of `angularFourier` with the
  explicit integral on `L^1 ∩ L^2`.
* `Papers.arxiv_2209_10154.weightedL1Norm`,
  `Papers.arxiv_2209_10154.integrable_of_integrable_weightedL1`,
  `Papers.arxiv_2209_10154.dataMass`, `Papers.arxiv_2209_10154.cosRemainder`,
  `Papers.arxiv_2209_10154.sinRemainder`,
  `Papers.arxiv_2209_10154.norm_dataMass_le_weightedL1`,
  `Papers.arxiv_2209_10154.angularFourierIntegral_eq_dataMass_add`,
  `Papers.arxiv_2209_10154.norm_cosRemainder_sub_I_mul_sinRemainder_le`: weighted `L^{1,1}`
  estimates and Ikehata's decomposition `w₁(ξ) = P₁ + A₁(ξ) - i B₁(ξ)`.
* `Papers.arxiv_2209_10154.angularMultiplier`: `L^2` Fourier multiplier in angular frequency, with
  `Papers.arxiv_2209_10154.coeFn_angularFourier_angularMultiplier` and
  `Papers.arxiv_2209_10154.norm_angularMultiplier_le`.
* `Papers.arxiv_2209_10154.h1ToLp`, `Papers.arxiv_2209_10154.h2ToH1`,
  `Papers.arxiv_2209_10154.h2ToLp`,
  `Papers.arxiv_2209_10154.memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1`,
  `Papers.arxiv_2209_10154.exists_H1_of_memLp_angularFourier`,
  `Papers.arxiv_2209_10154.memLp_one_add_norm_sq_angularFourier_of_H2`,
  `Papers.arxiv_2209_10154.exists_H2_of_memLp_angularFourier`,
  `Papers.arxiv_2209_10154.laplacianH2`, `Papers.arxiv_2209_10154.angularFourier_laplacian_H2`:
  `H^{1}` and `H^{2}` Sobolev embeddings and the `L^2` Laplacian on `H^{2}`.
* `Papers.arxiv_2209_10154.H1Ang`, `Papers.arxiv_2209_10154.h1AngEquiv`: `H^{1}(ℝ^n)` equipped
  with the angular-frequency inner product `(2π)^{-n} ∫ (1 + ‖ξ‖^2) ⟪û(ξ), v̂(ξ)⟫ dξ`.

## Source correspondence

* Section 1 (`\label{eqn}`–`\label{initial}`): angular-frequency Fourier transform convention,
  `H^{1}` and `L^2` spaces, and weighted `L^{1,1}` norm (`\Vert \cdot \Vert_{1,1}`).
* Section 2: `Papers.arxiv_2209_10154.dataMass` (`P₁`),
  `Papers.arxiv_2209_10154.cosRemainder` (`A₁`), `Papers.arxiv_2209_10154.sinRemainder` (`B₁`),
  and `Papers.arxiv_2209_10154.angularFourierIntegral_eq_dataMass_add`.
* Section 2:
  `Papers.arxiv_2209_10154.norm_cosRemainder_sub_I_mul_sinRemainder_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10154

open MeasureTheory Filter
open scoped ENNReal Real FourierTransform InnerProductSpace BesselPotentialSpace SchwartzMap
  Laplacian

/-! ### Dilation on `L²` and the angular-frequency Fourier transform -/

/-- Rescaling the variable by a nonzero real scalar `c` on `L²(ℝⁿ; ℂ)`, mapping `f` almost
everywhere to `ξ ↦ f (c • ξ)`. -/
def lpDilate (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp.compEquivOfMapLeSmul ℂ
    (continuous_const_smul c).measurable ENNReal.ofReal_ne_top
    (Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hc).le
    (continuous_const_smul c⁻¹).measurable ENNReal.ofReal_ne_top
    (Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) (inv_ne_zero hc)).le
    (fun x ↦ inv_smul_smul₀ hc x) (fun x ↦ smul_inv_smul₀ hc x)

/-- Pointwise almost-everywhere action of `lpDilate n hc f` by `ξ ↦ f (c • ξ)`. -/
theorem coeFn_lpDilate {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (lpDilate n hc f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun ξ ↦ f (c • ξ) := by
  unfold lpDilate
  rw [Lp.compEquivOfMapLeSmul_apply]
  exact Lp.coeFn_compOfMapLeSmul _ _ _ f

@[simp]
theorem lpDilate_symm (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (lpDilate n hc).symm = lpDilate n (inv_ne_zero hc) := by
  ext f
  filter_upwards [show ((lpDilate n hc).symm f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ f (c⁻¹ • ξ) by
    unfold lpDilate
    rw [Lp.compEquivOfMapLeSmul_symm_apply]
    exact Lp.coeFn_compOfMapLeSmul _ _ _ f,
    coeFn_lpDilate (inv_ne_zero hc) f] with ξ h₁ h₂
  rw [h₁, h₂]

@[simp]
theorem lpDilate_one (n : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    lpDilate n one_ne_zero f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpDilate one_ne_zero f] with ξ hξ
  simpa using hξ

/-- Composition of two `L²` dilations multiplies their scaling factors. -/
theorem lpDilate_comp_lpDilate {n : ℕ} {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    lpDilate n hc₁ (lpDilate n hc₂ f) = lpDilate n (mul_ne_zero hc₂ hc₁) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpDilate hc₁ (lpDilate n hc₂ f),
    (Measure.quasiMeasurePreserving_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
      hc₁).ae_eq_comp (coeFn_lpDilate hc₂ f),
    coeFn_lpDilate (mul_ne_zero hc₂ hc₁) f] with ξ h₁ h₂ h₃
  rw [h₁]
  simp only [Function.comp_apply] at h₂
  rw [h₂, h₃, smul_smul]

/-- Rescaling by `c ≠ 0` scales the `L²` norm by `|c| ^ (-n / 2)`. -/
theorem norm_lpDilate (n : ℕ) {c : ℝ} (hc : c ≠ 0)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖lpDilate n hc f‖ = |c| ^ (-(n : ℝ) / 2) * ‖f‖ := by
  have hpow : |c⁻¹| ^ ((n : ℝ) / 2) = |c| ^ (-(n : ℝ) / 2) := by
    rw [abs_inv, Real.inv_rpow (abs_nonneg c), ← Real.rpow_neg (abs_nonneg c), neg_div]
  have he := Measure.eLpNorm_comp_inv_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (inv_ne_zero hc) 2
  simp only [inv_inv, finrank_euclideanSpace_fin, ENNReal.toReal_ofNat] at he
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_lpDilate hc f), he,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hpow]

/-- Rescaling by `c ≠ 0` scales the `L²` inner product by `|c| ^ (-n)`. -/
theorem inner_lpDilate (n : ℕ) {c : ℝ} (hc : c ≠ 0)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ (lpDilate n hc f) (lpDilate n hc g) =
      ((|c| ^ (-(n : ℝ)) : ℝ) : ℂ) * inner ℂ f g := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ ξ, inner ℂ ((lpDilate n hc f : EuclideanSpace ℝ (Fin n) → ℂ) ξ)
      ((lpDilate n hc g : EuclideanSpace ℝ (Fin n) → ℂ) ξ) =
      ∫ ξ, inner ℂ (f (c • ξ)) (g (c • ξ)) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpDilate hc f, coeFn_lpDilate hc g] with ξ hf hg
    rw [hf, hg]
  rw [h1, Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun x ↦ inner ℂ (f x) (g x)) c, finrank_euclideanSpace_fin, abs_inv, abs_pow,
    ← Real.rpow_natCast, ← Real.rpow_neg (abs_nonneg c), Complex.real_smul]

/-- The angular-frequency Fourier transform on `L²(ℝⁿ; ℂ)`, sending `f` to
`ξ ↦ (𝓕 f) ((2 * π)⁻¹ • ξ)`. -/
def angularFourier (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).toContinuousLinearEquiv.trans
    (lpDilate n (inv_ne_zero Real.two_pi_pos.ne'))

theorem angularFourier_def (n : ℕ) :
    angularFourier n =
      (MeasureTheory.Lp.fourierTransformₗᵢ
        (EuclideanSpace ℝ (Fin n)) ℂ).toContinuousLinearEquiv.trans
        (lpDilate n (inv_ne_zero Real.two_pi_pos.ne')) := by rfl

theorem angularFourier_apply (n : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    angularFourier n f = lpDilate n (inv_ne_zero Real.two_pi_pos.ne') (𝓕 f) := by rfl

theorem angularFourier_symm_apply (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (angularFourier n).symm g = 𝓕⁻ (lpDilate n Real.two_pi_pos.ne' g) := by
  have h : (lpDilate n (inv_ne_zero Real.two_pi_pos.ne')).symm g =
      lpDilate n Real.two_pi_pos.ne' g := by
    rw [lpDilate_symm]
    refine Lp.ext ?_
    filter_upwards [coeFn_lpDilate (inv_ne_zero (inv_ne_zero Real.two_pi_pos.ne')) g,
      coeFn_lpDilate Real.two_pi_pos.ne' g] with ξ h₁ h₂
    rw [h₁, h₂, inv_inv]
  change 𝓕⁻ ((lpDilate n (inv_ne_zero Real.two_pi_pos.ne')).symm g) = _
  rw [h]

/-- Plancherel's theorem for `angularFourier`: `‖angularFourier n f‖ = (2π) ^ (n / 2) * ‖f‖`. -/
theorem norm_angularFourier (n : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖angularFourier n f‖ = (2 * π) ^ ((n : ℝ) / 2) * ‖f‖ := by
  rw [angularFourier_apply, norm_lpDilate, abs_inv, abs_of_pos Real.two_pi_pos,
    Real.inv_rpow Real.two_pi_pos.le, neg_div, Real.rpow_neg Real.two_pi_pos.le, inv_inv,
    MeasureTheory.Lp.norm_fourier_eq]

/-- Plancherel's theorem for `(angularFourier n).symm`:
`‖(angularFourier n).symm g‖ = (2π) ^ (-n / 2) * ‖g‖`. -/
theorem norm_angularFourier_symm (n : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖(angularFourier n).symm g‖ = (2 * π) ^ (-(n : ℝ) / 2) * ‖g‖ := by
  have h := norm_angularFourier n ((angularFourier n).symm g)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  calc ‖(angularFourier n).symm g‖
      = (2 * π) ^ (-(n : ℝ) / 2) *
          ((2 * π) ^ ((n : ℝ) / 2) * ‖(angularFourier n).symm g‖) := by
        rw [← mul_assoc, neg_div, ← Real.rpow_add Real.two_pi_pos, neg_add_cancel, Real.rpow_zero,
          one_mul]
    _ = (2 * π) ^ (-(n : ℝ) / 2) * ‖g‖ := by rw [← h]

/-- Plancherel's identity in integral form for `angularFourier`. -/
theorem integral_norm_sq_angularFourier (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫ ξ, ‖(angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 =
      (2 * π) ^ n * ∫ x, ‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ^ 2 := by
  rw [MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    norm_angularFourier, mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.two_pi_pos.le,
    show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) by norm_num, Real.rpow_natCast]

/-- `L²` Plancherel distance to a target spectrum `(angularFourier n).symm g`. -/
theorem norm_sub_angularFourier_symm (n : ℕ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖f - (angularFourier n).symm g‖ = (2 * π) ^ (-(n : ℝ) / 2) * ‖angularFourier n f - g‖ := by
  have hsub : f - (angularFourier n).symm g = (angularFourier n).symm (angularFourier n f - g) := by
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  rw [hsub, norm_angularFourier_symm]

/-- Squared `L²` distance `‖f - (angularFourier n).symm g‖²` in angular frequency. -/
theorem norm_sub_angularFourier_symm_sq (n : ℕ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖f - (angularFourier n).symm g‖ ^ 2 =
      (2 * π) ^ (-(n : ℝ)) *
        ∫ ξ, ‖(angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
          (g : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
  have hsq : ∫ ξ, ‖(angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
      (g : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 = ‖angularFourier n f - g‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (angularFourier n f) g] with ξ hξ
    rw [hξ, Pi.sub_apply]
  rw [hsq, norm_sub_angularFourier_symm, mul_pow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul Real.two_pi_pos.le]
  congr 2; push_cast; ring

/-- `L²` distance `‖f - (angularFourier n).symm g‖` in angular frequency without squares. -/
theorem norm_sub_angularFourier_symm_eq (n : ℕ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖f - (angularFourier n).symm g‖ =
      (2 * π) ^ (-(n : ℝ) / 2) *
        Real.sqrt (∫ ξ, ‖(angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ -
          (g : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) := by
  have hsqrt : ‖f - (angularFourier n).symm g‖ =
      Real.sqrt (‖f - (angularFourier n).symm g‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  rw [hsqrt, norm_sub_angularFourier_symm_sq, Real.sqrt_mul (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul Real.two_pi_pos.le]
  congr 2; ring

/-- Polarization form of Plancherel's identity for `angularFourier`. -/
theorem inner_angularFourier (n : ℕ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ (angularFourier n f) (angularFourier n g) = ((2 * π) ^ n : ℂ) * inner ℂ f g := by
  rw [angularFourier_apply, angularFourier_apply, inner_lpDilate,
    MeasureTheory.Lp.inner_fourier_eq, abs_inv, abs_of_pos Real.two_pi_pos,
    Real.inv_rpow Real.two_pi_pos.le, Real.rpow_neg Real.two_pi_pos.le, inv_inv,
    Real.rpow_natCast]
  norm_cast

/-- Polarization form of Plancherel's identity for `(angularFourier n).symm`. -/
theorem inner_angularFourier_symm (n : ℕ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ ((angularFourier n).symm f) ((angularFourier n).symm g) =
      (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) * inner ℂ f g := by
  have h := inner_angularFourier n ((angularFourier n).symm f) ((angularFourier n).symm g)
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  have hne : ((2 * π) ^ n : ℂ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne')
  calc inner ℂ ((angularFourier n).symm f) ((angularFourier n).symm g)
      = (((2 * π) ^ n : ℂ)⁻¹) *
          (((2 * π) ^ n : ℂ) *
            inner ℂ ((angularFourier n).symm f) ((angularFourier n).symm g)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) * inner ℂ f g := by
        rw [← h]; congr 1
        rw [Real.rpow_neg Real.two_pi_pos.le, Real.rpow_natCast]; push_cast; rfl

/-- Explicit Fourier integral in angular frequency:
`∫ x, exp (-i ⟪x, ξ⟫) * f x dx`. -/
def angularFourierIntegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * f x

theorem angularFourierIntegral_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourierIntegral f ξ = ∫ x, Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * f x := by rfl

/-- Pointwise relation between `angularFourierIntegral f ξ` and Mathlib's `𝓕 f ((2 * π)⁻¹ • ξ)`. -/
theorem angularFourierIntegral_eq_fourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourierIntegral f ξ = 𝓕 f ((2 * π)⁻¹ • ξ) := by
  simpa only [angularFourierIntegral_def, smul_eq_mul] using
    TauCeti.integral_exp_smul_eq_fourier f ξ

/-- On `L¹ ∩ L²`, `angularFourier` agrees almost everywhere with `angularFourierIntegral`. -/
theorem coeFn_angularFourier_of_integrable {n : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume) :
    (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      angularFourierIntegral (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hf2 : MemLp (f : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume := Lp.memLp f
  have hFour : ((𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
    have h := hf.coeFn_fourier_toLp hf2
    rwa [Lp.toLp_coeFn f hf2] at h
  have hqmp := Measure.quasiMeasurePreserving_smul
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (inv_ne_zero Real.two_pi_pos.ne')
  filter_upwards [coeFn_lpDilate (inv_ne_zero Real.two_pi_pos.ne') (𝓕 f),
    hqmp.ae_eq_comp hFour] with ξ h₁ h₂
  rw [angularFourier_apply, h₁]
  simp only [Function.comp_apply] at h₂
  rw [h₂, ← angularFourierIntegral_eq_fourier]

/-- On `L¹ ∩ L²`, the `L²` class `hf₂.toLp f` has `angularFourier` equal a.e. to
`angularFourierIntegral f`. -/
theorem coeFn_angularFourier_toLp_of_integrable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (angularFourier n (hf₂.toLp f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      angularFourierIntegral f := by
  have hf_lp : Integrable ((hf₂.toLp f : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) volume :=
    hf₁.congr hf₂.coeFn_toLp.symm
  filter_upwards [coeFn_angularFourier_of_integrable hf_lp] with ξ hξ
  rw [hξ, angularFourierIntegral_def, angularFourierIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [hx]

/-- The `L^∞` bound `‖angularFourierIntegral f ξ‖ ≤ ∫ x, ‖f x‖` for integrable `f`. -/
theorem norm_angularFourierIntegral_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f volume) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖angularFourierIntegral f ξ‖ ≤ ∫ x, ‖f x‖ := by
  rw [angularFourierIntegral_def]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ hf.norm fun x ↦ ?_)
  · simpa only [smul_eq_mul] using (TauCeti.integrable_exp_neg_inner_smul hf ξ).norm
  · rw [norm_mul, show -((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- For integrable `f`, `angularFourierIntegral f` is continuous. -/
theorem continuous_angularFourierIntegral {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f volume) : Continuous (angularFourierIntegral f) := by
  have hfun : angularFourierIntegral f = fun ξ ↦ 𝓕 f ((2 * π)⁻¹ • ξ) :=
    funext (angularFourierIntegral_eq_fourier f)
  rw [hfun]
  exact hf.continuous_fourier.comp (continuous_const_smul _)

/-! ### Weighted $L^{1,1}$ space and Ikehata's initial-data decomposition -/

/-- The weighted `L^{1,1}(ℝⁿ)` norm `∫ (1 + ‖x‖) ‖f x‖ dx`. -/
def weightedL1Norm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∫ x, (1 + ‖x‖) * ‖f x‖

theorem weightedL1Norm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedL1Norm f = ∫ x, (1 + ‖x‖) * ‖f x‖ := by rfl

/-- Nonnegativity of `weightedL1Norm f`. -/
theorem weightedL1Norm_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ weightedL1Norm f :=
  integral_nonneg fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _)

/-- An a.e. strongly measurable function with finite weighted `L^{1,1}` integral is integrable. -/
theorem integrable_of_integrable_weightedL1 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf : Integrable (fun x ↦ (1 + ‖x‖) * ‖f x‖) volume) : Integrable f volume :=
  hf.mono' hf_meas <| Filter.Eventually.of_forall fun x ↦
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg x])

/-- The `L¹` norm of a weighted `L^{1,1}` function is bounded by its `L^{1,1}` norm. -/
theorem integral_norm_le_weightedL1Norm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf : Integrable (fun x ↦ (1 + ‖x‖) * ‖f x‖) volume) :
    ∫ x, ‖f x‖ ≤ weightedL1Norm f :=
  integral_mono (integrable_of_integrable_weightedL1 hf_meas hf).norm hf fun x ↦
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg x])

/-- The total spatial mass `P₁ := ∫ u₁(x) dx` of the initial velocity `u₁`. -/
def dataMass {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) : ℂ := ∫ x, u₁ x

theorem dataMass_def {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) : dataMass u₁ = ∫ x, u₁ x := by
  rfl

/-- The cosine remainder `A₁(ξ) := ∫ (cos ⟪x, ξ⟫ - 1) u₁(x) dx` in Ikehata's decomposition. -/
def cosRemainder {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x, ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * u₁ x

theorem cosRemainder_def {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    cosRemainder u₁ ξ = ∫ x, ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * u₁ x := by rfl

/-- The sine remainder `B₁(ξ) := ∫ sin ⟪x, ξ⟫ u₁(x) dx` in Ikehata's decomposition. -/
def sinRemainder {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x, (Real.sin ⟪x, ξ⟫_ℝ : ℂ) * u₁ x

theorem sinRemainder_def {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    sinRemainder u₁ ξ = ∫ x, (Real.sin ⟪x, ξ⟫_ℝ : ℂ) * u₁ x := by rfl

/-- `‖dataMass u₁‖ ≤ weightedL1Norm u₁` whenever `(1 + ‖x‖) ‖u₁ x‖` is integrable. -/
theorem norm_dataMass_le_weightedL1 {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu₁ : Integrable (fun x ↦ (1 + ‖x‖) * ‖u₁ x‖) volume) :
    ‖dataMass u₁‖ ≤ weightedL1Norm u₁ := by
  by_cases h_int : Integrable u₁ volume
  · exact (norm_integral_le_integral_norm u₁).trans
      (integral_norm_le_weightedL1Norm h_int.aestronglyMeasurable hu₁)
  · rw [dataMass_def, integral_undef h_int, norm_zero]
    exact weightedL1Norm_nonneg u₁

private theorem integrable_cosRemainder_integrand {n : ℕ}
    {u₁ : EuclideanSpace ℝ (Fin n) → ℂ} (hu₁ : Integrable u₁ volume)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * u₁ x) volume := by
  refine (hu₁.norm.const_mul 2).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp ((Real.continuous_cos.comp
      (continuous_id.inner continuous_const)).sub continuous_const)).aestronglyMeasurable).mul
      hu₁.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcos : |Real.cos ⟪x, ξ⟫_ℝ - 1| ≤ 2 := abs_le.2
      ⟨by linarith [Real.neg_one_le_cos ⟪x, ξ⟫_ℝ], by linarith [Real.cos_le_one ⟪x, ξ⟫_ℝ]⟩
    exact mul_le_mul_of_nonneg_right hcos (norm_nonneg _)

private theorem integrable_sinRemainder_integrand {n : ℕ}
    {u₁ : EuclideanSpace ℝ (Fin n) → ℂ} (hu₁ : Integrable u₁ volume)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ (Real.sin ⟪x, ξ⟫_ℝ : ℂ) * u₁ x) volume := by
  refine hu₁.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable).mul hu₁.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

private theorem exp_neg_inner_mul_I (θ : ℝ) :
    Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  have h := Complex.exp_mul_I (-(θ : ℂ))
  simp only [neg_mul] at h
  rw [h, Complex.cos_neg, Complex.sin_neg]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- **Ikehata's initial-data decomposition**: for `u₁ ∈ L¹(ℝⁿ)`,
`angularFourierIntegral u₁ ξ = dataMass u₁ + (cosRemainder u₁ ξ - i * sinRemainder u₁ ξ)`. -/
theorem angularFourierIntegral_eq_dataMass_add {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu₁ : Integrable u₁ volume) (ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourierIntegral u₁ ξ =
      dataMass u₁ + (cosRemainder u₁ ξ - Complex.I * sinRemainder u₁ ξ) := by
  have hcos := integrable_cosRemainder_integrand hu₁ ξ
  have hsin := integrable_sinRemainder_integrand hu₁ ξ
  calc angularFourierIntegral u₁ ξ
      = ∫ x, u₁ x + (((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * u₁ x -
          Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * u₁ x)) := by
        rw [angularFourierIntegral_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [exp_neg_inner_mul_I]; push_cast; ring
    _ = (∫ x, u₁ x) + ∫ x, ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * u₁ x -
          Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * u₁ x) :=
        integral_add hu₁ (hcos.sub (hsin.const_mul Complex.I))
    _ = dataMass u₁ + (cosRemainder u₁ ξ - Complex.I * sinRemainder u₁ ξ) := by
        rw [integral_sub hcos (hsin.const_mul Complex.I), integral_const_mul]; rfl

/-- **Low-frequency remainder estimate**: for `u₁ ∈ L^{1,1}(ℝⁿ)`,
`‖cosRemainder u₁ ξ - i * sinRemainder u₁ ξ‖ ≤ weightedL1Norm u₁ * ‖ξ‖`. -/
theorem norm_cosRemainder_sub_I_mul_sinRemainder_le {n : ℕ}
    {u₁ : EuclideanSpace ℝ (Fin n) → ℂ} (hu₁_meas : AEStronglyMeasurable u₁ volume)
    (hu₁ : Integrable (fun x ↦ (1 + ‖x‖) * ‖u₁ x‖) volume)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖cosRemainder u₁ ξ - Complex.I * sinRemainder u₁ ξ‖ ≤ weightedL1Norm u₁ * ‖ξ‖ := by
  have hu₁_int : Integrable u₁ volume := integrable_of_integrable_weightedL1 hu₁_meas hu₁
  have hcos := integrable_cosRemainder_integrand hu₁_int ξ
  have hsin := integrable_sinRemainder_integrand hu₁_int ξ
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * u₁ x -
          Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * u₁ x)‖ ≤ (1 + ‖x‖) * ‖u₁ x‖ * ‖ξ‖ := fun x ↦ by
    have hfac : ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * u₁ x -
          Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * u₁ x) =
        (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) * u₁ x := by
      rw [exp_neg_inner_mul_I]; push_cast; ring
    have hexp_bound : ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1‖ ≤ |⟪x, ξ⟫_ℝ| := by
      have hsq : ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1‖ ^ 2 ≤ ⟪x, ξ⟫_ℝ ^ 2 := by
        have hid : Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1 =
            ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) +
              ((-Real.sin ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
          rw [exp_neg_inner_mul_I]; push_cast; ring
        rw [hid, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
        have hhalf : (Real.cos ⟪x, ξ⟫_ℝ - 1) ^ 2 + (-Real.sin ⟪x, ξ⟫_ℝ) ^ 2 =
            (2 * Real.sin (⟪x, ξ⟫_ℝ / 2)) ^ 2 := by
          have hcos2 : Real.cos ⟪x, ξ⟫_ℝ = 1 - 2 * Real.sin (⟪x, ξ⟫_ℝ / 2) ^ 2 := by
            have := Real.cos_two_mul (⟪x, ξ⟫_ℝ / 2)
            rw [mul_div_cancel₀ _ two_ne_zero] at this
            linarith [Real.cos_sq_add_sin_sq (⟪x, ξ⟫_ℝ / 2)]
          have hsin2 : Real.sin ⟪x, ξ⟫_ℝ =
              2 * Real.sin (⟪x, ξ⟫_ℝ / 2) * Real.cos (⟪x, ξ⟫_ℝ / 2) := by
            have := Real.sin_two_mul (⟪x, ξ⟫_ℝ / 2)
            rwa [mul_div_cancel₀ _ two_ne_zero] at this
          rw [hcos2, hsin2]
          have hcs := Real.cos_sq_add_sin_sq (⟪x, ξ⟫_ℝ / 2)
          nlinarith [sq (Real.sin (⟪x, ξ⟫_ℝ / 2))]
        rw [hhalf, mul_pow]
        have hsin : |Real.sin (⟪x, ξ⟫_ℝ / 2)| ≤ |⟪x, ξ⟫_ℝ / 2| := Real.abs_sin_le_abs
        have hsin_sq : Real.sin (⟪x, ξ⟫_ℝ / 2) ^ 2 ≤ (⟪x, ξ⟫_ℝ / 2) ^ 2 := by
          rw [← sq_abs, ← sq_abs (⟪x, ξ⟫_ℝ / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
        linarith
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq_eq_abs _)
    rw [hfac, norm_mul]
    calc ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1‖ * ‖u₁ x‖
        ≤ |⟪x, ξ⟫_ℝ| * ‖u₁ x‖ := mul_le_mul_of_nonneg_right hexp_bound (norm_nonneg _)
      _ ≤ (‖x‖ * ‖ξ‖) * ‖u₁ x‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x ξ) (norm_nonneg _)
      _ = ‖x‖ * ‖u₁ x‖ * ‖ξ‖ := by ring
      _ ≤ (1 + ‖x‖) * ‖u₁ x‖ * ‖ξ‖ := by gcongr; linarith
  calc ‖cosRemainder u₁ ξ - Complex.I * sinRemainder u₁ ξ‖
      = ‖∫ x, ((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * u₁ x -
          Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * u₁ x)‖ := by
        rw [cosRemainder_def, sinRemainder_def, ← integral_const_mul,
          ← integral_sub hcos (hsin.const_mul Complex.I)]
    _ ≤ ∫ x, ‖((Real.cos ⟪x, ξ⟫_ℝ - 1 : ℝ) : ℂ) * u₁ x -
          Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ : ℂ) * u₁ x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (1 + ‖x‖) * ‖u₁ x‖ * ‖ξ‖ :=
        integral_mono (hcos.sub (hsin.const_mul Complex.I)).norm (hu₁.mul_const ‖ξ‖) hpt
    _ = weightedL1Norm u₁ * ‖ξ‖ := by rw [integral_mul_const, weightedL1Norm_def]

/-! ### Bounded `L²` Fourier multipliers in angular frequency -/

/-- The `L²` Fourier multiplier in angular frequency associated to an `L^∞` symbol `m`. -/
def angularMultiplierLp {n : ℕ}
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((angularFourier n).symm : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ∘L
    MeasureTheory.Lp.multiplicationOperator m ∘L
    (angularFourier n : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))

@[simp]
theorem angularFourier_angularMultiplierLp {n : ℕ}
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    angularFourier n (angularMultiplierLp m f) = m • angularFourier n f := by
  simp only [angularMultiplierLp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, MeasureTheory.Lp.multiplicationOperator_apply]

/-- Pointwise almost-everywhere action of `angularMultiplierLp m f` in angular frequency. -/
theorem coeFn_angularFourier_angularMultiplierLp {n : ℕ}
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (angularFourier n (angularMultiplierLp m f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  rw [angularFourier_angularMultiplierLp]
  filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := 2) m (angularFourier n f)] with ξ hξ
  simpa only [Pi.smul_apply', smul_eq_mul] using hξ

/-- Pointwise `L²` norm bound `‖angularMultiplierLp m f‖ ≤ ‖m‖ * ‖f‖`. -/
theorem norm_angularMultiplierLp_apply_le {n : ℕ}
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖angularMultiplierLp m f‖ ≤ ‖m‖ * ‖f‖ := by
  have h : ‖angularFourier n (angularMultiplierLp m f)‖ ≤ ‖m‖ * ‖angularFourier n f‖ := by
    rw [angularFourier_angularMultiplierLp]
    exact Lp.norm_smul_le m (angularFourier n f)
  rw [norm_angularFourier, norm_angularFourier] at h
  rw [mul_left_comm] at h
  exact le_of_mul_le_mul_left h (Real.rpow_pos_of_pos Real.two_pi_pos _)

/-- Operator norm bound `‖angularMultiplierLp m‖ ≤ ‖m‖`. -/
theorem norm_angularMultiplierLp_le {n : ℕ}
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖angularMultiplierLp m‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) (norm_angularMultiplierLp_apply_le m)

/-- The `L²` Fourier multiplier in angular frequency built from a pointwise bounded measurable
function `m`. -/
def angularMultiplier {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  angularMultiplierLp ((memLp_top_of_bound hm C (Filter.Eventually.of_forall hC)).toLp m)

theorem angularMultiplier_def {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C) :
    angularMultiplier m hm hC =
      angularMultiplierLp ((memLp_top_of_bound hm C (Filter.Eventually.of_forall hC)).toLp m) := by
  rfl

/-- An angular-frequency `L²` multiplier acts pointwise a.e. on `angularFourier` by `m`. -/
theorem coeFn_angularFourier_angularMultiplier {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (angularFourier n (angularMultiplier m hm hC f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  have hmLp := memLp_top_of_bound hm C (Filter.Eventually.of_forall hC)
  filter_upwards [coeFn_angularFourier_angularMultiplierLp (hmLp.toLp m) f,
    hmLp.coeFn_toLp] with ξ h₁ h₂
  rw [angularMultiplier_def, h₁, h₂]

/-- Pointwise `L²` norm bound `‖angularMultiplier m hm hC f‖ ≤ C * ‖f‖`. -/
theorem norm_angularMultiplier_apply_le {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖angularMultiplier m hm hC f‖ ≤ C * ‖f‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg (m 0)).trans (hC 0)
  have hmLp := memLp_top_of_bound hm C (Filter.Eventually.of_forall hC)
  have hnorm : ‖hmLp.toLp m‖ ≤ C := by
    refine Lp.norm_top_le_of_ae_bound hC0 ?_
    filter_upwards [hmLp.coeFn_toLp] with ξ hξ
    rw [hξ]; exact hC ξ
  exact (norm_angularMultiplierLp_apply_le _ f).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- Operator norm bound `‖angularMultiplier m hm hC‖ ≤ C`. -/
theorem norm_angularMultiplier_le {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C) :
    ‖angularMultiplier m hm hC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (m 0)).trans (hC 0))
    (norm_angularMultiplier_apply_le m hm hC)

/-- Two bounded measurable symbols equal almost everywhere define the same angular multiplier. -/
theorem angularMultiplier_congr_ae {n : ℕ} {m₁ m₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hm₁ : AEStronglyMeasurable m₁ volume) {C₁ : ℝ} (hC₁ : ∀ ξ, ‖m₁ ξ‖ ≤ C₁)
    (hm₂ : AEStronglyMeasurable m₂ volume) {C₂ : ℝ} (hC₂ : ∀ ξ, ‖m₂ ξ‖ ≤ C₂)
    (h : m₁ =ᵐ[volume] m₂) :
    angularMultiplier m₁ hm₁ hC₁ = angularMultiplier m₂ hm₂ hC₂ := by
  ext1 f
  refine (angularFourier n).injective (Lp.ext ?_)
  filter_upwards [coeFn_angularFourier_angularMultiplier m₁ hm₁ hC₁ f,
    coeFn_angularFourier_angularMultiplier m₂ hm₂ hC₂ f, h] with ξ h₁ h₂ hξ
  rw [h₁, h₂, hξ]

/-- Inner product pairing with an angular-frequency multiplier on the Fourier side. -/
theorem inner_angularMultiplier {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    inner ℂ f (angularMultiplier m hm hC g) =
      (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) *
        ∫ ξ, m ξ * inner ℂ ((angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ)
          ((angularFourier n g : EuclideanSpace ℝ (Fin n) → ℂ) ξ) := by
  have h := inner_angularFourier n f (angularMultiplier m hm hC g)
  have hne : ((2 * π) ^ n : ℂ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne')
  have hinv : inner ℂ f (angularMultiplier m hm hC g) =
      (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) *
        inner ℂ (angularFourier n f) (angularFourier n (angularMultiplier m hm hC g)) := by
    rw [h, ← mul_assoc, Real.rpow_neg Real.two_pi_pos.le, Real.rpow_natCast]
    push_cast
    rw [inv_mul_cancel₀ hne, one_mul]
  rw [hinv, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_angularFourier_angularMultiplier m hm hC g] with ξ hξ
  rw [hξ, ← smul_eq_mul (m ξ), inner_smul_right]

/-! ### Bessel-potential $H¹$ and $H²$ characterizations and the Laplacian -/

/-- Canonical embedding `H¹(ℝⁿ) → L²(ℝⁿ)`. -/
def h1ToLp (n : ℕ) :
    H^{1}(EuclideanSpace ℝ (Fin n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (BesselPotentialSpace.toLpₗᵢ
    (EuclideanSpace ℝ (Fin n)) ℂ 0 2).toLinearIsometry.toContinuousLinearMap.comp
    (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1))

theorem h1ToLp_def (n : ℕ) :
    h1ToLp n =
      (BesselPotentialSpace.toLpₗᵢ
        (EuclideanSpace ℝ (Fin n)) ℂ 0 2).toLinearIsometry.toContinuousLinearMap.comp
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1)) := by rfl

@[simp]
theorem toTemperedDistribution_h1ToLp (n : ℕ) (u : H^{1}(EuclideanSpace ℝ (Fin n))) :
    ((h1ToLp n u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = u.toDistr := by
  rw [h1ToLp_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply]
  have hv := (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1) u).bessel_toDistr_eq_toLp
  simpa only [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply,
    BesselPotentialSpace.toDistr_inclusion] using hv.symm

/-- Injectivity of the canonical embedding `h1ToLp n : H¹(ℝⁿ) → L²(ℝⁿ)`. -/
theorem h1ToLp_injective (n : ℕ) : Function.Injective (h1ToLp n) := by
  intro u v huv
  refine BesselPotentialSpace.ext ?_
  rw [← toTemperedDistribution_h1ToLp n u, ← toTemperedDistribution_h1ToLp n v, huv]

/-- Norm contraction `‖h1ToLp n u‖ ≤ ‖u‖` for the embedding `H¹(ℝⁿ) → L²(ℝⁿ)`. -/
theorem norm_h1ToLp_apply_le (n : ℕ) (u : H^{1}(EuclideanSpace ℝ (Fin n))) :
    ‖h1ToLp n u‖ ≤ ‖u‖ := by
  rw [h1ToLp_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
  exact BesselPotentialSpace.norm_inclusion_apply_le _ u

/-- Canonical inclusion `H²(ℝⁿ) → H¹(ℝⁿ)`. -/
def h2ToH1 (n : ℕ) : H^{2}(EuclideanSpace ℝ (Fin n)) →L[ℂ] H^{1}(EuclideanSpace ℝ (Fin n)) :=
  BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)

theorem h2ToH1_def (n : ℕ) :
    h2ToH1 n = BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2) := by rfl

@[simp]
theorem toDistr_h2ToH1 (n : ℕ) (u : H^{2}(EuclideanSpace ℝ (Fin n))) :
    (h2ToH1 n u).toDistr = u.toDistr :=
  BesselPotentialSpace.toDistr_inclusion _ u

/-- Injectivity of `h2ToH1 n : H²(ℝⁿ) → H¹(ℝⁿ)`. -/
theorem h2ToH1_injective (n : ℕ) : Function.Injective (h2ToH1 n) :=
  fun _ _ huv ↦ BesselPotentialSpace.ext (by simpa using congrArg BesselPotentialSpace.toDistr huv)

/-- Norm contraction `‖h2ToH1 n u‖ ≤ ‖u‖` for the inclusion `H²(ℝⁿ) → H¹(ℝⁿ)`. -/
theorem norm_h2ToH1_apply_le (n : ℕ) (u : H^{2}(EuclideanSpace ℝ (Fin n))) :
    ‖h2ToH1 n u‖ ≤ ‖u‖ :=
  BesselPotentialSpace.norm_inclusion_apply_le _ u

/-- Canonical embedding `H²(ℝⁿ) → L²(ℝⁿ)`. -/
def h2ToLp (n : ℕ) :
    H^{2}(EuclideanSpace ℝ (Fin n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (h1ToLp n).comp (h2ToH1 n)

theorem h2ToLp_def (n : ℕ) : h2ToLp n = (h1ToLp n).comp (h2ToH1 n) := by rfl

@[simp]
theorem h1ToLp_h2ToH1 (n : ℕ) (u : H^{2}(EuclideanSpace ℝ (Fin n))) :
    h1ToLp n (h2ToH1 n u) = h2ToLp n u := by rfl

@[simp]
theorem toTemperedDistribution_h2ToLp (n : ℕ) (u : H^{2}(EuclideanSpace ℝ (Fin n))) :
    ((h2ToLp n u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = u.toDistr := by
  rw [h2ToLp_def, ContinuousLinearMap.comp_apply, toTemperedDistribution_h1ToLp, toDistr_h2ToH1]

/-- Injectivity of `h2ToLp n : H²(ℝⁿ) → L²(ℝⁿ)`. -/
theorem h2ToLp_injective (n : ℕ) : Function.Injective (h2ToLp n) :=
  (h1ToLp_injective n).comp (h2ToH1_injective n)

/-- Norm contraction `‖h2ToLp n u‖ ≤ ‖u‖` for the embedding `H²(ℝⁿ) → L²(ℝⁿ)`. -/
theorem norm_h2ToLp_apply_le (n : ℕ) (u : H^{2}(EuclideanSpace ℝ (Fin n))) :
    ‖h2ToLp n u‖ ≤ ‖u‖ :=
  (norm_h1ToLp_apply_le n _).trans (norm_h2ToH1_apply_le n u)

private theorem coeFn_lpDilate_fourier_toLp_of_nonneg {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n)))
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = u.toDistr) :
    (lpDilate n (inv_ne_zero Real.two_pi_pos.ne') (𝓕 u.toLp) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  let E := EuclideanSpace ℝ (Fin n)
  let wneg : E → ℂ := fun η ↦ (((1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  have hwneg_tg : wneg.HasTemperateGrowth := by fun_prop
  have hwneg_bnd : ∀ η : E, ‖wneg η‖ ≤ 1 := fun η ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖η‖])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hs) zero_le_two)
  have hwneg_mem : MemLp wneg ∞ (volume : Measure E) :=
    memLp_top_of_bound (μ := (volume : Measure E))
      hwneg_tg.1.continuous.aestronglyMeasurable 1 (Filter.Eventually.of_forall hwneg_bnd)
  have hFour : ((𝓕 f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ wneg
        ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    have hb : (f : 𝓢'(E, ℂ)) = TemperedDistribution.besselPotential E ℂ (-s) u.toLp := by
      rw [hf, u.besselPotential_neg_toLp_eq]
    have hb' := congrArg (𝓕 : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)) hb
    rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
      MeasureTheory.Lp.fourier_toTemperedDistribution_eq] at hb'
    refine hb'.trans ?_; simp [wneg, neg_div]
  have hg_eq : hwneg_mem.toLp wneg • 𝓕 u.toLp = 𝓕 f := by
    refine LinearMap.ker_eq_bot.mp (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure E)) (p := 2)) ?_
    ext φ
    simp only [ContinuousLinearMap.coe_coe, MeasureTheory.Lp.toTemperedDistributionCLM_apply]
    rw [hFour, MeasureTheory.Lp.smulLeftCLM_toTemperedDistribution_apply hwneg_tg,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := 2) (hwneg_mem.toLp wneg) (𝓕 u.toLp),
      hwneg_mem.coeFn_toLp] with η h₁ h₂
    rw [h₁, Pi.smul_apply', h₂]
  have hae_eta : ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun η ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((𝓕 f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) η := by
    filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := 2) (hwneg_mem.toLp wneg) (𝓕 u.toLp),
      hwneg_mem.coeFn_toLp] with η h₁ h₂
    have hη : ((𝓕 f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) η =
        wneg η * ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) η := by
      rw [← hg_eq, h₁, Pi.smul_apply', h₂, smul_eq_mul]
    rw [hη, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 1 + ‖η‖ ^ 2)]
    simp [neg_div]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E)
    (inv_ne_zero Real.two_pi_pos.ne')
  filter_upwards [coeFn_lpDilate (inv_ne_zero Real.two_pi_pos.ne') (𝓕 u.toLp),
    hqmp.ae_eq_comp hae_eta,
    coeFn_lpDilate (inv_ne_zero Real.two_pi_pos.ne') (𝓕 f)] with ξ h₁ h₂ h₃
  rw [h₁]; simp only [Function.comp_apply] at h₂; rw [h₂, angularFourier_apply, h₃]

private theorem memLp_angularFourier_of_nonneg {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n)))
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf : (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = u.toDistr) :
    MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let G := lpDilate n (inv_ne_zero Real.two_pi_pos.ne') (𝓕 u.toLp)
  have hG : MemLp (fun ξ ↦ (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (angularFourier n f : E → ℂ) ξ) 2 volume :=
    (Lp.memLp G).ae_eq (coeFn_lpDilate_fourier_toLp_of_nonneg hs u hf)
  have haes : AEStronglyMeasurable (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (angularFourier n f : E → ℂ) ξ) volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  refine hG.of_le_mul (c := (2 * π) ^ (s / 2 * 2)) haes (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hscale : 1 + ‖ξ‖ ^ 2 ≤ (2 * π) ^ 2 * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) := by
    have hpi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
    have hnorm : (2 * π) ^ 2 * ‖(2 * π)⁻¹ • ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos]; field_simp
    linarith [hnorm]
  have hrpow : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤
      (2 * π) ^ (s / 2 * 2) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) := by
    calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
        ≤ ((2 * π) ^ 2 * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2)) ^ (s / 2) :=
          Real.rpow_le_rpow (by positivity) hscale (by positivity)
      _ = ((2 * π) ^ 2) ^ (s / 2) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 * π) ^ (s / 2 * 2) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.two_pi_pos.le]
          congr 2; push_cast; ring
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖(angularFourier n f : E → ℂ) ξ‖
      ≤ ((2 * π) ^ (s / 2 * 2) * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2)) *
          ‖(angularFourier n f : E → ℂ) ξ‖ := mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)
    _ = (2 * π) ^ (s / 2 * 2) *
          ((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) * ‖(angularFourier n f : E → ℂ) ξ‖) := by ring

private theorem exists_besselPotentialSpace_of_memLp_angularFourier {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hf : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume) :
    ∃ u : H^{s}(EuclideanSpace ℝ (Fin n)), u.toDistr = (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g_ang : E → ℂ := fun ξ ↦
    (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (angularFourier n f : E → ℂ) ξ
  have haes : AEStronglyMeasurable g_ang volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.add
      ((continuous_const_smul _).norm.pow 2)).rpow_const
      fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  have hg_ang : MemLp g_ang 2 volume := by
    refine hf.of_le haes (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hle : 1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
      have h1 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos]
      have h2 : (2 * π)⁻¹ * ‖ξ‖ ≤ ‖ξ‖ := mul_le_of_le_one_left (norm_nonneg _) h1
      gcongr
    have hr : (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (s / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
      Real.rpow_le_rpow (by positivity) hle (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  let G : Lp ℂ 2 (volume : Measure E) := lpDilate n Real.two_pi_pos.ne' (hg_ang.toLp g_ang)
  have hG_ae : (G : E → ℂ) =ᵐ[volume]
      fun η ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        ((𝓕 f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) η := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E) Real.two_pi_pos.ne'
    have hback : (lpDilate n Real.two_pi_pos.ne' (angularFourier n f) : E → ℂ) =ᵐ[volume]
        ((𝓕 f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) := by
      have heq : lpDilate n Real.two_pi_pos.ne' (angularFourier n f) = 𝓕 f := by
        refine Lp.ext ?_
        filter_upwards [coeFn_lpDilate Real.two_pi_pos.ne' (angularFourier n f),
          hqmp.ae_eq_comp (coeFn_lpDilate (inv_ne_zero Real.two_pi_pos.ne') (𝓕 f))] with
          η h₁ h₂
        rw [h₁, angularFourier_apply]; simp only [Function.comp_apply] at h₂
        rw [h₂, inv_smul_smul₀ Real.two_pi_pos.ne']
      exact Filter.EventuallyEq.of_eq (congrArg (fun x : Lp ℂ 2 volume ↦ (x : E → ℂ)) heq)
    filter_upwards [coeFn_lpDilate Real.two_pi_pos.ne' (hg_ang.toLp g_ang),
      hqmp.ae_eq_comp hg_ang.coeFn_toLp,
      coeFn_lpDilate Real.two_pi_pos.ne' (angularFourier n f), hback] with η h₁ h₂ h₃ h₄
    rw [h₁]; simp only [Function.comp_apply, g_ang, inv_smul_smul₀ Real.two_pi_pos.ne'] at h₂
    rw [h₂, ← h₃, h₄]
  have hsmul : TemperedDistribution.smulLeftCLM ℂ
      (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 (f : 𝓢'(E, ℂ))) =
      (G : 𝓢'(E, ℂ)) := by
    have hw : (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply,
      MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
      MeasureTheory.Lp.toTemperedDistribution_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hG_ae] with η hη
    rw [SchwartzMap.smulLeftCLM_apply_apply hw, hη, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have hbes : TemperedDistribution.besselPotential E ℂ s (f : 𝓢'(E, ℂ)) =
      ((𝓕⁻ G : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    apply_fun (𝓕 : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)) using
      (FourierTransform.fourierEquiv ℂ 𝓢'(E, ℂ)).injective
    rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply, hsmul,
      MeasureTheory.Lp.fourier_toTemperedDistribution_eq, FourierTransform.fourier_fourierInv_eq]
  exact ⟨⟨(f : 𝓢'(E, ℂ)), 𝓕⁻ G, hbes⟩, rfl⟩

/-- Every element of `H¹(ℝⁿ)` has `(1 + ‖ξ‖ ^ 2) ^ (1 / 2) * angularFourier n (h1ToLp n u) ∈ L²`. -/
theorem memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 (n : ℕ)
    (u : H^{1}(EuclideanSpace ℝ (Fin n))) :
    MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (angularFourier n (h1ToLp n u) : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume :=
  memLp_angularFourier_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) u (toTemperedDistribution_h1ToLp n u)

/-- Conversely, an `L²` function whose angular Fourier transform has `(1 + ‖ξ‖ ^ 2) ^ (1 / 2)`
weight in `L²` belongs to `H¹(ℝⁿ)`. -/
theorem exists_H1_of_memLp_angularFourier {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hf : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume) :
    ∃ u : H^{1}(EuclideanSpace ℝ (Fin n)), h1ToLp n u = f := by
  obtain ⟨u, hu⟩ :=
    exists_besselPotentialSpace_of_memLp_angularFourier (by norm_num : (0 : ℝ) ≤ 1) f hf
  refine ⟨u, LinearMap.ker_eq_bot.mp
    (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)) ?_⟩
  simp only [ContinuousLinearMap.coe_coe, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    toTemperedDistribution_h1ToLp, hu]

/-- Characterization of the image of `h1ToLp n` via angular-frequency `L²` integrability. -/
theorem mem_range_h1ToLp_iff {n : ℕ} (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∃ u : H^{1}(EuclideanSpace ℝ (Fin n)), h1ToLp n u = f) ↔
      MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ memLp_one_add_norm_sq_rpow_half_angularFourier_of_H1 n u,
    exists_H1_of_memLp_angularFourier f⟩

/-- Every element of `H²(ℝⁿ)` has `(1 + ‖ξ‖ ^ 2) * angularFourier n (h2ToLp n u) ∈ L²`. -/
theorem memLp_one_add_norm_sq_angularFourier_of_H2 (n : ℕ)
    (u : H^{2}(EuclideanSpace ℝ (Fin n))) :
    MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      (angularFourier n (h2ToLp n u) : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume := by
  have h := memLp_angularFourier_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) u
    (toTemperedDistribution_h2ToLp n u)
  simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] using h

/-- Conversely, an `L²` function whose angular Fourier transform has `(1 + ‖ξ‖ ^ 2)` weight in
`L²` belongs to `H²(ℝⁿ)`. -/
theorem exists_H2_of_memLp_angularFourier {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hf : MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
      (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume) :
    ∃ u : H^{2}(EuclideanSpace ℝ (Fin n)), h2ToLp n u = f := by
  have hf' : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ) *
      (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume := by
    simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] using hf
  obtain ⟨u, hu⟩ :=
    exists_besselPotentialSpace_of_memLp_angularFourier (by norm_num : (0 : ℝ) ≤ 2) f hf'
  refine ⟨u, LinearMap.ker_eq_bot.mp
    (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)) ?_⟩
  simp only [ContinuousLinearMap.coe_coe, MeasureTheory.Lp.toTemperedDistributionCLM_apply,
    toTemperedDistribution_h2ToLp, hu]

/-- Characterization of the image of `h2ToLp n` via angular-frequency `L²` integrability. -/
theorem mem_range_h2ToLp_iff {n : ℕ} (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (∃ u : H^{2}(EuclideanSpace ℝ (Fin n)), h2ToLp n u = f) ↔
      MemLp (fun ξ ↦ ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (angularFourier n f : EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ memLp_one_add_norm_sq_angularFourier_of_H2 n u,
    exists_H2_of_memLp_angularFourier f⟩

private def laplacianSymbolH2 (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun η ↦ ((-(2 * π) ^ 2 * (‖η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ (-1 : ℝ)) : ℝ) : ℂ)

private theorem hasTemperateGrowth_laplacianSymbolH2 (n : ℕ) :
    (laplacianSymbolH2 n).HasTemperateGrowth := by unfold laplacianSymbolH2; fun_prop

private theorem norm_laplacianSymbolH2_le (n : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    ‖laplacianSymbolH2 n η‖ ≤ (2 * π) ^ 2 := by
  rw [laplacianSymbolH2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (by positivity), Real.rpow_neg_one, abs_of_nonneg (by positivity)]
  have hle : ‖η‖ ^ 2 * (1 + ‖η‖ ^ 2)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]; linarith
  exact mul_le_of_le_one_right (by positivity) hle

private theorem memLp_laplacianSymbolH2 (n : ℕ) : MemLp (laplacianSymbolH2 n) ∞ volume :=
  memLp_top_of_bound (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hasTemperateGrowth_laplacianSymbolH2 n).1.continuous.aestronglyMeasurable
    ((2 * π) ^ 2) (Filter.Eventually.of_forall (norm_laplacianSymbolH2_le n))

private def laplacianSymbolH2Lp (n : ℕ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_laplacianSymbolH2 n).toLp (laplacianSymbolH2 n)

private theorem coeFn_laplacianSymbolH2Lp (n : ℕ) :
    (laplacianSymbolH2Lp n : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] laplacianSymbolH2 n :=
  (memLp_laplacianSymbolH2 n).coeFn_toLp

/-- The `L²` Laplacian operator on `H²(ℝⁿ)`. -/
def laplacianH2 (n : ℕ) :
    H^{2}(EuclideanSpace ℝ (Fin n)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (MeasureTheory.Lp.fourierMultiplierCLM ℂ (laplacianSymbolH2Lp n)).comp
    (BesselPotentialSpace.toLpₗᵢ
      (EuclideanSpace ℝ (Fin n)) ℂ 2 2).toLinearIsometry.toContinuousLinearMap

@[simp]
theorem toTemperedDistribution_laplacianH2 (n : ℕ) (u : H^{2}(EuclideanSpace ℝ (Fin n))) :
    ((laplacianH2 n u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = Δ u.toDistr := by
  let E := EuclideanSpace ℝ (Fin n)
  have hm_eq : (MeasureTheory.Lp.fourierMultiplierCLM ℂ (laplacianSymbolH2Lp n) u.toLp :
      𝓢'(E, ℂ)) = TemperedDistribution.fourierMultiplierCLM ℂ (laplacianSymbolH2 n)
        (u.toLp : 𝓢'(E, ℂ)) :=
    (MeasureTheory.Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp
      (hasTemperateGrowth_laplacianSymbolH2 n) (memLp_laplacianSymbolH2 n)).symm
  rw [laplacianH2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply, hm_eq]
  have hneg : TemperedDistribution.besselPotential E ℂ (-2) (Δ u.toDistr) =
      TemperedDistribution.fourierMultiplierCLM ℂ (laplacianSymbolH2 n) u.toDistr := by
    rw [TemperedDistribution.besselPotential_neg_two_laplacian_eq,
      ← Complex.coe_smul (-(2 * π) ^ 2 : ℝ), ← smul_apply,
      ← TemperedDistribution.fourierMultiplierCLM_smul (by fun_prop) ((-(2 * π) ^ 2 : ℝ) : ℂ)]
    refine congr_arg (fun g ↦ TemperedDistribution.fourierMultiplierCLM ℂ g u.toDistr) ?_
    ext η
    simp [laplacianSymbolH2]
  have hstep := congrArg (TemperedDistribution.besselPotential E ℂ 2) hneg
  simp only [TemperedDistribution.besselPotential_besselPotential_apply, neg_add_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] at hstep
  rw [hstep, TemperedDistribution.besselPotential,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_laplacianSymbolH2 n) (by fun_prop),
    mul_comm (laplacianSymbolH2 n),
    ← TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop)
      (hasTemperateGrowth_laplacianSymbolH2 n),
    ← TemperedDistribution.besselPotential, u.bessel_toDistr_eq_toLp]

/-- On `H²(ℝⁿ)`, the angular Fourier transform of `Δ u` is a.e. `-‖ξ‖² * angularFourier n u`. -/
theorem angularFourier_laplacian_H2 (n : ℕ) (u : H^{2}(EuclideanSpace ℝ (Fin n))) :
    (angularFourier n (laplacianH2 n u) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ -((‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (angularFourier n (h2ToLp n u) : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hFour : 𝓕 (laplacianH2 n u) = laplacianSymbolH2Lp n • 𝓕 u.toLp := by
    rw [laplacianH2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply,
      MeasureTheory.Lp.fourier_fourierMultiplierCLM]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E)
    (inv_ne_zero Real.two_pi_pos.ne')
  have hdil := coeFn_lpDilate_fourier_toLp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) u
    (toTemperedDistribution_h2ToLp n u)
  filter_upwards [coeFn_lpDilate (inv_ne_zero Real.two_pi_pos.ne') (𝓕 (laplacianH2 n u)),
    hqmp.ae_eq_comp (MeasureTheory.Lp.coeFn_lpSMul (r := 2) (laplacianSymbolH2Lp n) (𝓕 u.toLp)),
    hqmp.ae_eq_comp (coeFn_laplacianSymbolH2Lp n),
    coeFn_lpDilate (inv_ne_zero Real.two_pi_pos.ne') (𝓕 u.toLp), hdil] with ξ h1 h2 h3 h4 h5
  rw [angularFourier_apply, h1, hFour]
  simp only [Function.comp_apply] at h2 h3
  rw [h2, Pi.smul_apply', smul_eq_mul, h3, ← h4, h5]
  have hpos : 0 < 1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2 := by positivity
  have hnorm : (2 * π) ^ 2 * ‖(2 * π)⁻¹ • ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos]; field_simp
  simp only [laplacianSymbolH2, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one,
    Real.rpow_neg_one]
  rw [← mul_assoc, ← Complex.ofReal_mul]; congr 2
  rw [mul_assoc (-(2 * π) ^ 2), mul_assoc (‖(2 * π)⁻¹ • ξ‖ ^ 2),
    inv_mul_cancel₀ hpos.ne', mul_one, neg_mul, hnorm, Complex.ofReal_neg]

/-- Operator bound `‖laplacianH2 n u‖ ≤ (2π)² ‖u‖` on `H²(ℝⁿ)`. -/
theorem norm_laplacianH2_apply_le (n : ℕ) (u : H^{2}(EuclideanSpace ℝ (Fin n))) :
    ‖laplacianH2 n u‖ ≤ (2 * π) ^ 2 * ‖u‖ := by
  have hC : ‖laplacianSymbolH2Lp n‖ ≤ (2 * π) ^ 2 := by
    refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
    filter_upwards [coeFn_laplacianSymbolH2Lp n] with η hη
    rw [hη]; exact norm_laplacianSymbolH2_le n η
  rw [laplacianH2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  refine (MeasureTheory.Lp.norm_fourierMultiplierCLM_apply_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right hC (norm_nonneg u)

/-! ### Angular-frequency inner-product space `H1Ang` -/

private def angWeight (n : ℕ) (η : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((((1 + (2 * π) ^ 2 * ‖η‖ ^ 2) / (1 + ‖η‖ ^ 2)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)

private def angWeightInv (n : ℕ) (η : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((((1 + ‖η‖ ^ 2) / (1 + (2 * π) ^ 2 * ‖η‖ ^ 2)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)

private theorem continuous_angWeight (n : ℕ) : Continuous (angWeight n) := by
  refine Complex.continuous_ofReal.comp (Continuous.rpow_const (Continuous.div
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
    (continuous_const.add (continuous_norm.pow 2)) fun _ ↦ (by positivity : 1 + ‖_‖ ^ 2 ≠ 0))
    fun _ ↦ Or.inl (div_pos (by positivity) (by positivity)).ne')

private theorem continuous_angWeightInv (n : ℕ) : Continuous (angWeightInv n) := by
  refine Complex.continuous_ofReal.comp (Continuous.rpow_const (Continuous.div
    (continuous_const.add (continuous_norm.pow 2))
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
    fun _ ↦ (by positivity : 1 + (2 * π) ^ 2 * ‖_‖ ^ 2 ≠ 0))
    fun _ ↦ Or.inl (div_pos (by positivity) (by positivity)).ne')

private theorem norm_angWeight_le (n : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    ‖angWeight n η‖ ≤ 2 * π := by
  rw [angWeight, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle : (1 + (2 * π) ^ 2 * ‖η‖ ^ 2) / (1 + ‖η‖ ^ 2) ≤ (2 * π) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hpi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
    linarith
  calc ((1 + (2 * π) ^ 2 * ‖η‖ ^ 2) / (1 + ‖η‖ ^ 2)) ^ (1 / 2 : ℝ)
      ≤ ((2 * π) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = 2 * π := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.two_pi_pos.le]; norm_num

private theorem norm_angWeightInv_le (n : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    ‖angWeightInv n η‖ ≤ 1 := by
  rw [angWeightInv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine Real.rpow_le_one (by positivity) ?_ (by positivity)
  rw [div_le_one (by positivity)]
  have hpi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith [sq_nonneg ‖η‖]

private theorem memLp_angWeight (n : ℕ) : MemLp (angWeight n) ∞ volume :=
  memLp_top_of_bound (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (continuous_angWeight n).aestronglyMeasurable (2 * π)
    (Filter.Eventually.of_forall (norm_angWeight_le n))

private theorem memLp_angWeightInv (n : ℕ) : MemLp (angWeightInv n) ∞ volume :=
  memLp_top_of_bound (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (continuous_angWeightInv n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_angWeightInv_le n))

private def angWeightLp (n : ℕ) : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_angWeight n).toLp (angWeight n)

private def angWeightInvLp (n : ℕ) : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_angWeightInv n).toLp (angWeightInv n)

private theorem coeFn_angWeightLp (n : ℕ) :
    (angWeightLp n : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] angWeight n :=
  (memLp_angWeight n).coeFn_toLp

private theorem coeFn_angWeightInvLp (n : ℕ) :
    (angWeightInvLp n : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] angWeightInv n :=
  (memLp_angWeightInv n).coeFn_toLp

private theorem angWeightLp_mul_angWeightInvLp (n : ℕ) :
    (angWeightLp n • angWeightInvLp n :
        Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      fun _ ↦ (1 : ℂ) := by
  filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := ∞) (angWeightLp n) (angWeightInvLp n),
    coeFn_angWeightLp n, coeFn_angWeightInvLp n] with η h₁ h₂ h₃
  rw [h₁, Pi.smul_apply', smul_eq_mul, h₂, h₃, angWeight, angWeightInv,
    ← Complex.ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity)]
  have ha : (0 : ℝ) < 1 + ‖η‖ ^ 2 := by positivity
  have hb : (0 : ℝ) < 1 + (2 * π) ^ 2 * ‖η‖ ^ 2 := by positivity
  rw [div_mul_div_cancel₀ ha.ne', div_self hb.ne', Real.one_rpow, Complex.ofReal_one]

private def angWeightEquiv (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ContinuousLinearEquiv.equivOfInverse
    (MeasureTheory.Lp.fourierMultiplierCLM ℂ (angWeightLp n))
    (MeasureTheory.Lp.fourierMultiplierCLM ℂ (angWeightInvLp n))
    (fun f ↦ by
      rw [← ContinuousLinearMap.comp_apply,
        MeasureTheory.Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
      have hae : (angWeightInvLp n • angWeightLp n :
          Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
        have hcomm : angWeightInvLp n • angWeightLp n = angWeightLp n • angWeightInvLp n := by
          refine Lp.ext ?_
          filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := ∞) (angWeightInvLp n) (angWeightLp n),
            MeasureTheory.Lp.coeFn_lpSMul (r := ∞) (angWeightLp n) (angWeightInvLp n)]
            with η h₁ h₂
          rw [h₁, h₂, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, mul_comm]
        rw [hcomm]; exact angWeightLp_mul_angWeightInvLp n
      rw [MeasureTheory.Lp.fourierMultiplierCLM_of_ae_eq_const hae]; simp)
    (fun f ↦ by
      rw [← ContinuousLinearMap.comp_apply,
        MeasureTheory.Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM,
        MeasureTheory.Lp.fourierMultiplierCLM_of_ae_eq_const (angWeightLp_mul_angWeightInvLp n)]
      simp)

/-- The Bessel-potential space `H¹(ℝⁿ)` equipped with the angular-frequency inner product
`(2π) ^ (-n) ∫ (1 + ‖ξ‖²) ⟪û(ξ), v̂(ξ)⟫ dξ`, making the gradient norm match `‖∇u‖²` without
an extra `(2π)²` factor. -/
@[ext]
structure H1Ang (n : ℕ) where
  /-- Underlying element of Mathlib's Bessel-potential space `H¹(ℝⁿ)`. -/
  toH1 : H^{1}(EuclideanSpace ℝ (Fin n))

/-- Zero element of `H1Ang n`, lifted from `H¹(ℝⁿ)`. -/
instance (n : ℕ) : Zero (H1Ang n) := ⟨⟨0⟩⟩
/-- Addition on `H1Ang n`, lifted from `H¹(ℝⁿ)`. -/
instance (n : ℕ) : Add (H1Ang n) := ⟨fun u v ↦ ⟨u.toH1 + v.toH1⟩⟩
/-- Negation on `H1Ang n`, lifted from `H¹(ℝⁿ)`. -/
instance (n : ℕ) : Neg (H1Ang n) := ⟨fun u ↦ ⟨-u.toH1⟩⟩
/-- Subtraction on `H1Ang n`, lifted from `H¹(ℝⁿ)`. -/
instance (n : ℕ) : Sub (H1Ang n) := ⟨fun u v ↦ ⟨u.toH1 - v.toH1⟩⟩
/-- Complex scalar multiplication on `H1Ang n`, lifted from `H¹(ℝⁿ)`. -/
instance (n : ℕ) : SMul ℂ (H1Ang n) := ⟨fun c u ↦ ⟨c • u.toH1⟩⟩
/-- Natural-number scalar multiplication on `H1Ang n`, lifted from `H¹(ℝⁿ)`. -/
instance (n : ℕ) : SMul ℕ (H1Ang n) := ⟨fun k u ↦ ⟨k • u.toH1⟩⟩
/-- Integer scalar multiplication on `H1Ang n`, lifted from `H¹(ℝⁿ)`. -/
instance (n : ℕ) : SMul ℤ (H1Ang n) := ⟨fun k u ↦ ⟨k • u.toH1⟩⟩

@[simp] theorem toH1_zero (n : ℕ) : (0 : H1Ang n).toH1 = 0 := by rfl
@[simp] theorem toH1_add {n : ℕ} (u v : H1Ang n) : (u + v).toH1 = u.toH1 + v.toH1 := by rfl
@[simp] theorem toH1_neg {n : ℕ} (u : H1Ang n) : (-u).toH1 = -u.toH1 := by rfl
@[simp] theorem toH1_sub {n : ℕ} (u v : H1Ang n) : (u - v).toH1 = u.toH1 - v.toH1 := by rfl
@[simp] theorem toH1_smul {n : ℕ} (c : ℂ) (u : H1Ang n) : (c • u).toH1 = c • u.toH1 := by rfl

/-- Injectivity of the underlying map `H1Ang.toH1 : H1Ang n → H¹(ℝⁿ)`. -/
theorem toH1_injective (n : ℕ) : Function.Injective (H1Ang.toH1 (n := n)) :=
  fun _ _ ↦ H1Ang.ext

/-- Additive commutative group structure on `H1Ang n`, induced via `H1Ang.toH1`. -/
instance (n : ℕ) : AddCommGroup (H1Ang n) :=
  (toH1_injective n).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `H1Ang n`, induced via `H1Ang.toH1`. -/
instance (n : ℕ) : Module ℂ (H1Ang n) :=
  (toH1_injective n).module ℂ ⟨⟨H1Ang.toH1, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Isometric linear map identifying `H1Ang n` with `L²(ℝⁿ; ℂ)` via the frequency weight
`(1 + 4π²‖η‖²)¹/² / (1 + ‖η‖²)¹/²`. -/
def toAngLp (n : ℕ) :
    H1Ang n ≃ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  toFun u := angWeightEquiv n u.toH1.toLp
  invFun g := ⟨(BesselPotentialSpace.toLpₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ 1 2).symm
    ((angWeightEquiv n).symm g)⟩
  map_add' u v := by simp
  map_smul' c u := by simp
  left_inv u := by
    ext
    simp only [ContinuousLinearEquiv.symm_apply_apply,
      BesselPotentialSpace.toLpₗᵢ_symm_apply, BesselPotentialSpace.besselPotential_neg_toLp_eq]
  right_inv g := by
    dsimp only
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]

/-- Normed additive commutative group structure on `H1Ang n`, induced via `toAngLp n`. -/
instance (n : ℕ) : NormedAddCommGroup (H1Ang n) :=
  NormedAddCommGroup.induced (H1Ang n)
    (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (toAngLp n : H1Ang n →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (toAngLp n).injective

/-- Complex normed space structure on `H1Ang n`, induced via `toAngLp n`. -/
instance (n : ℕ) : NormedSpace ℂ (H1Ang n) :=
  NormedSpace.induced ℂ (H1Ang n)
    (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (toAngLp n : H1Ang n →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- Complex inner product space structure on `H1Ang n`, induced via `toAngLp n`. -/
instance (n : ℕ) : InnerProductSpace ℂ (H1Ang n) :=
  InnerProductSpace.induced
    (toAngLp n : H1Ang n →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))

private def toAngLpₗᵢ (n : ℕ) :
    H1Ang n ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  { toAngLp n with norm_map' := fun _ ↦ by rfl }

/-- Completeness of `H1Ang n`, transferred from `L²(ℝⁿ; ℂ)` via `toAngLpₗᵢ n`. -/
instance (n : ℕ) : CompleteSpace (H1Ang n) :=
  (toAngLpₗᵢ n).toIsometryEquiv.completeSpace_iff.2 inferInstance

@[simp]
theorem toH1_real_smul {n : ℕ} (r : ℝ) (u : H1Ang n) : (r • u).toH1 = r • u.toH1 := by
  rw [← smul_one_smul ℂ r u, toH1_smul]
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_smul ((r • (1 : ℂ)) : ℂ),
    BesselPotentialSpace.toDistr_smul r, Complex.real_smul, mul_one, Complex.coe_smul]

/-- Lower comparison `‖u.toH1‖ ≤ ‖u‖` for the angular `H¹` norm. -/
theorem norm_toH1_le_norm_h1Ang {n : ℕ} (u : H1Ang n) : ‖u.toH1‖ ≤ ‖u‖ := by
  have hu : ‖u‖ = ‖angWeightEquiv n u.toH1.toLp‖ := by rfl
  have hinv : u.toH1.toLp = (angWeightEquiv n).symm (angWeightEquiv n u.toH1.toLp) :=
    ((angWeightEquiv n).symm_apply_apply _).symm
  have hC : ‖angWeightInvLp n‖ ≤ 1 := by
    refine Lp.norm_top_le_of_ae_bound zero_le_one ?_
    filter_upwards [coeFn_angWeightInvLp n] with η hη
    rw [hη]; exact norm_angWeightInv_le n η
  rw [hu, ← BesselPotentialSpace.norm_toLp_eq]
  conv_lhs => rw [hinv]
  change ‖MeasureTheory.Lp.fourierMultiplierCLM ℂ (angWeightInvLp n)
    (angWeightEquiv n u.toH1.toLp)‖ ≤ _
  refine (MeasureTheory.Lp.norm_fourierMultiplierCLM_apply_le _ _).trans ?_
  simpa using mul_le_mul_of_nonneg_right hC (norm_nonneg _)

/-- Upper comparison `‖u‖ ≤ 2π ‖u.toH1‖` for the angular `H¹` norm. -/
theorem norm_h1Ang_le_two_pi_mul_norm_toH1 {n : ℕ} (u : H1Ang n) : ‖u‖ ≤ 2 * π * ‖u.toH1‖ := by
  have hu : ‖u‖ = ‖MeasureTheory.Lp.fourierMultiplierCLM ℂ (angWeightLp n) u.toH1.toLp‖ := by
    rfl
  have hC : ‖angWeightLp n‖ ≤ 2 * π := by
    refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
    filter_upwards [coeFn_angWeightLp n] with η hη
    rw [hη]; exact norm_angWeight_le n η
  rw [hu]
  refine (MeasureTheory.Lp.norm_fourierMultiplierCLM_apply_le _ _).trans ?_
  rw [BesselPotentialSpace.norm_toLp_eq]
  exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)

/-- Continuous linear equivalence between `H1Ang n` and Mathlib's
`H^{1}(EuclideanSpace ℝ (Fin n))`. -/
def h1AngEquiv (n : ℕ) : H1Ang n ≃L[ℂ] H^{1}(EuclideanSpace ℝ (Fin n)) :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous { toFun := H1Ang.toH1, map_add' := toH1_add, map_smul' := toH1_smul }
      1 fun u ↦ (norm_toH1_le_norm_h1Ang u).trans_eq (one_mul _).symm)
    (LinearMap.mkContinuous
      { toFun := H1Ang.mk, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
      (2 * π) fun v ↦ norm_h1Ang_le_two_pi_mul_norm_toH1 ⟨v⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
theorem h1AngEquiv_apply (n : ℕ) (u : H1Ang n) : h1AngEquiv n u = u.toH1 := by rfl

@[simp]
theorem h1AngEquiv_symm_apply (n : ℕ) (v : H^{1}(EuclideanSpace ℝ (Fin n))) :
    (h1AngEquiv n).symm v = ⟨v⟩ := by rfl

private theorem coeFn_angularFourier_toAngLp (n : ℕ) (u : H1Ang n) :
    (angularFourier n (toAngLp n u) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (angularFourier n (h1ToLp n u.toH1) : EuclideanSpace ℝ (Fin n) → ℂ) ξ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hFour : 𝓕 (toAngLp n u) = angWeightLp n • 𝓕 u.toH1.toLp := by
    change 𝓕 (MeasureTheory.Lp.fourierMultiplierCLM ℂ (angWeightLp n) u.toH1.toLp) = _
    exact MeasureTheory.Lp.fourier_fourierMultiplierCLM _ _
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E)
    (inv_ne_zero Real.two_pi_pos.ne')
  have hdil := coeFn_lpDilate_fourier_toLp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) u.toH1
    (toTemperedDistribution_h1ToLp n u.toH1)
  filter_upwards [coeFn_lpDilate (inv_ne_zero Real.two_pi_pos.ne') (𝓕 (toAngLp n u)),
    hqmp.ae_eq_comp (MeasureTheory.Lp.coeFn_lpSMul (r := 2) (angWeightLp n) (𝓕 u.toH1.toLp)),
    hqmp.ae_eq_comp (coeFn_angWeightLp n),
    coeFn_lpDilate (inv_ne_zero Real.two_pi_pos.ne') (𝓕 u.toH1.toLp), hdil] with ξ h1 h2 h3 h4 h5
  rw [angularFourier_apply, h1, hFour]
  simp only [Function.comp_apply] at h2 h3
  rw [h2, Pi.smul_apply', smul_eq_mul, h3, ← h4, h5]
  have hnorm : (2 * π) ^ 2 * ‖(2 * π)⁻¹ • ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Real.two_pi_pos]; field_simp
  rw [← mul_assoc]; congr 1
  rw [angWeight, ← Complex.ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_cancel₀ _ (by positivity), hnorm]

private theorem inner_one_add_norm_sq_rpow_half (r : ℝ) (hr : 0 < r) (a b : ℂ) :
    inner ℂ (((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * a) (((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * b) =
      (r : ℂ) * inner ℂ a b := by
  rw [← smul_eq_mul ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ), ← smul_eq_mul ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ),
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add hr]
  norm_num

/-- Squared `H1Ang` norm in angular frequency:
`‖u‖² = (2π)⁻ⁿ ∫ (1 + ‖ξ‖²) ‖angularFourier n (h1ToLp n u.toH1) ξ‖² dξ`. -/
theorem norm_sq_h1Ang_eq (n : ℕ) (u : H1Ang n) :
    ‖u‖ ^ 2 = (2 * π) ^ (-(n : ℝ)) *
      ∫ ξ, (1 + ‖ξ‖ ^ 2) *
        ‖(angularFourier n (h1ToLp n u.toH1) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
  have h0 : ‖u‖ ^ 2 = ‖toAngLp n u‖ ^ 2 := by rfl
  have h1 : ‖toAngLp n u‖ ^ 2 =
      (2 * π) ^ (-(n : ℝ)) *
        ∫ ξ, ‖(angularFourier n (toAngLp n u) : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
    have hnorm := norm_angularFourier_symm n (angularFourier n (toAngLp n u))
    rw [ContinuousLinearEquiv.symm_apply_apply] at hnorm
    rw [hnorm, mul_pow, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.two_pi_pos.le]
    congr 2; push_cast; ring
  rw [h0, h1]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_angularFourier_toAngLp n u] with ξ hξ
  rw [hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `H1Ang` norm in angular frequency as a scaled `L²` norm. -/
theorem norm_h1Ang_eq (n : ℕ) (u : H1Ang n) :
    ‖u‖ = (2 * π) ^ (-(n : ℝ) / 2) *
      (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (angularFourier n (h1ToLp n u.toH1) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ) 2 volume).toReal := by
  have h0 : ‖u‖ = ‖toAngLp n u‖ := by rfl
  have h1 : ‖toAngLp n u‖ =
      (2 * π) ^ (-(n : ℝ) / 2) * ‖angularFourier n (toAngLp n u)‖ := by
    have hnorm := norm_angularFourier_symm n (angularFourier n (toAngLp n u))
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hnorm
  rw [h0, h1, Lp.norm_def, eLpNorm_congr_ae (coeFn_angularFourier_toAngLp n u)]

/-- Inner product on `H1Ang` in angular frequency:
`⟪u, v⟫ = (2π)⁻ⁿ ∫ (1 + ‖ξ‖²) ⟪û(ξ), v̂(ξ)⟫ dξ`. -/
theorem inner_h1Ang_eq (n : ℕ) (u v : H1Ang n) :
    inner ℂ u v = (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) *
      ∫ ξ, ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        inner ℂ ((angularFourier n (h1ToLp n u.toH1) : EuclideanSpace ℝ (Fin n) → ℂ) ξ)
          ((angularFourier n (h1ToLp n v.toH1) : EuclideanSpace ℝ (Fin n) → ℂ) ξ) := by
  have h0 : inner ℂ u v = inner ℂ (toAngLp n u) (toAngLp n v) := by rfl
  have h1 : inner ℂ (toAngLp n u) (toAngLp n v) =
      (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) *
        inner ℂ (angularFourier n (toAngLp n u)) (angularFourier n (toAngLp n v)) := by
    have hs := inner_angularFourier_symm n (angularFourier n (toAngLp n u))
      (angularFourier n (toAngLp n v))
    rwa [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at hs
  rw [h0, h1, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_angularFourier_toAngLp n u, coeFn_angularFourier_toAngLp n v] with ξ hξu hξv
  rw [hξu, hξv]
  exact inner_one_add_norm_sq_rpow_half (1 + ‖ξ‖ ^ 2) (by positivity) _ _

/-- Exact energy cancellation identity pairing `(⟨v⟩, ⟨h2ToH1 n u⟩)` in `H1Ang` with
`(laplacianH2 n u, h1ToLp n v)` in `L²`:
`Re (⟪⟨v⟩, ⟨h2ToH1 n u⟩⟫_{H1Ang} + ⟪Δu, v⟫_{L²}) = Re ⟪v, u⟫_{L²}`. -/
theorem re_inner_h1Ang_add_laplacianH2 (n : ℕ)
    (u : H^{2}(EuclideanSpace ℝ (Fin n))) (v : H^{1}(EuclideanSpace ℝ (Fin n))) :
    Complex.re (inner ℂ (⟨v⟩ : H1Ang n) ⟨h2ToH1 n u⟩ + inner ℂ (laplacianH2 n u) (h1ToLp n v)) =
      Complex.re (inner ℂ (h1ToLp n v) (h2ToLp n u)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let vF : Lp ℂ 2 (volume : Measure E) := angularFourier n (h1ToLp n v)
  let uF : Lp ℂ 2 (volume : Measure E) := angularFourier n (h2ToLp n u)
  let ΔF : Lp ℂ 2 (volume : Measure E) := angularFourier n (laplacianH2 n u)
  have hint_H1 : Integrable (fun ξ : E ↦
      ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * inner ℂ (vF ξ) (uF ξ)) volume := by
    refine (L2.integrable_inner (angularFourier n (toAngLp n ⟨v⟩))
      (angularFourier n (toAngLp n ⟨h2ToH1 n u⟩))).congr ?_
    filter_upwards [coeFn_angularFourier_toAngLp n ⟨v⟩,
      coeFn_angularFourier_toAngLp n ⟨h2ToH1 n u⟩] with ξ h₁ h₂
    simp only [vF, uF, h1ToLp_h2ToH1] at h₁ h₂ ⊢
    rw [h₁, h₂]
    exact inner_one_add_norm_sq_rpow_half (1 + ‖ξ‖ ^ 2) (by positivity) _ _
  have hint_L2 : Integrable (fun ξ : E ↦ inner ℂ (vF ξ) (uF ξ)) volume :=
    L2.integrable_inner vF uF
  have hint_lap : Integrable (fun ξ : E ↦ inner ℂ (ΔF ξ) (vF ξ)) volume :=
    L2.integrable_inner ΔF vF
  have hint_sum : Integrable (fun ξ : E ↦
      ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * inner ℂ (vF ξ) (uF ξ) + inner ℂ (ΔF ξ) (vF ξ)) volume :=
    hint_H1.add hint_lap
  have h_h1_eq : inner ℂ (⟨v⟩ : H1Ang n) ⟨h2ToH1 n u⟩ =
      (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) *
        ∫ ξ : E, ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * inner ℂ (vF ξ) (uF ξ) := by
    simpa only [vF, uF, h1ToLp_h2ToH1] using inner_h1Ang_eq n ⟨v⟩ ⟨h2ToH1 n u⟩
  have h_lap_eq : inner ℂ (laplacianH2 n u) (h1ToLp n v) =
      (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ ξ : E, inner ℂ (ΔF ξ) (vF ξ) := by
    have hs := inner_angularFourier_symm n ΔF vF
    simp only [ΔF, vF, ContinuousLinearEquiv.symm_apply_apply] at hs
    rw [hs, L2.inner_def]
  have h_L2_eq : inner ℂ (h1ToLp n v) (h2ToLp n u) =
      (((2 * π) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ ξ : E, inner ℂ (vF ξ) (uF ξ) := by
    have hs := inner_angularFourier_symm n vF uF
    simp only [vF, uF, ContinuousLinearEquiv.symm_apply_apply] at hs
    rw [hs, L2.inner_def]
  rw [h_h1_eq, h_lap_eq, h_L2_eq, ← mul_add, ← integral_add hint_H1 hint_lap]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_sum,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_L2]
  refine integral_congr_ae ?_
  filter_upwards [angularFourier_laplacian_H2 n u] with ξ hξ
  have hΔξ : ΔF ξ = -((‖ξ‖ ^ 2 : ℝ) : ℂ) * uF ξ := hξ
  simp only [Complex.reCLM_apply, hΔξ]
  rw [← smul_eq_mul (-((‖ξ‖ ^ 2 : ℝ) : ℂ)), inner_smul_left, map_neg,
    Complex.conj_ofReal, ← inner_conj_symm (uF ξ) (vF ξ)]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.conj_re]
  ring

end Papers.arxiv_2209_10154
