module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Alvarenga, E. Cavalcanti, C. A.
   Linhares, J. A. Lourenço, J. R. P. Mahon, F. Reis, "Instantons and transseries of the Mathieu
   potential deformed by a $\mathcal{PT}$-symmetry parameter", arXiv:2207.14407 (v2),
   https://arxiv.org/abs/2207.14407, DOI: https://doi.org/10.1007/s13538-024-01593-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14407.BorelResurgence

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2207_14407.BorelConvolution
import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# Lateral Borel Resummation, Stokes Discontinuity, and Exact Transseries

Formalization of lateral (directional) Borel–Laplace resummation $S_\theta$
(`Asymptotics.directionalBorelSum`, Eq. (7), `Text-Instanton.tex:109-111`), evaluation of
$S_\theta \Phi_{np}$ and the upper/lower lateral resummations $S_\theta \Phi_p$
($\theta \in (0, \pi/2)$ and $\theta \in (-\pi/2, 0)$), the Stokes discontinuity
$S_{\theta_+} \Phi_p - S_{\theta_-} \Phi_p = 2i Z_{\mathrm{np}}$, and exact two-saddle
transseries representations with complex Stokes constants $\sigma_0 = 1$, $\sigma_1 = \mp i$
(Eqs. (8) and (26), `Text-Instanton.tex:118-126, 226-234`) of `arXiv:2207.14407v2`.

## Main declarations

- `directionalBorelSum_borelContNP_eq`: exact evaluation of $S_\theta \Phi_{np}(A^{-1})$ for
  $\theta \in (-\pi/2, \pi/2)$ and $A > 0$.
- `directionalBorelSum_borelContP_pos`, `directionalBorelSum_borelContP_neg`: exact evaluation of
  the upper and lower lateral Borel sums $S_\theta \Phi_p(A^{-1})$ for $\theta \in (0, \pi/2)$ and
  $\theta \in (-\pi/2, 0)$.
- `directionalBorelSum_borelContP_stokes_jump`: Stokes discontinuity
  $S_{\theta_+} \Phi_p(A^{-1}) - S_{\theta_-} \Phi_p(A^{-1}) = 2i Z_{\mathrm{np}}(A)$.
- `usualPartitionIntegral_eq_lateralBorel_pos`, `usualPartitionIntegral_eq_lateralBorel_neg`:
  exact undeformed Eq. (8) transseries identities.
- `deformedPartitionIntegral_eq_lateralBorel_pos`, `deformedPartitionIntegral_eq_lateralBorel_neg`:
  exact deformed Eq. (26) transseries identities for $|\delta| < 1$.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology Real

namespace Papers.arxiv_2207_14407

/-! ### Lateral Borel Resummation of the Non-Perturbative Series (`borelContNP`) -/

private lemma directionalBorelSum_borelContNP_zero {A : ℝ} (hA : 0 < A) :
    Asymptotics.directionalBorelSum borelContNP 0 ((A⁻¹ : ℝ) : ℂ) =
      ((Real.exp A * npThimbleIntegral A : ℝ) : ℂ) := by
  have hconv := laplace_rpow_convolution hA measurableSet_Ioi Subset.rfl
    (integrableOn_np_laplace hA)
  have hreal : (A / Real.pi) *
      ∫ r in Ioi (0 : ℝ), Real.exp (-A * r) *
        ∫ u in Ioo (0 : ℝ) 1, betaKernelReal u * (1 + r * u) ^ (-(1 : ℝ) / 2) =
      Real.exp A * npThimbleIntegral A := by
    have h_inner : ∀ r ∈ Ioi (0 : ℝ),
        ∫ u in Ioo (0 : ℝ) 1,
          (if r * u ∈ Ioi (0 : ℝ) then
            r ^ (1 / 2 : ℝ) * ((r * u) ^ (-(1 : ℝ) / 2) * (1 + r * u) ^ (-(1 : ℝ) / 2)) *
              (1 - u) ^ (-(1 : ℝ) / 2)
          else 0) =
        ∫ u in Ioo (0 : ℝ) 1, betaKernelReal u * (1 + r * u) ^ (-(1 : ℝ) / 2) := by
      intro r (hr : 0 < r)
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hru : r * u ∈ Ioi (0 : ℝ) := mul_pos hr hu.1
      simp only [hru, ↓reduceIte]
      rw [betaKernelReal_apply, Real.mul_rpow hr.le hu.1.le, ← mul_assoc, ← mul_assoc]
      have hrr : r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hr, show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      calc r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 2) *
              (1 + r * u) ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2)
          = 1 * u ^ (-(1 : ℝ) / 2) * (1 + r * u) ^ (-(1 : ℝ) / 2) *
              (1 - u) ^ (-(1 : ℝ) / 2) := by
            rw [hrr]
        _ = u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) * (1 + r * u) ^ (-(1 : ℝ) / 2) := by
            ring
    have hconv' : Real.sqrt (Real.pi / A) *
        (∫ s in Ioi (0 : ℝ), Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2))) =
        ∫ r in Ioi (0 : ℝ), Real.exp (-A * r) *
          ∫ u in Ioo (0 : ℝ) 1, betaKernelReal u * (1 + r * u) ^ (-(1 : ℝ) / 2) := by
      rw [hconv]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [h_inner r hr]
    rw [npThimbleIntegral_eq_laplace A, ← hconv', ← mul_assoc, mul_sqrt_div hA]
  rw [Asymptotics.directionalBorelSum_zero, ← hreal]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hcont_real : ∀ r ∈ Ioi (0 : ℝ),
      borelContNP (r : ℂ) =
        ((Real.pi⁻¹ * ∫ u in Ioo (0 : ℝ) 1,
          betaKernelReal u * (1 + r * u) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    intro r (hr : 0 < r)
    rw [borelContNP_apply, borelContP_apply]
    push_cast
    congr 1
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1ru : 0 ≤ 1 + r * u := by nlinarith [hr, hu.1]
    rw [show 1 - -(r : ℂ) * (u : ℂ) = ((1 + r * u : ℝ) : ℂ) by push_cast; ring,
      show (-(1 : ℂ) / 2) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h1ru, betaKernelReal_apply]
    push_cast; ring
  have hint_eq :
      ∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ) / ((A⁻¹ : ℝ) : ℂ)) * borelContNP (r : ℂ) =
      ((Real.pi⁻¹ * ∫ r in Ioi (0 : ℝ), Real.exp (-A * r) *
        ∫ u in Ioo (0 : ℝ) 1, betaKernelReal u * (1 + r * u) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    have h_ae : (fun r : ℝ ↦ Complex.exp (-(r : ℂ) / ((A⁻¹ : ℝ) : ℂ)) * borelContNP (r : ℂ)) =ᵐ[
        volume.restrict (Ioi 0)] fun r : ℝ ↦
          ((Real.pi⁻¹ * (Real.exp (-A * r) *
            ∫ u in Ioo (0 : ℝ) 1, betaKernelReal u * (1 + r * u) ^ (-(1 : ℝ) / 2)) : ℝ) : ℂ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [hcont_real r hr, show -(r : ℂ) / ((A⁻¹ : ℝ) : ℂ) = ((-A * r : ℝ) : ℂ) by
        rw [Complex.ofReal_inv]; push_cast; field_simp [hA.ne'], ← Complex.ofReal_exp]
      push_cast; ring
    rw [integral_congr_ae h_ae, integral_complex_ofReal, integral_const_mul]
  simp_rw [smul_eq_mul]
  rw [hint_eq, Complex.ofReal_inv]
  push_cast; field_simp [hpi, hA_ne]

/-- Exact evaluation of the directional Borel–Laplace sum $S_\theta \Phi_{np}(A^{-1})$ for
every $A > 0$ and every direction $\theta \in (-\pi/2, \pi/2)$: it equals the non-perturbative
thimble integral $e^A Z_{\mathrm{np}}(A)$ independently of $\theta$. -/
theorem directionalBorelSum_borelContNP_eq {A θ : ℝ} (hA : 0 < A)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Asymptotics.directionalBorelSum borelContNP θ ((A⁻¹ : ℝ) : ℂ) =
      ((Real.exp A * npThimbleIntegral A : ℝ) : ℂ) := by
  have hcos_pos : ∀ φ ∈ Set.Icc (min 0 θ) (max 0 θ), 0 < Real.cos φ := by
    intro φ hφ
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (lt_min (by linarith [Real.pi_pos]) hθ.1) hφ.1
    · exact lt_of_le_of_lt hφ.2 (max_lt (by linarith [Real.pi_pos]) hθ.2)
  have hisOpen : IsOpen borelCutNP := by
    have hset : borelCutNP = Complex.im ⁻¹' {y : ℝ | y ≠ 0} ∪ Complex.re ⁻¹' Ioi (-1) :=
      Set.ext fun _ ↦ mem_borelCutNP_iff
    rw [hset]
    exact (Complex.continuous_im.isOpen_preimage _ isOpen_ne).union
      (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi)
  have hsector : ∀ t : ℝ, 0 ≤ t → ∀ φ ∈ Icc (min 0 θ) (max 0 θ),
      (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ borelCutNP := by
    intro t ht φ hφ
    rw [mem_borelCutNP_iff]
    right
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    have : 0 ≤ t * Real.cos φ := mul_nonneg ht (hcos_pos φ hφ).le
    linarith
  have hbound : ∀ t : ℝ, 0 ≤ t → ∀ φ ∈ Icc (min 0 θ) (max 0 θ),
      ‖borelContNP ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ≤ 1 * Real.exp (0 * t) := by
    intro t ht φ hφ
    rw [zero_mul, Real.exp_zero, mul_one, borelContNP_apply, borelContP_apply]
    have hre_ge : ∀ u ∈ Ioo (0 : ℝ) 1,
        1 ≤ (1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)).re := by
      intro u hu
      simp only [neg_mul, sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      nlinarith [mul_nonneg ht hu.1.le, (hcos_pos φ hφ).le]
    have hcp_le : ∀ u ∈ Ioo (0 : ℝ) 1,
        ‖(1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖ ≤ 1 := by
      intro u hu
      rw [show (-(1 : ℂ) / 2) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_real]
      have hnorm : 1 ≤ ‖1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)‖ :=
        (hre_ge u hu).trans (Complex.re_le_norm _)
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hnorm (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
    have hint_le : ‖∫ u in Ioo (0 : ℝ) 1,
        ((betaKernelReal u : ℝ) : ℂ) *
          (1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖ ≤
        Real.pi := by
      calc ‖∫ u in Ioo (0 : ℝ) 1, ((betaKernelReal u : ℝ) : ℂ) *
              (1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖
          ≤ ∫ u in Ioo (0 : ℝ) 1, ‖((betaKernelReal u : ℝ) : ℂ) *
              (1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioo (0 : ℝ) 1, betaKernelReal u := by
            refine setIntegral_mono_on ?_ betaKernelReal_integrableOn measurableSet_Ioo
              fun u hu ↦ ?_
            · have hc : ContinuousOn (fun u : ℝ ↦ ((betaKernelReal u : ℝ) : ℂ) *
                  (1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^
                    (-(1 : ℂ) / 2)) (Ioo 0 1) := by
                refine (Complex.continuous_ofReal.comp_continuousOn betaKernelReal_continuousOn).mul
                  fun u hu ↦ ?_
                have hsp : 1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ) ∈
                    Complex.slitPlane :=
                  Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hre_ge u hu]))
                have hdiff : DifferentiableAt ℂ
                    (fun z : ℂ ↦ (1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * z) ^
                      (-(1 : ℂ) / 2)) (u : ℂ) :=
                  ((differentiableAt_const 1).sub
                    ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
                    (by simpa using hsp)
                exact (hdiff.continuousAt.comp
                  Complex.continuous_ofReal.continuousAt).continuousWithinAt
              refine (betaKernelReal_integrableOn).mono'
                (hc.aestronglyMeasurable measurableSet_Ioo).norm ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              rw [norm_norm, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (betaKernelReal_nonneg hu)]
              exact mul_le_of_le_one_right (betaKernelReal_nonneg hu) (hcp_le u hu)
            · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaKernelReal_nonneg hu)]
              exact mul_le_of_le_one_right (betaKernelReal_nonneg hu) (hcp_le u hu)
        _ = Real.pi := integral_betaKernelReal
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hsub_rew : (fun u : ℝ ↦
        ((u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          (1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)) =
        fun u : ℝ ↦ ((betaKernelReal u : ℝ) : ℂ) *
          (1 - -((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2) := by
      ext u; rw [betaKernelReal_apply]
    rw [hsub_rew]
    calc Real.pi⁻¹ * _ ≤ Real.pi⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 1 := inv_mul_cancel₀ Real.pi_pos.ne'
  have hz_re : ∀ φ ∈ Icc (min 0 θ) (max 0 θ),
      0 < (Complex.exp ((φ : ℂ) * Complex.I) / ((A⁻¹ : ℝ) : ℂ)).re := by
    intro φ hφ
    rw [show Complex.exp ((φ : ℂ) * Complex.I) / ((A⁻¹ : ℝ) : ℂ) =
      (A : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) by
        rw [Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr hA.ne'],
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    exact mul_pos hA (hcos_pos φ hφ)
  have hgl := Asymptotics.directionalBorelSum_eq_of_analytic_sector min_le_max hisOpen
    (fun t ht φ hφ ↦ hsector t ht φ hφ) differentiableOn_borelContNP
    (fun t ht φ hφ ↦ hbound t ht φ hφ) (Complex.ofReal_ne_zero.mpr (inv_ne_zero hA.ne')) hz_re
  rcases le_total 0 θ with h0θ | hθ0
  · simp only [min_eq_left h0θ, max_eq_right h0θ] at hgl
    rw [← hgl, directionalBorelSum_borelContNP_zero hA]
  · simp only [min_eq_right hθ0, max_eq_left hθ0] at hgl
    rw [hgl, directionalBorelSum_borelContNP_zero hA]

/-! ### Lateral Borel Resummation of the Perturbative Series (`borelContP`) -/

private lemma branch_cut_limit_pos {q : ℝ} (hq : 1 < q) :
    Tendsto
      (fun τ : ℝ ↦ (1 - (q : ℂ) * (1 + (τ : ℂ) * Complex.I)) ^ (-(1 : ℂ) / 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.I * (((q - 1) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ))) := by
  let z : ℝ → ℂ := fun τ ↦ 1 - (q : ℂ) * (1 + (τ : ℂ) * Complex.I)
  let w : ℝ → ℂ := fun τ ↦ (z τ) ^ (-(1 : ℂ) / 2)
  let L : ℝ := (q - 1) ^ (-(1 : ℝ) / 2)
  have hqm : 0 < q - 1 := sub_pos.mpr hq
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hqm _
  have hL_sq : L ^ 2 = (q - 1)⁻¹ := by
    dsimp only [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqm.le]
    norm_num
    exact Real.rpow_neg_one (q - 1)
  have hz_lim : Tendsto z (𝓝[>] 0) (𝓝 (((1 - q : ℝ) : ℂ))) := by
    have hcont : Continuous z := by fun_prop
    have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert h0 using 2
    dsimp only [z]; push_cast; ring
  have hw_sq_lim : Tendsto (fun τ : ℝ ↦ w τ ^ 2) (𝓝[>] 0) (𝓝 ((-((q - 1)⁻¹ : ℝ) : ℂ))) := by
    have hsq_eq : ∀ᶠ τ in 𝓝[>] (0 : ℝ), w τ ^ 2 = (z τ)⁻¹ := by
      filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
      have hne : z τ ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [z, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.I_im, mul_one,
          Complex.I_re, zero_sub, Complex.zero_im] at him
        nlinarith [hq, hτ]
      dsimp only [w]
      rw [sq, ← Complex.cpow_add _ _ hne,
        show (-(1 : ℂ) / 2 + -(1 : ℂ) / 2) = -1 by ring, Complex.cpow_neg_one]
    have hinv := hz_lim.inv₀ (Complex.ofReal_ne_zero.mpr (by linarith))
    refine hinv.congr' (by filter_upwards [hsq_eq] with τ hτ; exact hτ.symm) |>.trans ?_
    rw [show (((1 - q : ℝ) : ℂ))⁻¹ = ((-((q - 1)⁻¹ : ℝ) : ℝ) : ℂ) by
      push_cast; rw [← neg_sub (q : ℂ) 1, inv_neg]]
    push_cast; exact le_rfl
  have hnorm_sq_lim : Tendsto (fun τ : ℝ ↦ ‖w τ‖ ^ 2) (𝓝[>] 0) (𝓝 ((q - 1)⁻¹ : ℝ)) := by
    have hnorm_z : Tendsto (fun τ : ℝ ↦ ‖z τ‖) (𝓝[>] 0) (𝓝 (q - 1)) := by
      have h0 := continuous_norm.continuousAt.tendsto.comp hz_lim
      rwa [Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_sub] at h0
    have hnorm_inv : Tendsto (fun τ : ℝ ↦ ‖z τ‖⁻¹) (𝓝[>] 0) (𝓝 (q - 1)⁻¹) :=
      hnorm_z.inv₀ hqm.ne'
    refine hnorm_inv.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hz_pos : 0 < ‖z τ‖ := by
      rw [norm_pos_iff]
      intro h0
      have him := congrArg Complex.im h0
      simp only [z, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.I_im, mul_one,
        Complex.I_re, zero_sub, Complex.zero_im] at him
      nlinarith [hq, hτ]
    dsimp only [w]
    rw [show (-(1 : ℂ) / 2) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    norm_num
    exact (Real.rpow_neg_one ‖z τ‖).symm
  have hw_re_sq_lim : Tendsto (fun τ : ℝ ↦ (w τ).re ^ 2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hre2 := Complex.continuous_re.continuousAt.tendsto.comp hw_sq_lim
    have hsub := hnorm_sq_lim.add hre2
    have hhalf := hsub.const_mul (1 / 2 : ℝ)
    simp only [Complex.ofReal_re, Complex.neg_re, add_neg_cancel, mul_zero] at hhalf
    refine hhalf.congr' (Eventually.of_forall fun τ ↦ ?_)
    dsimp only
    rw [Function.comp_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      pow_two (w τ), Complex.mul_re]
    ring
  have hw_im_sq_lim : Tendsto (fun τ : ℝ ↦ (w τ).im ^ 2) (𝓝[>] 0) (𝓝 (L ^ 2)) := by
    have hre2 := Complex.continuous_re.continuousAt.tendsto.comp hw_sq_lim
    have hsub := hnorm_sq_lim.sub hre2
    have hhalf := hsub.const_mul (1 / 2 : ℝ)
    simp only [Complex.ofReal_re, Complex.neg_re, sub_neg_eq_add] at hhalf
    have hlim : 1 / 2 * ((q - 1)⁻¹ + (q - 1)⁻¹) = L ^ 2 := by rw [hL_sq]; ring
    rw [hlim] at hhalf
    refine hhalf.congr' (Eventually.of_forall fun τ ↦ ?_)
    dsimp only
    rw [Function.comp_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      pow_two (w τ), Complex.mul_re]
    ring
  have hw_re_lim : Tendsto (fun τ : ℝ ↦ (w τ).re) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have hsq := (Real.continuous_sqrt.continuousAt.tendsto.comp hw_re_sq_lim)
    rw [Real.sqrt_zero] at hsq
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hsq.congr fun τ ↦ ?_)
    rw [Function.comp_apply, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  have hw_im_pos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < (w τ).im := by
    filter_upwards [eventually_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hzim : (z τ).im < 0 := by
      simp only [z, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.I_im, mul_one,
        Complex.I_re, zero_sub]
      nlinarith [hq, hτ]
    have hzne : z τ ≠ 0 := fun h0 ↦ absurd (congrArg Complex.im h0) hzim.ne
    have harg_neg : (z τ).arg < 0 := Complex.arg_neg_iff.mpr hzim
    have harg_gt : -Real.pi < (z τ).arg := Complex.neg_pi_lt_arg (z τ)
    have htheta : -(1 / 2 : ℝ) * (z τ).arg ∈ Ioo 0 (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    have him_eq : ((-(1 : ℂ) / 2) * Complex.log (z τ)).im = -(1 / 2 : ℝ) * (z τ).arg := by
      have h1 : (-(1 : ℂ) / 2) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.log_im]
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hzne, mul_comm (Complex.log (z τ)), Complex.exp_im, him_eq]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi htheta.1
      (htheta.2.trans (by linarith [Real.pi_pos])))
  have hw_im_lim : Tendsto (fun τ : ℝ ↦ (w τ).im) (𝓝[>] 0) (𝓝 L) := by
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hw_im_sq_lim
    rw [Real.sqrt_sq hL_pos.le] at hsq
    refine hsq.congr' ?_
    filter_upwards [hw_im_pos] with τ hτ
    exact Real.sqrt_sq hτ.le
  have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto.comp hw_re_lim).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hw_im_lim).mul
      (tendsto_const_nhds (x := Complex.I)))
  rw [Complex.ofReal_zero, zero_add, mul_comm (L : ℂ) Complex.I] at hcomp
  exact hcomp.congr fun τ ↦ by
    simp only [Function.comp_apply]
    exact Complex.re_add_im (w τ)

/-- Exact evaluation of the upper lateral Borel–Laplace sum $S_\theta \Phi_p(A^{-1})$ for
every $A > 0$ and $\theta \in (0, \pi/2)$:
$S_\theta \Phi_p(A^{-1}) = Z_{\mathrm{thimble}}(A) + i Z_{\mathrm{np}}(A)$. -/
theorem directionalBorelSum_borelContP_pos {A θ : ℝ} (hA : 0 < A)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    Asymptotics.directionalBorelSum borelContP θ ((A⁻¹ : ℝ) : ℂ) =
      (usualPerturbativeThimbleIntegral A : ℂ) + Complex.I * (npThimbleIntegral A : ℂ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ × ℝ → ℂ := fun τ p ↦
    Complex.exp (-(A : ℂ) * (1 + (τ : ℂ) * Complex.I) * (p.1 : ℂ)) *
      ((betaKernelReal p.2 : ℝ) : ℂ) *
      (1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I)) ^ (-(1 : ℂ) / 2)
  let Flim : ℝ × ℝ → ℂ := fun p ↦
    ((Real.exp (-A * p.1) * betaKernelReal p.2 : ℝ) : ℂ) *
      if p.1 * p.2 < 1 then (((1 - p.1 * p.2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
      else if 1 < p.1 * p.2 then Complex.I * (((p.1 * p.2 - 1) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
      else 0
  have hF_meas : ∀ τ : ℝ, 0 < τ → AEStronglyMeasurable (F τ) (μ.prod ν) := by
    intro τ hτ
    have hcont : ContinuousOn (F τ) (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
      refine ((Continuous.continuousOn (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (betaKernelReal_continuousOn.comp continuous_snd.continuousOn
            fun (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) ↦ hp.2))).mul ?_
      intro p hp
      have hne_im : (1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I)).im ≠ 0 := by
        simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero,
          zero_add, Complex.add_im, Complex.I_im, mul_one, Complex.I_re, zero_sub]
        exact neg_ne_zero.mpr (mul_pos (mul_pos (mem_Ioi.mp hp.1) hp.2.1) hτ).ne'
      have hsp : 1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr hne_im)
      have hlin : Continuous (fun q : ℝ × ℝ ↦
          1 - (q.1 : ℂ) * (q.2 : ℂ) * (1 + (τ : ℂ) * Complex.I)) := by fun_prop
      have hcp : ContinuousAt (fun z : ℂ ↦ z ^ (-(1 : ℂ) / 2))
          (1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I)) :=
        (differentiableAt_id.cpow_const hsp).continuousAt
      exact (ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (-(1 : ℂ) / 2))
        (f := fun q : ℝ × ℝ ↦ 1 - (q.1 : ℂ) * (q.2 : ℂ) * (1 + (τ : ℂ) * Complex.I))
        hcp hlin.continuousAt).continuousWithinAt
    rw [show μ.prod ν = volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)
  have hF_bound : ∀ τ : ℝ, 0 < τ → ∀ᵐ p ∂(μ.prod ν), ‖F τ p‖ ≤ borelDomBound A p := by
    intro τ hτ
    have hae_pos : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
      rw [show μ.prod ν = volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
    filter_upwards [hae_pos, ae_prod_mul_ne_one] with p hp hne1
    have hnorm_exp : ‖Complex.exp (-(A : ℂ) * (1 + (τ : ℂ) * Complex.I) * (p.1 : ℂ))‖ =
        Real.exp (-A * p.1) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.add_re,
        Complex.one_re, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_im, Complex.neg_im,
        neg_zero, Complex.add_im, Complex.one_im, Complex.I_im, mul_one, zero_add, add_zero]
      ring
    have hnorm_cpow : ‖(1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I)) ^ (-(1 : ℂ) / 2)‖ ≤
        |1 - p.1 * p.2| ^ (-(1 : ℝ) / 2) := by
      rw [show (-(1 : ℂ) / 2) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_real]
      refine Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr hne1.symm)) ?_ (by norm_num)
      have hre : (1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I)).re = 1 - p.1 * p.2 := by
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.I_re, Complex.I_im,
          mul_one, add_zero, Complex.mul_im]
        ring
      simpa [hre] using
        Complex.abs_re_le_norm (1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I))
    rw [show F τ p = _ from rfl, norm_mul, norm_mul, hnorm_exp, Complex.norm_real,
      Real.norm_of_nonneg (betaKernelReal_nonneg hp.2)]
    rw [borelDomBound_apply]
    exact mul_le_mul_of_nonneg_left hnorm_cpow
      (mul_nonneg (Real.exp_pos _).le (betaKernelReal_nonneg hp.2))
  have hF_lim : ∀ᵐ p ∂(μ.prod ν), Tendsto (fun τ : ℝ ↦ F τ p) (𝓝[>] 0) (𝓝 (Flim p)) := by
    have hae_pos : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
      rw [show μ.prod ν = volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
    filter_upwards [hae_pos, ae_prod_mul_ne_one] with p hp hne1
    have hexp_lim : Tendsto
        (fun τ : ℝ ↦ Complex.exp (-(A : ℂ) * (1 + (τ : ℂ) * Complex.I) * (p.1 : ℂ)))
        (𝓝[>] 0) (𝓝 ((Real.exp (-A * p.1) : ℝ) : ℂ)) := by
      have hc : Continuous (fun τ : ℝ ↦
          Complex.exp (-(A : ℂ) * (1 + (τ : ℂ) * Complex.I) * (p.1 : ℂ))) := by fun_prop
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      convert (hc.continuousAt (x := (0 : ℝ))).tendsto using 2
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hcp_lim : Tendsto
        (fun τ : ℝ ↦ (1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I)) ^ (-(1 : ℂ) / 2))
        (𝓝[>] 0)
        (𝓝 (if p.1 * p.2 < 1 then (((1 - p.1 * p.2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
          else if 1 < p.1 * p.2 then Complex.I * (((p.1 * p.2 - 1) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
          else 0)) := by
      rcases lt_trichotomy (p.1 * p.2) 1 with hlt | heq | hgt
      · simp only [hlt, ↓reduceIte]
        have hc : ContinuousAt (fun z : ℂ ↦ z ^ (-(1 : ℂ) / 2)) ((1 - p.1 * p.2 : ℝ) : ℂ) :=
          (differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr
            (Or.inl (by simp; linarith)))).continuousAt
        have hz : Tendsto (fun τ : ℝ ↦ 1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I))
            (𝓝[>] 0) (𝓝 ((1 - p.1 * p.2 : ℝ) : ℂ)) := by
          have hc0 : Continuous (fun τ : ℝ ↦
              1 - (p.1 : ℂ) * (p.2 : ℂ) * (1 + (τ : ℂ) * Complex.I)) := by fun_prop
          refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
          convert (hc0.continuousAt (x := (0 : ℝ))).tendsto using 2; push_cast; ring
        have hc2 := hc.tendsto.comp hz
        rw [show (-(1 : ℂ) / 2) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (by linarith : 0 ≤ 1 - p.1 * p.2)] at hc2
        exact hc2.congr fun τ ↦ by simp only [Function.comp_apply]; push_cast; rfl
      · exact False.elim (hne1 heq)
      · simp only [not_lt_of_gt hgt, hgt, ↓reduceIte]
        convert branch_cut_limit_pos hgt using 2
        push_cast; ring
    have hmul := (hexp_lim.mul
      (tendsto_const_nhds (x := ((betaKernelReal p.2 : ℝ) : ℂ)))).mul hcp_lim
    convert hmul using 2
    dsimp only [Flim]
    push_cast; ring
  have hdom_tendsto : Tendsto (fun τ : ℝ ↦ ∫ p, F τ p ∂(μ.prod ν)) (𝓝[>] 0)
      (𝓝 (∫ p, Flim p ∂(μ.prod ν))) :=
    tendsto_integral_filter_of_dominated_convergence (borelDomBound A)
      (by filter_upwards [eventually_mem_nhdsWithin] with τ hτ; exact hF_meas τ hτ)
      (by filter_upwards [eventually_mem_nhdsWithin] with τ hτ; exact hF_bound τ hτ)
      (integrable_borelDomBound hA) hF_lim
  have hconst_eq : ∀ τ : ℝ, 0 < τ → Real.arctan τ ≤ θ →
      Asymptotics.directionalBorelSum borelContP θ ((A⁻¹ : ℝ) : ℂ) =
        ((A / Real.pi : ℝ) : ℂ) * (1 + (τ : ℂ) * Complex.I) * ∫ p, F τ p ∂(μ.prod ν) := by
    intro τ hτ hleθ
    let θ₀ := Real.arctan τ
    have hθ₀_pos : 0 < θ₀ := Real.arctan_pos.mpr hτ
    have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arctan_lt_pi_div_two τ
    have hsin_lb : ∀ φ ∈ Icc θ₀ θ, Real.sin θ₀ ≤ Real.sin φ := fun φ hφ ↦
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, hθ₀_pos], hθ₀_lt.le⟩
        ⟨by linarith [Real.pi_pos, hθ₀_pos, hφ.1], hφ.2.trans hθ.2.le⟩ hφ.1
    have hsin0 : 0 < Real.sin θ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (hθ₀_lt.trans (by linarith [Real.pi_pos]))
    have hcos_pos : ∀ φ ∈ Icc θ₀ θ, 0 < Real.cos φ := fun φ hφ ↦
      Real.cos_pos_of_mem_Ioo ⟨(hθ₀_pos.trans_le hφ.1).trans' (by linarith [Real.pi_pos]),
        hφ.2.trans_lt hθ.2⟩
    have hisOpen : IsOpen borelCutP := by
      have hset : borelCutP = Complex.im ⁻¹' {y : ℝ | y ≠ 0} ∪ Complex.re ⁻¹' Iio 1 :=
        Set.ext fun _ ↦ mem_borelCutP_iff
      rw [hset]
      exact (Complex.continuous_im.isOpen_preimage _ isOpen_ne).union
        (Complex.continuous_re.isOpen_preimage _ isOpen_Iio)
    have hgl := Asymptotics.directionalBorelSum_eq_of_analytic_sector hleθ hisOpen
      (fun t ht φ hφ ↦ by
        rw [mem_borelCutP_iff]
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · exact Or.inr (by simp)
        · left
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im]
          exact mul_ne_zero ht_pos.ne' (hsin0.trans_le (hsin_lb φ hφ)).ne')
      differentiableOn_borelContP
      (M := (Real.sin θ₀) ^ (-(1 : ℝ) / 2)) (σ := 0)
      (fun t ht φ hφ ↦ by
        rw [zero_mul, Real.exp_zero, mul_one, borelContP_apply]
        have hlb_im : ∀ u ∈ Ioo (0 : ℝ) 1,
            Real.sin θ₀ ≤ ‖1 - ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)‖ := by
          intro u hu
          have hznorm : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
          have hnormSq : ‖1 - ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)‖ ^ 2 =
              (t * u - Real.cos φ) ^ 2 + Real.sin φ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
              zero_sub, mul_zero, add_zero, Complex.exp_ofReal_mul_I_re,
              Complex.exp_ofReal_mul_I_im]
            linear_combination ((t * u) ^ 2 - 1) * hznorm
          have hle : Real.sin θ₀ ^ 2 ≤
              ‖1 - ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)‖ ^ 2 := by
            rw [hnormSq]
            nlinarith [hsin_lb φ hφ, hsin0, sq_nonneg (t * u - Real.cos φ)]
          exact le_of_sq_le_sq hle (norm_nonneg _)
        have hint_le : ‖∫ u in Ioo (0 : ℝ) 1,
            ((u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
              (1 - ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖ ≤
            Real.pi * (Real.sin θ₀) ^ (-(1 : ℝ) / 2) := by
          simp_rw [← betaKernelReal_apply]
          calc ‖∫ u in Ioo (0 : ℝ) 1, ((betaKernelReal u : ℝ) : ℂ) *
                  (1 - ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖
              ≤ ∫ u in Ioo (0 : ℝ) 1, ‖((betaKernelReal u : ℝ) : ℂ) *
                  (1 - ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^ (-(1 : ℂ) / 2)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ u in Ioo (0 : ℝ) 1, (Real.sin θ₀) ^ (-(1 : ℝ) / 2) * betaKernelReal u := by
                refine setIntegral_mono_on ?_ (betaKernelReal_integrableOn.const_mul _)
                  measurableSet_Ioo fun u hu ↦ ?_
                · have hcont : ContinuousOn (fun u : ℝ ↦ ((betaKernelReal u : ℝ) : ℂ) *
                      (1 - ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ)) ^
                        (-(1 : ℂ) / 2)) (Ioo 0 1) := by
                    refine (Complex.continuous_ofReal.comp_continuousOn
                      betaKernelReal_continuousOn).mul fun u hu ↦ ?_
                    have hsp : 1 - ((t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * (u : ℂ) ∈
                        Complex.slitPlane := by
                      rcases eq_or_lt_of_le ht with rfl | ht_pos
                      · simp [Complex.mem_slitPlane_iff]
                      · rw [Complex.mem_slitPlane_iff]; right
                        simp only [Complex.sub_im, Complex.one_im, Complex.mul_im,
                          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_sub,
                          mul_zero, zero_add, Complex.exp_ofReal_mul_I_im]
                        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht_pos.ne'
                          (hsin0.trans_le (hsin_lb φ hφ)).ne') hu.1.ne')
                    exact (((differentiableAt_const 1).sub
                      ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
                      (by simpa using hsp)).continuousAt.comp
                      Complex.continuous_ofReal.continuousAt |>.continuousWithinAt
                  refine (betaKernelReal_integrableOn.const_mul
                      ((Real.sin θ₀) ^ (-(1 : ℝ) / 2))).mono'
                    (hcont.aestronglyMeasurable measurableSet_Ioo).norm ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
                  rw [norm_norm, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (betaKernelReal_nonneg hu),
                    show (-(1 : ℂ) / 2) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
                    Complex.norm_cpow_real, mul_comm ((Real.sin θ₀) ^ (-(1 : ℝ) / 2))]
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_nonpos hsin0 (hlb_im u hu) (by norm_num))
                    (betaKernelReal_nonneg hu)
                · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaKernelReal_nonneg hu),
                    show (-(1 : ℂ) / 2) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
                    Complex.norm_cpow_real, mul_comm ((Real.sin θ₀) ^ (-(1 : ℝ) / 2))]
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_nonpos hsin0 (hlb_im u hu) (by norm_num))
                    (betaKernelReal_nonneg hu)
            _ = Real.pi * (Real.sin θ₀) ^ (-(1 : ℝ) / 2) := by
                rw [integral_const_mul, integral_betaKernelReal]; ring
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        calc Real.pi⁻¹ * _ ≤ Real.pi⁻¹ * (Real.pi * (Real.sin θ₀) ^ (-(1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = (Real.sin θ₀) ^ (-(1 : ℝ) / 2) := by field_simp [Real.pi_pos.ne'])
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero hA.ne'))
      (fun φ hφ ↦ by
        rw [show Complex.exp ((φ : ℂ) * Complex.I) / ((A⁻¹ : ℝ) : ℂ) =
          (A : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) by
            rw [Complex.ofReal_inv]; field_simp [Complex.ofReal_ne_zero.mpr hA.ne'],
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
        exact mul_pos hA (hcos_pos φ hφ))
    rw [← hgl, Asymptotics.directionalBorelSum_apply, smul_eq_mul]
    let c := Real.sqrt (1 + τ ^ 2)
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hexp_eq :
        Complex.exp ((θ₀ : ℂ) * Complex.I) = ((c⁻¹ : ℝ) : ℂ) * (1 + (τ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      have hcos_eq : Real.cos θ₀ = c⁻¹ := by
        dsimp only [θ₀, c]; rw [Real.cos_arctan, one_div]
      have hsin_eq : Real.sin θ₀ = τ * c⁻¹ := by
        dsimp only [θ₀, c]; rw [Real.sin_arctan, div_eq_mul_inv]
      rw [show (Complex.cos (θ₀ : ℂ)) = ((Real.cos θ₀ : ℝ) : ℂ) from
            (Complex.ofReal_cos θ₀).symm,
        show (Complex.sin (θ₀ : ℂ)) = ((Real.sin θ₀ : ℝ) : ℂ) from
            (Complex.ofReal_sin θ₀).symm,
        hcos_eq, hsin_eq]
      push_cast; ring
    have him : (fun r : ℝ ↦ c * r) '' Ioi 0 = Ioi 0 := by
      ext t; constructor
      · rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr
      · intro ht; exact ⟨t / c, div_pos ht hc, by field_simp [hc.ne']⟩
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
      (f := fun r : ℝ ↦ c * r) (convex_Ioi 0)
      (fun r _ ↦ (((hasDerivAt_id r).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt)
      (fun _ _ ↦ hc.ne')
      (fun t : ℝ ↦
        Complex.exp (-((t : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) / ((A⁻¹ : ℝ) : ℂ))) *
          borelContP ((t : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)))
    rw [him] at hch
    have hsimp_int : ∫ r in Ioi (0 : ℝ),
        |c| • (Complex.exp
            (-(((c * r : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) / ((A⁻¹ : ℝ) : ℂ))) *
          borelContP (((c * r : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) =
        (c : ℂ) * (Real.pi : ℂ)⁻¹ * ∫ p, F τ p ∂(μ.prod ν) := by
      have hfub : Integrable (fun p : ℝ × ℝ ↦ F τ p) (μ.prod ν) :=
        (integrable_borelDomBound hA).mono' (hF_meas τ hτ) (hF_bound τ hτ)
      rw [MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ F τ p) hfub,
        ← integral_const_mul ((c : ℂ) * (Real.pi : ℂ)⁻¹)]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [abs_of_pos hc, Complex.real_smul, borelContP_apply]
      have harg_eq : ((c * r : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) =
          (r : ℂ) * (1 + (τ : ℂ) * Complex.I) := by
        rw [hexp_eq]; push_cast; field_simp [hc.ne']
      have hexp_arg : -(((c * r : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) / ((A⁻¹ : ℝ) : ℂ)) =
          -(A : ℂ) * (1 + (τ : ℂ) * Complex.I) * (r : ℂ) := by
        rw [harg_eq, Complex.ofReal_inv]; field_simp [hA.ne']
      rw [hexp_arg, harg_eq, ← integral_const_mul]
      have hcongr_u : ∫ u in Ioo (0 : ℝ) 1,
          (Complex.exp (-(A : ℂ) * (1 + (τ : ℂ) * Complex.I) * (r : ℂ)) *
            ((betaKernelReal u : ℝ) : ℂ) *
            (1 - (r : ℂ) * (u : ℂ) * (1 + (τ : ℂ) * Complex.I)) ^ (-(1 : ℂ) / 2)) =
          Complex.exp (-(A : ℂ) * (1 + (τ : ℂ) * Complex.I) * (r : ℂ)) *
            ∫ u in Ioo (0 : ℝ) 1, ((u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
              (1 - (r : ℂ) * (1 + (τ : ℂ) * Complex.I) * (u : ℂ)) ^ (-(1 : ℂ) / 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [betaKernelReal_apply,
          show (r : ℂ) * (u : ℂ) * (1 + (τ : ℂ) * Complex.I) =
            (r : ℂ) * (1 + (τ : ℂ) * Complex.I) * (u : ℂ) by ring]
        ring
      rw [integral_const_mul (Real.pi : ℂ)⁻¹,
        ← mul_assoc (Complex.exp (-(A : ℂ) * (1 + (τ : ℂ) * Complex.I) * (r : ℂ))),
        mul_comm (Complex.exp (-(A : ℂ) * (1 + (τ : ℂ) * Complex.I) * (r : ℂ))) (Real.pi : ℂ)⁻¹,
        mul_assoc (Real.pi : ℂ)⁻¹, ← hcongr_u, ← mul_assoc (c : ℂ)]
    have hsmul : ∫ t in Ioi (0 : ℝ),
        Complex.exp (-((t : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) / ((A⁻¹ : ℝ) : ℂ))) •
          borelContP ((t : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) =
        (c : ℂ) * (Real.pi : ℂ)⁻¹ * ∫ p, F τ p ∂(μ.prod ν) := by
      simpa only [smul_eq_mul] using hch.trans hsimp_int
    rw [hsmul, hexp_eq]
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast; field_simp [hc_ne, hA_ne, hpi_ne]
  have hconst_tendsto :
      Tendsto (fun _ : ℝ ↦ Asymptotics.directionalBorelSum borelContP θ ((A⁻¹ : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((A / Real.pi : ℝ) : ℂ) * ∫ p, Flim p ∂(μ.prod ν))) := by
    have hpref : Tendsto (fun τ : ℝ ↦ ((A / Real.pi : ℝ) : ℂ) * (1 + (τ : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (((A / Real.pi : ℝ) : ℂ))) := by
      have hc : Continuous (fun τ : ℝ ↦ ((A / Real.pi : ℝ) : ℂ) * (1 + (τ : ℂ) * Complex.I)) := by
        fun_prop
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      convert (hc.continuousAt (x := (0 : ℝ))).tendsto using 2; simp
    have hmul := hpref.mul hdom_tendsto
    refine hmul.congr' ?_
    have hnear : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 (Real.tan θ) := by
      have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
      exact Ioo_mem_nhdsGT htan
    filter_upwards [hnear] with τ hτ
    have harctan : Real.arctan τ ≤ θ := by
      calc Real.arctan τ ≤ Real.arctan (Real.tan θ) := Real.arctan_mono hτ.2.le
        _ = θ := Real.arctan_tan (hθ.1.trans' (by linarith [Real.pi_pos])) hθ.2
    exact (hconst_eq τ hτ.1 harctan).symm
  have hL_eq : Asymptotics.directionalBorelSum borelContP θ ((A⁻¹ : ℝ) : ℂ) =
      ((A / Real.pi : ℝ) : ℂ) * ∫ p, Flim p ∂(μ.prod ν) :=
    tendsto_nhds_unique tendsto_const_nhds hconst_tendsto
  rw [hL_eq]
  -- Evaluate ∫ Flim = (π/A) * usualPerturbativeThimbleIntegral A + i * (π/A) * npThimbleIntegral A
  let Fre : ℝ × ℝ → ℝ := fun p ↦
    if p.1 * p.2 < 1 then
      Real.exp (-A * p.1) * betaKernelReal p.2 * (1 - p.1 * p.2) ^ (-(1 : ℝ) / 2)
    else 0
  let Fim : ℝ × ℝ → ℝ := fun p ↦
    if 1 < p.1 * p.2 then
      Real.exp (-A * p.1) * betaKernelReal p.2 * (p.1 * p.2 - 1) ^ (-(1 : ℝ) / 2)
    else 0
  have hFre_int : Integrable Fre (μ.prod ν) := by
    refine (integrable_borelDomBound hA).mono ?_ ?_
    · have hm1 : Measurable Fre := by
        dsimp only [Fre]
        simp_rw [betaKernelReal_apply]
        refine Measurable.ite (measurableSet_lt (continuous_fst.mul continuous_snd).measurable
          measurable_const) ?_ measurable_const
        exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable).mul
          ((continuous_snd.measurable.pow_const _).mul
            ((continuous_const.sub continuous_snd).measurable.pow_const _))).mul
          ((continuous_const.sub (continuous_fst.mul continuous_snd)).measurable.pow_const _)
      exact hm1.aestronglyMeasurable
    · have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
        rw [show μ.prod ν = volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) by
          rw [Measure.volume_eq_prod, Measure.prod_restrict]]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
      filter_upwards [hae] with p hp
      dsimp only [Fre]
      rw [borelDomBound_apply]
      by_cases hlt : p.1 * p.2 < 1
      · simp only [hlt, ↓reduceIte, abs_of_pos (sub_pos.mpr hlt)]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (betaKernelReal_nonneg hp.2)) (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _))]
      · simp only [hlt, ↓reduceIte, norm_zero]
        exact norm_nonneg _
  have hFim_int : Integrable Fim (μ.prod ν) := by
    refine (integrable_borelDomBound hA).mono ?_ ?_
    · have hm1 : Measurable Fim := by
        dsimp only [Fim]
        simp_rw [betaKernelReal_apply]
        refine Measurable.ite (measurableSet_lt measurable_const
          (continuous_fst.mul continuous_snd).measurable) ?_ measurable_const
        exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable).mul
          ((continuous_snd.measurable.pow_const _).mul
            ((continuous_const.sub continuous_snd).measurable.pow_const _))).mul
          (((continuous_fst.mul continuous_snd).sub continuous_const).measurable.pow_const _)
      exact hm1.aestronglyMeasurable
    · have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
        rw [show μ.prod ν = volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) by
          rw [Measure.volume_eq_prod, Measure.prod_restrict]]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
      filter_upwards [hae] with p hp
      dsimp only [Fim]
      rw [borelDomBound_apply]
      by_cases hgt : 1 < p.1 * p.2
      · simp only [hgt, ↓reduceIte, abs_of_neg (sub_neg.mpr hgt), neg_sub]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (betaKernelReal_nonneg hp.2)) (Real.rpow_nonneg (sub_nonneg.mpr hgt.le) _))]
      · simp only [hgt, ↓reduceIte, norm_zero]
        exact norm_nonneg _
  have hFlim_eq : Flim = fun p ↦ ((Fre p : ℝ) : ℂ) + Complex.I * ((Fim p : ℝ) : ℂ) := by
    ext p
    dsimp only [Flim, Fre, Fim]
    by_cases hlt : p.1 * p.2 < 1
    · have hngt : ¬ 1 < p.1 * p.2 := not_lt_of_gt hlt
      simp only [hlt, hngt, ↓reduceIte]; push_cast; ring
    · by_cases hgt : 1 < p.1 * p.2
      · simp only [hlt, hgt, ↓reduceIte]; push_cast; ring
      · simp [hlt, hgt]
  rw [hFlim_eq]
  dsimp only
  have hFreℂ : Integrable (fun p : ℝ × ℝ ↦ (Fre p : ℂ)) (μ.prod ν) := hFre_int.ofReal
  have hFimℂ : Integrable (fun p : ℝ × ℝ ↦ Complex.I * (Fim p : ℂ)) (μ.prod ν) :=
    hFim_int.ofReal.const_mul Complex.I
  rw [MeasureTheory.integral_add hFreℂ hFimℂ, integral_complex_ofReal, integral_const_mul,
    integral_complex_ofReal]
  -- Evaluate ∫ Fre and ∫ Fim via laplace_rpow_convolution
  have hRe_val : (A / Real.pi) * ∫ p, Fre p ∂(μ.prod ν) = usualPerturbativeThimbleIntegral A := by
    have hconv := laplace_rpow_convolution hA measurableSet_Ioo Ioo_subset_Ioi_self
      (integrableOn_pert_laplace hA)
    have h_eq : ∫ p, Fre p ∂(μ.prod ν) =
        ∫ r in Ioi (0 : ℝ), Real.exp (-A * r) * ∫ u in Ioo (0 : ℝ) 1,
          if r * u ∈ Ioo (0 : ℝ) 1 then
            r ^ (1 / 2 : ℝ) * betaKernelReal (r * u) * (1 - u) ^ (-(1 : ℝ) / 2)
          else 0 := by
      rw [MeasureTheory.integral_prod Fre hFre_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hru_mem : r * u ∈ Ioo (0 : ℝ) 1 ↔ r * u < 1 :=
        ⟨fun h ↦ h.2, fun h ↦ ⟨mul_pos hr hu.1, h⟩⟩
      dsimp only [Fre]
      simp only [hru_mem]
      by_cases hru : r * u < 1
      · simp only [hru, ↓reduceIte]
        simp_rw [betaKernelReal_apply]
        rw [Real.mul_rpow hr.le hu.1.le, ← mul_assoc]
        have hrr : r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add hr, show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        calc Real.exp (-A * r) * u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) *
                (1 - r * u) ^ (-(1 : ℝ) / 2)
            = Real.exp (-A * r) * (1 * u ^ (-(1 : ℝ) / 2) * (1 - r * u) ^ (-(1 : ℝ) / 2) *
                (1 - u) ^ (-(1 : ℝ) / 2)) := by ring
          _ = Real.exp (-A * r) * ((r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2)) *
                u ^ (-(1 : ℝ) / 2) * (1 - r * u) ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2)) := by
                rw [hrr]
          _ = _ := by ring
      · simp [hru]
    rw [h_eq, ← hconv, ← mul_assoc, mul_sqrt_div hA, usualPerturbativeThimbleIntegral_eq_laplace A,
      intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    simp_rw [betaKernelReal_apply]
  have hIm_val : (A / Real.pi) * ∫ p, Fim p ∂(μ.prod ν) = npThimbleIntegral A := by
    have hconv := laplace_rpow_convolution hA measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)
      (integrableOn_shifted_np_laplace hA)
    have h_eq : ∫ p, Fim p ∂(μ.prod ν) =
        ∫ r in Ioi (0 : ℝ), Real.exp (-A * r) * ∫ u in Ioo (0 : ℝ) 1,
          if r * u ∈ Ioi (1 : ℝ) then
            r ^ (1 / 2 : ℝ) * ((r * u) ^ (-(1 : ℝ) / 2) * (r * u - 1) ^ (-(1 : ℝ) / 2)) *
              (1 - u) ^ (-(1 : ℝ) / 2)
          else 0 := by
      rw [MeasureTheory.integral_prod Fim hFim_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp only [Fim]
      by_cases hru : 1 < r * u
      · simp only [mem_Ioi, hru, ↓reduceIte]
        rw [betaKernelReal_apply, Real.mul_rpow hr.le hu.1.le, ← mul_assoc]
        have hrr : r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add hr, show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        calc Real.exp (-A * r) * u ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2) *
                (r * u - 1) ^ (-(1 : ℝ) / 2)
            = Real.exp (-A * r) * (1 * u ^ (-(1 : ℝ) / 2) * (r * u - 1) ^ (-(1 : ℝ) / 2) *
                (1 - u) ^ (-(1 : ℝ) / 2)) := by ring
          _ = Real.exp (-A * r) * ((r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2)) *
                u ^ (-(1 : ℝ) / 2) * (r * u - 1) ^ (-(1 : ℝ) / 2) * (1 - u) ^ (-(1 : ℝ) / 2)) := by
                rw [hrr]
          _ = _ := by ring
      · simp [mem_Ioi, hru]
    have hnp_eq : npThimbleIntegral A =
        Real.sqrt (A / Real.pi) *
          ∫ s in Ioi (1 : ℝ),
            Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (s - 1) ^ (-(1 : ℝ) / 2)) := by
      have h := npThimbleIntegral_eq_laplace A
      have h2 : npThimbleIntegral A = Real.exp (-A) * (Real.exp A * npThimbleIntegral A) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [h2, h, integral_shifted_np_laplace]; ring
    rw [h_eq, ← hconv, ← mul_assoc, mul_sqrt_div hA, hnp_eq]
  calc ((A / Real.pi : ℝ) : ℂ) *
        (((∫ p, Fre p ∂(μ.prod ν) : ℝ) : ℂ) + Complex.I * ((∫ p, Fim p ∂(μ.prod ν) : ℝ) : ℂ))
      = (((A / Real.pi * ∫ p, Fre p ∂(μ.prod ν) : ℝ) : ℂ)) +
          Complex.I * (((A / Real.pi * ∫ p, Fim p ∂(μ.prod ν) : ℝ) : ℂ)) := by push_cast; ring
    _ = (usualPerturbativeThimbleIntegral A : ℂ) + Complex.I * (npThimbleIntegral A : ℂ) := by
        rw [hRe_val, hIm_val]

/-- Conjugation symmetry $\widetilde{B\Phi_p}(\overline{t}) = \overline{\widetilde{B\Phi_p}(t)}$
on the cut plane $\mathbb{C} \setminus [1, \infty)$. -/
theorem borelContP_conj {t : ℂ} (ht : t ∈ borelCutP) :
    borelContP (conj t) = conj (borelContP t) := by
  rw [borelContP_apply, borelContP_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  have hsp : 1 - t * (u : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases mem_borelCutP_iff.mp ht with him | hre
    · right; simp [mul_ne_zero him hu.1.ne']
    · left
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith [hu.1, hu.2, mul_le_of_le_one_right (le_max_left 0 t.re) hu.2.le]
  have harg : (1 - t * (u : ℂ)).arg ≠ Real.pi := fun h ↦ by
    have h0 := (Complex.arg_eq_pi_iff.mp h)
    rcases Complex.mem_slitPlane_iff.mp hsp with hpos | him
    · linarith
    · exact him h0.2
  have h1 : conj (1 - t * (u : ℂ)) = 1 - conj t * (u : ℂ) := by
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal]
  have h2 : conj (-(1 : ℂ) / 2) = -(1 : ℂ) / 2 := by
    rw [map_div₀, map_neg, map_one, map_ofNat]
  rw [← h1, Complex.conj_cpow _ _ harg, h2]

/-- Exact evaluation of the lower lateral Borel–Laplace sum $S_\theta \Phi_p(A^{-1})$ for
every $A > 0$ and $\theta \in (-\pi/2, 0)$:
$S_\theta \Phi_p(A^{-1}) = Z_{\mathrm{thimble}}(A) - i Z_{\mathrm{np}}(A)$. -/
theorem directionalBorelSum_borelContP_neg {A θ : ℝ} (hA : 0 < A)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    Asymptotics.directionalBorelSum borelContP θ ((A⁻¹ : ℝ) : ℂ) =
      (usualPerturbativeThimbleIntegral A : ℂ) - Complex.I * (npThimbleIntegral A : ℂ) := by
  have hpos_mem : -θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hpos := directionalBorelSum_borelContP_pos hA hpos_mem
  have hconj_arg : conj (((-θ : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by simp
  have hconj : Asymptotics.directionalBorelSum borelContP θ ((A⁻¹ : ℝ) : ℂ) =
      conj (Asymptotics.directionalBorelSum borelContP (-θ) ((A⁻¹ : ℝ) : ℂ)) := by
    rw [Asymptotics.directionalBorelSum_apply, Asymptotics.directionalBorelSum_apply, smul_eq_mul,
      smul_eq_mul, map_mul, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, hconj_arg,
      ← integral_conj]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
    congr 1
    · congr 1
      rw [map_neg, map_div₀, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        hconj_arg]
    · have ht_mem : (t : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ∈ borelCutP := by
        rw [mem_borelCutP_iff]
        left
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
        exact mul_ne_zero ht.ne'
          (Real.sin_pos_of_pos_of_lt_pi hpos_mem.1
            (hpos_mem.2.trans (by linarith [Real.pi_pos]))).ne'
      rw [← borelContP_conj ht_mem]
      congr 1
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hconj_arg]
  rw [hconj, hpos, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **Stokes discontinuity** across the positive real Stokes ray $\theta = 0$:
$$S_{\theta_+} \Phi_p(A^{-1}) - S_{\theta_-} \Phi_p(A^{-1}) = 2i Z_{\mathrm{np}}(A).$$ -/
theorem directionalBorelSum_borelContP_stokes_jump {A θ_pos θ_neg : ℝ} (hA : 0 < A)
    (hpos : θ_pos ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (hneg : θ_neg ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    Asymptotics.directionalBorelSum borelContP θ_pos ((A⁻¹ : ℝ) : ℂ) -
        Asymptotics.directionalBorelSum borelContP θ_neg ((A⁻¹ : ℝ) : ℂ) =
      2 * Complex.I * (npThimbleIntegral A : ℂ) := by
  rw [directionalBorelSum_borelContP_pos hA hpos, directionalBorelSum_borelContP_neg hA hneg]
  ring

/-! ### Exact Lateral Borel Transseries Identities (Eqs. (8) and (26)) -/

/-- Exact undeformed transseries representation (Eq. (8), `Text-Instanton.tex:118-126`) for
$\theta \in (0, \pi/2)$ with Stokes constants $\sigma_0 = 1$ and $\sigma_1 = -i$:
$$Z_U(g) = S_\theta \Phi_p(g^2) - i e^{-1/g^2} S_\theta \Phi_{np}(g^2).$$ -/
theorem usualPartitionIntegral_eq_lateralBorel_pos {g θ : ℝ} (hg : 0 < g)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    (usualPartitionIntegral g : ℂ) =
      (1 : ℂ) * Asymptotics.directionalBorelSum borelContP θ ((g ^ 2 : ℝ) : ℂ) +
        (-Complex.I) * Complex.exp (-((g ^ 2)⁻¹ : ℝ)) *
          Asymptotics.directionalBorelSum borelContNP θ ((g ^ 2 : ℝ) : ℂ) := by
  have hA : 0 < (g ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hg)
  have hinv : ((((g ^ 2)⁻¹ : ℝ)⁻¹ : ℝ) : ℂ) = ((g ^ 2 : ℝ) : ℂ) := by rw [inv_inv]
  have hP := directionalBorelSum_borelContP_pos hA hθ
  have hNP := directionalBorelSum_borelContNP_eq hA ⟨hθ.1.trans' (by linarith [Real.pi_pos]), hθ.2⟩
  rw [hinv] at hP hNP
  rw [hP, hNP, usualPartitionIntegral_eq_pertThimble hg]
  have hcomb : Complex.exp (-(((g ^ 2)⁻¹ : ℝ) : ℂ)) *
      ((Real.exp (g ^ 2)⁻¹ * npThimbleIntegral (g ^ 2)⁻¹ : ℝ) : ℂ) =
      (npThimbleIntegral (g ^ 2)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc (usualPerturbativeThimbleIntegral (g ^ 2)⁻¹ : ℂ)
      = (usualPerturbativeThimbleIntegral (g ^ 2)⁻¹ : ℂ) +
          Complex.I * (npThimbleIntegral (g ^ 2)⁻¹ : ℂ) +
          (-Complex.I) * (npThimbleIntegral (g ^ 2)⁻¹ : ℂ) := by ring
    _ = 1 * ((usualPerturbativeThimbleIntegral (g ^ 2)⁻¹ : ℂ) +
            Complex.I * (npThimbleIntegral (g ^ 2)⁻¹ : ℂ)) +
          (-Complex.I) * (Complex.exp (-(((g ^ 2)⁻¹ : ℝ) : ℂ)) *
            ((Real.exp (g ^ 2)⁻¹ * npThimbleIntegral (g ^ 2)⁻¹ : ℝ) : ℂ)) := by
          rw [hcomb]; ring
    _ = _ := by ring

/-- Exact undeformed transseries representation (Eq. (8), `Text-Instanton.tex:118-126`) for
$\theta \in (-\pi/2, 0)$ with Stokes constants $\sigma_0 = 1$ and $\sigma_1 = +i$:
$$Z_U(g) = S_\theta \Phi_p(g^2) + i e^{-1/g^2} S_\theta \Phi_{np}(g^2).$$ -/
theorem usualPartitionIntegral_eq_lateralBorel_neg {g θ : ℝ} (hg : 0 < g)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    (usualPartitionIntegral g : ℂ) =
      (1 : ℂ) * Asymptotics.directionalBorelSum borelContP θ ((g ^ 2 : ℝ) : ℂ) +
        Complex.I * Complex.exp (-((g ^ 2)⁻¹ : ℝ)) *
          Asymptotics.directionalBorelSum borelContNP θ ((g ^ 2 : ℝ) : ℂ) := by
  have hA : 0 < (g ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hg)
  have hinv : ((((g ^ 2)⁻¹ : ℝ)⁻¹ : ℝ) : ℂ) = ((g ^ 2 : ℝ) : ℂ) := by rw [inv_inv]
  have hP := directionalBorelSum_borelContP_neg hA hθ
  have hNP := directionalBorelSum_borelContNP_eq hA ⟨hθ.1, hθ.2.trans (by positivity)⟩
  rw [hinv] at hP hNP
  rw [hP, hNP, usualPartitionIntegral_eq_pertThimble hg]
  have hcomb : Complex.exp (-(((g ^ 2)⁻¹ : ℝ) : ℂ)) *
      ((Real.exp (g ^ 2)⁻¹ * npThimbleIntegral (g ^ 2)⁻¹ : ℝ) : ℂ) =
      (npThimbleIntegral (g ^ 2)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc (usualPerturbativeThimbleIntegral (g ^ 2)⁻¹ : ℂ)
      = (usualPerturbativeThimbleIntegral (g ^ 2)⁻¹ : ℂ) -
          Complex.I * (npThimbleIntegral (g ^ 2)⁻¹ : ℂ) +
          Complex.I * (npThimbleIntegral (g ^ 2)⁻¹ : ℂ) := by ring
    _ = 1 * ((usualPerturbativeThimbleIntegral (g ^ 2)⁻¹ : ℂ) -
            Complex.I * (npThimbleIntegral (g ^ 2)⁻¹ : ℂ)) +
          Complex.I * (Complex.exp (-(((g ^ 2)⁻¹ : ℝ) : ℂ)) *
            ((Real.exp (g ^ 2)⁻¹ * npThimbleIntegral (g ^ 2)⁻¹ : ℝ) : ℂ)) := by
          rw [hcomb]; ring
    _ = _ := by ring

/-- Exact $\delta$-deformed transseries representation (Eq. (26), `Text-Instanton.tex:226-234`)
for $|\delta| < 1$, $g > 0$, and $\theta \in (0, \pi/2)$ with Stokes constants $\sigma_0 = 1$ and
$\sigma_1 = -i$:
$$Z(\delta, g) = S_\theta \Phi_p(A(\delta, g^2)^{-1}) -
i e^{-A(\delta, g^2)} S_\theta \Phi_{np}(A(\delta, g^2)^{-1}).$$ -/
theorem deformedPartitionIntegral_eq_lateralBorel_pos {δ g θ : ℝ} (hδ : |δ| < 1) (hg : 0 < g)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    (deformedPartitionIntegral δ g : ℂ) =
      (1 : ℂ) *
          Asymptotics.directionalBorelSum borelContP θ (((effectiveCouplingInv δ g)⁻¹ : ℝ) : ℂ) +
        (-Complex.I) * Complex.exp (-((effectiveCouplingInv δ g : ℝ) : ℂ)) *
          Asymptotics.directionalBorelSum borelContNP θ
            (((effectiveCouplingInv δ g)⁻¹ : ℝ) : ℂ) := by
  have h1d : 0 < 1 - δ ^ 2 := by nlinarith [abs_lt.mp hδ]
  have hA : 0 < effectiveCouplingInv δ g := by
    rw [effectiveCouplingInv_apply]
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos hg)) (Real.sqrt_pos.mpr h1d)
  have hP := directionalBorelSum_borelContP_pos hA hθ
  have hNP := directionalBorelSum_borelContNP_eq hA ⟨hθ.1.trans' (by linarith [Real.pi_pos]), hθ.2⟩
  rw [hP, hNP, deformedPartitionIntegral_eq_pertThimble hg hδ]
  have hcomb : Complex.exp (-((effectiveCouplingInv δ g : ℝ) : ℂ)) *
      ((Real.exp (effectiveCouplingInv δ g) *
        npThimbleIntegral (effectiveCouplingInv δ g) : ℝ) : ℂ) =
      (npThimbleIntegral (effectiveCouplingInv δ g) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc (usualPerturbativeThimbleIntegral (effectiveCouplingInv δ g) : ℂ)
      = (usualPerturbativeThimbleIntegral (effectiveCouplingInv δ g) : ℂ) +
          Complex.I * (npThimbleIntegral (effectiveCouplingInv δ g) : ℂ) +
          (-Complex.I) * (npThimbleIntegral (effectiveCouplingInv δ g) : ℂ) := by ring
    _ = 1 * ((usualPerturbativeThimbleIntegral (effectiveCouplingInv δ g) : ℂ) +
            Complex.I * (npThimbleIntegral (effectiveCouplingInv δ g) : ℂ)) +
          (-Complex.I) * (Complex.exp (-((effectiveCouplingInv δ g : ℝ) : ℂ)) *
            ((Real.exp (effectiveCouplingInv δ g) *
              npThimbleIntegral (effectiveCouplingInv δ g) : ℝ) : ℂ)) := by
          rw [hcomb]; ring
    _ = _ := by ring

/-- Exact $\delta$-deformed transseries representation (Eq. (26), `Text-Instanton.tex:226-234`)
for $|\delta| < 1$, $g > 0$, and $\theta \in (-\pi/2, 0)$ with Stokes constants $\sigma_0 = 1$ and
$\sigma_1 = +i$:
$$Z(\delta, g) = S_\theta \Phi_p(A(\delta, g^2)^{-1}) +
i e^{-A(\delta, g^2)} S_\theta \Phi_{np}(A(\delta, g^2)^{-1}).$$ -/
theorem deformedPartitionIntegral_eq_lateralBorel_neg {δ g θ : ℝ} (hδ : |δ| < 1) (hg : 0 < g)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    (deformedPartitionIntegral δ g : ℂ) =
      (1 : ℂ) *
          Asymptotics.directionalBorelSum borelContP θ (((effectiveCouplingInv δ g)⁻¹ : ℝ) : ℂ) +
        Complex.I * Complex.exp (-((effectiveCouplingInv δ g : ℝ) : ℂ)) *
          Asymptotics.directionalBorelSum borelContNP θ
            (((effectiveCouplingInv δ g)⁻¹ : ℝ) : ℂ) := by
  have h1d : 0 < 1 - δ ^ 2 := by nlinarith [abs_lt.mp hδ]
  have hA : 0 < effectiveCouplingInv δ g := by
    rw [effectiveCouplingInv_apply]
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos hg)) (Real.sqrt_pos.mpr h1d)
  have hP := directionalBorelSum_borelContP_neg hA hθ
  have hNP := directionalBorelSum_borelContNP_eq hA ⟨hθ.1, hθ.2.trans (by positivity)⟩
  rw [hP, hNP, deformedPartitionIntegral_eq_pertThimble hg hδ]
  have hcomb : Complex.exp (-((effectiveCouplingInv δ g : ℝ) : ℂ)) *
      ((Real.exp (effectiveCouplingInv δ g) *
        npThimbleIntegral (effectiveCouplingInv δ g) : ℝ) : ℂ) =
      (npThimbleIntegral (effectiveCouplingInv δ g) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc (usualPerturbativeThimbleIntegral (effectiveCouplingInv δ g) : ℂ)
      = (usualPerturbativeThimbleIntegral (effectiveCouplingInv δ g) : ℂ) -
          Complex.I * (npThimbleIntegral (effectiveCouplingInv δ g) : ℂ) +
          Complex.I * (npThimbleIntegral (effectiveCouplingInv δ g) : ℂ) := by ring
    _ = 1 * ((usualPerturbativeThimbleIntegral (effectiveCouplingInv δ g) : ℂ) -
            Complex.I * (npThimbleIntegral (effectiveCouplingInv δ g) : ℂ)) +
          Complex.I * (Complex.exp (-((effectiveCouplingInv δ g : ℝ) : ℂ)) *
            ((Real.exp (effectiveCouplingInv δ g) *
              npThimbleIntegral (effectiveCouplingInv δ g) : ℝ) : ℂ)) := by
          rw [hcomb]; ring
    _ = _ := by ring

end Papers.arxiv_2207_14407
