module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lautzenheiser, "A Note on Fourier
   Eigenfunctions in Four Dimensions", arXiv:2208.14534, https://arxiv.org/abs/2208.14534.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2208_14534.EigenfunctionPlusContour
public import Papers.arxiv_2208_14534.EigenfunctionPlusLaplace
public import Papers.arxiv_2208_14534.ModularPhi
public import Papers.arxiv_2208_14534.ThetaAndDiscriminant

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Radial Schwartz `+1` Fourier Eigenfunction $f_+$ in Four Dimensions

This module completes Section 2 of Daniel Lautzenheiser's *A Note on Fourier Eigenfunctions in Four
Dimensions* (`arXiv:2208.14534`), establishing the regularized representation of $a(r)$ for all
$r \ge 0$, the real-valued radial Schwartz `+1` Fourier eigenfunction $f_+(r) = i a(r)$ on
$\mathbb{R}^4$, its exact sign radius $r_{f_+} = \sqrt{2}$, its vanishing at $0$ (hence failure of
positive definiteness), and Proposition 1, all under standard Lean axioms.

## Main declarations

- Regularized representation (`r ≥ 0`): `aRegIntegral`, `aRegIntegral_def`,
  `aRegIntegral_integrableOn`, `aReg`, `aReg_def`, `aContour_eq_aReg`, `aContour_zero`,
  `aContour_sqrt_two`.
- Real radial Schwartz `+1` eigenfunction and Proposition 1: `fPlus`, `fPlus_def`, `fPlus_ofReal`,
  `fPlusSchwartz`, `fPlusSchwartz_apply`, `fPlusSchwartz_radial`, `fPlusSchwartzC`,
  `fPlusSchwartzC_apply`, `fourier_fPlusSchwartzC`, `fourier_fPlusSchwartz`, `fPlus_eq_laplace`,
  `fPlus_nonneg_of_sqrt_two_le`, `exists_fPlus_neg_between`, `signRadius_fPlusSchwartz`,
  `fPlus_zero`, `fPlusSchwartz_zero`, `fPlus_not_positive_definite`,
  `proposition_plus_eigenfunction`.

## Source correspondence

- `modularv4.tex`, Section 2 (Proposition 1, regularized formula for
  all $r \ge 0$, sign radius $r_{f_+} = \sqrt{2}$, and failure of positive definiteness).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped FourierTransform Real

namespace Papers.arxiv_2208_14534

private lemma norm_cexp_neg_pi_r_sq_t (r t : ℝ) :
    ‖Complex.exp (-(Real.pi * (r : ℂ) ^ 2 * (t : ℂ)))‖ = Real.exp (-(Real.pi * r ^ 2 * t)) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal]

private lemma Ioi_zero_ae_eq_Ioo_union_Ioi :
    Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
  have hset : Set.Ioi (0 : ℝ) \ {1} = Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨ht0, ht1⟩
      rcases lt_or_gt_of_ne ht1 with h | h
      · exact Or.inl ⟨ht0, h⟩
      · exact Or.inr h
    · rintro (⟨ht0, ht1⟩ | ht1)
      · exact ⟨ht0, ht1.ne⟩
      · exact ⟨lt_trans zero_lt_one ht1, ht1.ne'⟩
  rw [← hset]
  exact (MeasureTheory.sdiff_ae_eq_self.mpr (by simp)).symm

/-! ### 1. Regularized Representation (`r ≥ 0`) and Boundary Values at `0` and `√2` -/

/-- Regularized Laplace remainder integral converging for all $r \ge 0$:
$\int_0^\infty (\varphi(i t) - e^{2\pi t} + 24) e^{-\pi r^2 t}\,dt$. -/
noncomputable def aRegIntegral (r : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24) *
      Complex.exp (-(Real.pi * r ^ 2 * t))

/-- Definitional unfolding of `aRegIntegral`. -/
lemma aRegIntegral_def (r : ℝ) :
    aRegIntegral r =
      ∫ t in Set.Ioi (0 : ℝ),
        (phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24) *
          Complex.exp (-(Real.pi * r ^ 2 * t)) := by
  rfl

private lemma aRegKernel_integrableOn :
    IntegrableOn (fun t : ℝ ↦ phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24)
      (Set.Ioi (0 : ℝ)) := by
  rw [integrableOn_congr_set_ae Ioi_zero_ae_eq_Ioo_union_Ioi]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C, hC, hbd⟩ := norm_phi_I_mul_le_of_le_one
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable
        (((differentiableOn_phi.continuousOn.comp (by fun_prop) fun t (ht : t ∈ Set.Ioo 0 1) ↦ by
          simpa using ht.1).sub (by fun_prop)).add continuousOn_const) measurableSet_Ioo
    refine (integrableOn_const (C := C + Real.exp (2 * Real.pi) + 24) (by simp)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hphi := hbd t ht.1 ht.2.le
    have hexp1 : Real.exp (-Real.pi / t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
        ht.1.le)
    have hexp2 : ‖Complex.exp (2 * Real.pi * (t : ℂ))‖ ≤ Real.exp (2 * Real.pi) := by
      rw [Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * (t : ℂ)).re = 2 * Real.pi * t := by
        simp [Complex.mul_re]
      rw [hre]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, ht.2])
    have htri : ‖phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24‖ ≤
        ‖phi (Complex.I * t)‖ + ‖Complex.exp (2 * Real.pi * t)‖ + 24 := by
      have h1 := norm_add_le (phi (Complex.I * t) - Complex.exp (2 * Real.pi * t)) 24
      have h2 := norm_sub_le (phi (Complex.I * t)) (Complex.exp (2 * Real.pi * t))
      rw [Complex.norm_ofNat] at h1
      linarith
    nlinarith
  · obtain ⟨C, hC, hbd⟩ := norm_phi_sub_exp_add_24_le
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24)
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable
        (((differentiableOn_phi.continuousOn.comp (by fun_prop) fun t (ht : t ∈ Set.Ioi (1 : ℝ)) ↦
          by simp; linarith [Set.mem_Ioi.mp ht]).sub (by fun_prop)).add continuousOn_const)
        measurableSet_Ioi
    refine ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 1).const_mul
      C).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    exact hbd t ht.le

/-- Integrability of the regularized Laplace integrand on $(0, \infty)$ for every
$r \in \mathbb{R}$. -/
theorem aRegIntegral_integrableOn (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦
      (phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24) *
        Complex.exp (-(Real.pi * r ^ 2 * t))) (Set.Ioi (0 : ℝ)) := by
  refine aRegKernel_integrableOn.norm.mono' ?_ ?_
  · exact aRegKernel_integrableOn.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(Real.pi * (r : ℂ) ^ 2 * t))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, norm_cexp_neg_pi_r_sq_t]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private lemma norm_aRegIntegral_le (r : ℝ) :
    ‖aRegIntegral r‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), ‖phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24‖ := by
  rw [aRegIntegral_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on (aRegIntegral_integrableOn r).norm aRegKernel_integrableOn.norm
    measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [norm_mul, norm_cexp_neg_pi_r_sq_t]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

/-- Regularized representation of $a(r)$ valid for all $r > 0$, $r \ne \sqrt{2}$:
$a_{\mathrm{reg}}(r) = -4 i \sin^2(\pi r^2 / 2)
  \left(\frac{1}{\pi(r^2 - 2)} - \frac{24}{\pi r^2} + a_{\mathrm{reg,int}}(r)\right)$. -/
noncomputable def aReg (r : ℝ) : ℂ :=
  -4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) *
    (1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) - 24 / (Real.pi * (r ^ 2 : ℂ)) + aRegIntegral r)

/-- Definitional unfolding of `aReg`. -/
lemma aReg_def (r : ℝ) :
    aReg r =
      -4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) *
        (1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) - 24 / (Real.pi * (r ^ 2 : ℂ)) + aRegIntegral r) := by
  rfl

private noncomputable def aRegIntegralSC (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24) *
      Complex.exp (-(Real.pi * s * t))

private lemma differentiableOn_aRegIntegralSC :
    DifferentiableOn ℂ aRegIntegralSC {s : ℂ | 0 < s.re} := by
  intro s₀ (hs₀ : 0 < s₀.re)
  let ρ : ℝ := s₀.re / 2
  have hρ : 0 < ρ := by positivity
  let K : ℝ → ℂ := fun t ↦ phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24
  let F : ℂ → ℝ → ℂ := fun s t ↦ K t * Complex.exp (-(Real.pi * s * t))
  let F' : ℂ → ℝ → ℂ := fun s t ↦ K t * (-(Real.pi * t)) * Complex.exp (-(Real.pi * s * t))
  have hK_meas : AEStronglyMeasurable K (volume.restrict (Set.Ioi (0 : ℝ))) :=
    aRegKernel_integrableOn.aestronglyMeasurable
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (0 : ℝ))) := fun s ↦
    hK_meas.mul (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(Real.pi * s * (t : ℂ)))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hK_meas.mul
      (by fun_prop : Continuous fun t : ℝ ↦ -(Real.pi * (t : ℂ))).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(Real.pi * s₀ * (t : ℂ)))).aestronglyMeasurable
  have hexp_re : ∀ s ∈ Metric.ball s₀ ρ, 0 < s.re := fun s hs ↦ by
    have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa using Complex.abs_re_le_norm (s - s₀)
    have h2 : ‖s - s₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h3 : -(s.re - s₀.re) ≤ |s.re - s₀.re| := neg_le_abs _
    dsimp only [ρ] at h2; linarith
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine aRegKernel_integrableOn.norm.mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(Real.pi * s₀ * (t : ℂ))).re = -Real.pi * s₀.re * t := by
      simp [Complex.mul_re]
    rw [hre]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul, neg_nonpos]; positivity))
  let bound : ℝ → ℝ := fun t ↦ Real.pi * t * ‖K t‖
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) := by
    change IntegrableOn bound (Set.Ioi (0 : ℝ))
    rw [integrableOn_congr_set_ae Ioi_zero_ae_eq_Ioo_union_Ioi]
    refine IntegrableOn.union ?_ ?_
    · refine ((aRegKernel_integrableOn.mono_set Set.Ioo_subset_Ioi_self).norm.const_mul
        Real.pi).mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.pi * t).aestronglyMeasurable.mul
          (hK_meas.mono_set Set.Ioo_subset_Ioi_self).norm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht0 : 0 ≤ t := ht.1.le
        dsimp only [bound]
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : Real.pi * t ≤ Real.pi * 1 := by gcongr; exact ht.2.le
        nlinarith [norm_nonneg (K t)]
    · obtain ⟨C, hC, hbd⟩ := norm_phi_sub_exp_add_24_le
      have hexp_int : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-Real.pi * t))
          (Set.Ioi (1 : ℝ)) := by
        have h0 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-Real.pi * t)) (Set.Ioi (0 : ℝ)) :=
          Integrable.of_integral_ne_zero
            (by rw [integral_Ioi_self_mul_exp_neg_mul Real.pi_pos]; positivity)
        exact h0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
      refine (hexp_int.const_mul (Real.pi * C)).mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.pi * t).aestronglyMeasurable.mul
          (hK_meas.mono_set (Set.Ioi_subset_Ioi zero_le_one)).norm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        dsimp only [bound]
        rw [Real.norm_of_nonneg (by positivity)]
        have hK := hbd t ht.le
        calc Real.pi * t * ‖K t‖ ≤ Real.pi * t * (C * Real.exp (-Real.pi * t)) := by gcongr
          _ = Real.pi * C * (t * Real.exp (-Real.pi * t)) := by ring
  have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ s ∈ Metric.ball s₀ ρ, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s hs
    have hs_re : 0 < s.re := hexp_re s hs
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg ht.le, Complex.norm_exp]
    have hre : (-(Real.pi * s * (t : ℂ))).re = -Real.pi * s.re * t := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp : Real.exp (-Real.pi * s.re * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul, neg_nonpos]; positivity)
    calc ‖K t‖ * (Real.pi * t) * Real.exp (-Real.pi * s.re * t)
        ≤ ‖K t‖ * (Real.pi * t) * 1 := by gcongr
      _ = Real.pi * t * ‖K t‖ := by ring
  have hdiff : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ s ∈ Metric.ball s₀ ρ, HasDerivAt (fun z : ℂ ↦ F z t) (F' s t) s := by
    filter_upwards with t s _
    have hlin : HasDerivAt (fun z : ℂ ↦ -(Real.pi * z * (t : ℂ))) (-(Real.pi * (t : ℂ))) s := by
      have h1 := ((hasDerivAt_id s).const_mul (-(Real.pi : ℂ))).mul_const (t : ℂ)
      simpa only [id_eq, neg_mul, mul_one] using h1
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using (hlin.cexp).const_mul (K t)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hρ)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff).2
  have hfun : (fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), F s t) = aRegIntegralSC := by ext s; rfl
  rw [hfun] at hd
  exact hd.differentiableAt.differentiableWithinAt

private lemma aContour_eq_aReg_of_gt {r : ℝ} (hr : Real.sqrt 2 < r) : aContour r = aReg r := by
  rw [← aLaplace_eq_aContour hr, aLaplace_def, aReg_def]
  congr 1
  have hr_pos : 0 < r := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hr
  have hr2 : 2 < r ^ 2 := by
    have hsq := pow_lt_pow_left₀ hr (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have ha1 : 0 < Real.pi * (r ^ 2 - 2) := by positivity
  have ha2 : 0 < Real.pi * r ^ 2 := by positivity
  have hint1 : IntegrableOn (fun t : ℝ ↦
      Complex.exp (2 * Real.pi * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) (Set.Ioi 0) := by
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi * (r ^ 2 - 2)) * t)) (Set.Ioi 0) :=
      Integrable.of_integral_ne_zero (by rw [integral_Ioi_exp_neg_mul ha1]; positivity)
    refine hreal.ofReal.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    change (Real.exp (-(Real.pi * (r ^ 2 - 2)) * t) : ℂ) = _
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hint2 : IntegrableOn (fun t : ℝ ↦ (24 : ℂ) * Complex.exp (-(Real.pi * r ^ 2 * t)))
      (Set.Ioi 0) := by
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi * r ^ 2) * t)) (Set.Ioi 0) :=
      Integrable.of_integral_ne_zero (by rw [integral_Ioi_exp_neg_mul ha2]; positivity)
    have h24 : IntegrableOn (fun t : ℝ ↦ (24 : ℂ) * ((Real.exp (-(Real.pi * r ^ 2) * t) : ℝ) : ℂ))
        (Set.Ioi 0) := hreal.ofReal.const_mul (24 : ℂ)
    refine h24.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Complex.ofReal_exp]; congr 2; push_cast; ring
  have hintR := aRegIntegral_integrableOn r
  have hint12 : IntegrableOn (fun t : ℝ ↦
      Complex.exp (2 * Real.pi * t) * Complex.exp (-(Real.pi * r ^ 2 * t)) -
        (24 : ℂ) * Complex.exp (-(Real.pi * r ^ 2 * t))) (Set.Ioi 0) := hint1.sub hint2
  have hdecomp : (∫ t in Set.Ioi (0 : ℝ),
      phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) =
      (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (2 * Real.pi * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) -
      (∫ t in Set.Ioi (0 : ℝ), (24 : ℂ) * Complex.exp (-(Real.pi * r ^ 2 * t))) +
      aRegIntegral r := by
    rw [aRegIntegral_def, ← integral_sub hint1 hint2, ← integral_add hint12 hintR]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  have hI1 : (∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (2 * Real.pi * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) =
      1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) := by
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi * (r ^ 2 - 2)) * t)) (Set.Ioi 0) :=
      Integrable.of_integral_ne_zero (by rw [integral_Ioi_exp_neg_mul ha1]; positivity)
    have hcongr : (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (2 * Real.pi * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) =
        ∫ t in Set.Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-(Real.pi * (r ^ 2 - 2)) * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← Complex.exp_add, Complex.ofRealCLM_apply, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hcongr, Complex.ofRealCLM.integral_comp_comm hreal, Complex.ofRealCLM_apply,
      integral_Ioi_exp_neg_mul ha1]
    push_cast; rfl
  have hI2 : (∫ t in Set.Ioi (0 : ℝ), (24 : ℂ) * Complex.exp (-(Real.pi * r ^ 2 * t))) =
      24 / (Real.pi * (r ^ 2 : ℂ)) := by
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi * r ^ 2) * t)) (Set.Ioi 0) :=
      Integrable.of_integral_ne_zero (by rw [integral_Ioi_exp_neg_mul ha2]; positivity)
    have hcongr : (∫ t in Set.Ioi (0 : ℝ), (24 : ℂ) * Complex.exp (-(Real.pi * r ^ 2 * t))) =
        (24 : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
          Complex.ofRealCLM (Real.exp (-(Real.pi * r ^ 2) * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Complex.ofRealCLM_apply, Complex.ofReal_exp]; congr 2; push_cast; ring
    rw [hcongr, Complex.ofRealCLM.integral_comp_comm hreal, Complex.ofRealCLM_apply,
      integral_Ioi_exp_neg_mul ha2]
    push_cast; ring
  rw [hdecomp, hI1, hI2]

/-- Analytic continuation: `aContour r = aReg r` for all $r > 0$ with $r \ne \sqrt{2}$. -/
theorem aContour_eq_aReg {r : ℝ} (hr0 : 0 < r) (hr2 : r ≠ Real.sqrt 2) :
    aContour r = aReg r := by
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let g₁ : ℂ → ℂ := fun s ↦ s * (s - 2) * aContourSC s
  let g₂ : ℂ → ℂ := fun s ↦
    -4 * Complex.I * Complex.sin (Real.pi * s / 2) ^ 2 *
      (s / Real.pi - 24 * (s - 2) / Real.pi + s * (s - 2) * aRegIntegralSC s)
  have hg₁_diff : DifferentiableOn ℂ g₁ U :=
    ((differentiableOn_id.mul (differentiableOn_id.sub (differentiableOn_const 2))).mul
      differentiableOn_aContourSC)
  have hg₂_diff : DifferentiableOn ℂ g₂ U := by
    have hsin : DifferentiableOn ℂ
        (fun s : ℂ ↦ -4 * Complex.I * Complex.sin (Real.pi * s / 2) ^ 2) U := by fun_prop
    have hpoly : DifferentiableOn ℂ
        (fun s : ℂ ↦ s / Real.pi - 24 * (s - 2) / Real.pi) U := by fun_prop
    have hterm : DifferentiableOn ℂ (fun s : ℂ ↦ s * (s - 2) * aRegIntegralSC s) U :=
      ((differentiableOn_id.mul (differentiableOn_id.sub (differentiableOn_const 2))).mul
        differentiableOn_aRegIntegralSC)
    exact hsin.mul (hpoly.add hterm)
  have hg₁_ana : AnalyticOnNhd ℂ g₁ U := hg₁_diff.analyticOnNhd hU_open
  have hg₂_ana : AnalyticOnNhd ℂ g₂ U := hg₂_diff.analyticOnNhd hU_open
  have h3_mem : (3 : ℂ) ∈ U := by change (0 : ℝ) < (3 : ℂ).re; norm_num
  have hreal_eq : ∀ s : ℝ, 2 < s → g₁ (s : ℂ) = g₂ (s : ℂ) := by
    intro s hs
    let ρ : ℝ := Real.sqrt s
    have hρ_gt : Real.sqrt 2 < ρ := Real.sqrt_lt_sqrt (by norm_num) hs
    have hρ_sq : ρ ^ 2 = s := Real.sq_sqrt (by linarith)
    have hEq := aContour_eq_aReg_of_gt hρ_gt
    rw [aContour_def, aReg_def, hρ_sq] at hEq
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hs2 : (s : ℂ) - 2 ≠ 0 := by
      rw [show (s : ℂ) - 2 = ((s - 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin_eq : (Real.sin (Real.pi * s / 2) : ℂ) ^ 2 =
        Complex.sin (Real.pi * (s : ℂ) / 2) ^ 2 := by
      rw [Complex.ofReal_sin]; push_cast; rfl
    have hreg_eq : aRegIntegral ρ = aRegIntegralSC (s : ℂ) := by
      rw [aRegIntegral_def, aRegIntegralSC]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [show (ρ : ℂ) ^ 2 = (s : ℂ) by exact_mod_cast hρ_sq]
    dsimp only [g₁, g₂]
    rw [hEq, hsin_eq, hreg_eq]
    rw [show (ρ : ℂ) ^ 2 = (s : ℂ) by exact_mod_cast hρ_sq]
    field_simp [hs0, hs2, hpi]
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ), g₁ z = g₂ z := by
    let seq : ℕ → ℂ := fun n ↦ ((3 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have htend : Filter.Tendsto seq Filter.atTop (𝓝[≠] (3 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) + 1 / ((n : ℝ) + 1))
            Filter.atTop (𝓝 (3 : ℝ)) := by
          have h := (tendsto_const_nhds (x := (3 : ℝ))).add
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [add_zero] using h
        have h2 := (Complex.continuous_ofReal.tendsto (3 : ℝ)).comp h1
        simpa only [Function.comp_def, Complex.ofReal_ofNat] using h2
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, seq]
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently ((Filter.Eventually.of_forall fun n : ℕ ↦
      hreal_eq (3 + 1 / ((n : ℝ) + 1)) (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)).frequently)
  have hEqOn := hg₁_ana.eqOn_of_preconnected_of_frequently_eq hg₂_ana hU_preconn h3_mem hfreq
  have hr2_mem : ((r ^ 2 : ℝ) : ℂ) ∈ U := by
    change (0 : ℝ) < (((r ^ 2 : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]; positivity
  have hg := hEqOn hr2_mem
  have hr2_ne0 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr2_ne2 : ((r ^ 2 : ℝ) : ℂ) - 2 ≠ 0 := by
    rw [show ((r ^ 2 : ℝ) : ℂ) - 2 = ((r ^ 2 - 2 : ℝ) : ℂ) by push_cast; rfl]
    refine Complex.ofReal_ne_zero.mpr fun h ↦ hr2 ?_
    have hsq : r ^ 2 = 2 := by linarith
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0.le).symm
      _ = Real.sqrt 2 := by rw [hsq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_eq : Complex.sin (Real.pi * ((r ^ 2 : ℝ) : ℂ) / 2) ^ 2 =
      (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 := by
    rw [Complex.ofReal_sin]; push_cast; rfl
  have hreg_eq : aRegIntegralSC ((r ^ 2 : ℝ) : ℂ) = aRegIntegral r := by
    rw [aRegIntegral_def, aRegIntegralSC]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    push_cast; rfl
  dsimp only [g₁, g₂] at hg
  rw [hsin_eq, hreg_eq] at hg
  rw [aContour_def, aReg_def]
  have hmul : ((r ^ 2 : ℝ) : ℂ) * (((r ^ 2 : ℝ) : ℂ) - 2) ≠ 0 := mul_ne_zero hr2_ne0 hr2_ne2
  apply mul_left_cancel₀ hmul
  rw [hg]
  have hrc : ((r ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ 2 := Complex.ofReal_pow r 2
  rw [hrc]
  have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hr2_ne0' : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hr0'
  have hr2_ne2' : (r : ℂ) ^ 2 - 2 ≠ 0 := by rwa [hrc] at hr2_ne2
  field_simp [hr0', hr2_ne0', hr2_ne2', hpi]

/-- Vanishing of `aContour` at the origin: $a(0) = 0$. -/
theorem aContour_zero : aContour 0 = 0 := by
  have hcont : Filter.Tendsto aContour (𝓝[>] (0 : ℝ)) (𝓝 (aContour 0)) :=
    (continuous_aContour.tendsto 0).mono_left nhdsWithin_le_nhds
  set B : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24‖
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  have hzero : Filter.Tendsto aContour (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun r : ℝ ↦ (Real.pi + 24 * Real.pi + Real.pi ^ 2 * B) * r ^ 2)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · have hmem : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
      refine hmem.mono fun r ⟨hr0, hr1⟩ ↦ ?_
      have hr2_lt : r < Real.sqrt 2 := lt_of_lt_of_le hr1 (Real.one_le_sqrt.mpr (by norm_num))
      rw [aContour_eq_aReg hr0 hr2_lt.ne, aReg_def, norm_mul, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      have hsin_le : Real.sin (Real.pi * r ^ 2 / 2) ^ 2 ≤ Real.pi ^ 2 * r ^ 4 / 4 := by
        have h1 : |Real.sin (Real.pi * r ^ 2 / 2)| ≤ |Real.pi * r ^ 2 / 2| :=
          Real.abs_sin_le_abs
        simpa [sq_abs, show (Real.pi * r ^ 2 / 2) ^ 2 = Real.pi ^ 2 * r ^ 4 / 4 by ring] using
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h1 : ‖(1 : ℂ) / (Real.pi * ((r ^ 2 : ℂ) - 2))‖ ≤ 1 / Real.pi := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le,
          show (r : ℂ) ^ 2 - 2 = ((r ^ 2 - 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith : r ^ 2 - 2 < 0)]
        have hge : 1 ≤ -(r ^ 2 - 2) := by nlinarith
        exact div_le_div_of_nonneg_left zero_le_one Real.pi_pos (by nlinarith [Real.pi_pos])
      have h2 : ‖(24 : ℂ) / (Real.pi * (r ^ 2 : ℂ))‖ = 24 / (Real.pi * r ^ 2) := by
        rw [norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hr0.le]
      have h3 : ‖aRegIntegral r‖ ≤ B := norm_aRegIntegral_le r
      have htri : ‖1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) - 24 / (Real.pi * (r ^ 2 : ℂ)) +
          aRegIntegral r‖ ≤ 1 / Real.pi + 24 / (Real.pi * r ^ 2) + B := by
        have ht1 := norm_add_le (1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) - 24 / (Real.pi * (r ^ 2 : ℂ)))
          (aRegIntegral r)
        have ht2 := norm_sub_le ((1 : ℂ) / (Real.pi * ((r ^ 2 : ℂ) - 2)))
          ((24 : ℂ) / (Real.pi * (r ^ 2 : ℂ)))
        linarith
      calc 4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 *
            ‖1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) - 24 / (Real.pi * (r ^ 2 : ℂ)) + aRegIntegral r‖
          ≤ 4 * (Real.pi ^ 2 * r ^ 4 / 4) * (1 / Real.pi + 24 / (Real.pi * r ^ 2) + B) := by
            gcongr
        _ = (Real.pi * r ^ 2 + 24 * Real.pi + Real.pi ^ 2 * B * r ^ 2) * r ^ 2 := by
            field_simp [Real.pi_pos.ne', hr0.ne']
        _ ≤ (Real.pi + 24 * Real.pi + Real.pi ^ 2 * B) * r ^ 2 := by
            have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith
            have hcoeff : Real.pi * r ^ 2 + 24 * Real.pi + Real.pi ^ 2 * B * r ^ 2 ≤
                Real.pi + 24 * Real.pi + Real.pi ^ 2 * B := by
              nlinarith [Real.pi_pos, mul_nonneg (sq_nonneg Real.pi) hB_nn]
            exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg r)
    · have h : Filter.Tendsto
          (fun r : ℝ ↦ (Real.pi + 24 * Real.pi + Real.pi ^ 2 * B) * r ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi + 24 * Real.pi + Real.pi ^ 2 * B) * (0 : ℝ) ^ 2)) :=
        ((continuous_const.mul (continuous_pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h
  exact tendsto_nhds_unique hcont hzero

/-- Vanishing of `aContour` at the sign radius $\sqrt{2}$: $a(\sqrt{2}) = 0$. -/
theorem aContour_sqrt_two : aContour (Real.sqrt 2) = 0 := by
  have hcont : Filter.Tendsto aContour (𝓝[>] (Real.sqrt 2)) (𝓝 (aContour (Real.sqrt 2))) :=
    (continuous_aContour.tendsto (Real.sqrt 2)).mono_left nhdsWithin_le_nhds
  set B : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24‖
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  have hzero : Filter.Tendsto aContour (𝓝[>] (Real.sqrt 2)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero'
      (g := fun r : ℝ ↦ (Real.pi + (12 * Real.pi + Real.pi ^ 2 * B) * 2) * (r ^ 2 - 2))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · have hmem : ∀ᶠ r : ℝ in 𝓝[>] (Real.sqrt 2), r ∈ Set.Ioo (Real.sqrt 2) 2 :=
        Ioo_mem_nhdsGT (by
          have : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this)
      refine hmem.mono fun r ⟨hr2, hr4⟩ ↦ ?_
      have hr0 : 0 < r := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hr2
      have hsq_gt : 2 < r ^ 2 := by
        have hsq := pow_lt_pow_left₀ hr2 (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      have hsq_lt : r ^ 2 < 4 := by nlinarith
      rw [aContour_eq_aReg hr0 hr2.ne', aReg_def, norm_mul, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      have hsin_eq : Real.sin (Real.pi * r ^ 2 / 2) =
          -Real.sin (Real.pi * (r ^ 2 - 2) / 2) := by
        rw [show Real.pi * r ^ 2 / 2 = Real.pi * (r ^ 2 - 2) / 2 + Real.pi by ring,
          Real.sin_add_pi]
      have hsin_le : Real.sin (Real.pi * r ^ 2 / 2) ^ 2 ≤
          Real.pi ^ 2 * (r ^ 2 - 2) ^ 2 / 4 := by
        rw [hsin_eq, neg_sq]
        have h1 : |Real.sin (Real.pi * (r ^ 2 - 2) / 2)| ≤ |Real.pi * (r ^ 2 - 2) / 2| :=
          Real.abs_sin_le_abs
        simpa [sq_abs,
          show (Real.pi * (r ^ 2 - 2) / 2) ^ 2 = Real.pi ^ 2 * (r ^ 2 - 2) ^ 2 / 4 by ring] using
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h1 : ‖(1 : ℂ) / (Real.pi * ((r ^ 2 : ℂ) - 2))‖ = 1 / (Real.pi * (r ^ 2 - 2)) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le,
          show (r : ℂ) ^ 2 - 2 = ((r ^ 2 - 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h2 : ‖(24 : ℂ) / (Real.pi * (r ^ 2 : ℂ))‖ ≤ 12 / Real.pi := by
        rw [norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hr0.le]
        rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
        nlinarith [Real.pi_pos]
      have h3 : ‖aRegIntegral r‖ ≤ B := norm_aRegIntegral_le r
      have htri : ‖1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) - 24 / (Real.pi * (r ^ 2 : ℂ)) +
          aRegIntegral r‖ ≤ 1 / (Real.pi * (r ^ 2 - 2)) + 12 / Real.pi + B := by
        have ht1 := norm_add_le (1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) - 24 / (Real.pi * (r ^ 2 : ℂ)))
          (aRegIntegral r)
        have ht2 := norm_sub_le ((1 : ℂ) / (Real.pi * ((r ^ 2 : ℂ) - 2)))
          ((24 : ℂ) / (Real.pi * (r ^ 2 : ℂ)))
        linarith
      have hdiff_pos : 0 < r ^ 2 - 2 := by linarith
      calc 4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 *
            ‖1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) - 24 / (Real.pi * (r ^ 2 : ℂ)) + aRegIntegral r‖
          ≤ 4 * (Real.pi ^ 2 * (r ^ 2 - 2) ^ 2 / 4) *
              (1 / (Real.pi * (r ^ 2 - 2)) + 12 / Real.pi + B) := by gcongr
        _ = (Real.pi + (12 * Real.pi + Real.pi ^ 2 * B) * (r ^ 2 - 2)) * (r ^ 2 - 2) := by
            field_simp [Real.pi_pos.ne', hdiff_pos.ne']; ring
        _ ≤ (Real.pi + (12 * Real.pi + Real.pi ^ 2 * B) * 2) * (r ^ 2 - 2) := by
            have hpos : 0 ≤ 12 * Real.pi + Real.pi ^ 2 * B := by positivity
            have hcoeff : Real.pi + (12 * Real.pi + Real.pi ^ 2 * B) * (r ^ 2 - 2) ≤
                Real.pi + (12 * Real.pi + Real.pi ^ 2 * B) * 2 := by
              nlinarith [hpos]
            exact mul_le_mul_of_nonneg_right hcoeff hdiff_pos.le
    · have h : Filter.Tendsto
          (fun r : ℝ ↦ (Real.pi + (12 * Real.pi + Real.pi ^ 2 * B) * 2) * (r ^ 2 - 2))
          (𝓝[>] (Real.sqrt 2))
          (𝓝 ((Real.pi + (12 * Real.pi + Real.pi ^ 2 * B) * 2) * (Real.sqrt 2 ^ 2 - 2))) :=
        ((continuous_const.mul ((continuous_pow 2).sub continuous_const)).tendsto
          (Real.sqrt 2)).mono_left nhdsWithin_le_nhds
      simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using h
  exact tendsto_nhds_unique hcont hzero

/-! ### 2. Real Radial Schwartz `+1` Eigenfunction `fPlusSchwartz` & Proposition 1 -/

/-- Radial profile of the real-valued `+1` Fourier eigenfunction $f_+(r) = i a(r)$. -/
noncomputable def fPlus (r : ℝ) : ℝ := (Complex.I * aContour r).re

/-- Definitional unfolding of `fPlus`. -/
lemma fPlus_def (r : ℝ) : fPlus r = (Complex.I * aContour r).re := by rfl

/-- Coercion of `fPlus r` back to `ℂ` equals `Complex.I * aContour r`. -/
theorem fPlus_ofReal (r : ℝ) : (fPlus r : ℂ) = Complex.I * aContour r := by
  apply Complex.ext
  · rfl
  · exact (I_mul_aContour_im_eq_zero r).symm

/-- The real-valued radial Schwartz `+1` Fourier eigenfunction
$f_+ \in \mathcal{S}(\mathbb{R}^4, \mathbb{R})$. -/
noncomputable def fPlusSchwartz : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℝ :=
  SchwartzMap.postcompCLM Complex.reCLM (Complex.I • aContourSchwartz)

/-- Pointwise evaluation of `fPlusSchwartz`: `fPlusSchwartz x = fPlus ‖x‖`. -/
@[simp]
theorem fPlusSchwartz_apply (x : EuclideanSpace ℝ (Fin 4)) :
    fPlusSchwartz x = fPlus ‖x‖ := by
  simp only [fPlusSchwartz, SchwartzMap.postcompCLM_apply, smul_apply, smul_eq_mul,
    aContourSchwartz_apply, Complex.reCLM_apply, fPlus_def]

/-- Radiality of `fPlusSchwartz`. -/
theorem fPlusSchwartz_radial {x y : EuclideanSpace ℝ (Fin 4)} (h : ‖x‖ = ‖y‖) :
    fPlusSchwartz x = fPlusSchwartz y := by
  simp only [fPlusSchwartz_apply, h]

/-- Complexified Schwartz function `fPlusSchwartzC = Complex.I • aContourSchwartz`. -/
noncomputable def fPlusSchwartzC : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ :=
  Complex.I • aContourSchwartz

/-- Pointwise evaluation of `fPlusSchwartzC`: `fPlusSchwartzC x = (fPlusSchwartz x : ℂ)`. -/
@[simp]
theorem fPlusSchwartzC_apply (x : EuclideanSpace ℝ (Fin 4)) :
    fPlusSchwartzC x = (fPlusSchwartz x : ℂ) := by
  rw [fPlusSchwartzC, smul_apply, smul_eq_mul, aContourSchwartz_apply,
    fPlusSchwartz_apply, fPlus_ofReal]

/-- `fPlusSchwartzC` is a `+1` eigenfunction of the 4D Fourier transform on Schwartz space. -/
theorem fourier_fPlusSchwartzC :
    FourierTransform.fourier fPlusSchwartzC = fPlusSchwartzC := by
  rw [fPlusSchwartzC, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_smul,
    SchwartzMap.fourierTransformCLM_apply, fourier_aContourSchwartz]

/-- Pointwise 4D Fourier invariance of the real radial Schwartz function `fPlusSchwartz`:
$\widehat{f_+}(\xi) = f_+(\xi)$. -/
theorem fourier_fPlusSchwartz (ξ : EuclideanSpace ℝ (Fin 4)) :
    FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 4) ↦ (fPlusSchwartz x : ℂ)) ξ =
      (fPlusSchwartz ξ : ℂ) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 4) ↦ (fPlusSchwartz x : ℂ)) =
      (fPlusSchwartzC : EuclideanSpace ℝ (Fin 4) → ℂ) := by
    ext x; exact (fPlusSchwartzC_apply x).symm
  rw [hfun, ← SchwartzMap.fourier_coe, fourier_fPlusSchwartzC, fPlusSchwartzC_apply]

/-- Explicit real Laplace representation of $f_+(r)$ for $r > \sqrt{2}$. -/
theorem fPlus_eq_laplace {r : ℝ} (hr : Real.sqrt 2 < r) :
    fPlus r =
      4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 *
        ∫ t in Set.Ioi (0 : ℝ), (phi (Complex.I * t)).re * Real.exp (-(Real.pi * r ^ 2 * t)) := by
  rw [fPlus_def, ← aLaplace_eq_aContour hr, aLaplace_def]
  set Ival : ℂ :=
    ∫ t in Set.Ioi (0 : ℝ), phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))
  have hmul : Complex.I * (-4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) * Ival) =
      ((4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℝ) : ℂ) * Ival := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    calc Complex.I * (-4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 * Ival)
        = (-4 * (Complex.I * Complex.I)) * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 * Ival := by
          ring
      _ = 4 * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 * Ival := by rw [Complex.I_mul_I]; ring
  rw [hmul, Complex.re_ofReal_mul]
  congr 1
  have hre_int : Ival.re = ∫ t in Set.Ioi (0 : ℝ),
      (phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))).re := by
    simpa only [Ival, Complex.reCLM_apply] using
      (Complex.reCLM.integral_comp_comm (aLaplace_integrableOn hr)).symm
  rw [hre_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : Complex.exp (-(Real.pi * (r : ℂ) ^ 2 * (t : ℂ))) =
      ((Real.exp (-(Real.pi * r ^ 2 * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Nonnegativity of $f_+(r)$ for all $r \ge \sqrt{2}$. -/
theorem fPlus_nonneg_of_sqrt_two_le {r : ℝ} (hr : Real.sqrt 2 ≤ r) : 0 ≤ fPlus r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · rw [fPlus_def, aContour_sqrt_two, mul_zero, Complex.zero_re]
  · rw [fPlus_eq_laplace hlt]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    exact mul_nonneg (phi_I_mul_re_pos ht).le (Real.exp_pos _).le

/-- $f_+(r)$ takes strictly negative values arbitrarily close below $\sqrt{2}$. -/
theorem exists_fPlus_neg_between {M : ℝ} (hM : M < Real.sqrt 2) :
    ∃ r : ℝ, M < r ∧ r < Real.sqrt 2 ∧ fPlus r < 0 := by
  set B : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24‖
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  set δ : ℝ := min (1 / 2) (1 / (Real.pi * (B + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt2 : δ < 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let r₀ : ℝ := max (max M 1) (Real.sqrt (2 - δ))
  have hr₀_lt : r₀ < Real.sqrt 2 := by
    refine max_lt (max_lt hM ?_) (Real.sqrt_lt_sqrt (by linarith) (by linarith))
    have : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one one_lt_two
    simpa using this
  let r : ℝ := (r₀ + Real.sqrt 2) / 2
  have hr_gt_r₀ : r₀ < r := by dsimp only [r]; linarith
  have hr_lt : r < Real.sqrt 2 := by dsimp only [r]; linarith
  have hr_gt_M : M < r := lt_of_le_of_lt (le_trans (le_max_left M 1) (le_max_left _ _)) hr_gt_r₀
  have hr_gt1 : 1 < r := lt_of_le_of_lt (le_trans (le_max_right M 1) (le_max_left _ _)) hr_gt_r₀
  have hr_gt_sq : Real.sqrt (2 - δ) < r := lt_of_le_of_lt (le_max_right _ _) hr_gt_r₀
  have hr_pos : 0 < r := by linarith
  have hr2_lt : r ^ 2 < 2 := by
    have hsq := pow_lt_pow_left₀ hr_lt hr_pos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hr2_gt : 2 - δ < r ^ 2 := by
    have hsq := pow_lt_pow_left₀ hr_gt_sq (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by linarith : 0 ≤ 2 - δ)] at hsq
  refine ⟨r, hr_gt_M, hr_lt, ?_⟩
  rw [fPlus_def, aContour_eq_aReg hr_pos hr_lt.ne, aReg_def]
  set innerVal : ℂ :=
    1 / (Real.pi * ((r ^ 2 : ℂ) - 2)) - 24 / (Real.pi * (r ^ 2 : ℂ)) + aRegIntegral r
  have hmul : Complex.I * (-4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) * innerVal) =
      ((4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℝ) : ℂ) * innerVal := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    calc Complex.I * (-4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 * innerVal)
        = (-4 * (Complex.I * Complex.I)) * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 * innerVal :=
          by ring
      _ = 4 * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 * innerVal := by rw [Complex.I_mul_I]; ring
  rw [hmul, Complex.re_ofReal_mul]
  have hsin_pos : 0 < Real.sin (Real.pi * r ^ 2 / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · nlinarith [Real.pi_pos]
  have hfac_pos : 0 < 4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 := by positivity
  have hre_inner : innerVal.re =
      1 / (Real.pi * (r ^ 2 - 2)) - 24 / (Real.pi * r ^ 2) + (aRegIntegral r).re := by
    have h1 : (1 : ℂ) / (Real.pi * ((r : ℂ) ^ 2 - 2)) =
        (((1 / (Real.pi * (r ^ 2 - 2)) : ℝ) : ℂ)) := by push_cast; rfl
    have h2 : (24 : ℂ) / (Real.pi * (r : ℂ) ^ 2) =
        (((24 / (Real.pi * r ^ 2) : ℝ) : ℂ)) := by push_cast; rfl
    dsimp only [innerVal]
    rw [h1, h2]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  rw [hre_inner]
  have hterm1 : 1 / (Real.pi * (r ^ 2 - 2)) < -(B + 1) := by
    have hdiff_pos : 0 < 2 - r ^ 2 := by linarith
    have hdiff_lt : 2 - r ^ 2 < 1 / (Real.pi * (B + 1)) :=
      lt_of_lt_of_le (by linarith) (min_le_right _ _)
    have hprod : Real.pi * (2 - r ^ 2) * (B + 1) < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < Real.pi * (B + 1))).mp hdiff_lt
      linarith
    have hgt : B + 1 < 1 / (Real.pi * (2 - r ^ 2)) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < Real.pi * (2 - r ^ 2))).mpr (by linarith)
    have hneg : 1 / (Real.pi * (r ^ 2 - 2)) = -(1 / (Real.pi * (2 - r ^ 2))) := by
      rw [← div_neg]; congr 1; ring
    linarith
  have hterm2 : 0 < 24 / (Real.pi * r ^ 2) := by positivity
  have hterm3 : (aRegIntegral r).re ≤ B :=
    (Complex.re_le_norm _).trans (norm_aRegIntegral_le r)
  exact mul_neg_of_pos_of_neg hfac_pos (by linarith)

/-- Exact sign radius of `fPlusSchwartz`: $r_{f_+} = \sqrt{2}$. -/
theorem signRadius_fPlusSchwartz :
    signRadius (fun x : EuclideanSpace ℝ (Fin 4) ↦ fPlusSchwartz x) = Real.sqrt 2 := by
  have hnonneg : ∀ x : EuclideanSpace ℝ (Fin 4), Real.sqrt 2 ≤ ‖x‖ → 0 ≤ fPlusSchwartz x := by
    intro x hx
    rw [fPlusSchwartz_apply]
    exact fPlus_nonneg_of_sqrt_two_le hx
  have hle : signRadius (fun x : EuclideanSpace ℝ (Fin 4) ↦ fPlusSchwartz x) ≤ Real.sqrt 2 :=
    signRadius_le _ (Real.sqrt_nonneg 2) hnonneg
  have hne : { M : ℝ | 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin 4), M ≤ ‖x‖ →
      0 ≤ fPlusSchwartz x }.Nonempty := ⟨Real.sqrt 2, Real.sqrt_nonneg 2, hnonneg⟩
  have hge : Real.sqrt 2 ≤ signRadius (fun x : EuclideanSpace ℝ (Fin 4) ↦ fPlusSchwartz x) := by
    refine le_of_forall_lt fun M hM ↦ ?_
    let M' : ℝ := max M 0
    have hM' : M' < Real.sqrt 2 := max_lt hM (Real.sqrt_pos.mpr zero_lt_two)
    obtain ⟨r, hrM', _, hneg⟩ := exists_fPlus_neg_between hM'
    have hr_pos : 0 < r := lt_of_le_of_lt (le_max_right M 0) hrM'
    let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    refine lt_signRadius_of_exists_neg _ hne ⟨r • e₀, ?_, ?_⟩
    · rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr_pos.le]
      exact lt_of_le_of_lt (le_max_left M 0) hrM'
    · rw [fPlusSchwartz_apply, norm_smul, he₀, mul_one, Real.norm_of_nonneg hr_pos.le]
      exact hneg
  exact le_antisymm hle hge

/-- Vanishing of $f_+$ at $r = 0$. -/
theorem fPlus_zero : fPlus 0 = 0 := by
  rw [fPlus_def, aContour_zero, mul_zero, Complex.zero_re]

/-- Vanishing of `fPlusSchwartz` at the origin $0 \in \mathbb{R}^4$. -/
theorem fPlusSchwartz_zero : fPlusSchwartz 0 = 0 := by
  rw [fPlusSchwartz_apply, norm_zero, fPlus_zero]

/-- `fPlusSchwartz` is not positive definite: its 4D Fourier transform takes strictly negative
values. -/
theorem fPlus_not_positive_definite :
    ¬ (∀ ξ : EuclideanSpace ℝ (Fin 4),
      0 ≤ (FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 4) ↦
        (fPlusSchwartz x : ℂ)) ξ).re) := by
  intro hall
  obtain ⟨r, hr0, _, hneg⟩ := exists_fPlus_neg_between (M := 0) (Real.sqrt_pos.mpr zero_lt_two)
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hξ := hall (r • e₀)
  rw [fourier_fPlusSchwartz, Complex.ofReal_re, fPlusSchwartz_apply, norm_smul, he₀, mul_one,
    Real.norm_of_nonneg hr0.le] at hξ
  linarith

/-- For $d = 4$ and $\varphi = \Theta_4^{12}(\Theta_3^{12} + \Theta_2^{12}) / \Delta$, the function
$f_+(x) = i a(\|x\|)$ is a real-valued radial Schwartz function on $\mathbb{R}^4$ agreeing with
$i a_{\mathrm{Laplace}}(\|x\|)$ for $\|x\| > \sqrt{2}$, invariant under the 4D Fourier transform
($\widehat{f_+} = f_+$), and with exact sign radius $r_{f_+} = \sqrt{2}$. -/
theorem proposition_plus_eigenfunction :
    (∀ x y : EuclideanSpace ℝ (Fin 4), ‖x‖ = ‖y‖ → fPlusSchwartz x = fPlusSchwartz y) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4), Real.sqrt 2 < ‖x‖ →
      (fPlusSchwartz x : ℂ) = Complex.I * aLaplace ‖x‖) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin 4),
      FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 4) ↦ (fPlusSchwartz x : ℂ)) ξ =
        (fPlusSchwartz ξ : ℂ)) ∧
    signRadius (fun x : EuclideanSpace ℝ (Fin 4) ↦ fPlusSchwartz x) = Real.sqrt 2 := by
  refine ⟨fun _ _ h ↦ fPlusSchwartz_radial h, fun x hx ↦ ?_, fourier_fPlusSchwartz,
    signRadius_fPlusSchwartz⟩
  rw [fPlusSchwartz_apply, fPlus_ofReal, aLaplace_eq_aContour hx]

end Papers.arxiv_2208_14534
