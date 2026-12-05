module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07324.TransferMatrix

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Helmholtz Spectrum, Lemma 1, and Floquet–Bloch Hyperbolic Eigenpairs

Spectral reality for decaying, quasiperiodic, Bloch-shift (`L^2_α(ℝ)`), and square-integrable
(`L^2(ℝ)`) Helmholtz modes (Lemma 1), periodic symmetric media, Floquet–Bloch dispersion spectrum on
the exact Brillouin zone `[0, 2π / h)`, trace characterization `|trace T(ω)| ≤ 2`, and hyperbolic
eigenpairs outside the Bloch spectrum (Lemma 3).

## Main declarations

* `Papers.arxiv_2202_07324.rawOdeSpectrum`,
  `Papers.arxiv_2202_07324.not_real_of_rawOdeSpectrum_const_one`,
  `Papers.arxiv_2202_07324.im_eq_zero_of_decaying_helmholtzSol`,
  `Papers.arxiv_2202_07324.im_eq_zero_of_quasiperiodic_helmholtzSol`,
  `Papers.arxiv_2202_07324.im_eq_zero_of_bloch_shift_helmholtzSol`,
  `Papers.arxiv_2202_07324.im_eq_zero_of_sq_integrable_helmholtzSol`,
  `Papers.arxiv_2202_07324.im_eq_zero_of_sq_integrable_u_helmholtzSol`,
  `Papers.arxiv_2202_07324.IsHelmholtzLocalizedSol`.
* `Papers.arxiv_2202_07324.IsPeriodicSymmetricMedium`,
  `Papers.arxiv_2202_07324.blochSpectrum`,
  `Papers.arxiv_2202_07324.mem_blochSpectrum_iff_exists_Ico`,
  `Papers.arxiv_2202_07324.mem_blochSpectrum_iff_abs_trace_le_two`,
  `Papers.arxiv_2202_07324.helmholtzTransferMatrix_const`,
  `Papers.arxiv_2202_07324.exists_not_abs_lt_one_of_alpha_in_Ico_two_pi`.
* `Papers.arxiv_2202_07324.exists_hyperbolic_eigenpairs_of_two_lt_abs_trace`,
  `Papers.arxiv_2202_07324.exists_hyperbolic_eigenpairs_of_not_mem_blochSpectrum`.

## Source correspondence

Formalization of `SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`),
Sections 2.1–2.2 (lines 127–135 and 158–169):
* In `v2`, wave speeds `c` are restricted to strictly positive functions, and `L^2_α(ℝ)` propagating
  modes and decaying `L^2(ℝ)` localised modes are introduced right before Lemma 1. Because line 131
  defines `σ(c)` in inline prose without repeating those class conditions, `ω = i` still lies in
  `rawOdeSpectrum (fun _ ↦ 1)` (`not_real_of_rawOdeSpectrum_const_one`); `ω.im = 0` holds under
  decay, quasiperiodic, Bloch-shift `L^2_α(ℝ)`, or `L^2(ℝ)` conditions
  (`im_eq_zero_of_decaying_helmholtzSol`, `im_eq_zero_of_quasiperiodic_helmholtzSol`,
  `im_eq_zero_of_bloch_shift_helmholtzSol`, `im_eq_zero_of_sq_integrable_helmholtzSol`,
  `im_eq_zero_of_sq_integrable_u_helmholtzSol`).
* Section 2.2 (line 162) uses the exact `h`-dependent Brillouin zone `[0, 2π / h)`
  (`mem_blochSpectrum_iff_exists_Ico`); `exists_not_abs_lt_one_of_alpha_in_Ico_two_pi` confirms why
  `[0, 2π)` would omit `ω = 2π` when `h = 1 / 2`, `c₀ ≡ 1`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_07324

section SpectrumAndLemma1

/-- Literal raw `C²` ODE spectrum `{ω : ℂ | ∃ u ∈ C²(ℝ), u ≠ 0 ∧ u'' + (ω² / c²) u = 0}`. -/
@[expose] def rawOdeSpectrum (c : ℝ → ℝ) : Set ℂ :=
  {ω : ℂ | ∃ u : ℝ → ℂ, ContDiff ℝ 2 u ∧ u ≠ 0 ∧
    ∀ x, deriv (deriv u) x + (ω ^ 2 / (c x : ℂ) ^ 2) * u x = 0}

/-- Definitional unfolding of `Papers.arxiv_2202_07324.rawOdeSpectrum`. -/
theorem rawOdeSpectrum_def (c : ℝ → ℝ) : rawOdeSpectrum c = {ω : ℂ | ∃ u : ℝ → ℂ,
    ContDiff ℝ 2 u ∧ u ≠ 0 ∧ ∀ x, deriv (deriv u) x + (ω ^ 2 / (c x : ℂ) ^ 2) * u x = 0} := rfl

@[simp, grind =] theorem mem_rawOdeSpectrum_iff (c : ℝ → ℝ) (ω : ℂ) : ω ∈ rawOdeSpectrum c ↔
    ∃ u : ℝ → ℂ, ContDiff ℝ 2 u ∧ u ≠ 0 ∧
      ∀ x, deriv (deriv u) x + (ω ^ 2 / (c x : ℂ) ^ 2) * u x = 0 := Iff.rfl

/-- Even for strictly positive `c ≡ 1`, `Complex.I ∈ rawOdeSpectrum (fun _ ↦ 1)` with
`Complex.I.im ≠ 0` when decay or quasiperiodic boundary conditions are omitted. -/
theorem not_real_of_rawOdeSpectrum_const_one :
    Complex.I ∈ rawOdeSpectrum (fun _ ↦ 1) ∧ Complex.I.im ≠ 0 := by
  refine ⟨⟨fun x : ℝ ↦ Complex.exp (x : ℂ), Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff,
    fun h0 ↦ by have h := congrFun h0 0; simp at h, fun x ↦ ?_⟩, by simp⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.exp (r : ℂ)) (Complex.exp t) t := fun t ↦ by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, mul_one] using
      (Complex.hasDerivAt_exp (t : ℂ)).comp_ofReal
  rw [show deriv (fun r : ℝ ↦ Complex.exp (r : ℂ)) = fun r : ℝ ↦ Complex.exp (r : ℂ) from
    funext fun t ↦ (hd t).deriv, (hd x).deriv]; simp

private lemma integrableOn_invSq_norm_sq {c : ℝ → ℝ} {a b : ℝ} {u : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2) (Icc a b) volume := by
  by_cases hab : a ≤ b
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.norm.pow 2)
    refine ((hc.integrableOn a b).mul_const (max M 0)).mono' ((hc.aestronglyMeasurable a b).mul
      ((hu.norm.pow 2).aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h1 := hM s hs; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left M 0)) (sq_nonneg _)
  · simp [Icc_eq_empty hab]

private lemma exists_subinterval_pos {f : ℝ → ℝ} {a b x₀ m : ℝ} (hab : a < b) (hx₀ : x₀ ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (hm : 0 < m) (hfx : 2 * m ≤ f x₀) :
    ∃ p q, a ≤ p ∧ p < q ∧ q ≤ b ∧ Icc p q ⊆ Icc a b ∧ ∀ s ∈ Icc p q, m ≤ f s := by
  obtain ⟨δ, _, hδ⟩ := Metric.continuousOn_iff.mp hf x₀ hx₀ m hm
  refine ⟨max a (x₀ - δ / 2), min b (x₀ + δ / 2), le_max_left _ _, ?_, min_le_left _ _,
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _), fun s hs ↦ ?_⟩
  · simp only [lt_min_iff, max_lt_iff]; exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1],
      by linarith⟩⟩
  · have h1 := hδ s (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _) hs) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right a (x₀ - δ / 2), hs.1],
        by linarith [min_le_right b (x₀ + δ / 2), hs.2]⟩)
    rw [Real.dist_eq, abs_sub_comm] at h1; linarith [(le_abs_self (f x₀ - f s)).trans_lt h1]

private lemma exists_ne_zero_of_sol_ne {c : ℝ → ℝ} {ω : ℂ} {a b x₀ : ℝ} {u v : ℝ → ℂ}
    (hab : a < b) (hsol : IsHelmholtzSolOn c ω a b u v) (hx₀ : x₀ ∈ Icc a b)
    (hne : u x₀ ≠ 0 ∨ v x₀ ≠ 0) : ∃ x₁ ∈ Icc a b, u x₁ ≠ 0 := by
  rcases hne with hu0 | hv0
  · exact ⟨x₀, hx₀, hu0⟩
  · by_contra! hall; have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    let φ : ℝ → ℝ := fun t ↦ (starRingEnd ℂ (v x₀) * v t).re
    have hφ_c : ContinuousOn φ (Icc a b) :=
      (Complex.continuous_re.comp (continuous_const.mul continuous_id)).comp_continuousOn hsol.2.1
    have hφ0 : φ x₀ = ‖v x₀‖ ^ 2 := by
      have h := congrArg Complex.re (Complex.conj_mul' (v x₀))
      rwa [← Complex.ofReal_pow, Complex.ofReal_re] at h
    obtain ⟨p, q, _, hpq, _, hsub, hlb⟩ := exists_subinterval_pos hab hx₀ hφ_c
      (half_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0))) (by linarith)
    have hpos : 0 < ∫ s in p..q, φ s := by
      have hle := intervalIntegral.integral_mono_on (f := fun _ ↦ ‖v x₀‖ ^ 2 / 2) hpq.le
        (intervalIntegrable_const (μ := volume)) ((hφ_c.mono hsub).intervalIntegrable_of_Icc hpq.le)
        hlb
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hpq) (by positivity)) hle
    have hpm := hsub (left_mem_Icc.mpr hpq.le); have hqm := hsub (right_mem_Icc.mpr hpq.le)
    have hpe := (hsol.2.2 p hpm).1; have hqe := (hsol.2.2 q hqm).1
    rw [hall p hpm, hall a ha] at hpe; rw [hall q hqm, hall a ha] at hqe
    have hvz : ∫ s in p..q, v s = 0 := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hsol.2.1.mono (Icc_subset_Icc_right hpm.2)).intervalIntegrable_of_Icc
          (μ := volume) hpm.1)
        ((hsol.2.1.mono (Icc_subset_Icc hpm.1 hqm.2)).intervalIntegrable_of_Icc
          (μ := volume) hpq.le)
      rw [show ∫ s in a..p, v s = 0 by linear_combination -hpe,
        show ∫ s in a..q, v s = 0 by linear_combination -hqe, zero_add] at hsp; exact hsp
    let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
      ((ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (v x₀))).restrictScalars ℝ)
    have hzero : ∫ s in p..q, φ s = 0 := by
      simpa [L, φ, hvz] using L.intervalIntegral_comp_comm
        ((hsol.2.1.mono (Icc_subset_Icc hpm.1 hqm.2)).intervalIntegrable_of_Icc
          (μ := volume) hpq.le)
    linarith

private lemma pos_integral_invSq_norm_sq {c : ℝ → ℝ} {ω : ℂ} {a b x₀ : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hc_ne : ∀ᵐ x, c x ≠ 0) (hab : a < b)
    (hsol : IsHelmholtzSolOn c ω a b u v) (hx₀ : x₀ ∈ Icc a b) (hne : u x₀ ≠ 0 ∨ v x₀ ≠ 0) :
    0 < ∫ x in a..b, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2 := by
  obtain ⟨x₁, hx₁, hu₁⟩ := exists_ne_zero_of_sol_ne hab hsol hx₀ hne; by_contra hle; push Not at hle
  have hae0 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (integrableOn_invSq_norm_sq hc hsol.1))).mp (le_antisymm hle
    (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  obtain ⟨p, q, hap, hpq, hqb, _, hlb⟩ := exists_subinterval_pos hab hx₁ hsol.1.norm
    (half_pos (norm_pos_iff.mpr hu₁)) (by linarith)
  have hvol : volume (Ioc p q) = 0 := by simpa [Measure.restrict_apply_univ] using ae_iff.mp (by
    filter_upwards [hae0.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hap hqb)
      le_rfl)), ae_restrict_of_ae hc_ne, ae_restrict_mem measurableSet_Ioc] with x hx0 hcx hxm
    have hpos : 0 < (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2 := mul_pos (sq_pos_of_ne_zero (inv_ne_zero hcx))
      (sq_pos_of_ne_zero (ne_of_gt (lt_of_lt_of_le (by positivity) (hlb x ⟨hxm.1.le, hxm.2⟩))))
    rw [Pi.zero_apply] at hx0; linarith : ∀ᵐ x ∂volume.restrict (Ioc p q), False)
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol; linarith

private lemma helmholtz_ibp_identity {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hab : a ≤ b) (hsol : IsHelmholtzSolOn c ω a b u v) :
    ((∫ x in a..b, ‖v x‖ ^ 2 : ℝ) : ℂ) -
      ω ^ 2 * ((∫ x in a..b, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2 : ℝ) : ℂ) =
    starRingEnd ℂ (u b) * v b - starRingEnd ℂ (u a) * v a := by
  obtain ⟨hu_ac, hv_ac, hd⟩ := hsol.absolutelyContinuous_and_ae_hasDerivAt hc hab
  have hd_uoc : ∀ᵐ s, s ∈ uIoc a b → HasDerivAt u (v s) s ∧
      HasDerivAt v (-(ω ^ 2) * ((c s : ℂ)⁻¹ ^ 2) * u s) s :=
    (ae_restrict_iff' measurableSet_Icc).mp hd |>.mono fun s hs hm ↦
      hs (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hm))
  have hcu : AbsolutelyContinuousOnInterval (fun t ↦ starRingEnd ℂ (u t)) a b :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simp [dist_eq_norm, ← map_sub]).comp_absolutelyContinuousOnInterval hu_ac
  have hibp := hcu.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv_ac
    (hd_uoc.mono fun s hs hmem ↦ (hs hmem).1.star) (hd_uoc.mono fun s hs hmem ↦ (hs hmem).2)
  rw [show ∫ t in a..b, starRingEnd ℂ (u t) * (-(ω ^ 2) * ((c t : ℂ)⁻¹ ^ 2) * u t) =
      -(ω ^ 2 * ((∫ x in a..b, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2 : ℝ) : ℂ)) by
      rw [show (fun t ↦ starRingEnd ℂ (u t) * (-(ω ^ 2) * ((c t : ℂ)⁻¹ ^ 2) * u t)) =
        fun t ↦ -(ω ^ 2) * (((c t)⁻¹ ^ 2 * ‖u t‖ ^ 2 : ℝ) : ℂ) from funext fun t ↦ by
          have hc := Complex.conj_mul' (u t)
          calc starRingEnd ℂ (u t) * (-(ω ^ 2) * ((c t : ℂ)⁻¹ ^ 2) * u t)
              = -(ω ^ 2) * ((c t : ℂ)⁻¹ ^ 2) * (starRingEnd ℂ (u t) * u t) := by ring
            _ = -(ω ^ 2) * (((c t)⁻¹ ^ 2 * ‖u t‖ ^ 2 : ℝ) : ℂ) := by rw [hc]; push_cast; ring,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, neg_mul],
    show ∫ t in a..b, star (v t) * v t = ((∫ x in a..b, ‖v x‖ ^ 2 : ℝ) : ℂ) by
      rw [show (fun t ↦ star (v t) * v t) = fun t ↦ ((‖v t‖ ^ 2 : ℝ) : ℂ) from funext fun t ↦ by
        change starRingEnd ℂ (v t) * v t = _; rw [Complex.conj_mul', Complex.ofReal_pow],
        intervalIntegral.integral_ofReal]] at hibp
  linear_combination hibp

private lemma im_eq_zero_of_ibp_tendsto {ω : ℂ} {A B : ℕ → ℝ} {E : ℕ → ℂ} {B₀ : ℝ}
    (hB₀ : 0 < B₀) (hA : ∀ᶠ k in atTop, 0 ≤ A k) (hB : ∀ᶠ k in atTop, B₀ ≤ B k)
    (hid : ∀ᶠ k in atTop, ((A k : ℂ) - ω ^ 2 * (B k : ℂ)) = E k)
    (hE : Tendsto E atTop (𝓝 0)) : ω.im = 0 := by
  by_contra him; by_cases hre : ω.re = 0
  · have hωsq : ω ^ 2 = -((ω.im ^ 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [sq, hre]
    have hle0 := ge_of_tendsto (by simpa only [Function.comp_def, Complex.zero_re] using
      Complex.continuous_re.tendsto 0 |>.comp hE) (by
        filter_upwards [hA, hB, hid] with k hAk hBk hkid
        have h1 := congrArg Complex.re hkid; rw [Complex.sub_re, hωsq, neg_mul, Complex.neg_re,
          Complex.ofReal_re, Complex.re_ofReal_mul] at h1
        simp only [Complex.ofReal_re] at h1; nlinarith [sq_pos_of_ne_zero him] :
        ∀ᶠ k in atTop, ω.im ^ 2 * B₀ ≤ (E k).re)
    nlinarith [sq_pos_of_ne_zero him]
  · have hle0 := ge_of_tendsto (by simpa only [Function.comp_def, Complex.zero_im, abs_zero] using
      (continuous_abs.comp Complex.continuous_im).tendsto 0 |>.comp hE) (by
        filter_upwards [hB, hid] with k hBk hkid
        have h1 := congrArg Complex.im hkid
        rw [Complex.sub_im, Complex.ofReal_im, zero_sub, show (ω ^ 2 * (B k : ℂ)).im =
          2 * ω.re * ω.im * B k by
            simp only [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring] at h1
        rw [← h1, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (hB₀.le.trans hBk)]
        exact mul_le_mul_of_nonneg_left hBk (by positivity) :
        ∀ᶠ k in atTop, 2 * |ω.re| * |ω.im| * B₀ ≤ |(E k).im|)
    have hcpos : 0 < 2 * |ω.re| * |ω.im| * B₀ := by positivity
    linarith

/-- **Lemma 1 (decaying eigenmodes on `ℝ`).** -/
theorem im_eq_zero_of_decaying_helmholtzSol {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hc_ne : ∀ᵐ x, c x ≠ 0) (hsol : IsHelmholtzSol c ω u v)
    (hne : ∃ x, u x ≠ 0 ∨ v x ≠ 0)
    (hdecay : ∃ L R : ℕ → ℝ, Tendsto L atTop atBot ∧ Tendsto R atTop atTop ∧
      Tendsto (fun k ↦ u (L k)) atTop (𝓝 0) ∧ Tendsto (fun k ↦ v (L k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ u (R k)) atTop (𝓝 0) ∧ Tendsto (fun k ↦ v (R k)) atTop (𝓝 0)) :
    ω.im = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨L, R, hL, hR, huL, hvL, huR, hvR⟩ := hdecay
  let a := x₀ - 1; let b := x₀ + 1; have hab : a < b := by linarith
  have hL_le := hL.eventually (eventually_le_atBot a)
  have hR_ge := hR.eventually (eventually_ge_atTop b)
  refine im_eq_zero_of_ibp_tendsto (A := fun k ↦ ∫ x in L k..R k, ‖v x‖ ^ 2)
    (B := fun k ↦ ∫ x in L k..R k, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2)
    (E := fun k ↦ starRingEnd ℂ (u (R k)) * v (R k) - starRingEnd ℂ (u (L k)) * v (L k))
    (pos_integral_invSq_norm_sq hc hc_ne hab (hsol a b hab.le) ⟨by linarith, by linarith⟩ hx₀)
    (by
      filter_upwards [hL_le, hR_ge] with k hkL hkR
      exact intervalIntegral.integral_nonneg (hkL.trans (hab.le.trans hkR)) fun _ _ ↦ sq_nonneg _)
    (by
      filter_upwards [hL_le, hR_ge] with k hkL hkR
      exact intervalIntegral.integral_mono_interval hkL hab.le hkR
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (hkL.trans (hab.le.trans hkR))).mpr
          (integrableOn_invSq_norm_sq hc (hsol (L k) (R k) (hkL.trans (hab.le.trans hkR))).1)))
    (by
      filter_upwards [hL_le, hR_ge] with k hkL hkR
      exact helmholtz_ibp_identity hc (hkL.trans (hab.le.trans hkR))
        (hsol (L k) (R k) (hkL.trans (hab.le.trans hkR))))
    (by simpa only [Function.comp_def, Complex.conjCLE_apply, map_zero, zero_mul, sub_zero] using
        ((Complex.conjCLE.continuous.tendsto 0 |>.comp huR).mul hvR).sub
          ((Complex.conjCLE.continuous.tendsto 0 |>.comp huL).mul hvL))

/-- **Lemma 1 (quasiperiodic Bloch eigenmodes on `[0, h]`).** -/
theorem im_eq_zero_of_quasiperiodic_helmholtzSol {c : ℝ → ℝ} {ω : ℂ} {h : ℝ} {u v : ℝ → ℂ}
    (hh : 0 < h) (hc : IsInvSqLocIntegrable c) (hc_ne : ∀ᵐ x, c x ≠ 0)
    (hsol : IsHelmholtzSolOn c ω 0 h u v) (hne : u 0 ≠ 0 ∨ v 0 ≠ 0)
    (hqp : ∃ α : ℝ, u 0 = Complex.exp (Complex.I * h * α) * u h ∧
      v 0 = Complex.exp (Complex.I * h * α) * v h) : ω.im = 0 := by
  obtain ⟨α, hu_qp, hv_qp⟩ := hqp; let z := Complex.exp (Complex.I * h * α)
  have hzm : starRingEnd ℂ z * z = 1 := by
    rw [Complex.conj_mul', show ‖z‖ = 1 by
      simpa only [z, show Complex.I * (h : ℂ) * (α : ℂ) = ((h * α : ℝ) : ℂ) * Complex.I by
        push_cast; ring] using Complex.norm_exp_ofReal_mul_I (h * α)]
    norm_num
  have hbd : starRingEnd ℂ (u h) * v h - starRingEnd ℂ (u 0) * v 0 = 0 := by
    rw [hu_qp, hv_qp, map_mul]; linear_combination -starRingEnd ℂ (u h) * v h * hzm
  have hid := helmholtz_ibp_identity hc hh.le hsol; rw [hbd] at hid
  exact im_eq_zero_of_ibp_tendsto
    (pos_integral_invSq_norm_sq hc hc_ne hh hsol (left_mem_Icc.mpr hh.le) hne)
    (Eventually.of_forall fun _ ↦ intervalIntegral.integral_nonneg hh.le fun _ _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ hid) tendsto_const_nhds

private lemma continuous_of_isHelmholtzSol {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hsol : IsHelmholtzSol c ω u v) : Continuous u ∧ Continuous v :=
  ⟨continuous_iff_continuousAt.mpr fun x ↦
      (hsol (x - 1) (x +
        1) (by linarith)).1.continuousAt (Icc_mem_nhds (by linarith) (by linarith)),
    continuous_iff_continuousAt.mpr fun x ↦
      (hsol (x - 1) (x + 1) (by linarith)).2.1.continuousAt
        (Icc_mem_nhds (by linarith) (by linarith))⟩

/-- **Lemma 1 (`L^2_α(ℝ)` Bloch-shift eigenmodes on `ℝ`).** -/
theorem im_eq_zero_of_bloch_shift_helmholtzSol {c : ℝ → ℝ} {ω : ℂ} {h : ℝ} {u v : ℝ → ℂ}
    (hh : 0 < h) (hc : IsInvSqLocIntegrable c) (hc_ne : ∀ᵐ x, c x ≠ 0)
    (hsol : IsHelmholtzSol c ω u v) (hne : ∃ x : ℝ, u x ≠ 0 ∨ v x ≠ 0)
    (hbloch : ∃ α : ℝ, ∀ x : ℝ, u (x + h) = Complex.exp (Complex.I * α * h) * u x) :
    ω.im = 0 := by
  obtain ⟨α, hu_shift⟩ := hbloch
  let μ : ℂ := Complex.exp (Complex.I * α * h)
  have hv_cont : Continuous v := (continuous_of_isHelmholtzSol hsol).2
  let f : ℝ → ℂ := fun s ↦ v (s + h) - μ * v s
  have hf_cont : Continuous f := (hv_cont.comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul hv_cont)
  have hf_int_zero : ∀ a b : ℝ, a ≤ b → ∫ s in a..b, f s = 0 := fun a b hab ↦ by
    have h1 := ((hsol a b hab).2.2 b (right_mem_Icc.mpr hab)).1
    have h2 := ((hsol (a + h) (b + h) (by linarith)).2.2 (b + h)
      (right_mem_Icc.mpr (by linarith))).1
    have hsh : (∫ s in a..b, v (s + h)) = ∫ s in a + h..b + h, v s :=
      intervalIntegral.integral_comp_add_right v h
    have hi1 : IntervalIntegrable (fun s ↦ v (s + h)) volume a b :=
      (hv_cont.comp (continuous_id.add continuous_const)).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun s ↦ μ * v s) volume a b :=
      (continuous_const.mul hv_cont).intervalIntegrable a b
    rw [intervalIntegral.integral_sub hi1 hi2, hsh, intervalIntegral.integral_const_mul]
    have hmul : μ * u b = μ * u a + μ * ∫ s in a..b, v s := by linear_combination μ * h1
    have hub : u (b + h) = μ * u b := hu_shift b
    have hua : u (a + h) = μ * u a := hu_shift a
    linear_combination -h2 + hub - hua + hmul
  have hv_shift : ∀ x : ℝ, v (x + h) = μ * v x := fun x ↦ by
    have hderiv_f : HasDerivAt (fun t ↦ ∫ s in (x - 1)..t, f s) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable (x - 1) x)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
    have hderiv_0 : HasDerivAt (fun t ↦ ∫ s in (x - 1)..t, f s) 0 x :=
      (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds (by linarith : x - 1 < x)) fun t ht ↦
          hf_int_zero (x - 1) t (le_of_lt ht))
    exact sub_eq_zero.mp (hderiv_f.unique hderiv_0)
  have hne0 : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
    by_contra h0; push Not at h0
    have heq := eq_of_isHelmholtzSol_eq_at hc hsol (fun a b _ ↦ isHelmholtzSolOn_zero c ω a b)
      h0.1 h0.2
    obtain ⟨x, hx⟩ := hne
    exact hx.elim (fun hu ↦ hu (congrFun heq.1 x)) (fun hv ↦ hv (congrFun heq.2 x))
  have hinv_qp : Complex.exp (Complex.I * h * ((-α : ℝ) : ℂ)) * μ = 1 := by
    dsimp only [μ]
    rw [← Complex.exp_add, show Complex.I * (h : ℂ) * ((-α : ℝ) : ℂ) +
      Complex.I * (α : ℂ) * (h : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
  refine im_eq_zero_of_quasiperiodic_helmholtzSol hh hc hc_ne (hsol 0 h hh.le) hne0 ⟨-α, ?_, ?_⟩
  · have hu0 := hu_shift 0; rw [zero_add] at hu0
    calc u 0 = 1 * u 0 := (one_mul _).symm
      _ = (Complex.exp (Complex.I * h * ((-α : ℝ) : ℂ)) * μ) * u 0 := by rw [hinv_qp]
      _ = Complex.exp (Complex.I * h * ((-α : ℝ) : ℂ)) * u h := by rw [hu0, mul_assoc]
  · have hv0 := hv_shift 0; rw [zero_add] at hv0
    calc v 0 = 1 * v 0 := (one_mul _).symm
      _ = (Complex.exp (Complex.I * h * ((-α : ℝ) : ℂ)) * μ) * v 0 := by rw [hinv_qp]
      _ = Complex.exp (Complex.I * h * ((-α : ℝ) : ℂ)) * v h := by rw [hv0, mul_assoc]

private lemma exists_seq_tendsto_zero_of_continuous_integrable {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    ∃ L R : ℕ → ℝ, Tendsto L atTop atBot ∧ Tendsto R atTop atTop ∧
      Tendsto (fun k ↦ g (L k)) atTop (𝓝 0) ∧ Tendsto (fun k ↦ g (R k)) atTop (𝓝 0) := by
  let FR : ℕ → ℝ → ℝ := fun k ↦ Set.indicator (Ioc (k : ℝ) ((k : ℝ) + 1)) g
  have hFR_tend : Tendsto (fun k : ℕ ↦ ∫ x in (k : ℝ)..((k : ℝ) + 1), g x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ ∫ x, FR k x) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence g
        (fun k ↦ hg_cont.aestronglyMeasurable.indicator measurableSet_Ioc) hg_int
        (fun k ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Ioc (k : ℝ) ((k : ℝ) + 1)
          · simp [FR, hx, Real.norm_of_nonneg (hg_nn x)]
          · simp [FR, hx, hg_nn x])
        (Eventually.of_forall fun x ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt x
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
          have hkx : x < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr hk)
          simp [FR, show x ∉ Ioc (k : ℝ) ((k : ℝ) + 1) from fun h ↦ not_lt_of_gt hkx h.1])
    have hFR_eq : (fun k : ℕ ↦ ∫ x, FR k x) =
        fun k : ℕ ↦ ∫ x in (k : ℝ)..((k : ℝ) + 1), g x := funext fun k ↦ by
      rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith)]
    rwa [hFR_eq, integral_zero] at hlim
  have hminR : ∀ k : ℕ, ∃ x ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      ∀ y ∈ Icc (k : ℝ) ((k : ℝ) + 1), g x ≤ g y := fun k ↦
    isCompact_Icc.exists_isMinOn ⟨(k : ℝ), left_mem_Icc.mpr (by linarith)⟩ hg_cont.continuousOn
  let R : ℕ → ℝ := fun k ↦ Classical.choose (hminR k)
  have hR_mem : ∀ k : ℕ, R k ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
    fun k ↦ (Classical.choose_spec (hminR k)).1
  have hR_le : ∀ k : ℕ, g (R k) ≤ ∫ x in (k : ℝ)..((k : ℝ) + 1), g x := fun k ↦ by
    have hm := intervalIntegral.integral_mono_on (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
      (intervalIntegrable_const (μ := volume)) (hg_cont.intervalIntegrable _ _)
      (Classical.choose_spec (hminR k)).2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, one_mul] at hm
    exact hm
  have hgR : Tendsto (fun k ↦ g (R k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFR_tend
      (fun k ↦ hg_nn (R k)) hR_le
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)).mono
      fun k hk ↦ hk.trans (hR_mem k).1
  let FL : ℕ → ℝ → ℝ := fun k ↦ Set.indicator (Ioc (-(k : ℝ) - 1) (-(k : ℝ))) g
  have hFL_tend : Tendsto (fun k : ℕ ↦ ∫ x in (-(k : ℝ) - 1)..(-(k : ℝ)), g x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ ∫ x, FL k x) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence g
        (fun k ↦ hg_cont.aestronglyMeasurable.indicator measurableSet_Ioc) hg_int
        (fun k ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Ioc (-(k : ℝ) - 1) (-(k : ℝ))
          · simp [FL, hx, Real.norm_of_nonneg (hg_nn x)]
          · simp [FL, hx, hg_nn x])
        (Eventually.of_forall fun x ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt (-x)
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
          have hkx : -(k : ℝ) < x := by linarith [show (N : ℝ) ≤ k from Nat.cast_le.mpr hk]
          simp [FL, show x ∉ Ioc (-(k : ℝ) - 1) (-(k : ℝ)) from fun h ↦ not_le_of_gt hkx h.2])
    have hFL_eq : (fun k : ℕ ↦ ∫ x, FL k x) =
        fun k : ℕ ↦ ∫ x in (-(k : ℝ) - 1)..(-(k : ℝ)), g x := funext fun k ↦ by
      rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith)]
    rwa [hFL_eq, integral_zero] at hlim
  have hminL : ∀ k : ℕ, ∃ x ∈ Icc (-(k : ℝ) - 1) (-(k : ℝ)),
      ∀ y ∈ Icc (-(k : ℝ) - 1) (-(k : ℝ)), g x ≤ g y := fun k ↦
    isCompact_Icc.exists_isMinOn ⟨-(k : ℝ) - 1, left_mem_Icc.mpr (by linarith)⟩ hg_cont.continuousOn
  let L : ℕ → ℝ := fun k ↦ Classical.choose (hminL k)
  have hL_mem : ∀ k : ℕ, L k ∈ Icc (-(k : ℝ) - 1) (-(k : ℝ)) :=
    fun k ↦ (Classical.choose_spec (hminL k)).1
  have hL_le : ∀ k : ℕ, g (L k) ≤ ∫ x in (-(k : ℝ) - 1)..(-(k : ℝ)), g x := fun k ↦ by
    have hm := intervalIntegral.integral_mono_on (by linarith : -(k : ℝ) - 1 ≤ -(k : ℝ))
      (intervalIntegrable_const (μ := volume)) (hg_cont.intervalIntegrable _ _)
      (Classical.choose_spec (hminL k)).2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show -(k : ℝ) - (-(k : ℝ) - 1) = 1 by ring, one_mul] at hm
    exact hm
  have hgL : Tendsto (fun k ↦ g (L k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFL_tend
      (fun k ↦ hg_nn (L k)) hL_le
  have hL : Tendsto L atTop atBot :=
    tendsto_atBot.mpr fun b ↦
      ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_le_atBot b)).mono fun k hk ↦ (hL_mem k).2.trans hk
  exact ⟨L, R, hL, hR, hgL, hgR⟩

/-- **Lemma 1 (`L^2(ℝ)` eigenmodes with square-integrable derivative on `ℝ`).** -/
theorem im_eq_zero_of_sq_integrable_helmholtzSol {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hc_ne : ∀ᵐ x, c x ≠ 0)
    (hsol : IsHelmholtzSol c ω u v) (hne : ∃ x : ℝ, u x ≠ 0 ∨ v x ≠ 0)
    (hu : Integrable (fun x : ℝ ↦ ‖u x‖ ^ 2) volume)
    (hv : Integrable (fun x : ℝ ↦ ‖v x‖ ^ 2) volume) :
    ω.im = 0 := by
  obtain ⟨hu_cont, hv_cont⟩ := continuous_of_isHelmholtzSol hsol
  let g : ℝ → ℝ := fun x ↦ ‖u x‖ * ‖v x‖
  have hg_cont : Continuous g := hu_cont.norm.mul hv_cont.norm
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hg_int : Integrable g volume := (hu.add hv).mono' hg_cont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hg_nn x)]
      dsimp only [Pi.add_apply, g]
      nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)])
  obtain ⟨L, R, hL, hR, hgL, hgR⟩ :=
    exists_seq_tendsto_zero_of_continuous_integrable hg_cont hg_nn hg_int
  obtain ⟨x₀, hx₀⟩ := hne
  let a := x₀ - 1; let b := x₀ + 1; have hab : a < b := by linarith
  have hL_le := hL.eventually (eventually_le_atBot a)
  have hR_ge := hR.eventually (eventually_ge_atTop b)
  refine im_eq_zero_of_ibp_tendsto (A := fun k ↦ ∫ x in L k..R k, ‖v x‖ ^ 2)
    (B := fun k ↦ ∫ x in L k..R k, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2)
    (E := fun k ↦ starRingEnd ℂ (u (R k)) * v (R k) - starRingEnd ℂ (u (L k)) * v (L k))
    (pos_integral_invSq_norm_sq hc hc_ne hab (hsol a b hab.le) ⟨by linarith, by linarith⟩ hx₀)
    (by
      filter_upwards [hL_le, hR_ge] with k hkL hkR
      exact intervalIntegral.integral_nonneg (hkL.trans (hab.le.trans hkR)) fun _ _ ↦ sq_nonneg _)
    (by
      filter_upwards [hL_le, hR_ge] with k hkL hkR
      exact intervalIntegral.integral_mono_interval hkL hab.le hkR
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (hkL.trans (hab.le.trans hkR))).mpr
          (integrableOn_invSq_norm_sq hc (hsol (L k) (R k) (hkL.trans (hab.le.trans hkR))).1)))
    (by
      filter_upwards [hL_le, hR_ge] with k hkL hkR
      exact helmholtz_ibp_identity hc (hkL.trans (hab.le.trans hkR))
        (hsol (L k) (R k) (hkL.trans (hab.le.trans hkR))))
    ?_
  have hER : Tendsto (fun k ↦ starRingEnd ℂ (u (R k)) * v (R k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_mul, Complex.norm_conj] using hgR)
  have hEL : Tendsto (fun k ↦ starRingEnd ℂ (u (L k)) * v (L k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_mul, Complex.norm_conj] using hgL)
  simpa only [sub_zero] using hER.sub hEL

/-- **Lemma 1 (`L^2(ℝ)` eigenmodes with essentially bounded `c⁻²`).** -/
theorem im_eq_zero_of_sq_integrable_u_helmholtzSol {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hc_ne : ∀ᵐ x, c x ≠ 0)
    (hbd : ∃ M : ℝ, ∀ᵐ x, (c x)⁻¹ ^ 2 ≤ M)
    (hsol : IsHelmholtzSol c ω u v) (hne : ∃ x : ℝ, u x ≠ 0 ∨ v x ≠ 0)
    (hu : Integrable (fun x : ℝ ↦ ‖u x‖ ^ 2) volume) :
    ω.im = 0 := by
  have hv_int : Integrable (fun x : ℝ ↦ ‖v x‖ ^ 2) volume := by
    by_contra hnv
    obtain ⟨hu_cont, hv_cont⟩ := continuous_of_isHelmholtzSol hsol
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (v t) t := fun t ↦ by
      have hftc : HasDerivAt (fun r ↦ u (t - 1) + ∫ s in (t - 1)..r, v s) (v t) t :=
        (intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable (t - 1) t)
          (hv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hv_cont.continuousAt).const_add _
      exact hftc.congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
          fun r hr ↦ ((hsol (t - 1) (t + 1) (by linarith)).2.2 r hr).1)
    let φ : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2
    let φ' : ℝ → ℝ := fun t ↦ 2 * (starRingEnd ℂ (u t) * v t).re
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
      have hmul : HasDerivAt (fun s ↦ starRingEnd ℂ (u s) * u s)
          (starRingEnd ℂ (v t) * u t + starRingEnd ℂ (u t) * v t) t :=
        (hu_deriv t).star.mul (hu_deriv t)
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
      have hfn : (Complex.reCLM ∘ fun s ↦ starRingEnd ℂ (u s) * u s) = φ := by
        ext s
        have hcs := congrArg Complex.re (Complex.conj_mul' (u s))
        rwa [← Complex.ofReal_pow, Complex.ofReal_re] at hcs
      have hdr : Complex.reCLM (starRingEnd ℂ (v t) * u t + starRingEnd ℂ (u t) * v t) = φ' t := by
        simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, φ']
        ring
      rwa [hfn, hdr] at hre
    obtain ⟨M₀, hM₀⟩ := hbd
    let M : ℝ := max M₀ 0
    let Iu : ℝ := ∫ x : ℝ, ‖u x‖ ^ 2
    let K : ℝ := |(ω ^ 2).re| * (M * Iu)
    have hK_nn : 0 ≤ K := by
      have hIu_nn : 0 ≤ Iu := integral_nonneg fun _ ↦ sq_nonneg _
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (le_max_right M₀ 0) hIu_nn)
    have hdiff_lb : ∀ a b : ℝ, a ≤ b → 2 * ((∫ x in a..b, ‖v x‖ ^ 2) - K) ≤ φ' b - φ' a :=
      fun a b hab ↦ by
        have hB_le : ∫ x in a..b, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2 ≤ M * Iu := by
          rw [intervalIntegral.integral_of_le hab]
          have h1 : IntegrableOn (fun x ↦ (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2) (Ioc a b) volume :=
            (integrableOn_invSq_norm_sq hc (hsol a b hab).1).mono_set Ioc_subset_Icc_self
          have h2 : IntegrableOn (fun x ↦ M * ‖u x‖ ^ 2) (Ioc a b) volume :=
            (hu.const_mul M).integrableOn
          have hle1 : ∫ x in Ioc a b, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2 ≤ ∫ x in Ioc a b, M * ‖u x‖ ^ 2 :=
            setIntegral_mono_ae_restrict h1 h2 (ae_restrict_of_ae (hM₀.mono fun x hx ↦
              mul_le_mul_of_nonneg_right (hx.trans (le_max_left M₀ 0)) (sq_nonneg _)))
          have hle2 : ∫ x in Ioc a b, M * ‖u x‖ ^ 2 ≤ ∫ x, M * ‖u x‖ ^ 2 :=
            setIntegral_le_integral (hu.const_mul M)
              (Eventually.of_forall fun x ↦ mul_nonneg (le_max_right M₀ 0) (sq_nonneg _))
          calc ∫ x in Ioc a b, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2
              ≤ ∫ x in Ioc a b, M * ‖u x‖ ^ 2 := hle1
            _ ≤ ∫ x, M * ‖u x‖ ^ 2 := hle2
            _ = M * Iu := integral_const_mul M (fun x ↦ ‖u x‖ ^ 2)
        have hB_nn : 0 ≤ ∫ x in a..b, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2 :=
          intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity
        have hterm : (ω ^ 2).re * ∫ x in a..b, (c x)⁻¹ ^ 2 * ‖u x‖ ^ 2 ≤ K :=
          mul_le_mul (le_abs_self _) hB_le hB_nn (abs_nonneg _)
        have hibp_re := congrArg Complex.re (helmholtz_ibp_identity hc hab (hsol a b hab))
        rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.sub_re] at hibp_re
        dsimp only [φ']
        linarith
    have hex_large : ∃ N : ℕ, K + 1 < ∫ x in -(N : ℝ)..(N : ℝ), ‖v x‖ ^ 2 := by
      by_contra hle; push Not at hle
      exact hnv (integrable_of_intervalIntegral_norm_bounded (I := K + 1)
        (a := fun n : ℕ ↦ -(n : ℝ)) (b := fun n : ℕ ↦ (n : ℝ)) (l := atTop)
        (fun n ↦ (hv_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
        (Eventually.of_forall fun n ↦ by
          simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hle n))
    obtain ⟨N, hN⟩ := hex_large
    have hN_pos : 1 ≤ N := by
      by_contra h0
      have hNz : N = 0 := by omega
      subst hNz
      simp only [Nat.cast_zero, neg_zero, intervalIntegral.integral_same] at hN
      linarith [hK_nn]
    let a₀ : ℝ := -(N : ℝ); let b₀ : ℝ := (N : ℝ)
    have ha₀b₀ : a₀ ≤ b₀ := by
      dsimp only [a₀, b₀]
      linarith [show (1 : ℝ) ≤ N from by exact_mod_cast hN_pos]
    have hgap : ∀ a b : ℝ, a ≤ a₀ → b₀ ≤ b → 2 ≤ φ' b - φ' a := fun a b ha hb ↦ by
      have hint_mono : ∫ x in a₀..b₀, ‖v x‖ ^ 2 ≤ ∫ x in a..b, ‖v x‖ ^ 2 :=
        intervalIntegral.integral_mono_interval ha ha₀b₀ hb
          (Eventually.of_forall fun _ ↦ sq_nonneg _) ((hv_cont.norm.pow 2).intervalIntegrable a b)
      have hdiff := hdiff_lb a b (ha.trans (ha₀b₀.trans hb))
      linarith
    let C : ℝ := max (∫ x : ℝ, φ x) 0 + 1
    have hC_pos : 0 < C := by positivity
    have hC_gt : ∫ x : ℝ, φ x < C := by dsimp only [C]; linarith [le_max_left (∫ x : ℝ, φ x) 0]
    by_cases hright : ∀ b : ℝ, b₀ ≤ b → 1 ≤ φ' b
    · have hge1 : ∀ x ∈ Icc (b₀ + 1) (b₀ + 1 + C), 1 ≤ φ x := fun x hx ↦ by
        obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ :=
          exists_hasDerivAt_eq_slope φ φ' (by linarith [hx.1] : b₀ < x)
          (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_deriv t)
        have hslope : 1 ≤ (φ x - φ b₀) / (x - b₀) := hc₀_eq ▸ hright c₀ hc₀_mem.1.le
        have hmul := (le_div_iff₀ (sub_pos.mpr (by linarith [hx.1] : b₀ < x))).mp hslope
        have hφb₀ : 0 ≤ φ b₀ := sq_nonneg _
        linarith [hx.1]
      have hle_int : C ≤ ∫ x : ℝ, φ x := by
        have h1 : C ≤ ∫ x in (b₀ + 1)..(b₀ + 1 + C), φ x := by
          have hm := intervalIntegral.integral_mono_on (by linarith [hC_pos] : b₀ + 1 ≤ b₀ + 1 + C)
            (intervalIntegrable_const (μ := volume)) ((hu_cont.norm.pow 2).intervalIntegrable _ _)
            hge1
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show b₀ + 1 + C - (b₀ + 1) = C by ring, mul_one] at hm
          exact hm
        rw [intervalIntegral.integral_of_le (by linarith [hC_pos] : b₀ + 1 ≤ b₀ + 1 + C)] at h1
        exact h1.trans (setIntegral_le_integral hu (Eventually.of_forall fun _ ↦ sq_nonneg _))
      linarith [hC_gt]
    · push Not at hright
      obtain ⟨b₁, hb₁, hφb₁⟩ := hright
      have hleft : ∀ a : ℝ, a ≤ a₀ → φ' a ≤ -1 := fun a ha ↦ by linarith [hgap a b₁ ha hb₁]
      have hge1 : ∀ x ∈ Icc (a₀ - 1 - C) (a₀ - 1), 1 ≤ φ x := fun x hx ↦ by
        obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ :=
          exists_hasDerivAt_eq_slope φ φ' (by linarith [hx.2] : x < a₀)
          (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_deriv t)
        have hslope : (φ a₀ - φ x) / (a₀ - x) ≤ -1 := hc₀_eq ▸ hleft c₀ hc₀_mem.2.le
        have hmul := (div_le_iff₀ (sub_pos.mpr (by linarith [hx.2] : x < a₀))).mp hslope
        have hφa₀ : 0 ≤ φ a₀ := sq_nonneg _
        linarith [hx.2]
      have hle_int : C ≤ ∫ x : ℝ, φ x := by
        have h1 : C ≤ ∫ x in (a₀ - 1 - C)..(a₀ - 1), φ x := by
          have hm := intervalIntegral.integral_mono_on (by linarith [hC_pos] : a₀ - 1 - C ≤ a₀ - 1)
            (intervalIntegrable_const (μ := volume)) ((hu_cont.norm.pow 2).intervalIntegrable _ _)
            hge1
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show a₀ - 1 - (a₀ - 1 - C) = C by ring, mul_one] at hm
          exact hm
        rw [intervalIntegral.integral_of_le (by linarith [hC_pos] : a₀ - 1 - C ≤ a₀ - 1)] at h1
        exact h1.trans (setIntegral_le_integral hu (Eventually.of_forall fun _ ↦ sq_nonneg _))
      linarith [hC_gt]
  exact im_eq_zero_of_sq_integrable_helmholtzSol hc hc_ne hsol hne hu hv_int

end SpectrumAndLemma1

section FloquetBlochAndLemma3

/-- Periodic symmetric medium of period `h > 0`. -/
@[expose] def IsPeriodicSymmetricMedium (c₀ : ℝ → ℝ) (h : ℝ) : Prop :=
  0 < h ∧ IsInvSqLocIntegrable c₀ ∧ (∀ᵐ x, c₀ x ≠ 0) ∧
    (∀ n : ℤ, ∀ᵐ t ∂volume.restrict (Ioo 0 h), (c₀ (n * h + t))⁻¹ ^ 2 = (c₀ t)⁻¹ ^ 2) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 h), (c₀ t)⁻¹ ^ 2 = (c₀ (h - t))⁻¹ ^ 2)

@[grind =] theorem isPeriodicSymmetricMedium_iff (c₀ : ℝ → ℝ) (h : ℝ) :
    IsPeriodicSymmetricMedium c₀ h ↔ 0 < h ∧ IsInvSqLocIntegrable c₀ ∧ (∀ᵐ x, c₀ x ≠ 0) ∧
      (∀ n : ℤ, ∀ᵐ t ∂volume.restrict (Ioo 0 h), (c₀ (n * h + t))⁻¹ ^ 2 = (c₀ t)⁻¹ ^ 2) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 h), (c₀ t)⁻¹ ^ 2 = (c₀ (h - t))⁻¹ ^ 2) := Iff.rfl

/-- Cell-periodicity of the transfer matrix for a periodic symmetric medium. -/
theorem IsPeriodicSymmetricMedium.transfer_period {c₀ : ℝ → ℝ} {h : ℝ}
    (hmed : IsPeriodicSymmetricMedium c₀ h) (ω : ℝ) (n : ℤ) :
    helmholtzTransferMatrix c₀ ω (n * h) ((n + 1) * h) = helmholtzTransferMatrix c₀ ω 0 h := by
  have hper := hmed.2.2.2.1 n; rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hper
  have hshift := helmholtzTransferMatrix_shift hmed.2.1 hmed.2.1 ω ((n : ℝ) * h) hmed.1.le
    (hper.mono fun t ht ↦ by simpa only [add_comm t ((n : ℝ) * h)] using ht)
  rwa [show 0 + (n : ℝ) * h = (n : ℝ) * h from zero_add _,
    show h + (n : ℝ) * h = ((n : ℝ) + 1) * h by ring] at hshift

/-- Reflection symmetry of the unit-cell transfer matrix for a periodic symmetric medium. -/
theorem IsPeriodicSymmetricMedium.transfer_symm_rel {c₀ : ℝ → ℝ} {h : ℝ}
    (hmed : IsPeriodicSymmetricMedium c₀ h) (ω : ℝ) :
    let T := helmholtzTransferMatrix c₀ ω 0 h
    helmholtzSymmetryMat * T * helmholtzSymmetryMat = T⁻¹ ∧
    T * helmholtzSymmetryMat * T * helmholtzSymmetryMat = 1 ∧ T 0 0 = T 1 1 :=
  helmholtzTransferMatrix_symm_rel hmed.2.1 ω hmed.1.le
    (by simpa only [sub_zero, zero_add] using hmed.2.2.2.2)

/-- Floquet–Bloch dispersion spectrum of a periodic medium `(c₀, h)`. -/
@[expose] def blochSpectrum (c₀ : ℝ → ℝ) (h : ℝ) : Set ℝ :=
  {ω : ℝ | ∃ α : ℝ, ((helmholtzTransferMatrix c₀ ω 0 h).map Complex.ofReal -
    Complex.exp (Complex.I * h * α) • 1).det = 0}

/-- Definitional unfolding of `Papers.arxiv_2202_07324.blochSpectrum`. -/
theorem blochSpectrum_def (c₀ : ℝ → ℝ) (h : ℝ) : blochSpectrum c₀ h = {ω : ℝ | ∃ α : ℝ,
    ((helmholtzTransferMatrix c₀ ω 0 h).map Complex.ofReal -
      Complex.exp (Complex.I * h * α) • 1).det = 0} := rfl

@[simp, grind =] theorem mem_blochSpectrum_iff (c₀ : ℝ → ℝ) (h ω : ℝ) :
    ω ∈ blochSpectrum c₀ h ↔ ∃ α : ℝ, ((helmholtzTransferMatrix c₀ ω 0 h).map Complex.ofReal -
      Complex.exp (Complex.I * h * α) • 1).det = 0 := Iff.rfl

/-- Exact Brillouin zone `[0, 2π / h)` for the Bloch dispersion relation (`0 < h`). -/
theorem mem_blochSpectrum_iff_exists_Ico {c₀ : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    ω ∈ blochSpectrum c₀ h ↔ ∃ α ∈ Set.Ico 0 (2 * Real.pi / h),
      ((helmholtzTransferMatrix c₀ ω 0 h).map Complex.ofReal -
        Complex.exp (Complex.I * h * α) • 1).det = 0 := by
  refine ⟨fun ⟨α, hdet⟩ ↦ ?_, fun ⟨α, _, hdet⟩ ↦ ⟨α, hdet⟩⟩
  let L := 2 * Real.pi / h; have hL : 0 < L := div_pos (by positivity) hh
  let k : ℤ := ⌊α / L⌋; let α' : ℝ := α - k * L
  have hr : h * α' = h * α + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [α', L, Int.cast_neg]; field_simp [hh.ne']; ring
  refine ⟨α', ⟨by have hm := mul_le_mul_of_nonneg_right (Int.floor_le (α / L)) hL.le
                  rw [div_mul_cancel₀ α hL.ne'] at hm; linarith,
    by have hm := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (α / L)) hL
       rw [add_mul, one_mul, div_mul_cancel₀ α hL.ne'] at hm; linarith⟩, ?_⟩
  rwa [show Complex.exp (Complex.I * h * α') = Complex.exp (Complex.I * h * α) by
    rw [show Complex.I * (h : ℂ) * (α' : ℂ) = Complex.I * (h : ℂ) * (α : ℂ) + (-k : ℤ) *
      (2 * Real.pi * Complex.I) by calc Complex.I * (h : ℂ) * (α' : ℂ) =
        Complex.I * ((h * α' : ℝ) : ℂ) := by push_cast; ring
      _ = Complex.I * ((h * α + ((-k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by rw [hr]
      _ = Complex.I * (h : ℂ) * (α : ℂ) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]]

/-- General `2 × 2` unimodular matrix characterization of unit-circle eigenvalues. -/
theorem exists_exp_I_mul_det_eq_zero_iff_abs_trace_le_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) :
    (∃ θ : ℝ, (M.map Complex.ofReal - Complex.exp (Complex.I * θ) • 1).det = 0) ↔
      |M.trace| ≤ 2 := by
  have hchar_c : ∀ z : ℂ, (M.map Complex.ofReal - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      1 - (M.trace : ℂ) * z + z ^ 2 := fun z ↦ by
    have hdetC : (M.map Complex.ofReal).det = 1 := by
      rw [Matrix.det_fin_two]; simp only [Matrix.map_apply]
      exact_mod_cast (by simpa [Matrix.det_fin_two] using hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1)
    simpa only [one_smul, hdetC, show (M.map Complex.ofReal).trace = (M.trace : ℂ) by
        simp [Matrix.trace_fin_two], one_pow, mul_one, one_mul] using
      TauCeti.Matrix.det_smul_sub_smul_one_fin_two (M.map Complex.ofReal) 1 z
  have hunit_inv : ∀ θ : ℝ, (Complex.exp (Complex.I * θ))⁻¹ =
      starRingEnd ℂ (Complex.exp (Complex.I * θ)) := fun θ ↦ inv_eq_of_mul_eq_one_left (by
    rw [Complex.conj_mul', show ‖Complex.exp (Complex.I * θ)‖ = 1 by
      simpa only [mul_comm (Complex.I : ℂ)] using Complex.norm_exp_ofReal_mul_I θ]; norm_num)
  refine ⟨fun ⟨θ, h0⟩ ↦ ?_, fun htr ↦ ⟨Real.arccos (M.trace / 2), ?_⟩⟩
  · rw [hchar_c] at h0; set z := Complex.exp (Complex.I * θ)
    have htr_z : (M.trace : ℂ) = z + starRingEnd ℂ z := by
      rw [← hunit_inv θ]; apply mul_right_cancel₀ (Complex.exp_ne_zero (Complex.I * θ))
      rw [add_mul, inv_mul_cancel₀ (Complex.exp_ne_zero (Complex.I * θ))]; linear_combination -h0
    have hre := congrArg Complex.re htr_z
    simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at hre
    have hz1 : ‖z‖ = 1 := by simpa only [z, mul_comm (Complex.I : ℂ)] using
      Complex.norm_exp_ofReal_mul_I θ
    rw [show M.trace = 2 * z.re by linarith, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(Complex.abs_re_le_norm z).trans hz1.le]
  · rw [hchar_c]; set θ := Real.arccos (M.trace / 2)
    have hcos : Real.cos θ = M.trace / 2 :=
      Real.cos_arccos (by linarith [(abs_le.mp htr).1]) (by linarith [(abs_le.mp htr).2])
    have hz_add : Complex.exp (Complex.I * θ) + (Complex.exp (Complex.I * θ))⁻¹ =
        (M.trace : ℂ) := by
      rw [hunit_inv θ]; apply Complex.ext
      · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, show
          (Complex.exp (Complex.I * θ)).re = Real.cos θ by
          simpa only [mul_comm (Complex.I : ℂ)] using Complex.exp_ofReal_mul_I_re θ]; linarith
      · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im]; ring
    rw [← hz_add, add_mul, inv_mul_cancel₀ (Complex.exp_ne_zero (Complex.I * θ))]; ring

/-- Trace characterization of the Floquet–Bloch spectrum. -/
theorem mem_blochSpectrum_iff_abs_trace_le_two {c₀ : ℝ → ℝ} (hc₀ : IsInvSqLocIntegrable c₀)
    (h ω : ℝ) : ω ∈ blochSpectrum c₀ h ↔ |(helmholtzTransferMatrix c₀ ω 0 h).trace| ≤ 2 := by
  rw [blochSpectrum_def, Set.mem_ofPred_eq,
    ← exists_exp_I_mul_det_eq_zero_iff_abs_trace_le_two (det_helmholtzTransferMatrix hc₀ ω 0 h)]
  by_cases hh : h = 0
  · subst hh; simp only [helmholtzTransferMatrix_self, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_smul]; exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ ⟨0, by simp⟩⟩
  · exact ⟨fun ⟨α, h0⟩ ↦ ⟨h * α, by simpa only [Complex.ofReal_mul, mul_assoc] using h0⟩,
      fun ⟨θ, h0⟩ ↦ ⟨θ / h, by rwa [mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hh]⟩⟩

/-- Explicit transfer matrix for a constant nonzero wave speed `c_val` and nonzero frequency `ω`. -/
theorem helmholtzTransferMatrix_const {c_val ω a b : ℝ} (hc : c_val ≠ 0) (hω : ω ≠ 0) :
    let κ := ω / c_val; helmholtzTransferMatrix (fun _ ↦ c_val) ω a b = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.cos (κ * (b - a)) | 0, 1 => Real.sin (κ * (b - a)) / κ
      | 1, 0 => -κ * Real.sin (κ * (b - a)) | 1, 1 => Real.cos (κ * (b - a)) := by
  intro κ; have hκ : κ ≠ 0 := div_ne_zero hω hc; have hadm := isInvSqLocIntegrable_const c_val
  have harg : ∀ t : ℝ, HasDerivAt (fun r ↦ κ * (r - a)) κ t := fun t ↦
    ((hasDerivAt_const t κ).mul ((hasDerivAt_id t).sub_const a)).congr_deriv (by ring)
  have h1 := IsRealHelmholtzSol.helmholtzTransferMatrix_mulVec hadm
    (isRealHelmholtzSol_of_hasDerivAt hadm (fun t ↦ ((harg t).cos).congr_deriv (by ring))
      (fun t ↦ (((harg t).sin).const_mul (-κ)).congr_deriv (by simp only [κ]; field_simp [hc]))) a b
  have h2 := IsRealHelmholtzSol.helmholtzTransferMatrix_mulVec hadm
    (isRealHelmholtzSol_of_hasDerivAt hadm
      (fun t ↦ (((harg t).sin).div_const κ).congr_deriv (by field_simp [hκ]))
      (fun t ↦ ((harg t).cos).congr_deriv (by simp only [κ]; field_simp [hc, hω]))) a b
  simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, zero_div] at h1 h2
  ext i j; fin_cases j
  · have hc0 := congrFun h1 i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc0.symm
  · have hc1 := congrFun h2 i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hc1.symm

/-- Mathematical remark confirming why the full `h`-dependent Brillouin zone `[0, 2π / h)` in
`v2` (line 162 of `SSH_HFH-arXiv.tex`, rather than `[0, 2π)`) is necessary when `h < 1`: at
`h = 1 / 2`, `c₀ ≡ 1`, `ω = 2π`, `T = -1` yet `det(T - exp(i h α) I) ≠ 0` for all `α ∈ [0, 2π)`.
-/
theorem exists_not_abs_lt_one_of_alpha_in_Ico_two_pi :
    let c₀ : ℝ → ℝ := fun _ ↦ 1; let h : ℝ := 1 / 2; let ω : ℝ := 2 * Real.pi
    let T := helmholtzTransferMatrix c₀ ω 0 h
    IsPeriodicSymmetricMedium c₀ h ∧ T = -1 ∧ ω ∈ blochSpectrum c₀ h ∧
    (∀ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ((T.map Complex.ofReal - Complex.exp (Complex.I * h * α) • 1).det ≠ 0)) ∧
    (∀ μ : ℂ, (T.map Complex.ofReal - μ • 1).det = 0 → ‖μ‖ = 1) := by
  intro c₀ h ω T
  have hT : T = -1 := by
    change helmholtzTransferMatrix c₀ ω 0 h = -1
    rw [helmholtzTransferMatrix_const (c_val := 1) (ω := 2 * Real.pi) one_ne_zero (by positivity),
      show (2 * Real.pi / 1) * (h - 0) = Real.pi by simp [h]; ring]
    ext i j; rw [Real.cos_pi, Real.sin_pi]; fin_cases i <;> fin_cases j <;> simp
  have hd1 : ∀ μ : ℂ, (T.map Complex.ofReal - μ • 1).det = 0 → μ = -1 := fun μ hd ↦ by
    rw [show T.map Complex.ofReal - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 - μ) • 1 by
      rw [hT]; ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg],
      Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
    linear_combination -(pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hd
  refine ⟨⟨by norm_num [h], isInvSqLocIntegrable_const 1, Eventually.of_forall fun _ ↦ one_ne_zero,
      fun _ ↦ Eventually.of_forall fun _ ↦ rfl, Eventually.of_forall fun _ ↦ rfl⟩,
    hT, ⟨2 * Real.pi, by
      change (T.map Complex.ofReal - Complex.exp (Complex.I * (h : ℂ) * ((2 * Real.pi : ℝ) : ℂ))
        • 1).det = 0
      rw [hT, show Complex.I * (h : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = Real.pi * Complex.I by
        simp [h]; ring, Complex.exp_pi_mul_I]; simp [Matrix.map_neg, Matrix.map_one]⟩,
    fun α hα hd ↦ by
      have hz := hd1 _ hd; rcases eq_or_lt_of_le hα.1 with rfl | hp
      · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hz; norm_num at hz
      · have him : (Complex.exp (Complex.I * h * α)).im = Real.sin (h * α) := by
          simpa only [show Complex.I * (h : ℂ) * (α : ℂ) = ((h * α : ℝ) : ℂ) * Complex.I by
            push_cast; ring] using Complex.exp_ofReal_mul_I_im (h * α)
        have hsin : 0 < Real.sin (h * α) := Real.sin_pos_of_mem_Ioo
          ⟨by change 0 < (1 / 2 : ℝ) * α; linarith,
            by change (1 / 2 : ℝ) * α < Real.pi; linarith [hα.2]⟩
        have h2 := congrArg Complex.im hz; rw [him, Complex.neg_im, Complex.one_im, neg_zero] at h2
        linarith,
    fun μ hd ↦ by rw [hd1 μ hd, norm_neg, norm_one]⟩

private lemma exists_nonzero_eigenvector_of_det_sub_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    {lam : ℝ} (hdetM : M.det = 1) (htr : 2 < |M.trace|) (hdet : (M - lam • 1).det = 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = lam • v := by
  let A := M - lam • 1
  have hmul : A * A.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
  have hcol : ∀ j : Fin 2, M *ᵥ (fun i ↦ A.adjugate i j) = lam • (fun i ↦ A.adjugate i j) :=
    fun j ↦ by
      have hj : A *ᵥ (fun i : Fin 2 ↦ A.adjugate i j) = 0 := by
        ext i; simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using
          congrFun (congrFun hmul i) j
      ext i; simpa only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.zero_apply, sub_eq_zero] using congrFun hj i
  by_cases h0 : (fun i : Fin 2 ↦ A.adjugate i 0) ≠ 0
  · exact ⟨_, h0, hcol 0⟩
  · by_cases h1 : (fun i : Fin 2 ↦ A.adjugate i 1) ≠ 0
    · exact ⟨_, h1, hcol 1⟩
    · exfalso; push Not at h0 h1
      have hM : M = lam • 1 := by
        have h00 : A 0 0 = 0 := by simpa [Matrix.adjugate_fin_two] using congrFun h1 1
        have h01 : A 0 1 = 0 := by simpa [Matrix.adjugate_fin_two] using congrFun h1 0
        have h10 : A 1 0 = 0 := by simpa [Matrix.adjugate_fin_two] using congrFun h0 1
        have h11 : A 1 1 = 0 := by simpa [Matrix.adjugate_fin_two] using congrFun h0 0
        ext i j; fin_cases i <;> fin_cases j <;> simp_all [A, sub_eq_zero]
      have ha : |lam| = 1 := by
        rcases sq_eq_one_iff.mp (by simpa [hM, Matrix.det_smul, sq] using hdetM) with rfl | rfl <;>
          norm_num
      rw [show M.trace = 2 * lam by simp [hM]; ring, abs_mul, ha,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one] at htr; linarith

private lemma scale_of_det_zero {u v : Fin 2 → ℝ} (hv_ne : v ≠ 0)
    (hdet : u 0 * v 1 - u 1 * v 0 = 0) : ∃ s : ℝ, u = s • v := by
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun hc ↦ hv_ne (by ext i; fin_cases i <;> assumption)
    have hu0 : u 0 = 0 := by
      rw [hv0, mul_zero, sub_zero] at hdet; exact (mul_eq_zero.mp hdet).resolve_right hv1
    refine ⟨u 1 / v 1, ?_⟩; ext i; fin_cases i <;> simp [hv0, hu0, div_mul_cancel₀ _ hv1]
  · refine ⟨u 0 / v 0, ?_⟩; ext i; fin_cases i; · simp [div_mul_cancel₀ _ hv0]
    · simp only [Pi.smul_apply, smul_eq_mul]; change u 1 = u 0 / v 0 * v 1
      rw [div_mul_eq_mul_div, ← show u 1 * v 0 = u 0 * v 1 by linarith, mul_div_cancel_right₀ _ hv0]

/-- **Hyperbolic eigenpairs for unimodular `2 × 2` matrices with `2 < |trace M|` (Lemma 3).** -/
theorem exists_hyperbolic_eigenpairs_of_two_lt_abs_trace
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) (htr : 2 < |M.trace|) :
    ∃ (lam1 lam2 : ℝ) (v1 v2 : Fin 2 → ℝ),
      |lam1| < 1 ∧ 1 < |lam2| ∧ lam1 * lam2 = 1 ∧ lam1 + lam2 = M.trace ∧
      lam1 ≠ lam2 ∧ v1 ≠ 0 ∧ v2 ≠ 0 ∧
      M *ᵥ v1 = lam1 • v1 ∧ M *ᵥ v2 = lam2 • v2 ∧ v1 0 * v2 1 - v1 1 * v2 0 ≠ 0 ∧
      (∀ w : Fin 2 → ℝ, M *ᵥ w = lam1 • w →
        w 0 * v1 1 - w 1 * v1 0 = 0 ∧ ∃ s : ℝ, w = s • v1) ∧
      (M 0 0 = M 1 1 → M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧
        ∀ v : Fin 2 → ℝ, v ≠ 0 → M *ᵥ v = lam1 • v → v 0 ≠ 0 ∧ v 1 ≠ 0) := by
  let τ := M.trace; have hτ_sq : 4 < τ ^ 2 := by nlinarith [abs_nonneg τ, sq_abs τ]
  let Δ := Real.sqrt (τ ^ 2 - 4); have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by linarith)
  have hΔ_sq : Δ ^ 2 = τ ^ 2 - 4 := Real.sq_sqrt (by linarith)
  let lam1 := if 0 < τ then (τ - Δ) / 2 else (τ + Δ) / 2
  let lam2 := if 0 < τ then (τ + Δ) / 2 else (τ - Δ) / 2
  have hsum : lam1 + lam2 = τ := by dsimp only [lam1, lam2]; split_ifs <;> ring
  have hprod : lam1 * lam2 = 1 := by
    dsimp only [lam1, lam2]; split_ifs <;> linear_combination -hΔ_sq / 4
  have h2_gt : 1 < |lam2| := by
    by_cases hτ : 0 < τ
    · have hτ2 : 2 < τ := by rw [abs_of_pos hτ] at htr; exact htr
      exact ((by simp only [lam2, hτ, ↓reduceIte]; linarith : 1 < lam2).trans_le (le_abs_self _))
    · have hτ2 : τ < -2 := by rw [abs_of_nonpos (le_of_not_gt hτ)] at htr; linarith
      rw [abs_of_neg (by simp only [lam2, hτ, ↓reduceIte]; linarith)]
      simp only [lam2, hτ, ↓reduceIte]; linarith
  have h1_lt : |lam1| < 1 := by
    nlinarith [abs_nonneg lam1, show |lam1| * |lam2| = 1 by rw [← abs_mul, hprod, abs_one]]
  have hne : lam1 ≠ lam2 := fun heq ↦ by have hgt : 1 < |lam1| := heq ▸ h2_gt; linarith
  have hchar : ∀ lam : ℝ, lam ^ 2 - τ * lam + 1 = 0 → (M - lam • 1).det = 0 := fun lam hq ↦ by
    have hp := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M 1 lam
    simp only [one_smul, one_pow, mul_one, one_mul, hdet] at hp; rw [hp]; linear_combination hq
  obtain ⟨v1, hv1_ne, hv1⟩ := exists_nonzero_eigenvector_of_det_sub_eq_zero hdet htr
    (hchar lam1 (by linear_combination lam1 * hsum - hprod))
  obtain ⟨v2, hv2_ne, hv2⟩ := exists_nonzero_eigenvector_of_det_sub_eq_zero hdet htr
    (hchar lam2 (by linear_combination lam2 * hsum - hprod))
  refine ⟨lam1, lam2, v1, v2, h1_lt, h2_gt, hprod, hsum, hne, hv1_ne, hv2_ne, hv1, hv2,
    fun h0 ↦ ?_, fun w hw ↦ ?_, fun h00 ↦ ?_⟩
  · obtain ⟨s, hs⟩ := scale_of_det_zero hv1_ne (by linarith)
    exact hne (smul_left_injective ℝ hv2_ne (by
      dsimp only; rw [← hv2, hs, Matrix.mulVec_smul, hv1, smul_comm])).symm
  · have hdw : w 0 * v1 1 - w 1 * v1 0 = 0 := by
      by_contra hnz
      let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if j = 0 then w i else v1 i
      have hPd : P.det ≠ 0 := fun h0 ↦ hnz (by
        have hd : P.det = w 0 * v1 1 - v1 0 * w 1 := by simp [P, Matrix.det_fin_two]
        linarith)
      have hMP : M * P = lam1 • P := by
        ext i j; fin_cases j
        · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            congrFun hw i
        · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            congrFun hv1 i
      have hMe : M = lam1 • 1 := by
        simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPd.isUnit, Matrix.mul_one,
          Matrix.smul_mul] using congrArg (fun X ↦ X * P⁻¹) hMP
      rw [show M.trace = 2 * lam1 by simp [hMe]; ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htr; linarith
    exact ⟨hdw, scale_of_det_zero hv1_ne hdw⟩
  · have h00s : 1 < M 0 0 ^ 2 := by
      rw [show M.trace = 2 * M 0 0 by rw [Matrix.trace_fin_two, ← h00]; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htr; nlinarith [sq_abs (M 0 0)]
    have hde : M 0 0 ^ 2 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two, ← h00, sq] using hdet
    have h01 : M 0 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, sub_zero] at hde; linarith
    have h10 : M 1 0 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, sub_zero] at hde; linarith
    refine ⟨h01, h10, fun v hv_ne hv ↦ ⟨fun hv0 ↦ ?_, fun hv1 ↦ ?_⟩⟩
    · have hr0 := congrFun hv 0; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0,
        mul_zero, zero_add, Pi.smul_apply, smul_eq_mul] at hr0
      exact hv_ne (by
        ext i; fin_cases i <;> [exact hv0; exact (mul_eq_zero.mp hr0).resolve_left h01])
    · have hr1 := congrFun hv 1; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1,
        mul_zero, add_zero, Pi.smul_apply, smul_eq_mul] at hr1
      exact hv_ne (by
        ext i; fin_cases i <;> [exact (mul_eq_zero.mp hr1).resolve_left h10; exact hv1])

/-- **Hyperbolic eigenpairs outside the Bloch spectrum (Lemma 3).** -/
theorem exists_hyperbolic_eigenpairs_of_not_mem_blochSpectrum {c₀ : ℝ → ℝ} {h ω : ℝ}
    (hmed : IsPeriodicSymmetricMedium c₀ h) (hω : ω ∉ blochSpectrum c₀ h) :
    let T := helmholtzTransferMatrix c₀ ω 0 h
    2 < |T.trace| ∧ T 0 0 = T 1 1 ∧ T 0 1 ≠ 0 ∧ T 1 0 ≠ 0 ∧
    ∃ (lam1 lam2 : ℝ) (v1 v2 : Fin 2 → ℝ),
      |lam1| < 1 ∧ 1 < |lam2| ∧ lam1 * lam2 = 1 ∧ lam1 + lam2 = T.trace ∧
      lam1 ≠ lam2 ∧ v1 ≠ 0 ∧ v2 ≠ 0 ∧
      T *ᵥ v1 = lam1 • v1 ∧ T *ᵥ v2 = lam2 • v2 ∧ v1 0 * v2 1 - v1 1 * v2 0 ≠ 0 ∧
      v1 0 ≠ 0 ∧ v1 1 ≠ 0 ∧ (∀ w : Fin 2 → ℝ, T *ᵥ w = lam1 • w →
        w 0 * v1 1 - w 1 * v1 0 = 0 ∧ ∃ s : ℝ, w = s • v1) := by
  intro T; have htr : 2 < |T.trace| := by
    rw [mem_blochSpectrum_iff_abs_trace_le_two hmed.2.1] at hω; exact lt_of_not_ge hω
  obtain ⟨lam1, lam2, v1, v2, h1, h2, hprod, hsum, hne, hv1_ne, hv2_ne, hv1, hv2, hbasis, huniq,
    hdiag⟩ := exists_hyperbolic_eigenpairs_of_two_lt_abs_trace
      (det_helmholtzTransferMatrix hmed.2.1 ω 0 h) htr
  obtain ⟨h01, h10, hvnz⟩ := hdiag (hmed.transfer_symm_rel ω).2.2
  obtain ⟨hv10, hv11⟩ := hvnz v1 hv1_ne hv1
  exact ⟨htr, (hmed.transfer_symm_rel ω).2.2, h01, h10, lam1, lam2, v1, v2, h1, h2, hprod, hsum,
    hne, hv1_ne, hv2_ne, hv1, hv2, hbasis, hv10, hv11, huniq⟩

/-- A localized eigenmode of the Helmholtz problem for wave speed `c` and frequency `ω` is a
nontrivial global Carathéodory solution `(u, v)` on `ℝ` decaying to `0` as `x → ±∞`. -/
@[expose] def IsHelmholtzLocalizedSol (c : ℝ → ℝ) (ω : ℂ) (u v : ℝ → ℂ) : Prop :=
  IsHelmholtzSol c ω u v ∧ (∃ x : ℝ, u x ≠ 0 ∨ v x ≠ 0) ∧
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
    Tendsto u atBot (𝓝 0) ∧ Tendsto v atBot (𝓝 0)

@[simp, grind =]
theorem isHelmholtzLocalizedSol_iff (c : ℝ → ℝ) (ω : ℂ) (u v : ℝ → ℂ) :
    IsHelmholtzLocalizedSol c ω u v ↔ IsHelmholtzSol c ω u v ∧ (∃ x : ℝ, u x ≠ 0 ∨ v x ≠ 0) ∧
      Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
      Tendsto u atBot (𝓝 0) ∧ Tendsto v atBot (𝓝 0) := Iff.rfl

/-- Any localized eigenmode of a locally `L¹` real wave speed `c ≠ 0` a.e. has real frequency
(`ω.im = 0`). -/
theorem IsHelmholtzLocalizedSol.im_eq_zero {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    (hc_ne : ∀ᵐ x, c x ≠ 0) {ω : ℂ} {u v : ℝ → ℂ} (hloc : IsHelmholtzLocalizedSol c ω u v) :
    ω.im = 0 :=
  im_eq_zero_of_decaying_helmholtzSol hc hc_ne hloc.1 hloc.2.1
    ⟨fun n ↦ -(n : ℝ), fun n ↦ (n : ℝ), tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop,
      tendsto_natCast_atTop_atTop, hloc.2.2.2.2.1.comp (tendsto_neg_atTop_atBot.comp
      tendsto_natCast_atTop_atTop), hloc.2.2.2.2.2.comp (tendsto_neg_atTop_atBot.comp
      tendsto_natCast_atTop_atTop), hloc.2.2.1.comp tendsto_natCast_atTop_atTop,
      hloc.2.2.2.1.comp tendsto_natCast_atTop_atTop⟩

end FloquetBlochAndLemma3

end Papers.arxiv_2202_07324
