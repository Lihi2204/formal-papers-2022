module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.Analysis.CrouzeixPalencia.Basic
public import Papers.arxiv_2210_09567.ConvexNearBest

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Contour.Dixon.H2.Diff

/-!
# Double-Layer Potential Theory on Smooth Convex Support Envelopes

This module develops the real double-layer potential theory on smooth strictly convex
support-envelope curves $\gamma_H(\theta) = (H(\theta) + i H'(\theta)) e^{i\theta}$ needed for
near-best harmonic polynomial approximation on compact convex sets:
1. The real double-layer density `dlDensity`, its Cauchy-kernel representation, interior mass
   identity `integral_dlDensity_eq_two`, uniform boundary boundedness, and boundary mass identity
   `integral_dlDensity_boundary_eq_one`.
2. The boundary Neumann--Poincaré integral operator `dlOperator` and its continuously extended
   harmonic potential `dlPotential` in $H(\overline{\Omega_H})$.
3. The exterior total variation bound `integral_abs_dlDensity_le_two` ($\int_0^{2\pi}
   |\mathrm{dlDensity}_H(\theta, z)|\,d\theta \le 2$ for $z \notin \overline{\Omega_H}$).

## Main declarations

* `Papers.«arxiv-2210.09567».dlDensity`, `Papers.«arxiv-2210.09567».dlDensity_eq_re_cauchy`,
  `Papers.«arxiv-2210.09567».integral_dlDensity_eq_two`,
  `Papers.«arxiv-2210.09567».integral_dlDensity_boundary_eq_one`.
* `Papers.«arxiv-2210.09567».dlOperator`, `Papers.«arxiv-2210.09567».dlPotential`,
  `Papers.«arxiv-2210.09567».memHarmonicSpaceOn_dlPotential`.
* `Papers.«arxiv-2210.09567».integral_abs_dlDensity_le_two`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 3, Theorem 4 (`\label{th2}`, lines 314--322): harmonic double-layer potential
  representation and exterior total variation estimate on smooth interior convex envelopes.
-/

public section

namespace Papers.arxiv_2210_09567

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Real

/-! ### 1. Elementary Periodic Helpers and Double-Layer Density -/

private lemma periodic_deriv_two_pi {Φ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ)
    (hper : Function.Periodic Φ (2 * Real.pi)) : Function.Periodic (deriv Φ) (2 * Real.pi) :=
  fun x ↦ by
    have hd := (hΦ (x + 2 * Real.pi)).hasDerivAt.comp_add_const x (2 * Real.pi)
    rw [funext hper] at hd; exact hd.deriv.symm

private lemma exists_mem_Icc_neg_pi_pi_add_int_mul (x : ℝ) :
    ∃ y ∈ Icc (-Real.pi) Real.pi, ∃ k : ℤ, x = y + k * (2 * Real.pi) := by
  let k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
  refine ⟨x - k * (2 * Real.pi), ⟨?_, ?_⟩, k, by ring⟩
  · have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((x + Real.pi) / (2 * Real.pi)))
    linarith
  · have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((x + Real.pi) / (2 * Real.pi)))
    linarith

private lemma exists_mem_Ico_two_pi_add_int_mul (x : ℝ) :
    ∃ y ∈ Ico 0 (2 * Real.pi), ∃ k : ℤ, x = y + k * (2 * Real.pi) := by
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  refine ⟨x - k * (2 * Real.pi), ⟨?_, ?_⟩, k, by ring⟩
  · have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi))); linarith
  · have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi))); linarith

private lemma one_sub_cos_eq_two_sin_sq (y : ℝ) : 1 - Real.cos y = 2 * Real.sin (|y| / 2) ^ 2 := by
  have hc : Real.cos y = Real.cos (2 * (|y| / 2)) := by
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0]; ring_nf
    · rw [abs_of_nonpos h0, ← Real.cos_neg y]; ring_nf
  rw [hc, Real.cos_two_mul', Real.sin_sq]; ring

private lemma periodic_exists_min_max {f : ℝ → ℝ} (hf_c : Continuous f)
    (hf_p : Function.Periodic f (2 * Real.pi)) :
    ∃ θ_min θ_max : ℝ, ∀ θ : ℝ, f θ_min ≤ f θ ∧ f θ ≤ f θ_max := by
  obtain ⟨θ_min, -, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hf_c.continuousOn
  obtain ⟨θ_max, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hf_c.continuousOn
  refine ⟨θ_min, θ_max, fun θ ↦ ?_⟩
  obtain ⟨y, hy, k, rfl⟩ := exists_mem_Ico_two_pi_add_int_mul θ
  rw [hf_p.int_mul k y]
  exact ⟨isMinOn_iff.mp hmin y ⟨hy.1, hy.2.le⟩, isMaxOn_iff.mp hmax y ⟨hy.1, hy.2.le⟩⟩

private lemma re_curve_mul_exp_neg (H : ℝ → ℝ) (θ : ℝ) :
    (supportEnvelopeCurve H θ * Complex.exp (-((θ : ℂ) * I))).re = H θ := by
  rw [supportEnvelopeCurve_def, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    mul_one]; simp

private lemma cont_per_curv {r₀ R₀ δ : ℝ} {H : ℝ → ℝ} (hH : IsSupportEnvelope r₀ R₀ δ H) :
    Continuous (fun θ ↦ H θ + deriv (deriv H) θ) ∧
      Function.Periodic (fun θ ↦ H θ + deriv (deriv H) θ) (2 * Real.pi) := by
  obtain ⟨hc3, hper, _, _, _, _⟩ := isSupportEnvelope_iff.mp hH
  have hc2 : ContDiff ℝ 2 (deriv H) := (contDiff_succ_iff_deriv (n := 2) |>.mp hc3).2.2
  have hd1 := periodic_deriv_two_pi (hc3.differentiable (by simp)) hper
  have hd2 := periodic_deriv_two_pi (hc2.differentiable (by simp)) hd1
  exact ⟨hc3.continuous.add (hc2.continuous_deriv one_le_two), fun θ ↦ by simp [hper θ, hd2 θ]⟩

/-- Real double-layer density along `supportEnvelopeCurve H`:
$\mu(\gamma_H(\theta), z)\,(H(\theta) + H''(\theta))$ with outward unit normal $e^{i\theta}$. -/
noncomputable def dlDensity (H : ℝ → ℝ) (θ : ℝ) (z : ℂ) : ℝ :=
  Complex.doubleLayerKernel (supportEnvelopeCurve H θ) (Complex.exp ((θ : ℂ) * I)) z *
    (H θ + deriv (deriv H) θ)

/-- Definitional formula for `dlDensity`. -/
theorem dlDensity_def (H : ℝ → ℝ) (θ : ℝ) (z : ℂ) :
    dlDensity H θ z =
      Complex.doubleLayerKernel (supportEnvelopeCurve H θ) (Complex.exp ((θ : ℂ) * I)) z *
        (H θ + deriv (deriv H) θ) := by rfl

/-- Explicit real formula for `dlDensity`. -/
theorem dlDensity_eq_formula (H : ℝ → ℝ) (θ : ℝ) (z : ℂ) :
    dlDensity H θ z = (1 / Real.pi) *
      ((H θ - (z * Complex.exp (-((θ : ℂ) * I))).re) / ‖supportEnvelopeCurve H θ - z‖ ^ 2) *
        (H θ + deriv (deriv H) θ) := by
  have hst : star (Complex.exp ((θ : ℂ) * I)) = Complex.exp (-((θ : ℂ) * I)) := by
    rw [star_def, ← Complex.exp_conj]; simp [mul_neg]
  have hre : (Complex.exp ((θ : ℂ) * I) * star (supportEnvelopeCurve H θ - z)).re =
      H θ - (z * Complex.exp (-((θ : ℂ) * I))).re := by
    rw [← Complex.conj_re (Complex.exp ((θ : ℂ) * I) * star (supportEnvelopeCurve H θ - z)),
      ← star_def, star_mul, star_star, hst, sub_mul, Complex.sub_re, re_curve_mul_exp_neg]
  rw [dlDensity_def, Complex.doubleLayerKernel_def, hre]

/-- Cauchy-kernel real-part identity for `dlDensity`. -/
theorem dlDensity_eq_re_cauchy {r₀ R₀ δ : ℝ} {H : ℝ → ℝ} (hH : IsSupportEnvelope r₀ R₀ δ H)
    (θ : ℝ) (z : ℂ) :
    dlDensity H θ z =
      (((Real.pi : ℂ) * I)⁻¹ *
        (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z))).re := by
  have hre := Complex.re_two_pi_I_inv_mul_I_mul_div_sub
    (supportEnvelopeCurve H θ) (Complex.exp ((θ : ℂ) * I)) z
  have halg : ((Real.pi : ℂ) * I)⁻¹ *
        (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z)) =
      ((2 * (H θ + deriv (deriv H) θ) : ℝ) : ℂ) *
        ((2 * (Real.pi : ℂ) * I)⁻¹ *
          ((I * Complex.exp ((θ : ℂ) * I)) / (supportEnvelopeCurve H θ - z))) := by
    rw [deriv_supportEnvelopeCurve hH θ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi, Complex.I_ne_zero]
  rw [halg, Complex.re_ofReal_mul, hre, dlDensity_def]; ring

/-- Periodicity of `dlDensity H · z` in $\theta$. -/
theorem periodic_dlDensity {r₀ R₀ δ : ℝ} {H : ℝ → ℝ} (hH : IsSupportEnvelope r₀ R₀ δ H) (z : ℂ) :
    Function.Periodic (fun θ ↦ dlDensity H θ z) (2 * Real.pi) := fun θ ↦ by
  have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcp := (cont_per_curv hH).2 θ; dsimp only at hcp
  dsimp only; rw [dlDensity_def, dlDensity_def, periodic_supportEnvelopeCurve hH θ, hexp, hcp]

/-- Nonnegativity of `dlDensity H θ z` for $z \in \overline{\Omega_H}$. -/
theorem dlDensity_nonneg_of_mem_closure {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ closure (supportEnvelopeDomain H)) (θ : ℝ) :
    0 ≤ dlDensity H θ z := by
  rw [closure_supportEnvelopeDomain_eq hH hr₀] at hz
  rw [dlDensity_eq_formula]
  have hcurv : 0 ≤ H θ + deriv (deriv H) θ := by
    linarith [(isSupportEnvelope_iff.mp hH).2.2.2.2.2 θ]
  have hnum : 0 ≤ H θ - (z * Complex.exp (-((θ : ℂ) * I))).re := sub_nonneg.mpr (hz θ)
  positivity

private lemma continuous_dlDensity_of_avoid {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) {z : ℂ} (hne : ∀ θ, supportEnvelopeCurve H θ ≠ z) :
    Continuous fun θ ↦ dlDensity H θ z := by
  rw [show (fun θ ↦ dlDensity H θ z) = _ from funext fun θ ↦ dlDensity_eq_formula H θ z]
  have hnum : Continuous fun θ : ℝ ↦ H θ - (z * Complex.exp (-((θ : ℂ) * I))).re :=
    (isSupportEnvelope_iff.mp hH).1.continuous.sub (Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg)))
  exact (continuous_const.mul (hnum.div
    (((contDiff_supportEnvelopeCurve hH).continuous.sub continuous_const).norm.pow 2) fun θ ↦
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne θ)))).ne')).mul (cont_per_curv hH).1

/-- Measurability of $\theta \mapsto \mathrm{dlDensity}_H(\theta, z)$. -/
theorem measurable_dlDensity {r₀ R₀ δ : ℝ} {H : ℝ → ℝ} (hH : IsSupportEnvelope r₀ R₀ δ H) (z : ℂ) :
    Measurable fun θ ↦ dlDensity H θ z := by
  rw [show (fun θ ↦ dlDensity H θ z) = _ from funext fun θ ↦ dlDensity_eq_formula H θ z]
  have hnum : Continuous fun θ : ℝ ↦ H θ - (z * Complex.exp (-((θ : ℂ) * I))).re :=
    (isSupportEnvelope_iff.mp hH).1.continuous.sub (Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg)))
  have hden : Continuous fun θ : ℝ ↦ ‖supportEnvelopeCurve H θ - z‖ ^ 2 :=
    ((contDiff_supportEnvelopeCurve hH).continuous.sub continuous_const).norm.pow 2
  exact (measurable_const.mul (hnum.measurable.div hden.measurable)).mul
    (cont_per_curv hH).1.measurable

/-- **Interior mass identity**: $\int_0^{2\pi} \mathrm{dlDensity}_H(\theta, z)\,d\theta = 2$ for
every $z \in \Omega_H$. -/
theorem integral_dlDensity_eq_two {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ supportEnvelopeDomain H) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), dlDensity H θ z = 2 := by
  have hγ_c2 := contDiff_supportEnvelopeCurve hH
  have hne : ∀ θ : ℝ, supportEnvelopeCurve H θ ≠ z := fun θ hEq ↦ by
    have hfr := supportEnvelopeCurve_mem_frontier hH hr₀ hδ θ
    rw [(isOpen_supportEnvelopeDomain hH).frontier_eq, hEq] at hfr; exact hfr.2 hz
  have hq_cont : Continuous fun θ ↦
      ((Real.pi : ℂ) * I)⁻¹ *
        (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z)) :=
    continuous_const.mul ((hγ_c2.continuous_deriv one_le_two).div
      (hγ_c2.continuous.sub continuous_const) fun θ ↦ sub_ne_zero.mpr (hne θ))
  have hw := windingNumber_supportEnvelopeCurve_eq_one hH hr₀ hδ hz
  have hint_w : IntervalIntegrable
      (fun θ ↦ (supportEnvelopeCurve H θ - z)⁻¹ * deriv (supportEnvelopeCurve H) θ)
      volume 0 (2 * Real.pi) :=
    (((hγ_c2.continuous.sub continuous_const).inv₀ fun θ ↦ sub_ne_zero.mpr (hne θ)).mul
      (hγ_c2.continuous_deriv one_le_two)).intervalIntegrable 0 (2 * Real.pi)
  have hw_eq := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    hγ_c2.continuous.continuousOn (fun θ _ ↦ hne θ) hint_w
  rw [hw] at hw_eq
  have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hint_c : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.pi : ℂ) * I)⁻¹ *
      (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z)) = 2 := by
    have hmul : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (supportEnvelopeCurve H θ - z)⁻¹ * deriv (supportEnvelopeCurve H) θ =
        2 * (Real.pi : ℂ) * I := ((inv_mul_eq_iff_eq_mul₀ h2pi_ne).mp hw_eq.symm).trans (mul_one _)
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.pi : ℂ) * I)⁻¹ *
          (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z))) =
        ((Real.pi : ℂ) * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (supportEnvelopeCurve H θ - z)⁻¹ * deriv (supportEnvelopeCurve H) θ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [div_eq_inv_mul]
    rw [hcongr, hmul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, Complex.I_ne_zero]
  have hre_int := Complex.reCLM.intervalIntegral_comp_comm
    (hq_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  have hcongr2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), dlDensity H θ z) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((Real.pi : ℂ) * I)⁻¹ *
          (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z))).re :=
    intervalIntegral.integral_congr fun θ _ ↦ dlDensity_eq_re_cauchy hH θ z
  rw [hcongr2, show (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((Real.pi : ℂ) * I)⁻¹ *
        (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z))).re) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.pi : ℂ) * I)⁻¹ *
        (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z))).re from by
    simpa using hre_int, hint_c]; simp

/-! ### 2. Angle Derivative, Boundary Kernel Bounds, and Boundary Mass -/

private lemma hasDerivAt_arctan_div_mul_sub {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) {c z : ℂ} (hc : c ≠ 0) {θ : ℝ}
    (hpos : 0 < (c * (supportEnvelopeCurve H θ - z)).re) :
    HasDerivAt (fun t ↦ Real.arctan
      ((c * (supportEnvelopeCurve H t - z)).im / (c * (supportEnvelopeCurve H t - z)).re))
      (Real.pi * dlDensity H θ z) θ := by
  let w : ℝ → ℂ := fun t ↦ c * (supportEnvelopeCurve H t - z)
  have hw_d : HasDerivAt w (c * deriv (supportEnvelopeCurve H) θ) θ :=
    (((hasDerivAt_supportEnvelopeCurve hH θ).congr_deriv
      (deriv_supportEnvelopeCurve hH θ).symm).sub_const z).const_mul c
  have hre_d : HasDerivAt (fun t ↦ (w t).re) (c * deriv (supportEnvelopeCurve H) θ).re θ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hw_d
  have him_d : HasDerivAt (fun t ↦ (w t).im) (c * deriv (supportEnvelopeCurve H) θ).im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hw_d
  have hat_d := HasDerivAt.comp θ (Real.hasDerivAt_arctan ((w θ).im / (w θ).re))
    (him_d.div hre_d hpos.ne')
  refine hat_d.congr_deriv ?_
  have hw_ne : w θ ≠ 0 := fun h0 ↦ by
    have : (w θ).re = 0 := by rw [h0]; rfl
    exact hpos.ne' this
  have hnorm_sq : (w θ).re ^ 2 + (w θ).im ^ 2 = ‖w θ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hden_ne : (w θ).re ^ 2 + (w θ).im ^ 2 ≠ 0 :=
    hnorm_sq.symm ▸ (sq_pos_of_pos (norm_pos_iff.mpr hw_ne)).ne'
  have hdiv_im : (c * deriv (supportEnvelopeCurve H) θ / w θ).im =
      ((c * deriv (supportEnvelopeCurve H) θ).im * (w θ).re -
        (w θ).im * (c * deriv (supportEnvelopeCurve H) θ).re) / ‖w θ‖ ^ 2 := by
    rw [Complex.div_im, Complex.normSq_eq_norm_sq]; ring
  have him_eq : (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z)).im =
      Real.pi * dlDensity H θ z := by
    rw [deriv_supportEnvelopeCurve hH θ,
      show I * ((H θ + deriv (deriv H) θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) /
          (supportEnvelopeCurve H θ - z) =
        ((H θ + deriv (deriv H) θ : ℝ) : ℂ) *
          ((I * Complex.exp ((θ : ℂ) * I)) / (supportEnvelopeCurve H θ - z)) by ring,
      Complex.im_ofReal_mul, Complex.im_I_mul_div_sub_eq_pi_mul_doubleLayerKernel,
      dlDensity_def]; ring
  rw [← him_eq, ← mul_div_mul_left _ _ hc, hdiv_im, ← hnorm_sq, div_pow]
  have hre_ne : (w θ).re ≠ 0 := hpos.ne'
  field_simp [hre_ne, hden_ne]

private lemma chord_lower_bound {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hδ : 0 < δ) (θ φ : ℝ) :
    2 * δ ^ 2 * (1 - Real.cos (θ - φ)) ≤
      ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ‖ ^ 2 := by
  have hcurv := (isSupportEnvelope_iff.mp hH).2.2.2.2.2
  obtain ⟨y, hy, k, hy_eq⟩ := exists_mem_Icc_neg_pi_pi_add_int_mul (θ - φ)
  let θ' : ℝ := φ + y
  have hθ_eq : θ = θ' + k * (2 * Real.pi) := by dsimp [θ']; linarith
  rw [hθ_eq, (periodic_supportEnvelopeCurve hH).int_mul k θ',
    show θ' + k * (2 * Real.pi) - φ = y + k * (2 * Real.pi) by dsimp [θ']; ring,
    Real.cos_add_int_mul_two_pi]
  have hstep : ∀ a b : ℝ, a ≤ b → b - a ≤ Real.pi →
      2 * δ * Real.sin ((b - a) / 2) ≤ ‖supportEnvelopeCurve H b - supportEnvelopeCurve H a‖ := by
    intro a b hab hpi
    let u : ℝ := (a + b) / 2
    let f : ℝ → ℝ := fun s ↦ (supportEnvelopeCurve H s * (-I * Complex.exp (-((u : ℂ) * I)))).re
    have hfd : ∀ s : ℝ, HasDerivAt f ((H s + deriv (deriv H) s) * Real.cos (s - u)) s := fun s ↦ by
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_supportEnvelopeCurve hH s).mul_const
          (-I * Complex.exp (-((u : ℂ) * I)))) : HasDerivAt f _ s).congr_deriv ?_
      change (I * ((H s + deriv (deriv H) s : ℝ) : ℂ) * Complex.exp ((s : ℂ) * I) *
        (-I * Complex.exp (-((u : ℂ) * I)))).re = _
      have hm : I * ((H s + deriv (deriv H) s : ℝ) : ℂ) * Complex.exp ((s : ℂ) * I) *
          (-I * Complex.exp (-((u : ℂ) * I))) =
          ((H s + deriv (deriv H) s : ℝ) : ℂ) * Complex.exp (((s - u : ℝ) : ℂ) * I) := by
        rw [show ((s - u : ℝ) : ℂ) * I = (s : ℂ) * I + -((u : ℂ) * I) by push_cast; ring,
          Complex.exp_add]
        linear_combination -(((H s + deriv (deriv H) s : ℝ) : ℂ) * Complex.exp ((s : ℂ) * I) *
          Complex.exp (-((u : ℂ) * I))) * Complex.I_mul_I
      rw [hm, Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hint : IntervalIntegrable (fun s ↦ (H s + deriv (deriv H) s) * Real.cos (s - u))
        volume a b := ((cont_per_curv hH).1.mul
      (Real.continuous_cos.comp (continuous_id.sub continuous_const))).intervalIntegrable a b
    have hcos_int : ∫ s in a..b, δ * Real.cos (s - u) = 2 * δ * Real.sin ((b - a) / 2) := by
      have hd : ∀ s, HasDerivAt (fun t ↦ δ * Real.sin (t - u)) (δ * Real.cos (s - u)) s := fun s ↦
        (((hasDerivAt_id s).sub_const u).sin.const_mul δ).congr_deriv
          (by simp only [id_eq]; ring_nf)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).const_mul
          δ).intervalIntegrable a b),
        show b - u = (b - a) / 2 by dsimp [u]; ring,
        show a - u = -((b - a) / 2) by dsimp [u]; ring, Real.sin_neg]; ring
    have hmono : 2 * δ * Real.sin ((b - a) / 2) ≤ f b - f a := by
      rw [← hcos_int, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hfd s) hint]
      refine intervalIntegral.integral_mono_on hab
        (((Real.continuous_cos.comp (continuous_id.sub continuous_const)).const_mul
          δ).intervalIntegrable a b) hint fun s hs ↦
        mul_le_mul_of_nonneg_right (by linarith [hcurv s])
          (Real.cos_nonneg_of_mem_Icc ⟨by dsimp [u]; linarith [hs.1, hpi],
            by dsimp [u]; linarith [hs.2, hpi]⟩)
    refine hmono.trans ?_
    have heq : f b - f a = ((supportEnvelopeCurve H b - supportEnvelopeCurve H a) *
        (-I * Complex.exp (-((u : ℂ) * I)))).re := by dsimp [f]; rw [sub_mul, Complex.sub_re]
    rw [heq]
    exact (Complex.re_le_norm _).trans (by
      rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul,
        show -((u : ℂ) * I) = ((-u : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
  have hlin : 2 * δ * Real.sin (|y| / 2) ≤
      ‖supportEnvelopeCurve H θ' - supportEnvelopeCurve H φ‖ := by
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0]
      simpa [θ'] using hstep φ θ' (by dsimp [θ']; linarith) (by dsimp [θ']; linarith [hy.2])
    · rw [abs_of_nonpos hy0, norm_sub_rev]
      simpa [θ'] using hstep θ' φ (by dsimp [θ']; linarith) (by dsimp [θ']; linarith [hy.1])
  have hsin_nn : 0 ≤ Real.sin (|y| / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by have := abs_le.mpr hy; linarith [Real.pi_pos])
  rw [one_sub_cos_eq_two_sin_sq]
  calc 2 * δ ^ 2 * (2 * Real.sin (|y| / 2) ^ 2) = (2 * δ * Real.sin (|y| / 2)) ^ 2 := by ring
    _ ≤ ‖supportEnvelopeCurve H θ' - supportEnvelopeCurve H φ‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2

private lemma sub_re_supportEnvelopeCurve_le {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) {M : ℝ} (hM : ∀ s, H s + deriv (deriv H) s ≤ M)
    (θ φ : ℝ) :
    H θ - (supportEnvelopeCurve H φ * Complex.exp (-((θ : ℂ) * I))).re ≤
      M * (1 - Real.cos (θ - φ)) := by
  have hper := (isSupportEnvelope_iff.mp hH).2.1
  obtain ⟨y, hy, k, hy_eq⟩ := exists_mem_Icc_neg_pi_pi_add_int_mul (θ - φ)
  let θ' : ℝ := φ + y
  have hθ_eq : θ = θ' + k * (2 * Real.pi) := by dsimp [θ']; linarith
  have hexp_per : Complex.exp (-(((θ' + k * (2 * Real.pi) : ℝ) : ℂ) * I)) =
      Complex.exp (-((θ' : ℂ) * I)) := by
    push_cast; rw [add_mul, neg_add, Complex.exp_add,
      show -((k : ℂ) * (2 * (Real.pi : ℂ)) * I) = ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hθ_eq, hper.int_mul k θ', hexp_per,
    show θ' + k * (2 * Real.pi) - φ = y + k * (2 * Real.pi) by dsimp [θ']; ring,
    Real.cos_add_int_mul_two_pi]
  let g : ℝ → ℝ := fun s ↦ (supportEnvelopeCurve H s * Complex.exp (-((θ' : ℂ) * I))).re
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g ((H s + deriv (deriv H) s) * Real.sin (θ' - s)) s := fun s ↦ by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_supportEnvelopeCurve hH s).mul_const (Complex.exp (-((θ' : ℂ) * I)))) :
        HasDerivAt g _ s).congr_deriv ?_
    change (I * ((H s + deriv (deriv H) s : ℝ) : ℂ) * Complex.exp ((s : ℂ) * I) *
      Complex.exp (-((θ' : ℂ) * I))).re = _
    rw [mul_assoc (I * _), ← Complex.exp_add,
      show (s : ℂ) * I + -((θ' : ℂ) * I) = ((s - θ' : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show s - θ' = -(θ' - s) by ring, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg, Complex.neg_re,
      Complex.neg_im]; ring
  have hint_d : ∀ a b : ℝ,
      IntervalIntegrable (fun s ↦ (H s + deriv (deriv H) s) * Real.sin (θ' - s)) volume a b :=
    fun a b ↦ ((cont_per_curv hH).1.mul
      (Real.continuous_sin.comp (continuous_const.sub continuous_id))).intervalIntegrable a b
  have hftc : H θ' - g φ = ∫ s in φ..θ', (H s + deriv (deriv H) s) * Real.sin (θ' - s) := by
    rw [← re_curve_mul_exp_neg H θ']
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) (hint_d φ θ')).symm
  have hsin_int : ∫ s in φ..θ', M * Real.sin (θ' - s) = M * (1 - Real.cos y) := by
    have hd_s : ∀ s : ℝ, HasDerivAt (fun t ↦ M * Real.cos (θ' - t)) (M * Real.sin (θ' - s)) s :=
      fun s ↦ (((hasDerivAt_const s θ').sub (hasDerivAt_id s)).cos.const_mul M).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_s s)
      (((Real.continuous_sin.comp (continuous_const.sub continuous_id)).const_mul
        M).intervalIntegrable φ θ'), sub_self, Real.cos_zero,
      show θ' - φ = y by dsimp [θ']; ring]; ring
  change H θ' - g φ ≤ M * (1 - Real.cos y); rw [hftc, ← hsin_int]
  rcases le_total φ θ' with hle | hge
  · refine intervalIntegral.integral_mono_on hle (hint_d φ θ')
      (((Real.continuous_sin.comp (continuous_const.sub continuous_id)).const_mul
        M).intervalIntegrable _ _) fun s hs ↦ mul_le_mul_of_nonneg_right (hM s)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2])
          (by dsimp [θ'] at hs ⊢; linarith [hs.1, hy.2]))
  · rw [intervalIntegral.integral_symm θ' φ,
      intervalIntegral.integral_symm θ' φ (f := fun s ↦ M * Real.sin (θ' - s)), neg_le_neg_iff]
    refine intervalIntegral.integral_mono_on hge
      (((Real.continuous_sin.comp (continuous_const.sub continuous_id)).const_mul
        M).intervalIntegrable _ _) (hint_d θ' φ) fun s hs ↦ ?_
    have hsin_nn : 0 ≤ Real.sin (s - θ') := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1])
      (by dsimp [θ'] at hs ⊢; linarith [hs.2, hy.1])
    have hsin_np : Real.sin (θ' - s) ≤ 0 := by
      rw [show θ' - s = -(s - θ') by ring, Real.sin_neg]; linarith
    nlinarith [hM s]

/-- Uniform upper bound on the boundary double-layer kernel $\mathrm{dlDensity}_H(\theta,
\gamma_H(\varphi))$ for a fixed smooth convex support envelope $H$. -/
theorem exists_dlDensity_boundary_le {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ θ φ : ℝ, dlDensity H θ (supportEnvelopeCurve H φ) ≤ C := by
  have hcurv := (isSupportEnvelope_iff.mp hH).2.2.2.2.2
  obtain ⟨_, θ_max, hmm⟩ := periodic_exists_min_max (cont_per_curv hH).1 (cont_per_curv hH).2
  let M : ℝ := max (H θ_max + deriv (deriv H) θ_max) δ
  have hM_pos : 0 < M := lt_of_lt_of_le hδ (le_max_right _ _)
  have hM : ∀ s : ℝ, H s + deriv (deriv H) s ≤ M := fun s ↦ (hmm s).2.trans (le_max_left _ _)
  refine ⟨M ^ 2 / (2 * Real.pi * δ ^ 2), by positivity, fun θ φ ↦ ?_⟩
  by_cases hEq : supportEnvelopeCurve H θ = supportEnvelopeCurve H φ
  · rw [dlDensity_def, hEq, Complex.doubleLayerKernel_self, zero_mul]; positivity
  · have hch := chord_lower_bound hH hδ θ φ
    have hnum := sub_re_supportEnvelopeCurve_le hH hM θ φ
    have hcos_pos : 0 < 1 - Real.cos (θ - φ) := by
      by_contra hle; push Not at hle
      have hcos1 : Real.cos (θ - φ) = 1 := le_antisymm (Real.cos_le_one _) (by linarith)
      obtain ⟨y, hy, k, hy_eq⟩ := exists_mem_Icc_neg_pi_pi_add_int_mul (θ - φ)
      rw [hy_eq, Real.cos_add_int_mul_two_pi] at hcos1
      have hsin0 : Real.sin (|y| / 2) = 0 := by
        have := one_sub_cos_eq_two_sin_sq y; nlinarith [sq_nonneg (Real.sin (|y| / 2))]
      have hy0 : y = 0 := by
        by_contra hyn
        have hlt : |y| / 2 < Real.pi := by have := abs_le.mpr hy; linarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi (half_pos (abs_pos.mpr hyn)) hlt).ne' hsin0
      exact hEq (by rw [show θ = φ + k * (2 * Real.pi) by linarith,
        (periodic_supportEnvelopeCurve hH).int_mul k φ])
    rw [dlDensity_eq_formula]
    have hdiv : (H θ - (supportEnvelopeCurve H φ * Complex.exp (-((θ : ℂ) * I))).re) /
        ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ‖ ^ 2 ≤ M / (2 * δ ^ 2) :=
      (div_le_div₀ (by positivity) hnum (by positivity) hch).trans_eq
        (by field_simp [hcos_pos.ne', hδ.ne'])
    calc (1 / Real.pi) *
            ((H θ - (supportEnvelopeCurve H φ * Complex.exp (-((θ : ℂ) * I))).re) /
              ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ‖ ^ 2) *
            (H θ + deriv (deriv H) θ)
        ≤ (1 / Real.pi) * (M / (2 * δ ^ 2)) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by positivity)) (hM θ)
            (by linarith [hcurv θ]) (by positivity)
      _ = M ^ 2 / (2 * Real.pi * δ ^ 2) := by ring

/-- Interval integrability of the boundary double-layer kernel. -/
theorem intervalIntegrable_dlDensity_boundary {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ) (φ a b : ℝ) :
    IntervalIntegrable (fun θ ↦ dlDensity H θ (supportEnvelopeCurve H φ)) volume a b := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dlDensity_boundary_le hH hδ
  have hmem : supportEnvelopeCurve H φ ∈ closure (supportEnvelopeDomain H) :=
    frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH hr₀ hδ φ)
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := C))
    (measurable_dlDensity hH _).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (dlDensity_nonneg_of_mem_closure hH hr₀ hδ hmem θ),
    Real.norm_of_nonneg hC_pos.le]
  exact hC θ φ

private lemma tendsto_div_atTop_of_tendsto_zero {f g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L)) (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hg_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < g ε) :
    Tendsto (fun ε ↦ f ε / g ε) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let η : ℝ := L / (2 * max M 1)
  have hη_pos : 0 < η := div_pos hL (by positivity)
  filter_upwards [hg_pos, hg.eventually (Metric.ball_mem_nhds 0 hη_pos),
    hf.eventually (Ioi_mem_nhds (half_lt_self hL))] with ε hgp hge hfe
  have hg_lt : g ε < η := by
    have := Real.dist_eq (g ε) 0 ▸ Metric.mem_ball.mp hge
    rwa [sub_zero, abs_of_pos hgp] at this
  rw [le_div_iff₀ hgp]
  have hprod : max M 1 * η = L / 2 := by
    dsimp [η]; field_simp [(lt_of_lt_of_le zero_lt_one (le_max_right M 1)).ne']
  have : M * g ε ≤ max M 1 * η := by nlinarith [le_max_left M 1, le_max_right M 1]
  have hfe' : L / 2 < f ε := hfe
  linarith

/-- **Boundary mass identity**: $\int_0^{2\pi} \mathrm{dlDensity}_H(\theta, \gamma_H(\varphi))\,
d\theta = 1$ for every $\varphi \in \mathbb{R}$. -/
theorem integral_dlDensity_boundary_eq_one {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), dlDensity H θ (supportEnvelopeCurve H φ) = 1 := by
  let c : ℂ := -Complex.exp (-((φ : ℂ) * I))
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  let w : ℝ → ℂ := fun t ↦ c * (supportEnvelopeCurve H t - supportEnvelopeCurve H φ)
  have hw_pos : ∀ t ∈ Ioo φ (φ + 2 * Real.pi), 0 < (w t).re := fun t ht ↦ by
    have hre : (w t).re = H φ - (supportEnvelopeCurve H t * Complex.exp (-((φ : ℂ) * I))).re := by
      dsimp [w, c]; rw [neg_mul, mul_sub, neg_sub, mul_comm _ (supportEnvelopeCurve H φ),
        mul_comm _ (supportEnvelopeCurve H t), Complex.sub_re, re_curve_mul_exp_neg]
    rw [hre]
    have hcos_lt : Real.cos (φ - t) < 1 := by
      have h1 := one_sub_cos_eq_two_sin_sq (φ - t)
      have habs : |φ - t| / 2 = (t - φ) / 2 := by rw [abs_of_neg (by linarith [ht.1])]; ring
      rw [habs] at h1
      have hsp := Real.sin_pos_of_pos_of_lt_pi (x := (t - φ) / 2)
        (by linarith [ht.1]) (by linarith [ht.2])
      nlinarith [sq_pos_of_pos hsp]
    nlinarith [sub_re_supportEnvelopeCurve_ge hH t φ]
  let Φ : ℝ → ℝ := fun t ↦ Real.arctan ((w t).im / (w t).re)
  have hw_d : ∀ t, HasDerivAt w (c * deriv (supportEnvelopeCurve H) t) t := fun t ↦
    (((hasDerivAt_supportEnvelopeCurve hH t).congr_deriv
      (deriv_supportEnvelopeCurve hH t).symm).sub_const _).const_mul c
  have hw_φ : w φ = 0 := by simp [w]
  have hw_φ2 : w (φ + 2 * Real.pi) = 0 := by simp [w, periodic_supportEnvelopeCurve hH φ]
  have hw'_φ : c * deriv (supportEnvelopeCurve H) φ =
      -(((H φ + deriv (deriv H) φ : ℝ) : ℂ) * I) := by
    dsimp [c]; rw [deriv_supportEnvelopeCurve hH φ]
    calc -Complex.exp (-((φ : ℂ) * I)) *
            (I * ((H φ + deriv (deriv H) φ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I))
        = -(((H φ + deriv (deriv H) φ : ℝ) : ℂ) * I *
            (Complex.exp (-((φ : ℂ) * I)) * Complex.exp ((φ : ℂ) * I))) := by ring
      _ = -(((H φ + deriv (deriv H) φ : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hw'_φ2 : c * deriv (supportEnvelopeCurve H) (φ + 2 * Real.pi) =
      -(((H φ + deriv (deriv H) φ : ℝ) : ℂ) * I) := by
    have hd := ((contDiff_supportEnvelopeCurve hH).differentiable (by simp)
      (φ + 2 * Real.pi)).hasDerivAt.comp_add_const φ (2 * Real.pi)
    rw [funext (periodic_supportEnvelopeCurve hH)] at hd; rw [hd.deriv.symm, hw'_φ]
  have hcurv_pos : 0 < H φ + deriv (deriv H) φ := by
    linarith [(isSupportEnvelope_iff.mp hH).2.2.2.2.2 φ]
  have hneg_gt : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact neg_lt_zero.mpr hε)
  have hlim_right : Tendsto (fun ε : ℝ ↦ Φ (φ + ε)) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := by
    refine (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_
    have hre_sl : Tendsto (fun ε : ℝ ↦ (w (φ + ε)).re / ε) (𝓝[>] 0) (𝓝 0) := by
      simpa [hw_φ, hw'_φ, smul_eq_mul, inv_mul_eq_div] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ (hw_d φ)).tendsto_slope_zero_right
    have him_sl : Tendsto (fun ε : ℝ ↦ -((w (φ + ε)).im / ε)) (𝓝[>] 0)
        (𝓝 (H φ + deriv (deriv H) φ)) := by
      simpa [hw_φ, hw'_φ, smul_eq_mul, inv_mul_eq_div] using
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt φ (hw_d φ)).tendsto_slope_zero_right.neg
    have hdiv := tendsto_div_atTop_of_tendsto_zero hcurv_pos him_sl hre_sl (by
      filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with ε hε
      exact div_pos (hw_pos (φ + ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩) hε.1)
    refine (tendsto_neg_atTop_atBot.comp hdiv).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with ε hε
    have hp := hw_pos (φ + ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩
    dsimp only [Function.comp_apply]
    field_simp [hε.1.ne', hp.ne']
  have hlim_left : Tendsto (fun ε : ℝ ↦ Φ (φ + 2 * Real.pi - ε)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
    have hre_sl : Tendsto (fun ε : ℝ ↦ (w (φ + 2 * Real.pi - ε)).re / ε) (𝓝[>] 0) (𝓝 0) := by
      have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (φ + 2 * Real.pi)
        (hw_d (φ + 2 * Real.pi))).tendsto_slope_zero_left.comp hneg_gt
      have hd' : Tendsto (fun ε : ℝ ↦ (w (φ + 2 * Real.pi - ε)).re / ε) (𝓝[>] 0)
          (𝓝 (-((c * deriv (supportEnvelopeCurve H) (φ + 2 * Real.pi)).re))) := by
        refine hd.neg.congr fun ε ↦ ?_
        dsimp only [Function.comp_apply, smul_eq_mul]
        simp only [Complex.reCLM_apply, hw_φ2, Complex.zero_re, sub_eq_add_neg]; ring
      simpa [hw'_φ2] using hd'
    have him_sl : Tendsto (fun ε : ℝ ↦ (w (φ + 2 * Real.pi - ε)).im / ε) (𝓝[>] 0)
        (𝓝 (H φ + deriv (deriv H) φ)) := by
      have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (φ + 2 * Real.pi)
        (hw_d (φ + 2 * Real.pi))).tendsto_slope_zero_left.comp hneg_gt
      have hd' : Tendsto (fun ε : ℝ ↦ (w (φ + 2 * Real.pi - ε)).im / ε) (𝓝[>] 0)
          (𝓝 (-((c * deriv (supportEnvelopeCurve H) (φ + 2 * Real.pi)).im))) := by
        refine hd.neg.congr fun ε ↦ ?_
        dsimp only [Function.comp_apply, smul_eq_mul]
        simp only [Complex.imCLM_apply, hw_φ2, Complex.zero_im, sub_eq_add_neg]; ring
      simpa [hw'_φ2] using hd'
    have hdiv := tendsto_div_atTop_of_tendsto_zero hcurv_pos him_sl hre_sl (by
      filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with ε hε
      exact div_pos (hw_pos (φ + 2 * Real.pi - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩) hε.1)
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with ε hε
    have hp := hw_pos (φ + 2 * Real.pi - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
    field_simp [hε.1.ne', hp.ne']
  have hint_full :=
    (intervalIntegrable_dlDensity_boundary hH hr₀ hδ φ φ (φ + 2 * Real.pi)).const_mul Real.pi
  have hcont : ContinuousOn
      (fun x ↦ ∫ t in φ..x, Real.pi * dlDensity H t (supportEnvelopeCurve H φ))
      (uIcc φ (φ + 2 * Real.pi)) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le (by linarith [Real.two_pi_pos])]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.two_pi_pos])).mp
            hint_full)
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ t in (φ + ε)..(φ + 2 * Real.pi - ε),
      Real.pi * dlDensity H t (supportEnvelopeCurve H φ)) (𝓝[>] 0)
      (𝓝 (∫ t in φ..(φ + 2 * Real.pi), Real.pi * dlDensity H t (supportEnvelopeCurve H φ))) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hsub_t : Tendsto (fun ε : ℝ ↦ φ + 2 * Real.pi - ε) (𝓝[>] 0) (𝓝 (φ + 2 * Real.pi)) := by
      simpa using (tendsto_const_nhds (x := φ + 2 * Real.pi)).sub h0
    have hadd_t : Tendsto (fun ε : ℝ ↦ φ + ε) (𝓝[>] 0) (𝓝 φ) := by
      simpa using (tendsto_const_nhds (x := φ)).add h0
    have h1 : Tendsto (fun ε : ℝ ↦ ∫ t in φ..(φ + 2 * Real.pi - ε),
        Real.pi * dlDensity H t (supportEnvelopeCurve H φ)) (𝓝[>] 0)
        (𝓝 (∫ t in φ..(φ + 2 * Real.pi), Real.pi * dlDensity H t (supportEnvelopeCurve H φ))) :=
      (hcont (φ + 2 * Real.pi) right_mem_uIcc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_t
          (by filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with ε hε
              rw [uIcc_of_le (by linarith [Real.two_pi_pos])]
              exact ⟨by linarith [hε.2], by linarith [hε.1]⟩))
    have h2 : Tendsto (fun ε : ℝ ↦ ∫ t in φ..(φ + ε),
        Real.pi * dlDensity H t (supportEnvelopeCurve H φ)) (𝓝[>] 0) (𝓝 0) := by
      have h2' := (hcont φ left_mem_uIcc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hadd_t
          (by filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with ε hε
              rw [uIcc_of_le (by linarith [Real.two_pi_pos])]
              exact ⟨by linarith [hε.1], by linarith [hε.2]⟩))
      simpa only [Function.comp_def, intervalIntegral.integral_same] using h2'
    have hsub12 : Tendsto (fun ε : ℝ ↦ (∫ t in φ..(φ + 2 * Real.pi - ε),
        Real.pi * dlDensity H t (supportEnvelopeCurve H φ)) -
        ∫ t in φ..(φ + ε), Real.pi * dlDensity H t (supportEnvelopeCurve H φ)) (𝓝[>] 0)
        (𝓝 (∫ t in φ..(φ + 2 * Real.pi), Real.pi * dlDensity H t (supportEnvelopeCurve H φ))) := by
      simpa using h1.sub h2
    refine hsub12.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have ha := (intervalIntegrable_dlDensity_boundary hH hr₀ hδ φ φ (φ + ε)).const_mul Real.pi
    have hb := (intervalIntegrable_dlDensity_boundary hH hr₀ hδ φ (φ + ε)
      (φ + 2 * Real.pi - ε)).const_mul Real.pi
    linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
  have hlim_ftc : Tendsto (fun ε : ℝ ↦ ∫ t in (φ + ε)..(φ + 2 * Real.pi - ε),
      Real.pi * dlDensity H t (supportEnvelopeCurve H φ)) (𝓝[>] 0) (𝓝 Real.pi) := by
    have hlr : Tendsto (fun ε : ℝ ↦ Φ (φ + 2 * Real.pi - ε) - Φ (φ + ε)) (𝓝[>] 0)
        (𝓝 Real.pi) := by simpa [sub_neg_eq_add, add_halves] using hlim_left.sub hlim_right
    refine hlr.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
      hasDerivAt_arctan_div_mul_sub hH hc_ne (hw_pos t (by
        rw [uIcc_of_le (by linarith [hε.2])] at ht
        exact ⟨by linarith [hε.1, ht.1], by linarith [hε.1, ht.2]⟩)))
      ((intervalIntegrable_dlDensity_boundary hH hr₀ hδ φ _ _).const_mul Real.pi)).symm
  have hpi_eq := tendsto_nhds_unique hlim_int hlim_ftc
  rw [intervalIntegral.integral_const_mul,
    (periodic_dlDensity hH (supportEnvelopeCurve H φ)).intervalIntegral_add_eq φ 0,
    zero_add] at hpi_eq
  exact mul_left_cancel₀ Real.pi_ne_zero (hpi_eq.trans (mul_one Real.pi).symm)

/-! ### 3. Boundary Double-Layer Operator and Harmonic Potential -/

/-- Boundary double-layer integral operator
$(T_H f)(\varphi) = \int_0^{2\pi} \mathrm{dlDensity}_H(\theta, \gamma_H(\varphi))\,f(\theta)\,
d\theta$. -/
noncomputable def dlOperator (H : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), dlDensity H θ (supportEnvelopeCurve H φ) * f θ

/-- Definitional formula for `dlOperator`. -/
theorem dlOperator_def (H : ℝ → ℝ) (f : ℝ → ℝ) (φ : ℝ) :
    dlOperator H f φ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), dlDensity H θ (supportEnvelopeCurve H φ) * f θ := by rfl

/-- Periodicity of `dlOperator H f`. -/
theorem periodic_dlOperator {r₀ R₀ δ : ℝ} {H : ℝ → ℝ} (hH : IsSupportEnvelope r₀ R₀ δ H)
    (f : ℝ → ℝ) : Function.Periodic (dlOperator H f) (2 * Real.pi) := fun φ ↦ by
  simp only [dlOperator_def, periodic_supportEnvelopeCurve hH φ]

/-- Interval integrability of the `dlOperator` integrand for continuous $f$. -/
theorem intervalIntegrable_dlDensity_mul {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Continuous f) (φ a b : ℝ) :
    IntervalIntegrable (fun θ ↦ dlDensity H θ (supportEnvelopeCurve H φ) * f θ) volume a b :=
  (intervalIntegrable_dlDensity_boundary hH hr₀ hδ φ a b).mul_continuousOn hf.continuousOn

/-- Action of `dlOperator H` on constant functions: $T_H(c) = c$. -/
theorem dlOperator_const {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ) (c φ : ℝ) :
    dlOperator H (fun _ ↦ c) φ = c := by
  rw [dlOperator_def, intervalIntegral.integral_mul_const,
    integral_dlDensity_boundary_eq_one hH hr₀ hδ φ, one_mul]

/-- Additivity of `dlOperator H` on continuous functions. -/
theorem dlOperator_add {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (φ : ℝ) :
    dlOperator H (fun θ ↦ f θ + g θ) φ = dlOperator H f φ + dlOperator H g φ := by
  simp only [dlOperator_def, mul_add]
  exact intervalIntegral.integral_add
    (intervalIntegrable_dlDensity_mul hH hr₀ hδ hf φ 0 (2 * Real.pi))
    (intervalIntegrable_dlDensity_mul hH hr₀ hδ hg φ 0 (2 * Real.pi))

/-- Subtractivity of `dlOperator H` on continuous functions. -/
theorem dlOperator_sub {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (φ : ℝ) :
    dlOperator H (fun θ ↦ f θ - g θ) φ = dlOperator H f φ - dlOperator H g φ := by
  simp only [dlOperator_def, mul_sub]
  exact intervalIntegral.integral_sub
    (intervalIntegrable_dlDensity_mul hH hr₀ hδ hf φ 0 (2 * Real.pi))
    (intervalIntegrable_dlDensity_mul hH hr₀ hδ hg φ 0 (2 * Real.pi))

/-- Scalar homogeneity of `dlOperator H`. -/
theorem dlOperator_const_mul (H : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (φ : ℝ) :
    dlOperator H (fun θ ↦ c * f θ) φ = c * dlOperator H f φ := by
  rw [dlOperator_def, dlOperator_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-- Monotonicity of `dlOperator H` on continuous functions. -/
theorem dlOperator_mono {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ θ, f θ ≤ g θ) (φ : ℝ) :
    dlOperator H f φ ≤ dlOperator H g φ :=
  intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (intervalIntegrable_dlDensity_mul hH hr₀ hδ hf φ 0 (2 * Real.pi))
    (intervalIntegrable_dlDensity_mul hH hr₀ hδ hg φ 0 (2 * Real.pi)) fun θ _ ↦
      mul_le_mul_of_nonneg_left (hfg θ)
        (dlDensity_nonneg_of_mem_closure hH hr₀ hδ
          (frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH hr₀ hδ φ)) θ)

/-- Uniform $L^\infty$ contractivity of `dlOperator H`. -/
theorem abs_dlOperator_le {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ θ, |f θ| ≤ M) (φ : ℝ) :
    |dlOperator H f φ| ≤ M :=
  abs_le.mpr
    ⟨by simpa [dlOperator_const hH hr₀ hδ (-M) φ] using
        dlOperator_mono hH hr₀ hδ continuous_const hf (fun θ ↦ (abs_le.mp (hM θ)).1) φ,
     by simpa [dlOperator_const hH hr₀ hδ M φ] using
        dlOperator_mono hH hr₀ hδ hf continuous_const (fun θ ↦ (abs_le.mp (hM θ)).2) φ⟩

/-- One-step difference bound $|f(\varphi) - (T_H f)(\varphi)| \le D$ from oscillation $\le D$. -/
theorem abs_sub_dlOperator_le {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Continuous f) {D : ℝ} (hD : ∀ θ₁ θ₂, |f θ₁ - f θ₂| ≤ D) (φ : ℝ) :
    |f φ - dlOperator H f φ| ≤ D := by
  have h1 : f φ - dlOperator H f φ = dlOperator H (fun θ ↦ f φ - f θ) φ := by
    rw [dlOperator_sub hH hr₀ hδ continuous_const hf φ, dlOperator_const hH hr₀ hδ (f φ) φ]
  rw [h1]; exact abs_dlOperator_le hH hr₀ hδ (continuous_const.sub hf) (fun θ ↦ hD φ θ) φ

/-- Continuity of `dlOperator H f` for continuous $f$. -/
theorem continuous_dlOperator {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : Continuous f) : Continuous (dlOperator H f) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dlDensity_boundary_le hH hδ
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 (2 * Real.pi)) hf.continuousOn
  have hγ_cont := (contDiff_supportEnvelopeCurve hH).continuous
  rw [continuous_iff_continuousAt]; intro φ₀
  have heq : dlOperator H f = fun φ ↦
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), dlDensity H θ (supportEnvelopeCurve H φ) * f θ :=
    funext fun φ ↦ by rw [dlOperator_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [heq]
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ C * Mf)
    (Eventually.of_forall fun φ ↦
      ((measurable_dlDensity hH _).mul hf.measurable).aestronglyMeasurable)
    (Eventually.of_forall fun φ ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [norm_mul, Real.norm_of_nonneg (dlDensity_nonneg_of_mem_closure hH hr₀ hδ
        (frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH hr₀ hδ φ)) θ)]
      exact mul_le_mul (hC θ φ) (hMf θ ⟨hθ.1.le, hθ.2⟩) (norm_nonneg _) hC_pos.le)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_
  let S : Set ℝ := {θ : ℝ | supportEnvelopeCurve H θ = supportEnvelopeCurve H φ₀}
  have hS_cnt : (S ∩ Ioc 0 (2 * Real.pi)).Countable := by
    have hsub1 : ({θ ∈ Ico 0 (2 * Real.pi) |
        supportEnvelopeCurve H θ = supportEnvelopeCurve H φ₀}).Subsingleton :=
      fun a ha b hb ↦ injOn_supportEnvelopeCurve_Ico hH hδ ha.1 hb.1 (ha.2.trans hb.2.symm)
    refine (hsub1.countable.union (Set.countable_singleton (2 * Real.pi))).mono fun θ ⟨hS, hI⟩ ↦ ?_
    by_cases h2 : θ = 2 * Real.pi
    · exact Or.inr h2
    · exact Or.inl ⟨⟨hI.1.le, lt_of_le_of_ne hI.2 h2⟩, hS⟩
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))), θ ∉ S := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    have heqS : {a : ℝ | ¬a ∉ S} = S := Set.ext fun _ ↦ not_not
    rw [heqS]; exact hS_cnt.measure_zero volume
  filter_upwards [hae] with θ hθ
  have heq_f : (fun φ ↦ dlDensity H θ (supportEnvelopeCurve H φ) * f θ) =
      fun φ ↦ ((1 / Real.pi) * ((H θ - (supportEnvelopeCurve H φ *
        Complex.exp (-((θ : ℂ) * I))).re) / ‖supportEnvelopeCurve H θ -
          supportEnvelopeCurve H φ‖ ^ 2) * (H θ + deriv (deriv H) θ)) * f θ :=
    funext fun φ ↦ by rw [dlDensity_eq_formula]
  rw [heq_f]
  have hden_ne : ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ₀‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hθ))).ne'
  exact ((continuousAt_const.mul ((continuousAt_const.sub
    (Complex.continuous_re.continuousAt.comp (hγ_cont.continuousAt.mul continuousAt_const))).div
      ((continuousAt_const.sub hγ_cont.continuousAt).norm.pow 2) hden_ne)).mul
        continuousAt_const).mul continuousAt_const

/-- Double-layer potential continuously extended to $\overline{\Omega_H}$:
for $z \in \Omega_H$, $w(z) = \int_0^{2\pi} \mu(\theta)\,\mathrm{dlDensity}_H(\theta, z)\,d\theta$;
on $\partial\Omega_H$, $w(\gamma_H(\varphi)) = \mu(\varphi) + (T_H \mu)(\varphi)$. -/
noncomputable def dlPotential (H : ℝ → ℝ) (μ : ℝ → ℝ) (z : ℂ) : ℝ :=
  let _ := Classical.propDecidable (z ∈ supportEnvelopeDomain H)
  if z ∈ supportEnvelopeDomain H then
    ∫ θ in (0 : ℝ)..(2 * Real.pi), μ θ * dlDensity H θ z
  else
    let φ := Classical.epsilon fun t : ℝ ↦ supportEnvelopeCurve H t = z
    μ φ + dlOperator H μ φ

/-- Interior evaluation formula for `dlPotential`. -/
theorem dlPotential_of_mem {H : ℝ → ℝ} {μ : ℝ → ℝ} {z : ℂ} (hz : z ∈ supportEnvelopeDomain H) :
    dlPotential H μ z = ∫ θ in (0 : ℝ)..(2 * Real.pi), μ θ * dlDensity H θ z := by
  simp [dlPotential, hz]

private lemma periodic_eq_of_supportEnvelopeCurve_eq {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : Function.Periodic g (2 * Real.pi)) {t₁ t₂ : ℝ}
    (heq : supportEnvelopeCurve H t₁ = supportEnvelopeCurve H t₂) : g t₁ = g t₂ := by
  obtain ⟨y₁, hy₁, k₁, rfl⟩ := exists_mem_Ico_two_pi_add_int_mul t₁
  obtain ⟨y₂, hy₂, k₂, rfl⟩ := exists_mem_Ico_two_pi_add_int_mul t₂
  rw [(periodic_supportEnvelopeCurve hH).int_mul k₁ y₁,
    (periodic_supportEnvelopeCurve hH).int_mul k₂ y₂] at heq
  rw [hg.int_mul k₁ y₁, hg.int_mul k₂ y₂, injOn_supportEnvelopeCurve_Ico hH hδ hy₁ hy₂ heq]

/-- Boundary evaluation formula for `dlPotential` on $\partial\Omega_H$. -/
theorem dlPotential_boundary {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {μ : ℝ → ℝ} (hμ_per : Function.Periodic μ (2 * Real.pi)) (φ : ℝ) :
    dlPotential H μ (supportEnvelopeCurve H φ) = μ φ + dlOperator H μ φ := by
  have hnot : supportEnvelopeCurve H φ ∉ supportEnvelopeDomain H := by
    have hfr := supportEnvelopeCurve_mem_frontier hH hr₀ hδ φ
    rw [(isOpen_supportEnvelopeDomain hH).frontier_eq] at hfr; exact hfr.2
  unfold dlPotential; rw [ite_eq_right fun h ↦ absurd h hnot]; dsimp only
  have hspec := Classical.epsilon_spec
    (p := fun t : ℝ ↦ supportEnvelopeCurve H t = supportEnvelopeCurve H φ) ⟨φ, rfl⟩
  rw [periodic_eq_of_supportEnvelopeCurve_eq hH hδ hμ_per hspec,
    periodic_eq_of_supportEnvelopeCurve_eq hH hδ (periodic_dlOperator hH μ) hspec]

private lemma continuousAt_far_dl_integral {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {μ : ℝ → ℝ} (hμ_cont : Continuous μ) {φ₀ a b c_far : ℝ} (hab : a ≤ b) (hc : 0 < c_far)
    (hfar : ∀ θ ∈ Ioc a b, c_far ≤ ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ₀‖) :
    ContinuousAt (fun z : ℂ ↦ ∫ θ in a..b,
      (μ θ - μ φ₀) * (dlDensity H θ z - dlDensity H θ (supportEnvelopeCurve H φ₀)))
      (supportEnvelopeCurve H φ₀) := by
  obtain ⟨_, θ_max, hmm⟩ := periodic_exists_min_max (cont_per_curv hH).1 (cont_per_curv hH).2
  have hM_nn : 0 ≤ max (H θ_max + deriv (deriv H) θ_max) 1 := by positivity
  obtain ⟨Cbd, hCbd_pos, hCbd⟩ := exists_dlDensity_boundary_le hH hδ
  obtain ⟨Mμ, hMμ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (hμ_cont.sub (continuous_const (y := μ φ₀))).continuousOn
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (half_pos hr₀)
    (((isSupportEnvelope_iff.mp hH).2.2.1 0).trans ((isSupportEnvelope_iff.mp hH).2.2.2.1 0))
  let Bz : ℝ := (1 / Real.pi) * ((R₀ + (2 * R₀ + c_far / 2)) / (c_far / 2) ^ 2) *
    max (H θ_max + deriv (deriv H) θ_max) 1 + Cbd
  have heq : (fun z : ℂ ↦ ∫ θ in a..b,
      (μ θ - μ φ₀) * (dlDensity H θ z - dlDensity H θ (supportEnvelopeCurve H φ₀))) =
      fun z : ℂ ↦ ∫ θ in Ioc a b,
        (μ θ - μ φ₀) * (dlDensity H θ z - dlDensity H θ (supportEnvelopeCurve H φ₀)) :=
    funext fun z ↦ intervalIntegral.integral_of_le hab
  rw [heq]
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ Mμ * Bz) ?_ ?_
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_
  · exact Eventually.of_forall fun z ↦
      ((hμ_cont.sub continuous_const).measurable.mul
        ((measurable_dlDensity hH z).sub (measurable_dlDensity hH _))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds (supportEnvelopeCurve H φ₀) (half_pos hc)] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hzd : ‖z - supportEnvelopeCurve H φ₀‖ < c_far / 2 := by
      simpa [mem_ball, dist_eq_norm] using hz
    have hza : c_far / 2 ≤ ‖supportEnvelopeCurve H θ - z‖ := by
      have htri := norm_sub_le (supportEnvelopeCurve H θ - z) (supportEnvelopeCurve H φ₀ - z)
      rw [sub_sub_sub_cancel_right, norm_sub_rev (supportEnvelopeCurve H φ₀) z] at htri
      linarith [hfar θ hθ]
    have hz_norm : ‖z‖ ≤ 2 * R₀ + c_far / 2 := by
      have := norm_add_le (z - supportEnvelopeCurve H φ₀) (supportEnvelopeCurve H φ₀)
      rw [sub_add_cancel] at this
      linarith [(norm_supportEnvelopeCurve_bounds hH hr₀ φ₀).2]
    have hdz_abs : |dlDensity H θ z| ≤
        (1 / Real.pi) * ((R₀ + (2 * R₀ + c_far / 2)) / (c_far / 2) ^ 2) *
          max (H θ_max + deriv (deriv H) θ_max) 1 := by
      rw [dlDensity_eq_formula, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos),
        abs_div, abs_of_nonneg (sq_nonneg ‖supportEnvelopeCurve H θ - z‖),
        abs_of_nonneg (by linarith [(isSupportEnvelope_iff.mp hH).2.2.2.2.2 θ] :
          0 ≤ H θ + deriv (deriv H) θ)]
      have hnum : |H θ - (z * Complex.exp (-((θ : ℂ) * I))).re| ≤ R₀ + (2 * R₀ + c_far / 2) := by
        have h1 : |H θ| ≤ R₀ := abs_le.mpr ⟨by linarith [(isSupportEnvelope_iff.mp hH).2.2.1 θ],
          (isSupportEnvelope_iff.mp hH).2.2.2.1 θ⟩
        have h2 : |(z * Complex.exp (-((θ : ℂ) * I))).re| ≤ 2 * R₀ + c_far / 2 :=
          (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz_norm)
        linarith [abs_sub (H θ) (z * Complex.exp (-((θ : ℂ) * I))).re]
      have hdiv : |H θ - (z * Complex.exp (-((θ : ℂ) * I))).re| /
          ‖supportEnvelopeCurve H θ - z‖ ^ 2 ≤ (R₀ + (2 * R₀ + c_far / 2)) / (c_far / 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos (half_pos hc))
          (pow_le_pow_left₀ (half_pos hc).le hza 2)
      have hcurv_nn : 0 ≤ H θ + deriv (deriv H) θ := by
        linarith [(isSupportEnvelope_iff.mp hH).2.2.2.2.2 θ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by positivity))
        ((hmm θ).2.trans (le_max_left _ _)) hcurv_nn (by positivity)
    have hdb_abs : |dlDensity H θ (supportEnvelopeCurve H φ₀)| ≤ Cbd := by
      rw [abs_of_nonneg (dlDensity_nonneg_of_mem_closure hH hr₀ hδ
        (frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH hr₀ hδ φ₀)) θ)]
      exact hCbd θ φ₀
    rw [norm_mul, Real.norm_eq_abs]
    have hMμ_nn : 0 ≤ Mμ := (norm_nonneg _).trans (hMμ θ ⟨hθ.1.le, hθ.2⟩)
    exact mul_le_mul (Real.norm_eq_abs _ ▸ hMμ θ ⟨hθ.1.le, hθ.2⟩)
      ((abs_sub _ _).trans (add_le_add hdz_abs hdb_abs)) (abs_nonneg _) hMμ_nn
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hden_ne : ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ₀‖ ^ 2 ≠ 0 :=
      (sq_pos_of_pos (lt_of_lt_of_le hc (hfar θ hθ))).ne'
    have heq_f : (fun z : ℂ ↦ (μ θ - μ φ₀) *
        (dlDensity H θ z - dlDensity H θ (supportEnvelopeCurve H φ₀))) =
        fun z ↦ (μ θ - μ φ₀) * (((1 / Real.pi) * ((H θ - (z * Complex.exp (-((θ : ℂ) * I))).re) /
          ‖supportEnvelopeCurve H θ - z‖ ^ 2) * (H θ + deriv (deriv H) θ)) -
          dlDensity H θ (supportEnvelopeCurve H φ₀)) :=
      funext fun z ↦ by rw [dlDensity_eq_formula]
    rw [heq_f]
    exact continuousAt_const.mul (((continuousAt_const.mul ((continuousAt_const.sub
      (Complex.continuous_re.continuousAt.comp (continuousAt_id.mul continuousAt_const))).div
        ((continuousAt_const.sub continuousAt_id).norm.pow 2) hden_ne)).mul
          continuousAt_const).sub continuousAt_const)

/-- **Harmonicity and boundary continuity of the double-layer potential**: for any continuous
$2\pi$-periodic density $\mu$, `dlPotential H μ` belongs to $H(\overline{\Omega_H})$. -/
theorem memHarmonicSpaceOn_dlPotential {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {μ : ℝ → ℝ} (hμ_cont : Continuous μ) (hμ_per : Function.Periodic μ (2 * Real.pi)) :
    MemHarmonicSpaceOn (closure (supportEnvelopeDomain H)) (dlPotential H μ) := by
  have hγ_c2 := contDiff_supportEnvelopeCurve hH
  have hharm : HarmonicOnNhd (dlPotential H μ) (supportEnvelopeDomain H) := by
    let f : ℂ → ℂ := fun ζ ↦ (μ (Classical.epsilon fun t : ℝ ↦ supportEnvelopeCurve H t = ζ) : ℂ)
    have hf_γ : ∀ θ : ℝ, f (supportEnvelopeCurve H θ) = (μ θ : ℂ) := fun θ ↦ by
      dsimp [f]; congr 1
      exact periodic_eq_of_supportEnvelopeCurve_eq hH hδ hμ_per
        (Classical.epsilon_spec (p := fun t : ℝ ↦ supportEnvelopeCurve H t =
          supportEnvelopeCurve H θ) ⟨θ, rfl⟩)
    let F : ℂ → ℂ := fun z ↦
      ((Real.pi : ℂ) * I)⁻¹ * TauCeti.Contour.dixonH2 f (supportEnvelopeCurve H) 0 (2 * Real.pi) z
    have hF_diff : DifferentiableOn ℂ F (supportEnvelopeDomain H) := fun z hz ↦ by
      have hne : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), supportEnvelopeCurve H θ ≠ z := fun θ _ hEq ↦ by
        have hfr := supportEnvelopeCurve_mem_frontier hH hr₀ hδ θ
        rw [(isOpen_supportEnvelopeDomain hH).frontier_eq, hEq] at hfr; exact hfr.2 hz
      have hderiv : HasDerivAt (TauCeti.Contour.dixonH2 f (supportEnvelopeCurve H) 0 (2 * Real.pi))
          _ z :=
        TauCeti.Contour.hasDerivAt_dixonH2 hγ_c2.continuous.continuousOn hne
      exact (hderiv.const_mul ((Real.pi : ℂ) * I)⁻¹).differentiableAt.differentiableWithinAt
    have hF_an := (analyticOnNhd_iff_differentiableOn (isOpen_supportEnvelopeDomain hH)).mpr hF_diff
    have hF_re : EqOn (dlPotential H μ) (fun z ↦ (F z).re) (supportEnvelopeDomain H) :=
      fun z hz ↦ by
      rw [dlPotential_of_mem hz]; dsimp only [F]; rw [TauCeti.Contour.dixonH2_def]
      have hne : ∀ θ : ℝ, supportEnvelopeCurve H θ ≠ z := fun θ hEq ↦ by
        have hfr := supportEnvelopeCurve_mem_frontier hH hr₀ hδ θ
        rw [(isOpen_supportEnvelopeDomain hH).frontier_eq, hEq] at hfr; exact hfr.2 hz
      have hcont : Continuous fun θ : ℝ ↦ ((Real.pi : ℂ) * I)⁻¹ *
          ((μ θ : ℂ) / (supportEnvelopeCurve H θ - z) * deriv (supportEnvelopeCurve H) θ) :=
        continuous_const.mul (((Complex.continuous_ofReal.comp hμ_cont).div
          (hγ_c2.continuous.sub continuous_const) fun θ ↦ sub_ne_zero.mpr (hne θ)).mul
          (hγ_c2.continuous_deriv one_le_two))
      have h1 : ((Real.pi : ℂ) * I)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            f (supportEnvelopeCurve H θ) / (supportEnvelopeCurve H θ - z) *
              deriv (supportEnvelopeCurve H) θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.pi : ℂ) * I)⁻¹ *
            ((μ θ : ℂ) / (supportEnvelopeCurve H θ - z) * deriv (supportEnvelopeCurve H) θ) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hf_γ θ]
      rw [h1, show (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.pi : ℂ) * I)⁻¹ *
          ((μ θ : ℂ) / (supportEnvelopeCurve H θ - z) * deriv (supportEnvelopeCurve H) θ)).re =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (((Real.pi : ℂ) * I)⁻¹ *
            ((μ θ : ℂ) / (supportEnvelopeCurve H θ - z) *
              deriv (supportEnvelopeCurve H) θ)).re from by
        simpa using (Complex.reCLM.intervalIntegral_comp_comm
          (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))).symm]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [dlDensity_eq_re_cauchy hH θ z, show ((Real.pi : ℂ) * I)⁻¹ *
          ((μ θ : ℂ) / (supportEnvelopeCurve H θ - z) * deriv (supportEnvelopeCurve H) θ) =
          (μ θ : ℂ) * (((Real.pi : ℂ) * I)⁻¹ *
            (deriv (supportEnvelopeCurve H) θ / (supportEnvelopeCurve H θ - z))) by ring,
        Complex.re_ofReal_mul]
    intro z hz
    exact (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.eventuallyEq_of_mem ((isOpen_supportEnvelopeDomain hH).mem_nhds hz)
        fun w hw ↦ (hF_re hw).symm)).mp (hF_an z hz).harmonicAt_re
  rw [memHarmonicSpaceOn_iff, interior_closure_supportEnvelopeDomain hH hr₀]
  refine ⟨fun z₀ hz₀ ↦ ?_, hharm⟩
  by_cases hz₀_in : z₀ ∈ supportEnvelopeDomain H
  · exact (hharm z₀ hz₀_in).1.continuousAt.continuousWithinAt
  · have hz₀_fr : z₀ ∈ frontier (supportEnvelopeDomain H) := by
      rw [(isOpen_supportEnvelopeDomain hH).frontier_eq]; exact ⟨hz₀, hz₀_in⟩
    rw [frontier_supportEnvelopeDomain_eq_image hH hr₀ hδ] at hz₀_fr
    obtain ⟨φ₀, -, rfl⟩ := hz₀_fr
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hbd_cont : Continuous fun φ ↦ μ φ + dlOperator H μ φ :=
      hμ_cont.add (continuous_dlOperator hH hr₀ hδ hμ_cont)
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp (hbd_cont.continuousAt (x := φ₀)) ε hε
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp (hμ_cont.continuousAt (x := φ₀))
      (ε / 6) (by positivity)
    let η : ℝ := min (Real.pi / 2) (η₂ / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (half_pos hη₂_pos)
    have hη_lt_pi : η < Real.pi :=
      (min_le_left (Real.pi / 2) (η₂ / 2)).trans_lt (by linarith [Real.pi_pos])
    let c_far : ℝ := 2 * δ * Real.sin (η / 2)
    have hc_far_pos : 0 < c_far := mul_pos (by positivity)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    have hfar_lb : ∀ θ ∈ Icc (φ₀ - Real.pi) (φ₀ + Real.pi), η ≤ |θ - φ₀| →
        c_far ≤ ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ₀‖ := fun θ hθ hηθ ↦ by
      have hch := chord_lower_bound hH hδ θ φ₀
      rw [one_sub_cos_eq_two_sin_sq] at hch
      have habs_le : |θ - φ₀| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hsin_le : Real.sin (η / 2) ≤ Real.sin (|θ - φ₀| / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsin_nn : 0 ≤ Real.sin (η / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos])
      have hsq : c_far ^ 2 ≤ ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ₀‖ ^ 2 := by
        calc c_far ^ 2 = 2 * δ ^ 2 * (2 * Real.sin (η / 2) ^ 2) := by dsimp [c_far]; ring
          _ ≤ 2 * δ ^ 2 * (2 * Real.sin (|θ - φ₀| / 2) ^ 2) := by gcongr
          _ ≤ ‖supportEnvelopeCurve H θ - supportEnvelopeCurve H φ₀‖ ^ 2 := hch
      nlinarith [norm_nonneg (supportEnvelopeCurve H θ - supportEnvelopeCurve H φ₀), hc_far_pos]
    have hcont_left := continuousAt_far_dl_integral hH hr₀ hδ hμ_cont (a := φ₀ - Real.pi)
      (b := φ₀ - η) (by linarith) hc_far_pos fun θ hθ ↦
        hfar_lb θ ⟨hθ.1.le, by linarith [hθ.2, hη_pos]⟩
          (by rw [abs_of_neg (by linarith [hθ.2, hη_pos])]; linarith [hθ.2])
    have hcont_right := continuousAt_far_dl_integral hH hr₀ hδ hμ_cont (a := φ₀ + η)
      (b := φ₀ + Real.pi) (by linarith) hc_far_pos fun θ hθ ↦
        hfar_lb θ ⟨by linarith [hθ.1, hη_pos], hθ.2⟩
          (by rw [abs_of_pos (by linarith [hθ.1, hη_pos])]; linarith [hθ.1])
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.mp hcont_left (ε / 4) (by positivity)
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.mp hcont_right (ε / 4) (by positivity)
    let ρ : ℝ := min (min ρ₁ ρ₂) (2 * δ * (2 / Real.pi) * min (η₁ / 2) (Real.pi / 2))
    have hρ_pos : 0 < ρ := by
      have : 0 < min (η₁ / 2) (Real.pi / 2) := lt_min (half_pos hη₁_pos) (by positivity)
      dsimp [ρ]; positivity
    refine ⟨ρ, hρ_pos, fun z hz_cl hz_dist ↦ ?_⟩
    rw [Real.dist_eq, dlPotential_boundary hH hr₀ hδ hμ_per φ₀]
    by_cases hz_in : z ∈ supportEnvelopeDomain H
    · rw [dlPotential_of_mem hz_in]
      have hne : ∀ θ : ℝ, supportEnvelopeCurve H θ ≠ z := fun θ hEq ↦ by
        have hfr := supportEnvelopeCurve_mem_frontier hH hr₀ hδ θ
        rw [(isOpen_supportEnvelopeDomain hH).frontier_eq, hEq] at hfr; exact hfr.2 hz_in
      have hcont_d := continuous_dlDensity_of_avoid hH hne
      let G : ℝ → ℝ := fun θ ↦
        (μ θ - μ φ₀) * (dlDensity H θ z - dlDensity H θ (supportEnvelopeCurve H φ₀))
      have hint_z0 : ∀ a b, IntervalIntegrable
          (fun θ ↦ (μ θ - μ φ₀) * dlDensity H θ (supportEnvelopeCurve H φ₀)) volume a b :=
        fun a b ↦ (intervalIntegrable_dlDensity_mul hH hr₀ hδ
          (hμ_cont.sub (continuous_const (y := μ φ₀))) φ₀ a b).congr fun θ _ ↦ mul_comm _ _
      have hG_int : ∀ a b, IntervalIntegrable G volume a b := fun a b ↦ by
        have h1 : IntervalIntegrable (fun θ ↦ (μ θ - μ φ₀) * dlDensity H θ z) volume a b :=
          ((hμ_cont.sub continuous_const).mul hcont_d).intervalIntegrable a b
        exact (h1.sub (hint_z0 a b)).congr fun θ _ ↦ by dsimp [G]; ring
      have hdiff_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), μ θ * dlDensity H θ z) -
            (μ φ₀ + dlOperator H μ φ₀) = ∫ θ in (φ₀ - Real.pi)..(φ₀ + Real.pi), G θ := by
        have hper_G : Function.Periodic G (2 * Real.pi) := fun θ ↦ by
          have hp1 := periodic_dlDensity hH z θ
          have hp2 := periodic_dlDensity hH (supportEnvelopeCurve H φ₀) θ
          dsimp only at hp1 hp2
          dsimp [G]; rw [hμ_per θ, hp1, hp2]
        have hsh := hper_G.intervalIntegral_add_eq (φ₀ - Real.pi) 0
        rw [show φ₀ - Real.pi + 2 * Real.pi = φ₀ + Real.pi by ring, zero_add] at hsh
        rw [hsh]
        have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ =
            (∫ θ in (0 : ℝ)..(2 * Real.pi), (μ θ - μ φ₀) * dlDensity H θ z) -
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (μ θ - μ φ₀) * dlDensity H θ (supportEnvelopeCurve H φ₀) := by
          simp only [G, mul_sub]
          exact intervalIntegral.integral_sub
            (((hμ_cont.sub continuous_const).mul hcont_d).intervalIntegrable _ _) (hint_z0 _ _)
        have hA : ∫ θ in (0 : ℝ)..(2 * Real.pi), (μ θ - μ φ₀) * dlDensity H θ z =
            (∫ θ in (0 : ℝ)..(2 * Real.pi), μ θ * dlDensity H θ z) - 2 * μ φ₀ := by
          simp only [sub_mul]
          have h1 : IntervalIntegrable (fun θ ↦ μ θ * dlDensity H θ z) volume 0 (2 * Real.pi) :=
            (hμ_cont.mul hcont_d).intervalIntegrable 0 (2 * Real.pi)
          have h2 : IntervalIntegrable (fun θ ↦ μ φ₀ * dlDensity H θ z) volume 0 (2 * Real.pi) :=
            (hcont_d.const_mul (μ φ₀)).intervalIntegrable 0 (2 * Real.pi)
          rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
            integral_dlDensity_eq_two hH hr₀ hδ hz_in]; ring
        have hB : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (μ θ - μ φ₀) * dlDensity H θ (supportEnvelopeCurve H φ₀) =
            dlOperator H μ φ₀ - μ φ₀ := by
          simp only [sub_mul]
          rw [intervalIntegral.integral_sub
            ((intervalIntegrable_dlDensity_mul hH hr₀ hδ hμ_cont φ₀ 0 (2 * Real.pi)).congr
              fun θ _ ↦ mul_comm _ _)
            ((intervalIntegrable_dlDensity_boundary hH hr₀ hδ φ₀ 0 (2 * Real.pi)).const_mul _),
            intervalIntegral.integral_const_mul,
            integral_dlDensity_boundary_eq_one hH hr₀ hδ φ₀, mul_one, dlOperator_def]
          congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
        rw [hsub, hA, hB]; ring
      rw [hdiff_eq]
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hG_int (φ₀ - Real.pi) (φ₀ - η)) (hG_int (φ₀ - η) (φ₀ + η))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hG_int (φ₀ - Real.pi) (φ₀ + η)) (hG_int (φ₀ + η) (φ₀ + Real.pi))
      rw [← hsp2, ← hsp1]
      have hnear_bd : |∫ θ in (φ₀ - η)..(φ₀ + η), G θ| ≤ ε / 2 := by
        rw [← Real.norm_eq_abs]
        have hsum_int : ∀ a b, IntervalIntegrable
            (fun θ ↦ dlDensity H θ z + dlDensity H θ (supportEnvelopeCurve H φ₀)) volume a b :=
          fun a b ↦ (hcont_d.intervalIntegrable a b).add
            (intervalIntegrable_dlDensity_boundary hH hr₀ hδ φ₀ a b)
        have h1 : ‖∫ θ in (φ₀ - η)..(φ₀ + η), G θ‖ ≤ ∫ θ in (φ₀ - η)..(φ₀ + η),
            (ε / 6) * (dlDensity H θ z + dlDensity H θ (supportEnvelopeCurve H φ₀)) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (Eventually.of_forall fun θ hθ ↦ ?_) ((hsum_int _ _).const_mul (ε / 6))
          rw [Real.norm_eq_abs, abs_mul]
          have hd : dist θ φ₀ < η₂ := by
            rw [Real.dist_eq, abs_lt]
            have := min_le_right (Real.pi / 2) (η₂ / 2)
            exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          have hμ_sm : |μ θ - μ φ₀| ≤ ε / 6 := (Real.dist_eq _ _ ▸ hη₂ hd).le
          have hdn1 := dlDensity_nonneg_of_mem_closure hH hr₀ hδ (subset_closure hz_in) θ
          have hdn2 := dlDensity_nonneg_of_mem_closure hH hr₀ hδ
            (frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH hr₀ hδ φ₀)) θ
          exact mul_le_mul hμ_sm (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_nonneg _) (by positivity)
        have hnn : ∀ θ, 0 ≤ dlDensity H θ z + dlDensity H θ (supportEnvelopeCurve H φ₀) := fun θ ↦
          add_nonneg (dlDensity_nonneg_of_mem_closure hH hr₀ hδ (subset_closure hz_in) θ)
            (dlDensity_nonneg_of_mem_closure hH hr₀ hδ
              (frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH hr₀ hδ φ₀)) θ)
        have hsub_int : ∫ θ in (φ₀ - η)..(φ₀ + η),
              (dlDensity H θ z + dlDensity H θ (supportEnvelopeCurve H φ₀)) ≤
            ∫ θ in (φ₀ - Real.pi)..(φ₀ + Real.pi),
              (dlDensity H θ z + dlDensity H θ (supportEnvelopeCurve H φ₀)) := by
          have ha1 := intervalIntegral.integral_add_adjacent_intervals
            (hsum_int (φ₀ - Real.pi) (φ₀ - η)) (hsum_int (φ₀ - η) (φ₀ + η))
          have ha2 := intervalIntegral.integral_add_adjacent_intervals
            (hsum_int (φ₀ - Real.pi) (φ₀ + η)) (hsum_int (φ₀ + η) (φ₀ + Real.pi))
          have hleft : 0 ≤ ∫ θ in (φ₀ - Real.pi)..(φ₀ - η),
              (dlDensity H θ z + dlDensity H θ (supportEnvelopeCurve H φ₀)) :=
            intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun θ _ ↦ hnn θ
          have hright : 0 ≤ ∫ θ in (φ₀ + η)..(φ₀ + Real.pi),
              (dlDensity H θ z + dlDensity H θ (supportEnvelopeCurve H φ₀)) :=
            intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun θ _ ↦ hnn θ
          linarith
        have htot_eq : ∫ θ in (φ₀ - Real.pi)..(φ₀ + Real.pi),
            (dlDensity H θ z + dlDensity H θ (supportEnvelopeCurve H φ₀)) = 3 := by
          have hper_s : Function.Periodic (fun θ ↦
              dlDensity H θ z + dlDensity H θ (supportEnvelopeCurve H φ₀)) (2 * Real.pi) :=
            fun θ ↦ by simp [periodic_dlDensity hH z θ,
              periodic_dlDensity hH (supportEnvelopeCurve H φ₀) θ]
          have hsh := hper_s.intervalIntegral_add_eq (φ₀ - Real.pi) 0
          rw [show φ₀ - Real.pi + 2 * Real.pi = φ₀ + Real.pi by ring, zero_add] at hsh
          rw [hsh, intervalIntegral.integral_add (hcont_d.intervalIntegrable _ _)
            (intervalIntegrable_dlDensity_boundary hH hr₀ hδ φ₀ _ _),
            integral_dlDensity_eq_two hH hr₀ hδ hz_in,
            integral_dlDensity_boundary_eq_one hH hr₀ hδ φ₀]; norm_num
        rw [intervalIntegral.integral_const_mul] at h1
        calc ‖∫ θ in (φ₀ - η)..(φ₀ + η), G θ‖
            ≤ (ε / 6) * 3 := h1.trans (mul_le_mul_of_nonneg_left
              (hsub_int.trans_eq htot_eq) (by positivity))
          _ = ε / 2 := by ring
      have hfar1 : |∫ θ in (φ₀ - Real.pi)..(φ₀ - η), G θ| < ε / 4 := by
        have h := hρ₁ (hz_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        simpa [G, Real.dist_eq] using h
      have hfar2 : |∫ θ in (φ₀ + η)..(φ₀ + Real.pi), G θ| < ε / 4 := by
        have h := hρ₂ (hz_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        simpa [G, Real.dist_eq] using h
      have htri : |(∫ θ in (φ₀ - Real.pi)..(φ₀ - η), G θ) + (∫ θ in (φ₀ - η)..(φ₀ + η), G θ) +
            (∫ θ in (φ₀ + η)..(φ₀ + Real.pi), G θ)| ≤
          |∫ θ in (φ₀ - Real.pi)..(φ₀ - η), G θ| + |∫ θ in (φ₀ - η)..(φ₀ + η), G θ| +
            |∫ θ in (φ₀ + η)..(φ₀ + Real.pi), G θ| := by
        linarith [abs_add_le ((∫ θ in (φ₀ - Real.pi)..(φ₀ - η), G θ) +
          ∫ θ in (φ₀ - η)..(φ₀ + η), G θ) (∫ θ in (φ₀ + η)..(φ₀ + Real.pi), G θ),
          abs_add_le (∫ θ in (φ₀ - Real.pi)..(φ₀ - η), G θ) (∫ θ in (φ₀ - η)..(φ₀ + η), G θ)]
      linarith
    · have hz_fr : z ∈ frontier (supportEnvelopeDomain H) := by
        rw [(isOpen_supportEnvelopeDomain hH).frontier_eq]; exact ⟨hz_cl, hz_in⟩
      rw [frontier_supportEnvelopeDomain_eq_image hH hr₀ hδ] at hz_fr
      obtain ⟨φ, -, rfl⟩ := hz_fr
      obtain ⟨y, hy, k, hy_eq⟩ := exists_mem_Icc_neg_pi_pi_add_int_mul (φ - φ₀)
      let φ' : ℝ := φ₀ + y
      have hφ_eq : φ = φ' + k * (2 * Real.pi) := by dsimp [φ']; linarith
      rw [hφ_eq, (periodic_supportEnvelopeCurve hH).int_mul k φ'] at hz_dist ⊢
      rw [dlPotential_boundary hH hr₀ hδ hμ_per φ']
      have hch := chord_lower_bound hH hδ φ' φ₀
      rw [show φ' - φ₀ = y by dsimp [φ']; ring, one_sub_cos_eq_two_sin_sq] at hch
      have hy_abs : |y| ≤ Real.pi := abs_le.mpr hy
      have hsin_lb : (2 / Real.pi) * (|y| / 2) ≤ Real.sin (|y| / 2) :=
        Real.mul_le_sin (by positivity) (by linarith)
      have hsin_nn : 0 ≤ Real.sin (|y| / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      have hlin_lb : 2 * δ * (2 / Real.pi) * (|y| / 2) ≤
          ‖supportEnvelopeCurve H φ' - supportEnvelopeCurve H φ₀‖ := by
        have h1 : 2 * δ * Real.sin (|y| / 2) ≤
            ‖supportEnvelopeCurve H φ' - supportEnvelopeCurve H φ₀‖ := by
          nlinarith [norm_nonneg (supportEnvelopeCurve H φ' - supportEnvelopeCurve H φ₀)]
        have h2 := mul_le_mul_of_nonneg_left hsin_lb (by positivity : (0 : ℝ) ≤ 2 * δ)
        linarith
      have hy_lt : |y| < η₁ := by
        rw [dist_eq_norm] at hz_dist
        have hlt := hlin_lb.trans_lt (hz_dist.trans_le (min_le_right _ _))
        have hdiv := lt_of_mul_lt_mul_left hlt (by positivity : (0 : ℝ) ≤ 2 * δ * (2 / Real.pi))
        linarith [min_le_left (η₁ / 2) (Real.pi / 2)]
      simpa [Real.dist_eq, show φ' - φ₀ = y by dsimp [φ']; ring] using hη₁ (by
        rw [Real.dist_eq, show φ' - φ₀ = y by dsimp [φ']; ring]; exact hy_lt)

/-! ### 4. Exterior Total Variation Bound -/

private lemma nonpos_on_Icc_of_second_deriv_add_self_pos {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hcurv : ∀ t, 0 < deriv (deriv g) t + g t) {a b : ℝ} (hab : a ≤ b) (hpi : b - a < Real.pi)
    (ha : g a ≤ 0) (hb : g b ≤ 0) : ∀ t ∈ Icc a b, g t ≤ 0 := by
  let m : ℝ := (a + b) / 2
  have hcos_pos : ∀ t ∈ Icc a b, 0 < Real.cos (t - m) := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [m]; linarith [ht.1, hpi], by dsimp [m]; linarith [ht.2, hpi]⟩
  let u : ℝ → ℝ := fun t ↦ g t / Real.cos (t - m)
  let N : ℝ → ℝ := fun t ↦ deriv g t * Real.cos (t - m) + g t * Real.sin (t - m)
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hg2 : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.differentiable one_ne_zero
  have hu_d : ∀ t ∈ Icc a b, HasDerivAt u (N t / Real.cos (t - m) ^ 2) t := fun t ht ↦
    ((hg1 t).hasDerivAt.div (((hasDerivAt_id t).sub_const m).cos) (hcos_pos t ht).ne').congr_deriv
      (by dsimp [N]; ring)
  have hN_d : ∀ t, HasDerivAt N (Real.cos (t - m) * (deriv (deriv g) t + g t)) t := fun t ↦
    (((hg2 t).hasDerivAt.mul (((hasDerivAt_id t).sub_const m).cos)).add
      ((hg1 t).hasDerivAt.mul (((hasDerivAt_id t).sub_const m).sin))).congr_deriv
        (by simp only [id_eq]; ring)
  have hN_mono : StrictMonoOn N (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b)
      (Differentiable.continuous fun t ↦ (hN_d t).differentiableAt).continuousOn fun t ht ↦ by
        rw [(hN_d t).deriv]; exact mul_pos (hcos_pos t (interior_subset ht)) (hcurv t)
  have hu_cont : ContinuousOn u (Icc a b) :=
    hg.continuous.continuousOn.div
      (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousOn
      fun t ht ↦ (hcos_pos t ht).ne'
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hu_cont
  have hu_le0 : u t₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    have ht₀_a : a < t₀ := lt_of_le_of_ne ht₀.1 fun hEq ↦ by
      have : u a ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha (hcos_pos a ⟨le_rfl, hab⟩).le
      linarith [hEq ▸ hpos]
    have ht₀_b : t₀ < b := lt_of_le_of_ne ht₀.2 fun hEq ↦ by
      have : u b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb (hcos_pos b ⟨hab, le_rfl⟩).le
      linarith [hEq ▸ hpos]
    have hN0 : N t₀ = 0 := by
      have hd0 := (hu_d t₀ ht₀).deriv.symm.trans
        (hmax.isLocalMax (Icc_mem_nhds ht₀_a ht₀_b)).deriv_eq_zero
      exact (div_eq_zero_iff.mp hd0).resolve_right (sq_pos_of_pos (hcos_pos t₀ ht₀)).ne'
    have hu_mono : StrictMonoOn u (Icc t₀ b) :=
      strictMonoOn_of_deriv_pos (convex_Icc t₀ b)
        (hu_cont.mono (Icc_subset_Icc_left ht₀.1)) fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_ab : t ∈ Icc a b := ⟨ht₀.1.trans ht.1.le, ht.2.le⟩
          rw [(hu_d t ht_ab).deriv]
          exact div_pos (hN0 ▸ hN_mono ht₀ ht_ab ht.1) (sq_pos_of_pos (hcos_pos t ht_ab))
    have hlt := hu_mono ⟨le_rfl, ht₀_b.le⟩ ⟨ht₀_b.le, le_rfl⟩ ht₀_b
    have hub : u b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hb (hcos_pos b ⟨hab, le_rfl⟩).le
    linarith
  intro t ht
  simpa [u, div_mul_cancel₀ _ (hcos_pos t ht).ne'] using
    mul_le_mul_of_nonneg_right ((isMaxOn_iff.mp hmax t ht).trans hu_le0) (hcos_pos t ht).le

/-- **Exterior total variation bound**: for any $z \notin \overline{\Omega_H}$,
$\int_0^{2\pi} |\mathrm{dlDensity}_H(\theta, z)|\,d\theta \le 2$. -/
theorem integral_abs_dlDensity_le_two {r₀ R₀ δ : ℝ} {H : ℝ → ℝ}
    (hH : IsSupportEnvelope r₀ R₀ δ H) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    {z : ℂ} (hz : z ∉ closure (supportEnvelopeDomain H)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |dlDensity H θ z| ≤ 2 := by
  obtain ⟨hc3, hper, hlo, _, _, hcurv⟩ := isSupportEnvelope_iff.mp hH
  rw [closure_supportEnvelopeDomain_eq hH hr₀] at hz
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hz
  obtain ⟨φ₀, hφ₀⟩ := hz
  let c : ℂ := -Complex.exp (-((φ₀ : ℂ) * I))
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hw_pos : ∀ θ : ℝ, 0 < (c * (supportEnvelopeCurve H θ - z)).re := fun θ ↦ by
    have hcl := frontier_subset_closure (supportEnvelopeCurve_mem_frontier hH hr₀ hδ θ)
    rw [closure_supportEnvelopeDomain_eq hH hr₀] at hcl
    dsimp [c]; rw [neg_mul, mul_sub, neg_sub, mul_comm _ z, mul_comm _ (supportEnvelopeCurve H θ),
      Complex.sub_re]; linarith [hcl φ₀]
  have hne : ∀ θ : ℝ, supportEnvelopeCurve H θ ≠ z := fun θ hEq ↦ by
    have := hw_pos θ; rw [hEq, sub_self, mul_zero, Complex.zero_re] at this; exact lt_irrefl 0 this
  have hcont_d := continuous_dlDensity_of_avoid hH hne
  let Φ : ℝ → ℝ := fun θ ↦ Real.arctan
    ((c * (supportEnvelopeCurve H θ - z)).im / (c * (supportEnvelopeCurve H θ - z)).re)
  have hΦ_d : ∀ θ, HasDerivAt Φ (Real.pi * dlDensity H θ z) θ := fun θ ↦
    hasDerivAt_arctan_div_mul_sub hH hc_ne (hw_pos θ)
  have hΦ_per : Function.Periodic Φ (2 * Real.pi) := fun θ ↦ by
    simp [Φ, periodic_supportEnvelopeCurve hH θ]
  have hint_zero : ∀ s : ℝ, ∫ θ in s..(s + 2 * Real.pi), dlDensity H θ z = 0 := fun s ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hΦ_d θ)
      ((hcont_d.const_mul Real.pi).intervalIntegrable s (s + 2 * Real.pi))
    rw [hΦ_per s, sub_self, intervalIntegral.integral_const_mul] at hftc
    exact (mul_eq_zero.mp hftc).resolve_left Real.pi_ne_zero
  let g : ℝ → ℝ := fun θ ↦ H θ - (z * Complex.exp (-((θ : ℂ) * I))).re
  have hg_eq : ∀ θ, g θ = H θ - (z.re * Real.cos θ + z.im * Real.sin θ) := fun θ ↦ by
    dsimp [g]; congr 1
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_neg, Complex.neg_re,
      Complex.neg_im]; ring
  have hg_c2 : ContDiff ℝ 2 g := by
    rw [funext hg_eq]
    exact (hc3.of_le (by decide)).sub ((contDiff_const.mul Real.contDiff_cos).add
      (contDiff_const.mul Real.contDiff_sin))
  have hg_curv : ∀ θ, 0 < deriv (deriv g) θ + g θ := fun θ ↦ by
    have htrig : ∀ t, HasDerivAt (fun s ↦ z.re * Real.cos s + z.im * Real.sin s)
        (-z.re * Real.sin t + z.im * Real.cos t) t := fun t ↦
      (((Real.hasDerivAt_cos t).const_mul z.re).add
        ((Real.hasDerivAt_sin t).const_mul z.im)).congr_deriv (by ring)
    have htrig2 : ∀ t, HasDerivAt (fun s ↦ -z.re * Real.sin s + z.im * Real.cos s)
        (-(z.re * Real.cos t + z.im * Real.sin t)) t := fun t ↦
      (((Real.hasDerivAt_sin t).const_mul (-z.re)).add
        ((Real.hasDerivAt_cos t).const_mul z.im)).congr_deriv (by ring)
    have hd1 : deriv g = fun t ↦ deriv H t - (-z.re * Real.sin t + z.im * Real.cos t) :=
      funext fun t ↦ by rw [funext hg_eq]; exact ((hc3.differentiable (by simp) t).hasDerivAt.sub
        (htrig t)).deriv
    have hd2 : deriv (deriv g) θ = deriv (deriv H) θ + (z.re * Real.cos θ + z.im * Real.sin θ) := by
      rw [hd1]
      have hc2_H' : ContDiff ℝ 2 (deriv H) := (contDiff_succ_iff_deriv (n := 2) |>.mp hc3).2.2
      exact (((hc2_H'.differentiable (by simp) θ).hasDerivAt.sub
        (htrig2 θ)).congr_deriv (by ring)).deriv
    rw [hd2, hg_eq θ]; linarith [hcurv θ]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    rw [hg_eq, hg_eq, hper θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨θ₀, _, hθ₀_mm⟩ := periodic_exists_min_max hg_c2.continuous hg_per
  have hg_θ₀_neg : g θ₀ < 0 := (hθ₀_mm φ₀).1.trans_lt (by dsimp [g]; linarith)
  have hg_pi_pos : 0 < g (θ₀ + Real.pi) := by
    have : g θ₀ + g (θ₀ + Real.pi) = H θ₀ + H (θ₀ + Real.pi) := by
      rw [hg_eq, hg_eq, Real.cos_add_pi, Real.sin_add_pi]; ring
    linarith [hlo θ₀, hlo (θ₀ + Real.pi)]
  have hg_npi_pos : 0 < g (θ₀ - Real.pi) := by
    have hp := hg_per (θ₀ - Real.pi)
    rw [show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] at hp; linarith
  let Sb : Set ℝ := {t ∈ Icc θ₀ (θ₀ + Real.pi) | g t ≤ 0}
  let Sa : Set ℝ := {t ∈ Icc (θ₀ - Real.pi) θ₀ | g t ≤ 0}
  have hSb_cl : IsClosed Sb := isClosed_Icc.inter (isClosed_le hg_c2.continuous continuous_const)
  have hSa_cl : IsClosed Sa := isClosed_Icc.inter (isClosed_le hg_c2.continuous continuous_const)
  let b : ℝ := sSup Sb
  let a : ℝ := sInf Sa
  have hb_mem : b ∈ Sb := hSb_cl.csSup_mem ⟨θ₀, ⟨le_rfl, by linarith [Real.pi_pos]⟩, hg_θ₀_neg.le⟩
    ⟨θ₀ + Real.pi, fun _ ht ↦ ht.1.2⟩
  have ha_mem : a ∈ Sa := hSa_cl.csInf_mem ⟨θ₀, ⟨by linarith [Real.pi_pos], le_rfl⟩, hg_θ₀_neg.le⟩
    ⟨θ₀ - Real.pi, fun _ ht ↦ ht.1.1⟩
  have hb_lt : b < θ₀ + Real.pi := lt_of_le_of_ne hb_mem.1.2 fun hEq ↦ by
    linarith [hEq ▸ hb_mem.2, hg_pi_pos]
  have ha_gt : θ₀ - Real.pi < a := lt_of_le_of_ne ha_mem.1.1 fun hEq ↦ by
    linarith [hEq ▸ ha_mem.2, hg_npi_pos]
  have hg_on_ab : ∀ θ ∈ Icc a b, g θ ≤ 0 := fun θ hθ ↦ by
    rcases le_total θ θ₀ with hle | hge
    · exact nonpos_on_Icc_of_second_deriv_add_self_pos hg_c2 hg_curv ha_mem.1.2 (by linarith)
        ha_mem.2 hg_θ₀_neg.le θ ⟨hθ.1, hle⟩
    · exact nonpos_on_Icc_of_second_deriv_add_self_pos hg_c2 hg_curv hb_mem.1.1 (by linarith)
        hg_θ₀_neg.le hb_mem.2 θ ⟨hge, hθ.2⟩
  have hg_left_pos : ∀ θ ∈ Ico (θ₀ - Real.pi) a, 0 ≤ g θ := fun θ hθ ↦ by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (csInf_le (s := Sa) ⟨θ₀ - Real.pi, fun _ ht ↦ ht.1.1⟩
      ⟨⟨hθ.1, hθ.2.le.trans ha_mem.1.2⟩, hlt.le⟩) hθ.2
  have hg_right_pos : ∀ θ ∈ Ioc b (θ₀ + Real.pi), 0 ≤ g θ := fun θ hθ ↦ by
    by_contra hlt; push Not at hlt
    exact not_lt_of_ge (le_csSup (s := Sb) ⟨θ₀ + Real.pi, fun _ ht ↦ ht.1.2⟩
      ⟨⟨hb_mem.1.1.trans hθ.1.le, hθ.2⟩, hlt.le⟩) hθ.1
  have hsign_eq : ∀ θ, (0 ≤ g θ → 0 ≤ dlDensity H θ z) ∧ (g θ ≤ 0 → dlDensity H θ z ≤ 0) :=
    fun θ ↦ by
      rw [dlDensity_eq_formula]
      have hc_nn : 0 ≤ H θ + deriv (deriv H) θ := by linarith [hcurv θ]
      refine ⟨fun h ↦ by dsimp [g] at h; positivity, fun h ↦ ?_⟩
      dsimp [g] at h
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))) hc_nn
  have hper_abs : Function.Periodic (fun θ ↦ |dlDensity H θ z|) (2 * Real.pi) := fun θ ↦ by
    simp [periodic_dlDensity hH z θ]
  have hsh := hper_abs.intervalIntegral_add_eq (θ₀ - Real.pi) 0
  rw [show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring, zero_add] at hsh
  rw [← hsh]
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_d.abs.intervalIntegrable (μ := volume) (θ₀ - Real.pi) a)
    (hcont_d.abs.intervalIntegrable (μ := volume) a b)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_d.abs.intervalIntegrable (μ := volume) (θ₀ - Real.pi) b)
    (hcont_d.abs.intervalIntegrable (μ := volume) b (θ₀ + Real.pi))
  have hd1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_d.intervalIntegrable (μ := volume) (θ₀ - Real.pi) a)
    (hcont_d.intervalIntegrable (μ := volume) a b)
  have hd2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_d.intervalIntegrable (μ := volume) (θ₀ - Real.pi) b)
    (hcont_d.intervalIntegrable (μ := volume) b (θ₀ + Real.pi))
  have hI1 : ∫ θ in (θ₀ - Real.pi)..a, |dlDensity H θ z| =
      ∫ θ in (θ₀ - Real.pi)..a, dlDensity H θ z :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le ha_gt.le] at hθ
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · have h0 : g a = 0 := le_antisymm ha_mem.2
          (ge_of_tendsto (hg_c2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (by filter_upwards [Ioo_mem_nhdsLT ha_gt] with t ht
                exact hg_left_pos t ⟨ht.1.le, ht.2⟩))
        have hd0 : dlDensity H a z = 0 :=
          le_antisymm ((hsign_eq a).2 h0.le) ((hsign_eq a).1 h0.ge)
        simp [hd0]
      · exact abs_of_nonneg ((hsign_eq θ).1 (hg_left_pos θ ⟨hθ.1, hlt⟩))
  have hI2 : ∫ θ in a..b, |dlDensity H θ z| = -(∫ θ in a..b, dlDensity H θ z) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (ha_mem.1.2.trans hb_mem.1.1)] at hθ
      exact abs_of_nonpos ((hsign_eq θ).2 (hg_on_ab θ hθ))
  have hI3 : ∫ θ in b..(θ₀ + Real.pi), |dlDensity H θ z| =
      ∫ θ in b..(θ₀ + Real.pi), dlDensity H θ z :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le hb_lt.le] at hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hlt
      · have h0 : g b = 0 := le_antisymm hb_mem.2
          (ge_of_tendsto (hg_c2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (by filter_upwards [Ioo_mem_nhdsGT hb_lt] with t ht
                exact hg_right_pos t ⟨ht.1, ht.2.le⟩))
        have hd0 : dlDensity H b z = 0 :=
          le_antisymm ((hsign_eq b).2 h0.le) ((hsign_eq b).1 h0.ge)
        simp [hd0]
      · exact abs_of_nonneg ((hsign_eq θ).1 (hg_right_pos θ ⟨hlt, hθ.2⟩))
  have htot0 : ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), dlDensity H θ z = 0 := by
    simpa [show θ₀ - Real.pi + 2 * Real.pi = θ₀ + Real.pi by ring] using hint_zero (θ₀ - Real.pi)
  have hftc_ab : Real.pi * ∫ θ in a..b, dlDensity H θ z = Φ b - Φ a := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hΦ_d θ)
      ((hcont_d.const_mul Real.pi).intervalIntegrable a b)
  have hΦ_bd : Φ a - Φ b ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two ((c * (supportEnvelopeCurve H a - z)).im /
        (c * (supportEnvelopeCurve H a - z)).re),
      Real.neg_pi_div_two_lt_arctan ((c * (supportEnvelopeCurve H b - z)).im /
        (c * (supportEnvelopeCurve H b - z)).re)]
  have hneg_ab : -(∫ θ in a..b, dlDensity H θ z) ≤ 1 := by
    have : Real.pi * (-(∫ θ in a..b, dlDensity H θ z)) = Φ a - Φ b := by linarith [hftc_ab]
    nlinarith [Real.pi_pos]
  linarith

end Papers.arxiv_2210_09567
