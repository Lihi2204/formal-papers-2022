module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08729.Fact2Spectrum
public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental Matrix and Dichotomy Green's Kernel for Linear Delay Systems

Construction and analytic properties of the retarded fundamental matrix `fundMat` and the
exponential-dichotomy Green's kernel `greenKernel` for linearized delay differential systems
$x'(t) = A x(t) + B x(t - \tau)$ supporting Fact 2 of Kapica and Zawiski (`arXiv:2204.08729`,
Eq. (5)): Bromwich inversion of $(z + 1)^{-2}$,
Cauchy strip shifting, second-order resolvent subtraction `resRem`, stable exponential decay of
`fundMat`, and unstable dichotomy bounds and jump identities for `greenKernel`.
-/

public section

open Filter MeasureTheory Set Bornology
open scoped ComplexConjugate Topology Interval FourierTransform Matrix.Norms.Elementwise

namespace Papers.arxiv_2204_08729

/-! ### 1. Bromwich Inversion, Delay Shifts, and Strip Line-Shifting -/

section BromwichBasics

private lemma norm_inv_add_one_le {σ₁ : ℝ} (hσ₁ : -1 < σ₁) {z : ℂ} (hz : σ₁ ≤ z.re) :
    ‖(z + 1)⁻¹‖ ≤ (σ₁ + 1)⁻¹ ∧ ‖(z + 1)⁻¹‖ ≤ (2 / (σ₁ + 1) + 1) / (1 + ‖z‖) := by
  have hδ : 0 < σ₁ + 1 := by linarith
  have hz1 : σ₁ + 1 ≤ ‖z + 1‖ := (by simp; linarith : σ₁ + 1 ≤ (z + 1).re).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  refine ⟨by rw [norm_inv]; exact inv_anti₀ hδ hz1, ?_⟩
  rw [norm_inv, le_div_iff₀ (by positivity)]
  have h2 : (2 : ℝ) ≤ 2 / (σ₁ + 1) * ‖z + 1‖ :=
    (by field_simp [hδ.ne'] : (2 : ℝ) = 2 / (σ₁ + 1) * (σ₁ + 1)).trans_le (by gcongr)
  have h3 : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) 1
  calc ‖z + 1‖⁻¹ * (1 + ‖z‖) ≤ ‖z + 1‖⁻¹ * ((2 / (σ₁ + 1) + 1) * ‖z + 1‖) := by gcongr; linarith
    _ = 2 / (σ₁ + 1) + 1 := by field_simp [(hδ.trans_le hz1).ne']

/-- Polynomial half-plane decay of `(z + 1)⁻¹ ^ k` on `{z | -1 < z.re}` for `k ≥ m + 2`. -/
theorem hasHalfPlaneDecay_inv_add_one_pow {m k : ℕ} (hk : m + 2 ≤ k) :
    HasHalfPlaneDecay (-1) m (fun z : ℂ ↦ (z + 1)⁻¹ ^ k) := by
  refine hasHalfPlaneDecay_iff.mpr ⟨fun z hz ↦ (((differentiableAt_id.add_const (1 : ℂ)).inv
      fun h0 ↦ by have := congrArg Complex.re h0; simp at this
                  linarith [show (-1 : ℝ) < z.re from hz]).pow k).differentiableWithinAt,
    fun σ₁ hσ₁ ↦ ?_⟩
  have hδ : 0 < σ₁ + 1 := by linarith
  refine ⟨(σ₁ + 1)⁻¹ ^ (k - (m + 2)) * (2 / (σ₁ + 1) + 1) ^ (m + 2), by positivity,
    fun z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := norm_inv_add_one_le hσ₁ hz
  rw [norm_pow, show ‖(z + 1)⁻¹‖ ^ k = ‖(z + 1)⁻¹‖ ^ (k - (m + 2)) * ‖(z + 1)⁻¹‖ ^ (m + 2) by
    rw [← pow_add, Nat.sub_add_cancel hk] ]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
    (pow_le_pow_left₀ (norm_nonneg _) h2 _) (pow_nonneg (norm_nonneg _) _)
    (pow_nonneg (inv_nonneg.mpr hδ.le) _)).trans_eq (by rw [div_pow, mul_div_assoc])

/-- Delay exponential `exp (-z * d)` (`d ≥ 0`) preserves `HasHalfPlaneDecay σ₀ m`. -/
theorem hasHalfPlaneDecay_cexp_neg_mul {σ₀ : ℝ} {m : ℕ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m F) {d : ℝ} (hd : 0 ≤ d) :
    HasHalfPlaneDecay σ₀ m (fun z : ℂ ↦ Complex.exp (-z * (d : ℂ)) * F z) := by
  refine hasHalfPlaneDecay_iff.mpr ⟨((differentiable_id.neg.mul_const
    (d : ℂ)).cexp.differentiableOn).mul hF.differentiableOn, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, _, hb⟩ := hF.bound hσ₁; refine ⟨Real.exp (-σ₁ * d) * C, by positivity, fun z hz ↦ ?_⟩
  rw [norm_mul, mul_div_assoc, Complex.norm_exp, show (-z * (d : ℂ)).re = -z.re * d by simp]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (hb z hz) (norm_nonneg _)
    (Real.exp_pos _).le

/-- Product of two `HasHalfPlaneDecay` functions has combined decay order `m₁ + m₂ + 2`. -/
theorem hasHalfPlaneDecay_mul {σ₀ : ℝ} {m₁ m₂ : ℕ} {F G : ℂ → ℂ}
    (hF : HasHalfPlaneDecay σ₀ m₁ F) (hG : HasHalfPlaneDecay σ₀ m₂ G) :
    HasHalfPlaneDecay σ₀ (m₁ + m₂ + 2) (fun z : ℂ ↦ F z * G z) := by
  refine hasHalfPlaneDecay_iff.mpr ⟨hF.differentiableOn.mul hG.differentiableOn, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨CF, _, hbF⟩ := hF.bound hσ₁; obtain ⟨CG, _, hbG⟩ := hG.bound hσ₁
  exact ⟨CF * CG, by positivity, fun z hz ↦ by
    rw [norm_mul]; exact (mul_le_mul (hbF z hz) (hbG z hz) (norm_nonneg _)
      (by positivity)).trans_eq (by rw [div_mul_div_comm, ← pow_add,
        show m₁ + 2 + (m₂ + 2) = m₁ + m₂ + 2 + 2 by omega])⟩

/-- Delay translation of `bromwichHalfPlane` by `exp (-z * d)`. -/
theorem bromwichHalfPlane_cexp_neg_mul (σ : ℝ) (F : ℂ → ℂ) (d t : ℝ) :
    bromwichHalfPlane σ (fun z : ℂ ↦ Complex.exp (-z * (d : ℂ)) * F z) t =
      bromwichHalfPlane σ F (t - d) :=
  verticalLineIntegral_congr fun _ ↦ by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Real-part delay translation of `bromwichHalfPlaneReal` by `exp (-z * d)`. -/
private theorem bromwichHalfPlaneReal_cexp_neg_mul (σ : ℝ) (F : ℂ → ℂ) (d t : ℝ) :
    bromwichHalfPlaneReal σ (fun z : ℂ ↦ Complex.exp (-z * (d : ℂ)) * F z) t =
      bromwichHalfPlaneReal σ F (t - d) := by
  rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_cexp_neg_mul, ← bromwichHalfPlaneReal_def]

private lemma mul_exp_neg_le_exp_half {x ω : ℝ} (hx : 0 ≤ x) (hω : ω ≤ 1 / 2) :
    x * Real.exp (-x) ≤ 2 * Real.exp (-ω * x) :=
  (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (x / 2)])
    (Real.exp_pos _).le).trans <| (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring :
      2 * Real.exp (x / 2) * Real.exp (-x) = 2 * Real.exp (-(1 / 2 : ℝ) * x)).trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) zero_le_two)
private lemma tendsto_mul_exp_neg_atTop : Tendsto (fun R : ℝ ↦ R * Real.exp (-R)) atTop (𝓝 0) :=
  squeeze_zero_norm' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun R hR ↦
      (Real.norm_of_nonneg (mul_nonneg hR (Real.exp_pos _).le)).trans_le
        (mul_exp_neg_le_exp_half hR le_rfl))
    (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))).const_mul (2 : ℝ))

/-- Explicit Bromwich Laplace inversion of `(z + 1)⁻¹ ^ 2` along any vertical line `σ > -1`. -/
theorem bromwichHalfPlane_inv_add_one_sq {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    bromwichHalfPlane σ (fun z : ℂ ↦ (z + 1)⁻¹ ^ 2) t =
      if 0 < t then ((t * Real.exp (-t) : ℝ) : ℂ) else 0 := by
  let h (u : ℝ) : ℂ := ((max u 0 * Real.exp (-u) : ℝ) : ℂ)
  have hh u : h u = if 0 < u then ((u * Real.exp (-u) : ℝ) : ℂ) else 0 := by
    dsimp [h]; split_ifs with hu <;> [rw [max_eq_left hu.le]; simp [not_lt.mp hu] ]
  have hIoi (f : ℝ → ℂ) (hm : Continuous f) (hb : ∀ u > 0, ‖f u‖ ≤ u * Real.exp (-u)) :
      IntegrableOn f (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).mono'
      hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        (hb u hu).trans (mul_exp_neg_le_exp_half (mem_Ioi.mp hu).le le_rfl))
  have hint : Integrable h volume := by
    rw [show h = Set.indicator (Ioi 0) (fun u : ℝ ↦ ((u * Real.exp (-u) : ℝ) : ℂ)) from funext
      fun u ↦ by simp [hh, Set.indicator_apply], integrable_indicator_iff measurableSet_Ioi]
    exact hIoi _ (by fun_prop) fun u hu ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hu.le (Real.exp_pos _).le)]
  have hfour (ξ : ℝ) : 𝓕 h ξ = (1 + (2 * Real.pi * ξ : ℂ) * Complex.I)⁻¹ ^ 2 := by
    let w : ℂ := 1 + (2 * Real.pi * ξ : ℂ) * Complex.I
    have hw : w ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [w] at this
    have hexp (R : ℝ) : ‖Complex.exp (-w * R)‖ = Real.exp (-R) := by
      rw [Complex.norm_exp]; simp [w]
    let G (u : ℝ) : ℂ := -((u : ℂ) * Complex.exp (-w * u) / w + Complex.exp (-w * u) / w ^ 2)
    have hG_d (u : ℝ) : HasDerivAt G ((u : ℂ) * Complex.exp (-w * u)) u :=
      let hu := Complex.ofRealCLM.hasDerivAt (x := u); let he := (hu.const_mul (-w)).cexp
      (((hu.mul he).div_const w).add (he.div_const (w ^ 2))).neg.congr_deriv (by
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; field_simp [hw]; ring)
    have hG0 : Tendsto G atTop (𝓝 0) :=
      squeeze_zero_norm' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun R hR ↦
        (norm_neg _).trans_le <| (norm_add_le _ _).trans_eq (by rw [norm_div, norm_div, norm_mul,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg hR, hexp]))
        (by
          have h1 : Tendsto (fun R : ℝ ↦ R * Real.exp (-R) / ‖w‖) atTop (𝓝 0) := by
            simpa using tendsto_mul_exp_neg_atTop.div_const ‖w‖
          have h2 : Tendsto (fun R : ℝ ↦ Real.exp (-R) / ‖w‖ ^ 2) atTop (𝓝 0) := by
            have he := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
            simpa using he.div_const (‖w‖ ^ 2)
          simpa using h1.add h2)
    rw [Real.fourier_real_eq_integral_exp_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioi 0) (fun u hu ↦ by simp [hh, show ¬ 0 < u from hu]),
      setIntegral_congr_fun measurableSet_Ioi (fun u (hu : 0 < u) ↦
        show Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) • h u =
            (u : ℂ) * Complex.exp (-w * u) by
          simp only [hh, hu, ↓reduceIte, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
          rw [← mul_assoc, mul_comm _ (u : ℂ), mul_assoc, ← Complex.exp_add]
          congr 2; dsimp [w]; push_cast; ring),
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hG_d u) (hIoi _ (by fun_prop) fun u hu ↦
        by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le, hexp]) hG0]
    simp [G, w]
  have hfour_int : Integrable (𝓕 h) volume := by
    rw [show 𝓕 h = fun ξ : ℝ ↦ (1 + (2 * Real.pi * ξ : ℂ) * Complex.I)⁻¹ ^ 2 from funext hfour]
    exact (integrable_inv_one_add_mul_sq Real.two_pi_pos.ne').mono' ((Continuous.inv₀
      (by fun_prop) fun ξ h0 ↦ by have := congrArg Complex.re h0; simp at this).pow
      2).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
        rw [norm_pow, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]; simp [sq])
  have hbr0 : (𝓕⁻ (𝓕 h)) t = bromwichHalfPlane 0 (fun z : ℂ ↦ (z + 1)⁻¹ ^ 2) t := by
    let g (w : ℝ) : ℂ := Complex.exp (((0 : ℂ) + w * Complex.I) * t) * (w * Complex.I + 1)⁻¹ ^ 2
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
      show (fun ξ : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ξ * -t) * Complex.I) • 𝓕 h ξ) =
        fun ξ ↦ g (2 * Real.pi * ξ) from funext fun ξ ↦ by
          rw [smul_eq_mul, hfour ξ]; dsimp only [g]; congr 2 <;> (push_cast; ring),
      Measure.integral_comp_mul_left g (2 * Real.pi), abs_of_pos (inv_pos.mpr Real.two_pi_pos),
      Complex.real_smul, bromwichHalfPlane_def, verticalLineIntegral_def]
    dsimp only [g]; push_cast; simp only [zero_add]; ring
  rw [bromwichHalfPlane_abscissa_eq (hasHalfPlaneDecay_inv_add_one_pow (m := 0) (k := 2) le_rfl)
    hσ (by norm_num : (-1 : ℝ) < 0) t, ← hbr0, ← hh t]
  exact congrFun ((by fun_prop : Continuous h).fourierInv_fourier_eq hint hfour_int) t

/-- Real-part Bromwich Laplace inversion of `(z + 1)⁻¹ ^ 2` along any vertical line `σ > -1`. -/
theorem bromwichHalfPlaneReal_inv_add_one_sq {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    bromwichHalfPlaneReal σ (fun z : ℂ ↦ (z + 1)⁻¹ ^ 2) t =
      if 0 < t then t * Real.exp (-t) else 0 := by
  rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_inv_add_one_sq hσ t]
  split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re]

private lemma one_add_sq_le_one_add_norm_sq (z : ℂ) : 1 + z.im ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
  nlinarith [abs_nonneg z.im, sq_abs z.im, Complex.abs_im_le_norm z, norm_nonneg z]
private lemma strip_bound_to_vert {F : ℂ → ℂ} {σ₁ σ₂ C σ : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖F z‖ ≤ C / (1 + ‖z‖) ^ 2)
    (h1 : σ₁ ≤ σ) (h2 : σ ≤ σ₂) (y : ℝ) :
    ‖F ((σ : ℂ) + y * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹ :=
  (hb _ (by simpa) (by simpa)).trans ((div_le_div_of_nonneg_left hC (by positivity)
    (by simpa using one_add_sq_le_one_add_norm_sq ((σ : ℂ) + y * Complex.I))).trans_eq
      (div_eq_mul_inv _ _))
private lemma vertical_cexp_norm_le {σ C : ℝ} {F : ℂ → ℂ}
    (hb : ∀ y : ℝ, ‖F ((σ : ℂ) + y * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹) (t y : ℝ) :
    ‖Complex.exp (((σ : ℂ) + y * Complex.I) * t) * F ((σ : ℂ) + y * Complex.I)‖ ≤
      (Real.exp (σ * t) * C) * (1 + y ^ 2)⁻¹ := by
  rw [norm_mul, Complex.norm_exp, show (((σ : ℂ) + y * Complex.I) * t).re = σ * t by simp,
    mul_assoc]; exact mul_le_mul_of_nonneg_left (hb y) (Real.exp_pos _).le
private lemma vi_cexp_of_bound {σ C : ℝ} {F : ℂ → ℂ}
    (hcont : Continuous fun y : ℝ ↦ F ((σ : ℂ) + y * Complex.I))
    (hb : ∀ y : ℝ, ‖F ((σ : ℂ) + y * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹) (t : ℝ) :
    Complex.VerticalIntegrable (fun z : ℂ ↦ Complex.exp (z * t) * F z) σ :=
  (integrable_inv_one_add_sq.const_mul _).mono' ((by fun_prop : Continuous fun y : ℝ ↦
    Complex.exp (((σ : ℂ) + y * Complex.I) * t)).mul hcont).aestronglyMeasurable
    (Eventually.of_forall (vertical_cexp_norm_le hb t))
private lemma vi0_of_quad {C : ℝ} {F : ℂ → ℂ} (hcont : Continuous fun y : ℝ ↦ F (y * Complex.I))
    (hb : ∀ y : ℝ, ‖F (y * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹) (t : ℝ) :
    Complex.VerticalIntegrable (fun z : ℂ ↦ Complex.exp (z * t) * F z) 0 :=
  vi_cexp_of_bound (by simpa using hcont) (fun y ↦ by simpa using hb y) t
private lemma abs_bromwichReal_le_of_vert {σ C : ℝ} {F : ℂ → ℂ}
    (hb : ∀ y : ℝ, ‖F ((σ : ℂ) + y * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹) (t : ℝ) :
    |bromwichHalfPlaneReal σ F t| ≤ (C / 2) * Real.exp (σ * t) := by
  rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_def, verticalLineIntegral_def]
  refine (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le ?_)
  rw [show ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = (2 * Real.pi)⁻¹ by simp]
  exact (mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul _)
    (Eventually.of_forall (vertical_cexp_norm_le hb t))).trans_eq
      (by rw [integral_const_mul, integral_univ_inv_one_add_sq])) (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero])

/-- **Cauchy strip line-shift invariance**: if `F` is holomorphic on `S ⊇ {σ₁ ≤ Re z ≤ σ₂}`
with uniform `O((1 + ‖z‖)⁻²)` decay on `{σ₁ ≤ Re z ≤ σ₂}`, then `bromwichHalfPlane σ₁ F t`
equals `bromwichHalfPlane σ₂ F t`. -/
theorem bromwichStrip_eq_of_le {F : ℂ → ℂ} {S : Set ℂ} (hdiff : DifferentiableOn ℂ F S)
    {σ₁ σ₂ C : ℝ} (hsub : {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂} ⊆ S) (hle : σ₁ ≤ σ₂) (hC : 0 ≤ C)
    (hb : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖F z‖ ≤ C / (1 + ‖z‖) ^ 2) (t : ℝ) :
    bromwichHalfPlane σ₁ F t = bromwichHalfPlane σ₂ F t := by
  rcases hle.eq_or_lt with rfl | hlt; · rfl
  let L (σ y : ℝ) : ℂ := (σ : ℂ) + y * Complex.I; let g (z : ℂ) : ℂ := Complex.exp (z * t) * F z
  have hline σ (h1 : σ₁ ≤ σ) (h2 : σ ≤ σ₂) : Complex.VerticalIntegrable g σ :=
    vi_cexp_of_bound ((hdiff.mono hsub).continuousOn.comp_continuous (by fun_prop)
      fun _ ↦ ⟨by simpa, by simpa⟩) (strip_bound_to_vert hC hb h1 h2) t
  let M := max (Real.exp (σ₁ * t)) (Real.exp (σ₂ * t))
  have hM : 0 ≤ M := le_trans (Real.exp_pos _).le (le_max_left _ _)
  have hhoriz R (hR : 0 < R) s (hs : |s| = R) :
      ‖∫ x in σ₁..σ₂, g (L x s)‖ ≤ (M * C * (σ₂ - σ₁)) * ((1 + R) ^ 2)⁻¹ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := σ₂)
      (C := (M * C) * ((1 + R) ^ 2)⁻¹) fun x hx ↦ ?_).trans_eq
      (by rw [abs_of_pos (sub_pos.mpr hlt)]; ring)
    rw [uIoc_of_le hle] at hx
    have hexp : ‖Complex.exp (L x s * t)‖ ≤ M := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, show (L x s).re = x by simp [L] ]
      exact (le_or_gt 0 t).elim (fun _ ↦ (Real.exp_le_exp.mpr (by nlinarith [hx.2])).trans
        (le_max_right _ _)) fun _ ↦ (Real.exp_le_exp.mpr (by nlinarith [hx.1])).trans
          (le_max_left _ _)
    have hF_le : ‖F (L x s)‖ ≤ C * ((1 + R) ^ 2)⁻¹ :=
      ((hb (L x s) (by simp [L, hx.1.le]) (by simp [L, hx.2])).trans (div_le_div_of_nonneg_left hC
        (by positivity) (pow_le_pow_left₀ (by positivity) (by
          linarith [Complex.abs_im_le_norm (L x s), show R ≤ |(L x s).im| by simp [L, hs] ])
          2))).trans_eq (div_eq_mul_inv _ _)
    exact (norm_mul _ _).trans_le ((mul_le_mul hexp hF_le (norm_nonneg _) hM).trans_eq (by ring))
  have hdiff_tend : Tendsto (fun R : ℝ ↦
      (∫ y in (-R)..R, g (L σ₂ y)) - ∫ y in (-R)..R, g (L σ₁ y)) atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun R : ℝ ↦ 2 * (M * C * (σ₂ - σ₁)) * ((1 + R) ^ 2)⁻¹)
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun R hR ↦ by
        have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
          (L σ₁ (-R)) (L σ₂ R) ((((differentiable_id.mul_const (t : ℂ)).cexp.differentiableOn).mul
            (hdiff.mono hsub)).mono fun ζ hζ ↦ by
              have hm : ζ.re ∈ uIcc σ₁ σ₂ := by simpa [L] using hζ.1
              rwa [uIcc_of_le hle] at hm)
        simp only [L, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, zero_add,
          Complex.mul_im, smul_eq_mul] at hrect
        rw [show ‖(∫ y in (-R)..R, g (L σ₂ y)) - ∫ y in (-R)..R, g (L σ₁ y)‖ =
            ‖(∫ x in σ₁..σ₂, g (L x R)) - ∫ x in σ₁..σ₂, g (L x (-R))‖ by
          simpa only [norm_mul, Complex.norm_I, one_mul] using congrArg norm
            (by linear_combination hrect :
              Complex.I * ((∫ y in (-R)..R, g (L σ₂ y)) - ∫ y in (-R)..R, g (L σ₁ y)) = _)]
        exact (norm_sub_le _ _).trans (by
          linarith [hhoriz R hR R (abs_of_pos hR),
            hhoriz R hR (-R) (by rw [abs_neg, abs_of_pos hR])]))
      (by simpa using (Tendsto.inv_tendsto_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_left atTop 1 tendsto_id))).const_mul (2 * (M * C * (σ₂ - σ₁))))
  simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
  rw [← sub_eq_zero.mp (tendsto_nhds_unique ((intervalIntegral_tendsto_integral
      (hline σ₂ hle le_rfl) tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral (hline σ₁ le_rfl hle) tendsto_neg_atTop_atBot tendsto_id))
    hdiff_tend)]

/-- Real-part Cauchy strip line-shift invariance. -/
theorem bromwichStripReal_eq_of_le {F : ℂ → ℂ} {S : Set ℂ} (hdiff : DifferentiableOn ℂ F S)
    {σ₁ σ₂ C : ℝ} (hsub : {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂} ⊆ S) (hle : σ₁ ≤ σ₂) (hC : 0 ≤ C)
    (hb : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖F z‖ ≤ C / (1 + ‖z‖) ^ 2) (t : ℝ) :
    bromwichHalfPlaneReal σ₁ F t = bromwichHalfPlaneReal σ₂ F t := by
  rw [bromwichHalfPlaneReal_def, bromwichStrip_eq_of_le hdiff hsub hle hC hb t,
    ← bromwichHalfPlaneReal_def]

private lemma vertical_cubic_implies_quad {F : ℂ → ℂ} {C : ℝ}
    (hb : ∀ y : ℝ, ‖F ((y : ℂ) * Complex.I)‖ ≤ C / (1 + |y|) ^ 3) :
    0 ≤ C ∧ (∀ y : ℝ, ‖F ((y : ℂ) * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹) ∧
      (∀ y : ℝ, ‖((y : ℂ) * Complex.I) * F ((y : ℂ) * Complex.I)‖ ≤ C * (1 + y ^ 2)⁻¹) :=
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0)
  have h1 (y : ℝ) : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
  ⟨hC, fun y ↦ (hb y).trans ((div_le_div_of_nonneg_left hC (by positivity)
    (by nlinarith [abs_nonneg y, h1 y])).trans_eq (div_eq_mul_inv _ _)), fun y ↦ by
    rw [norm_mul, show ‖(y : ℂ) * Complex.I‖ = |y| by simp]
    exact ((mul_le_mul (show |y| ≤ 1 + |y| by linarith) (hb y) (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [(by positivity : (0 : ℝ) < 1 + |y|).ne'])).trans
      ((div_le_div_of_nonneg_left hC (by positivity) (h1 y)).trans_eq (div_eq_mul_inv _ _))⟩

/-- Continuity of `bromwichHalfPlane 0 F` under continuity and cubic decay on `Re z = 0`. -/
theorem continuous_bromwichZero_of_cubic_decay {F : ℂ → ℂ} {C : ℝ}
    (hcont : Continuous fun y : ℝ ↦ F ((y : ℂ) * Complex.I))
    (hb : ∀ y : ℝ, ‖F ((y : ℂ) * Complex.I)‖ ≤ C / (1 + |y|) ^ 3) :
    Continuous (bromwichHalfPlane 0 F) := by
  obtain ⟨_, hq, _⟩ := vertical_cubic_implies_quad hb
  rw [show bromwichHalfPlane 0 F = fun t : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ,
      Complex.exp (((0 : ℂ) + y * Complex.I) * t) * F ((0 : ℂ) + y * Complex.I) from
    funext fun _ ↦ by simp [bromwichHalfPlane_def, verticalLineIntegral_def] ]
  exact continuous_iff_continuousAt.mpr fun _ ↦ (continuousAt_of_dominated
    (bound := fun y : ℝ ↦ C * (1 + y ^ 2)⁻¹)
    (Eventually.of_forall fun t ↦ (vi0_of_quad hcont hq t).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦ by
      simpa [Complex.norm_exp] using hq y)
    (integrable_inv_one_add_sq.const_mul C)
    (Eventually.of_forall fun _ ↦ by fun_prop)).const_mul _

/-- Continuity of `bromwichHalfPlaneReal 0 F` under continuity and cubic decay on `Re z = 0`. -/
private theorem continuous_bromwichZeroReal_of_cubic_decay {F : ℂ → ℂ} {C : ℝ}
    (hcont : Continuous fun y : ℝ ↦ F ((y : ℂ) * Complex.I))
    (hb : ∀ y : ℝ, ‖F ((y : ℂ) * Complex.I)‖ ≤ C / (1 + |y|) ^ 3) :
    Continuous (bromwichHalfPlaneReal 0 F) :=
  Complex.continuous_re.comp (continuous_bromwichZero_of_cubic_decay hcont hb)

/-- Differentiation under `bromwichHalfPlane 0 F` under continuity and cubic decay on
`Re z = 0`. -/
theorem hasDerivAt_bromwichZero_of_cubic_decay {F : ℂ → ℂ} {C : ℝ}
    (hcont : Continuous fun y : ℝ ↦ F ((y : ℂ) * Complex.I))
    (hb : ∀ y : ℝ, ‖F ((y : ℂ) * Complex.I)‖ ≤ C / (1 + |y|) ^ 3) (t : ℝ) :
    HasDerivAt (bromwichHalfPlane 0 F) (bromwichHalfPlane 0 (fun z ↦ z * F z) t) t := by
  obtain ⟨_, hq, hqm⟩ := vertical_cubic_implies_quad hb
  let L (y : ℝ) : ℂ := (0 : ℂ) + y * Complex.I
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := fun s y ↦ Complex.exp (L y * s) * F (L y))
    (F' := fun s y ↦ Complex.exp (L y * s) * (L y * F (L y)))
    (bound := fun y : ℝ ↦ C * (1 + y ^ 2)⁻¹) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s ↦ (vi0_of_quad hcont hq s).aestronglyMeasurable)
    (vi0_of_quad hcont hq t) (vi0_of_quad (F := fun z ↦ z * F z)
      ((by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) * Complex.I).mul hcont)
      hqm t).aestronglyMeasurable
    (Eventually.of_forall fun y _ _ ↦ by simpa [L, Complex.norm_exp] using hqm y)
    (integrable_inv_one_add_sq.const_mul C) (Eventually.of_forall fun y s _ ↦
      ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (L y) :
        HasDerivAt (fun u : ℝ ↦ L y * u) (L y) s).cexp.mul_const (F (L y))).congr_deriv (by ring))
  simp only [bromwichHalfPlane_def, verticalLineIntegral_def]
  exact hdiff.2.const_mul (1 / (2 * (Real.pi : ℂ)))

/-- Real-part differentiation under `bromwichHalfPlaneReal 0 F` under continuity and cubic decay
on `Re z = 0`. -/
theorem hasDerivAt_bromwichZeroReal_of_cubic_decay {F : ℂ → ℂ} {C : ℝ}
    (hcont : Continuous fun y : ℝ ↦ F ((y : ℂ) * Complex.I))
    (hb : ∀ y : ℝ, ‖F ((y : ℂ) * Complex.I)‖ ≤ C / (1 + |y|) ^ 3) (t : ℝ) :
    HasDerivAt (bromwichHalfPlaneReal 0 F)
      (bromwichHalfPlaneReal 0 (fun z ↦ z * F z) t) t := by
  rw [show bromwichHalfPlaneReal 0 F = Complex.reCLM ∘ bromwichHalfPlane 0 F from
    funext fun _ ↦ bromwichHalfPlaneReal_def _ _ _, bromwichHalfPlaneReal_def]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_bromwichZero_of_cubic_decay hcont hb t)

end BromwichBasics

/-! ### 2. Matrix-Resolvent Remainder `resRem` and Fundamental Matrix `fundMat` -/

section FundamentalMatrix

private abbrev MatR (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev MatC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private noncomputable abbrev CharDet {n : ℕ} (A B : MatR n) (τ : ℝ) (s : ℂ) : ℂ :=
  characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s

/-- Characteristic resolvent matrix `R(s) = (sI - A - e^{-sτ} B)⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def resMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (s : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s)⁻¹

/-- Definitional unfolding of `resMat`. -/
theorem resMat_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (s : ℂ) :
    resMat A B τ s = (characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s)⁻¹ := by
  unfold resMat; rfl

/-- Entrywise evaluation of `resMat`. -/
@[simp, grind =]
theorem resMat_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (s : ℂ) (i j : Fin n) :
    resMat A B τ s i j =
      ((characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s)⁻¹) i j := by
  unfold resMat; rfl

private noncomputable def shiftMat {n : ℕ} (A B : MatR n) (τ : ℝ) (s : ℂ) : MatC n :=
  toComplexMatrix A + 1 + Complex.exp (-s * (τ : ℂ)) • toComplexMatrix B
private lemma charMatrix_eq_sub_shiftMat {n : ℕ} (A B : MatR n) (τ : ℝ) (s : ℂ) :
    characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s =
      (s + 1) • (1 : MatC n) - shiftMat A B τ s := by
  ext i j; simp only [characteristicMatrix_apply, shiftMat, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
private lemma charMatrix_mul_resMat {n : ℕ} (A B : MatR n) (τ : ℝ) {s : ℂ}
    (hs : CharDet A B τ s ≠ 0) :
    characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s * resMat A B τ s = 1 :=
  resMat_def A B τ s ▸ Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (characteristicDet_apply _ _ τ s ▸ hs))
private lemma resMat_mul_charMatrix {n : ℕ} (A B : MatR n) (τ : ℝ) {s : ℂ}
    (hs : CharDet A B τ s ≠ 0) :
    resMat A B τ s * characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s = 1 :=
  resMat_def A B τ s ▸ Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (characteristicDet_apply _ _ τ s ▸ hs))

/-- Second-order subtracted resolvent remainder
`(s + 1)⁻² R(s) (A + I + e^{-sτ} B)²`. -/
@[nolint defsWithUnderscore]
noncomputable def resRem {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (s : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (s + 1)⁻¹ ^ 2 • (resMat A B τ s * (shiftMat A B τ s) ^ 2)

/-- Definitional unfolding of `resRem`. -/
theorem resRem_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (s : ℂ) :
    resRem A B τ s = (s + 1)⁻¹ ^ 2 • (resMat A B τ s *
      (toComplexMatrix A + (1 : Matrix (Fin n) (Fin n) ℂ) +
        Complex.exp (-s * (τ : ℂ)) • toComplexMatrix B) ^ 2) := by
  unfold resRem shiftMat; rfl

/-- Entrywise evaluation of `resRem`. -/
@[simp, grind =]
theorem resRem_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (s : ℂ) (i j : Fin n) :
    resRem A B τ s i j = (s + 1)⁻¹ ^ 2 * ((resMat A B τ s *
      (toComplexMatrix A + (1 : Matrix (Fin n) (Fin n) ℂ) +
        Complex.exp (-s * (τ : ℂ)) • toComplexMatrix B) ^ 2 :
      Matrix (Fin n) (Fin n) ℂ) i j) := by
  rw [resRem_def, Matrix.smul_apply, smul_eq_mul]

/-- Left characteristic-matrix identity for `resRem`. -/
theorem charMatrix_mul_resRem {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) {s : ℂ}
    (hs : characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s ≠ 0) :
    characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s * resRem A B τ s =
      (s + 1)⁻¹ ^ 2 •
        (toComplexMatrix A + 1 + Complex.exp (-s * (τ : ℂ)) • toComplexMatrix B) ^ 2 := by
  rw [resRem_def, Matrix.mul_smul, ← mul_assoc, charMatrix_mul_resMat A B τ hs, one_mul]

/-- Right characteristic-matrix identity for `resRem`. -/
theorem resRem_mul_charMatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) {s : ℂ}
    (hs : characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s ≠ 0) :
    resRem A B τ s * characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s =
      (s + 1)⁻¹ ^ 2 •
        (toComplexMatrix A + 1 + Complex.exp (-s * (τ : ℂ)) • toComplexMatrix B) ^ 2 := by
  let M := characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s
  let N := shiftMat A B τ s
  have hMN : M * N = N * M := by
    rw [show M = (s + 1) • (1 : MatC n) - N from charMatrix_eq_sub_shiftMat A B τ s,
      sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hcomm : Commute (resMat A B τ s) N := calc
    resMat A B τ s * N = resMat A B τ s * (N * (M * resMat A B τ s)) := by
        rw [charMatrix_mul_resMat A B τ hs, mul_one]
    _ = ((resMat A B τ s * M) * N) * resMat A B τ s := by
        rw [← mul_assoc N M, ← hMN]; simp only [mul_assoc]
    _ = N * resMat A B τ s := by rw [resMat_mul_charMatrix A B τ hs, one_mul]
  rw [resRem, Matrix.smul_mul, (hcomm.pow_right 2).eq, mul_assoc,
    resMat_mul_charMatrix A B τ hs, mul_one]; rfl

/-- Second-order resolvent decomposition away from `s = -1` and characteristic roots. -/
theorem resMat_eq_decomp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) {s : ℂ}
    (hs : characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s ≠ 0) (hs1 : s ≠ -1)
    (i j : Fin n) :
    resMat A B τ s i j =
      (if i = j then (s + 1)⁻¹ else 0) + (s + 1)⁻¹ ^ 2 *
        ((toComplexMatrix A + 1) i j + Complex.exp (-s * (τ : ℂ)) * toComplexMatrix B i j) +
        resRem A B τ s i j := by
  have hs1_ne : s + 1 ≠ 0 := fun h0 ↦ hs1 (by linear_combination h0)
  let N := shiftMat A B τ s
  have hmul : characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ s *
      ((s + 1)⁻¹ • (1 : MatC n) + (s + 1)⁻¹ ^ 2 • N) = 1 - (s + 1)⁻¹ ^ 2 • N ^ 2 := by
    rw [charMatrix_eq_sub_shiftMat, sub_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.smul_mul,
      one_mul, one_mul, Matrix.mul_smul, Matrix.mul_smul, mul_one, smul_smul, smul_smul,
      mul_inv_cancel₀ hs1_ne, one_smul,
      show (s + 1) * (s + 1)⁻¹ ^ 2 = (s + 1)⁻¹ by field_simp [hs1_ne], ← sq]; abel
  have hid := congrArg (resMat A B τ s * ·) hmul
  rw [← mul_assoc, resMat_mul_charMatrix A B τ hs, one_mul, mul_sub, mul_one, Matrix.mul_smul]
    at hid
  have hij := congrFun (congrFun (eq_add_of_sub_eq hid.symm :
    resMat A B τ s = (s + 1)⁻¹ • (1 : MatC n) + (s + 1)⁻¹ ^ 2 • N + resRem A B τ s) i) j
  simp only [N, shiftMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    at hij
  rw [hij]; by_cases h : i = j <;> simp [h]

/-- Schwarz conjugate symmetry of `resRem`. -/
theorem resRem_conj {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (z : ℂ) (i j : Fin n) :
    resRem A B τ (star z) i j = star (resRem A B τ z i j) := by
  set φ := starRingEnd ℂ; set M := characteristicMatrix (toComplexMatrix A) (toComplexMatrix B) τ z
  have hsh : shiftMat A B τ (star z) = (shiftMat A B τ z).map φ := by
    ext a b; by_cases hab : a = b <;> simp [shiftMat, hab, ← Complex.exp_conj, φ]
  have hres : resMat A B τ (star z) = (resMat A B τ z).map φ := by
    rw [resMat_def, resMat_def, characteristicMatrix_conj, show M.map star = M.map φ from rfl]
    ext a b; simp only [Matrix.inv_def, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv, show (M.map φ).det = φ M.det by
        simpa [RingHom.mapMatrix_apply] using (RingHom.map_det φ M).symm,
      show (M.map φ).adjugate = M.adjugate.map φ by
        simpa [RingHom.mapMatrix_apply] using (φ.map_adjugate M).symm, map_mul, map_inv₀]; rfl
  have hmul : (resMat A B τ (star z) * shiftMat A B τ (star z) ^ 2) i j =
      ((resMat A B τ z * shiftMat A B τ z ^ 2).map φ) i j := by
    rw [hres, hsh, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, ← map_pow, ← map_mul]
  simp only [resRem, Matrix.smul_apply, smul_eq_mul, hmul, Matrix.map_apply]
  change (φ z + 1)⁻¹ ^ 2 * φ _ = φ (_ * _); simp [φ]

private theorem differentiableAt_resRem_entry {n : ℕ} (A B : MatR n) (τ : ℝ) {s : ℂ}
    (hs : CharDet A B τ s ≠ 0) (hs1 : s ≠ -1) (i j : Fin n) :
    DifferentiableAt ℂ (fun z ↦ resRem A B τ z i j) s := by
  have hN a b : Differentiable ℂ (fun z ↦ shiftMat A B τ z a b) := by
    simp only [shiftMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hR k : DifferentiableAt ℂ (fun z ↦ resMat A B τ z i k) s := by
    simpa only [resMat_def] using
      differentiableAt_charMatrix_inv_entry (toComplexMatrix A) (toComplexMatrix B) τ hs i k
  rw [show (fun z ↦ resRem A B τ z i j) =
      fun z ↦ (z + 1)⁻¹ ^ 2 * ∑ k : Fin n, resMat A B τ z i k * (shiftMat A B τ z ^ 2) k j from
    funext fun _ ↦ by simp only [resRem, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] ]
  refine (((differentiableAt_id.add_const (1 : ℂ)).inv fun h0 ↦
      hs1 (by rw [id] at h0; linear_combination h0)).pow 2).mul
    (DifferentiableAt.fun_sum fun k _ ↦ (hR k).mul (by
      simp only [sq, Matrix.mul_apply]
      exact (Differentiable.fun_sum fun l _ ↦ (hN k l).mul (hN l j)) s))
private lemma sum_mat_nonneg {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, f i j :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _
private lemma entry_le_sum_mat {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (i j : Fin n) : f i j ≤ ∑ a : Fin n, ∑ b : Fin n, f a b :=
  (Finset.single_le_sum (fun b _ ↦ hf i b) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf a b) (Finset.mem_univ i))
private lemma norm_mul_entry_le {n : ℕ} (X Y : MatC n) {Mx My : ℝ} (hMx : 0 ≤ Mx)
    {i j : Fin n} (hX : ∀ k, ‖X i k‖ ≤ Mx) (hY : ∀ k, ‖Y k j‖ ≤ My) :
    ‖(X * Y) i j‖ ≤ (n : ℝ) * (Mx * My) := by
  rw [Matrix.mul_apply]; exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ Mx * My)
    fun k _ ↦ (norm_mul _ _).trans_le (mul_le_mul (hX k) (hY k) (norm_nonneg _) hMx)).trans_eq
    (by simp)
private noncomputable def resRemConst {n : ℕ} (A B : MatR n) (τ σ₁ C : ℝ) : ℝ :=
  (2 / (σ₁ + 1) + 1) ^ 2 * (n : ℝ) * C *
    ((n : ℝ) * (1 + ∑ a : Fin n, ∑ b : Fin n, (|A a b| + |B a b| * Real.exp (-σ₁ * τ))) ^ 2)
private lemma resRemConst_nonneg {n : ℕ} (A B : MatR n) (τ σ₁ : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ resRemConst A B τ σ₁ C := by unfold resRemConst; positivity
private theorem norm_resRem_entry_le_of_bound {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 ≤ τ)
    {σ₁ C : ℝ} (hσ₁ : -1 < σ₁) (hC : 0 ≤ C) {s : ℂ} (hs : σ₁ ≤ s.re)
    (hb : ∀ a b : Fin n, ‖resMat A B τ s a b‖ ≤ C / (1 + ‖s‖)) (i j : Fin n) :
    ‖resRem A B τ s i j‖ ≤ resRemConst A B τ σ₁ C / (1 + ‖s‖) ^ 3 := by
  let M := 1 + ∑ a : Fin n, ∑ b : Fin n, (|A a b| + |B a b| * Real.exp (-σ₁ * τ))
  have hM : 0 ≤ M := add_nonneg zero_le_one (sum_mat_nonneg _ fun _ _ ↦ by positivity)
  have hN_le a b : ‖shiftMat A B τ s a b‖ ≤ M := by
    have h1 : ‖(1 : MatC n) a b‖ ≤ 1 := by by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hexp : ‖Complex.exp (-s * (τ : ℂ))‖ ≤ Real.exp (-σ₁ * τ) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hAB := entry_le_sum_mat (fun x y ↦ |A x y| + |B x y| * Real.exp (-σ₁ * τ))
      (fun _ _ ↦ by positivity) a b
    simp only [shiftMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, toComplexMatrix_apply]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_mul _ _).le).trans ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right hexp (abs_nonneg (B a b))]
  have hN2 k : ‖(shiftMat A B τ s ^ 2) k j‖ ≤ (n : ℝ) * M ^ 2 := by
    rw [sq]; exact (norm_mul_entry_le _ _ hM (fun _ ↦ hN_le k _) (fun _ ↦ hN_le _ j)).trans_eq
      (by ring)
  have hprod : ‖(resMat A B τ s * (shiftMat A B τ s) ^ 2) i j‖ ≤
      ((n : ℝ) * C * ((n : ℝ) * M ^ 2)) / (1 + ‖s‖) :=
    (norm_mul_entry_le _ _ (by positivity) (hb i) hN2).trans_eq (by ring)
  have hsc : ‖(s + 1)⁻¹ ^ 2‖ ≤ (2 / (σ₁ + 1) + 1) ^ 2 / (1 + ‖s‖) ^ 2 := ((norm_pow _ 2).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_inv_add_one_le hσ₁ hs).2 2)).trans_eq (div_pow _ _ 2)
  change ‖(s + 1)⁻¹ ^ 2 * (resMat A B τ s * (shiftMat A B τ s) ^ 2) i j‖ ≤ _
  rw [norm_mul, resRemConst]
  exact (mul_le_mul hsc hprod (norm_nonneg _) (by positivity)).trans_eq
    (by rw [div_mul_div_comm, ← pow_succ]; ring)

/-- In the stable case (all characteristic roots satisfy `s.re < 0`), there exists `α₁ ∈ (0, 1)`
such that every entry `s ↦ resRem A B τ s i j` satisfies `HasHalfPlaneDecay (-α₁) 1`. -/
theorem hasHalfPlaneDecay_resRem_of_stable {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      s.re < 0) :
    ∃ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ i j : Fin n,
      HasHalfPlaneDecay (-α₁) 1 (fun s ↦ resRem A B τ s i j) := by
  obtain ⟨α₁, hα₁, C, hC, hdet, hbound⟩ :=
    exists_stable_resolvent_bound (toComplexMatrix A) (toComplexMatrix B) hτ hroots
  refine ⟨α₁, hα₁, fun i j ↦ hasHalfPlaneDecay_iff.mpr ⟨fun s hs ↦ ?_, fun σ₁ hσ₁ ↦ ?_⟩⟩
  · have hs1 : s ≠ -1 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; have : -α₁ < s.re := hs; linarith [hα₁.2]
    exact (differentiableAt_resRem_entry A B τ (hdet s hs.le) hs1 i j).differentiableWithinAt
  · exact ⟨resRemConst A B τ σ₁ C, resRemConst_nonneg A B τ σ₁ hC.le, fun s hs ↦ by
      simpa only [show (1 + 2 : ℕ) = 3 by rfl] using norm_resRem_entry_le_of_bound A B hτ.le
        (by linarith [hα₁.2]) hC.le hs (fun a b ↦ hbound s (by linarith) a b) i j⟩

private noncomputable def resRemBromwichMat {n : ℕ} (A B : MatR n) (τ u : ℝ) : MatR n :=
  Matrix.of fun i j ↦ bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) u
private noncomputable def smoothExplicit {n : ℕ} (A B : MatR n) (τ u : ℝ) : MatR n :=
  (Real.exp (-u) + u * Real.exp (-u)) • (1 : MatR n) +
    (u * Real.exp (-u)) • A + (max (u - τ) 0 * Real.exp (-(u - τ))) • B
private noncomputable def explicitKernel {n : ℕ} (A B : MatR n) (τ u : ℝ) : MatR n :=
  if u < 0 then 0 else smoothExplicit A B τ u
private lemma explicitKernel_neg {n : ℕ} (A B : MatR n) (τ : ℝ) {u : ℝ} (hu : u < 0) :
    explicitKernel A B τ u = 0 := by rw [explicitKernel, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
private lemma explicitKernel_nonneg {n : ℕ} (A B : MatR n) (τ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    explicitKernel A B τ u = smoothExplicit A B τ u := by
  rw [explicitKernel, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)]
private lemma delay_term_eq_max (τ t : ℝ) :
    (if τ < t then (t - τ) * Real.exp (-(t - τ)) else 0) =
      max (t - τ) 0 * Real.exp (-(t - τ)) := by
  split_ifs with h <;> [rw [max_eq_left (sub_nonneg.mpr h.le)];
    rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)), zero_mul] ]
private lemma continuous_smoothExplicit {n : ℕ} (A B : MatR n) (τ : ℝ) :
    Continuous (smoothExplicit A B τ) := continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
  simp only [smoothExplicit, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
private lemma smoothExplicit_zero {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 < τ) :
    smoothExplicit A B τ 0 = 1 := by
  rw [smoothExplicit, max_eq_right (by linarith : 0 - τ ≤ 0)]; simp

/-- Fundamental matrix $\Phi(t)$ for $x'(t) = A x(t) + B x(t - \tau)$, zero for $t < 0$. -/
@[nolint defsWithUnderscore]
noncomputable def fundMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if t < 0 then 0 else (Real.exp (-t) + t * Real.exp (-t)) • (1 : MatR n) +
    (t * Real.exp (-t)) • A + (if τ < t then (t - τ) * Real.exp (-(t - τ)) else 0) • B +
    Matrix.of (fun i j ↦ bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) t)

/-- Definitional unfolding of `fundMat`. -/
theorem fundMat_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ t : ℝ) :
    fundMat A B τ t = if t < 0 then 0 else
      (Real.exp (-t) + t * Real.exp (-t)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (t * Real.exp (-t)) • A + (if τ < t then (t - τ) * Real.exp (-(t - τ)) else 0) • B +
        Matrix.of (fun i j ↦ bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) t) := by
  unfold fundMat; rfl

/-- Entrywise evaluation of `fundMat`. -/
@[simp, grind =]
theorem fundMat_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ t : ℝ) (i j : Fin n) :
    fundMat A B τ t i j = if t < 0 then 0 else
      (Real.exp (-t) + t * Real.exp (-t)) * (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        (t * Real.exp (-t)) * A i j +
        (if τ < t then (t - τ) * Real.exp (-(t - τ)) else 0) * B i j +
        bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) t := by
  rw [fundMat_def]; split_ifs <;> simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Causal vanishing of `fundMat` for `t < 0`. -/
theorem fundMat_of_neg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) {t : ℝ} (ht : t < 0) :
    fundMat A B τ t = 0 := by rw [fundMat_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Nonnegative-time expansion of `fundMat` for `0 ≤ t`. -/
theorem fundMat_of_nonneg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fundMat A B τ t =
      (Real.exp (-t) + t * Real.exp (-t)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (t * Real.exp (-t)) • A + (if τ < t then (t - τ) * Real.exp (-(t - τ)) else 0) • B +
        Matrix.of (fun i j ↦ bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) t) := by
  rw [fundMat_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]

private lemma resRemBromwichMat_eq_zero_of_nonpos {n : ℕ} (A B : MatR n) {τ α₁ t : ℝ}
    (hα₁ : 0 < α₁)
    (hdec : ∀ i j : Fin n, HasHalfPlaneDecay (-α₁) 1 (fun s ↦ resRem A B τ s i j))
    (ht : t ≤ 0) : resRemBromwichMat A B τ t = 0 := by
  ext i j; simpa [resRemBromwichMat] using bromwichHalfPlaneReal_eq_zero_of_nonpos
    ((hdec i j).mono_order (Nat.zero_le 1)) (neg_lt_zero.mpr hα₁) ht
private lemma fundMat_eq_explicit_add_G {n : ℕ} (A B : MatR n) {τ α₁ : ℝ} (hα₁ : 0 < α₁)
    (hdec : ∀ i j : Fin n, HasHalfPlaneDecay (-α₁) 1 (fun s ↦ resRem A B τ s i j)) (t : ℝ) :
    fundMat A B τ t = explicitKernel A B τ t + resRemBromwichMat A B τ t := by
  by_cases ht : t < 0
  · rw [fundMat_of_neg A B τ ht, explicitKernel_neg A B τ ht,
      resRemBromwichMat_eq_zero_of_nonpos A B hα₁ hdec ht.le, zero_add]
  · rw [fundMat_of_nonneg A B τ (not_lt.mp ht), explicitKernel_nonneg A B τ (not_lt.mp ht),
      smoothExplicit, ← delay_term_eq_max]; rfl

/-- Initial jump value `fundMat A B τ 0 = 1` in the stable case. -/
theorem fundMat_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      s.re < 0) : fundMat A B τ 0 = 1 := by
  obtain ⟨α₁, hα₁, hdec⟩ := hasHalfPlaneDecay_resRem_of_stable A B hτ hroots
  rw [fundMat_eq_explicit_add_G A B hα₁.1 hdec 0, explicitKernel_nonneg A B τ le_rfl,
    smoothExplicit_zero A B hτ, resRemBromwichMat_eq_zero_of_nonpos A B hα₁.1 hdec le_rfl, add_zero]

/-- Continuity of `fundMat A B τ` on `[0, ∞)` in the stable case. -/
theorem continuousOn_fundMat_Ici {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      s.re < 0) : ContinuousOn (fundMat A B τ) (Ici 0) := by
  obtain ⟨α₁, hα₁, hdec⟩ := hasHalfPlaneDecay_resRem_of_stable A B hτ hroots
  have hG : Continuous (resRemBromwichMat A B τ) := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_bromwichHalfPlaneReal ((hdec i j).mono_order (Nat.zero_le 1)) (neg_lt_zero.mpr hα₁.1)
  refine ((continuous_smoothExplicit A B τ).add hG).continuousOn.congr fun t ht ↦ ?_
  rw [fundMat_eq_explicit_add_G A B hα₁.1 hdec t, explicitKernel_nonneg A B τ ht]; rfl

/-- Continuity of `fundMat A B τ` at every `t > 0` (including `t = τ`) in the stable case. -/
theorem continuousAt_fundMat_of_pos {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      s.re < 0) {t : ℝ} (ht : 0 < t) : ContinuousAt (fundMat A B τ) t :=
  (continuousOn_fundMat_Ici A B hτ hroots).continuousAt (Ici_mem_nhds ht)

private theorem norm_toEuclideanLin_le {n : ℕ} (X : MatR n) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ i j : Fin n, |X i j| ≤ M) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin X v‖ ≤ (n : ℝ) ^ 2 * M * ‖v‖ := by
  have hcoord i : ‖(Matrix.toEuclideanLin X v) i‖ ≤ (n : ℝ) * M * ‖v‖ := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]; change ‖∑ j : Fin n, X i j * v j‖ ≤ _
    rw [Real.norm_eq_abs]; exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
      (g := fun _ ↦ M * ‖v‖) fun j _ ↦ (abs_mul _ _).trans_le (mul_le_mul (hX i j)
        (Real.norm_eq_abs (v j) ▸ PiLp.norm_apply_le v j) (abs_nonneg _) hM)).trans_eq
      (by simp; ring)
  have hn : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    rcases n with _ | n; · norm_num
    · exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) (by norm_num)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ((by ring : (n : ℝ) * ((n : ℝ) * M * ‖v‖) ^ 2 = (n : ℝ) ^ 3 * (M ^ 2 * ‖v‖ ^ 2)).trans_le
    (mul_le_mul_of_nonneg_right hn (by positivity))).trans_eq (by ring)
private lemma norm_toEuclideanLin_le_add_one {n : ℕ} (X : MatR n) {M s : ℝ} (hM : 0 ≤ M)
    (hs : 0 ≤ s) (hX : ∀ i j, |X i j| ≤ M * s) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin X v‖ ≤ ((n : ℝ) ^ 2 * M + 1) * s * ‖v‖ :=
  (norm_toEuclideanLin_le X (mul_nonneg hM hs) hX v).trans
    (by nlinarith [mul_nonneg hs (norm_nonneg v)])
private lemma explicitKernel_entry_le {n : ℕ} (A B : MatR n) {τ ω₀ : ℝ} (hω₀ : ω₀ ≤ 1 / 2)
    {u : ℝ} (hu : 0 ≤ u) (i j : Fin n) :
    |explicitKernel A B τ u i j| ≤ (3 + 2 * (∑ a, ∑ b, |A a b|) +
      2 * Real.exp (ω₀ * τ) * (∑ a, ∑ b, |B a b|)) * Real.exp (-ω₀ * u) := by
  rw [explicitKernel_nonneg A B τ hu]
  simp only [smoothExplicit, ← delay_term_eq_max, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : |(1 : MatR n) i j| ≤ 1 := by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hp : 0 ≤ Real.exp (-u) + u * Real.exp (-u) := by positivity
  have ht1 : |(Real.exp (-u) + u * Real.exp (-u)) * (1 : MatR n) i j| ≤ 3 * Real.exp (-ω₀ * u) := by
    rw [abs_mul, abs_of_nonneg hp]
    linarith [mul_le_of_le_one_right hp h1, Real.exp_le_exp.mpr (by nlinarith : -u ≤ -ω₀ * u),
      mul_exp_neg_le_exp_half hu hω₀]
  have ht2 : |(u * Real.exp (-u)) * A i j| ≤ 2 * (∑ a, ∑ b, |A a b|) * Real.exp (-ω₀ * u) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hu (Real.exp_pos _).le)]
    exact (mul_le_mul (mul_exp_neg_le_exp_half hu hω₀) (entry_le_sum_mat (fun a b ↦ |A a b|)
      (fun _ _ ↦ abs_nonneg _) i j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hdel : |if τ < u then (u - τ) * Real.exp (-(u - τ)) else 0| ≤
      2 * Real.exp (ω₀ * τ) * Real.exp (-ω₀ * u) := by
    split_ifs with hτu
    · rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hτu.le) (Real.exp_pos _).le)]
      exact (mul_exp_neg_le_exp_half (sub_nonneg.mpr hτu.le) hω₀).trans_eq (by
        rw [show -ω₀ * (u - τ) = ω₀ * τ + (-ω₀ * u) by ring, Real.exp_add, mul_assoc])
    · simp only [abs_zero]; positivity
  have ht3 : |(if τ < u then (u - τ) * Real.exp (-(u - τ)) else 0) * B i j| ≤
      2 * Real.exp (ω₀ * τ) * (∑ a, ∑ b, |B a b|) * Real.exp (-ω₀ * u) := by
    rw [abs_mul]; exact (mul_le_mul hdel (entry_le_sum_mat (fun a b ↦ |B a b|)
      (fun _ _ ↦ abs_nonneg _) i j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) ht3).trans (by linarith))

/-- Exponential decay of the fundamental matrix `fundMat A B τ` on `[0, ∞)` in the stable case. -/
theorem norm_fundMat_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      s.re < 0) :
    ∃ M₀ > (0 : ℝ), ∃ ω₀ > (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (fundMat A B τ t) v‖ ≤ M₀ * Real.exp (-ω₀ * t) * ‖v‖ := by
  obtain ⟨α₁, hα₁, hdec⟩ := hasHalfPlaneDecay_resRem_of_stable A B hτ hroots
  let ω₀ := α₁ / 2; have hω₀ : 0 < ω₀ := by dsimp [ω₀]; linarith [hα₁.1]
  have hbr i j : ∃ Cij ≥ 0, ∀ t : ℝ,
      |bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) t| ≤
        (Cij / 2) * Real.exp (-ω₀ * t) :=
    let h0 := (hdec i j).mono_order (Nat.zero_le 1)
    let ⟨Cij, hCij, hb⟩ := h0.bound (show -α₁ < -ω₀ by dsimp [ω₀]; linarith [hα₁.1])
    ⟨Cij, hCij, fun t ↦ (Complex.abs_re_le_norm _).trans (norm_bromwichHalfPlane_le h0
      (neg_lt_zero.mpr hα₁.1) (by dsimp [ω₀]; linarith [hα₁.1]) hCij hb t)⟩
  choose Cfn hCfn_nonneg hCfn_bound using hbr
  let M := (3 + 2 * (∑ a, ∑ b, |A a b|) + 2 * Real.exp (ω₀ * τ) * (∑ a, ∑ b, |B a b|)) +
    (∑ i : Fin n, ∑ j : Fin n, Cfn i j) / 2
  have hM : 0 ≤ M := by
    have _ := sum_mat_nonneg Cfn hCfn_nonneg; have _ := sum_mat_nonneg (fun a b ↦ |A a b|)
      fun _ _ ↦ abs_nonneg _; have _ := sum_mat_nonneg (fun a b ↦ |B a b|) fun _ _ ↦ abs_nonneg _
    dsimp [M]; positivity
  refine ⟨(n : ℝ) ^ 2 * M + 1, by positivity, ω₀, hω₀, fun t ht v ↦
    norm_toEuclideanLin_le_add_one _ hM (Real.exp_pos _).le (fun i j ↦ ?_) v⟩
  rw [fundMat_eq_explicit_add_G A B hα₁.1 hdec t, Matrix.add_apply]
  have h1 := explicitKernel_entry_le A B (τ := τ) (ω₀ := ω₀)
    (by dsimp [ω₀]; linarith [hα₁.2]) ht i j
  have h2 : |resRemBromwichMat A B τ t i j| ≤ ((∑ a, ∑ b, Cfn a b) / 2) * Real.exp (-ω₀ * t) :=
    (hCfn_bound i j t).trans (mul_le_mul_of_nonneg_right
      (by linarith [entry_le_sum_mat Cfn hCfn_nonneg i j]) (Real.exp_pos _).le)
  exact (abs_add_le _ _).trans (by dsimp [M]; linarith)

private noncomputable def shiftMatSqBromwich {n : ℕ} (A B : MatR n) (τ u : ℝ) : MatR n :=
  Matrix.of fun i j ↦
    bromwichHalfPlaneReal 0 (fun s ↦ ((s + 1)⁻¹ ^ 2 • (shiftMat A B τ s) ^ 2) i j) u
private lemma toComplexMatrix_mul {n : ℕ} (X Y : MatR n) :
    toComplexMatrix (X * Y) = toComplexMatrix X * toComplexMatrix Y := by
  ext i j; simp [toComplexMatrix_apply, Matrix.mul_apply]
private lemma shiftMatSq_entry_decomp {n : ℕ} (A B : MatR n) (τ : ℝ) (i j : Fin n) :
    (fun s : ℂ ↦ ((s + 1)⁻¹ ^ 2 • (shiftMat A B τ s) ^ 2) i j) = fun s ↦
      ((((A + 1 : MatR n) ^ 2 : MatR n) i j : ℝ) : ℂ) * (s + 1)⁻¹ ^ 2 +
        ((((A + 1 : MatR n) * B + B * (A + 1 : MatR n)) i j : ℝ) : ℂ) *
          (Complex.exp (-s * (τ : ℂ)) * (s + 1)⁻¹ ^ 2) +
        (((B ^ 2 : MatR n) i j : ℝ) : ℂ) *
          (Complex.exp (-s * ((2 * τ : ℝ) : ℂ)) * (s + 1)⁻¹ ^ 2) := by
  ext s; set e := Complex.exp (-s * (τ : ℂ))
  have hsh : shiftMat A B τ s = toComplexMatrix (A + 1) + e • toComplexMatrix B := by
    ext a b; by_cases h : a = b <;> simp [shiftMat, e, h]
  have he2 : e * e = Complex.exp (-s * ((2 * τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsq : (shiftMat A B τ s) ^ 2 = toComplexMatrix (A + 1) * toComplexMatrix (A + 1) +
      e • (toComplexMatrix (A + 1) * toComplexMatrix B +
        toComplexMatrix B * toComplexMatrix (A + 1)) +
      (e * e) • (toComplexMatrix B * toComplexMatrix B) := by
    rw [hsh, sq, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, smul_add]; abel
  rw [Matrix.smul_apply, smul_eq_mul, hsq]
  simp only [← toComplexMatrix_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    toComplexMatrix_apply, he2, sq]; push_cast; ring
private lemma hasHalfPlaneDecay_shiftMatSq_entry {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 ≤ τ)
    (i j : Fin n) :
    HasHalfPlaneDecay (-1) 0 (fun s ↦ ((s + 1)⁻¹ ^ 2 • (shiftMat A B τ s) ^ 2) i j) := by
  have hdec := hasHalfPlaneDecay_inv_add_one_pow (m := 0) (k := 2) le_rfl
  rw [shiftMatSq_entry_decomp A B τ i j]
  exact ((hdec.const_mul _).add ((hasHalfPlaneDecay_cexp_neg_mul hdec hτ).const_mul _)).add
    ((hasHalfPlaneDecay_cexp_neg_mul hdec (d := 2 * τ) (by positivity)).const_mul _)
private theorem shiftMatSqBromwich_apply {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) :
    shiftMatSqBromwich A B τ u = (if 0 < u then u * Real.exp (-u) else 0) • (A + 1) ^ 2 +
      (if τ < u then (u - τ) * Real.exp (-(u - τ)) else 0) • ((A + 1) * B + B * (A + 1)) +
      (if 2 * τ < u then (u - 2 * τ) * Real.exp (-(u - 2 * τ)) else 0) • (B ^ 2) := by
  ext i j
  have h0 := hasHalfPlaneDecay_inv_add_one_pow (m := 0) (k := 2) le_rfl
  have h1 := hasHalfPlaneDecay_cexp_neg_mul h0 hτ
  have h2 := hasHalfPlaneDecay_cexp_neg_mul h0 (d := 2 * τ) (by positivity)
  rw [shiftMatSqBromwich, Matrix.of_apply, shiftMatSq_entry_decomp,
    bromwichHalfPlaneReal_add u ((h0.const_mul _).add (h1.const_mul _)) (h2.const_mul _)
      (by norm_num), bromwichHalfPlaneReal_add u (h0.const_mul _) (h1.const_mul _) (by norm_num),
    bromwichHalfPlaneReal_ofReal_mul, bromwichHalfPlaneReal_ofReal_mul,
    bromwichHalfPlaneReal_ofReal_mul, bromwichHalfPlaneReal_inv_add_one_sq (by norm_num) u,
    bromwichHalfPlaneReal_cexp_neg_mul, bromwichHalfPlaneReal_inv_add_one_sq (by norm_num) _,
    bromwichHalfPlaneReal_cexp_neg_mul, bromwichHalfPlaneReal_inv_add_one_sq (by norm_num) _]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sub_pos]; ring
private lemma hasDerivAt_exp_neg_sub_mul (c u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (w - c) * Real.exp (-(w - c)))
      (Real.exp (-(u - c)) - (u - c) * Real.exp (-(u - c))) u :=
  let h1 : HasDerivAt (fun w : ℝ ↦ w - c) 1 u := (hasDerivAt_id u).sub_const c
  (h1.mul h1.neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
private lemma explicit_deriv_eq_both {n : ℕ} (A B : MatR n) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t)
    (ht_ne : t ≠ τ) :
    let hB' : ℝ := if τ < t then Real.exp (-(t - τ)) - (t - τ) * Real.exp (-(t - τ)) else 0
    let lhs := (-t * Real.exp (-t)) • (1 : MatR n) +
        (Real.exp (-t) - t * Real.exp (-t)) • A + hB' • B + shiftMatSqBromwich A B τ t
    lhs = explicitKernel A B τ t * A + explicitKernel A B τ (t - τ) * B ∧
      lhs = A * explicitKernel A B τ t + B * explicitKernel A B τ (t - τ) := by
  intro hB' lhs; let hB (u : ℝ) : ℝ := if τ < u then (u - τ) * Real.exp (-(u - τ)) else 0
  have hE_t : explicitKernel A B τ t = (Real.exp (-t) + t * Real.exp (-t)) • (1 : MatR n) +
      (t * Real.exp (-t)) • A + hB t • B := by
    rw [explicitKernel_nonneg A B τ ht.le, smoothExplicit, ← delay_term_eq_max]
  have hE_tτ : explicitKernel A B τ (t - τ) =
      (if τ < t then Real.exp (-(t - τ)) + (t - τ) * Real.exp (-(t - τ)) else 0) • (1 : MatR n) +
        hB t • A + (if 2 * τ < t then (t - 2 * τ) * Real.exp (-(t - 2 * τ)) else 0) • B := by
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · rw [explicitKernel_neg A B τ (sub_neg.mpr hlt)]
      simp [hB, not_lt.mpr hlt.le, show ¬ 2 * τ < t by linarith]
    · rw [explicitKernel_nonneg A B τ (sub_pos.mpr hgt).le, smoothExplicit, ← delay_term_eq_max]
      simp [hgt, hB, show t - τ - τ = t - 2 * τ by ring,
        show (τ < t - τ) ↔ (2 * τ < t) by constructor <;> intro h <;> linarith]
  dsimp only [lhs]; rw [shiftMatSqBromwich_apply A B hτ.le t, sq, sq, hE_t, hE_tτ]
  simp only [ht, ↓reduceIte]; constructor <;> {
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_add,
      hB, hB']
    ext _ _; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring }
private lemma resRem_vertical_cubic_of_bound {n : ℕ} (A B : MatR n) {τ C : ℝ} (hτ : 0 ≤ τ)
    (hC : 0 ≤ C) (hdet : ∀ y : ℝ, CharDet A B τ ((y : ℂ) * Complex.I) ≠ 0)
    (hb : ∀ (y : ℝ) (a b : Fin n),
      ‖resMat A B τ ((y : ℂ) * Complex.I) a b‖ ≤ C / (1 + ‖(y : ℂ) * Complex.I‖)) :
    ∀ i j : Fin n, Continuous (fun y : ℝ ↦ resRem A B τ ((y : ℂ) * Complex.I) i j) ∧
      ∀ y : ℝ, ‖resRem A B τ ((y : ℂ) * Complex.I) i j‖ ≤
        resRemConst A B τ 0 C / (1 + |y|) ^ 3 := fun i j ↦
  ⟨continuous_iff_continuousAt.mpr fun y ↦ (differentiableAt_resRem_entry A B τ (hdet y)
      (fun h0 ↦ by have := congrArg Complex.re h0; simp at this) i j).continuousAt.comp
      (f := fun x : ℝ ↦ (x : ℂ) * Complex.I)
      (Complex.continuous_ofReal.mul_const Complex.I).continuousAt,
   fun y ↦ by
     simpa only [show ‖(y : ℂ) * Complex.I‖ = |y| by simp] using
       norm_resRem_entry_le_of_bound A B hτ (by norm_num : (-1 : ℝ) < 0)
         hC (by simp : (0 : ℝ) ≤ ((y : ℂ) * Complex.I).re) (hb y) i j⟩
private abbrev VI0 (F : ℂ → ℂ) (t : ℝ) : Prop :=
  Complex.VerticalIntegrable (fun s ↦ Complex.exp (s * t) * F s) 0
private lemma verticalLineIntegral_sum {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℂ → ℂ)
    (hf : ∀ k ∈ s, Complex.VerticalIntegrable (f k) a) :
    verticalLineIntegral a (fun z ↦ ∑ k ∈ s, f k z) = ∑ k ∈ s, verticalLineIntegral a (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hf' : ∀ i ∈ s, Complex.VerticalIntegrable (f i) a := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have h1 : (fun z ↦ ∑ i ∈ insert k s, f i z) = fun z ↦ f k z + ∑ i ∈ s, f i z :=
      funext fun z ↦ Finset.sum_insert hk
    rw [h1, verticalLineIntegral_add (f := f k) (g := fun z ↦ ∑ i ∈ s, f i z)
        (hf k (Finset.mem_insert_self k s)) (integrable_finsetSum s hf'),
      ih hf', Finset.sum_insert hk]
private lemma bromwichZeroReal_split_sum {n : ℕ} (A B : MatR n) (τ t : ℝ) (i j : Fin n)
    (c₁ c₂ : Fin n → ℝ) {F : Fin n → ℂ → ℂ} {F₃ : ℂ → ℂ}
    (h1 : ∀ k, VI0 (F k) t) (h2 : ∀ k, VI0 (F k) (t - τ)) (h3 : VI0 F₃ t)
    (hid : ∀ y : ℝ, ((y : ℂ) * Complex.I) * resRem A B τ ((y : ℂ) * Complex.I) i j =
      ∑ k, (c₁ k : ℂ) * F k ((y : ℂ) * Complex.I) + Complex.exp (-((y : ℂ) * Complex.I) *
        (τ : ℂ)) * ∑ k, (c₂ k : ℂ) * F k ((y : ℂ) * Complex.I) + F₃ ((y : ℂ) * Complex.I)) :
    bromwichHalfPlaneReal 0 (fun s ↦ s * resRem A B τ s i j) t =
      ∑ k, c₁ k * bromwichHalfPlaneReal 0 (F k) t +
        ∑ k, c₂ k * bromwichHalfPlaneReal 0 (F k) (t - τ) + bromwichHalfPlaneReal 0 F₃ t := by
  let g1 k (s : ℂ) := (c₁ k : ℂ) * (Complex.exp (s * t) * F k s)
  let g2 k (s : ℂ) := (c₂ k : ℂ) * (Complex.exp (s * (t - τ : ℝ)) * F k s)
  let g3 (s : ℂ) := Complex.exp (s * t) * F₃ s
  have hi1 k : Complex.VerticalIntegrable (g1 k) 0 := (h1 k).const_mul (c₁ k : ℂ)
  have hi2 k : Complex.VerticalIntegrable (g2 k) 0 := (h2 k).const_mul (c₂ k : ℂ)
  have hcongr : verticalLineIntegral 0 (fun s ↦ Complex.exp (s * t) * (s * resRem A B τ s i j)) =
      verticalLineIntegral 0 (fun s ↦ (∑ k, g1 k s + ∑ k, g2 k s) + g3 s) :=
    verticalLineIntegral_congr fun y ↦ by
      have h := hid y; simp only [Complex.ofReal_zero, zero_add, g1, g2, g3] at h ⊢
      rw [h, mul_add, mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      congr 1; congr 1; · exact Finset.sum_congr rfl fun k _ ↦ by ring
      · exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← Complex.exp_add, show (y : ℂ) * Complex.I * t + -(y * Complex.I) * τ =
            (y : ℂ) * Complex.I * ((t - τ : ℝ) : ℂ) by push_cast; ring]; ring
  rw [bromwichHalfPlaneReal_def, bromwichHalfPlane_def, hcongr,
    verticalLineIntegral_add (f := fun s ↦ ∑ k, g1 k s + ∑ k, g2 k s) (g := g3)
      ((integrable_finsetSum _ fun k _ ↦ hi1 k).add (integrable_finsetSum _ fun k _ ↦ hi2 k)) h3,
    verticalLineIntegral_add (f := fun s ↦ ∑ k, g1 k s) (g := fun s ↦ ∑ k, g2 k s)
      (integrable_finsetSum _ fun k _ ↦ hi1 k) (integrable_finsetSum _ fun k _ ↦ hi2 k),
    verticalLineIntegral_sum _ 0 g1 fun k _ ↦ hi1 k,
    verticalLineIntegral_sum _ 0 g2 fun k _ ↦ hi2 k]
  simp only [g1, g2, g3, verticalLineIntegral_const_mul, Complex.add_re, Complex.re_sum,
    Complex.re_ofReal_mul, bromwichHalfPlaneReal_def, bromwichHalfPlane_def]
private lemma hasDerivAt_resRemBromwich_both {n : ℕ} (A B : MatR n) {τ C : ℝ} (hτ : 0 ≤ τ)
    (hC : 0 ≤ C) (hdet : ∀ y : ℝ, CharDet A B τ ((y : ℂ) * Complex.I) ≠ 0)
    (hb : ∀ (y : ℝ) (a b : Fin n),
      ‖resMat A B τ ((y : ℂ) * Complex.I) a b‖ ≤ C / (1 + ‖(y : ℂ) * Complex.I‖))
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun u ↦ resRemBromwichMat A B τ u i j)
      ((resRemBromwichMat A B τ t * A + resRemBromwichMat A B τ (t - τ) * B +
        shiftMatSqBromwich A B τ t) i j) t ∧
    HasDerivAt (fun u ↦ resRemBromwichMat A B τ u i j)
      ((A * resRemBromwichMat A B τ t + B * resRemBromwichMat A B τ (t - τ) +
        shiftMatSqBromwich A B τ t) i j) t := by
  have hc := resRem_vertical_cubic_of_bound A B hτ hC hdet hb
  have hG := hasDerivAt_bromwichZeroReal_of_cubic_decay (F := fun s ↦ resRem A B τ s i j)
    (hc i j).1 (hc i j).2 t
  have hvi a b u : VI0 (fun s ↦ resRem A B τ s a b) u :=
    vi0_of_quad (hc a b).1 (vertical_cubic_implies_quad (hc a b).2).2.1 u
  have hN2 : VI0 (fun s ↦ ((s + 1)⁻¹ ^ 2 • (shiftMat A B τ s) ^ 2) i j) t :=
    (hasHalfPlaneDecay_shiftMatSq_entry A B hτ i j).verticalIntegrable_cexp_mul (by norm_num) t
  refine ⟨hG.congr_deriv ?_, hG.congr_deriv ?_⟩
  · rw [bromwichZeroReal_split_sum A B τ t i j (A · j) (B · j) (fun k ↦ hvi i k t)
        (fun k ↦ hvi i k (t - τ)) hN2 fun y ↦ by
      have hmul := resRem_mul_charMatrix A B τ (hdet y)
      rw [characteristicMatrix_apply, mul_sub, mul_sub, Matrix.mul_smul, mul_one, Matrix.mul_smul]
        at hmul
      have hij := congrFun (congrFun hmul i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        toComplexMatrix_apply, shiftMat] at hij ⊢
      simp_rw [mul_comm (resRem A B τ ((y : ℂ) * Complex.I) i _)] at hij; linear_combination hij]
    simp [resRemBromwichMat, shiftMatSqBromwich, Matrix.mul_apply, Matrix.add_apply, mul_comm]
  · rw [bromwichZeroReal_split_sum A B τ t i j (A i ·) (B i ·) (fun k ↦ hvi k j t)
        (fun k ↦ hvi k j (t - τ)) hN2 fun y ↦ by
      have hmul := charMatrix_mul_resRem A B τ (hdet y)
      rw [characteristicMatrix_apply, sub_mul, sub_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul]
        at hmul
      have hij := congrFun (congrFun hmul i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        toComplexMatrix_apply, shiftMat] at hij ⊢; linear_combination hij]
    simp [resRemBromwichMat, shiftMatSqBromwich, Matrix.mul_apply, Matrix.add_apply]
private lemma hasDerivAt_smoothExplicit_entry {n : ℕ} (A B : MatR n) {τ t : ℝ} (ht_ne : t ≠ τ)
    (i j : Fin n) : HasDerivAt (fun u ↦ smoothExplicit A B τ u i j)
      (((-t * Real.exp (-t)) • (1 : MatR n) + (Real.exp (-t) - t * Real.exp (-t)) • A +
        (if τ < t then Real.exp (-(t - τ)) - (t - τ) * Real.exp (-(t - τ)) else 0) • B) i j)
      t := by
  have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (-w)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h2 : HasDerivAt (fun w : ℝ ↦ w * Real.exp (-w)) (Real.exp (-t) - t * Real.exp (-t)) t := by
    simpa using hasDerivAt_exp_neg_sub_mul 0 t
  have h3 : HasDerivAt (fun w : ℝ ↦ if τ < w then (w - τ) * Real.exp (-(w - τ)) else 0)
      (if τ < t then Real.exp (-(t - τ)) - (t - τ) * Real.exp (-(t - τ)) else 0) t :=
    (lt_or_gt_of_ne ht_ne).elim
      (fun hlt ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le)).symm ▸
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hlt)
          fun _ hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hw.le)))
      fun hgt ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hgt h).symm ▸
        (hasDerivAt_exp_neg_sub_mul τ t).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds hgt) fun _ hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h)
  rw [show (fun u ↦ smoothExplicit A B τ u i j) = fun u ↦ (Real.exp (-u) + u * Real.exp (-u)) *
      (1 : MatR n) i j + (u * Real.exp (-u)) * A i j + (if τ < u then (u - τ) * Real.exp (-(u - τ))
      else 0) * B i j from funext fun _ ↦ by simp only [smoothExplicit, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, ← delay_term_eq_max] ]
  exact ((((h1.add h2).mul_const _).add (h2.mul_const _)).add (h3.mul_const _)).congr_deriv
    (by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
private lemma hasDerivAt_smoothPlusG_both {n : ℕ} (A B : MatR n) {τ C u : ℝ} (hτ : 0 < τ)
    (hu : 0 < u) (huτ : u ≠ τ) (hC : 0 ≤ C)
    (hdet : ∀ y : ℝ, CharDet A B τ ((y : ℂ) * Complex.I) ≠ 0)
    (hb : ∀ (y : ℝ) (a b : Fin n),
      ‖resMat A B τ ((y : ℂ) * Complex.I) a b‖ ≤ C / (1 + ‖(y : ℂ) * Complex.I‖)) (i j : Fin n) :
    HasDerivAt (fun w ↦ (smoothExplicit A B τ w + resRemBromwichMat A B τ w) i j)
      (((explicitKernel A B τ u + resRemBromwichMat A B τ u) * A +
        (explicitKernel A B τ (u - τ) + resRemBromwichMat A B τ (u - τ)) * B) i j) u ∧
    HasDerivAt (fun w ↦ (smoothExplicit A B τ w + resRemBromwichMat A B τ w) i j)
      ((A * (explicitKernel A B τ u + resRemBromwichMat A B τ u) +
        B * (explicitKernel A B τ (u - τ) + resRemBromwichMat A B τ (u - τ))) i j) u := by
  obtain ⟨hG1, hG2⟩ := hasDerivAt_resRemBromwich_both A B hτ.le hC hdet hb u i j
  obtain ⟨hE1, hE2⟩ := explicit_deriv_eq_both A B hτ hu huτ
  have hS := hasDerivAt_smoothExplicit_entry A B huτ i j
  refine ⟨(hS.add hG1).congr_deriv ?_, (hS.add hG2).congr_deriv ?_⟩
  · have h := congrFun (congrFun hE1 i) j
    simp only [Matrix.add_mul, Matrix.add_apply] at h ⊢; linarith
  · have h := congrFun (congrFun hE2 i) j
    simp only [Matrix.mul_add, Matrix.add_apply] at h ⊢; linarith

/-- Derivative of the fundamental matrix `fundMat A B τ` for `t > 0`, `t ≠ τ`. -/
theorem hasDerivAt_fundMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      s.re < 0) {t : ℝ} (ht : 0 < t) (ht_ne : t ≠ τ) (i j : Fin n) :
    HasDerivAt (fun u ↦ fundMat A B τ u i j)
      ((fundMat A B τ t * A + fundMat A B τ (t - τ) * B) i j) t := by
  obtain ⟨α₁, hα₁, hdec⟩ := hasHalfPlaneDecay_resRem_of_stable A B hτ hroots
  obtain ⟨_, hα₀, C0, hC0, hdet, hbound⟩ :=
    exists_stable_resolvent_bound (toComplexMatrix A) (toComplexMatrix B) hτ hroots
  have h := (hasDerivAt_smoothPlusG_both A B hτ ht ht_ne hC0.le
    (fun y ↦ hdet _ (by simp; linarith [hα₀.1]))
    (fun y a b ↦ by rw [resMat_apply]; exact hbound _ (by simp; linarith [hα₀.1]) a b) i j).1
  rw [← fundMat_eq_explicit_add_G A B hα₁.1 hdec t,
    ← fundMat_eq_explicit_add_G A B hα₁.1 hdec (t - τ)] at h
  exact h.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) fun u hu ↦ by
    dsimp only; rw [fundMat_eq_explicit_add_G A B hα₁.1 hdec u, explicitKernel_nonneg A B τ hu.le])

end FundamentalMatrix

/-! ### 3. Dichotomy Green's Kernel `greenKernel` -/

section GreenKernel

/-- Exponential-dichotomy Green's kernel `G(u)` for the totally unstable delay system
`x'(t) = A x(t) + B x(t - τ)`. -/
@[nolint defsWithUnderscore]
noncomputable def greenKernel {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ u : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j ↦ bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) u) +
    if 0 ≤ u then Real.exp (-u) • (1 : MatR n) + (u * Real.exp (-u)) • (A + 1) +
      (if τ < u then (u - τ) * Real.exp (-(u - τ)) else 0) • B else 0

/-- Definitional unfolding of `greenKernel`. -/
theorem greenKernel_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ u : ℝ) :
    greenKernel A B τ u =
      Matrix.of (fun i j ↦ bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) u) +
        if 0 ≤ u then Real.exp (-u) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (u * Real.exp (-u)) • (A + (1 : Matrix (Fin n) (Fin n) ℝ)) +
          (if τ < u then (u - τ) * Real.exp (-(u - τ)) else 0) • B else 0 := by
  unfold greenKernel; rfl

/-- Entrywise evaluation of `greenKernel`. -/
@[simp, grind =]
theorem greenKernel_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ u : ℝ) (i j : Fin n) :
    greenKernel A B τ u i j = bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) u +
      if 0 ≤ u then Real.exp (-u) * (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        (u * Real.exp (-u)) * (A + (1 : Matrix (Fin n) (Fin n) ℝ)) i j +
        (if τ < u then (u - τ) * Real.exp (-(u - τ)) else 0) * B i j else 0 := by
  rw [greenKernel_def, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Negative-time formula for `greenKernel` (`u < 0`). -/
theorem greenKernel_of_neg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) {u : ℝ} (hu : u < 0) :
    greenKernel A B τ u =
      Matrix.of (fun i j ↦ bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) u) := by
  rw [greenKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hu)), add_zero]

/-- Nonnegative-time formula for `greenKernel` (`0 ≤ u`). -/
theorem greenKernel_of_nonneg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    greenKernel A B τ u =
      Matrix.of (fun i j ↦ bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) u) +
        (Real.exp (-u) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (u * Real.exp (-u)) • (A + (1 : Matrix (Fin n) (Fin n) ℝ)) +
          (if τ < u then (u - τ) * Real.exp (-(u - τ)) else 0) • B) := by
  rw [greenKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]

private lemma greenKernel_eq_G_add_explicit {n : ℕ} (A B : MatR n) (τ u : ℝ) :
    greenKernel A B τ u = resRemBromwichMat A B τ u + explicitKernel A B τ u := by
  rw [greenKernel_def, explicitKernel]; by_cases hu : u < 0
  · simp [hu, not_le.mpr hu, resRemBromwichMat]
  · simp only [hu, not_lt.mp hu, ↓reduceIte, resRemBromwichMat, smoothExplicit, delay_term_eq_max,
      smul_add, add_smul]; congr 1; abel
private lemma unstable_vertical_cubic {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, CharDet A B τ s = 0 → 0 < s.re) :
    ∃ C > (0 : ℝ), (∀ y : ℝ, CharDet A B τ ((y : ℂ) * Complex.I) ≠ 0) ∧
      (∀ (y : ℝ) (a b : Fin n),
        ‖resMat A B τ ((y : ℂ) * Complex.I) a b‖ ≤ C / (1 + ‖(y : ℂ) * Complex.I‖)) ∧
      (∀ i j, Continuous (fun y : ℝ ↦ resRem A B τ ((y : ℂ) * Complex.I) i j) ∧
        ∀ y : ℝ, ‖resRem A B τ ((y : ℂ) * Complex.I) i j‖ ≤
          resRemConst A B τ 0 C / (1 + |y|) ^ 3) :=
  let ⟨_, hδ₀, _, hα₂, C, hC, hdet, hbd⟩ :=
    exists_unstable_strip_resolvent_bound (toComplexMatrix A) (toComplexMatrix B) hτ hroots
  let h0 (y : ℝ) := hdet ((y : ℂ) * Complex.I) (by simp; linarith [hδ₀.1])
    (by simp; linarith [hα₂.1])
  let hb (y : ℝ) (a b : Fin n) := resMat_apply A B τ _ a b ▸
    hbd ((y : ℂ) * Complex.I) (by simp; linarith [hδ₀.1]) (by simp; linarith [hα₂.1]) a b
  ⟨C, hC, h0, hb, resRem_vertical_cubic_of_bound A B hτ.le hC.le h0 hb⟩

/-- Uniform operator bound for `greenKernel A B τ u` on `u ≥ 0` in the unstable case. -/
theorem greenKernel_bound_nonneg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re) :
    ∃ C₁ > (0 : ℝ), ∀ u ≥ (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₁ * ‖v‖ := by
  obtain ⟨C, hC, _, _, hc⟩ := unstable_vertical_cubic A B hτ hroots
  let Mr := resRemConst A B τ 0 C
  let Me := 3 + 2 * (∑ a, ∑ b, |A a b|) + 2 * (∑ a, ∑ b, |B a b|)
  have hM : 0 ≤ Mr / 2 + Me := add_nonneg
    (div_nonneg (resRemConst_nonneg _ _ _ _ hC.le) zero_le_two)
    (add_nonneg (add_nonneg zero_le_three (mul_nonneg zero_le_two (sum_mat_nonneg _ fun _ _ ↦
      abs_nonneg _))) (mul_nonneg zero_le_two (sum_mat_nonneg _ fun _ _ ↦ abs_nonneg _)))
  refine ⟨(n : ℝ) ^ 2 * (Mr / 2 + Me) + 1, by positivity, fun u hu v ↦
    (norm_toEuclideanLin_le_add_one _ hM zero_le_one (fun i j ↦ ?_) v).trans_eq (by rw [mul_one])⟩
  rw [mul_one, greenKernel_eq_G_add_explicit, Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (by
    simpa [resRemBromwichMat] using abs_bromwichReal_le_of_vert (σ := 0)
      (fun y ↦ by
        simpa using (vertical_cubic_implies_quad (F := fun s ↦ resRem A B τ s i j)
          (hc i j).2).2.1 y) u)
    (by simpa [Me] using explicitKernel_entry_le A B (τ := τ) (ω₀ := 0) (by norm_num) hu i j))

/-- Exponential bound for `greenKernel A B τ u` on `u < 0` from any strip `[0, α₂]` resolvent
estimate via `bromwichStrip_eq_of_le`. -/
theorem greenKernel_bound_neg_of_strip {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {α₂ C : ℝ} (hα₂ : 0 < α₂) (hC : 0 < C)
    (hdet : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ α₂ →
      characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s ≠ 0)
    (hbound : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ α₂ → ∀ i j : Fin n,
      ‖resMat A B τ s i j‖ ≤ C / (1 + ‖s‖)) :
    ∃ C₂ > (0 : ℝ), ∀ u < (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₂ * Real.exp (α₂ * u) * ‖v‖ := by
  let M := resRemConst A B τ 0 C; have hM : 0 ≤ M := resRemConst_nonneg A B τ 0 hC.le
  refine ⟨(n : ℝ) ^ 2 * (M / 2) + 1, by positivity, fun u hu v ↦
    norm_toEuclideanLin_le_add_one _ (by positivity) (Real.exp_pos _).le (fun i j ↦ ?_) v⟩
  have hstrip (s : ℂ) (h1 : 0 ≤ s.re) (h2 : s.re ≤ α₂) :
      ‖resRem A B τ s i j‖ ≤ M / (1 + ‖s‖) ^ 2 :=
    (norm_resRem_entry_le_of_bound A B hτ.le (by norm_num) hC.le h1 (hbound s h1 h2) i j).trans
      (div_le_div_of_nonneg_left hM (by positivity) (by nlinarith [norm_nonneg s]))
  rw [greenKernel_of_neg A B τ hu, Matrix.of_apply,
    bromwichStripReal_eq_of_le (S := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ α₂}) (fun s hs ↦
      (differentiableAt_resRem_entry A B τ (hdet s hs.1 hs.2)
        (fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith [hs.1])
        i j).differentiableWithinAt) subset_rfl hα₂.le hM hstrip u]
  exact abs_bromwichReal_le_of_vert (fun y ↦
    (hstrip _ (by simp [hα₂.le]) (by simp)).trans ((div_le_div_of_nonneg_left hM (by positivity)
      (by simpa using one_add_sq_le_one_add_norm_sq ((α₂ : ℂ) + y * Complex.I))).trans_eq
        (div_eq_mul_inv _ _))) u

/-- Exponential bound for `greenKernel A B τ u` on `u < 0` in the unstable case. -/
theorem greenKernel_bound_neg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re) :
    ∃ α₂ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ s : ℂ, 0 ≤ s.re → s.re ≤ α₂ →
        characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s ≠ 0) ∧
      ∃ C₂ > (0 : ℝ), ∀ u < (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin n),
        ‖Matrix.toEuclideanLin (greenKernel A B τ u) v‖ ≤ C₂ * Real.exp (α₂ * u) * ‖v‖ := by
  obtain ⟨_, hδ₀, α₂, hα₂, C, hC, hdet, hbd⟩ :=
    exists_unstable_strip_resolvent_bound (toComplexMatrix A) (toComplexMatrix B) hτ hroots
  have hdet0 s (_ : 0 ≤ s.re) h2 := hdet s (by linarith [hδ₀.1]) h2
  exact ⟨α₂, hα₂, hdet0, greenKernel_bound_neg_of_strip A B hτ hα₂.1 hC hdet0
    fun s _ h2 i j ↦ by simpa [resMat_apply] using hbd s (by linarith [hδ₀.1]) h2 i j⟩

private lemma continuous_resRemBromwichMat_unstable {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, CharDet A B τ s = 0 → 0 < s.re) : Continuous (resRemBromwichMat A B τ) :=
  let ⟨_, _, _, _, hc⟩ := unstable_vertical_cubic A B hτ hroots
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_bromwichZeroReal_of_cubic_decay (hc i j).1 (hc i j).2

/-- Right continuity of `greenKernel A B τ` on `[0, ∞)` in the unstable case. -/
theorem continuousOn_greenKernel_Ici {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re) : ContinuousOn (greenKernel A B τ) (Ici 0) :=
  ((continuous_resRemBromwichMat_unstable A B hτ hroots).add
    (continuous_smoothExplicit A B τ)).continuousOn.congr fun _ hu ↦ by
      rw [greenKernel_eq_G_add_explicit, explicitKernel_nonneg A B τ hu]; rfl

/-- Continuity of `greenKernel A B τ` at every `u ≠ 0` (including `u = τ`) in the unstable
case. -/
theorem continuousAt_greenKernel {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re) {u : ℝ} (hu : u ≠ 0) : ContinuousAt (greenKernel A B τ) u :=
  (lt_or_gt_of_ne hu).elim
    (fun hlt ↦ (continuous_resRemBromwichMat_unstable A B hτ hroots).continuousAt.congr
      (Eventually.mono (Iio_mem_nhds hlt) fun _ hw ↦ (greenKernel_of_neg A B τ hw).symm))
    fun hgt ↦ (continuousOn_greenKernel_Ici A B hτ hroots).continuousAt (Ici_mem_nhds hgt)

/-- Jump discontinuity of `greenKernel A B τ` at `u = 0` in the unstable case: left limit `G0`,
right continuity on `[0, ∞)`, left continuity on `(-∞, 0]` when updated to `G0` at `0`, and
value `G0 + 1` at `0`. -/
theorem greenKernel_jump_at_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re) :
    let G0 : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of (fun i j ↦ bromwichHalfPlaneReal 0 (fun s ↦ resRem A B τ s i j) 0)
    Tendsto (greenKernel A B τ) (𝓝[<] 0) (𝓝 G0) ∧
      ContinuousWithinAt (greenKernel A B τ) (Ici 0) 0 ∧
      ContinuousWithinAt (Function.update (greenKernel A B τ) 0 G0) (Iic 0) 0 ∧
      greenKernel A B τ 0 = G0 + 1 :=
  have hG := continuous_resRemBromwichMat_unstable A B hτ hroots
  ⟨(hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Eventually.mono self_mem_nhdsWithin fun _ (hu : _ < 0) ↦ (greenKernel_of_neg A B τ hu).symm),
    (continuousOn_greenKernel_Ici A B hτ hroots) 0 le_rfl, hG.continuousWithinAt.congr
    (fun _ (hu : _ ≤ 0) ↦ hu.eq_or_lt.elim (fun h ↦ by subst h; simp [resRemBromwichMat])
      (fun hlt ↦ by rw [Function.update_of_ne hlt.ne, greenKernel_of_neg A B τ hlt]; rfl))
    (by simp [resRemBromwichMat]),
    by rw [greenKernel_eq_G_add_explicit, explicitKernel_nonneg A B τ le_rfl,
      smoothExplicit_zero A B hτ]; rfl⟩

/-- Derivative of `greenKernel A B τ` at every `u ∉ ({0, τ} : Set ℝ)` in the unstable case. -/
theorem hasDerivAt_greenKernel {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ s : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ s = 0 →
      0 < s.re) {u : ℝ} (hu : u ∉ ({0, τ} : Set ℝ)) (i j : Fin n) :
    HasDerivAt (fun w ↦ greenKernel A B τ w i j)
      ((A * greenKernel A B τ u + B * greenKernel A B τ (u - τ)) i j) u := by
  have hu0 : u ≠ 0 := fun h ↦ hu (by simp [h]); have huτ : u ≠ τ := fun h ↦ hu (by simp [h])
  obtain ⟨C, hC, hdet, hbd, _⟩ := unstable_vertical_cubic A B hτ hroots
  rcases lt_or_gt_of_ne hu0 with hlt | hgt
  · refine ((hasDerivAt_resRemBromwich_both A B hτ.le hC.le hdet hbd u i j).2.congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hlt) fun _ hw ↦ by
        dsimp only; rw [greenKernel_of_neg A B τ hw]; rfl)
    rw [greenKernel_of_neg A B τ hlt, greenKernel_of_neg A B τ (by linarith)]
    simp [resRemBromwichMat, shiftMatSqBromwich_apply A B hτ.le u, not_lt.mpr hlt.le,
      show ¬ τ < u by linarith, show ¬ 2 * τ < u by linarith]
  · have h := (hasDerivAt_smoothPlusG_both A B hτ hgt huτ hC.le hdet hbd i j).2
    rw [add_comm (explicitKernel A B τ u), ← greenKernel_eq_G_add_explicit A B τ u,
      add_comm (explicitKernel A B τ (u - τ)), ← greenKernel_eq_G_add_explicit A B τ (u - τ)] at h
    exact h.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hgt) fun w hw ↦ by
      dsimp only; rw [greenKernel_eq_G_add_explicit, explicitKernel_nonneg A B τ hw.le, add_comm])

private noncomputable def greenPiece {n : ℕ} (A B : MatR n) (τ d c t : ℝ) : MatR n :=
  resRemBromwichMat A B τ (t - c) + if d ≤ c then 0 else smoothExplicit A B τ (t - c)
private lemma greenKernel_eqOn_Ioo {n : ℕ} (A B : MatR n) (τ : ℝ) {c a b : ℝ}
    (hc : c ∉ Set.Ioo a b) :
    Set.EqOn (fun t ↦ greenKernel A B τ (t - c)) (greenPiece A B τ b c) (Set.Ioo a b) :=
  fun t ht ↦ if hbc : b ≤ c then by
    simp [greenPiece, hbc, greenKernel_of_neg A B τ (by linarith [ht.2] : t - c < 0),
      resRemBromwichMat]
  else have : c ≤ a := by by_contra hlt; exact hc ⟨by linarith, by linarith⟩
    by simp [greenPiece, hbc, greenKernel_eq_G_add_explicit,
      explicitKernel_nonneg A B τ (by linarith [ht.1] : 0 ≤ t - c)]
private lemma continuous_greenPiece {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ z : ℂ, CharDet A B τ z = 0 → 0 < z.re) (d c : ℝ) :
    Continuous (greenPiece A B τ d c) :=
  ((continuous_resRemBromwichMat_unstable A B hτ hroots).comp (continuous_sub_right c)).add <| by
    split_ifs; exacts [continuous_const, (continuous_smoothExplicit A B τ).comp (by fun_prop)]
private abbrev MatInt {n : ℕ} (f : ℝ → MatR n) (a b : ℝ) : Prop :=
  @IntervalIntegrable _ Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
    NormedAddGroup.toENormedAddMonoid f volume a b
private noncomputable def entryProjCLM {n : ℕ} (i j : Fin n) : MatR n →L[ℝ] ℝ :=
  @LinearMap.mkContinuous ℝ ℝ (MatR n) ℝ _ _ Matrix.normedAddCommGroup.toSeminormedAddCommGroup _
    Matrix.normedSpace.toModule _ (RingHom.id ℝ)
    { toFun := (· i j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by rw [one_mul]; exact M.norm_apply_le_norm (i := i) (j := j)
private lemma matContinuous {n : ℕ} {f : ℝ → MatR n} (hf : Continuous f) :
    @Continuous ℝ (MatR n) inferInstance
      Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace f :=
  (@Metric.continuous_iff ℝ (MatR n) _ Matrix.normedAddCommGroup.toPseudoMetricSpace).2
    fun t ε hε ↦ let ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp hf t ε hε; ⟨δ, hδ, fun u hu ↦ by
      rw [@dist_eq_norm _ Matrix.normedAddCommGroup.toSeminormedAddCommGroup, Matrix.norm_def]
      exact hd u hu⟩
private noncomputable abbrev greenRhs {n : ℕ} (A B : MatR n) (τ s t : ℝ) : MatR n :=
  A * greenKernel A B τ (t - s) + B * greenKernel A B τ (t - τ - s)
private lemma intervalIntegrable_greenKernel_rhs {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ z : ℂ, CharDet A B τ z = 0 → 0 < z.re) (s a b : ℝ) (hab : a ≤ b) :
    MatInt (greenRhs A B τ s) a b := by
  have hpiece c d (hcd : c ≤ d) (hs : s ∉ Set.Ioo c d) (hst : s + τ ∉ Set.Ioo c d) :
      MatInt (greenRhs A B τ s) c d := by
    have hf : Continuous fun t ↦ A * greenPiece A B τ d s t + B * greenPiece A B τ d (s + τ) t :=
      (continuous_const.matrix_mul (continuous_greenPiece A B hτ hroots d s)).add
        (continuous_const.matrix_mul (continuous_greenPiece A B hτ hroots d (s + τ)))
    refine (@Continuous.intervalIntegrable (MatR n) Matrix.normedAddCommGroup volume _ _
        (matContinuous hf) c d).congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hcd] at ht; change A * _ + B * _ = A * _ + B * _
    rw [(greenKernel_eqOn_Ioo A B τ hs ht).symm,
      ← show greenKernel A B τ (t - τ - s) = greenPiece A B τ d (s + τ) t by
        simpa only [show t - (s + τ) = t - τ - s by ring] using greenKernel_eqOn_Ioo A B τ hst ht]
  have hsplit c d (hcd : c ≤ d) (hs : s ∉ Set.Ioo c d) :=
    if hst : s + τ ∈ Set.Ioo c d then
      (hpiece c (s + τ) hst.1.le (fun h ↦ hs ⟨h.1, h.2.trans hst.2⟩) (by simp)).trans
        (hpiece (s + τ) d hst.2.le (fun h ↦ hs ⟨hst.1.trans h.1, h.2⟩) (by simp))
    else hpiece c d hcd hs hst
  exact if hs : s ∈ Set.Ioo a b then
    (hsplit a s hs.1.le (by simp)).trans (hsplit s b hs.2.le (by simp)) else hsplit a b hab hs
private lemma intervalIntegrable_greenKernel_rhs_entry {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ z : ℂ, CharDet A B τ z = 0 → 0 < z.re) (s a b : ℝ) (hab : a ≤ b) (i j : Fin n) :
    IntervalIntegrable (fun t ↦ greenRhs A B τ s t i j) volume a b :=
  intervalIntegrable_iff.2 <| (entryProjCLM i j).integrable_comp
    (intervalIntegrable_greenKernel_rhs A B hτ hroots s a b hab).def'
private lemma integral_greenKernel_piece_entry {n : ℕ} (A B : MatR n) {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ z : ℂ, CharDet A B τ z = 0 → 0 < z.re) {s a b : ℝ} (hab : a < b)
    (hs : s ∉ Set.Ioo a b) (i j : Fin n) :
    ∫ t in a..b, greenRhs A B τ s t i j =
      greenPiece A B τ b s b i j - greenPiece A B τ b s a i j := by
  have hint c d hcd := intervalIntegrable_greenKernel_rhs_entry A B hτ hroots s c d hcd i j
  have hsub c d (hcd : c < d) (hsc : s ∉ Set.Ioo c d) (hst : s + τ ∉ Set.Ioo c d) :
      ∫ t in c..d, greenRhs A B τ s t i j =
        greenPiece A B τ d s d i j - greenPiece A B τ d s c i j := by
    have hM := (continuous_apply j).comp
      ((continuous_apply i).comp (continuous_greenPiece A B hτ hroots d s))
    have hlim {e : ℝ} {f : Filter ℝ} (hfc : f ≤ 𝓝 e) (hIoo : ∀ᶠ t in f, t ∈ Set.Ioo c d) :=
      (hM.continuousAt.tendsto.mono_left hfc).congr' (Eventually.mono hIoo fun _ hw ↦
        congrFun (congrFun (greenKernel_eqOn_Ioo A B τ hsc hw).symm i) j)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hcd (fun t ht ↦ ?_)
      (hint c d hcd.le) (hlim nhdsWithin_le_nhds (Ioo_mem_nhdsGT hcd))
      (hlim nhdsWithin_le_nhds (Ioo_mem_nhdsLT hcd))
    have hnot : t - s ∉ ({0, τ} : Set ℝ) := fun hm ↦
      (by simpa using hm : t - s = 0 ∨ t - s = τ).elim
        (fun h0 ↦ hsc (by rw [show s = t by linarith]; exact ht))
        fun hτeq ↦ hst (by rw [show s + τ = t by linarith]; exact ht)
    refine ((hasDerivAt_greenKernel A B hτ hroots hnot i j).comp t
      ((hasDerivAt_id t).sub_const s)).congr_deriv ?_
    simp only [mul_one, show t - s - τ = t - τ - s by ring]
  exact if hst : s + τ ∈ Set.Ioo a b then by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a _ hst.1.le) (hint _ b hst.2.le),
      hsub a _ hst.1 (fun h ↦ hs ⟨h.1, h.2.trans hst.2⟩) (by simp),
      hsub _ b hst.2 (fun h ↦ hs ⟨hst.1.trans h.1, h.2⟩) (by simp)]
    simp [greenPiece, show ¬ s + τ ≤ s by linarith, show ¬ b ≤ s by linarith [hst.2] ]
  else hsub a b hab hs hst

/-- Entrywise integral-difference jump identity for `greenKernel A B τ`. -/
theorem integral_greenKernel_diff_entry {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ z : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ z = 0 →
      0 < z.re)
    {u₀ u₁ s : ℝ} (hu : u₀ < u₁) (hs₀ : s ≠ u₀) (hs₁ : s ≠ u₁) (i j : Fin n) :
    greenKernel A B τ (u₁ - s) i j - greenKernel A B τ (u₀ - s) i j =
      (if s ∈ Set.Ioo u₀ u₁ then (1 : Matrix (Fin n) (Fin n) ℝ) i j else 0) +
        ∫ t in u₀..u₁,
          (A * greenKernel A B τ (t - s) + B * greenKernel A B τ (t - τ - s)) i j := by
  have hint a b hab := intervalIntegrable_greenKernel_rhs_entry A B hτ hroots s a b hab i j
  by_cases hs : s ∈ Set.Ioo u₀ u₁
  · have h1 := integral_greenKernel_piece_entry A B hτ hroots (s := s) hs.1 (by simp) i j
    have h2 := integral_greenKernel_piece_entry A B hτ hroots (s := s) hs.2 (by simp) i j
    simp only [greenPiece, le_rfl, not_le.mpr hs.2, ↓reduceIte, sub_self, add_zero] at h1 h2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h,
      ← intervalIntegral.integral_add_adjacent_intervals (hint u₀ s hs.1.le) (hint s u₁ hs.2.le),
      h1, h2, greenKernel_of_neg A B τ (sub_neg.mpr hs.1), greenKernel_eq_G_add_explicit,
      explicitKernel_nonneg A B τ (sub_nonneg.mpr hs.2.le), smoothExplicit_zero A B hτ]
    simp [resRemBromwichMat]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs,
      integral_greenKernel_piece_entry A B hτ hroots (s := s) hu hs i j, zero_add]
    rcases lt_or_gt_of_ne hs₁ with hs_lt | hu₁_lt
    · have : s < u₀ := by by_contra hle; exact hs ⟨lt_of_le_of_ne (not_lt.mp hle) hs₀.symm, hs_lt⟩
      rw [greenKernel_eq_G_add_explicit, greenKernel_eq_G_add_explicit,
        explicitKernel_nonneg A B τ (by linarith : 0 ≤ u₀ - s),
        explicitKernel_nonneg A B τ (by linarith : 0 ≤ u₁ - s)]
      simp [greenPiece, not_le.mpr hs_lt]
    · rw [greenKernel_of_neg A B τ (by linarith : u₀ - s < 0),
        greenKernel_of_neg A B τ (sub_neg.mpr hu₁_lt)]
      simp [greenPiece, hu₁_lt.le, resRemBromwichMat]

/-- Matrix-valued integral-difference jump identity for `greenKernel A B τ`. -/
theorem integral_greenKernel_diff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ z : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ z = 0 →
      0 < z.re)
    {u₀ u₁ s : ℝ} (hu : u₀ < u₁) (hs₀ : s ≠ u₀) (hs₁ : s ≠ u₁) :
    greenKernel A B τ (u₁ - s) - greenKernel A B τ (u₀ - s) =
      (if s ∈ Set.Ioo u₀ u₁ then (1 : Matrix (Fin n) (Fin n) ℝ) else 0) +
        ∫ t in u₀..u₁, (A * greenKernel A B τ (t - s) + B * greenKernel A B τ (t - τ - s)) := by
  have hint := intervalIntegrable_greenKernel_rhs A B hτ hroots s u₀ u₁ hu.le
  ext i j
  have hcomp :
      ∫ t in u₀..u₁, (A * greenKernel A B τ (t - s) + B * greenKernel A B τ (t - τ - s)) i j =
      (∫ t in u₀..u₁, (A * greenKernel A B τ (t - s) + B * greenKernel A B τ (t - τ - s))) i j :=
    (entryProjCLM i j).intervalIntegral_comp_comm hint
  rw [Matrix.sub_apply, Matrix.add_apply, ← hcomp,
    integral_greenKernel_diff_entry A B hτ hroots hu hs₀ hs₁ i j]
  split_ifs <;> simp

/-- Euclidean-space integral-difference jump identity for `greenKernel A B τ`. -/
theorem integral_greenKernel_diff_toEuclideanLin {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {τ : ℝ} (hτ : 0 < τ)
    (hroots : ∀ z : ℂ, characteristicDet (toComplexMatrix A) (toComplexMatrix B) τ z = 0 →
      0 < z.re)
    {u₀ u₁ s : ℝ} (hu : u₀ < u₁) (hs₀ : s ≠ u₀) (hs₁ : s ≠ u₁)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (greenKernel A B τ (u₁ - s)) v -
        Matrix.toEuclideanLin (greenKernel A B τ (u₀ - s)) v =
      (if s ∈ Set.Ioo u₀ u₁ then v else 0) +
        ∫ t in u₀..u₁,
          (Matrix.toEuclideanLin A (Matrix.toEuclideanLin (greenKernel A B τ (t - s)) v) +
            Matrix.toEuclideanLin B
              (Matrix.toEuclideanLin (greenKernel A B τ (t - τ - s)) v)) := by
  let evalL := @LinearMap.mkContinuous ℝ ℝ (MatR n) (EuclideanSpace ℝ (Fin n))
    _ _ Matrix.normedAddCommGroup.toSeminormedAddCommGroup _ Matrix.normedSpace.toModule _
    (RingHom.id ℝ)
    { toFun := (Matrix.toEuclideanLin · v), map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
    ((n : ℝ) ^ 2 * ‖v‖) fun M ↦ (norm_toEuclideanLin_le M (norm_nonneg M) (fun i j ↦ by
      simpa [Real.norm_eq_abs] using M.norm_apply_le_norm (i := i) (j := j)) v).trans_eq (by ring)
  have hdiff := congrArg evalL (integral_greenKernel_diff A B hτ hroots hu hs₀ hs₁)
  rw [map_sub, map_add, ← evalL.intervalIntegral_comp_comm
    (intervalIntegrable_greenKernel_rhs A B hτ hroots s u₀ u₁ hu.le)] at hdiff
  simp only [evalL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at hdiff
  rw [hdiff, show Matrix.toEuclideanLin (if s ∈ Set.Ioo u₀ u₁ then (1 : MatR n) else 0) v =
      if s ∈ Set.Ioo u₀ u₁ then v else 0 by split_ifs <;> simp [Matrix.toEuclideanLin] ]
  congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

end GreenKernel

end Papers.arxiv_2204_08729
