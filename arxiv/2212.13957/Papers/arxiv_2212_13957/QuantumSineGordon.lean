module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2212_13957.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Neighborhoods
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 2: The Quantum Sine-Gordon Model at Finite Volume and TTbar Deformation

Formalization of Section 2 of `main.tex` (`arXiv:2212.13957v1`),
under standard Lean axioms.

## Main declarations
* `drivingTerm`, `odeImVolume`, `sgKernel`, `sgKernelComplex`: NLIE driving term, ODE/IM volume
  parametrization, real sine-Gordon kernel with `p = 0` removable singularity resolution and
  exponential decay, and strip complexification on `|θ.im| < min π (π / α)`.
* `horizContour`, `nlieRHS`, `IsNLIESolutionOn`, `nlieEnergy`, `nlieMomentum`, `ttbDeformedKernel`:
  NLIE, energy, and momentum on general contours `C₁, C₂ : ℝ → ℂ` and horizontal contours, plus
  TTbar kernel reduction, general-contour shift covariance, and horizontal translation invariance.
* `burgers_equation_of_characteristic`, `burgers_equation_of_implicit`,
  `exists_nlie_excited_witness`: `∂_τ R|_{R₀} = -E`, quantum inviscid Burgers' equation, and an
  intended-domain excited-state witness at `α = 3 / 2 > 1`.

## Source correspondence
`main.tex` (`arXiv:2212.13957v1`), Section 2,
equations `\eqref{eq:sGDDV}`–`\eqref{burgers}`.

## Formalization Notes
None.
-/

public section

open Complex MeasureTheory
open scoped Topology

namespace Papers.arxiv_2212_13957

/-! ### Driving term and volume parametrization (Eqs. 2.2, 2.5) -/

/-- The sine-Gordon NLIE driving term `ν(R, k | θ) = 2 * π * i * k - i * m * R * sinh θ`. -/
noncomputable def drivingTerm (m R k : ℝ) (θ : ℂ) : ℂ :=
  2 * Real.pi * I * k - I * ((m * R : ℝ) : ℂ) * Complex.sinh θ
lemma drivingTerm_def (m R k : ℝ) (θ : ℂ) :
    drivingTerm m R k θ = 2 * Real.pi * I * k - I * ((m * R : ℝ) : ℂ) * Complex.sinh θ := by rfl
@[simp] lemma drivingTerm_zero (m R k : ℝ) :
    drivingTerm m R k 0 = 2 * Real.pi * I * k := by simp [drivingTerm_def]

lemma drivingTerm_add_two_pi_mul_I (m R k : ℝ) (θ : ℂ) :
    drivingTerm m R k (θ + 2 * Real.pi * I) = drivingTerm m R k θ := by
  rw [drivingTerm_def, drivingTerm_def, Complex.sinh_add]
  have hpi : (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hs : Complex.sinh (2 * (Real.pi : ℂ) * I) = 0 := by
    rw [Complex.sinh_mul_I, hpi, ← Complex.ofReal_sin, Real.sin_two_pi]; simp
  have hc : Complex.cosh (2 * (Real.pi : ℂ) * I) = 1 := by
    rw [Complex.cosh_mul_I, hpi, ← Complex.ofReal_cos, Real.cos_two_pi]; simp
  rw [hs, hc]; ring

lemma drivingTerm_shift_expand (m R₀ k : ℝ) (θ θ₀ : ℂ) :
    drivingTerm m R₀ k (θ - θ₀) = 2 * Real.pi * I * k - I * m *
      (R₀ * Complex.cosh θ₀ * Complex.sinh θ - R₀ * Complex.sinh θ₀ * Complex.cosh θ) := by
  rw [drivingTerm_def, Complex.sinh_sub, Complex.ofReal_mul]; ring

/-- Volume parametrization relation `m * R = odeImVolume α s`. -/
lemma drivingTerm_odeImVolume (m R k α s : ℝ) (hVol : m * R = odeImVolume α s) (θ : ℂ) :
    drivingTerm m R k θ = 2 * Real.pi * I * k - I * (odeImVolume α s : ℂ) * Complex.sinh θ := by
  rw [drivingTerm_def, hVol]

/-- The coupling range `β² < 1/2` corresponds to `α = β⁻² - 1 > 1`. -/
lemma alpha_gt_one_of_beta_sq_lt_half {βsq : ℝ} (hpos : 0 < βsq) :
    1 < 1 / βsq - 1 ↔ βsq < 1 / 2 := by
  rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hpos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Sine-Gordon convolution kernel (Eq. 2.3) -/

/-- Literal integrand of the sine-Gordon convolution kernel for `p ≠ 0`. -/
noncomputable def sgKernelIntegrandRaw (α θ p : ℝ) : ℝ := Real.cos (p * θ) *
  (Real.sinh (Real.pi * p * (1 - α) / (2 * α)) / (2 * Real.cosh (Real.pi * p / 2) *
    Real.sinh (Real.pi * p / (2 * α))) / (2 * Real.pi))
/-- Continuous extension of the sine-Gordon kernel integrand across `p = 0`. -/
noncomputable def sgKernelIntegrand (α θ p : ℝ) : ℝ := Real.cos (p * θ) *
  if p = 0 then (1 - α) / (4 * Real.pi) else Real.sinh (Real.pi * p * (1 - α) / (2 * α)) /
    (2 * Real.cosh (Real.pi * p / 2) * Real.sinh (Real.pi * p / (2 * α))) / (2 * Real.pi)
/-- The real sine-Gordon convolution kernel `\mathcal{K}(θ)`. -/
noncomputable def sgKernel (α θ : ℝ) : ℝ := ∫ p : ℝ, sgKernelIntegrand α θ p

lemma sgKernelIntegrandRaw_def (α θ p : ℝ) : sgKernelIntegrandRaw α θ p = Real.cos (p * θ) *
    (Real.sinh (Real.pi * p * (1 - α) / (2 * α)) / (2 * Real.cosh (Real.pi * p / 2) *
      Real.sinh (Real.pi * p / (2 * α))) / (2 * Real.pi)) := by rfl
lemma sgKernelIntegrand_def (α θ p : ℝ) : sgKernelIntegrand α θ p = Real.cos (p * θ) *
    if p = 0 then (1 - α) / (4 * Real.pi) else Real.sinh (Real.pi * p * (1 - α) / (2 * α)) /
      (2 * Real.cosh (Real.pi * p / 2) * Real.sinh (Real.pi * p / (2 * α))) /
      (2 * Real.pi) := by rfl
lemma sgKernel_def (α θ : ℝ) : sgKernel α θ = ∫ p : ℝ, sgKernelIntegrand α θ p := by rfl
@[simp] lemma sgKernelIntegrand_zero_right (α θ : ℝ) :
    sgKernelIntegrand α θ 0 = (1 - α) / (4 * Real.pi) := by simp [sgKernelIntegrand_def]
lemma sgKernelIntegrand_eq_raw_of_ne_zero {α θ p : ℝ} (hp : p ≠ 0) :
    sgKernelIntegrand α θ p = sgKernelIntegrandRaw α θ p := by
  simp [sgKernelIntegrand_def, sgKernelIntegrandRaw_def, hp]
lemma sgKernelIntegrand_ae_eq_raw (α θ : ℝ) :
    sgKernelIntegrand α θ =ᵐ[volume] sgKernelIntegrandRaw α θ := by
  refine ae_iff.mpr (measure_mono_null (t := {(0 : ℝ)}) (fun p hp ↦ ?_) Real.volume_singleton)
  by_contra h0; exact hp (sgKernelIntegrand_eq_raw_of_ne_zero h0)
lemma integral_sgKernelIntegrand_eq_raw (α θ : ℝ) :
    (∫ p : ℝ, sgKernelIntegrandRaw α θ p) = sgKernel α θ := by
  rw [sgKernel_def]; exact integral_congr_ae (sgKernelIntegrand_ae_eq_raw α θ).symm
lemma sgKernel_neg (α θ : ℝ) : sgKernel α (-θ) = sgKernel α θ := by
  simp only [sgKernel_def, sgKernelIntegrand_def, mul_neg, Real.cos_neg]

lemma continuous_sgKernelIntegrand {α : ℝ} (hα : α ≠ 0) (θ : ℝ) :
    Continuous (sgKernelIntegrand α θ) := by
  have hfac : Continuous (sgKernelIntegrand α 0) := by
    have hlim (c : ℝ) : Filter.Tendsto (fun t : ℝ ↦ Real.sinh (c * t) / t) (𝓝[≠] 0) (𝓝 c) := by
      simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using
        hasDerivAt_iff_tendsto_slope_zero.mp
          ((Real.hasDerivAt_sinh (c * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c))
    have hsb {t : ℝ} (ht : t ≠ 0) : Real.sinh (Real.pi * t / (2 * α)) ≠ 0 :=
      Real.sinh_eq_zero.not.mpr
        (div_ne_zero (mul_ne_zero Real.pi_ne_zero ht) (mul_ne_zero two_ne_zero hα))
    rw [continuous_iff_continuousAt]; intro p; by_cases hp : p = 0
    · subst hp; rw [← continuousWithinAt_compl_self]
      have h_num : Filter.Tendsto (fun t : ℝ ↦ Real.sinh (Real.pi * t * (1 - α) / (2 * α)) / t)
          (𝓝[≠] 0) (𝓝 (Real.pi * (1 - α) / (2 * α))) := by
        simpa [show ∀ t : ℝ, Real.pi * (1 - α) / (2 * α) * t =
          Real.pi * t * (1 - α) / (2 * α) from fun _ ↦ by ring] using
          hlim (Real.pi * (1 - α) / (2 * α))
      have h_den : Filter.Tendsto (fun t : ℝ ↦ Real.sinh (Real.pi * t / (2 * α)) / t)
          (𝓝[≠] 0) (𝓝 (Real.pi / (2 * α))) := by
        simpa [show ∀ t : ℝ, Real.pi / (2 * α) * t = Real.pi * t / (2 * α) from fun _ ↦ by ring]
          using hlim (Real.pi / (2 * α))
      have h_tail :
          Continuous (fun t : ℝ ↦ (2 * Real.cosh (Real.pi * t / 2))⁻¹ / (2 * Real.pi)) :=
        ((continuous_const.mul (Real.continuous_cosh.comp (by fun_prop))).inv₀
          (fun _ ↦ mul_ne_zero two_ne_zero (Real.cosh_pos _).ne')).div_const _
      have h_prod := (h_num.div h_den
        (div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hα))).mul
        h_tail.continuousAt.continuousWithinAt.tendsto
      rw [show (Real.pi * (1 - α) / (2 * α)) / (Real.pi / (2 * α)) *
          ((2 * Real.cosh (Real.pi * 0 / 2))⁻¹ / (2 * Real.pi)) = sgKernelIntegrand α 0 0 by
        rw [mul_zero, zero_div, Real.cosh_zero, sgKernelIntegrand_zero_right]
        field_simp [Real.pi_ne_zero, hα]; ring] at h_prod
      refine h_prod.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht; dsimp only [Pi.div_apply]
      rw [sgKernelIntegrand_def, mul_zero, Real.cos_zero, one_mul,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (ht' h))]
      field_simp [ht', hsb ht', (Real.cosh_pos _).ne', Real.pi_ne_zero]
    · have h_raw : ContinuousAt (fun t : ℝ ↦ Real.sinh (Real.pi * t * (1 - α) / (2 * α)) /
          (2 * Real.cosh (Real.pi * t / 2) * Real.sinh (Real.pi * t / (2 * α))) /
          (2 * Real.pi)) p :=
        ContinuousAt.div (ContinuousAt.div
          (Real.continuous_sinh.comp (by fun_prop)).continuousAt
          ((continuous_const.mul (Real.continuous_cosh.comp (by fun_prop))).mul
            (Real.continuous_sinh.comp (by fun_prop))).continuousAt
          (mul_ne_zero (mul_ne_zero two_ne_zero (Real.cosh_pos _).ne') (hsb hp)))
          continuousAt_const (by positivity)
      refine h_raw.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with t ht
      have ht' : t ≠ 0 := ht
      rw [sgKernelIntegrand_def, mul_zero, Real.cos_zero, one_mul,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (ht' h))]
  have heq : sgKernelIntegrand α θ = fun p ↦ Real.cos (p * θ) * sgKernelIntegrand α 0 p := by
    ext p; simp [sgKernelIntegrand_def]
  rw [heq]; exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul hfac

lemma abs_sgKernelIntegrand_le {α : ℝ} (hα : 0 < α) (θ p : ℝ) :
    |sgKernelIntegrand α θ p| ≤ max (|1 - α| * Real.exp 1) 2 / (2 * Real.pi) *
      Real.exp (-(min Real.pi (Real.pi / α) * |p|)) := by
  have hs_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
      |Real.sinh (r * x)| / Real.sinh x ≤ max (r * Real.exp 1) 2 * Real.exp ((r - 1) * x) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · have hnum : |Real.sinh (r * x)| ≤ r * x * Real.exp (r * x) := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
        rcases eq_or_lt_of_le (show 0 ≤ r * x by positivity) with h0 | hy; · simp [← h0]
        obtain ⟨ξ, hm, hξ⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hy
          (fun t _ ↦ (Real.hasDerivAt_sinh t).continuousAt.continuousWithinAt)
          (fun t _ ↦ Real.hasDerivAt_sinh t)
        have hcosh : Real.cosh ξ ≤ Real.exp (r * x) := by
          rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr hm.2.le,
            Real.exp_le_exp.mpr (show -ξ ≤ r * x by linarith [hm.1, hm.2])]
        exact (div_le_iff₀ hy).mp ((by simpa [Real.sinh_zero] using hξ.symm :
          Real.sinh (r * x) / (r * x) = Real.cosh ξ) ▸ hcosh) |>.trans_eq (mul_comm _ _)
      have hden : x ≤ Real.sinh x := by
        have hmono := Real.sinh_sub_id_strictMono.monotone hx.le
        simp only [Real.sinh_zero, sub_zero] at hmono; linarith
      have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-x) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
      calc |Real.sinh (r * x)| / Real.sinh x ≤ (r * x * Real.exp (r * x)) / x :=
            div_le_div₀ (by positivity) hnum hx hden
        _ = r * Real.exp (r * x) * 1 := by field_simp [hx.ne']
        _ ≤ r * Real.exp (r * x) * (Real.exp 1 * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = (r * Real.exp 1) * Real.exp ((r - 1) * x) := by
            rw [show r * Real.exp (r * x) * (Real.exp 1 * Real.exp (-x)) =
              (r * Real.exp 1) * (Real.exp (r * x) * Real.exp (-x)) by ring, ← Real.exp_add]
            congr 2; ring
        _ ≤ max (r * Real.exp 1) 2 * Real.exp ((r - 1) * x) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hnum : |Real.sinh (r * x)| ≤ Real.exp (r * x) / 2 := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)), Real.sinh_eq]
        linarith [Real.exp_pos (-(r * x))]
      have hden : Real.exp x / 4 ≤ Real.sinh x := by
        rw [Real.sinh_eq]
        have hexp2x : (2 : ℝ) ≤ Real.exp (2 * x) := by
          linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0),
            Real.exp_le_exp.mpr (show 1 ≤ 2 * x by linarith)]
        have hneg : Real.exp (-x) ≤ Real.exp x / 2 := by
          rw [show Real.exp (-x) = Real.exp x * (Real.exp (2 * x))⁻¹ by
              rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp2x) (Real.exp_pos x).le
        linarith
      calc |Real.sinh (r * x)| / Real.sinh x ≤ (Real.exp (r * x) / 2) / (Real.exp x / 4) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 * Real.exp ((r - 1) * x) := by
            rw [show (Real.exp (r * x) / 2) / (Real.exp x / 4) =
              2 * (Real.exp (r * x) / Real.exp x) by ring, ← Real.exp_sub]; congr 2; ring
        _ ≤ max (r * Real.exp 1) 2 * Real.exp ((r - 1) * x) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  set C := max (|1 - α| * Real.exp 1) 2
  have hle0 : |sgKernelIntegrand α θ p| ≤ |sgKernelIntegrand α 0 p| := by
    rw [sgKernelIntegrand_def, sgKernelIntegrand_def, mul_zero, Real.cos_zero, one_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _)
  refine hle0.trans ?_; by_cases hp : p = 0
  · subst hp; rw [sgKernelIntegrand_zero_right, abs_zero, mul_zero, neg_zero, Real.exp_zero,
      mul_one, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
    have hexp : 1 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hle : |1 - α| ≤ 2 * C := by
      have := le_mul_of_one_le_right (abs_nonneg (1 - α)) hexp
      linarith [le_max_left (|1 - α| * Real.exp 1) 2, le_max_right (|1 - α| * Real.exp 1) 2]
    rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, div_mul_eq_div_div,
      div_le_iff₀ (by positivity)]
    calc |1 - α| / 2 ≤ (2 * C) / 2 := div_le_div_of_nonneg_right hle two_pos.le
      _ = C / (2 * Real.pi) * (2 * Real.pi) := by field_simp [Real.pi_ne_zero]
  · have h_abs : |sgKernelIntegrand α 0 p| = |sgKernelIntegrand α 0 (|p|)| := by
      rcases le_total 0 p with h | h; · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h, sgKernelIntegrand_def, sgKernelIntegrand_def, mul_zero, mul_zero,
        Real.cos_zero, one_mul, one_mul,
        ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hp (neg_eq_zero.mp h0))),
        ite_eq_right_iff.mpr (fun h0 ↦ False.elim (hp h0)),
        show Real.pi * -p * (1 - α) / (2 * α) = -(Real.pi * p * (1 - α) / (2 * α)) by ring,
        show Real.pi * -p / 2 = -(Real.pi * p / 2) by ring,
        show Real.pi * -p / (2 * α) = -(Real.pi * p / (2 * α)) by ring,
        Real.sinh_neg, Real.cosh_neg, Real.sinh_neg]; congr 1; ring
    rw [h_abs]; set q := |p|; have hq_pos : 0 < q := abs_pos.mpr hp
    set x := Real.pi * q / (2 * α); have hx_pos : 0 < x := by positivity
    have hcosh : Real.exp (α * x) ≤ 2 * Real.cosh (α * x) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(α * x))]
    have h_eq : |sgKernelIntegrand α 0 q| =
        (|Real.sinh (|1 - α| * x)| / Real.sinh x) / (2 * Real.cosh (α * x)) / (2 * Real.pi) := by
      rw [sgKernelIntegrand_def, mul_zero, Real.cos_zero, one_mul,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hq_pos.ne' h)),
        abs_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul, abs_mul, abs_two,
        abs_of_pos (Real.cosh_pos _)]
      have harg1 : |Real.sinh (Real.pi * q * (1 - α) / (2 * α))| = |Real.sinh (|1 - α| * x)| := by
        rcases le_total α 1 with h | h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]; congr 2; simp only [x]; ring
        · rw [abs_of_nonpos (sub_nonpos.mpr h),
            show Real.pi * q * (1 - α) / (2 * α) = -(-(1 - α) * x) by simp only [x]; ring,
            Real.sinh_neg, abs_neg]
      rw [harg1, show α * x = Real.pi * q / 2 by simp only [x]; field_simp [hα.ne'],
        abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx_pos.le)]; ring
    have hexp_decay : (|1 - α| - 1) * x - α * x = -(min Real.pi (Real.pi / α) * q) := by
      rcases le_total α 1 with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h),
          min_eq_left ((le_div_iff₀ hα).mpr (mul_le_of_le_one_right Real.pi_pos.le h))]
        simp only [x]; field_simp [hα.ne']; ring
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_right (div_le_self Real.pi_pos.le h)]
        simp only [x]; field_simp [hα.ne']; ring
    rw [h_eq]
    calc (|Real.sinh (|1 - α| * x)| / Real.sinh x) / (2 * Real.cosh (α * x)) / (2 * Real.pi)
          ≤ (C * Real.exp ((|1 - α| - 1) * x)) / Real.exp (α * x) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (div_le_div₀ (by positivity)
          (hs_le (abs_nonneg (1 - α)) hx_pos) (Real.exp_pos _) hcosh) (by positivity)
      _ = (C / (2 * Real.pi)) * Real.exp (-(min Real.pi (Real.pi / α) * q)) := by
        rw [mul_div_assoc, ← Real.exp_sub, hexp_decay]; ring

lemma integrable_sgKernelIntegrand {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    Integrable (sgKernelIntegrand α θ) := by
  have hc : 0 < min Real.pi (Real.pi / α) := lt_min Real.pi_pos (div_pos Real.pi_pos hα)
  refine ((TauCeti.integrable_exp_neg_mul_abs hc).const_mul
    (max (|1 - α| * Real.exp 1) 2 / (2 * Real.pi))).mono'
    (continuous_sgKernelIntegrand hα.ne' θ).aestronglyMeasurable ?_
  filter_upwards with p; simpa [Real.norm_eq_abs] using abs_sgKernelIntegrand_le hα θ p

lemma integrable_sgKernelIntegrandRaw {α : ℝ} (hα : 0 < α) (θ : ℝ) :
    Integrable (sgKernelIntegrandRaw α θ) :=
  (integrable_sgKernelIntegrand hα θ).congr (sgKernelIntegrand_ae_eq_raw α θ)

lemma continuous_sgKernel {α : ℝ} (hα : 0 < α) : Continuous (sgKernel α) := by
  have hc : 0 < min Real.pi (Real.pi / α) := lt_min Real.pi_pos (div_pos Real.pi_pos hα)
  refine continuous_of_dominated
    (fun θ ↦ (continuous_sgKernelIntegrand hα.ne' θ).aestronglyMeasurable)
    (fun θ ↦ Filter.Eventually.of_forall fun p ↦ by
      simpa [Real.norm_eq_abs] using abs_sgKernelIntegrand_le hα θ p)
    ((TauCeti.integrable_exp_neg_mul_abs hc).const_mul
      (max (|1 - α| * Real.exp 1) 2 / (2 * Real.pi)))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have heq : (fun θ ↦ sgKernelIntegrand α θ p) =
      fun θ ↦ Real.cos (p * θ) * sgKernelIntegrand α 0 p := by ext θ; simp [sgKernelIntegrand_def]
  rw [heq]; exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
    continuous_const

/-! ### Complexified Sine-Gordon Convolution Kernel on Horizontal Strips -/

/-- Complexification of the sine-Gordon convolution kernel to horizontal strips in `ℂ`. -/
noncomputable def sgKernelComplex (α : ℝ) (θ : ℂ) : ℂ :=
  ∫ p : ℝ, Complex.cos ((p : ℂ) * θ) * (sgKernelIntegrand α 0 p : ℂ)

lemma sgKernelComplex_def (α : ℝ) (θ : ℂ) : sgKernelComplex α θ =
    ∫ p : ℝ, Complex.cos ((p : ℂ) * θ) * (sgKernelIntegrand α 0 p : ℂ) := by rfl

@[simp] lemma sgKernelComplex_ofReal (α θ : ℝ) : sgKernelComplex α θ = (sgKernel α θ : ℂ) := by
  have h : (fun p : ℝ ↦ Complex.cos ((p : ℂ) * (θ : ℂ)) * (sgKernelIntegrand α 0 p : ℂ)) =
      fun p : ℝ ↦ (sgKernelIntegrand α θ p : ℂ) := by
    ext p; rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_mul,
      sgKernelIntegrand_def, sgKernelIntegrand_def, mul_zero, Real.cos_zero, one_mul]
  rw [sgKernelComplex_def, h, integral_complex_ofReal, sgKernel_def]

lemma sgKernelComplex_neg (α : ℝ) (θ : ℂ) : sgKernelComplex α (-θ) = sgKernelComplex α θ := by
  simp only [sgKernelComplex_def, mul_neg, Complex.cos_neg]

private lemma norm_complex_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  calc ‖exp (z * I) + exp (-z * I)‖ / 2
      ≤ (‖exp (z * I)‖ + ‖exp (-z * I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) two_pos.le
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by simp [Complex.norm_exp]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
        gcongr <;> [exact neg_le_abs _; exact le_abs_self _]
    _ = Real.exp |z.im| := by ring

/-- Pointwise exponential decay bound for the `sgKernelComplex` integrand on `|θ.im|`. -/
lemma norm_sgKernelComplexIntegrand_le {α : ℝ} (hα : 0 < α) (θ : ℂ) (p : ℝ) :
    ‖Complex.cos ((p : ℂ) * θ) * (sgKernelIntegrand α 0 p : ℂ)‖ ≤
      max (|1 - α| * Real.exp 1) 2 / (2 * Real.pi) *
        Real.exp (-((min Real.pi (Real.pi / α) - |θ.im|) * |p|)) := by
  have hcos : ‖Complex.cos ((p : ℂ) * θ)‖ ≤ Real.exp (|θ.im| * |p|) := by
    simpa [Complex.mul_im, abs_mul, mul_comm] using norm_complex_cos_le ((p : ℂ) * θ)
  have hker : ‖(sgKernelIntegrand α 0 p : ℂ)‖ ≤ max (|1 - α| * Real.exp 1) 2 / (2 * Real.pi) *
      Real.exp (-(min Real.pi (Real.pi / α) * |p|)) := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_sgKernelIntegrand_le hα 0 p
  calc ‖Complex.cos ((p : ℂ) * θ) * (sgKernelIntegrand α 0 p : ℂ)‖
      = ‖Complex.cos ((p : ℂ) * θ)‖ * ‖(sgKernelIntegrand α 0 p : ℂ)‖ := norm_mul _ _
    _ ≤ Real.exp (|θ.im| * |p|) * (max (|1 - α| * Real.exp 1) 2 / (2 * Real.pi) *
        Real.exp (-(min Real.pi (Real.pi / α) * |p|))) :=
        mul_le_mul hcos hker (norm_nonneg _) (Real.exp_pos _).le
    _ = max (|1 - α| * Real.exp 1) 2 / (2 * Real.pi) *
        Real.exp (-((min Real.pi (Real.pi / α) - |θ.im|) * |p|)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Integrability of the `sgKernelComplex` integrand inside `|θ.im| < min π (π / α)`. -/
lemma integrable_sgKernelComplexIntegrand {α : ℝ} (hα : 0 < α) {θ : ℂ}
    (hθ : |θ.im| < min Real.pi (Real.pi / α)) :
    Integrable fun p : ℝ ↦ Complex.cos ((p : ℂ) * θ) * (sgKernelIntegrand α 0 p : ℂ) :=
  ((TauCeti.integrable_exp_neg_mul_abs (sub_pos.mpr hθ)).const_mul
    (max (|1 - α| * Real.exp 1) 2 / (2 * Real.pi))).mono'
    ((Complex.continuous_cos.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      (Complex.continuous_ofReal.comp (continuous_sgKernelIntegrand hα.ne' 0))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ norm_sgKernelComplexIntegrand_le hα θ p)

/-- Uniform norm bound for `sgKernelComplex α` on closed sub-strips `|θ.im| ≤ B`. -/
lemma norm_sgKernelComplex_le_of_abs_im_le {α B : ℝ} (hα : 0 < α)
    (hB : B < min Real.pi (Real.pi / α)) {θ : ℂ} (hθ : |θ.im| ≤ B) :
    ‖sgKernelComplex α θ‖ ≤
      max (|1 - α| * Real.exp 1) 2 / Real.pi / (min Real.pi (Real.pi / α) - B) := by
  set C := max (|1 - α| * Real.exp 1) 2; set c := min Real.pi (Real.pi / α) - B
  have hc : 0 < c := sub_pos.mpr hB
  calc ‖sgKernelComplex α θ‖
      ≤ ∫ p : ℝ, ‖Complex.cos ((p : ℂ) * θ) * (sgKernelIntegrand α 0 p : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ, C / (2 * Real.pi) * Real.exp (-(c * |p|)) :=
        integral_mono (integrable_sgKernelComplexIntegrand hα (hθ.trans_lt hB)).norm
          ((TauCeti.integrable_exp_neg_mul_abs hc).const_mul _)
          (fun p ↦ (norm_sgKernelComplexIntegrand_le hα θ p).trans (by gcongr; linarith))
    _ = C / Real.pi / c := by rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hc]; ring

/-- Continuity of `sgKernelComplex α` on closed sub-strips `{θ : ℂ | |θ.im| ≤ B}`. -/
lemma continuousOn_sgKernelComplex_strip {α B : ℝ} (hα : 0 < α)
    (hB : B < min Real.pi (Real.pi / α)) :
    ContinuousOn (sgKernelComplex α) {θ : ℂ | |θ.im| ≤ B} := by
  set S := {θ : ℂ | |θ.im| ≤ B}; rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated
    (fun θ : S ↦ (integrable_sgKernelComplexIntegrand hα (θ.2.trans_lt hB)).aestronglyMeasurable)
    (fun θ : S ↦ Filter.Eventually.of_forall fun p ↦
      (norm_sgKernelComplexIntegrand_le hα θ.1 p).trans
        (by have hle : |θ.1.im| ≤ B := θ.2; gcongr))
    ((TauCeti.integrable_exp_neg_mul_abs (sub_pos.mpr hB)).const_mul
      (max (|1 - α| * Real.exp 1) 2 / (2 * Real.pi)))
    (Filter.Eventually.of_forall fun p ↦ (Complex.continuous_cos.comp
      (continuous_const.mul continuous_subtype_val)).mul continuous_const)

/-- Continuity of `sgKernelComplex α` at every point of `|θ.im| < min π (π / α)`. -/
lemma continuousAt_sgKernelComplex {α : ℝ} (hα : 0 < α) {θ : ℂ}
    (hθ : |θ.im| < min Real.pi (Real.pi / α)) : ContinuousAt (sgKernelComplex α) θ := by
  set B := (|θ.im| + min Real.pi (Real.pi / α)) / 2
  have hB : B < min Real.pi (Real.pi / α) := by dsimp only [B]; linarith
  have hθB : |θ.im| < B := by dsimp only [B]; linarith
  exact (continuousOn_sgKernelComplex_strip (B := B) hα hB).continuousAt
    (mem_nhds_iff.mpr ⟨{w : ℂ | |w.im| < B},
      fun (w : ℂ) (hw : |w.im| < B) ↦ show |w.im| ≤ B from hw.le,
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const, hθB⟩)

/-- Continuity of `sgKernelComplex α` on the full analyticity strip `|θ.im| < min π (π / α)`. -/
lemma continuousOn_sgKernelComplex {α : ℝ} (hα : 0 < α) :
    ContinuousOn (sgKernelComplex α) {θ : ℂ | |θ.im| < min Real.pi (Real.pi / α)} :=
  fun _ hθ ↦ (continuousAt_sgKernelComplex hα hθ).continuousWithinAt

/-! ### General Eigenstate Contours, NLIE, and TTbar Reduction (Eqs. 2.1, 2.4, 2.6–2.9) -/

/-- Horizontal contour `y ↦ y + i * δ` for the sine-Gordon ground-state NLIE. -/
noncomputable def horizContour (δ y : ℝ) : ℂ := (y : ℂ) + I * δ
lemma horizContour_def (δ : ℝ) : horizContour δ = fun y : ℝ ↦ (y : ℂ) + I * δ := by rfl
@[simp] lemma horizContour_apply (δ y : ℝ) : horizContour δ y = (y : ℂ) + I * δ := by rfl
@[simp] lemma deriv_horizContour (δ y : ℝ) : deriv (horizContour δ) y = 1 :=
  (by simpa [horizContour_def] using (Complex.ofRealCLM.hasDerivAt (x := y)).add_const (I * δ) :
    HasDerivAt (horizContour δ) 1 y).deriv

/-- Right-hand side of the sine-Gordon NLIE along general parameterized contours `C₁, C₂`. -/
noncomputable def nlieRHS (K ν : ℂ → ℂ) (C₁ C₂ : ℝ → ℂ) (f : ℂ → ℂ) (θ : ℂ) : ℂ := ν θ -
  (∫ y : ℝ, deriv C₁ y * K (θ - C₁ y) * log (1 + exp (-f (C₁ y)))) +
  (∫ y : ℝ, deriv C₂ y * K (θ - C₂ y) * log (1 + exp (f (C₂ y))))
/-- NLIE solution predicate on `S ⊆ ℂ` along parameterized contours `C₁, C₂`. -/
def IsNLIESolutionOn (S : Set ℂ) (K ν : ℂ → ℂ) (C₁ C₂ : ℝ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ θ ∈ S, f θ = nlieRHS K ν C₁ C₂ f θ
/-- Finite-volume energy `E` from the counting function along parameterized contours `C₁, C₂`. -/
noncomputable def nlieEnergy (m : ℝ) (C₁ C₂ : ℝ → ℂ) (f : ℂ → ℂ) : ℂ := m *
  ((∫ y : ℝ, deriv C₁ y * sinh (C₁ y) * log (1 + exp (-f (C₁ y)))) / (2 * Real.pi * I) -
    (∫ y : ℝ, deriv C₂ y * sinh (C₂ y) * log (1 + exp (f (C₂ y)))) / (2 * Real.pi * I))
/-- Finite-volume momentum `P` from the counting function along parameterized contours `C₁, C₂`. -/
noncomputable def nlieMomentum (m : ℝ) (C₁ C₂ : ℝ → ℂ) (f : ℂ → ℂ) : ℂ := m *
  ((∫ y : ℝ, deriv C₁ y * cosh (C₁ y) * log (1 + exp (-f (C₁ y)))) / (2 * Real.pi * I) -
    (∫ y : ℝ, deriv C₂ y * cosh (C₂ y) * log (1 + exp (f (C₂ y)))) / (2 * Real.pi * I))
/-- TTbar-deformed kernel `K_τ(θ) = K(θ) - τ * (m² / (2π)) * cosh θ`. -/
noncomputable def ttbDeformedKernel (K : ℂ → ℂ) (m τ : ℝ) (θ : ℂ) : ℂ :=
  K θ - ((τ : ℂ) * m ^ 2 / (2 * Real.pi)) * cosh θ

lemma nlieRHS_def (K ν : ℂ → ℂ) (C₁ C₂ : ℝ → ℂ) (f : ℂ → ℂ) (θ : ℂ) :
    nlieRHS K ν C₁ C₂ f θ = ν θ -
      (∫ y : ℝ, deriv C₁ y * K (θ - C₁ y) * log (1 + exp (-f (C₁ y)))) +
      (∫ y : ℝ, deriv C₂ y * K (θ - C₂ y) * log (1 + exp (f (C₂ y)))) := by rfl
lemma isNLIESolutionOn_iff (S : Set ℂ) (K ν : ℂ → ℂ) (C₁ C₂ : ℝ → ℂ) (f : ℂ → ℂ) :
    IsNLIESolutionOn S K ν C₁ C₂ f ↔ ∀ θ ∈ S, f θ = nlieRHS K ν C₁ C₂ f θ := by rfl
lemma nlieEnergy_def (m : ℝ) (C₁ C₂ : ℝ → ℂ) (f : ℂ → ℂ) : nlieEnergy m C₁ C₂ f = m *
    ((∫ y : ℝ, deriv C₁ y * sinh (C₁ y) * log (1 + exp (-f (C₁ y)))) / (2 * Real.pi * I) -
      (∫ y : ℝ, deriv C₂ y * sinh (C₂ y) * log (1 + exp (f (C₂ y)))) / (2 * Real.pi * I)) := by rfl
lemma nlieMomentum_def (m : ℝ) (C₁ C₂ : ℝ → ℂ) (f : ℂ → ℂ) : nlieMomentum m C₁ C₂ f = m *
    ((∫ y : ℝ, deriv C₁ y * cosh (C₁ y) * log (1 + exp (-f (C₁ y)))) / (2 * Real.pi * I) -
      (∫ y : ℝ, deriv C₂ y * cosh (C₂ y) * log (1 + exp (f (C₂ y)))) / (2 * Real.pi * I)) := by rfl
lemma ttbDeformedKernel_def (K : ℂ → ℂ) (m τ : ℝ) (θ : ℂ) :
    ttbDeformedKernel K m τ θ = K θ - ((τ : ℂ) * m ^ 2 / (2 * Real.pi)) * cosh θ := by rfl
@[simp] lemma ttbDeformedKernel_zero (K : ℂ → ℂ) (m : ℝ) : ttbDeformedKernel K m 0 = K := by
  ext θ; simp [ttbDeformedKernel_def]

lemma nlieRHS_horizContour (K ν : ℂ → ℂ) (δ₁ δ₂ : ℝ) (f : ℂ → ℂ) (θ : ℂ) :
    nlieRHS K ν (horizContour δ₁) (horizContour δ₂) f θ = ν θ -
      (∫ y : ℝ, K (θ - ((y : ℂ) + I * δ₁)) * log (1 + exp (-f ((y : ℂ) + I * δ₁)))) +
      (∫ y : ℝ, K (θ - ((y : ℂ) + I * δ₂)) * log (1 + exp (f ((y : ℂ) + I * δ₂)))) := by
  simp [nlieRHS_def]
lemma nlieEnergy_horizContour (m δ₁ δ₂ : ℝ) (f : ℂ → ℂ) :
    nlieEnergy m (horizContour δ₁) (horizContour δ₂) f = m *
      ((∫ y : ℝ, sinh ((y : ℂ) + I * δ₁) * log (1 + exp (-f ((y : ℂ) + I * δ₁)))) /
          (2 * Real.pi * I) -
        (∫ y : ℝ, sinh ((y : ℂ) + I * δ₂) * log (1 + exp (f ((y : ℂ) + I * δ₂)))) /
          (2 * Real.pi * I)) := by simp [nlieEnergy_def]
lemma nlieMomentum_horizContour (m δ₁ δ₂ : ℝ) (f : ℂ → ℂ) :
    nlieMomentum m (horizContour δ₁) (horizContour δ₂) f = m *
      ((∫ y : ℝ, cosh ((y : ℂ) + I * δ₁) * log (1 + exp (-f ((y : ℂ) + I * δ₁)))) /
          (2 * Real.pi * I) -
        (∫ y : ℝ, cosh ((y : ℂ) + I * δ₂) * log (1 + exp (f ((y : ℂ) + I * δ₂)))) /
          (2 * Real.pi * I)) := by simp [nlieMomentum_def]

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

/-- **TTbar NLIE kernel reduction** along general contours `C₁, C₂` into a driving-term shift. -/
theorem nlieRHS_ttbDeformed_eq (K ν : ℂ → ℂ) (m τ : ℝ) (C₁ C₂ : ℝ → ℂ) (f : ℂ → ℂ) (θ : ℂ)
    (hK1 : Integrable fun y ↦ deriv C₁ y * K (θ - C₁ y) * log (1 + exp (-f (C₁ y))))
    (hK2 : Integrable fun y ↦ deriv C₂ y * K (θ - C₂ y) * log (1 + exp (f (C₂ y))))
    (hC1 : Integrable fun y ↦ deriv C₁ y * cosh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hS1 : Integrable fun y ↦ deriv C₁ y * sinh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hC2 : Integrable fun y ↦ deriv C₂ y * cosh (C₂ y) * log (1 + exp (f (C₂ y))))
    (hS2 : Integrable fun y ↦ deriv C₂ y * sinh (C₂ y) * log (1 + exp (f (C₂ y)))) :
    nlieRHS (ttbDeformedKernel K m τ) ν C₁ C₂ f θ = nlieRHS K (fun w ↦ ν w + I * m * τ *
      (nlieMomentum m C₁ C₂ f * cosh w - nlieEnergy m C₁ C₂ f * sinh w)) C₁ C₂ f θ := by
  set c : ℂ := (τ : ℂ) * m ^ 2 / (2 * Real.pi)
  have hcs (C : ℝ → ℂ) (g : ℂ → ℂ) (hC : Integrable fun y ↦ deriv C y * cosh (C y) * g (C y))
      (hS : Integrable fun y ↦ deriv C y * sinh (C y) * g (C y)) :
      Integrable (fun y ↦ c * (deriv C y * cosh (θ - C y) * g (C y))) ∧
        (∫ y, c * (deriv C y * cosh (θ - C y) * g (C y))) =
          (c * cosh θ) * (∫ y, deriv C y * cosh (C y) * g (C y)) -
          (c * sinh θ) * (∫ y, deriv C y * sinh (C y) * g (C y)) := by
    have hsp : (fun y ↦ c * (deriv C y * cosh (θ - C y) * g (C y))) = fun y ↦
        (c * cosh θ) * (deriv C y * cosh (C y) * g (C y)) -
          (c * sinh θ) * (deriv C y * sinh (C y) * g (C y)) := by
      ext y; rw [Complex.cosh_sub]; ring
    rw [hsp]; exact ⟨(hC.const_mul _).sub (hS.const_mul _), by
      rw [integral_sub (hC.const_mul _) (hS.const_mul _), integral_const_mul, integral_const_mul]⟩
  set g₁ : ℂ → ℂ := fun w ↦ log (1 + exp (-f w)); set g₂ : ℂ → ℂ := fun w ↦ log (1 + exp (f w))
  obtain ⟨hc1, hi1⟩ := hcs C₁ g₁ hC1 hS1; obtain ⟨hc2, hi2⟩ := hcs C₂ g₂ hC2 hS2
  have heq (g : ℂ → ℂ) (C : ℝ → ℂ) :
      (fun y ↦ deriv C y * ttbDeformedKernel K m τ (θ - C y) * g (C y)) =
        fun y ↦ deriv C y * K (θ - C y) * g (C y) - c * (deriv C y * cosh (θ - C y) * g (C y)) := by
    ext y; rw [ttbDeformedKernel_def]; ring
  rw [nlieRHS_def, nlieRHS_def, heq g₁ C₁, heq g₂ C₂, integral_sub hK1 hc1,
    integral_sub hK2 hc2, hi1, hi2, nlieEnergy_def, nlieMomentum_def]
  simp only [c, g₁, g₂]; field_simp [two_pi_I_ne_zero]; ring

/-- Complex shift identity for the TTbar-modified driving term. -/
lemma drivingTerm_ttbShift_complex (m R k τ R₀ : ℝ) (E P θ θ₀ : ℂ)
    (hC : R + τ * E = R₀ * cosh θ₀) (hS : τ * P = R₀ * sinh θ₀) :
    drivingTerm m R k θ + I * m * τ * (P * cosh θ - E * sinh θ) = drivingTerm m R₀ k (θ - θ₀) := by
  rw [drivingTerm_shift_expand, ← hC, ← hS, drivingTerm_def, Complex.ofReal_mul]; ring

/-- Real hyperbolic parametrization rewriting the TTbar-modified driving term as
`drivingTerm m R₀ k (θ - θ₀)` when `|τ * P| < R + τ * E`. -/
theorem drivingTerm_ttbShift_real (m R k τ E P : ℝ) (hdom : |τ * P| < R + τ * E) (θ : ℂ) :
    let R₀ := Real.sqrt ((R + τ * E) ^ 2 - (τ * P) ^ 2); let θ₀ := Real.artanh (τ * P / (R + τ * E))
    0 < R₀ ∧ R₀ ^ 2 = (R + τ * E) ^ 2 - (τ * P) ^ 2 ∧ Real.tanh θ₀ = τ * P / (R + τ * E) ∧
      drivingTerm m R k θ + I * m * τ * (P * cosh θ - E * sinh θ) =
        drivingTerm m R₀ k (θ - θ₀) := by
  intro R₀ θ₀
  have hR_pos : 0 < R + τ * E := lt_of_le_of_lt (abs_nonneg _) hdom
  have hx_mem : τ * P / (R + τ * E) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos hR_pos, div_lt_one hR_pos]; exact hdom
  have hsq_pos : 0 < (R + τ * E) ^ 2 - (τ * P) ^ 2 := by nlinarith [abs_lt.mp hdom]
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr hsq_pos
  have hsqrt : Real.sqrt (1 - (τ * P / (R + τ * E)) ^ 2) = R₀ / (R + τ * E) := by
    rw [show 1 - (τ * P / (R + τ * E)) ^ 2 =
        ((R + τ * E) ^ 2 - (τ * P) ^ 2) / (R + τ * E) ^ 2 by field_simp [hR_pos.ne'],
      Real.sqrt_div hsq_pos.le, Real.sqrt_sq hR_pos.le]
  have hC : (R + τ * E : ℝ) = R₀ * Real.cosh θ₀ := by
    simp only [θ₀, Real.cosh_artanh hx_mem, hsqrt]; field_simp [hR_pos.ne', hR₀_pos.ne']
  have hS : τ * P = R₀ * Real.sinh θ₀ := by
    simp only [θ₀, Real.sinh_artanh hx_mem, hsqrt]; field_simp [hR_pos.ne', hR₀_pos.ne']
  exact ⟨hR₀_pos, Real.sq_sqrt hsq_pos.le, Real.tanh_artanh hx_mem,
    drivingTerm_ttbShift_complex m R k τ R₀ E P θ θ₀
      (by simpa [Complex.ofReal_cosh] using congrArg (fun r : ℝ ↦ (r : ℂ)) hC)
      (by simpa [Complex.ofReal_sinh] using congrArg (fun r : ℝ ↦ (r : ℂ)) hS)⟩

/-- Bidirectional TTbar NLIE reduction on general contours `C₁, C₂` to `ν(R₀, k | · - θ₀)`. -/
theorem isNLIESolutionOn_ttbDeformed_iff_shifted (S : Set ℂ) (K : ℂ → ℂ) (m R k τ : ℝ)
    (C₁ C₂ : ℝ → ℂ) (E P : ℝ) (f : ℂ → ℂ) (hE : nlieEnergy m C₁ C₂ f = E)
    (hP : nlieMomentum m C₁ C₂ f = P) (hdom : |τ * P| < R + τ * E)
    (hK1 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₁ y * K (θ - C₁ y) * log (1 + exp (-f (C₁ y))))
    (hK2 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₂ y * K (θ - C₂ y) * log (1 + exp (f (C₂ y))))
    (hC1 : Integrable fun y ↦ deriv C₁ y * cosh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hS1 : Integrable fun y ↦ deriv C₁ y * sinh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hC2 : Integrable fun y ↦ deriv C₂ y * cosh (C₂ y) * log (1 + exp (f (C₂ y))))
    (hS2 : Integrable fun y ↦ deriv C₂ y * sinh (C₂ y) * log (1 + exp (f (C₂ y)))) :
    IsNLIESolutionOn S (ttbDeformedKernel K m τ) (drivingTerm m R k) C₁ C₂ f ↔
      IsNLIESolutionOn S K (fun θ ↦ drivingTerm m (Real.sqrt ((R + τ * E) ^ 2 - (τ * P) ^ 2)) k
        (θ - Real.artanh (τ * P / (R + τ * E)))) C₁ C₂ f := by
  refine forall₂_congr fun θ hθ ↦ ?_
  rw [show nlieRHS (ttbDeformedKernel K m τ) (drivingTerm m R k) C₁ C₂ f θ =
      nlieRHS K (fun w ↦ drivingTerm m (Real.sqrt ((R + τ * E) ^ 2 - (τ * P) ^ 2)) k
        (w - Real.artanh (τ * P / (R + τ * E)))) C₁ C₂ f θ by
    rw [nlieRHS_ttbDeformed_eq K (drivingTerm m R k) m τ C₁ C₂ f θ
      (hK1 θ hθ) (hK2 θ hθ) hC1 hS1 hC2 hS2, hE, hP, nlieRHS_def, nlieRHS_def,
      (drivingTerm_ttbShift_real m R k τ E P hdom θ).2.2.2]]

/-- Forward TTbar NLIE reduction on general contours `C₁, C₂` to `ν(R₀, k | · - θ₀)`. -/
theorem isNLIESolutionOn_ttbDeformed_to_shifted (S : Set ℂ) (K : ℂ → ℂ) (m R k τ : ℝ)
    (C₁ C₂ : ℝ → ℂ) (E P : ℝ) (f : ℂ → ℂ)
    (hsol : IsNLIESolutionOn S (ttbDeformedKernel K m τ) (drivingTerm m R k) C₁ C₂ f)
    (hE : nlieEnergy m C₁ C₂ f = E) (hP : nlieMomentum m C₁ C₂ f = P) (hdom : |τ * P| < R + τ * E)
    (hK1 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₁ y * K (θ - C₁ y) * log (1 + exp (-f (C₁ y))))
    (hK2 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₂ y * K (θ - C₂ y) * log (1 + exp (f (C₂ y))))
    (hC1 : Integrable fun y ↦ deriv C₁ y * cosh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hS1 : Integrable fun y ↦ deriv C₁ y * sinh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hC2 : Integrable fun y ↦ deriv C₂ y * cosh (C₂ y) * log (1 + exp (f (C₂ y))))
    (hS2 : Integrable fun y ↦ deriv C₂ y * sinh (C₂ y) * log (1 + exp (f (C₂ y)))) :
    IsNLIESolutionOn S K (fun θ ↦ drivingTerm m (Real.sqrt ((R + τ * E) ^ 2 - (τ * P) ^ 2)) k
      (θ - Real.artanh (τ * P / (R + τ * E)))) C₁ C₂ f :=
  (isNLIESolutionOn_ttbDeformed_iff_shifted S K m R k τ C₁ C₂ E P f hE hP hdom hK1 hK2
    hC1 hS1 hC2 hS2).mp hsol

/-- Pointwise contour-shift identity for `nlieRHS` under `C_j ↦ C_j + θ₀` and `θ ↦ θ - θ₀`. -/
lemma nlieRHS_shiftContour (K ν : ℂ → ℂ) (C₀₁ C₀₂ : ℝ → ℂ) (θ₀ : ℂ) (f₀ : ℂ → ℂ) (θ : ℂ) :
    nlieRHS K (fun w ↦ ν (w - θ₀)) (fun y ↦ C₀₁ y + θ₀) (fun y ↦ C₀₂ y + θ₀)
        (fun w ↦ f₀ (w - θ₀)) θ = nlieRHS K ν C₀₁ C₀₂ f₀ (θ - θ₀) := by
  have hsub (a b c : ℂ) : a - (b + c) = (a - c) - b := by ring
  rw [nlieRHS_def, nlieRHS_def]; simp_rw [deriv_add_const, add_sub_cancel_right, hsub]

/-- General-contour rapidity shift covariance of the NLIE under shifting `C_j ↦ C₀_j + θ₀`. -/
theorem isNLIESolutionOn_shiftContour (S S₀ : Set ℂ) (K ν : ℂ → ℂ) (C₀₁ C₀₂ : ℝ → ℂ)
    (θ₀ : ℂ) (f₀ : ℂ → ℂ) (hS : ∀ θ ∈ S, θ - θ₀ ∈ S₀)
    (hsol : IsNLIESolutionOn S₀ K ν C₀₁ C₀₂ f₀) :
    IsNLIESolutionOn S K (fun θ ↦ ν (θ - θ₀)) (fun y ↦ C₀₁ y + θ₀) (fun y ↦ C₀₂ y + θ₀)
      (fun θ ↦ f₀ (θ - θ₀)) := fun θ hθ ↦
  (hsol (θ - θ₀) (hS θ hθ)).trans (nlieRHS_shiftContour K ν C₀₁ C₀₂ θ₀ f₀ θ).symm

/-- Bidirectional general-contour rapidity shift covariance when `S₀ = (· - θ₀) '' S`. -/
theorem isNLIESolutionOn_shiftContour_iff (S : Set ℂ) (K ν : ℂ → ℂ) (C₀₁ C₀₂ : ℝ → ℂ)
    (θ₀ : ℂ) (f₀ : ℂ → ℂ) :
    IsNLIESolutionOn ((fun θ ↦ θ - θ₀) '' S) K ν C₀₁ C₀₂ f₀ ↔
      IsNLIESolutionOn S K (fun θ ↦ ν (θ - θ₀)) (fun y ↦ C₀₁ y + θ₀) (fun y ↦ C₀₂ y + θ₀)
        (fun θ ↦ f₀ (θ - θ₀)) := by
  refine ⟨fun h ↦ isNLIESolutionOn_shiftContour S ((fun θ ↦ θ - θ₀) '' S) K ν C₀₁ C₀₂ θ₀ f₀
      (fun θ hθ ↦ ⟨θ, hθ, rfl⟩) h, fun h w ⟨θ, hθ, hw⟩ ↦ ?_⟩
  subst hw; exact (h θ hθ).trans (nlieRHS_shiftContour K ν C₀₁ C₀₂ θ₀ f₀ θ)

/-- Rapidity translation invariance of the NLIE along shift-invariant horizontal contours. -/
theorem isNLIESolutionOn_translate_horiz (S S₀ : Set ℂ) (K ν : ℂ → ℂ) (δ₁ δ₂ θ₀ : ℝ)
    (f₀ : ℂ → ℂ) (hS : ∀ θ ∈ S, θ - θ₀ ∈ S₀)
    (hsol : IsNLIESolutionOn S₀ K ν (horizContour δ₁) (horizContour δ₂) f₀) :
    IsNLIESolutionOn S K (fun θ ↦ ν (θ - θ₀)) (horizContour δ₁) (horizContour δ₂)
      (fun θ ↦ f₀ (θ - θ₀)) := by
  intro θ hθ; have h0 := hsol (θ - θ₀) (hS θ hθ)
  rw [nlieRHS_horizContour] at h0; dsimp only; rw [nlieRHS_horizContour, h0]
  have hsub (δ : ℝ) (g : ℂ → ℂ) : (∫ y : ℝ, K (θ - ((y : ℂ) + I * δ)) *
      g (((y : ℂ) + I * δ) - θ₀)) =
      ∫ y : ℝ, K ((θ - θ₀) - ((y : ℂ) + I * δ)) * g ((y : ℂ) + I * δ) := by
    rw [← integral_add_right_eq_self _ θ₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; congr 2 <;> (push_cast; ring)
  rw [hsub δ₁ (fun w ↦ log (1 + exp (-f₀ w))), hsub δ₂ (fun w ↦ log (1 + exp (f₀ w)))]

/-! ### Lorentz Boost, Quantum Inviscid Burgers' Equation, and Excited-State Witness -/

/-- Complex Lorentz boost of `(nlieEnergy, nlieMomentum)` under contour shift `C_j ↦ C₀_j + θ₀`. -/
theorem nlieEnergy_momentum_shiftContour_complex (m : ℝ) (C₀₁ C₀₂ : ℝ → ℂ) (θ₀ : ℂ) (f₀ : ℂ → ℂ)
    (hS1 : Integrable fun y ↦ deriv C₀₁ y * sinh (C₀₁ y) * log (1 + exp (-f₀ (C₀₁ y))))
    (hC1 : Integrable fun y ↦ deriv C₀₁ y * cosh (C₀₁ y) * log (1 + exp (-f₀ (C₀₁ y))))
    (hS2 : Integrable fun y ↦ deriv C₀₂ y * sinh (C₀₂ y) * log (1 + exp (f₀ (C₀₂ y))))
    (hC2 : Integrable fun y ↦ deriv C₀₂ y * cosh (C₀₂ y) * log (1 + exp (f₀ (C₀₂ y)))) :
    nlieEnergy m (fun y ↦ C₀₁ y + θ₀) (fun y ↦ C₀₂ y + θ₀) (fun θ ↦ f₀ (θ - θ₀)) =
        cosh θ₀ * nlieEnergy m C₀₁ C₀₂ f₀ + sinh θ₀ * nlieMomentum m C₀₁ C₀₂ f₀ ∧
      nlieMomentum m (fun y ↦ C₀₁ y + θ₀) (fun y ↦ C₀₂ y + θ₀) (fun θ ↦ f₀ (θ - θ₀)) =
        sinh θ₀ * nlieEnergy m C₀₁ C₀₂ f₀ + cosh θ₀ * nlieMomentum m C₀₁ C₀₂ f₀ := by
  have htr (C : ℝ → ℂ) (g : ℂ → ℂ) (hS : Integrable fun y ↦ deriv C y * sinh (C y) * g (C y))
      (hC : Integrable fun y ↦ deriv C y * cosh (C y) * g (C y)) :
      ((∫ y, deriv (fun z ↦ C z + θ₀) y * sinh (C y + θ₀) * g (C y + θ₀ - θ₀)) =
        cosh θ₀ * (∫ y, deriv C y * sinh (C y) * g (C y)) +
          sinh θ₀ * (∫ y, deriv C y * cosh (C y) * g (C y))) ∧
      ((∫ y, deriv (fun z ↦ C z + θ₀) y * cosh (C y + θ₀) * g (C y + θ₀ - θ₀)) =
        sinh θ₀ * (∫ y, deriv C y * sinh (C y) * g (C y)) +
          cosh θ₀ * (∫ y, deriv C y * cosh (C y) * g (C y))) := by
    simp_rw [deriv_add_const, add_sub_cancel_right]
    refine ⟨?_, ?_⟩
    · rw [show (fun y ↦ deriv C y * sinh (C y + θ₀) * g (C y)) = fun y ↦
          cosh θ₀ * (deriv C y * sinh (C y) * g (C y)) +
          sinh θ₀ * (deriv C y * cosh (C y) * g (C y)) by ext y; rw [Complex.sinh_add]; ring,
        integral_add (hS.const_mul _) (hC.const_mul _), integral_const_mul, integral_const_mul]
    · rw [show (fun y ↦ deriv C y * cosh (C y + θ₀) * g (C y)) = fun y ↦
          sinh θ₀ * (deriv C y * sinh (C y) * g (C y)) +
          cosh θ₀ * (deriv C y * cosh (C y) * g (C y)) by ext y; rw [Complex.cosh_add]; ring,
        integral_add (hS.const_mul _) (hC.const_mul _), integral_const_mul, integral_const_mul]
  have h1 := htr C₀₁ (fun w ↦ log (1 + exp (-f₀ w))) hS1 hC1
  have h2 := htr C₀₂ (fun w ↦ log (1 + exp (f₀ w))) hS2 hC2
  rw [nlieEnergy_def, nlieEnergy_def, nlieMomentum_def, nlieMomentum_def]
  exact ⟨by rw [h1.1, h2.1]; ring, by rw [h1.2, h2.2]; ring⟩

/-- General-contour Lorentz boost of `(nlieEnergy, nlieMomentum)` under real shift `θ₀ : ℝ`. -/
theorem nlieEnergy_momentum_shiftContour (m : ℝ) (C₀₁ C₀₂ : ℝ → ℂ) (θ₀ : ℝ) (f₀ : ℂ → ℂ)
    (hS1 : Integrable fun y ↦ deriv C₀₁ y * sinh (C₀₁ y) * log (1 + exp (-f₀ (C₀₁ y))))
    (hC1 : Integrable fun y ↦ deriv C₀₁ y * cosh (C₀₁ y) * log (1 + exp (-f₀ (C₀₁ y))))
    (hS2 : Integrable fun y ↦ deriv C₀₂ y * sinh (C₀₂ y) * log (1 + exp (f₀ (C₀₂ y))))
    (hC2 : Integrable fun y ↦ deriv C₀₂ y * cosh (C₀₂ y) * log (1 + exp (f₀ (C₀₂ y)))) :
    nlieEnergy m (fun y ↦ C₀₁ y + θ₀) (fun y ↦ C₀₂ y + θ₀) (fun θ ↦ f₀ (θ - θ₀)) =
        Real.cosh θ₀ * nlieEnergy m C₀₁ C₀₂ f₀ + Real.sinh θ₀ * nlieMomentum m C₀₁ C₀₂ f₀ ∧
      nlieMomentum m (fun y ↦ C₀₁ y + θ₀) (fun y ↦ C₀₂ y + θ₀) (fun θ ↦ f₀ (θ - θ₀)) =
        Real.sinh θ₀ * nlieEnergy m C₀₁ C₀₂ f₀ + Real.cosh θ₀ * nlieMomentum m C₀₁ C₀₂ f₀ := by
  simpa [Complex.ofReal_cosh, Complex.ofReal_sinh] using
    nlieEnergy_momentum_shiftContour_complex m C₀₁ C₀₂ (θ₀ : ℂ) f₀ hS1 hC1 hS2 hC2

/-- Lorentz boost of `(nlieEnergy, nlieMomentum)` along horizontal contours `horizContour δⱼ`. -/
theorem nlieEnergy_momentum_translate_horiz (m δ₁ δ₂ θ₀ : ℝ) (f₀ : ℂ → ℂ)
    (hS1 : Integrable fun y : ℝ ↦ sinh ((y : ℂ) + I * δ₁) * log (1 + exp (-f₀ ((y : ℂ) + I * δ₁))))
    (hC1 : Integrable fun y : ℝ ↦ cosh ((y : ℂ) + I * δ₁) * log (1 + exp (-f₀ ((y : ℂ) + I * δ₁))))
    (hS2 : Integrable fun y : ℝ ↦ sinh ((y : ℂ) + I * δ₂) * log (1 + exp (f₀ ((y : ℂ) + I * δ₂))))
    (hC2 : Integrable fun y : ℝ ↦ cosh ((y : ℂ) + I * δ₂) * log (1 + exp (f₀ ((y : ℂ) + I * δ₂)))) :
    nlieEnergy m (horizContour δ₁) (horizContour δ₂) (fun θ ↦ f₀ (θ - θ₀)) =
        Real.cosh θ₀ * nlieEnergy m (horizContour δ₁) (horizContour δ₂) f₀ +
          Real.sinh θ₀ * nlieMomentum m (horizContour δ₁) (horizContour δ₂) f₀ ∧
      nlieMomentum m (horizContour δ₁) (horizContour δ₂) (fun θ ↦ f₀ (θ - θ₀)) =
        Real.sinh θ₀ * nlieEnergy m (horizContour δ₁) (horizContour δ₂) f₀ +
          Real.cosh θ₀ * nlieMomentum m (horizContour δ₁) (horizContour δ₂) f₀ := by
  have h1 := nlieEnergy_momentum_shiftContour m (horizContour δ₁) (horizContour δ₂) θ₀ f₀
    (by simpa [horizContour_apply, deriv_horizContour, one_mul] using hS1)
    (by simpa [horizContour_apply, deriv_horizContour, one_mul] using hC1)
    (by simpa [horizContour_apply, deriv_horizContour, one_mul] using hS2)
    (by simpa [horizContour_apply, deriv_horizContour, one_mul] using hC2)
  have hshift (H : ℂ → ℂ) (δ : ℝ) (g : ℂ → ℂ) :
      (∫ y : ℝ, deriv (horizContour δ) y * H (horizContour δ y) * g (horizContour δ y - θ₀)) =
        ∫ y : ℝ, deriv (fun z : ℝ ↦ horizContour δ z + θ₀) y *
          H (horizContour δ y + θ₀) * g (horizContour δ y + θ₀ - θ₀) := by
    rw [← integral_add_right_eq_self _ θ₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hd : deriv (fun z : ℝ ↦ horizContour δ z + θ₀) y = 1 := by
      rw [deriv_add_const, deriv_horizContour]
    dsimp only; rw [deriv_horizContour δ (y + θ₀), hd, one_mul, one_mul, horizContour_apply,
      horizContour_apply, show ((y + θ₀ : ℝ) : ℂ) + I * δ = (y : ℂ) + I * δ + θ₀ by push_cast; ring]
  let g₁ : ℂ → ℂ := fun w ↦ log (1 + exp (-f₀ w)); let g₂ : ℂ → ℂ := fun w ↦ log (1 + exp (f₀ w))
  rw [nlieEnergy_def, nlieEnergy_def, nlieMomentum_def, nlieMomentum_def] at h1 ⊢
  rw [hshift sinh δ₁ g₁, hshift sinh δ₂ g₂, hshift cosh δ₁ g₁, hshift cosh δ₂ g₂]; exact h1

/-- Complex Lorentz invariant `E² - P² = E₀² - P₀²`. -/
lemma lorentz_invariant_sq_sub_complex (θ₀ E₀ P₀ : ℂ) :
    (cosh θ₀ * E₀ + sinh θ₀ * P₀) ^ 2 - (sinh θ₀ * E₀ + cosh θ₀ * P₀) ^ 2 = E₀ ^ 2 - P₀ ^ 2 := by
  linear_combination (E₀ ^ 2 - P₀ ^ 2) * Complex.cosh_sq_sub_sinh_sq θ₀
/-- Real Lorentz invariant `E² - P² = E₀² - P₀²`. -/
lemma lorentz_invariant_sq_sub (θ₀ E₀ P₀ : ℝ) :
    (Real.cosh θ₀ * E₀ + Real.sinh θ₀ * P₀) ^ 2 -
      (Real.sinh θ₀ * E₀ + Real.cosh θ₀ * P₀) ^ 2 = E₀ ^ 2 - P₀ ^ 2 := by
  linear_combination (E₀ ^ 2 - P₀ ^ 2) * Real.cosh_sq_sub_sinh_sq θ₀
/-- Conservation of `R * P = R₀ * P₀` under the TTbar parametrization and boost. -/
lemma volume_momentum_invariant {R τ E P R₀ θ₀ E₀ P₀ : ℝ}
    (hC : R + τ * E = R₀ * Real.cosh θ₀) (hS : τ * P = R₀ * Real.sinh θ₀)
    (hE : E = Real.cosh θ₀ * E₀ + Real.sinh θ₀ * P₀)
    (hP : P = Real.sinh θ₀ * E₀ + Real.cosh θ₀ * P₀) : R * P = R₀ * P₀ := by
  rw [show R * P = (R + τ * E) * P - (τ * P) * E by ring, hC, hS, hE, hP]
  linear_combination R₀ * P₀ * Real.cosh_sq_sub_sinh_sq θ₀

/-- Quantum inviscid Burgers' equation along a fixed-`R₀` characteristic: proves both
`∂_τ R|_{R₀} = -E` and `∂_τ E = E * ∂_R E + P² / R` without dividing by `E`. -/
theorem burgers_equation_of_characteristic {R₀ E₀ P₀ τ R' θ₀' : ℝ}
    {R θ₀ : ℝ → ℝ} {E_fn : ℝ → ℝ → ℝ} {P_fn : ℝ → ℝ}
    (hR : HasDerivAt R R' τ) (hR_ne : R τ ≠ 0) (hθ : HasDerivAt θ₀ θ₀' τ)
    (hE_diff : DifferentiableAt ℝ (Function.uncurry E_fn) (R τ, τ))
    (hE_eq : ∀ᶠ s in 𝓝 τ, E_fn (R s) s = Real.cosh (θ₀ s) * E₀ + Real.sinh (θ₀ s) * P₀)
    (hP_eq : ∀ᶠ s in 𝓝 τ, P_fn (R s) = Real.sinh (θ₀ s) * E₀ + Real.cosh (θ₀ s) * P₀)
    (hC_eq : ∀ᶠ s in 𝓝 τ, R s + s * E_fn (R s) s = R₀ * Real.cosh (θ₀ s))
    (hS_eq : ∀ᶠ s in 𝓝 τ, s * P_fn (R s) = R₀ * Real.sinh (θ₀ s)) :
    R' = -E_fn (R τ) τ ∧ deriv (fun s ↦ E_fn (R τ) s) τ =
      E_fn (R τ) τ * deriv (fun r ↦ E_fn r τ) (R τ) + (P_fn (R τ)) ^ 2 / R τ := by
  have hE_d : HasDerivAt (fun s ↦ E_fn (R s) s) (P_fn (R τ) * θ₀') τ := by
    have hd := ((hθ.cosh).mul_const E₀).add ((hθ.sinh).mul_const P₀)
    rw [show (Real.sinh (θ₀ τ) * θ₀') * E₀ + (Real.cosh (θ₀ τ) * θ₀') * P₀ = P_fn (R τ) * θ₀' by
      rw [Filter.Eventually.self_of_nhds hP_eq]; ring] at hd; exact hd.congr_of_eventuallyEq hE_eq
  have hP_d : HasDerivAt (fun s ↦ P_fn (R s)) (E_fn (R τ) τ * θ₀') τ := by
    have hd := ((hθ.sinh).mul_const E₀).add ((hθ.cosh).mul_const P₀)
    rw [show (Real.cosh (θ₀ τ) * θ₀') * E₀ + (Real.sinh (θ₀ τ) * θ₀') * P₀ = E_fn (R τ) τ * θ₀' by
      rw [Filter.Eventually.self_of_nhds hE_eq]; ring] at hd; exact hd.congr_of_eventuallyEq hP_eq
  have h1 := ((hR.add ((hasDerivAt_id τ).mul hE_d)).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm hC_eq)).unique ((hθ.cosh).const_mul R₀)
  have h2 := (((hasDerivAt_id τ).mul hP_d).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm hS_eq)).unique ((hθ.sinh).const_mul R₀)
  dsimp only [id_eq] at h1 h2
  have hS0 : R₀ * (Real.sinh (θ₀ τ) * θ₀') = (τ * P_fn (R τ)) * θ₀' := by
    rw [← mul_assoc, ← Filter.Eventually.self_of_nhds hS_eq]
  have hC0 : R₀ * (Real.cosh (θ₀ τ) * θ₀') = (R τ + τ * E_fn (R τ) τ) * θ₀' := by
    rw [← mul_assoc, ← Filter.Eventually.self_of_nhds hC_eq]
  have hR' : R' = -E_fn (R τ) τ := by linarith
  have hθ'_eq : θ₀' = P_fn (R τ) / R τ := (eq_div_iff hR_ne).mpr (by linarith)
  set L := fderiv ℝ (Function.uncurry E_fn) (R τ, τ)
  have hF : HasFDerivAt (Function.uncurry E_fn) L (R τ, τ) := hE_diff.hasFDerivAt
  have hd_R : HasDerivAt (fun r ↦ E_fn r τ) (L (1, 0)) (R τ) := by
    simpa [Function.comp_def, Function.uncurry] using
      hF.comp_hasDerivAt_of_eq (R τ) ((hasDerivAt_id (R τ)).prodMk (hasDerivAt_const (R τ) τ)) rfl
  have hd_τ : HasDerivAt (fun s ↦ E_fn (R τ) s) (L (0, 1)) τ := by
    simpa [Function.comp_def, Function.uncurry] using
      hF.comp_hasDerivAt_of_eq τ ((hasDerivAt_const τ (R τ)).prodMk (hasDerivAt_id τ)) rfl
  have hd_comp : HasDerivAt (fun s ↦ E_fn (R s) s) (L (R', 1)) τ := by
    simpa [Function.comp_def, Function.uncurry] using
      hF.comp_hasDerivAt_of_eq τ (hR.prodMk (hasDerivAt_id τ)) rfl
  have huniq : L (R', 1) = P_fn (R τ) * θ₀' := hd_comp.unique hE_d
  rw [show (R', (1 : ℝ)) = R' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) from by ext <;> simp,
    L.map_add, L.map_smul, smul_eq_mul, hR', hθ'_eq] at huniq
  rw [hd_τ.deriv, hd_R.deriv]
  exact ⟨hR', by linarith [show P_fn (R τ) * (P_fn (R τ) / R τ) = (P_fn (R τ)) ^ 2 / R τ by ring]⟩

/-- Inviscid Burgers' equation from the TTbar parametrization and Lorentz boost, valid for an
arbitrary momentum profile `P(R)` (in particular `P(R) = 2 * π * p / R`, `p ∈ ℤ`). -/
theorem burgers_equation_of_implicit {R₀ E₀ P₀ τ R' θ₀' : ℝ}
    {R θ₀ : ℝ → ℝ} {E_fn : ℝ → ℝ → ℝ} {P_fn : ℝ → ℝ}
    (hR₀ : 0 < R₀) (hR : HasDerivAt R R' τ) (hR_ne : R τ ≠ 0) (hθ : HasDerivAt θ₀ θ₀' τ)
    (hE_diff : DifferentiableAt ℝ (Function.uncurry E_fn) (R τ, τ))
    (hpos : ∀ᶠ s in 𝓝 τ, 0 < R s + s * E_fn (R s) s)
    (hsq : ∀ᶠ s in 𝓝 τ, (R s + s * E_fn (R s) s) ^ 2 - (s * P_fn (R s)) ^ 2 = R₀ ^ 2)
    (htanh : ∀ᶠ s in 𝓝 τ, Real.tanh (θ₀ s) = s * P_fn (R s) / (R s + s * E_fn (R s) s))
    (hE_eq : ∀ᶠ s in 𝓝 τ, E_fn (R s) s = Real.cosh (θ₀ s) * E₀ + Real.sinh (θ₀ s) * P₀)
    (hP_eq : ∀ᶠ s in 𝓝 τ, P_fn (R s) = Real.sinh (θ₀ s) * E₀ + Real.cosh (θ₀ s) * P₀) :
    R' = -E_fn (R τ) τ ∧ deriv (fun s ↦ E_fn (R τ) s) τ =
      E_fn (R τ) τ * deriv (fun r ↦ E_fn r τ) (R τ) + (P_fn (R τ)) ^ 2 / R τ := by
  have hCS : ∀ᶠ s in 𝓝 τ, R s + s * E_fn (R s) s = R₀ * Real.cosh (θ₀ s) ∧
      s * P_fn (R s) = R₀ * Real.sinh (θ₀ s) := by
    filter_upwards [hpos, hsq, htanh] with s hp hq ht
    have hc : 0 < Real.cosh (θ₀ s) := Real.cosh_pos _
    have h1 : 1 - Real.tanh (θ₀ s) ^ 2 = (1 / Real.cosh (θ₀ s)) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc.ne']
      linarith [Real.cosh_sq_sub_sinh_sq (θ₀ s)]
    have h2 : (R₀ / (R s + s * E_fn (R s) s)) ^ 2 = (1 / Real.cosh (θ₀ s)) ^ 2 := by
      rw [← h1, ht]; field_simp [hp.ne']; linarith [hq]
    have hd := (sq_eq_sq₀ (div_pos hR₀ hp).le (div_pos one_pos hc).le).mp h2
    have hC : R s + s * E_fn (R s) s = R₀ * Real.cosh (θ₀ s) := by
      field_simp [hp.ne', hc.ne'] at hd; linarith
    exact ⟨hC, by
      rw [show s * P_fn (R s) = (R s + s * E_fn (R s) s) * Real.tanh (θ₀ s) by
        rw [ht]; field_simp [hp.ne'], hC, Real.tanh_eq_sinh_div_cosh]; field_simp [hc.ne']⟩
  exact burgers_equation_of_characteristic hR hR_ne hθ hE_diff hE_eq hP_eq
    (hCS.mono fun _ h ↦ h.1) (hCS.mono fun _ h ↦ h.2)

/-! ### Concrete Intended-Domain Quantum NLIE Witness (`α = 3 / 2 > 1`) -/

/-- Smooth bounded upper contour `y ↦ (1 + tanh y) / 2 + i * (π / 2)` for the NLIE witness. -/
noncomputable def witnessContour1 (y : ℝ) : ℂ :=
  (((1 + Real.tanh y) / 2 : ℝ) : ℂ) + I * (Real.pi / 2)
/-- Constant contour `y ↦ i * (π / 2)` for the NLIE witness. -/
noncomputable def witnessContour2 (_ : ℝ) : ℂ := I * (Real.pi / 2)
/-- Explicit counting function vanishing on `im = π / 2` and equal to `nlieRHS` off it. -/
noncomputable def witnessCountingFun (α m R₀ k : ℝ) (z : ℂ) : ℂ :=
  if z.im = Real.pi / 2 then 0 else
    nlieRHS (sgKernelComplex α) (drivingTerm m R₀ k) witnessContour1 witnessContour2 (fun _ ↦ 0) z

lemma witnessContour1_def : witnessContour1 = fun y : ℝ ↦
    (((1 + Real.tanh y) / 2 : ℝ) : ℂ) + I * (Real.pi / 2) := by rfl
lemma witnessContour2_def : witnessContour2 = fun _ : ℝ ↦ I * (Real.pi / 2) := by rfl
lemma witnessCountingFun_def (α m R₀ k : ℝ) (z : ℂ) : witnessCountingFun α m R₀ k z =
    if z.im = Real.pi / 2 then 0 else nlieRHS (sgKernelComplex α) (drivingTerm m R₀ k)
      witnessContour1 witnessContour2 (fun _ ↦ 0) z := by rfl

@[simp] lemma witnessContour1_im (y : ℝ) : (witnessContour1 y).im = Real.pi / 2 := by
  simp [witnessContour1_def]
@[simp] lemma witnessContour2_im (y : ℝ) : (witnessContour2 y).im = Real.pi / 2 := by
  simp [witnessContour2_def]
@[simp] lemma deriv_witnessContour2 (y : ℝ) : deriv witnessContour2 y = 0 := by
  rw [witnessContour2_def, deriv_const]

lemma hasDerivAt_witnessContour1 (y : ℝ) :
    HasDerivAt witnessContour1 (((1 / Real.cosh y ^ 2 / 2 : ℝ) : ℂ)) y := by
  have hr : HasDerivAt (fun t : ℝ ↦ (1 + Real.tanh t) / 2) (1 / Real.cosh y ^ 2 / 2) y := by
    simpa [zero_add] using ((hasDerivAt_const y (1 : ℝ)).add (Real.hasDerivAt_tanh y)).div_const 2
  exact (by simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one,
      Complex.real_smul, mul_one] using Complex.ofRealCLM.hasDerivAt.scomp y hr :
    HasDerivAt (fun t : ℝ ↦ (((1 + Real.tanh t) / 2 : ℝ) : ℂ))
      (((1 / Real.cosh y ^ 2 / 2 : ℝ) : ℂ)) y).add_const (I * ((Real.pi : ℂ) / 2))

lemma deriv_witnessContour1 (y : ℝ) :
    deriv witnessContour1 y = ((1 / Real.cosh y ^ 2 / 2 : ℝ) : ℂ) :=
  (hasDerivAt_witnessContour1 y).deriv

lemma witnessCountingFun_of_im_eq {α m R₀ k : ℝ} {z : ℂ} (hz : z.im = Real.pi / 2) :
    witnessCountingFun α m R₀ k z = 0 := by simp [witnessCountingFun_def, hz]
lemma witnessCountingFun_of_im_ne {α m R₀ k : ℝ} {z : ℂ} (hz : z.im ≠ Real.pi / 2) :
    witnessCountingFun α m R₀ k z = nlieRHS (sgKernelComplex α) (drivingTerm m R₀ k)
      witnessContour1 witnessContour2 (fun _ ↦ 0) z := by simp [witnessCountingFun_def, hz]

private lemma continuous_witnessContour1 : Continuous witnessContour1 := by
  rw [witnessContour1_def]; exact (Complex.continuous_ofReal.comp
    ((continuous_const.add Real.continuous_tanh).div_const 2)).add continuous_const
private lemma cosh_I_mul_pi_div_two : cosh (I * ((Real.pi : ℂ) / 2)) = 0 := by
  rw [mul_comm, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
private lemma sinh_I_mul_pi_div_two : sinh (I * ((Real.pi : ℂ) / 2)) = I := by
  rw [mul_comm, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
private lemma witnessCountingFun_log_on_contour1 (α m R₀ k y : ℝ) :
    log (1 + exp (-witnessCountingFun α m R₀ k (witnessContour1 y))) = ((Real.log 2 : ℝ) : ℂ) := by
  rw [witnessCountingFun_of_im_eq (witnessContour1_im y), neg_zero, Complex.exp_zero,
    one_add_one_eq_two, ← Complex.ofReal_ofNat 2, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]

private lemma tendsto_witnessContour1_atBot :
    Filter.Tendsto witnessContour1 Filter.atBot (𝓝 (I * (Real.pi / 2))) := by
  simpa [witnessContour1_def] using ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((tendsto_const_nhds.add Real.tendsto_tanh_atBot).div_const 2))).add tendsto_const_nhds :
      Filter.Tendsto (fun y : ℝ ↦ (((1 + Real.tanh y) / 2 : ℝ) : ℂ) + I * (Real.pi / 2))
        Filter.atBot (𝓝 ((((1 + (-1 : ℝ)) / 2 : ℝ) : ℂ) + I * (Real.pi / 2))))

private lemma tendsto_witnessContour1_atTop :
    Filter.Tendsto witnessContour1 Filter.atTop (𝓝 (1 + I * (Real.pi / 2))) := by
  simpa [witnessContour1_def] using ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((tendsto_const_nhds.add Real.tendsto_tanh_atTop).div_const 2))).add tendsto_const_nhds :
      Filter.Tendsto (fun y : ℝ ↦ (((1 + Real.tanh y) / 2 : ℝ) : ℂ) + I * (Real.pi / 2))
        Filter.atTop (𝓝 ((((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) + I * (Real.pi / 2))))

private lemma integrable_deriv_witnessContour1_mul {g : ℝ → ℂ} (hg_cont : Continuous g)
    (M : ℝ) (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ M) :
    Integrable fun y : ℝ ↦ deriv witnessContour1 y * g y := by
  have hcont : Continuous fun y : ℝ ↦ deriv witnessContour1 y := by
    simp_rw [deriv_witnessContour1]
    exact Complex.continuous_ofReal.comp ((continuous_const.div (Real.continuous_cosh.pow 2)
      (fun y ↦ pow_ne_zero 2 (Real.cosh_pos y).ne')).div_const 2)
  refine ((TauCeti.integrable_exp_neg_mul_abs (a := 2) two_pos).const_mul (2 * max M 0)).mono'
    (hcont.mul hg_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  have hcosh_ge : Real.exp |y| ≤ 2 * Real.cosh y := by
    rw [Real.cosh_eq]; rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-y)]
    · rw [abs_of_nonpos hy]; linarith [Real.exp_pos y]
  have hcosh_sq : Real.exp (2 * |y|) ≤ 4 * Real.cosh y ^ 2 := by
    rw [show 2 * |y| = |y| + |y| by ring, Real.exp_add]; nlinarith [Real.exp_pos |y|]
  have hd_bd : ‖deriv witnessContour1 y‖ ≤ 2 * Real.exp (-(2 * |y|)) := by
    rw [deriv_witnessContour1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / Real.cosh y ^ 2 / 2), Real.exp_neg,
      show (1 / Real.cosh y ^ 2 / 2 : ℝ) = 1 / (2 * Real.cosh y ^ 2) by ring,
      show 2 * (Real.exp (2 * |y|))⁻¹ = 1 / (Real.exp (2 * |y|) / 2) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  calc ‖deriv witnessContour1 y * g y‖ = ‖deriv witnessContour1 y‖ * ‖g y‖ := norm_mul _ _
    _ ≤ (2 * Real.exp (-(2 * |y|))) * max M 0 :=
        mul_le_mul hd_bd ((hg_bd y).trans (le_max_left M 0)) (norm_nonneg _) (by positivity)
    _ = 2 * max M 0 * Real.exp (-(2 * |y|)) := by ring

private lemma witnessContour1_sinh_cosh_bound (y : ℝ) :
    ‖sinh (witnessContour1 y)‖ ≤ (Real.exp 1 + 1) / 2 ∧
      ‖cosh (witnessContour1 y)‖ ≤ (Real.exp 1 + 1) / 2 := by
  set x : ℝ := (1 + Real.tanh y) / 2
  have hx1 : x ≤ 1 := by dsimp only [x]; linarith [Real.tanh_lt_one y]
  have hx0 : 0 ≤ x := by dsimp only [x]; linarith [Real.neg_one_lt_tanh y]
  have hs : sinh (witnessContour1 y) = I * Real.cosh x := by
    rw [witnessContour1_def, Complex.sinh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      cosh_I_mul_pi_div_two, sinh_I_mul_pi_div_two]; ring
  have hc : cosh (witnessContour1 y) = I * Real.sinh x := by
    rw [witnessContour1_def, Complex.cosh_add, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      cosh_I_mul_pi_div_two, sinh_I_mul_pi_div_two]; ring
  have hcosh_le : Real.cosh x ≤ (Real.exp 1 + 1) / 2 := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr hx1, Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]
  have hsinh_le : |Real.sinh x| ≤ Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq, abs_le]
    constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]
  refine ⟨by rw [hs, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos x)]; exact hcosh_le, ?_⟩
  rw [hc, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hsinh_le.trans hcosh_le

private lemma witnessContour1_ftc {F f : ℂ → ℂ} {a b : ℂ} (M : ℝ)
    (hF : ∀ z, HasDerivAt F (f z) z) (hf_cont : Continuous f)
    (hf_bd : ∀ y, ‖f (witnessContour1 y)‖ ≤ M)
    (hbot : Filter.Tendsto (F ∘ witnessContour1) Filter.atBot (𝓝 a))
    (htop : Filter.Tendsto (F ∘ witnessContour1) Filter.atTop (𝓝 b)) :
    (∫ y : ℝ, deriv witnessContour1 y * f (witnessContour1 y)) = b - a :=
  integral_of_hasDerivAt_of_tendsto (fun y ↦ by
    simpa [smul_eq_mul, (hasDerivAt_witnessContour1 y).deriv] using
      (hF (witnessContour1 y)).scomp y (hasDerivAt_witnessContour1 y))
    (integrable_deriv_witnessContour1_mul (hf_cont.comp continuous_witnessContour1) M hf_bd)
    hbot htop

/-- `witnessCountingFun α m R₀ k` solves the NLIE on `{θ : ℂ | |θ.im| < π / 12}` along
`(witnessContour1, witnessContour2)`. -/
theorem isNLIESolutionOn_witnessCountingFun (α m R₀ k : ℝ) :
    IsNLIESolutionOn {θ : ℂ | |θ.im| < Real.pi / 12} (sgKernelComplex α)
      (drivingTerm m R₀ k) witnessContour1 witnessContour2 (witnessCountingFun α m R₀ k) := by
  intro θ hθ
  have him : θ.im ≠ Real.pi / 2 := fun heq ↦ by
    have hlt : |θ.im| < Real.pi / 12 := hθ
    rw [heq, abs_of_pos (by positivity : 0 < Real.pi / 2)] at hlt; linarith [Real.pi_pos]
  rw [witnessCountingFun_of_im_ne him, nlieRHS_def, nlieRHS_def]; simp [witnessCountingFun_of_im_eq]

/-- All four energy-momentum integrability guards hold on `(witnessContour1, witnessContour2)`. -/
theorem integrable_witnessContour_energy_momentum (α m R₀ k : ℝ) :
    (Integrable fun y ↦ deriv witnessContour1 y * cosh (witnessContour1 y) *
      log (1 + exp (-witnessCountingFun α m R₀ k (witnessContour1 y)))) ∧
    (Integrable fun y ↦ deriv witnessContour1 y * sinh (witnessContour1 y) *
      log (1 + exp (-witnessCountingFun α m R₀ k (witnessContour1 y)))) ∧
    (Integrable fun y ↦ deriv witnessContour2 y * cosh (witnessContour2 y) *
      log (1 + exp (witnessCountingFun α m R₀ k (witnessContour2 y)))) ∧
    (Integrable fun y ↦ deriv witnessContour2 y * sinh (witnessContour2 y) *
      log (1 + exp (witnessCountingFun α m R₀ k (witnessContour2 y)))) := by
  simp_rw [mul_assoc, witnessCountingFun_log_on_contour1]
  refine ⟨integrable_deriv_witnessContour1_mul
      ((Complex.continuous_cosh.comp continuous_witnessContour1).mul continuous_const)
      ((Real.exp 1 + 1) / 2 * ‖((Real.log 2 : ℝ) : ℂ)‖) (fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (witnessContour1_sinh_cosh_bound y).2 (norm_nonneg _)),
    integrable_deriv_witnessContour1_mul
      ((Complex.continuous_sinh.comp continuous_witnessContour1).mul continuous_const)
      ((Real.exp 1 + 1) / 2 * ‖((Real.log 2 : ℝ) : ℂ)‖) (fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (witnessContour1_sinh_cosh_bound y).1 (norm_nonneg _)),
    by simp, by simp⟩

/-- Kernel integrability along `(witnessContour1, witnessContour2)` whenever
`|θ.im| + π / 2 ≤ B < min π (π / α)`. -/
theorem integrable_witnessContour_sgKernelComplex {α B : ℝ} (hα : 0 < α)
    (hB : B + Real.pi / 2 < min Real.pi (Real.pi / α)) (m R₀ k : ℝ) {θ : ℂ} (hθ : |θ.im| ≤ B) :
    (Integrable fun y ↦ deriv witnessContour1 y * sgKernelComplex α (θ - witnessContour1 y) *
      log (1 + exp (-witnessCountingFun α m R₀ k (witnessContour1 y)))) ∧
    (Integrable fun y ↦ deriv witnessContour2 y * sgKernelComplex α (θ - witnessContour2 y) *
      log (1 + exp (witnessCountingFun α m R₀ k (witnessContour2 y)))) := by
  have him_bd (y : ℝ) : |(θ - witnessContour1 y).im| ≤ B + Real.pi / 2 := by
    rw [Complex.sub_im, witnessContour1_im]
    calc |θ.im - Real.pi / 2| ≤ |θ.im| + |Real.pi / 2| := abs_sub _ _
      _ = |θ.im| + Real.pi / 2 := by rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]
      _ ≤ B + Real.pi / 2 := by linarith
  have hcont_K : Continuous fun y ↦ sgKernelComplex α (θ - witnessContour1 y) :=
    (continuousOn_sgKernelComplex hα).comp_continuous
      (continuous_const.sub continuous_witnessContour1) (fun y ↦ (him_bd y).trans_lt hB)
  simp_rw [mul_assoc, witnessCountingFun_log_on_contour1]
  refine ⟨integrable_deriv_witnessContour1_mul (hcont_K.mul continuous_const)
    (max (|1 - α| * Real.exp 1) 2 / Real.pi / (min Real.pi (Real.pi / α) - (B + Real.pi / 2)) *
      ‖((Real.log 2 : ℝ) : ℂ)‖) (fun y ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right
        (norm_sgKernelComplex_le_of_abs_im_le hα hB (him_bd y)) (norm_nonneg _)), by simp⟩

/-- Exact energy evaluation for the witness state via the Fundamental Theorem of Calculus. -/
theorem nlieEnergy_witnessCountingFun (α m R₀ k : ℝ) :
    nlieEnergy m witnessContour1 witnessContour2 (witnessCountingFun α m R₀ k) =
      ((m * Real.log 2 / (2 * Real.pi) * Real.sinh 1 : ℝ) : ℂ) := by
  have h1 : cosh (1 + I * (Real.pi / 2)) = I * Real.sinh 1 := by
    rw [Complex.cosh_add, cosh_I_mul_pi_div_two, sinh_I_mul_pi_div_two,
      ← Complex.ofReal_one, ← Complex.ofReal_sinh]; ring
  have hftc := witnessContour1_ftc ((Real.exp 1 + 1) / 2) Complex.hasDerivAt_cosh
    Complex.continuous_sinh (fun y ↦ (witnessContour1_sinh_cosh_bound y).1)
    (cosh_I_mul_pi_div_two ▸ Complex.continuous_cosh.continuousAt.tendsto.comp
      tendsto_witnessContour1_atBot)
    (h1 ▸ Complex.continuous_cosh.continuousAt.tendsto.comp tendsto_witnessContour1_atTop)
  rw [nlieEnergy_def]; simp_rw [witnessCountingFun_log_on_contour1, deriv_witnessContour2, zero_mul,
    integral_zero, zero_div, sub_zero, integral_mul_const, hftc, sub_zero]
  push_cast; field_simp [two_pi_I_ne_zero]

/-- Exact momentum evaluation for the witness state via the Fundamental Theorem of Calculus. -/
theorem nlieMomentum_witnessCountingFun (α m R₀ k : ℝ) :
    nlieMomentum m witnessContour1 witnessContour2 (witnessCountingFun α m R₀ k) =
      ((m * Real.log 2 / (2 * Real.pi) * (Real.cosh 1 - 1) : ℝ) : ℂ) := by
  have h1 : sinh (1 + I * (Real.pi / 2)) = I * Real.cosh 1 := by
    rw [Complex.sinh_add, cosh_I_mul_pi_div_two, sinh_I_mul_pi_div_two,
      ← Complex.ofReal_one, ← Complex.ofReal_cosh]; ring
  have hftc := witnessContour1_ftc ((Real.exp 1 + 1) / 2) Complex.hasDerivAt_sinh
    Complex.continuous_cosh (fun y ↦ (witnessContour1_sinh_cosh_bound y).2)
    (sinh_I_mul_pi_div_two ▸ Complex.continuous_sinh.continuousAt.tendsto.comp
      tendsto_witnessContour1_atBot)
    (h1 ▸ Complex.continuous_sinh.continuousAt.tendsto.comp tendsto_witnessContour1_atTop)
  rw [nlieMomentum_def]; simp_rw [witnessCountingFun_log_on_contour1, deriv_witnessContour2,
    zero_mul, integral_zero, zero_div, sub_zero, integral_mul_const, hftc]
  push_cast; field_simp [two_pi_I_ne_zero]

/-- Concrete non-vacuous intended-domain witness at `α = 3 / 2 > 1` on the analyticity strip
`S = {θ : ℂ | |θ.im| < π / 12}`, verifying the NLIE, all six `Integrable` guards, exact energy
and momentum values, and `0 < cosh 1 - 1 < sinh 1`. -/
theorem exists_nlie_excited_witness (m R₀ k : ℝ) :
    let α : ℝ := 3 / 2; let S : Set ℂ := {θ : ℂ | |θ.im| < Real.pi / 12}
    let f := witnessCountingFun α m R₀ k
    1 < α ∧ IsNLIESolutionOn S (sgKernelComplex α) (drivingTerm m R₀ k)
        witnessContour1 witnessContour2 f ∧
      (∀ θ ∈ S, Integrable fun y ↦ deriv witnessContour1 y *
        sgKernelComplex α (θ - witnessContour1 y) * log (1 + exp (-f (witnessContour1 y)))) ∧
      (∀ θ ∈ S, Integrable fun y ↦ deriv witnessContour2 y *
        sgKernelComplex α (θ - witnessContour2 y) * log (1 + exp (f (witnessContour2 y)))) ∧
      (Integrable fun y ↦ deriv witnessContour1 y * cosh (witnessContour1 y) *
        log (1 + exp (-f (witnessContour1 y)))) ∧
      (Integrable fun y ↦ deriv witnessContour1 y * sinh (witnessContour1 y) *
        log (1 + exp (-f (witnessContour1 y)))) ∧
      (Integrable fun y ↦ deriv witnessContour2 y * cosh (witnessContour2 y) *
        log (1 + exp (f (witnessContour2 y)))) ∧
      (Integrable fun y ↦ deriv witnessContour2 y * sinh (witnessContour2 y) *
        log (1 + exp (f (witnessContour2 y)))) ∧
      nlieEnergy m witnessContour1 witnessContour2 f =
        ((m * Real.log 2 / (2 * Real.pi) * Real.sinh 1 : ℝ) : ℂ) ∧
      nlieMomentum m witnessContour1 witnessContour2 f =
        ((m * Real.log 2 / (2 * Real.pi) * (Real.cosh 1 - 1) : ℝ) : ℂ) ∧
      0 < Real.cosh 1 - 1 ∧ Real.cosh 1 - 1 < Real.sinh 1 := by
  intro α S f
  have hB : Real.pi / 12 + Real.pi / 2 < min Real.pi (Real.pi / α) :=
    lt_min_iff.mpr ⟨by linarith [Real.pi_pos], by dsimp only [α]; linarith [Real.pi_pos]⟩
  have hK := fun θ (hθ : θ ∈ S) ↦ integrable_witnessContour_sgKernelComplex
    (by norm_num : (0 : ℝ) < α) hB m R₀ k (le_of_lt hθ)
  obtain ⟨hC1, hS1, hC2, hS2⟩ := integrable_witnessContour_energy_momentum α m R₀ k
  have hcosh1 : 0 < Real.cosh 1 - 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [sub_pos, Real.cosh_eq]; linarith [Real.exp_pos (-1 : ℝ)]
  have hlt1 : Real.cosh 1 - 1 < Real.sinh 1 := by
    linarith [Real.cosh_sub_sinh 1, Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  exact ⟨by norm_num, isNLIESolutionOn_witnessCountingFun α m R₀ k,
    fun θ hθ ↦ (hK θ hθ).1, fun θ hθ ↦ (hK θ hθ).2, hC1, hS1, hC2, hS2,
    nlieEnergy_witnessCountingFun α m R₀ k, nlieMomentum_witnessCountingFun α m R₀ k, hcosh1, hlt1⟩

end Papers.arxiv_2212_13957
