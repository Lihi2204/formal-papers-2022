module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Singularity-Cancellation Incomplete Gamma Integral (`arXiv:2202.10363v1`, Appendix A)

This module formalizes Appendix A (`Content/Append_1.tex`, `eq:IncompleteGammaSolution`) and
its half-line and `h → 0` / `T → ∞` limit (`Content/CF.tex`) for Reza Aghazadeh Ayoubi and
Umberto Spagnolini, *Performance of dense wireless networks in 5G and beyond using stochastic
geometry* (`arXiv:2202.10363v1`).

## Main declarations

- `Papers.arxiv_2202_10363.hasSum_regularizedLowerGamma`,
  `Papers.arxiv_2202_10363.regularizedLowerGamma_eq_tsum`: power series expansion for
  `regularizedLowerGamma a z` and its specialization to `a = -α` for `0 < α < 1`.
- `Papers.arxiv_2202_10363.neg_I_mul_cpow_eq`,
  `Papers.arxiv_2202_10363.neg_I_mul_cpow_mul_gamma_neg`: principal-branch evaluation of
  `(-i μ)^α` and `-((-i μ)^α Γ(-α))` in terms of `|μ|^α`, `cAlpha α`, and `sign μ * tan(π α / 2)`.
- `Papers.arxiv_2202_10363.intervalIntegrable_one_sub_exp_div_rpow`,
  `Papers.arxiv_2202_10363.integral_one_sub_exp_div_rpow_eq_tsum`,
  `Papers.arxiv_2202_10363.integral_one_sub_exp_div_rpow_eq_regularizedLowerGamma`,
  `Papers.arxiv_2202_10363.tendsto_incompleteGamma_antideriv_at_zero`: integrability, series
  evaluation, incomplete-gamma representation, and `ε → 0⁺` singularity cancellation for
  `∫₀^T (1 - exp(i μ t)) / t^(α + 1) dt`.
- `Papers.arxiv_2202_10363.integrableOn_one_sub_exp_div_rpow_Ioi`,
  `Papers.arxiv_2202_10363.integral_Ioi_one_sub_exp_div_rpow_eq_cAlpha`,
  `Papers.arxiv_2202_10363.integral_Ioi_one_sub_exp_div_rpow_eq`,
  `Papers.arxiv_2202_10363.tendsto_regularizedLowerGamma_atTop`: half-line improper integral
  evaluation and the `T → ∞` limit `P(-α, -i μ T) → 1`.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/Append_1.tex`, `sec:A---SingularityPoint`, `eq:IncompleteGammaSolution`.
- `Content/CF.tex`, `subsec:SpecificCases` (`h → 0` limit `P(-α, -i μ T) → 1`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval Nat

namespace Papers.arxiv_2202_10363

/-! ### Power series for `regularizedLowerGamma` -/

private lemma neg_ofReal_ne_neg_natCast {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ n : ℕ, -(α : ℂ) ≠ -(n : ℂ) := by
  intro n h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.natCast_re, neg_inj] at hre
  rcases n with _ | n
  · simp only [Nat.cast_zero] at hre
    linarith
  · have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith

/-- Power series expansion of the normalized lower incomplete gamma function
`P(a, z) = (z^a / Γ(a)) ∑_{k ≥ 0} (-z)^k / (k! (a + k))` away from nonpositive integers. -/
theorem hasSum_regularizedLowerGamma {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (z ^ a / Complex.Gamma a) * ((-z) ^ k / ((k ! : ℂ) * (a + k))))
      (regularizedLowerGamma a z) := by
  rw [regularizedLowerGamma_def]
  have h := (Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha z).mul_left (z ^ a)
  refine h.congr_fun fun k ↦ ?_
  rw [div_eq_mul_inv, mul_assoc]

/-- Infinite-series representation of `regularizedLowerGamma (-α) z` for `0 < α < 1`. -/
theorem regularizedLowerGamma_eq_tsum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℂ) :
    regularizedLowerGamma (-(α : ℂ)) z =
      (z ^ (-(α : ℂ)) / Complex.Gamma (-(α : ℂ))) *
        ∑' k : ℕ, (-z) ^ k / ((k ! : ℂ) * (-(α : ℂ) + k)) := by
  have h := (hasSum_regularizedLowerGamma (neg_ofReal_ne_neg_natCast hα0 hα1) z).tsum_eq
  rw [← h, tsum_mul_left]

/-! ### Complex power branch evaluation for `-i μ` -/

private lemma neg_I_cpow_ofReal (α : ℝ) :
    (-Complex.I) ^ (α : ℂ) =
      (Real.cos (Real.pi * α / 2) : ℂ) - Complex.I * (Real.sin (Real.pi * α / 2) : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)]
  have hlog : Complex.log (-Complex.I) = -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_I]
  have harg : Complex.log (-Complex.I) * (α : ℂ) =
      ((- (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I := by
    rw [hlog]
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_neg, Complex.cos_neg, Complex.ofReal_sin,
    Complex.sin_neg]
  ring

private lemma I_cpow_ofReal (α : ℝ) :
    Complex.I ^ (α : ℂ) =
      (Real.cos (Real.pi * α / 2) : ℂ) + Complex.I * (Real.sin (Real.pi * α / 2) : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]
  have hlog : Complex.log Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_I]
  have harg : Complex.log Complex.I * (α : ℂ) = ((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hlog]
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Principal-branch evaluation of `(-i μ)^α` for `0 < α < 1` and `μ ≠ 0`. -/
theorem neg_I_mul_cpow_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {μ : ℝ} (hμ : μ ≠ 0) :
    (-Complex.I * (μ : ℂ)) ^ (α : ℂ) =
      ((|μ| ^ α * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign μ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
  have hcos : Real.cos (Real.pi * α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  have hcosC : (Real.cos (Real.pi * α / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  rcases lt_or_gt_of_ne hμ with hμ_neg | hμ_pos
  · have hmul : -Complex.I * (μ : ℂ) = ((-μ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, TauCeti.ofReal_mul_cpow (neg_nonneg.mpr hμ_neg.le),
      ← Complex.ofReal_cpow (neg_nonneg.mpr hμ_neg.le), abs_of_neg hμ_neg, Real.sign_of_neg hμ_neg,
      I_cpow_ofReal, Real.tan_eq_sin_div_cos]
    simp only [Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [hcosC]
    ring
  · have hmul : -Complex.I * (μ : ℂ) = (μ : ℂ) * (-Complex.I) := mul_comm _ _
    rw [hmul, TauCeti.ofReal_mul_cpow hμ_pos.le, ← Complex.ofReal_cpow hμ_pos.le,
      abs_of_pos hμ_pos, Real.sign_of_pos hμ_pos, neg_I_cpow_ofReal, Real.tan_eq_sin_div_cos]
    simp only [Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_div]
    field_simp [hcosC]

/-- Normalization identity `-((-i μ)^α Γ(-α)) = (|μ|^α / (α C_α)) (1 - i sign(μ) tan(π α / 2))`
for `0 < α < 1` and `μ ≠ 0`. -/
theorem neg_I_mul_cpow_mul_gamma_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℝ} (hμ : μ ≠ 0) :
    -((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) =
      ((|μ| ^ α / (α * cAlpha α) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign μ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
  rw [neg_I_mul_cpow_eq hα0 hα1 hμ, show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal]
  have hinv := inv_cAlpha_eq_neg_mul_gamma_neg hα0
  have hcoeff : -(|μ| ^ α * Real.cos (Real.pi * α / 2)) * Real.Gamma (-α) =
      |μ| ^ α / (α * cAlpha α) := by
    have h1 : -(Real.cos (Real.pi * α / 2) * Real.Gamma (-α)) = (α * cAlpha α)⁻¹ := by
      rw [mul_inv, hinv]
      field_simp [hα0.ne']
    calc
      -(|μ| ^ α * Real.cos (Real.pi * α / 2)) * Real.Gamma (-α) =
          |μ| ^ α * (-(Real.cos (Real.pi * α / 2) * Real.Gamma (-α))) := by ring
      _ = |μ| ^ α * (α * cAlpha α)⁻¹ := by rw [h1]
      _ = |μ| ^ α / (α * cAlpha α) := (div_eq_mul_inv _ _).symm
  have hcoeffC : -((|μ| ^ α * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) *
      (Real.Gamma (-α) : ℂ) = ((|μ| ^ α / (α * cAlpha α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal hcoeff
  calc
    -(((|μ| ^ α * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign μ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
        (Real.Gamma (-α) : ℂ))
        = (-((|μ| ^ α * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) * (Real.Gamma (-α) : ℂ)) *
            (1 - Complex.I * (Real.sign μ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
          ring
    _ = ((|μ| ^ α / (α * cAlpha α) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign μ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
        rw [hcoeffC]

/-! ### Singularity-cancellation integral on `[0, T]` (`eq:IncompleteGammaSolution`) -/

private lemma norm_one_sub_exp_mul_I_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤ |θ| ^ 2 := by
    have hexp : (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I) =
        ((1 - Real.cos θ : ℝ) : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_neg]
      ring
    rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hcos : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      have hmul : 2 * (θ / 2) = θ := by ring
      rw [hmul] at h2
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hid : (1 - Real.cos θ) ^ 2 + (-Real.sin θ) ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      have hid1 : (1 - Real.cos θ) ^ 2 + (-Real.sin θ) ^ 2 = 2 * (1 - Real.cos θ) := by
        linear_combination Real.sin_sq_add_cos_sq θ
      rw [hid1, hcos]
      ring
    rw [hid]
    have hsin : |2 * Real.sin (θ / 2)| ≤ |θ| := by
      calc
        |2 * Real.sin (θ / 2)| = 2 * |Real.sin (θ / 2)| := by
          rw [abs_mul, abs_of_pos (two_pos (α := ℝ))]
        _ ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
        _ = |θ| := by rw [abs_div, abs_of_pos (two_pos (α := ℝ))]; ring
    rw [← sq_abs (2 * Real.sin (θ / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)), abs_nonneg θ]

/-- On any compact interval `[0, T]` with `0 ≤ T`, the singularity at `t = 0` of
`(1 - exp(i μ t)) / t^(α + 1)` cancels to order `t^(-α)`, making the integrand integrable
for `α < 1`. -/
theorem intervalIntegrable_one_sub_exp_div_rpow {α : ℝ} (hα1 : α < 1)
    (μ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun t : ℝ ↦ (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ))
      volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hint : IntegrableOn (fun t : ℝ ↦ |μ| * t ^ (-α)) (Ioc 0 T) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul |μ|
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ))
      (Ioc 0 T) := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) ?_ ?_
    · intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')).continuousWithinAt
    · intro t ht
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ht.1.ne'))
  refine hint.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have hden : ‖(t : ℂ) ^ (α + 1 : ℂ)‖ = t ^ (α + 1) := by
    rw [show (α + 1 : ℂ) = ((α + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.ofReal_re]
  rw [norm_div, hden]
  calc
    ‖1 - Complex.exp ((μ * t : ℝ) * Complex.I)‖ / t ^ (α + 1)
        ≤ |μ * t| / t ^ (α + 1) := by
      gcongr
      simpa [Complex.ofReal_mul] using norm_one_sub_exp_mul_I_le (μ * t)
    _ = |μ| * (t ^ (1 : ℝ) * t ^ (-(α + 1))) := by
      rw [abs_mul, abs_of_pos ht0, div_eq_mul_inv, Real.rpow_neg ht0.le, Real.rpow_one]
      ring
    _ = |μ| * t ^ (-α) := by
      rw [← Real.rpow_add ht0]
      ring_nf

/-- Termwise series evaluation of `∫₀^T (1 - exp(i μ t)) / t^(α + 1) dt` for `α < 1`
and `0 < T`. -/
theorem integral_one_sub_exp_div_rpow_eq_tsum {α : ℝ} (hα1 : α < 1)
    (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ) =
      -∑' k : ℕ, (Complex.I * (μ : ℂ)) ^ (k + 1) * (T : ℂ) ^ ((k + 1 : ℂ) - α) /
        ((((k + 1).factorial : ℝ) : ℂ) * ((k + 1 : ℂ) - α)) := by
  let F : ℕ → ℝ → ℂ := fun k t ↦
    -((Complex.I * (μ : ℂ)) ^ (k + 1) / (((k + 1).factorial : ℝ) : ℂ)) *
      (t : ℂ) ^ ((k : ℂ) - α)
  let bound : ℕ → ℝ → ℝ := fun k t ↦ (|μ| * ((|μ| * T) ^ k / (k ! : ℝ))) * t ^ (-α)
  have hterm (k : ℕ) : ∫ t in (0 : ℝ)..T, F k t =
      -((Complex.I * (μ : ℂ)) ^ (k + 1) * (T : ℂ) ^ ((k + 1 : ℂ) - α) /
        ((((k + 1).factorial : ℝ) : ℂ) * ((k + 1 : ℂ) - α))) := by
    have hre : -1 < ((k : ℂ) - α).re := by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hne : (k : ℂ) - (α : ℂ) + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re,
        Complex.one_re, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have heq : (F k) = fun t : ℝ ↦
        -((Complex.I * (μ : ℂ)) ^ (k + 1) / (((k + 1).factorial : ℝ) : ℂ)) *
          (t : ℂ) ^ ((k : ℂ) - α) := rfl
    rw [heq, intervalIntegral.integral_const_mul, integral_cpow (Or.inl hre),
      Complex.ofReal_zero, Complex.zero_cpow hne, sub_zero,
      show (k : ℂ) - (α : ℂ) + 1 = (k + 1 : ℂ) - α by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Ι 0 T)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine ContinuousOn.mul continuousOn_const fun t ht ↦ ?_
    rw [uIoc_of_le hT.le] at ht
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')).continuousWithinAt
  have h_bound (k : ℕ) : ∀ᵐ t ∂volume, t ∈ Ι 0 T → ‖F k t‖ ≤ bound k t := by
    filter_upwards with t ht
    rw [uIoc_of_le hT.le] at ht
    have ht0 : 0 < t := ht.1
    have htT : t ≤ T := ht.2
    have hnormF : ‖F k t‖ = (|μ| ^ (k + 1) / ((k + 1).factorial : ℝ)) * t ^ ((k : ℝ) - α) := by
      simp only [F, neg_mul, norm_neg, norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hfac : |((k + 1).factorial : ℝ)| = ((k + 1).factorial : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, hfac]
      simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
    have hfact : (k ! : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hrpow : t ^ ((k : ℝ) - α) = t ^ (k : ℝ) * t ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add ht0]
    have htk : t ^ (k : ℝ) ≤ T ^ k := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ ht0.le htT k
    rw [hnormF, hrpow]
    calc
      (|μ| ^ (k + 1) / ((k + 1).factorial : ℝ)) * (t ^ (k : ℝ) * t ^ (-α))
          ≤ (|μ| ^ (k + 1) / (k ! : ℝ)) * (T ^ k * t ^ (-α)) := by
        gcongr
      _ = bound k t := by
        simp only [bound, mul_pow, pow_succ']
        ring
  have hsum_bound : ∀ᵐ t ∂volume, t ∈ Ι 0 T → Summable fun k ↦ bound k t :=
    Eventually.of_forall fun t _ ↦
      ((Real.summable_pow_div_factorial (|μ| * T)).mul_left |μ|).mul_right _
  have hint_bound : IntervalIntegrable (fun t ↦ ∑' k, bound k t) volume 0 T := by
    have heq : (fun t ↦ ∑' k, bound k t) =
        fun t ↦ (∑' k : ℕ, |μ| * ((|μ| * T) ^ k / (k ! : ℝ))) * t ^ (-α) := by
      ext t
      exact tsum_mul_right
    rw [heq]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have htendsto : ∀ᵐ t ∂volume, t ∈ Ι 0 T →
      HasSum (fun k ↦ F k t)
        ((1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ)) := by
    filter_upwards with t ht
    rw [uIoc_of_le hT.le] at ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hexp : HasSum (fun k : ℕ ↦ (Complex.I * (μ : ℂ) * (t : ℂ)) ^ k / (k ! : ℂ))
        (Complex.exp ((μ * t : ℝ) * Complex.I)) := by
      refine (Complex.exp_eq_exp_ℂ ▸
        NormedSpace.expSeries_div_hasSum_exp (Complex.I * (μ : ℂ) * (t : ℂ))).congr_fun
        (fun k ↦ by rfl) |>.trans_eq ?_
      rw [Complex.ofReal_mul]
      congr 1
      ring
    have hexp1 : HasSum
        (fun k : ℕ ↦ (Complex.I * (μ : ℂ) * (t : ℂ)) ^ (k + 1) / (((k + 1).factorial : ℝ) : ℂ))
        (Complex.exp ((μ * t : ℝ) * Complex.I) - 1) := by
      have h' := (hasSum_nat_add_iff' 1).mpr hexp
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one] at h'
      refine h'.congr_fun fun k ↦ ?_
      push_cast
      ring_nf
    have hdiv := (hexp1.neg).div_const ((t : ℂ) ^ (α + 1 : ℂ))
    have hlim : -(Complex.exp ((μ * t : ℝ) * Complex.I) - 1) / (t : ℂ) ^ (α + 1 : ℂ) =
        (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ) := by ring
    rw [hlim] at hdiv
    refine hdiv.congr_fun fun k ↦ ?_
    have hpow : (t : ℂ) ^ (k + 1) / (t : ℂ) ^ (α + 1 : ℂ) = (t : ℂ) ^ ((k : ℂ) - α) := by
      rw [← Complex.cpow_natCast (t : ℂ) (k + 1), ← Complex.cpow_sub _ _ ht0]
      congr 1
      push_cast
      ring
    calc
      F k t = -((Complex.I * (μ : ℂ)) ^ (k + 1) / (((k + 1).factorial : ℝ) : ℂ)) *
          ((t : ℂ) ^ (k + 1) / (t : ℂ) ^ (α + 1 : ℂ)) := by rw [hpow]
      _ = -((Complex.I * (μ : ℂ) * (t : ℂ)) ^ (k + 1) /
          (((k + 1).factorial : ℝ) : ℂ)) / (t : ℂ) ^ (α + 1 : ℂ) := by
        rw [mul_pow]
        ring
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound hsum_bound hint_bound htendsto
  rw [← hsum.tsum_eq, ← tsum_neg]
  exact tsum_congr fun k ↦ hterm k

/-- Incomplete gamma representation of the finite-horizon singularity-cancellation integral
(`Append_1.tex:4`, `eq:IncompleteGammaSolution`):
`∫₀^T (1 - exp(i μ t)) / t^(α + 1) dt = -((-i μ)^α Γ(-α) P(-α, -i μ T)) - 1 / (α T^α)`. -/
theorem integral_one_sub_exp_div_rpow_eq_regularizedLowerGamma {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {μ : ℝ} (hμ : μ ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ) =
      -((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
          regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * T)) -
        1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ)) := by
  have ha : ∀ n : ℕ, -(α : ℂ) ≠ -(n : ℂ) := neg_ofReal_ne_neg_natCast hα0 hα1
  have hΓ : Complex.Gamma (-(α : ℂ)) ≠ 0 := Complex.Gamma_ne_zero ha
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hiμ : -Complex.I * (μ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hμ)
  have hcpow : (-Complex.I * (μ : ℂ)) ^ (α : ℂ) *
      (-Complex.I * (μ : ℂ) * (T : ℂ)) ^ (-(α : ℂ)) = (T : ℂ) ^ (-(α : ℂ)) := by
    rw [show -Complex.I * (μ : ℂ) * (T : ℂ) = (T : ℂ) * (-Complex.I * (μ : ℂ)) by ring,
      TauCeti.ofReal_mul_cpow hT.le, ← mul_assoc, mul_right_comm,
      ← Complex.cpow_add _ _ hiμ, add_neg_cancel, Complex.cpow_zero, one_mul]
  let S : ℕ → ℂ := fun k ↦
    (Complex.I * (μ : ℂ) * (T : ℂ)) ^ k / ((k ! : ℂ) * (-(α : ℂ) + k))
  have hHas : HasSum S (∑' k : ℕ, S k) := by
    have hs := (hasSum_regularizedLowerGamma ha (-Complex.I * (μ : ℂ) * T)).summable
    have hmul := hs.mul_left ((-Complex.I * (μ : ℂ) * (T : ℂ)) ^ (-(α : ℂ)) /
      Complex.Gamma (-(α : ℂ)))⁻¹
    refine Summable.hasSum (hmul.congr fun k ↦ ?_)
    have hpow0 : (-Complex.I * (μ : ℂ) * (T : ℂ)) ^ (-(α : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero hiμ hT0))
    have hneg : -(-Complex.I * (μ : ℂ) * (T : ℂ)) = Complex.I * (μ : ℂ) * (T : ℂ) := by ring
    dsimp only [S]
    rw [hneg]
    exact inv_mul_cancel_left₀ (div_ne_zero hpow0 hΓ) _
  have hHas1 : HasSum (fun k : ℕ ↦ S (k + 1)) (∑' k : ℕ, S k - S 0) := by
    have h' := (hasSum_nat_add_iff' 1).mpr hHas
    simpa [Finset.range_one] using h'
  have hS0 : S 0 = -1 / (α : ℂ) := by
    simp only [S, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
    ring
  have hP : regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * T) =
      ((-Complex.I * (μ : ℂ) * (T : ℂ)) ^ (-(α : ℂ)) / Complex.Gamma (-(α : ℂ))) *
        (S 0 + ∑' k : ℕ, S (k + 1)) := by
    rw [regularizedLowerGamma_eq_tsum hα0 hα1]
    have hneg : -(-Complex.I * (μ : ℂ) * (T : ℂ)) = Complex.I * (μ : ℂ) * (T : ℂ) := by ring
    have hts : (∑' k : ℕ, (-(-Complex.I * (μ : ℂ) * (T : ℂ))) ^ k /
        ((k ! : ℂ) * (-(α : ℂ) + k))) = S 0 + ∑' k : ℕ, S (k + 1) := by
      have hts1 : (∑' k : ℕ, (-(-Complex.I * (μ : ℂ) * (T : ℂ))) ^ k /
          ((k ! : ℂ) * (-(α : ℂ) + k))) = ∑' k : ℕ, S k := by
        refine tsum_congr fun k ↦ ?_
        dsimp only [S]
        rw [hneg]
      rw [hts1, hHas1.tsum_eq]
      ring
    rw [hts]
  have hT_inv : (T : ℂ) ^ (-(α : ℂ)) / (α : ℂ) = 1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ)) := by
    rw [Complex.cpow_neg]
    ring
  rw [integral_one_sub_exp_div_rpow_eq_tsum hα1 μ hT, hP]
  have hmain : -((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
      (((-Complex.I * (μ : ℂ) * (T : ℂ)) ^ (-(α : ℂ)) / Complex.Gamma (-(α : ℂ))) *
        (S 0 + ∑' k : ℕ, S (k + 1)))) - 1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ)) =
      -((T : ℂ) ^ (-(α : ℂ)) * ∑' k : ℕ, S (k + 1)) := by
    calc
      -((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
          (((-Complex.I * (μ : ℂ) * (T : ℂ)) ^ (-(α : ℂ)) / Complex.Gamma (-(α : ℂ))) *
            (S 0 + ∑' k : ℕ, S (k + 1)))) - 1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ))
          = -(((-Complex.I * (μ : ℂ)) ^ (α : ℂ) *
              (-Complex.I * (μ : ℂ) * (T : ℂ)) ^ (-(α : ℂ))) *
              (S 0 + ∑' k : ℕ, S (k + 1))) - 1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ)) := by
            field_simp [hΓ]
      _ = -((T : ℂ) ^ (-(α : ℂ)) * (-1 / (α : ℂ) + ∑' k : ℕ, S (k + 1))) -
            (T : ℂ) ^ (-(α : ℂ)) / (α : ℂ) := by rw [hcpow, hS0, hT_inv]
      _ = -((T : ℂ) ^ (-(α : ℂ)) * ∑' k : ℕ, S (k + 1)) := by ring
  rw [hmain, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hpow : (T : ℂ) ^ (-(α : ℂ)) * (T : ℂ) ^ (k + 1) = (T : ℂ) ^ ((k + 1 : ℂ) - α) := by
    rw [← Complex.cpow_natCast (T : ℂ) (k + 1), ← Complex.cpow_add _ _ hT0]
    congr 1
    push_cast
    ring
  dsimp only [S]
  rw [← hpow]
  simp only [mul_pow, div_eq_mul_inv, mul_inv]
  push_cast
  ring

/-- The regularized antiderivative `(-i μ)^α Γ(-α) (1 - P(-α, -i μ t)) - 1 / (α t^α)`
from Appendix A (`eq:IncompleteGammaSolution`), whose `t → 0⁺` singularity cancels. -/
def incompleteGammaAntideriv (α μ t : ℝ) : ℂ :=
  (-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
      (1 - regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (t : ℂ))) -
    1 / ((α : ℂ) * (t : ℂ) ^ (α : ℂ))

theorem incompleteGammaAntideriv_def (α μ t : ℝ) :
    incompleteGammaAntideriv α μ t =
      (-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
          (1 - regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (t : ℂ))) -
        1 / ((α : ℂ) * (t : ℂ) ^ (α : ℂ)) := by
  rfl

/-- Cancellation of the `t → 0⁺` singularity in `eq:IncompleteGammaSolution`:
`F(T) - F(ε) → ∫₀^T (1 - exp(i μ t)) / t^(α + 1) dt` as `ε → 0⁺`. -/
theorem tendsto_incompleteGamma_antideriv_at_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℝ} (hμ : μ ≠ 0) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun ε : ℝ ↦ incompleteGammaAntideriv α μ T - incompleteGammaAntideriv α μ ε)
      (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..T,
        (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ))) := by
  let f : ℝ → ℂ := fun t ↦
    (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ)
  have hint : IntervalIntegrable f volume 0 T :=
    intervalIntegrable_one_sub_exp_div_rpow hα1 μ hT.le
  have hcont : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using
      intervalIntegral.continuousOn_primitive_interval' hint
        (left_mem_uIcc (a := (0 : ℝ)) (b := T))
  have htend_zero : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, f t) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hcont.continuousWithinAt (Set.left_mem_Icc.mpr hT.le)).tendsto
    rw [intervalIntegral.integral_same] at h0
    refine h0.mono_left (nhdsWithin_le_iff.mpr ?_)
    exact mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      incompleteGammaAntideriv α μ T - incompleteGammaAntideriv α μ ε =
        (∫ t in (0 : ℝ)..T, f t) - ∫ t in (0 : ℝ)..ε, f t := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hFT := integral_one_sub_exp_div_rpow_eq_regularizedLowerGamma hα0 hα1 hμ hT
    have hFε := integral_one_sub_exp_div_rpow_eq_regularizedLowerGamma hα0 hα1 hμ hε
    simp only [incompleteGammaAntideriv_def, f]
    rw [hFT, hFε]
    ring
  have hlim : Tendsto (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..T, f t) - ∫ t in (0 : ℝ)..ε, f t)
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..T, f t)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htend_zero
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-! ### Improper half-line integral (`Append_1.tex:2`) and `T → ∞` limit (`CF.tex`) -/

/-- Absolute integrability on `(0, ∞)` of `(1 - exp(i μ t)) / t^(α + 1)` for `0 < α < 1`. -/
theorem integrableOn_one_sub_exp_div_rpow_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ))
      (Ioi 0) := by
  have h1 : IntegrableOn
      (fun t : ℝ ↦ (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ))
      (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_one_sub_exp_div_rpow hα1 μ zero_le_one)
  have htail_dom : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-(α + 1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(α + 1) < -1) one_pos).const_mul 2
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ))
      (Ioi 1) := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) ?_ ?_
    · intro t (ht : 1 < t)
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
      exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht0)).continuousWithinAt
    · intro t (ht : 1 < t)
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ht0))
  have h2 : IntegrableOn
      (fun t : ℝ ↦ (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ))
      (Ioi 1) := by
    refine htail_dom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hden : ‖(t : ℂ) ^ (α + 1 : ℂ)‖ = t ^ (α + 1) := by
      rw [show (α + 1 : ℂ) = ((α + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.ofReal_re]
    have hnum : ‖1 - Complex.exp ((μ * t : ℝ) * Complex.I)‖ ≤ 2 := by
      calc
        ‖1 - Complex.exp ((μ * t : ℝ) * Complex.I)‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((μ * t : ℝ) * Complex.I)‖ := norm_sub_le _ _
        _ = 1 + 1 := by
          rw [norm_one]
          congr 1
          simpa using Complex.norm_exp_ofReal_mul_I (μ * t)
        _ = 2 := by norm_num
    rw [norm_div, hden, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
    exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg ht0.le _)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact h1.union h2

private lemma integral_Ioi_exp_neg_mul_smul_one_sub_exp {s : ℝ} (hs : 0 < s) (μ : ℝ) :
    ∫ t in Ioi (0 : ℝ),
        Real.exp (-(t * s)) • (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) =
      ((s⁻¹ - s / (s ^ 2 + μ ^ 2) : ℝ) : ℂ) +
        ((-(μ / (s ^ 2 + μ ^ 2)) : ℝ) : ℂ) * Complex.I := by
  have h1 : (-s : ℂ).re < 0 := by simpa using hs
  have h2 : (-s + μ * Complex.I : ℂ).re < 0 := by simpa using hs
  have hi1 := integrableOn_exp_mul_complex_Ioi h1 0
  have hi2 := integrableOn_exp_mul_complex_Ioi h2 0
  have heq : EqOn
      (fun t : ℝ ↦ Real.exp (-(t * s)) • (1 - Complex.exp ((μ * t : ℝ) * Complex.I)))
      (fun t : ℝ ↦ Complex.exp ((-s : ℂ) * t) - Complex.exp ((-s + μ * Complex.I) * t))
      (Ioi 0) := by
    intro t _
    simp only [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    · congr 1
      ring
    · congr 1
      ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hi1 hi2,
    integral_exp_mul_complex_Ioi h1 0, integral_exp_mul_complex_Ioi h2 0]
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsμ : (s : ℂ) ^ 2 + (μ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : s ^ 2 + μ ^ 2 ≠ 0)
  have hns : (-s + μ * Complex.I : ℂ) ≠ 0 := by
    intro h
    simpa [hs.ne'] using congrArg Complex.re h
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  field_simp [hs0, hsμ, hns]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- `cAlpha` evaluation of the half-line integral
`∫₀^∞ (1 - exp(i μ t)) / t^(α + 1) dt = (|μ|^α / (α C_α)) (1 - i sign(μ) tan(π α / 2))`
for `0 < α < 1` and `μ ≠ 0`. -/
theorem integral_Ioi_one_sub_exp_div_rpow_eq_cAlpha {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℝ} (hμ : μ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ) =
      ((|μ| ^ α / (α * cAlpha α) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign μ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ 1 - Complex.exp ((μ * t : ℝ) * Complex.I)
  have hint_orig := integrableOn_one_sub_exp_div_rpow_Ioi hα0 hα1 μ
  have heq_orig : EqOn
      (fun t : ℝ ↦ (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ))
      (fun t : ℝ ↦ t ^ (-(α + 1)) • g t) (Ioi 0) := by
    intro t (ht : 0 < t)
    simp only [g, Complex.real_smul]
    rw [show (α + 1 : ℂ) = ((α + 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ht.le,
      div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, ← Real.rpow_neg ht.le]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(α + 1)) • g t) (Ioi 0) :=
    hint_orig.congr_fun heq_orig measurableSet_Ioi
  have hα_neg : -1 < α := by linarith
  have hint_lap := TauCeti.integrableOn_rpow_smul_integral_exp_neg_mul_smul hα_neg hint
  have hL : EqOn
      (fun s : ℝ ↦ s ^ α • ∫ t in Ioi (0 : ℝ), Real.exp (-(t * s)) • g t)
      (fun s : ℝ ↦ s ^ α • (((s⁻¹ - s / (s ^ 2 + μ ^ 2) : ℝ) : ℂ) +
        ((-(μ / (s ^ 2 + μ ^ 2)) : ℝ) : ℂ) * Complex.I))
      (Ioi 0) :=
    fun s (hs : 0 < s) ↦ by simp only [g, integral_Ioi_exp_neg_mul_smul_one_sub_exp hs μ]
  have hint_lap' : IntegrableOn
      (fun s : ℝ ↦ s ^ α • (((s⁻¹ - s / (s ^ 2 + μ ^ 2) : ℝ) : ℂ) +
        ((-(μ / (s ^ 2 + μ ^ 2)) : ℝ) : ℂ) * Complex.I)) (Ioi 0) :=
    hint_lap.congr_fun hL measurableSet_Ioi
  have hlap_val :
      ∫ s in Ioi (0 : ℝ), s ^ α • (((s⁻¹ - s / (s ^ 2 + μ ^ 2) : ℝ) : ℂ) +
        ((-(μ / (s ^ 2 + μ ^ 2)) : ℝ) : ℂ) * Complex.I) =
      ((|μ| ^ α * (Real.pi / (2 * Real.sin (Real.pi * α / 2))) : ℝ) : ℂ) -
        ((Real.sign μ * |μ| ^ α * (Real.pi / (2 * Real.cos (Real.pi * α / 2))) : ℝ) : ℂ) *
          Complex.I := by
    apply Complex.ext
    · rw [← RCLike.re_to_complex, ← integral_re hint_lap']
      simp only [RCLike.re_to_complex, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im, mul_zero,
        sub_zero, zero_mul, add_zero]
      have hsub : (fun s : ℝ ↦ s ^ α * (s⁻¹ - s / (s ^ 2 + μ ^ 2))) =
          fun s : ℝ ↦ -(s ^ α * (s / (s ^ 2 + μ ^ 2) - s⁻¹)) := by
        ext s
        ring
      rw [hsub, integral_neg, TauCeti.integral_rpow_mul_div_sq_add_sq_sub_inv hα0
        (by linarith : α < 2) μ]
      ring
    · rw [← RCLike.im_to_complex, ← integral_im hint_lap']
      simp only [RCLike.im_to_complex, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, add_zero, mul_one, zero_add]
      have him : (fun s : ℝ ↦ s ^ α * -(μ / (s ^ 2 + μ ^ 2))) =
          fun s : ℝ ↦ (-μ) * (s ^ (α + 1 - 1) / (s ^ 2 + μ ^ 2)) := by
        ext s
        rw [add_sub_cancel_right]
        ring
      rw [him, integral_const_mul, TauCeti.integral_rpow_div_sq_add_sq (by linarith : 0 < α + 1)
        (by linarith : α + 1 < 2) hμ]
      have hsin_cos : Real.sin (Real.pi * (α + 1) / 2) = Real.cos (Real.pi * α / 2) := by
        rw [show Real.pi * (α + 1) / 2 = Real.pi * α / 2 + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two]
      have hsign : μ * |μ| ^ (α + 1 - 2) = Real.sign μ * |μ| ^ α := by
        rw [show α + 1 - 2 = α - 1 by ring, Real.rpow_sub_one (abs_ne_zero.mpr hμ)]
        rcases lt_or_gt_of_ne hμ with h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]
          field_simp [h.ne]
        · rw [Real.sign_of_pos h, abs_of_pos h]
          field_simp [h.ne']
      rw [hsin_cos]
      linear_combination -(Real.pi / (2 * Real.cos (Real.pi * α / 2))) * hsign
  rw [setIntegral_congr_fun measurableSet_Ioi heq_orig,
    TauCeti.integral_Ioi_rpow_neg_smul hα_neg hint,
    setIntegral_congr_fun measurableSet_Ioi hL, hlap_val]
  have hsin : Real.sin (Real.pi * α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).ne'
  have hcos : Real.cos (Real.pi * α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  have hsin' : Real.sin (α * Real.pi / 2) ≠ 0 := by rwa [mul_comm]
  have hcos' : Real.cos (α * Real.pi / 2) ≠ 0 := by rwa [mul_comm]
  have hsin_α : Real.sin (Real.pi * α) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).ne'
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hΓ_refl := Real.Gamma_mul_Gamma_one_sub α
  have hΓ_add : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα0.ne'
  have hsin_dbl : Real.sin (Real.pi * α) =
      2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) := by
    have h2 := Real.sin_two_mul (Real.pi * α / 2)
    rwa [show 2 * (Real.pi * α / 2) = Real.pi * α by ring] at h2
  have hΓ1α : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  have hre_id : (Real.Gamma (α + 1))⁻¹ * (Real.pi / (2 * Real.sin (Real.pi * α / 2))) =
      (α * cAlpha α)⁻¹ := by
    rw [hΓ_add, cAlpha_def]
    have hpi : Real.pi = Real.Gamma α * Real.Gamma (1 - α) * Real.sin (Real.pi * α) := by
      rw [hΓ_refl, div_mul_cancel₀ _ hsin_α]
    nth_rw 1 [hpi]
    rw [hsin_dbl]
    field_simp [hα0.ne', hΓα, hΓ1α, hsin, hcos, hsin', hcos']
  have him_id : (Real.Gamma (α + 1))⁻¹ * (Real.pi / (2 * Real.cos (Real.pi * α / 2))) =
      Real.tan (Real.pi * α / 2) / (α * cAlpha α) := by
    rw [hΓ_add, Real.tan_eq_sin_div_cos, cAlpha_def]
    have hpi : Real.pi = Real.Gamma α * Real.Gamma (1 - α) * Real.sin (Real.pi * α) := by
      rw [hΓ_refl, div_mul_cancel₀ _ hsin_α]
    nth_rw 1 [hpi]
    rw [hsin_dbl]
    field_simp [hα0.ne', hΓα, hΓ1α, hsin, hcos, hsin', hcos']
  rw [Complex.real_smul]
  have hreC : (((Real.Gamma (α + 1))⁻¹ : ℝ) : ℂ) *
      ((|μ| ^ α * (Real.pi / (2 * Real.sin (Real.pi * α / 2))) : ℝ) : ℂ) =
      ((|μ| ^ α * (α * cAlpha α)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    calc
      (Real.Gamma (α + 1))⁻¹ * (|μ| ^ α * (Real.pi / (2 * Real.sin (Real.pi * α / 2))))
          = |μ| ^ α * ((Real.Gamma (α + 1))⁻¹ * (Real.pi / (2 * Real.sin (Real.pi * α / 2)))) := by
            ring
      _ = |μ| ^ α * (α * cAlpha α)⁻¹ := by rw [hre_id]
  have himC : (((Real.Gamma (α + 1))⁻¹ : ℝ) : ℂ) *
      ((Real.sign μ * |μ| ^ α * (Real.pi / (2 * Real.cos (Real.pi * α / 2))) : ℝ) : ℂ) =
      ((Real.sign μ * |μ| ^ α * (Real.tan (Real.pi * α / 2) / (α * cAlpha α)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    calc
      (Real.Gamma (α + 1))⁻¹ *
          (Real.sign μ * |μ| ^ α * (Real.pi / (2 * Real.cos (Real.pi * α / 2))))
          = Real.sign μ * |μ| ^ α *
              ((Real.Gamma (α + 1))⁻¹ * (Real.pi / (2 * Real.cos (Real.pi * α / 2)))) := by
            ring
      _ = Real.sign μ * |μ| ^ α * (Real.tan (Real.pi * α / 2) / (α * cAlpha α)) := by rw [him_id]
  rw [mul_sub, ← mul_assoc, hreC, himC]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-- Evaluation of the half-line integral (`Append_1.tex:2`):
`∫₀^∞ (1 - exp(i μ t)) / t^(α + 1) dt = -((-i μ)^α Γ(-α))` for `0 < α < 1` and `μ ≠ 0`. -/
theorem integral_Ioi_one_sub_exp_div_rpow_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℝ} (hμ : μ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ) =
      -((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) := by
  rw [integral_Ioi_one_sub_exp_div_rpow_eq_cAlpha hα0 hα1 hμ,
    neg_I_mul_cpow_mul_gamma_neg hα0 hα1 hμ]

/-- Limiting behavior `P(-α, -i μ T) → 1` as `T → ∞` (`CF.tex:121, 159`) for `0 < α < 1`
and `μ ≠ 0`. -/
theorem tendsto_regularizedLowerGamma_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun T : ℝ ↦ regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * T))
      atTop (𝓝 1) := by
  let f : ℝ → ℂ := fun t ↦
    (1 - Complex.exp ((μ * t : ℝ) * Complex.I)) / (t : ℂ) ^ (α + 1 : ℂ)
  let C : ℂ := (-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))
  have hC0 : (-Complex.I * (μ : ℂ)) ^ (α : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hμ)))
  have hG0 : Complex.Gamma (-(α : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero (neg_ofReal_ne_neg_natCast hα0 hα1)
  have hC : C ≠ 0 := mul_ne_zero hC0 hG0
  have h_int : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (-C)) := by
    rw [← integral_Ioi_one_sub_exp_div_rpow_eq hα0 hα1 hμ]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_one_sub_exp_div_rpow_Ioi hα0 hα1 μ) tendsto_id
  have h_tail : Tendsto (fun T : ℝ ↦ 1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ))) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun T : ℝ ↦ ‖1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ))‖) atTop (𝓝 0) := by
      have heq : ∀ᶠ T in atTop,
          (α * T ^ α)⁻¹ = ‖1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ))‖ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le,
          show (α : ℂ) = ((α : ℝ) : ℂ) by rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hT, Complex.ofReal_re]
      exact (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hα0).const_mul_atTop hα0)).congr'
        heq
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have h_sum : Tendsto
      (fun T : ℝ ↦ (-C)⁻¹ * ((∫ t in (0 : ℝ)..T, f t) + 1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ))))
      atTop (𝓝 1) := by
    have hlim := (h_int.add h_tail).const_mul (-C)⁻¹
    simpa only [add_zero, inv_mul_cancel₀ (neg_ne_zero.mpr hC)] using hlim
  have heq : ∀ᶠ T in atTop,
      (-C)⁻¹ * ((∫ t in (0 : ℝ)..T, f t) + 1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ))) =
        regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h_eq1 :
        -((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
            regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (T : ℂ))) -
          1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ)) =
          -C * regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (T : ℂ)) -
            1 / ((α : ℂ) * (T : ℂ) ^ (α : ℂ)) := by
      dsimp only [C]
      ring
    rw [integral_one_sub_exp_div_rpow_eq_regularizedLowerGamma hα0 hα1 hμ hT, h_eq1]
    field_simp [hC]
    ring
  exact h_sum.congr' heq

end Papers.arxiv_2202_10363
