module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density and distribution function of a strictly stable law in the vicinity of
   zero", arXiv:2210.06920 (v1), https://arxiv.org/abs/2210.06920, DOI:
   https://doi.org/10.3390/math10203861. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.Distributions.Stable.Cdf
public import TauCeti.Probability.Distributions.Stable.Levy
public import TauCeti.Probability.Distributions.Stable.Operations

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Definitions and Zolotarev Parameterization "C" for Strictly Stable Laws

Formalizes the parameterization "C" characteristic function (Eq. (1)) of a strictly stable
law, bridges it to `TauCeti.Probability.stableMeasure` (including Cauchy, Gaussian, and Lévy
specializations), and defines the power-series partial sums (Eqs. (12), (38)), remainders, and
error-threshold coordinates (Eqs. (36), (49)).

## Main declarations

* `Papers.arxiv_2210_06920.IsAdmissibleParam`: admissible parameter condition `0 < α ≤ 2` and
  `|θ| ≤ min 1 (2 / α - 1)`.
* `Papers.arxiv_2210_06920.strictlyStableCF`: characteristic function in Zolotarev's
  parameterization "C".
* `Papers.arxiv_2210_06920.strictlyStableMeasure`,
  `Papers.arxiv_2210_06920.strictlyStablePDF`,
  `Papers.arxiv_2210_06920.strictlyStableCDF`: canonical probability measure, density, and CDF
  backed by `TauCeti.Probability.stableMeasure`.
* `Papers.arxiv_2210_06920.charFun_strictlyStableMeasure`: exact identification of the
  characteristic function of `strictlyStableMeasure` with `strictlyStableCF`.
* `Papers.arxiv_2210_06920.densityPartialSum`, `Papers.arxiv_2210_06920.densityRemainder`,
  `Papers.arxiv_2210_06920.densityThreshold`,
  `Papers.arxiv_2210_06920.densityThresholdRepaired`: density series partial sums, remainders,
  and threshold coordinates.
* `Papers.arxiv_2210_06920.cdfPartialSum`, `Papers.arxiv_2210_06920.cdfRemainder`,
  `Papers.arxiv_2210_06920.cdfThreshold`,
  `Papers.arxiv_2210_06920.cdfThresholdRepaired`: CDF series partial sums, remainders, and
  threshold coordinates.

## Source correspondence

* `SLAsymptotics_v3_eng.tex` (`arXiv:2210.06920v1`):
  - Eq. (1): `strictlyStableCF`, `charFun_strictlyStableMeasure`.
  - Section 2 (Eqs. (5), (8)): specializations at `α = 1`, `α = 2`,
    and `α = 1/2, θ = 1`.
  - Eq. (12): `densityPartialSum`.
  - Eq. (36): `densityThreshold`, `densityThresholdRepaired`.
  - Eq. (38): `cdfPartialSum`.
  - Eq. (49): `cdfThreshold`, `cdfThresholdRepaired`.

## Formalization notes

* At `α = 1`, `θ = ±1`, the scale vanishes (`cParamScale 1 (±1) 1 = 0`), so
  `strictlyStableMeasure 1 (±1) 1` is `Measure.dirac (±1)`, whereas `strictlyStablePDF` vanishes
  identically.
* The error bounds Eqs. (13), (39) and threshold formulas Eqs. (36), (49) require
  a factor involving `cos (π / 2 * α * θ)` when `θ ≠ 0`; both the original and repaired
  threshold coordinates are defined here.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace Papers.arxiv_2210_06920

/-! ### Admissible Parameters -/

/-- Admissible parameter domain for a strictly stable law in Zolotarev's parameterization "C":
`0 < α ≤ 2` and `|θ| ≤ min 1 (2 / α - 1)`. -/
def IsAdmissibleParam (α θ : ℝ) : Prop :=
  0 < α ∧ α ≤ 2 ∧ |θ| ≤ min 1 (2 / α - 1)

theorem isAdmissibleParam_def (α θ : ℝ) :
    IsAdmissibleParam α θ = (0 < α ∧ α ≤ 2 ∧ |θ| ≤ min 1 (2 / α - 1)) := by
  rw [IsAdmissibleParam]

@[simp]
theorem isAdmissibleParam_iff (α θ : ℝ) :
    IsAdmissibleParam α θ ↔ 0 < α ∧ α ≤ 2 ∧ |θ| ≤ min 1 (2 / α - 1) := by
  rw [isAdmissibleParam_def]

namespace IsAdmissibleParam

theorem alpha_pos {α θ : ℝ} (h : IsAdmissibleParam α θ) : 0 < α :=
  (isAdmissibleParam_iff α θ).mp h |>.1

theorem alpha_ne_zero {α θ : ℝ} (h : IsAdmissibleParam α θ) : α ≠ 0 :=
  h.alpha_pos.ne'

theorem alpha_le_two {α θ : ℝ} (h : IsAdmissibleParam α θ) : α ≤ 2 :=
  (isAdmissibleParam_iff α θ).mp h |>.2.1

theorem abs_theta_le_one {α θ : ℝ} (h : IsAdmissibleParam α θ) : |θ| ≤ 1 :=
  ((isAdmissibleParam_iff α θ).mp h |>.2.2).trans (min_le_left _ _)

theorem abs_theta_le_two_div_sub {α θ : ℝ} (h : IsAdmissibleParam α θ) :
    |θ| ≤ 2 / α - 1 :=
  ((isAdmissibleParam_iff α θ).mp h |>.2.2).trans (min_le_right _ _)

theorem neg_theta {α θ : ℝ} (h : IsAdmissibleParam α θ) : IsAdmissibleParam α (-θ) := by
  rw [isAdmissibleParam_iff, abs_neg]
  exact (isAdmissibleParam_iff α θ).mp h

theorem theta_eq_zero_of_two {θ : ℝ} (h : IsAdmissibleParam 2 θ) : θ = 0 := by
  have h1 := h.abs_theta_le_two_div_sub
  norm_num at h1
  exact h1

theorem abs_alpha_mul_theta_le_one {α θ : ℝ} (h : IsAdmissibleParam α θ) :
    |α * θ| ≤ 1 := by
  have hα := h.alpha_pos
  rw [abs_mul, abs_of_pos hα]
  rcases le_or_gt α 1 with hle | hgt
  · calc
      α * |θ| ≤ α * 1 := mul_le_mul_of_nonneg_left h.abs_theta_le_one hα.le
      _ ≤ 1 := by linarith
  · have h2 := mul_le_mul_of_nonneg_left h.abs_theta_le_two_div_sub hα.le
    rw [mul_sub, mul_div_cancel₀ 2 hα.ne', mul_one] at h2
    linarith

theorem abs_pi_half_mul_le {α θ : ℝ} (h : IsAdmissibleParam α θ) :
    |π / 2 * α * θ| ≤ π / 2 := by
  have h1 : |π / 2 * α * θ| = (π / 2) * |α * θ| := by
    rw [mul_assoc, abs_mul, abs_of_pos (by positivity)]
  rw [h1]
  nlinarith [h.abs_alpha_mul_theta_le_one, pi_pos]

theorem abs_pi_half_mul_lt {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) : |π / 2 * α * θ| < π / 2 := by
  have hα := h.alpha_pos
  have h1 : |π / 2 * α * θ| = (π / 2) * (α * |θ|) := by
    rw [mul_assoc, abs_mul, abs_of_pos (by positivity), abs_mul, abs_of_pos hα]
  rw [h1]
  have hlt : α * |θ| < 1 := by
    rcases lt_trichotomy α 1 with hlt1 | rfl | hgt1
    · nlinarith [h.abs_theta_le_one]
    · have hθ : |θ| ≠ 1 := fun heq ↦ hdeg ⟨rfl, heq⟩
      have hle : |θ| ≤ 1 := h.abs_theta_le_one
      linarith [lt_of_le_of_ne hle hθ]
    · have h2 := mul_le_mul_of_nonneg_left h.abs_theta_le_two_div_sub hα.le
      rw [mul_sub, mul_div_cancel₀ 2 hα.ne', mul_one] at h2
      linarith
  nlinarith [pi_pos]

theorem cos_pi_half_mul_nonneg {α θ : ℝ} (h : IsAdmissibleParam α θ) :
    0 ≤ Real.cos (π / 2 * α * θ) := by
  have hab := abs_le.mp h.abs_pi_half_mul_le
  exact Real.cos_nonneg_of_mem_Icc hab

theorem cos_pi_half_mul_pos {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) : 0 < Real.cos (π / 2 * α * θ) := by
  have hab := abs_lt.mp (h.abs_pi_half_mul_lt hdeg)
  exact Real.cos_pos_of_mem_Ioo hab

end IsAdmissibleParam

/-! ### Characteristic Function in Parameterization "C" -/

/-- Characteristic function of a strictly stable law in Zolotarev's parameterization "C":
`ĝ(t, α, θ, λ) = exp (-λ |t|^α exp (-i (π/2) α θ sign t))`. -/
def strictlyStableCF (t α θ lam : ℝ) : ℂ :=
  Complex.exp (-(lam : ℂ) * ((|t| ^ α : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((π / 2 * α * θ * Real.sign t : ℝ) : ℂ)))

theorem strictlyStableCF_def (t α θ lam : ℝ) :
    strictlyStableCF t α θ lam =
      Complex.exp (-(lam : ℂ) * ((|t| ^ α : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((π / 2 * α * θ * Real.sign t : ℝ) : ℂ))) := by
  rw [strictlyStableCF]

@[simp]
theorem strictlyStableCF_zero {α : ℝ} (hα : α ≠ 0) (θ lam : ℝ) :
    strictlyStableCF 0 α θ lam = 1 := by
  simp [strictlyStableCF_def, Real.zero_rpow hα]

theorem strictlyStableCF_eq_exp_re_im (t α θ lam : ℝ) :
    strictlyStableCF t α θ lam =
      Complex.exp
        ((-(lam * |t| ^ α * Real.cos (π / 2 * α * θ)) : ℝ) +
          ((lam * |t| ^ α * Real.sign t * Real.sin (π / 2 * α * θ) : ℝ) : ℂ) *
            Complex.I) := by
  rw [strictlyStableCF_def]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases hα0 : α = 0
    · subst hα0
      simp [Real.rpow_zero]
    · simp [Real.zero_rpow hα0]
  · congr 1
    have hsg : Real.sign t = -1 ∨ Real.sign t = 1 := Real.sign_apply_eq_of_ne_zero t ht
    have harg :
        Complex.exp (-Complex.I * ((π / 2 * α * θ * Real.sign t : ℝ) : ℂ)) =
          (Real.cos (π / 2 * α * θ) : ℂ) -
            ((Real.sign t * Real.sin (π / 2 * α * θ) : ℝ) : ℂ) * Complex.I := by
      have hmul : -Complex.I * ((π / 2 * α * θ * Real.sign t : ℝ) : ℂ) =
          ((-(π / 2 * α * θ * Real.sign t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hmul, Complex.exp_mul_I]
      rcases hsg with h | h
      · simp only [h, mul_neg, mul_one, neg_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      · simp only [h, mul_one, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
    rw [harg]
    push_cast
    ring

theorem strictlyStableCF_pos_t {t : ℝ} (ht : 0 < t) (α θ lam : ℝ) :
    strictlyStableCF t α θ lam =
      Complex.exp (-(lam : ℂ) * ((t ^ α : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((π / 2 * α * θ : ℝ) : ℂ))) := by
  rw [strictlyStableCF_def, abs_of_pos ht, Real.sign_of_pos ht, mul_one]

theorem strictlyStableCF_neg_t (t α θ lam : ℝ) :
    strictlyStableCF (-t) α θ lam = starRingEnd ℂ (strictlyStableCF t α θ lam) := by
  rw [strictlyStableCF_eq_exp_re_im, strictlyStableCF_eq_exp_re_im, ← Complex.exp_conj]
  congr 1
  simp only [abs_neg, Real.sign_neg, mul_neg, neg_mul, map_add, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]

theorem strictlyStableCF_neg_theta (t α θ lam : ℝ) :
    strictlyStableCF t α (-θ) lam = starRingEnd ℂ (strictlyStableCF t α θ lam) := by
  rw [strictlyStableCF_eq_exp_re_im, strictlyStableCF_eq_exp_re_im, ← Complex.exp_conj]
  congr 1
  simp only [mul_neg, neg_mul, Real.cos_neg, Real.sin_neg, map_add, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]

theorem norm_strictlyStableCF (t α θ lam : ℝ) :
    ‖strictlyStableCF t α θ lam‖ = Real.exp (-(lam * |t| ^ α * Real.cos (π / 2 * α * θ))) := by
  rw [strictlyStableCF_eq_exp_re_im, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero]

theorem continuous_strictlyStableCF {α : ℝ} (hα : 0 < α) (θ lam : ℝ) :
    Continuous (fun t : ℝ ↦ strictlyStableCF t α θ lam) := by
  have heq : (fun t : ℝ ↦ strictlyStableCF t α θ lam) = fun t : ℝ ↦
      Complex.exp ((-(lam * |t| ^ α * Real.cos (π / 2 * α * θ)) : ℝ) +
        ((lam * (Real.sign t * |t| ^ α) * Real.sin (π / 2 * α * θ) : ℝ) : ℂ) * Complex.I) := by
    funext t
    rw [strictlyStableCF_eq_exp_re_im]
    ring_nf
  rw [heq]
  refine Complex.continuous_exp.comp ?_
  have h1 : Continuous (fun t : ℝ ↦ |t| ^ α) := continuous_abs.rpow_const (fun _ ↦ Or.inr hα.le)
  have h2 : Continuous (fun t : ℝ ↦ Real.sign t * |t| ^ α) := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · have htend : Filter.Tendsto (fun x : ℝ ↦ Real.sign x * |x| ^ α) (nhds 0) (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (g := fun x : ℝ ↦ |x| ^ α) (fun _ ↦ norm_nonneg _) ?_ ?_)
        · intro x
          rw [Real.norm_eq_abs, abs_mul]
          have hs : |Real.sign x| ≤ 1 := by
            rcases Real.sign_apply_eq x with h | h | h <;> simp [h]
          have hnn : 0 ≤ |x| ^ α := Real.rpow_nonneg (abs_nonneg x) α
          calc
            |Real.sign x| * abs (|x| ^ α) = |Real.sign x| * (|x| ^ α) := by rw [abs_of_nonneg hnn]
            _ ≤ 1 * (|x| ^ α) := mul_le_mul_of_nonneg_right hs hnn
            _ = |x| ^ α := one_mul _
        · have h0 : |(0 : ℝ)| ^ α = 0 := by simp [Real.zero_rpow hα.ne']
          conv_rhs => rw [← h0]
          exact h1.continuousAt.tendsto
      simpa [ContinuousAt, Real.sign_zero, zero_mul] using htend
    · have hs : (fun x : ℝ ↦ Real.sign x * |x| ^ α) =ᶠ[nhds t]
          fun x : ℝ ↦ Real.sign t * |x| ^ α := by
        rcases ht.lt_or_gt with hlt | hgt
        · filter_upwards [eventually_lt_nhds hlt] with x hx
          rw [Real.sign_of_neg hx, Real.sign_of_neg hlt]
        · filter_upwards [eventually_gt_nhds hgt] with x hx
          rw [Real.sign_of_pos hx, Real.sign_of_pos hgt]
      exact (continuousAt_const.mul h1.continuousAt).congr_of_eventuallyEq hs
  refine Continuous.add ?_ (Continuous.mul ?_ continuous_const)
  · exact Complex.continuous_ofReal.comp ((continuous_const.mul h1).mul continuous_const).neg
  · exact Complex.continuous_ofReal.comp ((continuous_const.mul h2).mul continuous_const)

/-! ### Bridge to `TauCeti.Probability.stableMeasure` -/

/-- Nolan `S₀` skewness parameter `β` corresponding to parameterization "C" `(α, θ)`. -/
def cParamSkew (α θ : ℝ) : ℝ :=
  if α = 1 ∨ α = 2 then 0 else Real.tan (π / 2 * α * θ) / Real.tan (π / 2 * α)

/-- Nolan `S₀` nonnegative scale `s` corresponding to parameterization "C" `(α, θ, λ)`. -/
def cParamScale (α θ lam : ℝ) : ℝ≥0 :=
  Real.toNNReal (if α = 1 then lam * Real.cos (π / 2 * θ)
    else (lam * Real.cos (π / 2 * α * θ)) ^ α⁻¹)

/-- Nolan `S₀` location `m` corresponding to parameterization "C" `(α, θ, λ)`. -/
def cParamLoc (α θ lam : ℝ) : ℝ :=
  if α = 1 then lam * Real.sin (π / 2 * θ)
  else if α = 2 then 0
  else (cParamScale α θ lam : ℝ) * Real.tan (π / 2 * α * θ)

theorem cParamSkew_def (α θ : ℝ) :
    cParamSkew α θ =
      if α = 1 ∨ α = 2 then 0 else Real.tan (π / 2 * α * θ) / Real.tan (π / 2 * α) := by
  rw [cParamSkew]

theorem cParamScale_def (α θ lam : ℝ) :
    cParamScale α θ lam =
      Real.toNNReal (if α = 1 then lam * Real.cos (π / 2 * θ)
        else (lam * Real.cos (π / 2 * α * θ)) ^ α⁻¹) := by
  rw [cParamScale]

theorem cParamLoc_def (α θ lam : ℝ) :
    cParamLoc α θ lam =
      if α = 1 then lam * Real.sin (π / 2 * θ)
      else if α = 2 then 0
      else (cParamScale α θ lam : ℝ) * Real.tan (π / 2 * α * θ) := by
  rw [cParamLoc]

@[simp]
theorem cParamSkew_one (θ : ℝ) : cParamSkew 1 θ = 0 := by
  simp [cParamSkew_def]

@[simp]
theorem cParamSkew_two (θ : ℝ) : cParamSkew 2 θ = 0 := by
  simp [cParamSkew_def]

@[simp]
theorem cParamScale_one (θ lam : ℝ) :
    cParamScale 1 θ lam = Real.toNNReal (lam * Real.cos (π / 2 * θ)) := by
  simp [cParamScale_def]

@[simp]
theorem cParamLoc_one (θ lam : ℝ) :
    cParamLoc 1 θ lam = lam * Real.sin (π / 2 * θ) := by
  simp [cParamLoc_def]

@[simp]
theorem cParamScale_two (lam : ℝ) :
    cParamScale 2 0 lam = Real.toNNReal (lam ^ (2⁻¹ : ℝ)) := by
  simp [cParamScale_def]

@[simp]
theorem cParamLoc_two (θ lam : ℝ) : cParamLoc 2 θ lam = 0 := by
  simp [cParamLoc_def]

theorem abs_cParamSkew_le_one {α θ : ℝ} (h : IsAdmissibleParam α θ) :
    |cParamSkew α θ| ≤ 1 := by
  rw [cParamSkew_def]
  split_ifs with h12
  · simp
  push Not at h12
  have hα0 : 0 < α := h.alpha_pos
  have hα2 : α < 2 := lt_of_le_of_ne h.alpha_le_two h12.2
  have hab : |π / 2 * α * θ| < π / 2 := h.abs_pi_half_mul_lt (fun ⟨ha1, _⟩ ↦ h12.1 ha1)
  have htan_nn : ∀ y : ℝ, 0 ≤ y → y < π / 2 → 0 ≤ Real.tan y := fun y hy0 hy1 ↦ by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hy1⟩).le
  have htan_abs : |Real.tan (π / 2 * α * θ)| ≤ |Real.tan (π / 2 * α)| := by
    have htan_eq : |Real.tan (π / 2 * α * θ)| = Real.tan |π / 2 * α * θ| := by
      rcases le_total 0 (π / 2 * α * θ) with hx | hx
      · rw [abs_of_nonneg hx, abs_of_nonneg (htan_nn _ hx (abs_lt.mp hab).2)]
      · have hneg : 0 ≤ -(π / 2 * α * θ) := neg_nonneg.mpr hx
        have hlt_pi2 : -(π / 2 * α * θ) < π / 2 := by
          rw [abs_of_nonpos hx] at hab; exact hab
        rw [← abs_neg, ← Real.tan_neg, abs_of_nonpos hx, abs_of_nonneg (htan_nn _ hneg hlt_pi2)]
    rw [htan_eq]
    rcases lt_or_gt_of_ne h12.1 with hlt1 | hgt1
    · have ha_pos : 0 < π / 2 * α := by positivity
      have ha_lt : π / 2 * α < π / 2 := by nlinarith [pi_pos]
      have htan_pos : 0 < Real.tan (π / 2 * α) := Real.tan_pos_of_pos_of_lt_pi_div_two ha_pos ha_lt
      rw [abs_of_pos htan_pos]
      have harg_le : |π / 2 * α * θ| ≤ π / 2 * α := by
        rw [mul_assoc, abs_mul, abs_of_pos (by positivity), abs_mul, abs_of_pos hα0, ← mul_assoc]
        nlinarith [h.abs_theta_le_one, pi_pos]
      rcases eq_or_lt_of_le harg_le with heq | hlt'
      · rw [heq]
      · exact (Real.strictMonoOn_tan (a := |π / 2 * α * θ|)
          ⟨by linarith [abs_nonneg (π / 2 * α * θ), pi_pos], hab⟩
          ⟨by linarith [pi_pos], ha_lt⟩ hlt').le
    · have hpi2_pos : 0 < π - π / 2 * α := by nlinarith [pi_pos]
      have hpi2_lt : π - π / 2 * α < π / 2 := by nlinarith [pi_pos]
      have htan_neg : Real.tan (π / 2 * α) = -Real.tan (π - π / 2 * α) := by
        rw [Real.tan_pi_sub, neg_neg]
      have htan_pos : 0 < Real.tan (π - π / 2 * α) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two hpi2_pos hpi2_lt
      rw [htan_neg, abs_neg, abs_of_pos htan_pos]
      have harg_le : |π / 2 * α * θ| ≤ π - π / 2 * α := by
        rw [mul_assoc, abs_mul, abs_of_pos (by positivity), abs_mul, abs_of_pos hα0]
        have h2 := mul_le_mul_of_nonneg_left h.abs_theta_le_two_div_sub hα0.le
        rw [mul_sub, mul_div_cancel₀ 2 hα0.ne', mul_one] at h2
        nlinarith [pi_pos]
      rcases eq_or_lt_of_le harg_le with heq | hlt'
      · rw [heq]
      · exact (Real.strictMonoOn_tan (a := |π / 2 * α * θ|)
          ⟨by linarith [abs_nonneg (π / 2 * α * θ), pi_pos], hab⟩
          ⟨by linarith [pi_pos], hpi2_lt⟩ hlt').le
  rw [abs_div]
  have hne : Real.tan (π / 2 * α) ≠ 0 := by
    rcases lt_or_gt_of_ne h12.1 with hlt1 | hgt1
    · exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
        (by nlinarith [pi_pos])).ne'
    · rw [← neg_ne_zero, ← Real.tan_pi_sub]
      exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])).ne'
  exact (div_le_one (abs_pos.mpr hne)).mpr htan_abs

theorem cParamScale_pos {α θ lam : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (hlam : 0 < lam) : 0 < cParamScale α θ lam := by
  rw [cParamScale_def, Real.toNNReal_pos]
  split_ifs with h1
  · subst h1
    have hcos := h.cos_pi_half_mul_pos hdeg
    simpa using mul_pos hlam hcos
  · have hcos := h.cos_pi_half_mul_pos hdeg
    exact Real.rpow_pos_of_pos (mul_pos hlam hcos) _

theorem coe_cParamScale_rpow {α θ lam : ℝ} (h : IsAdmissibleParam α θ) (hlam : 0 < lam)
    (h1 : α ≠ 1) : ((cParamScale α θ lam : ℝ)) ^ α = lam * Real.cos (π / 2 * α * θ) := by
  have hcos : 0 ≤ Real.cos (π / 2 * α * θ) := h.cos_pi_half_mul_nonneg
  have hprod : 0 ≤ lam * Real.cos (π / 2 * α * θ) := mul_nonneg hlam.le hcos
  have hpow_nn : 0 ≤ (lam * Real.cos (π / 2 * α * θ)) ^ α⁻¹ := Real.rpow_nonneg hprod _
  rw [cParamScale_def, ite_eq_right h1, Real.coe_toNNReal _ hpow_nn,
    ← Real.rpow_mul hprod, inv_mul_cancel₀ h.alpha_ne_zero, Real.rpow_one]

/-- Strictly stable probability measure in Zolotarev's parameterization "C", defined on top of
`TauCeti.Probability.stableMeasure`. -/
def strictlyStableMeasure (α θ lam : ℝ) : Measure ℝ :=
  TauCeti.Probability.stableMeasure α (cParamSkew α θ) (cParamScale α θ lam)
    (cParamLoc α θ lam)

/-- Probability density function `g(x, α, θ)` of the standard (`λ = 1`) strictly stable law,
defined via `TauCeti.Probability.stablePDFReal`. -/
def strictlyStablePDF (α θ x : ℝ) : ℝ :=
  TauCeti.Probability.stablePDFReal α (cParamSkew α θ) (cParamScale α θ 1)
    (cParamLoc α θ 1) x

/-- Cumulative distribution function `G(x, α, θ)` of the standard (`λ = 1`) strictly stable law,
defined via `ProbabilityTheory.cdf`. -/
def strictlyStableCDF (α θ x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (strictlyStableMeasure α θ 1) x

theorem strictlyStableMeasure_def (α θ lam : ℝ) :
    strictlyStableMeasure α θ lam =
      TauCeti.Probability.stableMeasure α (cParamSkew α θ) (cParamScale α θ lam)
        (cParamLoc α θ lam) := by
  rw [strictlyStableMeasure]

theorem strictlyStablePDF_def (α θ x : ℝ) :
    strictlyStablePDF α θ x =
      TauCeti.Probability.stablePDFReal α (cParamSkew α θ) (cParamScale α θ 1)
        (cParamLoc α θ 1) x := by
  rw [strictlyStablePDF]

theorem strictlyStableCDF_def (α θ x : ℝ) :
    strictlyStableCDF α θ x = ProbabilityTheory.cdf (strictlyStableMeasure α θ 1) x := by
  rw [strictlyStableCDF]

theorem isProbabilityMeasure_strictlyStableMeasure {α θ lam : ℝ}
    (h : IsAdmissibleParam α θ) : IsProbabilityMeasure (strictlyStableMeasure α θ lam) :=
  TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨h.alpha_pos, h.alpha_le_two⟩
    (abs_cParamSkew_le_one h) _ _

instance instIsFiniteMeasureStrictlyStableMeasure (α θ lam : ℝ) :
    IsFiniteMeasure (strictlyStableMeasure α θ lam) := by
  rw [strictlyStableMeasure_def]
  infer_instance

theorem charFun_strictlyStableMeasure {α θ lam : ℝ} (h : IsAdmissibleParam α θ)
    (hlam : 0 < lam) (t : ℝ) :
    charFun (strictlyStableMeasure α θ lam) t = strictlyStableCF t α θ lam := by
  rw [strictlyStableMeasure_def, TauCeti.Probability.charFun_stableMeasure
    ⟨h.alpha_pos, h.alpha_le_two⟩ (abs_cParamSkew_le_one h)]
  rcases eq_or_ne α 1 with rfl | hα1
  · simp only [cParamLoc_one, cParamScale_one, cParamSkew_one]
    have hcos : 0 ≤ Real.cos (π / 2 * θ) := by
      simpa using h.cos_pi_half_mul_nonneg
    have hcoe : ((Real.toNNReal (lam * Real.cos (π / 2 * θ)) : ℝ≥0) : ℝ) =
        lam * Real.cos (π / 2 * θ) :=
      Real.coe_toNNReal _ (mul_nonneg hlam.le hcos)
    rw [TauCeti.Probability.stableCharacteristicExponent_one_zero, hcoe]
    rw [strictlyStableCF_eq_exp_re_im]
    congr 1
    have hst : |t| * Real.sign t = t := by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [abs_of_neg ht, Real.sign_of_neg ht]; ring
      · simp
      · rw [abs_of_pos ht, Real.sign_of_pos ht]; ring
    have hre_abs : |lam * Real.cos (π / 2 * θ) * t| = lam * Real.cos (π / 2 * θ) * |t| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hlam.le hcos)]
    simp only [Real.rpow_one, mul_one]
    rw [hre_abs]
    have him_eq : lam * |t| * Real.sign t * Real.sin (π / 2 * θ) =
        lam * Real.sin (π / 2 * θ) * t := by
      calc
        lam * |t| * Real.sign t * Real.sin (π / 2 * θ)
            = lam * Real.sin (π / 2 * θ) * (|t| * Real.sign t) := by ring
        _ = lam * Real.sin (π / 2 * θ) * t := by rw [hst]
    rw [him_eq]
    push_cast
    ring
  · rcases eq_or_ne α 2 with rfl | hα2
    · have hθ : θ = 0 := h.theta_eq_zero_of_two
      subst hθ
      simp only [cParamLoc_two, zero_mul, Complex.ofReal_zero, zero_add,
        TauCeti.Probability.stableCharacteristicExponent_two, cParamScale_two]
      have hcoe : ((Real.toNNReal (lam ^ (2⁻¹ : ℝ)) : ℝ≥0) : ℝ) = lam ^ (2⁻¹ : ℝ) :=
        Real.coe_toNNReal _ (Real.rpow_nonneg hlam.le _)
      rw [hcoe, strictlyStableCF_eq_exp_re_im]
      congr 1
      have hsq : (lam ^ (2⁻¹ : ℝ) * t) ^ 2 = lam * |t| ^ (2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (lam ^ (2⁻¹ : ℝ)) 2, ← Real.rpow_mul hlam.le,
          show (2⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_two, sq_abs]
      simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, Complex.ofReal_zero, zero_mul,
        add_zero, hsq, Complex.ofReal_neg]
    · have hs_eq : ((cParamScale α θ lam : ℝ)) ^ α = lam * Real.cos (π / 2 * α * θ) :=
        coe_cParamScale_rpow h hlam hα1
      have hloc_eq : cParamLoc α θ lam =
          cParamSkew α θ * (cParamScale α θ lam : ℝ) * Real.tan (π * α / 2) := by
        rw [cParamLoc_def, ite_eq_right hα1, ite_eq_right hα2, cParamSkew_def,
          ite_eq_right (not_or.mpr ⟨hα1, hα2⟩)]
        have htan_ne : Real.tan (π / 2 * α) ≠ 0 := by
          rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
          · exact (Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos (half_pos pi_pos) h.alpha_pos)
              (by nlinarith [h.alpha_pos, pi_pos])).ne'
          · have hαlt : α < 2 := lt_of_le_of_ne h.alpha_le_two hα2
            rw [← neg_ne_zero, ← Real.tan_pi_sub]
            exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [pi_pos])
              (by nlinarith [pi_pos])).ne'
        rw [show π * α / 2 = π / 2 * α by ring]
        field_simp [htan_ne]
        rw [show π * α / 2 = π / 2 * α by ring, mul_div_cancel_right₀ _ htan_ne]
      have hs1_zero : TauCeti.Probability.stableS1Location α (cParamSkew α θ)
          (cParamScale α θ lam) (cParamLoc α θ lam) = 0 := by
        rw [TauCeti.Probability.stableS1Location_of_ne_one hα1, hloc_eq, sub_self]
      rw [TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
        hα1 h.alpha_ne_zero, hs1_zero, zero_mul, zero_add]
      rw [strictlyStableCF_eq_exp_re_im]
      congr 1
      have hs_nn : 0 ≤ (cParamScale α θ lam : ℝ) := NNReal.coe_nonneg _
      have habs : |(cParamScale α θ lam : ℝ) * t| ^ α =
          (cParamScale α θ lam : ℝ) ^ α * |t| ^ α := by
        rw [abs_mul, abs_of_nonneg hs_nn, Real.mul_rpow hs_nn (abs_nonneg t)]
      have htan_cancel : cParamSkew α θ * Real.tan (π * α / 2) = Real.tan (π / 2 * α * θ) := by
        rw [cParamSkew_def, ite_eq_right (not_or.mpr ⟨hα1, hα2⟩),
          show π * α / 2 = π / 2 * α by ring]
        have htan_ne : Real.tan (π / 2 * α) ≠ 0 := by
          rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
          · exact (Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos (half_pos pi_pos) h.alpha_pos)
              (by nlinarith [h.alpha_pos, pi_pos])).ne'
          · have hαlt : α < 2 := lt_of_le_of_ne h.alpha_le_two hα2
            rw [← neg_ne_zero, ← Real.tan_pi_sub]
            exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [pi_pos])
              (by nlinarith [pi_pos])).ne'
        exact div_mul_cancel₀ _ htan_ne
      have hcos_ne : Real.cos (π / 2 * α * θ) ≠ 0 :=
        (h.cos_pi_half_mul_pos (fun ⟨ha1, _⟩ ↦ hα1 ha1)).ne'
      have him_eq : cParamSkew α θ * Real.sign t * |(cParamScale α θ lam : ℝ) * t| ^ α *
          Real.tan (π * α / 2) =
          lam * |t| ^ α * Real.sign t * Real.sin (π / 2 * α * θ) := by
        rw [habs, hs_eq]
        calc
          cParamSkew α θ * Real.sign t * (lam * Real.cos (π / 2 * α * θ) * |t| ^ α) *
              Real.tan (π * α / 2)
              = (cParamSkew α θ * Real.tan (π * α / 2)) * Real.cos (π / 2 * α * θ) *
                  (lam * |t| ^ α * Real.sign t) := by ring
          _ = Real.tan (π / 2 * α * θ) * Real.cos (π / 2 * α * θ) *
                  (lam * |t| ^ α * Real.sign t) := by rw [htan_cancel]
          _ = Real.sin (π / 2 * α * θ) * (lam * |t| ^ α * Real.sign t) := by
                rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]
          _ = lam * |t| ^ α * Real.sign t * Real.sin (π / 2 * α * θ) := by ring
      rw [him_eq, habs, hs_eq]
      push_cast
      ring

theorem strictlyStableMeasure_one (θ lam : ℝ) :
    strictlyStableMeasure 1 θ lam =
      cauchyMeasure (lam * Real.sin (π / 2 * θ)) (Real.toNNReal (lam * Real.cos (π / 2 * θ))) := by
  rw [strictlyStableMeasure_def, cParamSkew_one, cParamScale_one, cParamLoc_one,
    TauCeti.Probability.stableMeasure_one_zero]

theorem strictlyStableMeasure_two (lam : ℝ) :
    strictlyStableMeasure 2 0 lam = gaussianReal 0 (2 * (Real.toNNReal (lam ^ (2⁻¹ : ℝ))) ^ 2) := by
  rw [strictlyStableMeasure_def, cParamSkew_two, cParamScale_two, cParamLoc_two,
    TauCeti.Probability.stableMeasure_two (by norm_num)]

theorem strictlyStableMeasure_one_half_one :
    strictlyStableMeasure (2⁻¹ : ℝ) 1 1 =
      TauCeti.Probability.levyMeasure 0 (Real.toNNReal (Real.cos (π / 4)) ^ 2) := by
  have harg : π / 2 * (2⁻¹ : ℝ) * 1 = π / 4 := by ring
  have htan : Real.tan (π / 2 * (2⁻¹ : ℝ)) = 1 := by
    rw [show π / 2 * (2⁻¹ : ℝ) = π / 4 by ring, Real.tan_pi_div_four]
  have hskew : cParamSkew (2⁻¹ : ℝ) 1 = 1 := by
    rw [cParamSkew_def, ite_eq_right (by norm_num), mul_one, div_self]
    rw [show π / 2 * (2⁻¹ : ℝ) = π / 4 by ring, Real.tan_pi_div_four]
    exact one_ne_zero
  have hcos_nn : 0 ≤ Real.cos (π / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hcos_pos : 0 < Real.cos (π / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hscale : cParamScale (2⁻¹ : ℝ) 1 1 = Real.toNNReal (Real.cos (π / 4)) ^ 2 := by
    rw [cParamScale_def, ite_eq_right (by norm_num), one_mul, harg, inv_inv, Real.rpow_two,
      ← Real.toNNReal_pow hcos_nn]
  have hloc : cParamLoc (2⁻¹ : ℝ) 1 1 = (cParamScale (2⁻¹ : ℝ) 1 1 : ℝ) := by
    rw [cParamLoc_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      harg, Real.tan_pi_div_four, mul_one]
  have hscale_pos : 0 < cParamScale (2⁻¹ : ℝ) 1 1 := by
    rw [hscale]
    exact pow_pos (Real.toNNReal_pos.mpr hcos_pos) 2
  rw [strictlyStableMeasure_def, hskew, hloc, hscale,
    TauCeti.Probability.stableMeasure_one_half_one (hscale ▸ hscale_pos), sub_self, NNReal.coe_pow]

theorem strictlyStablePDF_nonneg (α θ x : ℝ) : 0 ≤ strictlyStablePDF α θ x :=
  TauCeti.Probability.stablePDFReal_nonneg _ _ _ _ _

theorem continuous_strictlyStablePDF (α θ : ℝ) : Continuous (strictlyStablePDF α θ) :=
  TauCeti.Probability.continuous_stablePDFReal _ _ _ _

theorem integrable_strictlyStablePDF (α θ : ℝ) : Integrable (strictlyStablePDF α θ) :=
  TauCeti.Probability.integrable_stablePDFReal _ _ _ _

theorem strictlyStableMeasure_eq_withDensity {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) :
    strictlyStableMeasure α θ 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (strictlyStablePDF α θ x)) := by
  rw [strictlyStableMeasure_def, funext (strictlyStablePDF_def α θ)]
  exact TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α (cParamSkew α θ)
    (cParamScale_pos h hdeg one_pos) (cParamLoc α θ 1)

theorem hasDerivAt_strictlyStableCDF {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (x : ℝ) :
    HasDerivAt (strictlyStableCDF α θ) (strictlyStablePDF α θ x) x := by
  rw [funext (strictlyStableCDF_def α θ), strictlyStableMeasure_def, strictlyStablePDF_def]
  exact TauCeti.Probability.hasDerivAt_cdf_stableMeasure ⟨h.alpha_pos, h.alpha_le_two⟩
    (abs_cParamSkew_le_one h) (cParamScale_pos h hdeg one_pos) x

theorem strictlyStableCDF_sub_zero_eq_integral {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (x : ℝ) :
    strictlyStableCDF α θ x - strictlyStableCDF α θ 0 =
      ∫ ξ in (0 : ℝ)..x, strictlyStablePDF α θ ξ := by
  have hder : ∀ ξ ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (strictlyStableCDF α θ) (strictlyStablePDF α θ ξ) ξ :=
    fun ξ _ ↦ hasDerivAt_strictlyStableCDF h hdeg ξ
  have hint : IntervalIntegrable (strictlyStablePDF α θ) volume 0 x :=
    (continuous_strictlyStablePDF α θ).intervalIntegrable 0 x
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint).symm

/-! ### Series Expansions, Remainders, and Threshold Coordinates -/

/-- `N`-th partial sum `g_N^0(x, α, θ)` of the power series expansion of the density (Eq. (12)). -/
def densityPartialSum (N : ℕ) (x α θ : ℝ) : ℝ :=
  (α * π)⁻¹ * ∑ n ∈ Finset.range N,
    (x ^ n / (n.factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) *
      Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))

theorem densityPartialSum_def (N : ℕ) (x α θ : ℝ) :
    densityPartialSum N x α θ =
      (α * π)⁻¹ * ∑ n ∈ Finset.range N,
        (x ^ n / (n.factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) *
          Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) := by
  rw [densityPartialSum]

@[simp]
theorem densityPartialSum_zero (x α θ : ℝ) : densityPartialSum 0 x α θ = 0 := by
  simp [densityPartialSum_def]

theorem densityPartialSum_succ (N : ℕ) (x α θ : ℝ) :
    densityPartialSum (N + 1) x α θ =
      densityPartialSum N x α θ +
        (α * π)⁻¹ * ((x ^ N / (N.factorial : ℝ)) * Real.Gamma ((N + 1 : ℝ) / α) *
          Real.sin (π / 2 * (N + 1 : ℝ) * (1 - θ))) := by
  simp only [densityPartialSum_def, Finset.sum_range_succ, mul_add]

/-- Remainder term `R_N^0(x, α, θ) = g(x, α, θ) - g_N^0(x, α, θ)` in Theorem 1. -/
def densityRemainder (N : ℕ) (x α θ : ℝ) : ℝ :=
  strictlyStablePDF α θ x - densityPartialSum N x α θ

theorem densityRemainder_def (N : ℕ) (x α θ : ℝ) :
    densityRemainder N x α θ = strictlyStablePDF α θ x - densityPartialSum N x α θ := by
  rw [densityRemainder]

/-- Threshold coordinate `x_ε^N` defined in Eq. (36) for the density expansion. -/
def densityThreshold (N : ℕ) (α eps : ℝ) : ℝ :=
  (α * π * eps * (N.factorial : ℝ) / Real.Gamma ((N + 1 : ℝ) / α)) ^ (1 / (N : ℝ))

theorem densityThreshold_def (N : ℕ) (α eps : ℝ) :
    densityThreshold N α eps =
      (α * π * eps * (N.factorial : ℝ) / Real.Gamma ((N + 1 : ℝ) / α)) ^ (1 / (N : ℝ)) := by
  rw [densityThreshold]

/-- Repaired threshold coordinate including the `(cos (π / 2 * α * θ))^((N + 1) / (α N))` factor
needed when `θ ≠ 0`. -/
def densityThresholdRepaired (N : ℕ) (α θ eps : ℝ) : ℝ :=
  (Real.cos (π / 2 * α * θ)) ^ (((N + 1 : ℝ) / α) / (N : ℝ)) * densityThreshold N α eps

theorem densityThresholdRepaired_def (N : ℕ) (α θ eps : ℝ) :
    densityThresholdRepaired N α θ eps =
      (Real.cos (π / 2 * α * θ)) ^ (((N + 1 : ℝ) / α) / (N : ℝ)) * densityThreshold N α eps := by
  rw [densityThresholdRepaired]

/-- `N`-th partial sum `G_N^0(x, α, θ)` of the power series expansion of the CDF (Eq. (38)). -/
def cdfPartialSum (N : ℕ) (x α θ : ℝ) : ℝ :=
  (π * α)⁻¹ * ∑ n ∈ Finset.range N,
    (x ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) *
      Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))

theorem cdfPartialSum_def (N : ℕ) (x α θ : ℝ) :
    cdfPartialSum N x α θ =
      (π * α)⁻¹ * ∑ n ∈ Finset.range N,
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) *
          Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) := by
  rw [cdfPartialSum]

@[simp]
theorem cdfPartialSum_zero (x α θ : ℝ) : cdfPartialSum 0 x α θ = 0 := by
  simp [cdfPartialSum_def]

theorem cdfPartialSum_succ (N : ℕ) (x α θ : ℝ) :
    cdfPartialSum (N + 1) x α θ =
      cdfPartialSum N x α θ +
        (π * α)⁻¹ * ((x ^ (N + 1) / ((N + 1).factorial : ℝ)) * Real.Gamma ((N + 1 : ℝ) / α) *
          Real.sin (π / 2 * (N + 1 : ℝ) * (1 - θ))) := by
  simp only [cdfPartialSum_def, Finset.sum_range_succ, mul_add]

/-- Remainder term `ℛ_N^0(x, α, θ) = G(x, α, θ) - (1 - θ) / 2 - G_N^0(x, α, θ)` in Theorem 2. -/
def cdfRemainder (N : ℕ) (x α θ : ℝ) : ℝ :=
  strictlyStableCDF α θ x - (1 - θ) / 2 - cdfPartialSum N x α θ

theorem cdfRemainder_def (N : ℕ) (x α θ : ℝ) :
    cdfRemainder N x α θ = strictlyStableCDF α θ x - (1 - θ) / 2 - cdfPartialSum N x α θ := by
  rw [cdfRemainder]

/-- Threshold coordinate `x_ε^N` defined in Eq. (49) for the CDF expansion. -/
def cdfThreshold (N : ℕ) (α eps : ℝ) : ℝ :=
  (π * eps * α * ((N + 1).factorial : ℝ) / Real.Gamma ((N + 1 : ℝ) / α)) ^
    (1 / ((N + 1 : ℕ) : ℝ))

theorem cdfThreshold_def (N : ℕ) (α eps : ℝ) :
    cdfThreshold N α eps =
      (π * eps * α * ((N + 1).factorial : ℝ) / Real.Gamma ((N + 1 : ℝ) / α)) ^
        (1 / ((N + 1 : ℕ) : ℝ)) := by
  rw [cdfThreshold]

/-- Repaired CDF threshold coordinate including `(cos (π / 2 * α * θ))^(1 / α)` when `θ ≠ 0`. -/
def cdfThresholdRepaired (N : ℕ) (α θ eps : ℝ) : ℝ :=
  (Real.cos (π / 2 * α * θ)) ^ α⁻¹ * cdfThreshold N α eps

theorem cdfThresholdRepaired_def (N : ℕ) (α θ eps : ℝ) :
    cdfThresholdRepaired N α θ eps =
      (Real.cos (π / 2 * α * θ)) ^ α⁻¹ * cdfThreshold N α eps := by
  rw [cdfThresholdRepaired]

end Papers.arxiv_2210_06920
