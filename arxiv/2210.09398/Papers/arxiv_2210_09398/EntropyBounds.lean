module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Yang, Xinqiao Liu, Haoyu Wei,
   "Concentration inequalities of MLE and robust MLE", arXiv:2210.09398,
   https://arxiv.org/abs/2210.09398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09398.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Log-Moment Entropy Calculus and Subadditivity

Formalizes the log-moment entropy calculus, finite-product tensorization, and fluctuation
representation from Section 3 of Yang, Liu, and Wei (`arXiv:2210.09398`, lines 300–343):

1. **Entropy identity, centering invariance, and Jensen bound**: identification of
   `logMomentEntropy Y μ` with `μ.entropy (fun ω ↦ Real.exp (Y ω)) / ∫ ω, Real.exp (Y ω) ∂μ`,
   translation invariance `S(Y - c) = S(Y)`, nonnegativity `0 ≤ S(Y)`, and the centered bound
   `S(Y) ≤ Real.log (∫ ω, Real.exp (2 * Y ω) ∂μ)` (`\label{eq:entropyin}`).
2. **Integral representation of log-MGF**: the Cramer–Chernoff entropy integral formula
   `Real.log (∫ ω, Real.exp (t * (Y ω - ∫ x, Y x ∂μ)) ∂μ) = t * ∫ γ in (0 : ℝ)..t, S(γ Y) / γ ^ 2`
   for `0 < t` (`\label{eq:logmgf}`).
3. **Finite-product subadditivity**: tensorization of `logMomentEntropy` over `Measure.pi μ` in
   terms of the tilted expectation of coordinate replacement entropies
   `logMomentEntropy (coordReplacementDiff μ f k z) (μ k)` (`\label{eq:subadditivity}`).
4. **Fluctuation representation and tilted variance bound**: the tilted variance inequality
   `E_{sY}[(Y - E_{sY}[Y]) ^ 2] ≤ E[Y ^ 2 e^{sY}]` (`\label{eq:tilt}`) and the double-integral
   representation `S(Y) = ∫ t in (0 : ℝ)..1, ∫ s in t..1, E_{sY}[(Y - E_{sY}[Y]) ^ 2]`
   (`\label{eq:sy}`).

## Main declarations

* `Papers.«arxiv-2210.09398».tiltedExpectation_const`,
  `Papers.«arxiv-2210.09398».tiltedExpectation_mono`,
  `Papers.«arxiv-2210.09398».coordReplacementDiff_const_mul`: basic algebraic and order API.
* `Papers.«arxiv-2210.09398».logMomentEntropy_eq_measureEntropy_div`,
  `Papers.«arxiv-2210.09398».logMomentEntropy_sub_const`,
  `Papers.«arxiv-2210.09398».logMomentEntropy_nonneg`,
  `Papers.«arxiv-2210.09398».logMomentEntropy_le_log_mgf_two_mul`: functional entropy bridge,
  centering invariance, nonnegativity, and Jensen bound.
* `Papers.«arxiv-2210.09398».cgf_sub_integral_eq_mul_integral_logMomentEntropy`: integral
  representation of the centered cumulant generating function.
* `Papers.«arxiv-2210.09398».logMomentEntropy_le_tiltedExpectation_sum_coordReplacementDiff`:
  finite-product subadditivity of log-moment entropy.
* `Papers.«arxiv-2210.09398».tiltedVariance_le_integral_sq_exp`,
  `Papers.«arxiv-2210.09398».logMomentEntropy_eq_double_integral_tiltedVariance`: tilted variance
  bound and double-integral fluctuation identity.

## Source correspondence

* `main.tex` Section 3, lines 300–343:
  `\label{eq:entropyin}`, `\label{eq:logmgf}`, `\label{eq:subadditivity}`,
  `\label{eq:tilt}`, `\label{eq:sy}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace Papers.arxiv_2210_09398

/-! ### 1. Tilted Expectation, Functional Entropy Bridge, and Jensen Bound -/

section EntropyIdentities

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_exp_of_integrable_exp_two_mul {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ)
    (hExp2 : Integrable (fun ω ↦ Real.exp (2 * Y ω)) μ) :
    Integrable (fun ω ↦ Real.exp (Y ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hExp2).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable hY) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total (Y ω) 0 with hy | hy
  · exact le_add_of_le_of_nonneg (Real.exp_le_one_iff.mpr hy) (Real.exp_pos _).le
  · exact le_add_of_nonneg_of_le zero_le_one (Real.exp_le_exp.mpr (by linarith))

private lemma integrable_mul_exp_of_integrable_exp_two_mul {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ)
    (hExp2 : Integrable (fun ω ↦ Real.exp (2 * Y ω)) μ) :
    Integrable (fun ω ↦ Y ω * Real.exp (Y ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hExp2).mono'
    (hY.mul (Real.continuous_exp.comp_aestronglyMeasurable hY)) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_total (Y ω) 0 with hy | hy
  · rw [abs_of_nonpos hy]
    have h1 : -Y ω ≤ Real.exp (-Y ω) := by linarith [Real.add_one_le_exp (-Y ω)]
    have h2 : (-Y ω) * Real.exp (Y ω) ≤ 1 := by
      calc (-Y ω) * Real.exp (Y ω) ≤ Real.exp (-Y ω) * Real.exp (Y ω) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-Y ω + Y ω) := (Real.exp_add _ _).symm
        _ = 1 := by simp
    exact le_add_of_le_of_nonneg h2 (Real.exp_pos _).le
  · rw [abs_of_nonneg hy]
    have h1 : Y ω ≤ Real.exp (Y ω) := by linarith [Real.add_one_le_exp (Y ω)]
    have h2 : Y ω * Real.exp (Y ω) ≤ Real.exp (2 * Y ω) := by
      calc Y ω * Real.exp (Y ω) ≤ Real.exp (Y ω) * Real.exp (Y ω) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (Y ω + Y ω) := (Real.exp_add _ _).symm
        _ = Real.exp (2 * Y ω) := by ring_nf
    exact le_add_of_nonneg_of_le zero_le_one h2

private lemma integrable_mul_exp_of_integrable_sq_exp {μ : Measure Ω}
    {Y : Ω → ℝ} {s : ℝ} (hY : AEStronglyMeasurable Y μ)
    (hExp : Integrable (fun ω ↦ Real.exp (s * Y ω)) μ)
    (hY2Exp : Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω)) μ) :
    Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ := by
  refine (hExp.add hY2Exp).mono'
    (hY.mul (Real.continuous_exp.comp_aestronglyMeasurable (hY.const_mul s)))
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs : |Y ω| ≤ 1 + Y ω ^ 2 := by nlinarith [sq_abs (Y ω), sq_nonneg (|Y ω| - 1)]
  calc |Y ω| * Real.exp (s * Y ω)
      ≤ (1 + Y ω ^ 2) * Real.exp (s * Y ω) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ = Real.exp (s * Y ω) + Y ω ^ 2 * Real.exp (s * Y ω) := by ring

/-- Tilted expectation of a constant function returns that constant. -/
theorem tiltedExpectation_const {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hExp : Integrable (fun ω ↦ Real.exp (Y ω)) μ) (c : ℝ) :
    tiltedExpectation Y (fun _ ↦ c) μ = c := by
  rw [tiltedExpectation_def]
  have hZ : 0 < ∫ ω, Real.exp (Y ω) ∂μ := integral_exp_pos hExp
  rw [integral_const_mul c _, mul_div_cancel_right₀ _ hZ.ne']

/-- Monotonicity of tilted expectation with respect to almost-everywhere pointwise inequality. -/
theorem tiltedExpectation_mono {μ : Measure Ω} {Y Z₁ Z₂ : Ω → ℝ}
    (hZ₁ : Integrable (fun ω ↦ Z₁ ω * Real.exp (Y ω)) μ)
    (hZ₂ : Integrable (fun ω ↦ Z₂ ω * Real.exp (Y ω)) μ)
    (hle : Z₁ ≤ᵐ[μ] Z₂) :
    tiltedExpectation Y Z₁ μ ≤ tiltedExpectation Y Z₂ μ := by
  rw [tiltedExpectation_def, tiltedExpectation_def]
  refine div_le_div_of_nonneg_right (integral_mono_ae hZ₁ hZ₂ ?_)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  exact hle.mono fun ω hω ↦ mul_le_mul_of_nonneg_right hω (Real.exp_pos _).le

/-- Scalar multiplication commutes with coordinate replacement differences. -/
theorem coordReplacementDiff_const_mul {ι : Type*} [DecidableEq ι] {𝒳 : ι → Type*}
    [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i))
    (f : (∀ i, 𝒳 i) → ℝ) (c : ℝ) (k : ι) (z : ∀ i, 𝒳 i) (y : 𝒳 k) :
    coordReplacementDiff μ (fun x ↦ c * f x) k z y = c * coordReplacementDiff μ f k z y := by
  simp only [coordReplacementDiff_apply, integral_const_mul]
  ring

/-- Exact identification of log-moment entropy with normalized functional entropy
`μ.entropy (fun ω ↦ Real.exp (Y ω)) / ∫ ω, Real.exp (Y ω) ∂μ` (`arXiv:2210.09398` Section 3,
L302). -/
theorem logMomentEntropy_eq_measureEntropy_div {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hExp : Integrable (fun ω ↦ Real.exp (Y ω)) μ)
    (_hYExp : Integrable (fun ω ↦ Y ω * Real.exp (Y ω)) μ) :
    logMomentEntropy Y μ =
      μ.entropy (fun ω ↦ Real.exp (Y ω)) / ∫ ω, Real.exp (Y ω) ∂μ := by
  rw [logMomentEntropy_def, tiltedExpectation_def, Measure.entropy_def]
  have hZ : 0 < ∫ ω, Real.exp (Y ω) ∂μ := integral_exp_pos hExp
  have heq : (fun ω ↦ Real.exp (Y ω) * Real.log (Real.exp (Y ω))) =
      fun ω ↦ Y ω * Real.exp (Y ω) := funext fun ω ↦ by
    rw [Real.log_exp, mul_comm]
  rw [heq, sub_div, mul_div_cancel_left₀ _ hZ.ne']

/-- Translation invariance of log-moment entropy: `S(Y - c) = S(Y)` (`arXiv:2210.09398` Section 3,
L303). -/
theorem logMomentEntropy_sub_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hExp : Integrable (fun ω ↦ Real.exp (Y ω)) μ)
    (hYExp : Integrable (fun ω ↦ Y ω * Real.exp (Y ω)) μ) (c : ℝ) :
    logMomentEntropy (fun ω ↦ Y ω - c) μ = logMomentEntropy Y μ := by
  rw [logMomentEntropy_def, tiltedExpectation_def, logMomentEntropy_def, tiltedExpectation_def]
  have hZ : 0 < ∫ ω, Real.exp (Y ω) ∂μ := integral_exp_pos hExp
  have hexp_sub (ω : Ω) : Real.exp (Y ω - c) = Real.exp (-c) * Real.exp (Y ω) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  have hden : ∫ ω, Real.exp (Y ω - c) ∂μ = Real.exp (-c) * ∫ ω, Real.exp (Y ω) ∂μ := by
    simp_rw [hexp_sub]
    exact integral_const_mul _ _
  have hnum_fun : (fun ω ↦ (Y ω - c) * Real.exp (Y ω - c)) =
      fun ω ↦ Real.exp (-c) * (Y ω * Real.exp (Y ω) - c * Real.exp (Y ω)) := funext fun ω ↦ by
    rw [hexp_sub]; ring
  have hnum : ∫ ω, (Y ω - c) * Real.exp (Y ω - c) ∂μ =
      Real.exp (-c) * ((∫ ω, Y ω * Real.exp (Y ω) ∂μ) - c * ∫ ω, Real.exp (Y ω) ∂μ) := by
    rw [hnum_fun, integral_const_mul, integral_sub hYExp (hExp.const_mul c), integral_const_mul]
  rw [hden, hnum, mul_div_mul_left _ _ (Real.exp_pos _).ne', sub_div,
    mul_div_cancel_right₀ _ hZ.ne', Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  ring

/-- Nonnegativity of log-moment entropy `0 ≤ S(Y)` (`arXiv:2210.09398` Section 3). -/
theorem logMomentEntropy_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hExp : Integrable (fun ω ↦ Real.exp (Y ω)) μ)
    (hYExp : Integrable (fun ω ↦ Y ω * Real.exp (Y ω)) μ) :
    0 ≤ logMomentEntropy Y μ := by
  rw [logMomentEntropy_eq_measureEntropy_div hExp hYExp]
  have hYExp' : Integrable (fun ω ↦ Real.exp (Y ω) * Real.log (Real.exp (Y ω))) μ :=
    hYExp.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.log_exp, mul_comm])
  refine div_nonneg ?_ (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  exact Measure.entropy_nonneg (.of_forall fun _ ↦ (Real.exp_pos _).le) hExp hYExp'

/-- Centered Jensen bound `S(Y) ≤ log E[e^{2Y}]` when `E[Y] = 0` (`arXiv:2210.09398` Section 3,
eq. `\label{eq:entropyin}`). -/
theorem logMomentEntropy_le_log_mgf_two_mul {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Integrable Y μ) (hmean : ∫ ω, Y ω ∂μ = 0)
    (hExp2 : Integrable (fun ω ↦ Real.exp (2 * Y ω)) μ) :
    logMomentEntropy Y μ ≤ Real.log (∫ ω, Real.exp (2 * Y ω) ∂μ) := by
  have hExp := integrable_exp_of_integrable_exp_two_mul hY.aestronglyMeasurable hExp2
  have hYExp := integrable_mul_exp_of_integrable_exp_two_mul hY.aestronglyMeasurable hExp2
  set Z := ∫ ω, Real.exp (Y ω) ∂μ
  set Z2 := ∫ ω, Real.exp (2 * Y ω) ∂μ
  have hZ : 0 < Z := integral_exp_pos hExp
  have hZ2 : 0 < Z2 := integral_exp_pos hExp2
  set c := Z2 / Z ^ 2
  have hc : 0 < c := div_pos hZ2 (sq_pos_of_pos hZ)
  have hpt : ∀ ω, (Y ω - Real.log Z) * Real.exp (Y ω) ≤
      (Real.log c - 1) * Real.exp (Y ω) + (1 / (c * Z)) * Real.exp (2 * Y ω) := by
    intro ω
    have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.exp_pos (Y ω)) hZ) hc)
    rw [Real.log_div (div_pos (Real.exp_pos (Y ω)) hZ).ne' hc.ne',
      Real.log_div (Real.exp_pos (Y ω)).ne' hZ.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_right hlog (Real.exp_pos (Y ω)).le
    have hexp2 : Real.exp (Y ω) * Real.exp (Y ω) = Real.exp (2 * Y ω) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrhs : (Real.exp (Y ω) / Z / c - 1) * Real.exp (Y ω) =
        (1 / (c * Z)) * Real.exp (2 * Y ω) - Real.exp (Y ω) := by
      calc (Real.exp (Y ω) / Z / c - 1) * Real.exp (Y ω)
          = (Real.exp (Y ω) * Real.exp (Y ω)) / (c * Z) - Real.exp (Y ω) := by ring
        _ = (1 / (c * Z)) * Real.exp (2 * Y ω) - Real.exp (Y ω) := by rw [hexp2]; ring
    linarith
  have hint_lhs : Integrable (fun ω ↦ (Y ω - Real.log Z) * Real.exp (Y ω)) μ := by
    have heq : (fun ω ↦ (Y ω - Real.log Z) * Real.exp (Y ω)) =
        fun ω ↦ Y ω * Real.exp (Y ω) - Real.log Z * Real.exp (Y ω) := funext fun ω ↦ by ring
    rw [heq]
    exact hYExp.sub (hExp.const_mul _)
  have hint_rhs : Integrable
      (fun ω ↦ (Real.log c - 1) * Real.exp (Y ω) + (1 / (c * Z)) * Real.exp (2 * Y ω)) μ :=
    (hExp.const_mul _).add (hExp2.const_mul _)
  have hmono := integral_mono hint_lhs hint_rhs hpt
  have hleft : ∫ ω, (Y ω - Real.log Z) * Real.exp (Y ω) ∂μ =
      (∫ ω, Y ω * Real.exp (Y ω) ∂μ) - Real.log Z * Z := by
    have heq : (fun ω ↦ (Y ω - Real.log Z) * Real.exp (Y ω)) =
        fun ω ↦ Y ω * Real.exp (Y ω) - Real.log Z * Real.exp (Y ω) := funext fun ω ↦ by ring
    rw [heq, integral_sub hYExp (hExp.const_mul _), integral_const_mul]
  have hright : ∫ ω, ((Real.log c - 1) * Real.exp (Y ω) + (1 / (c * Z)) * Real.exp (2 * Y ω)) ∂μ =
      (Real.log c - 1) * Z + (1 / (c * Z)) * Z2 := by
    rw [integral_add (hExp.const_mul _) (hExp2.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hleft, hright] at hmono
  have hS_le : logMomentEntropy Y μ ≤ Real.log c := by
    rw [logMomentEntropy_def, tiltedExpectation_def]
    change (∫ ω, Y ω * Real.exp (Y ω) ∂μ) / Z - Real.log Z ≤ Real.log c
    rw [sub_le_iff_le_add, div_le_iff₀ hZ]
    have hcancel : (1 / (c * Z)) * Z2 = Z := by
      dsimp only [c]
      field_simp
    linarith
  have hjensen : 1 ≤ Z := by
    have h1 := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ mem_univ _) hY hExp
    simpa [hmean, Z] using h1
  have hc_le : c ≤ Z2 := div_le_self hZ2.le (one_le_pow₀ hjensen)
  exact hS_le.trans (Real.log_le_log hc hc_le)

end EntropyIdentities

/-! ### 2. Integral Representation of Log-MGF -/

section LogMgfIntegral

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma continuousOn_integral_exp_mul {μ : Measure Ω} {Y : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hInt : ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ) :
    ContinuousOn (fun s ↦ ∫ ω, Real.exp (s * Y ω) ∂μ) (Icc (0 : ℝ) t) := by
  intro s₀ hs₀
  have hY0 := (hInt 0 ⟨le_rfl, ht⟩).1
  have hYt := (hInt t ⟨ht, le_rfl⟩).1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ Real.exp (0 * Y ω) + Real.exp (t * Y ω))
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hInt s hs).1.aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ .of_forall fun ω ↦ ?_)
    (hY0.add hYt)
    (.of_forall fun ω ↦ ((continuous_exp.comp (continuous_id.mul continuous_const)).tendsto
      s₀).mono_left nhdsWithin_le_nhds)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total (Y ω) 0 with hy | hy
  · exact le_add_of_le_of_nonneg
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hs.1 hy)) (Real.exp_pos _).le
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hy))

private lemma continuousOn_integral_mul_exp_mul {μ : Measure Ω} {Y : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hInt : ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ) :
    ContinuousOn (fun s ↦ ∫ ω, Y ω * Real.exp (s * Y ω) ∂μ) (Icc (0 : ℝ) t) := by
  intro s₀ hs₀
  have hY0 := (hInt 0 ⟨le_rfl, ht⟩).2
  have hYt := (hInt t ⟨ht, le_rfl⟩).2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ ‖Y ω * Real.exp (0 * Y ω)‖ + ‖Y ω * Real.exp (t * Y ω)‖)
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hInt s hs).2.aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ .of_forall fun ω ↦ ?_)
    (hY0.norm.add hYt.norm)
    (.of_forall fun ω ↦ ((continuous_const.mul (continuous_exp.comp
      (continuous_id.mul continuous_const))).tendsto s₀).mono_left nhdsWithin_le_nhds)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_total (Y ω) 0 with hy | hy
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hs.1 hy)) (abs_nonneg _)
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hy)) (abs_nonneg _)

private lemma hasDerivAt_integral_exp_mul_of_Ioo {μ : Measure Ω} {Y : Ω → ℝ} {t γ₀ : ℝ}
    (hγ₀ : γ₀ ∈ Ioo (0 : ℝ) t)
    (hInt : ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ) :
    HasDerivAt (fun γ ↦ ∫ ω, Real.exp (γ * Y ω) ∂μ)
      (∫ ω, Y ω * Real.exp (γ₀ * Y ω) ∂μ) γ₀ := by
  set ε := min (γ₀ / 2) ((t - γ₀) / 2)
  have hε : 0 < ε := lt_min (half_pos hγ₀.1) (half_pos (sub_pos.mpr hγ₀.2))
  have hlo : γ₀ - ε ∈ Icc (0 : ℝ) t := ⟨by linarith [min_le_left (γ₀ / 2) ((t - γ₀) / 2), hγ₀.2],
    by linarith [min_le_right (γ₀ / 2) ((t - γ₀) / 2)]⟩
  have hhi : γ₀ + ε ∈ Icc (0 : ℝ) t := ⟨by linarith [hγ₀.1],
    by linarith [min_le_right (γ₀ / 2) ((t - γ₀) / 2)]⟩
  have hγ₀_mem : γ₀ ∈ Icc (0 : ℝ) t := ⟨hγ₀.1.le, hγ₀.2.le⟩
  have hY_meas : AEStronglyMeasurable Y μ := by
    simpa using (hInt 0 ⟨le_rfl, hγ₀.1.le.trans hγ₀.2.le⟩).2.aestronglyMeasurable
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun γ ω ↦ Real.exp (γ * Y ω)) (F' := fun γ ω ↦ Y ω * Real.exp (γ * Y ω))
    (Metric.ball_mem_nhds γ₀ hε)
    (.of_forall fun γ ↦ Real.continuous_exp.comp_aestronglyMeasurable (hY_meas.const_mul γ))
    (hInt γ₀ hγ₀_mem).1
    (hInt γ₀ hγ₀_mem).2.aestronglyMeasurable
    (.of_forall fun ω γ hγ ↦ ?_)
    ((hInt (γ₀ - ε) hlo).2.norm.add (hInt (γ₀ + ε) hhi).2.norm)
    (.of_forall fun ω ↦ ?_)
  · exact h_res.2
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hγ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rcases le_total (Y ω) 0 with hy | hy
    · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      nlinarith
    · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      nlinarith
  · intro γ _
    have hd1 : HasDerivAt (fun u : ℝ ↦ u * Y ω) (1 * Y ω) γ :=
      (hasDerivAt_id γ).mul_const (Y ω)
    have hd2 := (Real.hasDerivAt_exp (γ * Y ω)).comp γ hd1
    have hfun : (Real.exp ∘ fun u : ℝ ↦ u * Y ω) = fun u : ℝ ↦ Real.exp (u * Y ω) := rfl
    rw [hfun] at hd2
    exact hd2.congr_deriv (by ring)

private lemma tendsto_integral_exp_mul_sub_one_div_nhdsGT {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {t : ℝ} (ht : 0 < t)
    (hInt : ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ) :
    Tendsto (fun γ ↦ ((∫ ω, Real.exp (γ * Y ω) ∂μ) - 1) / γ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, Y ω ∂μ)) := by
  have hY : Integrable Y μ := by simpa using (hInt 0 ⟨le_rfl, ht.le⟩).2
  have hZt : Integrable (fun ω ↦ Y ω * Real.exp (t * Y ω)) μ := (hInt t ⟨ht.le, le_rfl⟩).2
  let bound : Ω → ℝ := fun ω ↦ ‖Y ω‖ + ‖Y ω * Real.exp (t * Y ω)‖
  have h_lim : Tendsto (fun γ ↦ ∫ ω, (Real.exp (γ * Y ω) - 1) / γ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, Y ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (eventually_of_mem (Ioo_mem_nhdsGT ht) fun γ hγ ↦
        (((hInt γ ⟨hγ.1.le, hγ.2.le⟩).1.sub (integrable_const 1)).div_const γ).aestronglyMeasurable)
      (eventually_of_mem (Ioo_mem_nhdsGT ht) fun γ hγ ↦ .of_forall fun ω ↦ ?_)
      (hY.norm.add hZt.norm)
      (.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos hγ.1]
      have hdiff : ∀ s, HasDerivAt (fun u ↦ Real.exp (u * Y ω)) (Y ω * Real.exp (s * Y ω)) s := by
        intro s
        have hd := (Real.hasDerivAt_exp (s * Y ω)).comp s ((hasDerivAt_id s).mul_const (Y ω))
        change HasDerivAt (fun u ↦ Real.exp (id u * Y ω)) (Real.exp (s * Y ω) * (1 * Y ω)) s
          at hd
        exact hd.congr_deriv (by ring)
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun u ↦ Real.exp (u * Y ω))
        (fun u ↦ Y ω * Real.exp (u * Y ω)) hγ.1
        (fun u _ ↦ (hdiff u).continuousAt.continuousWithinAt)
        (fun u _ ↦ hdiff u)
      have hslope : (Real.exp (γ * Y ω) - 1) / γ = Y ω * Real.exp (ξ * Y ω) := by
        have h0 : Real.exp ((0 : ℝ) * Y ω) = 1 := by simp
        have hsub : γ - 0 = γ := sub_zero γ
        rw [h0, hsub] at hmv
        exact hmv.symm
      have habs_slope : |Real.exp (γ * Y ω) - 1| / γ = |Y ω * Real.exp (ξ * Y ω)| := by
        calc |Real.exp (γ * Y ω) - 1| / γ
            = |(Real.exp (γ * Y ω) - 1) / γ| := by rw [abs_div, abs_of_pos hγ.1]
          _ = |Y ω * Real.exp (ξ * Y ω)| := by rw [hslope]
      rw [habs_slope, abs_mul, abs_of_pos (Real.exp_pos _)]
      rcases le_total (Y ω) 0 with hy | hy
      · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hξ.1.le hy))
      · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (hξ.2.le.trans hγ.2.le) hy
    · have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (u * Y ω)) (Y ω) 0 := by
        have h0 := (Real.hasDerivAt_exp ((0 : ℝ) * Y ω)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).mul_const (Y ω))
        change HasDerivAt (fun u ↦ Real.exp (id u * Y ω)) (Real.exp ((0 : ℝ) * Y ω) * (1 * Y ω))
          0 at h0
        exact h0.congr_deriv (by simp)
      have hsub : Tendsto (slope (fun u : ℝ ↦ Real.exp (u * Y ω)) 0) (𝓝[>] 0) (𝓝 (Y ω)) :=
        (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono 0 fun γ (hγ : 0 < γ) ↦ ne_of_gt hγ)
      exact hsub.congr fun γ ↦ by simp [slope_def_field]
  refine h_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with γ hγ
  rw [integral_div, integral_sub (hInt γ ⟨hγ.1.le, hγ.2.le⟩).1 (integrable_const 1)]
  simp [probReal_univ]

private lemma tendsto_log_integral_exp_mul_div_nhdsGT {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {t : ℝ} (ht : 0 < t)
    (hInt : ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ) :
    Tendsto (fun γ ↦ Real.log (∫ ω, Real.exp (γ * Y ω) ∂μ) / γ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, Y ω ∂μ)) := by
  set Z : ℝ → ℝ := fun γ ↦ ∫ ω, Real.exp (γ * Y ω) ∂μ
  have hQ := tendsto_integral_exp_mul_sub_one_div_nhdsGT ht hInt
  have hZ_tend : Tendsto Z (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun γ : ℝ ↦ 1 + γ * ((Z γ - 1) / γ))
        (𝓝[>] 0) (𝓝 (1 + 0 * ∫ ω, Y ω ∂μ)) :=
      tendsto_const_nhds.add ((continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul hQ)
    rw [zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    dsimp only [Z]
    have hγne : γ ≠ 0 := hγ.ne'
    field_simp
    ring
  let logRatio : ℝ → ℝ := fun z ↦ if z = 1 then 1 else Real.log z / (z - 1)
  have hlog_cont : ContinuousAt logRatio 1 := by
    have h1 : logRatio 1 = 1 := by simp [logRatio]
    rw [ContinuousAt, h1]
    have hslope : Tendsto (slope Real.log 1) (𝓝[≠] 1) (𝓝 1) := by
      simpa using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero)
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hslope ε hε
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    by_cases hz1 : z = 1
    · subst hz1; simpa [logRatio] using hε
    · simpa [logRatio, hz1, slope_def_field] using h hz1 hz
  have hprod := (hlog_cont.tendsto.comp hZ_tend).mul hQ
  have hlog1 : logRatio 1 = 1 := by simp [logRatio]
  rw [hlog1, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  dsimp only [logRatio, Function.comp_apply]
  split_ifs with hZ1
  · simp [Z, hZ1]
  · have hsub : Z γ - 1 ≠ 0 := sub_ne_zero.mpr hZ1
    dsimp only [Z]
    have hγne : γ ≠ 0 := hγ.ne'
    field_simp [hsub, hγne]
    exact mul_div_cancel_right₀ _ hsub

/-- Integral representation of the centered cumulant generating function
`\log \mathrm{E}[e^{t(Y - \mathrm{E}Y)}] = t \int_0^t \frac{S(\gamma Y)}{\gamma^2}\,d\gamma`
for `0 < t` (`arXiv:2210.09398` Section 3, eq. `\label{eq:logmgf}`). -/
theorem cgf_sub_integral_eq_mul_integral_logMomentEntropy {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {t : ℝ} (ht : 0 < t)
    (hInt : ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ) :
    Real.log (∫ ω, Real.exp (t * (Y ω - ∫ x, Y x ∂μ)) ∂μ) =
      t * ∫ γ in (0 : ℝ)..t, logMomentEntropy (fun ω ↦ γ * Y ω) μ / γ ^ 2 := by
  set Z : ℝ → ℝ := fun γ ↦ ∫ ω, Real.exp (γ * Y ω) ∂μ
  set Z' : ℝ → ℝ := fun γ ↦ ∫ ω, Y ω * Real.exp (γ * Y ω) ∂μ
  set H : ℝ → ℝ := fun γ ↦ Real.log (Z γ) / γ
  set f : ℝ → ℝ := fun γ ↦ logMomentEntropy (fun ω ↦ γ * Y ω) μ / γ ^ 2
  have hZ_pos : ∀ γ ∈ Icc (0 : ℝ) t, 0 < Z γ := fun γ hγ ↦ integral_exp_pos (hInt γ hγ).1
  have hZ_cont : ContinuousOn Z (Icc (0 : ℝ) t) := continuousOn_integral_exp_mul ht.le hInt
  have hZ'_cont : ContinuousOn Z' (Icc (0 : ℝ) t) := continuousOn_integral_mul_exp_mul ht.le hInt
  have hH_cont : ContinuousOn H (Ioc (0 : ℝ) t) := by
    refine ContinuousOn.div ?_ continuousOn_id fun γ hγ ↦ hγ.1.ne'
    exact ContinuousOn.log (hZ_cont.mono Ioc_subset_Icc_self) fun γ hγ ↦
      (hZ_pos γ (Ioc_subset_Icc_self hγ)).ne'
  have hf_eq : EqOn f (fun γ ↦ ((γ * Z' γ) / Z γ - Real.log (Z γ)) / γ ^ 2) (Ioc (0 : ℝ) t) := by
    intro γ _
    dsimp only [f]
    rw [logMomentEntropy_def, tiltedExpectation_def]
    have hmul : ∫ ω, (γ * Y ω) * Real.exp (γ * Y ω) ∂μ = γ * Z' γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    rw [hmul]
  have hf_cont : ContinuousOn f (Ioc (0 : ℝ) t) := by
    refine ContinuousOn.congr ?_ hf_eq
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2) fun γ hγ ↦ pow_ne_zero 2 hγ.1.ne'
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div (continuousOn_id.mul (hZ'_cont.mono Ioc_subset_Icc_self))
        (hZ_cont.mono Ioc_subset_Icc_self) fun γ hγ ↦ (hZ_pos γ (Ioc_subset_Icc_self hγ)).ne'
    · exact ContinuousOn.log (hZ_cont.mono Ioc_subset_Icc_self) fun γ hγ ↦
        (hZ_pos γ (Ioc_subset_Icc_self hγ)).ne'
  have hH_deriv : ∀ γ ∈ Ioo (0 : ℝ) t, HasDerivAt H (f γ) γ := by
    intro γ hγ
    have hγmem : γ ∈ Icc (0 : ℝ) t := ⟨hγ.1.le, hγ.2.le⟩
    have hdZ := hasDerivAt_integral_exp_mul_of_Ioo hγ hInt
    have hdlog := hdZ.log (hZ_pos γ hγmem).ne'
    have hdH := hdlog.div (hasDerivAt_id γ) hγ.1.ne'
    refine hdH.congr_deriv ?_
    rw [hf_eq ⟨hγ.1, hγ.2.le⟩]
    dsimp only [Z, Z']
    have hZne : (∫ ω, Real.exp (γ * Y ω) ∂μ) ≠ 0 := (hZ_pos γ hγmem).ne'
    have hγne : γ ≠ 0 := hγ.1.ne'
    simp only [id_eq]
    field_simp
    ring
  have hf_nonneg : ∀ γ ∈ Ioc (0 : ℝ) t, 0 ≤ f γ := by
    intro γ hγ
    have hγmem : γ ∈ Icc (0 : ℝ) t := ⟨hγ.1.le, hγ.2⟩
    refine div_nonneg ?_ (sq_nonneg γ)
    refine logMomentEntropy_nonneg (hInt γ hγmem).1 ?_
    have heq : (fun ω ↦ (γ * Y ω) * Real.exp (γ * Y ω)) =
        fun ω ↦ γ * (Y ω * Real.exp (γ * Y ω)) := funext fun ω ↦ by ring
    rw [heq]
    exact (hInt γ hγmem).2.const_mul γ
  have hH_tend_t : Tendsto H (𝓝[<] t) (𝓝 (H t)) := by
    have ht_mem : Ioc (0 : ℝ) t ∈ 𝓝[<] t := by
      filter_upwards [Ioo_mem_nhdsLT ht] with x hx
      exact ⟨hx.1, hx.2.le⟩
    exact (hH_cont t ⟨ht, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr ht_mem)
  have hH_tend_0 := tendsto_log_integral_exp_mul_div_nhdsGT ht hInt
  have hftc_sub : ∀ ε ∈ Ioo (0 : ℝ) t, ∫ γ in ε..t, f γ = H t - H ε := by
    intro ε hε
    have hsub : Icc ε t ⊆ Ioc (0 : ℝ) t := fun x hx ↦ ⟨hε.1.trans_le hx.1, hx.2⟩
    have h_uIcc : uIcc ε t = Icc ε t := Set.uIcc_of_le hε.2.le
    have hε_tend : Tendsto H (𝓝[>] ε) (𝓝 (H ε)) := by
      have hmem : Ioc (0 : ℝ) t ∈ 𝓝[>] ε := by
        filter_upwards [Ioo_mem_nhdsGT hε.2] with x hx
        exact ⟨hε.1.trans hx.1, hx.2.le⟩
      exact (hH_cont ε ⟨hε.1, hε.2.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hε.2
      (fun γ hγ ↦ hH_deriv γ ⟨hε.1.trans hγ.1, hγ.2⟩)
      ((hf_cont.mono (h_uIcc.symm ▸ hsub)).intervalIntegrable)
      hε_tend hH_tend_t
  let a : ℕ → ℝ := fun n ↦ t / ((n + 2 : ℕ) : ℝ)
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo (0 : ℝ) t := fun n ↦ by
    have hn : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    exact ⟨div_pos ht (zero_lt_one.trans hn), div_lt_self ht hn⟩
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have ha_gt : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_tend, .of_forall fun n ↦ (ha_mem n).1⟩
  have hHa_tend : Tendsto (fun n ↦ H t - H (a n)) atTop (𝓝 (H t - ∫ ω, Y ω ∂μ)) :=
    tendsto_const_nhds.sub (hH_tend_0.comp ha_gt)
  have hf_int_on : IntegrableOn f (Ioc (0 : ℝ) t) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (I := H t - (∫ ω, Y ω ∂μ) + 1) ?_ ha_tend ?_
    · intro n
      have hsub : Icc (a n) t ⊆ Ioc (0 : ℝ) t :=
        fun x hx ↦ ⟨(ha_mem n).1.trans_le hx.1, hx.2⟩
      exact (hf_cont.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [hHa_tend.eventually (ge_mem_nhds (lt_add_one _))] with n hn
      have hnorm_eq : ∫ γ in Ioc (a n) t, ‖f γ‖ = ∫ γ in (a n)..t, f γ := by
        rw [intervalIntegral.integral_of_le (ha_mem n).2.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun γ hγ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg γ ⟨(ha_mem n).1.trans hγ.1, hγ.2⟩)]
      rw [hnorm_eq, hftc_sub (a n) (ha_mem n)]
      exact hn
  have hftc_0 : ∫ γ in (0 : ℝ)..t, f γ = H t - ∫ ω, Y ω ∂μ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hH_deriv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hf_int_on)
      hH_tend_0 hH_tend_t
  set m := ∫ x, Y x ∂μ
  have hshift : ∫ ω, Real.exp (t * (Y ω - m)) ∂μ = Real.exp (-t * m) * Z t := by
    have heq : (fun ω ↦ Real.exp (t * (Y ω - m))) =
        fun ω ↦ Real.exp (-t * m) * Real.exp (t * Y ω) := funext fun ω ↦ by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul]
  rw [hshift, Real.log_mul (Real.exp_pos _).ne' (hZ_pos t ⟨ht.le, le_rfl⟩).ne', Real.log_exp]
  have hmul_ftc : t * ∫ γ in (0 : ℝ)..t, f γ = t * (H t - m) := by rw [hftc_0]
  have hHt : t * (H t - m) = -t * m + Real.log (Z t) := by
    dsimp only [H]
    field_simp [ht.ne']
    ring
  linarith

end LogMgfIntegral

/-! ### 3. Finite-Product Subadditivity of Log-Moment Entropy -/

section ProductSubadditivity

private lemma integrable_update_slice_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒳 : ι → Type*} [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i))
    [∀ i, IsProbabilityMeasure (μ i)] {g : (∀ i, 𝒳 i) → ℝ}
    (hg : Integrable g (Measure.pi μ)) (k : ι) :
    ∀ᵐ z ∂Measure.pi μ, Integrable (fun y ↦ g (Function.update z k y)) (μ k) := by
  have hmem := TauCeti.ae_memLp_pi_update μ k (p := 1) (memLp_one_iff_integrable.mpr hg)
  exact hmem.mono fun z hz ↦ memLp_one_iff_integrable.mp hz

private lemma logMomentEntropy_coordReplacementDiff_mul_integral_exp {ι : Type*} [DecidableEq ι]
    {𝒳 : ι → Type*} [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, 𝒳 i) → ℝ} (k : ι) (z : ∀ i, 𝒳 i)
    (_h1 : Integrable (fun y ↦ f (Function.update z k y)) (μ k))
    (h2 : Integrable (fun y ↦ Real.exp (f (Function.update z k y))) (μ k))
    (h3 : Integrable (fun y ↦ f (Function.update z k y) *
      Real.exp (f (Function.update z k y))) (μ k)) :
    logMomentEntropy (coordReplacementDiff μ f k z) (μ k) *
        ∫ y, Real.exp (f (Function.update z k y)) ∂(μ k) =
      (μ k).entropy (fun y ↦ Real.exp (f (Function.update z k y))) := by
  set m := ∫ w, f (Function.update z k w) ∂(μ k)
  have hcd : coordReplacementDiff μ f k z = fun y ↦ f (Function.update z k y) - m :=
    coordReplacementDiff_def μ f k z
  rw [hcd, logMomentEntropy_sub_const h2 h3 m, logMomentEntropy_eq_measureEntropy_div h2 h3]
  have hZ : 0 < ∫ y, Real.exp (f (Function.update z k y)) ∂(μ k) := integral_exp_pos h2
  exact div_mul_cancel₀ _ hZ.ne'

private lemma measurable_logMomentEntropy_coordReplacementDiff {ι : Type*} [DecidableEq ι]
    {𝒳 : ι → Type*} [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, 𝒳 i) → ℝ} (hf_meas : Measurable f)
    (k : ι) :
    Measurable fun z : ∀ i, 𝒳 i ↦
      logMomentEntropy (coordReplacementDiff μ f k z) (μ k) := by
  have hf_comp : Measurable fun p : (∀ i, 𝒳 i) × 𝒳 k ↦ f (Function.update p.1 k p.2) :=
    hf_meas.comp (measurable_update' (a := k))
  have hm_meas : Measurable fun z : ∀ i, 𝒳 i ↦ ∫ w, f (Function.update z k w) ∂(μ k) :=
    hf_comp.stronglyMeasurable.integral_prod_right'.measurable
  have hdiff_meas : Measurable fun p : (∀ i, 𝒳 i) × 𝒳 k ↦
      coordReplacementDiff μ f k p.1 p.2 := by
    simp_rw [coordReplacementDiff_apply]
    exact hf_comp.sub (hm_meas.comp measurable_fst)
  have hden_meas : Measurable fun z : ∀ i, 𝒳 i ↦
      ∫ y, Real.exp (coordReplacementDiff μ f k z y) ∂(μ k) :=
    hdiff_meas.exp.stronglyMeasurable.integral_prod_right'.measurable
  have hnum_meas : Measurable fun z : ∀ i, 𝒳 i ↦
      ∫ y, coordReplacementDiff μ f k z y *
        Real.exp (coordReplacementDiff μ f k z y) ∂(μ k) :=
    (hdiff_meas.mul hdiff_meas.exp).stronglyMeasurable.integral_prod_right'.measurable
  simp_rw [logMomentEntropy_def, tiltedExpectation_def]
  exact (hnum_meas.div hden_meas).sub hden_meas.log

private lemma integrable_logMomentEntropy_coordReplacementDiff_mul_exp {ι : Type*} [Fintype ι]
    [DecidableEq ι] {𝒳 : ι → Type*} [∀ i, MeasurableSpace (𝒳 i)]
    (μ : ∀ i, Measure (𝒳 i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, 𝒳 i) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f (Measure.pi μ))
    (hExp : Integrable (fun z ↦ Real.exp (f z)) (Measure.pi μ))
    (hfExp : Integrable (fun z ↦ f z * Real.exp (f z)) (Measure.pi μ)) (k : ι) :
    Integrable (fun z ↦ logMomentEntropy (coordReplacementDiff μ f k z) (μ k) *
      Real.exp (f z)) (Measure.pi μ) := by
  set P := Measure.pi μ
  set g : (∀ i, 𝒳 i) → ℝ := fun z ↦ Real.exp (f z)
  let S : (∀ i, 𝒳 i) → ℝ := fun z ↦ logMomentEntropy (coordReplacementDiff μ f k z) (μ k)
  let ψ : (∀ i, 𝒳 i) → ℝ := fun z ↦ (μ k).entropy (fun y ↦ g (Function.update z k y))
  have hfExp' : Integrable (fun z ↦ g z * Real.log (g z)) P :=
    hfExp.congr (.of_forall fun z ↦ by dsimp only [g]; rw [Real.log_exp, mul_comm])
  have hae_eq : ∀ᵐ z ∂P, S z * (∫ y, g (Function.update z k y) ∂(μ k)) = ψ z := by
    filter_upwards [integrable_update_slice_ae μ hf_int k,
      integrable_update_slice_ae μ hExp k,
      integrable_update_slice_ae μ hfExp k] with z hz1 hz2 hz3
    exact logMomentEntropy_coordReplacementDiff_mul_integral_exp μ k z hz1 hz2 hz3
  have hae_nonneg : ∀ᵐ z ∂P, 0 ≤ S z := by
    filter_upwards [integrable_update_slice_ae μ hExp k,
      integrable_update_slice_ae μ hfExp k] with z hz2 hz3
    have hcd : coordReplacementDiff μ f k z = fun y ↦ f (Function.update z k y) -
        ∫ w, f (Function.update z k w) ∂(μ k) := coordReplacementDiff_def μ f k z
    rw [show S z = logMomentEntropy (coordReplacementDiff μ f k z) (μ k) from rfl, hcd,
      logMomentEntropy_sub_const hz2 hz3]
    exact logMomentEntropy_nonneg hz2 hz3
  have hS_idem : ∀ (z : ∀ i, 𝒳 i) (y : 𝒳 k), S (Function.update z k y) = S z := fun z y ↦ by
    dsimp only [S]; congr 1; ext w; simp [coordReplacementDiff_apply, Function.update_idem]
  have hS_meas : Measurable S := measurable_logMomentEntropy_coordReplacementDiff μ hf_meas k
  have hψ_int : Integrable ψ P :=
    Measure.integrable_entropy_update_pi μ (fun z ↦ (Real.exp_pos (f z)).le) hExp hfExp' k
  have hmeas_sg : Measurable fun z ↦ ENNReal.ofReal (S z * g z) :=
    ENNReal.measurable_ofReal.comp (hS_meas.mul hf_meas.exp)
  have hlint_lt : ∫⁻ z, ENNReal.ofReal (S z * g z) ∂P ≠ ⊤ := by
    rw [← TauCeti.lintegral_pi_update μ hmeas_sg k]
    have hinner : ∀ z : ∀ i, 𝒳 i,
        (∫⁻ y, ENNReal.ofReal (S (Function.update z k y) * g (Function.update z k y)) ∂(μ k)) =
          ENNReal.ofReal (S z) * ∫⁻ y, ENNReal.ofReal (g (Function.update z k y)) ∂(μ k) := by
      intro z
      simp_rw [hS_idem]
      by_cases hSz : 0 ≤ S z
      · have heq : (fun y ↦ ENNReal.ofReal (S z * g (Function.update z k y))) =
            fun y ↦ ENNReal.ofReal (S z) * ENNReal.ofReal (g (Function.update z k y)) :=
          funext fun y ↦ ENNReal.ofReal_mul hSz
        rw [heq]
        have hm_g : Measurable fun y : 𝒳 k ↦ ENNReal.ofReal (g (Function.update z k y)) := by
          refine ENNReal.measurable_ofReal.comp ?_
          exact (hf_meas.comp (measurable_update z (a := k))).exp
        exact lintegral_const_mul _ hm_g
      · push Not at hSz
        have h0 : (fun y ↦ ENNReal.ofReal (S z * g (Function.update z k y))) = fun _ ↦ 0 :=
          funext fun y ↦ ENNReal.ofReal_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg hSz.le (Real.exp_pos _).le)
        rw [h0, ENNReal.ofReal_of_nonpos hSz.le, zero_mul, lintegral_zero]
    simp_rw [hinner]
    have hae_lint : (fun z ↦ ENNReal.ofReal (S z) *
        ∫⁻ y, ENNReal.ofReal (g (Function.update z k y)) ∂(μ k)) =ᵐ[P]
        fun z ↦ ENNReal.ofReal (ψ z) := by
      filter_upwards [integrable_update_slice_ae μ hExp k, hae_nonneg, hae_eq]
        with z hz2 hzS hzψ
      rw [← ofReal_integral_eq_lintegral_ofReal hz2 (.of_forall fun _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul hzS, hzψ]
    rw [lintegral_congr_ae hae_lint]
    have hψ_nn : 0 ≤ᵐ[P] ψ := by
      filter_upwards [hae_nonneg, hae_eq] with z hzS hzψ
      rw [← hzψ]
      exact mul_nonneg hzS (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    exact (lintegral_ofReal_ne_top_iff_integrable hψ_int.aestronglyMeasurable hψ_nn).mpr hψ_int
  have hint_pos := integrable_toReal_of_lintegral_ne_top hmeas_sg.aemeasurable hlint_lt
  refine hint_pos.congr ?_
  filter_upwards [hae_nonneg] with z hz
  exact ENNReal.toReal_ofReal (mul_nonneg hz (Real.exp_pos _).le)

/-- Finite-product subadditivity of log-moment entropy:
`S(f(Z)) ≤ E_{f(Z)}[∑_{k} S(D_{f, Z_k}(Z))]` (`arXiv:2210.09398` Section 3, eq.
`\label{eq:subadditivity}`). -/
theorem logMomentEntropy_le_tiltedExpectation_sum_coordReplacementDiff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {𝒳 : ι → Type*} [∀ i, MeasurableSpace (𝒳 i)]
    (μ : ∀ i, Measure (𝒳 i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, 𝒳 i) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f (Measure.pi μ))
    (hExp : Integrable (fun z ↦ Real.exp (f z)) (Measure.pi μ))
    (hfExp : Integrable (fun z ↦ f z * Real.exp (f z)) (Measure.pi μ)) :
    logMomentEntropy f (Measure.pi μ) ≤
      tiltedExpectation f
        (fun z ↦ ∑ k : ι, logMomentEntropy (coordReplacementDiff μ f k z) (μ k))
        (Measure.pi μ) := by
  set P := Measure.pi μ
  set g : (∀ i, 𝒳 i) → ℝ := fun z ↦ Real.exp (f z)
  set Z := ∫ z, g z ∂P
  have hZ : 0 < Z := integral_exp_pos hExp
  have hfExp' : Integrable (fun z ↦ g z * Real.log (g z)) P :=
    hfExp.congr (.of_forall fun z ↦ by dsimp only [g]; rw [Real.log_exp, mul_comm])
  have htensor := Measure.entropy_pi_le μ (fun z ↦ (Real.exp_pos (f z)).le) hExp hfExp'
  have hsum_int : ∀ k ∈ (Finset.univ : Finset ι),
      Integrable (fun z ↦ logMomentEntropy (coordReplacementDiff μ f k z) (μ k) * g z) P :=
    fun k _ ↦ integrable_logMomentEntropy_coordReplacementDiff_mul_exp μ hf_meas hf_int hExp hfExp k
  have hterm : ∀ k : ι,
      (∫ z, (μ k).entropy (fun y ↦ g (Function.update z k y)) ∂P) =
        ∫ z, logMomentEntropy (coordReplacementDiff μ f k z) (μ k) * g z ∂P := by
    intro k
    let S : (∀ i, 𝒳 i) → ℝ := fun z ↦ logMomentEntropy (coordReplacementDiff μ f k z) (μ k)
    have hS_idem : ∀ (z : ∀ i, 𝒳 i) (y : 𝒳 k), S (Function.update z k y) = S z := fun z y ↦ by
      dsimp only [S]; congr 1; ext w; simp [coordReplacementDiff_apply, Function.update_idem]
    rw [← TauCeti.integral_integral_update_pi μ k (hsum_int k (Finset.mem_univ k))]
    refine integral_congr_ae ?_
    filter_upwards [integrable_update_slice_ae μ hf_int k,
      integrable_update_slice_ae μ hExp k,
      integrable_update_slice_ae μ hfExp k] with z hz1 hz2 hz3
    have hconst : (∫ y, S (Function.update z k y) * g (Function.update z k y) ∂(μ k)) =
        S z * ∫ y, g (Function.update z k y) ∂(μ k) := by
      simp_rw [hS_idem]
      exact integral_const_mul _ _
    rw [hconst, logMomentEntropy_coordReplacementDiff_mul_integral_exp μ k z hz1 hz2 hz3]
  rw [logMomentEntropy_eq_measureEntropy_div hExp hfExp, tiltedExpectation_def]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  calc P.entropy g
      ≤ ∑ k : ι, ∫ z, (μ k).entropy (fun y ↦ g (Function.update z k y)) ∂P := htensor
    _ = ∑ k : ι, ∫ z, logMomentEntropy (coordReplacementDiff μ f k z) (μ k) * g z ∂P :=
        Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∫ z, (∑ k : ι, logMomentEntropy (coordReplacementDiff μ f k z) (μ k)) * g z ∂P := by
        simp_rw [Finset.sum_mul]
        exact (integral_finsetSum Finset.univ hsum_int).symm

end ProductSubadditivity

/-! ### 4. Fluctuation Representation and Tilted Variance Bound -/

section FluctuationRepresentation

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma continuousOn_integral_sq_mul_exp_mul {μ : Measure Ω} {Y : Ω → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hInt : ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω)) μ) :
    ContinuousOn (fun s ↦ ∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ) (Icc (0 : ℝ) t) := by
  intro s₀ hs₀
  have hY0 := (hInt 0 ⟨le_rfl, ht⟩).2
  have hYt := (hInt t ⟨ht, le_rfl⟩).2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ Y ω ^ 2 * Real.exp (0 * Y ω) + Y ω ^ 2 * Real.exp (t * Y ω))
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ (hInt s hs).2.aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ .of_forall fun ω ↦ ?_)
    (hY0.add hYt)
    (.of_forall fun ω ↦ ((continuous_const.mul (continuous_exp.comp
      (continuous_id.mul continuous_const))).tendsto s₀).mono_left nhdsWithin_le_nhds)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
  rcases le_total (Y ω) 0 with hy | hy
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hs.1 hy))
        (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  · exact le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 hy))
        (sq_nonneg _))

private lemma hasDerivAt_integral_mul_exp_mul_of_Ioo {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable Y μ) {t s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) t)
    (hInt : ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω)) μ) :
    HasDerivAt (fun s ↦ ∫ ω, Y ω * Real.exp (s * Y ω) ∂μ)
      (∫ ω, Y ω ^ 2 * Real.exp (s₀ * Y ω) ∂μ) s₀ := by
  set ε := min (s₀ / 2) ((t - s₀) / 2)
  have hε : 0 < ε := lt_min (half_pos hs₀.1) (half_pos (sub_pos.mpr hs₀.2))
  have hlo : s₀ - ε ∈ Icc (0 : ℝ) t := ⟨by linarith [min_le_left (s₀ / 2) ((t - s₀) / 2), hs₀.2],
    by linarith [min_le_right (s₀ / 2) ((t - s₀) / 2)]⟩
  have hhi : s₀ + ε ∈ Icc (0 : ℝ) t := ⟨by linarith [hs₀.1],
    by linarith [min_le_right (s₀ / 2) ((t - s₀) / 2)]⟩
  have hs₀_mem : s₀ ∈ Icc (0 : ℝ) t := ⟨hs₀.1.le, hs₀.2.le⟩
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ω ↦ Y ω * Real.exp (s * Y ω))
    (F' := fun s ω ↦ Y ω ^ 2 * Real.exp (s * Y ω))
    (Metric.ball_mem_nhds s₀ hε)
    (.of_forall fun s ↦ hY.mul (Real.continuous_exp.comp_aestronglyMeasurable (hY.const_mul s)))
    (integrable_mul_exp_of_integrable_sq_exp hY (hInt s₀ hs₀_mem).1 (hInt s₀ hs₀_mem).2)
    (hInt s₀ hs₀_mem).2.aestronglyMeasurable
    (.of_forall fun ω s hs ↦ ?_)
    ((hInt (s₀ - ε) hlo).2.norm.add (hInt (s₀ + ε) hhi).2.norm)
    (.of_forall fun ω ↦ ?_)
  · exact h_res.2
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    rcases le_total (Y ω) 0 with hy | hy
    · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      nlinarith
    · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      nlinarith
  · intro s _
    have hd1 : HasDerivAt (fun u : ℝ ↦ u * Y ω) (1 * Y ω) s :=
      (hasDerivAt_id s).mul_const (Y ω)
    have hd2 := ((Real.hasDerivAt_exp (s * Y ω)).comp s hd1).const_mul (Y ω)
    have hfun : (fun u : ℝ ↦ Y ω * (Real.exp ∘ fun v : ℝ ↦ v * Y ω) u) =
        fun u : ℝ ↦ Y ω * Real.exp (u * Y ω) := rfl
    rw [hfun] at hd2
    exact hd2.congr_deriv (by ring)

/-- Tilted variance bound
`\mathrm{E}_{sY}[(Y - \mathrm{E}_{sY}[Y])^2] \le \mathrm{E}[Y^2 e^{sY}]` when `\mathrm{E}[Y] = 0`
(`arXiv:2210.09398` Section 3, eq. `\label{eq:tilt}`). -/
theorem tiltedVariance_le_integral_sq_exp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Integrable Y μ) (hmean : ∫ ω, Y ω ∂μ = 0) (s : ℝ)
    (hExp : Integrable (fun ω ↦ Real.exp (s * Y ω)) μ)
    (hY2Exp : Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω)) μ) :
    tiltedExpectation (fun ω ↦ s * Y ω)
        (fun ω ↦ (Y ω - tiltedExpectation (fun ω ↦ s * Y ω) Y μ) ^ 2) μ ≤
      ∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ := by
  have hYExp := integrable_mul_exp_of_integrable_sq_exp hY.aestronglyMeasurable hExp hY2Exp
  set Z := ∫ ω, Real.exp (s * Y ω) ∂μ
  set ms := tiltedExpectation (fun ω ↦ s * Y ω) Y μ
  have hZ : 0 < Z := integral_exp_pos hExp
  have hexpand : (fun ω ↦ (Y ω - ms) ^ 2 * Real.exp (s * Y ω)) =
      fun ω ↦ (Y ω ^ 2 * Real.exp (s * Y ω) - (2 * ms) * (Y ω * Real.exp (s * Y ω))) +
        ms ^ 2 * Real.exp (s * Y ω) := funext fun ω ↦ by ring
  have hint_num : ∫ ω, (Y ω - ms) ^ 2 * Real.exp (s * Y ω) ∂μ =
      ((∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ) - (2 * ms) * (∫ ω, Y ω * Real.exp (s * Y ω) ∂μ)) +
        ms ^ 2 * Z := by
    rw [hexpand,
      integral_add
        (f := fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω) - (2 * ms) * (Y ω * Real.exp (s * Y ω)))
        (g := fun ω ↦ ms ^ 2 * Real.exp (s * Y ω)) (hY2Exp.sub (hYExp.const_mul _))
        (hExp.const_mul _),
      integral_sub (f := fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω))
        (g := fun ω ↦ (2 * ms) * (Y ω * Real.exp (s * Y ω))) hY2Exp (hYExp.const_mul _),
      integral_const_mul, integral_const_mul]
  have hms_mul : ∫ ω, Y ω * Real.exp (s * Y ω) ∂μ = ms * Z := by
    dsimp only [ms]
    rw [tiltedExpectation_def]
    exact (div_mul_cancel₀ _ hZ.ne').symm
  have hvar_eq : tiltedExpectation (fun ω ↦ s * Y ω) (fun ω ↦ (Y ω - ms) ^ 2) μ =
      (∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ) / Z - ms ^ 2 := by
    rw [tiltedExpectation_def, hint_num, hms_mul]
    set I2 : ℝ := ∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ
    change ((I2 - 2 * ms * (ms * Z)) + ms ^ 2 * Z) / Z = I2 / Z - ms ^ 2
    have hZne : Z ≠ 0 := hZ.ne'
    field_simp [hZne]
    ring
  have hjensen : 1 ≤ Z := by
    have h1 := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ ↦ mem_univ _) (hY.const_mul s) hExp
    have hmean_s : ∫ ω, s * Y ω ∂μ = 0 := by rw [integral_const_mul, hmean, mul_zero]
    simpa [hmean_s, Z] using h1
  rw [hvar_eq]
  have hle1 : (∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ) / Z - ms ^ 2 ≤
      (∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ) / Z := sub_le_self _ (sq_nonneg ms)
  have hle2 : (∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ) / Z ≤
      ∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ :=
    div_le_self (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hjensen
  exact hle1.trans hle2

/-- Double-integral fluctuation representation of log-moment entropy
`S(Y) = \int_0^1 \int_t^1 \mathrm{E}_{sY}[(Y - \mathrm{E}_{sY}[Y])^2]\,ds\,dt`
(`arXiv:2210.09398` Section 3, eq. `\label{eq:sy}`). -/
theorem logMomentEntropy_eq_double_integral_tiltedVariance {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ)
    (hInt : ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω)) μ) :
    logMomentEntropy Y μ =
      ∫ t in (0 : ℝ)..1, ∫ s in t..1,
        tiltedExpectation (fun ω ↦ s * Y ω)
          (fun ω ↦ (Y ω - tiltedExpectation (fun ω ↦ s * Y ω) Y μ) ^ 2) μ := by
  have hInt' : ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
        Integrable (fun ω ↦ Y ω * Real.exp (s * Y ω)) μ := fun s hs ↦
    ⟨(hInt s hs).1, integrable_mul_exp_of_integrable_sq_exp hY (hInt s hs).1 (hInt s hs).2⟩
  set Z : ℝ → ℝ := fun s ↦ ∫ ω, Real.exp (s * Y ω) ∂μ
  set Z' : ℝ → ℝ := fun s ↦ ∫ ω, Y ω * Real.exp (s * Y ω) ∂μ
  set Z'' : ℝ → ℝ := fun s ↦ ∫ ω, Y ω ^ 2 * Real.exp (s * Y ω) ∂μ
  set phi : ℝ → ℝ := fun s ↦ Real.log (Z s)
  set dphi : ℝ → ℝ := fun s ↦ Z' s / Z s
  set V : ℝ → ℝ := fun s ↦ Z'' s / Z s - dphi s ^ 2
  have hZ_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < Z s := fun s hs ↦ integral_exp_pos (hInt s hs).1
  have hZ_cont : ContinuousOn Z (Icc (0 : ℝ) 1) := continuousOn_integral_exp_mul zero_le_one hInt'
  have hZ'_cont : ContinuousOn Z' (Icc (0 : ℝ) 1) :=
    continuousOn_integral_mul_exp_mul zero_le_one hInt'
  have hZ''_cont : ContinuousOn Z'' (Icc (0 : ℝ) 1) :=
    continuousOn_integral_sq_mul_exp_mul zero_le_one hInt
  have hphi_cont : ContinuousOn phi (Icc (0 : ℝ) 1) :=
    ContinuousOn.log hZ_cont fun s hs ↦ (hZ_pos s hs).ne'
  have hdphi_cont : ContinuousOn dphi (Icc (0 : ℝ) 1) :=
    hZ'_cont.div hZ_cont fun s hs ↦ (hZ_pos s hs).ne'
  have hV_cont : ContinuousOn V (Icc (0 : ℝ) 1) :=
    (hZ''_cont.div hZ_cont fun s hs ↦ (hZ_pos s hs).ne').sub (hdphi_cont.pow 2)
  have hphi_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (dphi s) s := fun s hs ↦
    (hasDerivAt_integral_exp_mul_of_Ioo hs hInt').log (hZ_pos s ⟨hs.1.le, hs.2.le⟩).ne'
  have hdphi_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt dphi (V s) s := by
    intro s hs
    have hsmem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hd := (hasDerivAt_integral_mul_exp_mul_of_Ioo hY hs hInt).div
      (hasDerivAt_integral_exp_mul_of_Ioo hs hInt') (hZ_pos s hsmem).ne'
    refine hd.congr_deriv ?_
    dsimp only [V, dphi]
    change (Z'' s * Z s - Z' s * Z' s) / Z s ^ 2 = Z'' s / Z s - (Z' s / Z s) ^ 2
    have hZne : Z s ≠ 0 := (hZ_pos s hsmem).ne'
    field_simp [hZne]
  have hV_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      tiltedExpectation (fun ω ↦ s * Y ω)
        (fun ω ↦ (Y ω - tiltedExpectation (fun ω ↦ s * Y ω) Y μ) ^ 2) μ = V s := by
    intro s hs
    have hExp := (hInt s hs).1
    have hY2Exp := (hInt s hs).2
    have hYExp := (hInt' s hs).2
    set ms := tiltedExpectation (fun ω ↦ s * Y ω) Y μ
    have hexpand : (fun ω ↦ (Y ω - ms) ^ 2 * Real.exp (s * Y ω)) =
        fun ω ↦ (Y ω ^ 2 * Real.exp (s * Y ω) - (2 * ms) * (Y ω * Real.exp (s * Y ω))) +
          ms ^ 2 * Real.exp (s * Y ω) := funext fun ω ↦ by ring
    have hint_num : ∫ ω, (Y ω - ms) ^ 2 * Real.exp (s * Y ω) ∂μ =
        (Z'' s - (2 * ms) * Z' s) + ms ^ 2 * Z s := by
      rw [hexpand,
        integral_add
          (f := fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω) - (2 * ms) * (Y ω * Real.exp (s * Y ω)))
          (g := fun ω ↦ ms ^ 2 * Real.exp (s * Y ω)) (hY2Exp.sub (hYExp.const_mul _))
          (hExp.const_mul _),
        integral_sub (f := fun ω ↦ Y ω ^ 2 * Real.exp (s * Y ω))
          (g := fun ω ↦ (2 * ms) * (Y ω * Real.exp (s * Y ω))) hY2Exp (hYExp.const_mul _),
        integral_const_mul, integral_const_mul]
    have hms_eq : ms = dphi s := tiltedExpectation_def _ _ _
    have hZne : Z s ≠ 0 := (hZ_pos s hs).ne'
    rw [tiltedExpectation_def, hint_num, hms_eq]
    dsimp only [V, dphi]
    change ((Z'' s - 2 * (Z' s / Z s) * Z' s) + (Z' s / Z s) ^ 2 * Z s) / Z s =
      Z'' s / Z s - (Z' s / Z s) ^ 2
    field_simp [hZne]
    ring
  have hinner : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in t..1, tiltedExpectation (fun ω ↦ s * Y ω)
        (fun ω ↦ (Y ω - tiltedExpectation (fun ω ↦ s * Y ω) Y μ) ^ 2) μ) =
        dphi 1 - dphi t := by
    intro t ht
    have hcongr : ∫ s in t..1, tiltedExpectation (fun ω ↦ s * Y ω)
        (fun ω ↦ (Y ω - tiltedExpectation (fun ω ↦ s * Y ω) Y μ) ^ 2) μ =
        ∫ s in t..1, V s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.2] at hs
      exact hV_eq s ⟨ht.1.trans hs.1, hs.2⟩
    rw [hcongr]
    rcases ht.2.eq_or_lt with rfl | hlt
    · simp
    · have hV_int : IntervalIntegrable V volume t 1 :=
        (hV_cont.mono (Set.uIcc_of_le hlt.le ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable
      have ht_mem : Icc (0 : ℝ) 1 ∈ 𝓝[>] t := by
        filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
        exact ⟨ht.1.trans hx.1.le, hx.2.le⟩
      have h1_mem : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
        exact ⟨ht.1.trans hx.1.le, hx.2.le⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
        (fun s hs ↦ hdphi_deriv s ⟨ht.1.trans_lt hs.1, hs.2⟩) hV_int
        ((hdphi_cont t ht).tendsto.mono_left (nhdsWithin_le_iff.mpr ht_mem))
        ((hdphi_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr h1_mem))
  have houter : ∫ t in (0 : ℝ)..1,
      ∫ s in t..1, tiltedExpectation (fun ω ↦ s * Y ω)
        (fun ω ↦ (Y ω - tiltedExpectation (fun ω ↦ s * Y ω) Y μ) ^ 2) μ =
      ∫ t in (0 : ℝ)..1, (dphi 1 - dphi t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hinner t ht
  rw [houter, intervalIntegral.integral_sub intervalIntegrable_const
    ((hdphi_cont.mono (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)).intervalIntegrable)]
  have hconst : ∫ _ in (0 : ℝ)..1, dphi 1 = dphi 1 := by simp
  have hphi_int : ∫ t in (0 : ℝ)..1, dphi t = phi 1 - phi 0 := by
    have h0_mem : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      exact ⟨hx.1.le, hx.2.le⟩
    have h1_mem : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact ⟨hx.1.le, hx.2.le⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hphi_deriv
      ((hdphi_cont.mono (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ Subset.rfl)).intervalIntegrable)
      ((hphi_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr h0_mem))
      ((hphi_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr h1_mem))
  have hphi0 : phi 0 = 0 := by
    dsimp only [phi, Z]
    simp [probReal_univ]
  rw [hconst, hphi_int, hphi0, sub_zero]
  rw [logMomentEntropy_def, tiltedExpectation_def]
  dsimp only [dphi, phi, Z, Z']
  simp_rw [one_mul]

end FluctuationRepresentation

end Papers.arxiv_2210_09398
