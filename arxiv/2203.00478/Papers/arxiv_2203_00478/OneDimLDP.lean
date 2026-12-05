module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Long-term properties of finite-correlation time isotropic stochastic systems",
   arXiv:2203.00478, https://arxiv.org/abs/2203.00478, DOI:
   https://doi.org/10.1103/PhysRevE.105.054130. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00478.Defs
public import PaperLib.Probability.LargeDeviations.Varadhan
public import PaperLib.Probability.LargeDeviations.InverseContraction
public import PaperLib.Probability.Moments.Cumulant
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# One-Dimensional Large Deviation Principle, Cumulants, and Low-Frequency Limit

This module formalizes Section 2 of Il'yn, Kopyev, Sirota, and Zybin (`arXiv:2203.00478`),
established under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **1D multiplicative linear ODE (`\ref{1-1}`)**:
  For continuous $\xi : \mathbb{R} \to \mathbb{R}$, the unique solution to
  $\partial_t x(t) = \xi(t) x(t)$ with $x(0) = 1$ is $x(T) = \exp(\int_0^T \xi(t)\,dt)$,
  yielding $x(T) > 0$ and $x(T)^\eta = \exp(\eta \int_0^T \xi(t)\,dt)$
  (`oneDimODE_solution_eq_exp`, `oneDimODE_solution_pos`, `oneDimODE_solution_rpow_eq_exp`).
* **Large deviation principle and Varadhan's integral lemma (`\ref{x-via-w}`, `\ref{sup1}`,
  `\ref{1-2}`)**:
  Defines the one-dimensional Legendre transform `oneDimLegendreTransform` via
  `TauCeti.Probability.varadhanDual` and proves that when the empirical time averages
  $T^{-1} \int_0^T \xi(t)\,dt$ satisfy an LDP with rate function $J$ and Varadhan's tail
  condition, the generalized Lyapunov exponent $w(\eta)$ equals `oneDimLegendreTransform J η`
  (`oneDim_gle_eq_legendreTransform`).
* **Cumulant generating series and Ornstein–Uhlenbeck example (`\ref{1-02}`, `\ref{const-eta}`,
  `\ref{1-12log}`, `\ref{1-22}`, `\ref{1-21}`)**:
  Expands `ProbabilityTheory.cgf` into its Taylor series of `ProbabilityTheory.cumulant`s,
  proves that $w(\eta) = \sum_{n=0}^\infty \frac{w^{(n)}}{n!} \eta^n$ under dominated convergence
  of scaled cumulants (`gle_eq_tsum_integratedCumulants`), establishes $w(0) = 0$
  (`gle_zero_eq_zero`), and proves that the integrated second cumulant of the Ornstein–Uhlenbeck
  process equals $1$ independently of the correlation time $\varepsilon > 0$
  (`ornsteinUhlenbeck_integratedCumulant_eq_one`).
* **Low-frequency time rescaling and Fenchel–Legendre duality (`\ref{2-1}`, `\ref{2-12}`,
  `\ref{min-cond}`, `\ref{2-4}`, `\ref{2-41}`)**:
  Proves the action time-rescaling identity (`lowFrequency_action_rescale`), constant-path
  evaluation (`lowFrequency_const_path_integral`), saddle-point stationarity and attainment
  (`lowFrequency_saddlePoint_stationarity`, `lowFrequency_saddlePoint_attains_sup`), the
  normalization shift $C = -\inf L_0$ (`lowFrequency_normalization_const`), and Fenchel–Moreau
  biconjugate duality recovery of $J$ (`fenchel_biconjugate_of_convex_lsc`).

## Main declarations

* `oneDimODE_solution_eq_exp`, `oneDimODE_solution_pos`, `oneDimODE_solution_rpow_eq_exp`,
  `oneDimODE_solution_rpow_timeAvg`
* `oneDimLegendreTransform`, `oneDimLegendreTransform_def`,
  `oneDimLegendreTransform_eq_fenchelConjugate`, `oneDim_gle_eq_legendreTransform`,
  `oneDim_gle_eq_legendreTransform_of_exp_moment`
* `cgf_eq_tsum_cumulant`, `inv_mul_cgf_eq_tsum_scaled_cumulant`,
  `gle_eq_tsum_integratedCumulants`, `gle_zero_eq_zero`,
  `ornsteinUhlenbeckCumulant2`, `ornsteinUhlenbeck_integratedCumulant_eq_one`
* `lowFrequency_action_rescale`, `lowFrequency_const_path_integral`,
  `lowFrequency_saddlePoint_stationarity`, `lowFrequency_saddlePoint_attains_sup`,
  `lowFrequency_normalization_const`, `fenchel_biconjugate_of_convex_lsc`,
  `oneDimLegendreTransform_biconjugate_eq`

## Source correspondence

* `main.tex` Section 2 (lines 232–394):
  `\ref{1-1}`, `\ref{x-via-w}`, `\ref{sup1}`, `\ref{1-2}`, `\ref{Wdef}`, `\ref{1-02}`,
  `\ref{const-eta}`, `\ref{1-12log}`, `\ref{1-22}`, `\ref{1-21}`, `\ref{2-01}`, `\ref{2-1}`,
  `\ref{2-12}`, `\ref{min-cond}`, `\ref{2-4}`, `\ref{2-41}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval NNReal ProbabilityTheory

namespace Papers.arxiv_2203_00478

/-! ### 1. One-Dimensional Multiplicative Linear ODE (`\ref{1-1}`) -/

section OneDimODE

/-- Explicit exponential solution `x(T) = exp(\int_0^T \xi(t)\,dt)` to the one-dimensional linear
multiplicative ODE `\partial_t x(t) = \xi(t) x(t)` with initial value `x(0) = 1` (`\ref{1-1}`). -/
theorem oneDimODE_solution_eq_exp {ξ x : ℝ → ℝ} (hξ : Continuous ξ)
    (hx0 : x 0 = 1) (hx : ∀ t : ℝ, HasDerivAt x (ξ t * x t) t) (T : ℝ) :
    x T = Real.exp (∫ t in (0 : ℝ)..T, ξ t) := by
  let g : ℝ → ℝ := fun t ↦ x t * Real.exp (-∫ s in (0 : ℝ)..t, ξ s)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hint : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, ξ s) (ξ t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hξ.intervalIntegrable 0 t) hξ.aestronglyMeasurable.stronglyMeasurableAtFilter
        hξ.continuousAt
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-∫ s in (0 : ℝ)..u, ξ s))
        ((-ξ t) * Real.exp (-∫ s in (0 : ℝ)..t, ξ s)) t := by
      simpa [mul_comm] using (hint.neg).exp
    convert (hx t).mul hexp using 1
    ring
  have hg_const : g T = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) T 0
  have hg0 : g 0 = 1 := by simp [g, hx0]
  rw [hg0] at hg_const
  calc
    x T = (x T * Real.exp (-∫ s in (0 : ℝ)..T, ξ s)) * Real.exp (∫ s in (0 : ℝ)..T, ξ s) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = g T * Real.exp (∫ s in (0 : ℝ)..T, ξ s) := rfl
    _ = 1 * Real.exp (∫ s in (0 : ℝ)..T, ξ s) := by rw [hg_const]
    _ = Real.exp (∫ t in (0 : ℝ)..T, ξ t) := one_mul _

/-- Strict positivity `0 < x(T)` of the solution to `\partial_t x(t) = \xi(t) x(t)`, `x(0) = 1`. -/
theorem oneDimODE_solution_pos {ξ x : ℝ → ℝ} (hξ : Continuous ξ)
    (hx0 : x 0 = 1) (hx : ∀ t : ℝ, HasDerivAt x (ξ t * x t) t) (T : ℝ) :
    0 < x T := by
  rw [oneDimODE_solution_eq_exp hξ hx0 hx T]
  exact Real.exp_pos _

/-- Real power evaluation `x(T)^\eta = \exp(\eta \int_0^T \xi(t)\,dt)` (`\ref{x-via-w}`). -/
theorem oneDimODE_solution_rpow_eq_exp {ξ x : ℝ → ℝ} (hξ : Continuous ξ)
    (hx0 : x 0 = 1) (hx : ∀ t : ℝ, HasDerivAt x (ξ t * x t) t) (η T : ℝ) :
    x T ^ η = Real.exp (η * ∫ t in (0 : ℝ)..T, ξ t) := by
  rw [oneDimODE_solution_eq_exp hξ hx0 hx T, ← Real.exp_mul, mul_comm]

/-- Time-average exponential form `x(T)^\eta = \exp(T \eta \bar{\xi}_T)` (`\ref{x-via-w}`). -/
theorem oneDimODE_solution_rpow_timeAvg {ξ x : ℝ → ℝ} (hξ : Continuous ξ)
    (hx0 : x 0 = 1) (hx : ∀ t : ℝ, HasDerivAt x (ξ t * x t) t) (η : ℝ) {T : ℝ} (hT : T ≠ 0) :
    x T ^ η = Real.exp (T * (η * (T⁻¹ * ∫ t in (0 : ℝ)..T, ξ t))) := by
  rw [oneDimODE_solution_rpow_eq_exp hξ hx0 hx η T]
  congr 1
  field_simp [hT]

end OneDimODE

/-! ### 2. Large Deviation Principle and Varadhan's Lemma (`\ref{x-via-w}`, `\ref{sup1}`) -/

section OneDimVaradhan

/-- One-dimensional Legendre transform `w(\eta) = \sup_{a \in \mathbb{R}} (\eta a - J(a))`
of a rate function `J : ℝ → ℝ≥0∞` (`\ref{sup1}`, `\ref{2-41}`). -/
@[expose] def oneDimLegendreTransform (J : ℝ → ℝ≥0∞) (η : ℝ) : EReal :=
  TauCeti.Probability.varadhanDual J (fun a : ℝ ↦ η * a)

/-- Definitional unfolding of `oneDimLegendreTransform`. -/
theorem oneDimLegendreTransform_def (J : ℝ → ℝ≥0∞) (η : ℝ) :
    oneDimLegendreTransform J η = TauCeti.Probability.varadhanDual J (fun a : ℝ ↦ η * a) :=
  rfl

/-- Supremum formula `w(\eta) = \sup_{a \in \mathbb{R}} (\eta a - J(a))` in `EReal`. -/
theorem oneDimLegendreTransform_eq_sSup_range (J : ℝ → ℝ≥0∞) (η : ℝ) :
    oneDimLegendreTransform J η =
      sSup (Set.range fun a : ℝ ↦ ((η * a : ℝ) : EReal) - (J a : EReal)) :=
  TauCeti.Probability.varadhanDual_eq_sSup_range J (fun a : ℝ ↦ η * a)

/-- Lower bound `(\eta a : EReal) - (J a : EReal) \le w(\eta)` for every `a : ℝ`. -/
theorem le_oneDimLegendreTransform (J : ℝ → ℝ≥0∞) (η a : ℝ) :
    ((η * a : ℝ) : EReal) - (J a : EReal) ≤ oneDimLegendreTransform J η := by
  rw [oneDimLegendreTransform_eq_sSup_range]
  exact le_sSup ⟨a, rfl⟩

/-- Normalization `w(0) = 0` whenever the rate function `J` has a zero `J(a_0) = 0`
(line 385). -/
theorem oneDimLegendreTransform_zero_of_exists_eq_zero {J : ℝ → ℝ≥0∞} {a₀ : ℝ} (ha₀ : J a₀ = 0) :
    oneDimLegendreTransform J 0 = 0 := by
  rw [oneDimLegendreTransform_eq_sSup_range]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨a, rfl⟩
    simp only [zero_mul, EReal.coe_zero, zero_sub]
    rw [← neg_zero]
    exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_nonneg (J a))
  · refine le_trans ?_ (le_sSup ⟨a₀, rfl⟩)
    simp [ha₀]

/-- Identification of `oneDimLegendreTransform` with `TauCeti.fenchelConjugate` for the scalar
multiplication pairing `LinearMap.mul ℝ ℝ`. -/
theorem oneDimLegendreTransform_eq_fenchelConjugate (J : ℝ → ℝ≥0∞) (η : ℝ) :
    oneDimLegendreTransform J η =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun a : ℝ ↦ (J a : EReal)) η := by
  rw [oneDimLegendreTransform_eq_sSup_range, TauCeti.fenchelConjugate_apply, sSup_range]
  refine iSup_congr fun a ↦ ?_
  simp [mul_comm η a]

/-- **One-dimensional GLE via Varadhan's Integral Lemma (`\ref{x-via-w}`, `\ref{1-2}`).**
If the laws `μ T` of the time averages `T⁻¹ * ∫ t in (0 : ℝ)..T, ξ t ω` satisfy the LDP at speed
`T` (`invSpeedReal`) with rate function `J` and Varadhan's tail condition for `a ↦ η * a`, then
`T⁻¹ * log E[exp(η * ∫_0^T ξ(t) dt)]` converges in `EReal` to `oneDimLegendreTransform J η`. -/
theorem oneDim_gle_eq_legendreTransform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℝ → Ω → ℝ) (μ : ℝ → Measure ℝ)
    (J : ℝ → ℝ≥0∞) (η : ℝ)
    (hmeas : ∀ T : ℝ, Measurable (fun ω : Ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ξ t ω))
    (hμ : ∀ T : ℝ, μ T = P.map (fun ω : Ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ξ t ω))
    (hldp : TauCeti.Probability.HasLDP atTop TauCeti.Probability.invSpeedReal μ J)
    (htail : TauCeti.Probability.HasVaradhanTailCondition atTop
      TauCeti.Probability.invSpeedReal μ (fun a : ℝ ↦ η * a)) :
    Tendsto (fun T : ℝ ↦ ((T⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (η * ∫ t in (0 : ℝ)..T, ξ t ω)) ∂P))
      atTop (𝓝 (oneDimLegendreTransform J η)) := by
  have : ∀ T : ℝ, IsProbabilityMeasure (μ T) := fun T ↦
    ⟨by rw [hμ T, Measure.map_apply (hmeas T) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hcont : Continuous (fun a : ℝ ↦ η * a) := by fun_prop
  have hvar := hldp.tendsto_varadhan_prob TauCeti.Probability.tendsto_invSpeedReal_zero
    TauCeti.Probability.eventually_invSpeedReal_pos hcont htail
  refine hvar.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hinv : (TauCeti.Probability.invSpeedReal T : ℝ) = T⁻¹ :=
    TauCeti.Probability.coe_invSpeedReal_of_nonneg hT.le
  have hint_meas : Measurable (fun a : ℝ ↦
      ENNReal.ofReal (Real.exp ((η * a) / (TauCeti.Probability.invSpeedReal T : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul measurable_id).div_const _))
  rw [hμ T, lintegral_map hint_meas (hmeas T), hinv]
  congr 2
  refine lintegral_congr fun ω ↦ ?_
  congr 2
  have hcancel : (η * (T⁻¹ * ∫ t in (0 : ℝ)..T, ξ t ω)) / T⁻¹ =
      η * ∫ t in (0 : ℝ)..T, ξ t ω := by
    field_simp [hT.ne']
  rw [hcancel]

/-- Superlinear exponential moment criterion (`\ref{x-via-w}`, `\ref{1-2}`): if for some
`γ > 1` the scaled logarithmic `γ`-moment of `exp(η * ∫_0^T ξ)` has `limsup < ⊤`, then
Varadhan's tail condition holds automatically and the 1D GLE equals `oneDimLegendreTransform J η`.
-/
theorem oneDim_gle_eq_legendreTransform_of_exp_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℝ → Ω → ℝ) (μ : ℝ → Measure ℝ)
    (J : ℝ → ℝ≥0∞) (η : ℝ)
    (hmeas : ∀ T : ℝ, Measurable (fun ω : Ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ξ t ω))
    (hμ : ∀ T : ℝ, μ T = P.map (fun ω : Ω ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ξ t ω))
    (hldp : TauCeti.Probability.HasLDP atTop TauCeti.Probability.invSpeedReal μ J)
    {γ : ℝ} (hγ : 1 < γ)
    (hmom : limsup (fun T : ℝ ↦ ((T⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal
          (Real.exp (γ * (η * ∫ t in (0 : ℝ)..T, ξ t ω))) ∂P)) atTop < ⊤) :
    Tendsto (fun T : ℝ ↦ ((T⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (η * ∫ t in (0 : ℝ)..T, ξ t ω)) ∂P))
      atTop (𝓝 (oneDimLegendreTransform J η)) := by
  have htail : TauCeti.Probability.HasVaradhanTailCondition atTop
      TauCeti.Probability.invSpeedReal μ (fun a : ℝ ↦ η * a) := by
    refine TauCeti.Probability.hasVaradhanTailCondition_of_exp_moment
      TauCeti.Probability.eventually_invSpeedReal_pos (measurable_const.mul measurable_id) hγ ?_
    have heq : (fun T : ℝ ↦ ((TauCeti.Probability.invSpeedReal T : ℝ) : EReal) *
          ENNReal.log (∫⁻ a, ENNReal.ofReal
            (Real.exp (γ * (η * a) / (TauCeti.Probability.invSpeedReal T : ℝ))) ∂μ T))
        =ᶠ[atTop] fun T : ℝ ↦ ((T⁻¹ : ℝ) : EReal) *
          ENNReal.log (∫⁻ ω, ENNReal.ofReal
            (Real.exp (γ * (η * ∫ t in (0 : ℝ)..T, ξ t ω))) ∂P) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hinv : (TauCeti.Probability.invSpeedReal T : ℝ) = T⁻¹ :=
        TauCeti.Probability.coe_invSpeedReal_of_nonneg hT.le
      have hint_meas : Measurable (fun a : ℝ ↦
          ENNReal.ofReal (Real.exp (γ * (η * a) / (TauCeti.Probability.invSpeedReal T : ℝ)))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (((measurable_const.mul measurable_id).const_mul _).div_const _))
      rw [hμ T, lintegral_map hint_meas (hmeas T), hinv]
      congr 2
      refine lintegral_congr fun ω ↦ ?_
      congr 2
      have hcancel : γ * (η * (T⁻¹ * ∫ t in (0 : ℝ)..T, ξ t ω)) / T⁻¹ =
          γ * (η * ∫ t in (0 : ℝ)..T, ξ t ω) := by
        field_simp [hT.ne']
      rw [hcancel]
    rwa [limsup_congr heq]
  exact oneDim_gle_eq_legendreTransform P ξ μ J η hmeas hμ hldp htail

end OneDimVaradhan

/-! ### 3. Cumulant Generating Series and Ornstein–Uhlenbeck Example (`\ref{1-02}`–`\ref{1-21}`) -/

section CumulantSeries

/-- Taylor series expansion of the cumulant generating function `ProbabilityTheory.cgf X P η`
around `η = 0` in terms of `ProbabilityTheory.cumulant X n P` (`\ref{1-02}`). -/
theorem cgf_eq_tsum_cumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : 0 ∈ interior (ProbabilityTheory.integrableExpSet X P)) :
    ∀ᶠ η : ℝ in 𝓝 0,
      ProbabilityTheory.cgf X P η =
        ∑' n : ℕ, ProbabilityTheory.cumulant X n P / (n.factorial : ℝ) * η ^ n := by
  have hfps := (ProbabilityTheory.analyticAt_cgf hX).hasFPowerSeriesAt
  filter_upwards [hasFPowerSeriesAt_iff.mp hfps] with η hη
  rw [zero_add] at hη
  have hterm : (fun n : ℕ ↦ η ^ n •
      (FormalMultilinearSeries.ofScalars ℝ
        (fun k ↦ iteratedDeriv k (ProbabilityTheory.cgf X P) 0 / k.factorial)).coeff n) =
      fun n : ℕ ↦ ProbabilityTheory.cumulant X n P / (n.factorial : ℝ) * η ^ n := by
    ext n
    simp only [FormalMultilinearSeries.coeff_ofScalars, ProbabilityTheory.cumulant_def,
      smul_eq_mul, mul_comm]
  rw [hterm] at hη
  exact hη.tsum_eq.symm

/-- Scaled cumulant generating function expansion `T⁻¹ * cgf (S T) P η` around `η = 0`. -/
theorem inv_mul_cgf_eq_tsum_scaled_cumulant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : 0 ∈ interior (ProbabilityTheory.integrableExpSet X P)) (T : ℝ) :
    ∀ᶠ η : ℝ in 𝓝 0,
      T⁻¹ * ProbabilityTheory.cgf X P η =
        ∑' n : ℕ, (T⁻¹ * ProbabilityTheory.cumulant X n P / (n.factorial : ℝ)) * η ^ n := by
  filter_upwards [cgf_eq_tsum_cumulant hX] with η hη
  rw [hη, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Change of variables `u_j = t₁ - t_j` mapping the box `[0, T]^m` to `[t₁ - T, t₁]^m`. -/
theorem integral_shift_box_eq {m : ℕ} (W : (Fin m → ℝ) → ℝ) (t₁ T : ℝ) :
    ∫ t in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) T), W (fun j ↦ t₁ - t j) =
      ∫ u in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (t₁ - T) t₁), W u := by
  let Φ : (Fin m → ℝ) → (Fin m → ℝ) := fun u j ↦ t₁ - u j
  have hΦ_eq : Φ = (fun v ↦ (fun _ : Fin m ↦ t₁) + v) ∘ Neg.neg := by
    ext u j
    simp [Φ, sub_eq_add_neg]
  have hmp : MeasurePreserving Φ volume volume := by
    rw [hΦ_eq]
    exact (measurePreserving_add_left volume (fun _ : Fin m ↦ t₁)).comp
      (Measure.measurePreserving_neg volume)
  have hemb : MeasurableEmbedding Φ := by
    rw [hΦ_eq]
    exact (MeasurableEquiv.addLeft (fun _ : Fin m ↦ t₁)).measurableEmbedding.comp
      (MeasurableEquiv.neg (Fin m → ℝ)).measurableEmbedding
  have hpre : Φ ⁻¹' Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (t₁ - T) t₁) =
      Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) T) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, Φ]
    refine forall_congr' fun j ↦ ?_
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [← hpre]
  exact hmp.setIntegral_preimage_emb hemb W
    (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (t₁ - T) t₁))

/-- **Stationary multi-time cumulant integral asymptotics (`\ref{1-22}`, lines 298–305):**
for any integrable connected correlator `W : (Fin m → ℝ) → ℝ` (`n = m + 1`),
`T⁻¹ \int_0^T (\int_{[0,T]^m} W(t₁ - t₂, ..., t₁ - t_{m+1})\,dt₂\cdots dt_{m+1})\,dt₁ \to
\int_{\mathbb{R}^m} W(u)\,du` as `T → ∞`. -/
theorem tendsto_inv_mul_integral_stationaryCumulant {m : ℕ}
    {W : (Fin m → ℝ) → ℝ} (hW : Integrable W volume) :
    Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ t₁ in (0 : ℝ)..T,
        ∫ t in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) T), W (fun j ↦ t₁ - t j))
      atTop (𝓝 (∫ u : Fin m → ℝ, W u)) := by
  let g : ℝ → ℝ → ℝ := fun T τ ↦
    ∫ u in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc ((τ - 1) * T) (τ * T)), W u
  have heq :
      (fun T : ℝ ↦ T⁻¹ * ∫ t₁ in (0 : ℝ)..T,
        ∫ t in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) T), W (fun j ↦ t₁ - t j)) =ᶠ[atTop]
      fun T : ℝ ↦ ∫ τ in (0 : ℝ)..1, g T τ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hinner :
        (fun t₁ : ℝ ↦
          ∫ t in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) T), W (fun j ↦ t₁ - t j)) =
        fun t₁ : ℝ ↦
          ∫ u in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (t₁ - T) t₁), W u := by
      ext t₁
      exact integral_shift_box_eq W t₁ T
    rw [hinner]
    have hmul := intervalIntegral.integral_comp_mul_right
      (fun t₁ : ℝ ↦ ∫ u in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (t₁ - T) t₁), W u)
      (a := (0 : ℝ)) (b := (1 : ℝ)) hT.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at hmul
    rw [← hmul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [g]
    congr 2
    ext u
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    refine forall_congr' fun j ↦ ?_
    have hsub : τ * T - T = (τ - 1) * T := by ring
    rw [hsub]
  rw [tendsto_congr' heq]
  have hpointwise : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun T : ℝ ↦ g T τ) atTop (𝓝 (∫ u : Fin m → ℝ, W u)) := by
    intro τ hτ
    have hbox_meas : ∀ T : ℝ,
        MeasurableSet (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc ((τ - 1) * T) (τ * T))) :=
      fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hrewrite : (fun T : ℝ ↦ g T τ) =
        fun T : ℝ ↦ ∫ u : Fin m → ℝ,
          (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc ((τ - 1) * T) (τ * T))).indicator W u := by
      ext T
      exact (integral_indicator (hbox_meas T)).symm
    rw [hrewrite]
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖W u‖)
      (Filter.Eventually.of_forall fun T ↦ hW.aestronglyMeasurable.indicator (hbox_meas T))
      (Filter.Eventually.of_forall fun T ↦
        Filter.Eventually.of_forall fun u ↦ norm_indicator_le_norm_self W u)
      hW.norm
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hlo : Tendsto (fun T : ℝ ↦ (τ - 1) * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith [hτ.2]) tendsto_id
    have hhi : Tendsto (fun T : ℝ ↦ τ * T) atTop atTop :=
      Tendsto.const_mul_atTop hτ.1 tendsto_id
    have hev_j : ∀ j : Fin m, ∀ᶠ T : ℝ in atTop, u j ∈ Set.Icc ((τ - 1) * T) (τ * T) := by
      intro j
      filter_upwards [hlo.eventually (eventually_le_atBot (u j)),
        hhi.eventually (eventually_ge_atTop (u j))] with T h1 h2
      exact ⟨h1, h2⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.mpr hev_j] with T hT
    symm
    rw [Set.indicator_of_mem]
    intro j _
    exact hT j
  have hconst_int : ∫ _τ in (0 : ℝ)..1, (∫ u : Fin m → ℝ, W u) = ∫ u : Fin m → ℝ, W u := by
    simp
  rw [← hconst_int]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _τ ↦ ∫ u : Fin m → ℝ, ‖W u‖)
    (Filter.Eventually.of_forall fun T ↦ ?_)
    (Filter.Eventually.of_forall fun T ↦ Filter.Eventually.of_forall fun τ _ ↦ ?_)
    intervalIntegrable_const
    ?_
  · -- AEStronglyMeasurable of τ ↦ g T τ on (0, 1)
    let S_prod : Set (ℝ × (Fin m → ℝ)) :=
      {p | p.2 ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc ((p.1 - 1) * T) (p.1 * T))}
    have hbox_meas_prod : MeasurableSet S_prod := by
      have heq_set : S_prod =
          ⋂ j : Fin m, ({p : ℝ × (Fin m → ℝ) | (p.1 - 1) * T ≤ p.2 j} ∩
            {p : ℝ × (Fin m → ℝ) | p.2 j ≤ p.1 * T}) := by
        ext ⟨τ, u⟩
        simp only [S_prod, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_Icc, Set.mem_iInter, Set.mem_inter_iff]
      rw [heq_set]
      refine MeasurableSet.iInter fun j ↦ MeasurableSet.inter ?_ ?_
      · exact measurableSet_le ((measurable_fst.sub measurable_const).mul measurable_const)
          ((measurable_pi_apply j).comp measurable_snd)
      · exact measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
          (measurable_fst.mul measurable_const)
    let W₀ : (Fin m → ℝ) → ℝ := hW.aestronglyMeasurable.mk W
    have hW₀_meas : StronglyMeasurable W₀ := hW.aestronglyMeasurable.stronglyMeasurable_mk
    have hW_ae : W =ᵐ[volume] W₀ := hW.aestronglyMeasurable.ae_eq_mk
    have h_int_meas : StronglyMeasurable (fun τ : ℝ ↦
        ∫ u : Fin m → ℝ, S_prod.indicator (fun q : ℝ × (Fin m → ℝ) ↦ W₀ q.2) (τ, u)) :=
      StronglyMeasurable.integral_prod_right'
        ((hW₀_meas.comp_measurable measurable_snd).indicator hbox_meas_prod)
    refine h_int_meas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun τ ↦ ?_)
    have hbox_meas :
        MeasurableSet (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc ((τ - 1) * T) (τ * T))) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    dsimp only [g]
    rw [← integral_indicator hbox_meas]
    refine integral_congr_ae ?_
    filter_upwards [hW_ae] with u hu
    by_cases hmem : u ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc ((τ - 1) * T) (τ * T))
    · have hmem' : (τ, u) ∈ S_prod := hmem
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hu]
    · have hmem' : (τ, u) ∉ S_prod := hmem
      simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  · -- Norm bound `‖g T τ‖ ≤ ∫ u, ‖W u‖`
    calc
      ‖g T τ‖ ≤ ∫ u in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc ((τ - 1) * T) (τ * T)), ‖W u‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ u : Fin m → ℝ, ‖W u‖ :=
        setIntegral_le_integral hW.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
  · -- Almost everywhere convergence on `uIoc 0 1`
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with τ hne1 hτ
    exact hpointwise τ ⟨hτ.1, lt_of_le_of_ne hτ.2 hne1⟩

/-- **GLE cumulant series expansion (`\ref{1-12log}`, `\ref{1-22}`, `\ref{1-21}`).**
If the scaled cumulants `T⁻¹ * ProbabilityTheory.cumulant (S T) n P` converge as `T → ∞` to the
integrated cumulants `w_cum n` with a summable dominating bound, and `T⁻¹ * cgf (S T) P η`
converges to `w_gle η`, then `w_gle η = \sum_{n=0}^\infty \frac{w^{(n)}}{n!} \eta^n`. -/
theorem gle_eq_tsum_integratedCumulants {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : ℝ → Ω → ℝ) (w_cum : ℕ → ℝ) (w_gle : ℝ → ℝ) (η : ℝ) (M : ℕ → ℝ)
    (h_series : ∀ᶠ T : ℝ in atTop,
      T⁻¹ * ProbabilityTheory.cgf (S T) P η =
        ∑' n : ℕ, (T⁻¹ * ProbabilityTheory.cumulant (S T) n P / (n.factorial : ℝ)) * η ^ n)
    (h_cum : ∀ n : ℕ,
      Tendsto (fun T : ℝ ↦ T⁻¹ * ProbabilityTheory.cumulant (S T) n P) atTop (𝓝 (w_cum n)))
    (h_dom : ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      ‖(T⁻¹ * ProbabilityTheory.cumulant (S T) n P / (n.factorial : ℝ)) * η ^ n‖ ≤ M n)
    (hM : Summable M)
    (h_gle : Tendsto (fun T : ℝ ↦ T⁻¹ * ProbabilityTheory.cgf (S T) P η) atTop (𝓝 (w_gle η))) :
    w_gle η = ∑' n : ℕ, (w_cum n / (n.factorial : ℝ)) * η ^ n := by
  have htsum_tendsto :
      Tendsto (fun T : ℝ ↦
          ∑' n : ℕ, (T⁻¹ * ProbabilityTheory.cumulant (S T) n P / (n.factorial : ℝ)) * η ^ n)
        atTop (𝓝 (∑' n : ℕ, (w_cum n / (n.factorial : ℝ)) * η ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hM (fun n ↦ ?_) h_dom
    exact ((h_cum n).div_const (n.factorial : ℝ)).mul_const (η ^ n)
  exact tendsto_nhds_unique h_gle (htsum_tendsto.congr' (h_series.mono fun _ h ↦ h.symm))

/-- **Stationary multi-time cumulant series for the GLE (`\ref{1-12log}`, `\ref{1-22}`,
`\ref{1-21}`):**
combining `gle_eq_tsum_integratedCumulants` with `tendsto_inv_mul_integral_stationaryCumulant`,
when `cumulant (S T) (m + 1) P` is the `(m + 1)`-fold integral of a stationary integrable
connected correlator `W m`, the GLE equals `\sum_{m=0}^\infty \frac{w^{(m+1)}}{(m+1)!}\eta^{m+1}`
with `w^{(m+1)} = \int_{\mathbb{R}^m} W^{(m+1)}(u)\,du`. -/
theorem gle_eq_tsum_stationaryCumulants {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : ℝ → Ω → ℝ) (W : ∀ m : ℕ, (Fin m → ℝ) → ℝ) (w_gle : ℝ → ℝ) (η : ℝ) (M : ℕ → ℝ)
    (hW : ∀ m : ℕ, Integrable (W m) volume)
    (h_cum0 : ∀ᶠ T : ℝ in atTop, ProbabilityTheory.cumulant (S T) 0 P = 0)
    (h_cum_succ : ∀ m : ℕ, ∀ᶠ T : ℝ in atTop,
      ProbabilityTheory.cumulant (S T) (m + 1) P =
        ∫ t₁ in (0 : ℝ)..T,
          ∫ t in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) T), W m (fun j ↦ t₁ - t j))
    (h_series : ∀ᶠ T : ℝ in atTop,
      T⁻¹ * ProbabilityTheory.cgf (S T) P η =
        ∑' n : ℕ, (T⁻¹ * ProbabilityTheory.cumulant (S T) n P / (n.factorial : ℝ)) * η ^ n)
    (h_dom : ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      ‖(T⁻¹ * ProbabilityTheory.cumulant (S T) n P / (n.factorial : ℝ)) * η ^ n‖ ≤ M n)
    (hM : Summable M)
    (h_gle : Tendsto (fun T : ℝ ↦ T⁻¹ * ProbabilityTheory.cgf (S T) P η) atTop (𝓝 (w_gle η))) :
    w_gle η =
      ∑' m : ℕ, ((∫ u : Fin m → ℝ, W m u) / ((m + 1).factorial : ℝ)) * η ^ (m + 1) := by
  let w_cum : ℕ → ℝ := Nat.rec 0 (fun m _ ↦ ∫ u : Fin m → ℝ, W m u)
  have hw_cum_tendsto : ∀ n : ℕ,
      Tendsto (fun T : ℝ ↦ T⁻¹ * ProbabilityTheory.cumulant (S T) n P) atTop (𝓝 (w_cum n)) := by
    intro n
    cases n with
    | zero =>
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h_cum0] with T hT
        simp [w_cum, hT]
    | succ m =>
        refine (tendsto_inv_mul_integral_stationaryCumulant (hW m)).congr' ?_
        filter_upwards [h_cum_succ m] with T hT
        simp [hT]
  have htsum :=
    gle_eq_tsum_integratedCumulants S w_cum w_gle η M h_series hw_cum_tendsto h_dom hM h_gle
  have hs : Summable (fun n : ℕ ↦ (w_cum n / (n.factorial : ℝ)) * η ^ n) := by
    refine Summable.of_norm_bounded (g := M) hM fun n ↦ ?_
    exact le_of_tendsto (((hw_cum_tendsto n).div_const (n.factorial : ℝ)).mul_const (η ^ n)).norm
      (h_dom.mono fun T hT ↦ hT n)
  rw [htsum, hs.tsum_eq_zero_add]
  dsimp only [w_cum]
  simp

/-- Normalization of the GLE at `η = 0`: `w(0) = 0` (line 385). -/
theorem gle_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsZeroOrProbabilityMeasure P] (S : ℝ → Ω → ℝ) (w_gle : ℝ → ℝ)
    (h_gle : Tendsto (fun T : ℝ ↦ T⁻¹ * ProbabilityTheory.cgf (S T) P 0) atTop (𝓝 (w_gle 0))) :
    w_gle 0 = 0 := by
  have hzero : (fun T : ℝ ↦ T⁻¹ * ProbabilityTheory.cgf (S T) P 0) = fun _ ↦ (0 : ℝ) := by
    ext T
    simp [ProbabilityTheory.cgf_zero]
  rw [hzero] at h_gle
  exact tendsto_nhds_unique h_gle tendsto_const_nhds

/-- Second-order connected correlator `W^{(2)}(u) = \frac{1}{2\varepsilon} e^{-|u|/\varepsilon}`
of the stationary Ornstein–Uhlenbeck process with correlation time `\varepsilon > 0`
(lines 331–332). -/
@[expose] def ornsteinUhlenbeckCumulant2 (ε u : ℝ) : ℝ :=
  (2 * ε)⁻¹ * Real.exp (-|u| / ε)

/-- Pointwise evaluation of `ornsteinUhlenbeckCumulant2`. -/
@[simp]
theorem ornsteinUhlenbeckCumulant2_apply (ε u : ℝ) :
    ornsteinUhlenbeckCumulant2 ε u = (2 * ε)⁻¹ * Real.exp (-|u| / ε) :=
  rfl

/-- **Ornstein–Uhlenbeck integrated second cumulant (lines 331–332):**
`w^{(2)} = \int_{-\infty}^{\infty} W^{(2)}(u)\,du = 1`, independent of the correlation time
`\varepsilon > 0`. -/
theorem ornsteinUhlenbeck_integratedCumulant_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ u : ℝ, ornsteinUhlenbeckCumulant2 ε u = 1 := by
  have hfun : (fun u : ℝ ↦ ornsteinUhlenbeckCumulant2 ε u) =
      fun u : ℝ ↦ (2 * ε)⁻¹ * Real.exp (-(ε⁻¹ * |u|)) := by
    ext u
    simp only [ornsteinUhlenbeckCumulant2_apply]
    congr 2
    ring
  rw [hfun, MeasureTheory.integral_const_mul, TauCeti.integral_exp_neg_mul_abs (inv_pos.2 hε)]
  field_simp [hε.ne']

end CumulantSeries

/-! ### 4. Low-Frequency Time Rescaling and Fenchel–Legendre Duality (`\ref{2-1}`–`\ref{2-41}`) -/

section LowFrequencyLimit

/-- **Low-frequency time-rescaling identity (`\ref{2-1}`):**
Under `t = \tau T` and `\xi_T(\tau) = \xi(\tau T)`,
`\int_0^T L_0(\xi(t))\,dt = T \int_0^1 L_0(\xi_T(\tau))\,d\tau`. -/
theorem lowFrequency_action_rescale (T : ℝ) (ξ L₀ : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..T, L₀ (ξ t) = T * ∫ τ in (0 : ℝ)..1, L₀ (ξ (τ * T)) := by
  have h := intervalIntegral.mul_integral_comp_mul_right
    (a := (0 : ℝ)) (b := (1 : ℝ)) (f := fun t ↦ L₀ (ξ t)) (c := T)
  simpa using h.symm

/-- Constant-path evaluation on `[0, 1]`: `\int_0^1 (\eta a - J(a))\,d\tau = \eta a - J(a)`
(`\ref{2-4}`, line 388). -/
theorem lowFrequency_const_path_integral (η a : ℝ) (J : ℝ → ℝ) :
    ∫ _τ in (0 : ℝ)..1, (η * a - J a) = η * a - J a := by
  simp

/-- **Saddle-point stationarity condition (`\ref{min-cond}`, line 374):**
If `\partial_\xi J(\xi_s) = \eta`, then `\xi_s` is a stationary point of
`\xi \mapsto \eta\xi - J(\xi)`. -/
theorem lowFrequency_saddlePoint_stationarity {J : ℝ → ℝ} {η ξ_s : ℝ}
    (hJ : HasDerivAt J η ξ_s) :
    HasDerivAt (fun a : ℝ ↦ η * a - J a) 0 ξ_s := by
  simpa using ((hasDerivAt_id ξ_s).const_mul η).fun_sub hJ

/-- **Saddle-point global maximizer for convex rate functions (`\ref{min-cond}`, `\ref{2-41}`):**
When `J : ℝ → ℝ` is convex and differentiable at `\xi_s` with `J'(\xi_s) = \eta`, `\xi_s` attains
the global supremum in `w(\eta) = \sup_\xi (\eta\xi - J(\xi)) = \eta\xi_s - J(\xi_s)`. -/
theorem lowFrequency_saddlePoint_attains_sup {J : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ J) {η ξ_s : ℝ} (hJ : HasDerivAt J η ξ_s) :
    (∀ a : ℝ, η * a - J a ≤ η * ξ_s - J ξ_s) ∧
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun a : ℝ ↦ (J a : EReal)) η =
        ((η * ξ_s - J ξ_s : ℝ) : EReal) := by
  have hle : ∀ a : ℝ, η * a - J a ≤ η * ξ_s - J ξ_s := by
    intro a
    have hline : HasDerivAt (fun t : ℝ ↦ ξ_s + t * (a - ξ_s)) (a - ξ_s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a - ξ_s)).const_add ξ_s
    have hJ0 : HasDerivAt J η (ξ_s + 0 * (a - ξ_s)) := by simpa using hJ
    have hcomp : HasDerivAt (fun t : ℝ ↦ J (ξ_s + t * (a - ξ_s))) (η * (a - ξ_s)) 0 :=
      hJ0.comp (0 : ℝ) hline
    have hnhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht
    have htendsto : Tendsto (fun t : ℝ ↦ t⁻¹ * (J (ξ_s + t * (a - ξ_s)) - J ξ_s))
        (𝓝[>] (0 : ℝ)) (𝓝 (η * (a - ξ_s))) := by
      simpa [slope_def_field, div_eq_inv_mul] using
        hcomp.tendsto_slope_zero.mono_left hnhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        t⁻¹ * (J (ξ_s + t * (a - ξ_s)) - J ξ_s) ≤ J a - J ξ_s := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv_t := hconv.2 (Set.mem_univ ξ_s) (Set.mem_univ a)
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv_t
      have hpt : (1 - t) * ξ_s + t * a = ξ_s + t * (a - ξ_s) := by ring
      rw [hpt] at hconv_t
      have hdiff : J (ξ_s + t * (a - ξ_s)) - J ξ_s ≤ t * (J a - J ξ_s) := by linarith
      calc
        t⁻¹ * (J (ξ_s + t * (a - ξ_s)) - J ξ_s) ≤ t⁻¹ * (t * (J a - J ξ_s)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 ht.1.le)
        _ = J a - J ξ_s := inv_mul_cancel_left₀ ht.1.ne' _
    have hslope : η * (a - ξ_s) ≤ J a - J ξ_s := le_of_tendsto htendsto hev
    linarith
  refine ⟨hle, ?_⟩
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun a ↦ ?_) (le_iSup_of_le ξ_s (by simp [mul_comm ξ_s η]))
  simp only [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith [hle a]

/-- **Normalization constant in the low-frequency limit (`\ref{2-12}`, line 385):**
For any function `L₀ : ℝ → ℝ` bounded below, shifting by `C = -\inf_{a \in \mathbb{R}} L_0(a)`
yields `J(a) = L_0(a) + C \ge 0` with `w(0) = 0`. -/
theorem lowFrequency_normalization_const {L₀ : ℝ → ℝ} (hbdd : BddBelow (Set.range L₀)) :
    oneDimLegendreTransform
      (fun a : ℝ ↦ ENNReal.ofReal (L₀ a + (-sInf (Set.range L₀)))) 0 = 0 := by
  rw [oneDimLegendreTransform_eq_sSup_range]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨a, rfl⟩
    simp only [zero_mul, EReal.coe_zero, zero_sub]
    rw [← neg_zero]
    exact EReal.neg_le_neg_iff.2
      (EReal.coe_ennreal_nonneg (ENNReal.ofReal (L₀ a + (-sInf (Set.range L₀)))))
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
    obtain ⟨r, hzr, hr0⟩ := EReal.exists_between_coe_real hz
    have hr_pos : 0 < -r := neg_pos.2 (EReal.coe_lt_coe_iff.1 hr0)
    have hlt : sInf (Set.range L₀) < sInf (Set.range L₀) + (-r) := lt_add_of_pos_right _ hr_pos
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (Set.range_nonempty L₀) hlt
    have hnonneg : 0 ≤ L₀ a + (-sInf (Set.range L₀)) := by
      linarith [csInf_le hbdd (Set.mem_range_self a)]
    have hle_neg_r : L₀ a + (-sInf (Set.range L₀)) ≤ -r := by linarith
    refine hzr.le.trans (le_trans ?_ (le_sSup ⟨a, rfl⟩))
    simp only [zero_mul, EReal.coe_zero, zero_sub]
    have hcoe : ((-r : ℝ) : EReal) = (ENNReal.ofReal (-r) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr_pos.le]
    rw [show (r : EReal) = -((-r : ℝ) : EReal) by simp [EReal.coe_neg], hcoe]
    exact EReal.neg_le_neg_iff.2
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 (ENNReal.ofReal_le_ofReal hle_neg_r))

/-- **Fenchel–Moreau biconjugate duality (`\ref{sup1}`, `\ref{2-41}`, line 390):**
Every convex lower semicontinuous function `J : ℝ → ℝ` equals its Fenchel–Legendre biconjugate
`J^{**} = J`. -/
theorem fenchel_biconjugate_of_convex_lsc {J : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ J) (hlsc : LowerSemicontinuous J) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun a : ℝ ↦ (J a : EReal))) =
      fun a : ℝ ↦ (J a : EReal) := by
  have hflip : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    exact mul_comm y x
  nth_rw 1 [← hflip]
  refine TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := LinearMap.mul ℝ ℝ)
    (fun ℓ : ℝ →L[ℝ] ℝ ↦ ⟨ℓ 1, fun x ↦ by
      have hx : ℓ x = x * ℓ 1 := by
        calc
          ℓ x = ℓ (x • (1 : ℝ)) := by simp
          _ = x • ℓ 1 := map_smul ℓ x 1
          _ = x * ℓ 1 := smul_eq_mul x (ℓ 1)
      simp [hx]⟩) ?_ ?_ (fun a ↦ EReal.coe_ne_bot (J a))
  · have hepi : {p : ℝ × ℝ | (J p.1 : EReal) ≤ (p.2 : EReal)} =
        {p : ℝ × ℝ | p.1 ∈ Set.univ ∧ J p.1 ≤ p.2} := by
      ext p
      simp [EReal.coe_le_coe_iff]
    rw [hepi]
    exact hconv.convex_epigraph
  · intro x y hy
    cases y using EReal.rec with
    | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd hy (not_lt_of_ge le_top)
    | coe r =>
        filter_upwards [hlsc x r (EReal.coe_lt_coe_iff.1 hy)] with x' hx'
        exact EReal.coe_lt_coe_iff.2 hx'

/-- Recovery of a nonnegative convex lower semicontinuous rate function `J : ℝ → ℝ` as the
Fenchel conjugate of `oneDimLegendreTransform` (`\ref{sup1}`, `\ref{2-41}`, line 390). -/
theorem oneDimLegendreTransform_biconjugate_eq {J : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ J) (hlsc : LowerSemicontinuous J)
    (hnonneg : ∀ a : ℝ, 0 ≤ J a) (a : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (oneDimLegendreTransform (fun x : ℝ ↦ ENNReal.ofReal (J x))) a =
      (J a : EReal) := by
  have hfun : oneDimLegendreTransform (fun x : ℝ ↦ ENNReal.ofReal (J x)) =
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ (J x : EReal)) := by
    ext η
    rw [oneDimLegendreTransform_eq_fenchelConjugate]
    congr 1
    ext x
    rw [EReal.coe_ennreal_ofReal, max_eq_left (hnonneg x)]
  rw [hfun]
  exact congrFun (fenchel_biconjugate_of_convex_lsc hconv hlsc) a

end LowFrequencyLimit

end Papers.arxiv_2203_00478
