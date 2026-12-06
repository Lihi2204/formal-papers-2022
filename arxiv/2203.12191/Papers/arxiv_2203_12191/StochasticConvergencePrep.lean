module

/- Source paper attribution (adapted work):
Authors/Creators: Hailiang Liu, Xuping Tian
Title: An Adaptive Gradient Method with Energy and Momentum
Source: arXiv:2203.12191 (2022-03-23), https://arxiv.org/abs/2203.12191
Journal: Ann. Appl. Math. 38(2022)1-40, DOI: 10.4208/aam.OA-2021-0095
Copyright © 2022 Hailiang Liu and Xuping Tian
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: provided without warranties (CC BY 4.0 Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original authors or publisher is implied.
See README.md. -/

public import Papers.arxiv_2203_12191.Algorithm
public import Papers.arxiv_2203_12191.StochasticAssumptions
public import Papers.arxiv_2203_12191.StochasticStability

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2203_12191.EnergyBounds
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Independence.CondExp

/-!
# Stochastic Convergence Constants and Auxiliary Estimates for AEGDM

This module formalizes the coordinate minimum functional `minCoord`, the convergence constants
`C₁`, `C₂`, `C₃`, freezing/Tonelli/Cauchy–Schwarz expectation bounds, and the pathwise one-step
smoothness and energy-weighted sum estimates underlying Theorem 4.6 (Appendix E)
and Theorem 4.7 (Appendix F) from Hailiang Liu
and Xuping Tian, *An Adaptive Gradient Method with Energy and Momentum* (`arXiv:2203.12191`).

## Main declarations

- **Coordinate minimum & convergence constants**: `minCoord`, `minCoord_le`, `le_minCoord`,
  `measurable_minCoord`, `stochConvConstC1`, `stochConvConstC2`, `stochConvConstC3`.
- **Stochastic expectation helpers**: `stochObj_add_const_ge`, `stochObj_add_const_le`,
  `integral_prod_bound_of_indep`, `integrable_of_measurable_norm_le`,
  `integral_sum_abs_sum_mul_le`.
- **Appendix E pathwise & freezing helpers**: `stochStepScale`, `measurable_stochStepScale`,
  `integral_stochStepScale_inner_eq`, `stochAegdm_pathwise_step_bound`,
  `stochAegdm_pathwise_sums`.

## Source correspondence

Anchored to `AEGDM.tex`:
- Section 4.2 & Appendix E (Theorem 4.6, Eqs. (E.1)–(E.13), lines 550–563, 1441–1595):
  `stochConvConstC1`, `stochConvConstC2`, `stochConvConstC3`, `stochAegdm_pathwise_step_bound`,
  `stochAegdm_pathwise_sums`, `integral_sum_abs_sum_mul_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2203_12191

/-! ### Coordinate minimum, constants, and `L_F`-smoothness -/

section ConstantsAndSmoothness

variable {n : ℕ}

/-- Minimum coordinate value `⨅ i : Fin n, x i` on `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def minCoord (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ i : Fin n, x i

/-- Definitional unfolding of `minCoord`. -/
theorem minCoord_def (x : EuclideanSpace ℝ (Fin n)) : minCoord x = ⨅ i : Fin n, x i := by rfl

/-- Each coordinate is bounded below by `minCoord x`. -/
theorem minCoord_le (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : minCoord x ≤ x i :=
  ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i

/-- In positive dimension `0 < n`, `minCoord x` bounds `c` above whenever every coordinate
satisfies `c ≤ x i`. -/
theorem le_minCoord (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : ∀ i : Fin n, c ≤ x i) : c ≤ minCoord x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact le_ciInf hc

/-- Measurability of `ω ↦ minCoord (r ω)` when `r` is measurable. -/
theorem measurable_minCoord {Ω : Type*} [MeasurableSpace Ω]
    {r : Ω → EuclideanSpace ℝ (Fin n)} (hr : Measurable r) :
    Measurable (fun ω ↦ minCoord (r ω)) :=
  Measurable.iInf fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hr

/-- First convergence constant `C₁` in Theorem 4.6 (Appendix E line 1590):
`C₁ = (f θ₀ - fMin) * √B`. -/
@[nolint defsWithUnderscore]
noncomputable def stochConvConstC1 (fθ₀ fMin B : ℝ) : ℝ :=
  (fθ₀ - fMin) * Real.sqrt B

/-- Definitional unfolding of `stochConvConstC1`. -/
theorem stochConvConstC1_def (fθ₀ fMin B : ℝ) :
    stochConvConstC1 fθ₀ fMin B = (fθ₀ - fMin) * Real.sqrt B := by rfl

/-- Nonnegativity of `stochConvConstC1` when `fMin ≤ fθ₀`. -/
theorem stochConvConstC1_nonneg {fθ₀ fMin : ℝ} (hf : fMin ≤ fθ₀) (B : ℝ) :
    0 ≤ stochConvConstC1 fθ₀ fMin B :=
  mul_nonneg (sub_nonneg.mpr hf) (Real.sqrt_nonneg _)

/-- Second convergence constant `C₂` in Theorem 4.6 (Appendix E lines 1591–1592).
-/
@[nolint defsWithUnderscore]
noncomputable def stochConvConstC2 (η μ L Ginf a B fθ₀c : ℝ) : ℝ :=
  (η * Ginf ^ 2 / Real.sqrt a + 4 * B / Real.sqrt a + 2 * μ * B + μ / (2 * (1 - μ) ^ 2)) *
      Real.sqrt B * Real.sqrt fθ₀c +
    η * L * Real.sqrt B * fθ₀c / (1 - μ) ^ 2

/-- Definitional unfolding of `stochConvConstC2`. -/
theorem stochConvConstC2_def (η μ L Ginf a B fθ₀c : ℝ) :
    stochConvConstC2 η μ L Ginf a B fθ₀c =
      (η * Ginf ^ 2 / Real.sqrt a + 4 * B / Real.sqrt a + 2 * μ * B +
          μ / (2 * (1 - μ) ^ 2)) * Real.sqrt B * Real.sqrt fθ₀c +
        η * L * Real.sqrt B * fθ₀c / (1 - μ) ^ 2 := by rfl

/-- Nonnegativity of `stochConvConstC2` under nonnegative problem parameters. -/
theorem stochConvConstC2_nonneg {η μ L Ginf B fθ₀c : ℝ} (hη : 0 ≤ η) (hμ0 : 0 ≤ μ)
    (hL : 0 ≤ L) (a : ℝ) (hB : 0 ≤ B) (hf : 0 ≤ fθ₀c) :
    0 ≤ stochConvConstC2 η μ L Ginf a B fθ₀c := by
  rw [stochConvConstC2_def]
  have h1 : 0 ≤ η * Ginf ^ 2 / Real.sqrt a := by positivity
  have h2 : 0 ≤ 4 * B / Real.sqrt a := by positivity
  have h3 : 0 ≤ 2 * μ * B := by positivity
  have h4 : 0 ≤ μ / (2 * (1 - μ) ^ 2) := by positivity
  have h5 : 0 ≤ η * L * Real.sqrt B * fθ₀c / (1 - μ) ^ 2 := by positivity
  positivity

/-- Third convergence constant `C₃` in Theorem 4.6 (Appendix E line 1593). -/
@[nolint defsWithUnderscore]
noncomputable def stochConvConstC3 (μ η a B fθ₀c : ℝ) : ℝ :=
  (2 * Real.sqrt (B / a) + μ / (1 - μ)) * Real.sqrt (2 * η * B) * Real.sqrt fθ₀c

/-- Definitional unfolding of `stochConvConstC3`. -/
theorem stochConvConstC3_def (μ η a B fθ₀c : ℝ) :
    stochConvConstC3 μ η a B fθ₀c =
      (2 * Real.sqrt (B / a) + μ / (1 - μ)) * Real.sqrt (2 * η * B) * Real.sqrt fθ₀c := by rfl

/-- Nonnegativity of `stochConvConstC3` for `0 ≤ μ < 1`. -/
theorem stochConvConstC3_nonneg {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (η a B fθ₀c : ℝ) :
    0 ≤ stochConvConstC3 μ η a B fθ₀c := by
  rw [stochConvConstC3_def]
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  positivity

end ConstantsAndSmoothness

/-! ### Auxiliary stochastic integrability, freezing, and Theorem 4.6 -/

section Theorem46

/-- Lower bound `a ≤ f x + c` transferred from `a ≤ fStoch (ξ t ω) x + c` via unbiasedness. -/
theorem stochObj_add_const_ge {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c a : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) (ha_stoch : ∀ ω, a ≤ fStoch (ξ t ω) x + c) :
    a ≤ f x + c := by
  have hunb := hasp.integral_fStoch t x
  have hf_int_x := hasp.integrable_fStoch t x
  calc a = ∫ _ω, a ∂P := by simp
    _ ≤ ∫ ω, (fStoch (ξ t ω) x + c) ∂P :=
        integral_mono (integrable_const a) (hf_int_x.add (integrable_const c)) ha_stoch
    _ = f x + c := by
        rw [integral_add hf_int_x (integrable_const c), hunb, integral_const, probReal_univ,
          one_smul]

/-- Upper bound `f x + c ≤ B` transferred from `fStoch (ξ t ω) x + c ≤ B` via unbiasedness. -/
theorem stochObj_add_const_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf c B : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hB_stoch : ∀ ω, fStoch (ξ t ω) x + c ≤ B) :
    f x + c ≤ B := by
  have hunb := hasp.integral_fStoch t x
  have hf_int_x := hasp.integrable_fStoch t x
  calc f x + c
      = ∫ ω, (fStoch (ξ t ω) x + c) ∂P := by
        rw [integral_add hf_int_x (integrable_const c), hunb, integral_const, probReal_univ,
          one_smul]
    _ ≤ ∫ _ω, B ∂P :=
        integral_mono (hf_int_x.add (integrable_const c)) (integrable_const B) hB_stoch
    _ = B := by simp

/-- Tonelli integrability and expectation bound for a nonnegative product observable
`ω ↦ Φ (θt ω, ξ t ω)` when `θt` is `sampleSigma ξ t`-measurable and `ξ` has independent slices.
-/
theorem integral_prod_bound_of_indep {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {n t : ℕ} {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    {θt : Ω → EuclideanSpace ℝ (Fin n)} (hθt : Measurable[sampleSigma ξ t] θt)
    {Φ : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_nn : ∀ p, 0 ≤ Φ p) (hΦ_int : ∀ x, Integrable (fun ω ↦ Φ (x, ξ t ω)) P)
    {C : ℝ} (hC : 0 ≤ C) (hΦ_le : ∀ x, ∫ ω, Φ (x, ξ t ω) ∂P ≤ C) :
    Integrable (fun ω ↦ Φ (θt ω, ξ t ω)) P ∧ ∫ ω, Φ (θt ω, ξ t ω) ∂P ≤ C := by
  have hθ_amb : Measurable θt := hθt.mono (sampleSigma_le hξ t) le_rfl
  have hm_comp : Measurable (fun ω ↦ Φ (θt ω, ξ t ω)) :=
    hΦ_meas.comp (hθ_amb.prodMk (hξ t))
  have hind := indep_sampleSigma_of_le hindep hξ le_rfl (k := t) (t := t)
  have hmap_prod : P.map (fun ω ↦ (θt ω, ξ t ω)) = (P.map θt).prod (P.map (ξ t)) := by
    have hmap := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
      (sampleSigma_le hξ t) hθt (hξ t) hind MeasurableSet.univ
    simpa only [Measure.restrict_univ] using hmap
  have hlawθ : IsProbabilityMeasure (P.map θt) :=
    ⟨by rw [Measure.map_apply hθ_amb MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlawξ : IsProbabilityMeasure (P.map (ξ t)) :=
    ⟨by rw [Measure.map_apply (hξ t) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hlin : ∫⁻ ω, ENNReal.ofReal (Φ (θt ω, ξ t ω)) ∂P ≤ ENNReal.ofReal C := by
    have h1 : ∫⁻ ω, ENNReal.ofReal (Φ (θt ω, ξ t ω)) ∂P =
        ∫⁻ p, ENNReal.ofReal (Φ p) ∂(P.map (fun ω ↦ (θt ω, ξ t ω))) :=
      (lintegral_map (ENNReal.measurable_ofReal.comp hΦ_meas) (hθ_amb.prodMk (hξ t))).symm
    rw [h1, hmap_prod, lintegral_prod (fun p ↦ ENNReal.ofReal (Φ p))
      (ENNReal.measurable_ofReal.comp hΦ_meas).aemeasurable]
    have hslice : ∀ x, ∫⁻ z, ENNReal.ofReal (Φ (x, z)) ∂(P.map (ξ t)) ≤ ENNReal.ofReal C := by
      intro x
      have hslice_m : Measurable (fun z : Ξ ↦ ENNReal.ofReal (Φ (x, z))) :=
        ENNReal.measurable_ofReal.comp (hΦ_meas.comp (measurable_const.prodMk measurable_id))
      rw [lintegral_map hslice_m (hξ t)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hΦ_int x)
        (Eventually.of_forall fun ω ↦ hΦ_nn (x, ξ t ω))]
      exact ENNReal.ofReal_le_ofReal (hΦ_le x)
    calc ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Φ (x, z)) ∂(P.map (ξ t)) ∂(P.map θt)
        ≤ ∫⁻ _x, ENNReal.ofReal C ∂(P.map θt) := lintegral_mono hslice
      _ = ENNReal.ofReal C := by simp
  have hfin : HasFiniteIntegral (fun ω ↦ Φ (θt ω, ξ t ω)) P := by
    rw [hasFiniteIntegral_iff_norm]
    have hnorm_eq : (fun ω ↦ ENNReal.ofReal ‖Φ (θt ω, ξ t ω)‖) =
        fun ω ↦ ENNReal.ofReal (Φ (θt ω, ξ t ω)) := by
      ext ω
      rw [Real.norm_of_nonneg (hΦ_nn _)]
    rw [hnorm_eq]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  have hint : Integrable (fun ω ↦ Φ (θt ω, ξ t ω)) P := ⟨hm_comp.aestronglyMeasurable, hfin⟩
  have hint_le : ∫ ω, Φ (θt ω, ξ t ω) ∂P ≤ C := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω ↦ hΦ_nn (θt ω, ξ t ω))
    have hof_le : ENNReal.ofReal (∫ ω, Φ (θt ω, ξ t ω) ∂P) ≤ ENNReal.ofReal C := by
      rw [hof]
      exact hlin
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hof_le
  exact ⟨hint, hint_le⟩

/-- Integrability on a probability space from measurability and uniform norm bound. -/
theorem integrable_of_measurable_norm_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E] {g : Ω → E}
    (hg : Measurable g) {C : ℝ} (hC : ∀ ω, ‖g ω‖ ≤ C) : Integrable g P :=
  (MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)).integrable le_rfl

/-- Effective diagonal step-size weight `η_{t-1} r_{t,i}` used in Appendix E. -/
@[nolint defsWithUnderscore]
noncomputable def stochStepScale {Ω Ξ : Type*} {n : ℕ}
    (fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
  if t = 0 then η
  else (η / Real.sqrt (fStoch (ξ (t - 1) ω)
      (stochAegdmTraj fStoch η μ c θ₀ ξ (t - 1) ω).theta + c)) *
    (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).energy i

@[simp]
theorem stochStepScale_zero {Ω Ξ : Type*} {n : ℕ}
    (fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (ω : Ω) (i : Fin n) :
    stochStepScale fStoch η μ c θ₀ ξ 0 ω i = η := by rfl

@[simp]
theorem stochStepScale_succ {Ω Ξ : Type*} {n : ℕ}
    (fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) (i : Fin n) :
    stochStepScale fStoch η μ c θ₀ ξ (k + 1) ω i =
      (η / Real.sqrt (fStoch (ξ k ω)
          (stochAegdmTraj fStoch η μ c θ₀ ξ k ω).theta + c)) *
        (stochAegdmTraj fStoch η μ c θ₀ ξ (k + 1) ω).energy i := by rfl

/-- Adapted measurability of `stochStepScale` with respect to `sampleSigma ξ t`. -/
theorem measurable_stochStepScale {Ω Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ}
    {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_unc : Measurable (Function.uncurry fStoch))
    (hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (fStoch z) θ))
    (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) (i : Fin n) :
    Measurable[sampleSigma ξ t] (fun ω ↦ stochStepScale fStoch η μ c θ₀ ξ t ω i) := by
  cases t with
  | zero =>
    change Measurable[sampleSigma ξ 0] (fun _ ↦ η)
    exact measurable_const
  | succ k =>
    have hfun : (fun ω ↦ stochStepScale fStoch η μ c θ₀ ξ (k + 1) ω i) =
        fun ω ↦ (η / Real.sqrt (fStoch (ξ k ω)
            (stochAegdmTraj fStoch η μ c θ₀ ξ k ω).theta + c)) *
          (stochAegdmTraj fStoch η μ c θ₀ ξ (k + 1) ω).energy i := by
      ext ω
      simp [stochStepScale]
    rw [hfun]
    have hξk : Measurable[sampleSigma ξ (k + 1)] (ξ k) := measurable_sample_sampleSigma ξ k
    have hθk : Measurable[sampleSigma ξ (k + 1)]
        (fun ω ↦ (stochAegdmTraj fStoch η μ c θ₀ ξ k ω).theta) :=
      (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ k).mono
        (sampleSigma_mono ξ (Nat.le_succ k)) le_rfl
    have hvalk : Measurable[sampleSigma ξ (k + 1)]
        (fun ω ↦ fStoch (ξ k ω) (stochAegdmTraj fStoch η μ c θ₀ ξ k ω).theta) := by
      have hcomp : (fun ω ↦ fStoch (ξ k ω) (stochAegdmTraj fStoch η μ c θ₀ ξ k ω).theta) =
          Function.uncurry fStoch ∘
            (fun ω ↦ (ξ k ω, (stochAegdmTraj fStoch η μ c θ₀ ξ k ω).theta)) := rfl
      rw [hcomp]
      exact hf_unc.comp (hξk.prodMk hθk)
    have hrk1 : Measurable[sampleSigma ξ (k + 1)]
        (fun ω ↦ (stochAegdmTraj fStoch η μ c θ₀ ξ (k + 1) ω).energy i) := by
      have hr := measurable_stochAegdmTraj_energy hf_unc hg_unc η μ c θ₀ ξ (k + 1)
      have hmax : max (k + 1) 1 = k + 1 := by omega
      rw [hmax] at hr
      exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hr
    exact (measurable_const.div ((hvalk.add_const c).sqrt)).mul hrk1

/-- Conditional-freezing expectation identity for `stochStepScale` inner products. -/
theorem integral_stochStepScale_inner_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {L σg σf η μ c : ℝ} (hasp : IsStochasticSmoothObj f fStoch P ξ L σg σf)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hint : Integrable (fun ω ↦ ∑ i : Fin n,
      stochStepScale fStoch η μ c θ₀ ξ t ω i *
        gradient f (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta i *
        gradient (fStoch (ξ t ω)) (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta i) P) :
    ∫ ω, ∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i *
        gradient f (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta i *
        gradient (fStoch (ξ t ω)) (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta i ∂P =
      ∫ ω, ∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i *
        (gradient f (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta i) ^ 2 ∂P := by
  have hL := hasp.hasLipschitzGrad
  have hξm := hasp.measurable_sample
  have hindep := hasp.iIndepFun
  have hf_unc := hasp.measurable_uncurry_fStoch
  have hg_unc := hasp.measurable_uncurry_gradient
  have hg_int_pt := hasp.integrable_gradient
  have hg_unb := hasp.integral_gradient
  let w : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    WithLp.toLp 2 fun i ↦ stochStepScale fStoch η μ c θ₀ ξ t ω i *
      gradient f (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta i
  let θt : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta
  have hθt_m : Measurable[sampleSigma ξ t] θt :=
    measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t
  have hw_m : Measurable[sampleSigma ξ t] w := by
    refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
      (@Measurable.of_eval Ω (Fin n) (fun _ ↦ ℝ) (sampleSigma ξ t) _ _ fun i ↦ ?_)
    have hsi := measurable_stochStepScale hf_unc hg_unc η μ c θ₀ ξ t i
    have hgi : Measurable[sampleSigma ξ t] (fun ω ↦ gradient f (θt ω) i) :=
      @Measurable.comp _ _ _ (sampleSigma ξ t) _ _ _ _
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          hL.continuous_grad.measurable) hθt_m
    exact hsi.mul hgi
  have hX_m : Measurable[sampleSigma ξ t] (fun ω ↦ (w ω, θt ω)) := hw_m.prodMk hθt_m
  let Φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × Ξ → ℝ :=
    fun p ↦ ∑ i : Fin n, p.1.1 i * gradient (fStoch p.2) p.1.2 i
  have hΦ_m : Measurable Φ := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have h1 : Measurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × Ξ ↦
        p.1.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
        (measurable_fst.comp measurable_fst)
    have h2 : Measurable (fun p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × Ξ ↦
        gradient (fStoch p.2) p.1.2 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
        (hg_unc.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact h1.mul h2
  have hind := indep_sampleSigma_of_le hindep hξm (le_rfl : t ≤ t)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (sampleSigma_le hξm t) hX_m (hξm t) hind hΦ_m.stronglyMeasurable
    (by simpa [Φ, w, θt, mul_assoc] using hint)
  have hce' : P[fun ω ↦ Φ ((w ω, θt ω), ξ t ω) | sampleSigma ξ t] =ᵐ[P]
      fun ω ↦ ∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θt ω) i) ^ 2 := by
    refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
    have hint_map : Integrable (fun z : Ξ ↦ gradient (fStoch z) (θt ω)) (P.map (ξ t)) := by
      rw [integrable_map_measure (hg_unc.of_uncurry_right (y := θt ω)).aestronglyMeasurable
        (hξm t).aemeasurable]
      exact hg_int_pt t (θt ω)
    have hint_comp : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun z : Ξ ↦ w ω i * gradient (fStoch z) (θt ω) i) (P.map (ξ t)) := by
      intro i _
      have hcoord : Integrable (fun z : Ξ ↦ gradient (fStoch z) (θt ω) i) (P.map (ξ t)) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp hint_map
      exact hcoord.const_mul (w ω i)
    change ∫ z : Ξ, ∑ i : Fin n, w ω i * gradient (fStoch z) (θt ω) i ∂(P.map (ξ t)) = _
    rw [integral_finsetSum _ hint_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
    have hproj :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integral_comp_comm hint_map
    have heq_mean : ∫ z : Ξ, gradient (fStoch z) (θt ω) i ∂(P.map (ξ t)) = gradient f (θt ω) i := by
      have h1 : (∫ z : Ξ, gradient (fStoch z) (θt ω) i ∂(P.map (ξ t))) =
          (∫ z : Ξ, gradient (fStoch z) (θt ω) ∂(P.map (ξ t))) i := hproj
      rw [h1, integral_map (hξm t).aemeasurable
        (hg_unc.of_uncurry_right (y := θt ω)).aestronglyMeasurable, hg_unb t (θt ω)]
    rw [heq_mean]
    simp only [w]
    ring
  calc ∫ ω, ∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i *
        gradient f (θt ω) i * gradient (fStoch (ξ t ω)) (θt ω) i ∂P
      = ∫ ω, Φ ((w ω, θt ω), ξ t ω) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        simp [Φ, w, θt, mul_assoc]
    _ = ∫ ω, P[fun ω ↦ Φ ((w ω, θt ω), ξ t ω) | sampleSigma ξ t] ω ∂P :=
        (integral_condExp (sampleSigma_le hξm t)).symm
    _ = ∫ ω, ∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i * (gradient f (θt ω) i) ^ 2 ∂P :=
        integral_congr_ae hce'

/-- Pathwise one-step smoothness bound in Appendix E along a
single trajectory realization `ω` under trajectory-level bounds at `s ≤ t`. -/
theorem stochAegdm_pathwise_step_bound {Ω Ξ : Type*} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : ℕ → Ω → Ξ} {η μ c L a Ginf : ℝ} (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    (hη : 0 < η) (hμ0 : 0 ≤ μ) (ha : 0 < a) (θ₀ : EuclideanSpace ℝ (Fin n)) (ω : Ω) (t : ℕ)
    (hGinf_mean : ‖gradient f (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta‖ ≤ Ginf)
    (ha_stoch : ∀ s ≤ t,
      a ≤ fStoch (ξ s ω) (stochAegdmTraj fStoch η μ c θ₀ ξ s ω).theta + c)
    (hg_bdd : ‖gradient (fStoch (ξ t ω))
      (stochAegdmTraj fStoch η μ c θ₀ ξ t ω).theta‖ ≤ Ginf) :
    let traj := stochAegdmTraj fStoch η μ c θ₀ ξ
    let r t i := (traj t ω).energy i
    let m t i := (traj t ω).momentum i
    let θ t := (traj t ω).theta
    let g t := gradient (fStoch (ξ t ω)) (θ t)
    ∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i * gradient f (θ t) i * g t i ≤
      (f (θ t) - f (θ (t + 1))) +
        (η * Ginf ^ 2 / Real.sqrt a) * ∑ i : Fin n, (r t i - r (t + 1) i) +
        (2 * η / Real.sqrt a + μ * η) * ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2 +
        (μ * η) * ∑ i : Fin n, r (t + 1) i * (m t i) ^ 2 +
        (2 * η / Real.sqrt a) *
          |∑ i : Fin n, (gradient f (θ t) i - g t i) * (r (t + 1) i * g t i)| +
        (2 * μ * η) * |∑ i : Fin n, (g t i - gradient f (θ t) i) * (r (t + 1) i * m t i)| +
        (L / 2) * ‖θ (t + 1) - θ t‖ ^ 2 := by
  intro traj r m θ g
  have h0_pos : 0 < fStoch (ξ 0 ω) θ₀ + c := by
    simpa [traj, stochAegdmTraj_zero, AEGDMState.init_theta] using
      ha.trans_le (ha_stoch 0 (Nat.zero_le t))
  have hr_pos : ∀ s i, 0 < r s i := stochAegdmTraj_energy_pos fStoch hη.le μ c ξ h0_pos
  have hr_anti : ∀ s i, r (s + 1) i ≤ r s i :=
    stochAegdmTraj_energy_succ_le fStoch hη.le μ c ξ h0_pos
  have hdesc := hL.apply_le_add_inner_add_div_norm_sq (θ t) (θ (t + 1))
  have ht_pos : ∀ s ≤ t, 0 < Real.sqrt (fStoch (ξ s ω) (θ s) + c) := fun s hs ↦
    Real.sqrt_pos.mpr (ha.trans_le (ha_stoch s hs))
  let ηPrev : ℝ := if t = 0 then η / Real.sqrt (fStoch (ξ 0 ω) θ₀ + c)
    else η / Real.sqrt (fStoch (ξ (t - 1) ω) (θ (t - 1)) + c)
  let ηCurr : ℝ := η / Real.sqrt (fStoch (ξ t ω) (θ t) + c)
  have hηPrev_nn : 0 ≤ ηPrev := by dsimp [ηPrev]; split_ifs <;> positivity
  have hηPrev_le : ηPrev ≤ η / Real.sqrt a := by
    dsimp [ηPrev]
    split_ifs
    · have ha0 : a ≤ fStoch (ξ 0 ω) θ₀ + c := by
        simpa [traj, stochAegdmTraj_zero, AEGDMState.init_theta] using ha_stoch 0 (Nat.zero_le t)
      exact div_le_div_of_nonneg_left hη.le (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt ha0)
    · exact div_le_div_of_nonneg_left hη.le (Real.sqrt_pos.mpr ha)
        (Real.sqrt_le_sqrt (ha_stoch (t - 1) (Nat.sub_le t 1)))
  have hηCurr_le : ηCurr ≤ η / Real.sqrt a :=
    div_le_div_of_nonneg_left hη.le (Real.sqrt_pos.mpr ha)
      (Real.sqrt_le_sqrt (ha_stoch t le_rfl))
  have hηDiff_le : |ηPrev - ηCurr| ≤ 2 * η / Real.sqrt a := by
    have hηCurr_nn : 0 ≤ ηCurr := by positivity
    have h1 : 2 * η / Real.sqrt a = η / Real.sqrt a + η / Real.sqrt a := by ring
    rw [abs_le, h1]
    constructor <;> linarith
  have hstep_eq : ∀ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i = ηPrev * r t i := by
    intro i
    cases t with
    | zero =>
      have hr0_eq : r 0 i = Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) := by
        simp [r, traj, stochAegdmTraj_zero, AEGDMState.init_energy]
      have hne : Real.sqrt (fStoch (ξ 0 ω) θ₀ + c) ≠ 0 := by
        simpa [θ, traj, stochAegdmTraj_zero, AEGDMState.init_theta] using (ht_pos 0 le_rfl).ne'
      simp only [stochStepScale, ↓reduceIte, ηPrev, hr0_eq]
      field_simp [hne]
    | succ k =>
      rfl
  have hgrad_diff_i : ∀ i : Fin n, θ (t + 1) i - θ t i =
      -(ηCurr * r (t + 1) i * g t i) - 2 * μ * η * r (t + 1) i * m t i := by
    intro i
    have hθ_eq : θ (t + 1) i - θ t i =
        -(2 * η * r (t + 1) i * (μ * m t i +
          transformedGrad (fStoch (ξ t ω)) c (θ t) i)) := by
      simp only [θ, r, m, traj, stochAegdmTraj_succ, aegdmStep_theta, aegdmStep_momentum]
      ring
    have hv_eq : 2 * Real.sqrt (fStoch (ξ t ω) (θ t) + c) *
        transformedGrad (fStoch (ξ t ω)) c (θ t) i = g t i := by
      rw [transformedGrad_apply]
      have hne : Real.sqrt (fStoch (ξ t ω) (θ t) + c) ≠ 0 := (ht_pos t le_rfl).ne'
      dsimp only [g]
      field_simp [hne]
    rw [hθ_eq]
    have hne : Real.sqrt (fStoch (ξ t ω) (θ t) + c) ≠ 0 := (ht_pos t le_rfl).ne'
    calc -(2 * η * r (t + 1) i * (μ * m t i + transformedGrad (fStoch (ξ t ω)) c (θ t) i))
        = -(2 * η * r (t + 1) i * transformedGrad (fStoch (ξ t ω)) c (θ t) i) -
            2 * μ * η * r (t + 1) i * m t i := by ring
      _ = -(ηCurr * r (t + 1) i * g t i) - 2 * μ * η * r (t + 1) i * m t i := by
          rw [← hv_eq]
          dsimp [ηCurr]
          field_simp [hne]
  have hinner_eq : inner ℝ (gradient f (θ t)) (θ (t + 1) - θ t) =
      -(∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i * gradient f (θ t) i * g t i) +
        (∑ i : Fin n, ηPrev * (r t i - r (t + 1) i) * gradient f (θ t) i * g t i) +
        (∑ i : Fin n, (ηPrev - ηCurr) * r (t + 1) i * gradient f (θ t) i * g t i) -
        ∑ i : Fin n, 2 * μ * η * r (t + 1) i * gradient f (θ t) i * m t i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
    have hsum : ∑ i : Fin n, (θ (t + 1) i - θ t i) * gradient f (θ t) i =
        ∑ i : Fin n, (-(ηPrev * r t i * gradient f (θ t) i * g t i) +
          ηPrev * (r t i - r (t + 1) i) * gradient f (θ t) i * g t i +
          (ηPrev - ηCurr) * r (t + 1) i * gradient f (θ t) i * g t i -
          2 * μ * η * r (t + 1) i * gradient f (θ t) i * m t i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hgrad_diff_i i]
      ring
    rw [hsum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsc : ∑ i : Fin n, -(ηPrev * r t i * gradient f (θ t) i * g t i) =
        -(∑ i : Fin n, stochStepScale fStoch η μ c θ₀ ξ t ω i * gradient f (θ t) i * g t i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hstep_eq i]
    rw [hsc]
  have hb1 : ∑ i : Fin n, ηPrev * (r t i - r (t + 1) i) * gradient f (θ t) i * g t i ≤
      (η * Ginf ^ 2 / Real.sqrt a) * ∑ i : Fin n, (r t i - r (t + 1) i) := by
    have hterm : ∀ i : Fin n, ηPrev * (r t i - r (t + 1) i) * gradient f (θ t) i * g t i ≤
        (η * Ginf ^ 2 / Real.sqrt a) * (r t i - r (t + 1) i) := by
      intro i
      have hrdiff : 0 ≤ r t i - r (t + 1) i := sub_nonneg.mpr (hr_anti t i)
      have hg1 : |gradient f (θ t) i| ≤ Ginf :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient f (θ t)) i :
          |gradient f (θ t) i| ≤ ‖gradient f (θ t)‖).trans hGinf_mean
      have hg2 : |g t i| ≤ Ginf :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g t) i :
          |g t i| ≤ ‖g t‖).trans hg_bdd
      have hGnn : 0 ≤ Ginf := (abs_nonneg _).trans hg1
      have hprod : gradient f (θ t) i * g t i ≤ Ginf ^ 2 := by
        calc gradient f (θ t) i * g t i
            ≤ |gradient f (θ t) i * g t i| := le_abs_self _
          _ = |gradient f (θ t) i| * |g t i| := abs_mul _ _
          _ ≤ Ginf * Ginf := mul_le_mul hg1 hg2 (abs_nonneg _) hGnn
          _ = Ginf ^ 2 := by ring
      calc ηPrev * (r t i - r (t + 1) i) * gradient f (θ t) i * g t i
          = (ηPrev * (r t i - r (t + 1) i)) * (gradient f (θ t) i * g t i) := by ring
        _ ≤ (ηPrev * (r t i - r (t + 1) i)) * Ginf ^ 2 :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg hηPrev_nn hrdiff)
        _ ≤ ((η / Real.sqrt a) * (r t i - r (t + 1) i)) * Ginf ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hηPrev_le hrdiff) (sq_nonneg _)
        _ = (η * Ginf ^ 2 / Real.sqrt a) * (r t i - r (t + 1) i) := by ring
    calc ∑ i : Fin n, ηPrev * (r t i - r (t + 1) i) * gradient f (θ t) i * g t i
        ≤ ∑ i : Fin n, (η * Ginf ^ 2 / Real.sqrt a) * (r t i - r (t + 1) i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (η * Ginf ^ 2 / Real.sqrt a) * ∑ i : Fin n, (r t i - r (t + 1) i) := by
          rw [Finset.mul_sum]
  have hb2 : ∑ i : Fin n, (ηPrev - ηCurr) * r (t + 1) i * gradient f (θ t) i * g t i ≤
      (2 * η / Real.sqrt a) * ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2 +
        (2 * η / Real.sqrt a) *
          |∑ i : Fin n, (gradient f (θ t) i - g t i) * (r (t + 1) i * g t i)| := by
    have hsplit : ∑ i : Fin n, (ηPrev - ηCurr) * r (t + 1) i * gradient f (θ t) i * g t i =
        (ηPrev - ηCurr) * (∑ i : Fin n, r (t + 1) i * (g t i) ^ 2) +
          (ηPrev - ηCurr) *
            (∑ i : Fin n, (gradient f (θ t) i - g t i) * (r (t + 1) i * g t i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hgsq_nn : 0 ≤ ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr_pos (t + 1) i).le (sq_nonneg _)
    have hp1 : (ηPrev - ηCurr) * (∑ i : Fin n, r (t + 1) i * (g t i) ^ 2) ≤
        (2 * η / Real.sqrt a) * ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hηDiff_le) hgsq_nn
    have hp2 : (ηPrev - ηCurr) *
          (∑ i : Fin n, (gradient f (θ t) i - g t i) * (r (t + 1) i * g t i)) ≤
        (2 * η / Real.sqrt a) *
          |∑ i : Fin n, (gradient f (θ t) i - g t i) * (r (t + 1) i * g t i)| := by
      calc (ηPrev - ηCurr) *
            (∑ i : Fin n, (gradient f (θ t) i - g t i) * (r (t + 1) i * g t i))
          ≤ |(ηPrev - ηCurr) *
              (∑ i : Fin n, (gradient f (θ t) i - g t i) * (r (t + 1) i * g t i))| := le_abs_self _
        _ = |ηPrev - ηCurr| *
              |∑ i : Fin n, (gradient f (θ t) i - g t i) * (r (t + 1) i * g t i)| := abs_mul _ _
        _ ≤ (2 * η / Real.sqrt a) *
              |∑ i : Fin n, (gradient f (θ t) i - g t i) * (r (t + 1) i * g t i)| :=
            mul_le_mul_of_nonneg_right hηDiff_le (abs_nonneg _)
    rw [hsplit]
    exact add_le_add hp1 hp2
  have hb3 : -(∑ i : Fin n, 2 * μ * η * r (t + 1) i * gradient f (θ t) i * m t i) ≤
      (μ * η) * ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2 +
        (μ * η) * ∑ i : Fin n, r (t + 1) i * (m t i) ^ 2 +
        (2 * μ * η) * |∑ i : Fin n, (g t i - gradient f (θ t) i) * (r (t + 1) i * m t i)| := by
    have hsplit : -(∑ i : Fin n, 2 * μ * η * r (t + 1) i * gradient f (θ t) i * m t i) =
        ∑ i : Fin n, (-(2 * μ * η * r (t + 1) i * g t i * m t i)) +
          (2 * μ * η) * ∑ i : Fin n, (g t i - gradient f (θ t) i) * (r (t + 1) i * m t i) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hp1 : ∑ i : Fin n, (-(2 * μ * η * r (t + 1) i * g t i * m t i)) ≤
        (μ * η) * ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2 +
          (μ * η) * ∑ i : Fin n, r (t + 1) i * (m t i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : 0 ≤ μ * η * r (t + 1) i * (g t i + m t i) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hμ0 hη.le) (hr_pos (t + 1) i).le) (sq_nonneg _)
      linarith
    have hp2 : (2 * μ * η) * ∑ i : Fin n, (g t i - gradient f (θ t) i) * (r (t + 1) i * m t i) ≤
        (2 * μ * η) * |∑ i : Fin n, (g t i - gradient f (θ t) i) * (r (t + 1) i * m t i)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    rw [hsplit]
    exact add_le_add hp1 hp2
  linarith

/-- Pathwise energy-weighted gradient and momentum sum bounds in Appendix E. -/
theorem stochAegdm_pathwise_sums {Ξ : Type*} {n : ℕ}
    (fStoch : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ c B : ℝ}
    (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (ξ : ℕ → Ξ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (h0_pos : 0 < fStoch (ξ 0) θ₀ + c) (T : ℕ)
    (hpos_s : ∀ s < T,
      0 < fStoch (ξ s) (aegdmTraj (fun k θ ↦ fStoch (ξ k) θ) η μ c θ₀ s).theta + c)
    (hB : ∀ s < T, fStoch (ξ s) (aegdmTraj (fun k θ ↦ fStoch (ξ k) θ) η μ c θ₀ s).theta + c ≤ B)
    (hB0 : fStoch (ξ 0) θ₀ + c ≤ B) :
    let traj := aegdmTraj (fun k θ ↦ fStoch (ξ k) θ) η μ c θ₀
    let r t i := (traj t).energy i
    let m t i := (traj t).momentum i
    let g t i := gradient (fStoch (ξ t)) (traj t).theta i
    let F0 := Real.sqrt (fStoch (ξ 0) θ₀ + c)
    (∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2 ≤
        2 * (n : ℝ) * B * F0 / η) ∧
      (∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) i * (m t i) ^ 2 ≤
        (n : ℝ) * F0 / (2 * η * (1 - μ) ^ 2)) ∧
      (∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) i * g t i) ^ 2 ≤
        2 * (n : ℝ) * B * F0 ^ 2 / η) ∧
      (∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) i * m t i) ^ 2 ≤
        (n : ℝ) * F0 ^ 2 / (2 * η * (1 - μ) ^ 2)) := by
  intro traj r m g F0
  have hr_pos : ∀ s i, 0 < r s i := aegdm_energy_pos _ hη.le μ c h0_pos
  have hr_anti : ∀ s i, r (s + 1) i ≤ r s i := aegdm_energy_succ_le _ hη.le μ c h0_pos
  have hr_le0 : ∀ s i, r s i ≤ F0 := fun s i ↦
    aegdm_energy_antitone _ hη.le μ c h0_pos i (Nat.zero_le s)
  have hv_sq : ∀ t < T, ∀ i, (g t i) ^ 2 =
      4 * (fStoch (ξ t) (traj t).theta + c) *
        (transformedGrad (fStoch (ξ t)) c (traj t).theta i) ^ 2 := by
    intro t ht i
    have hpos := hpos_s t ht
    have hsqrt_ne : Real.sqrt (fStoch (ξ t) (traj t).theta + c) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (fStoch (ξ t) (traj t).theta + c) ^ 2 = fStoch (ξ t) (traj t).theta + c :=
      Real.sq_sqrt hpos.le
    rw [transformedGrad_apply]
    dsimp only [g]
    field_simp [hsqrt_ne]
    nlinarith [hsq]
  have h1 : ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2 ≤
      2 * (n : ℝ) * B * F0 / η := by
    have hstep : ∀ t < T, ∀ i, r (t + 1) i * (g t i) ^ 2 ≤
        4 * B * (r (t + 1) i * (transformedGrad (fStoch (ξ t)) c (traj t).theta i) ^ 2) := by
      intro t ht i
      rw [hv_sq t ht i]
      have hrnn : 0 ≤ r (t + 1) i := (hr_pos (t + 1) i).le
      have hvnn : 0 ≤ (transformedGrad (fStoch (ξ t)) c (traj t).theta i) ^ 2 := sq_nonneg _
      nlinarith [hB t ht, mul_nonneg hrnn hvnn]
    have hsum_v : ∑ t ∈ Finset.range T, ∑ i : Fin n,
          r (t + 1) i * (transformedGrad (fStoch (ξ t)) c (traj t).theta i) ^ 2 ≤
        (n : ℝ) * F0 / (2 * η) := by
      rw [Finset.sum_comm]
      have hi : ∀ i : Fin n,
          coordEnergyGradSum (fun k θ ↦ fStoch (ξ k) θ) c traj T i ≤ F0 / (2 * η) :=
        fun i ↦ aegdm_energy_grad_sum_le (fun k θ ↦ fStoch (ξ k) θ) hη μ c θ₀ T i
      calc ∑ i : Fin n, ∑ t ∈ Finset.range T,
            r (t + 1) i * (transformedGrad (fStoch (ξ t)) c (traj t).theta i) ^ 2
          = ∑ i : Fin n, coordEnergyGradSum (fun k θ ↦ fStoch (ξ k) θ) c traj T i := by
              simp_rw [coordEnergyGradSum_def]; rfl
        _ ≤ ∑ _i : Fin n, (F0 / (2 * η)) := Finset.sum_le_sum fun i _ ↦ hi i
        _ = (n : ℝ) * F0 / (2 * η) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    calc ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2
        ≤ ∑ t ∈ Finset.range T, ∑ i : Fin n,
            4 * B * (r (t + 1) i * (transformedGrad (fStoch (ξ t)) c (traj t).theta i) ^ 2) :=
          Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun i _ ↦
            hstep t (Finset.mem_range.mp ht) i
      _ = 4 * B * ∑ t ∈ Finset.range T, ∑ i : Fin n,
            r (t + 1) i * (transformedGrad (fStoch (ξ t)) c (traj t).theta i) ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 4 * B * ((n : ℝ) * F0 / (2 * η)) := by
          have hBnn : 0 ≤ B := (h0_pos.trans_le hB0).le
          exact mul_le_mul_of_nonneg_left hsum_v (by positivity)
      _ = 2 * (n : ℝ) * B * F0 / η := by ring
  have h2 : ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) i * (m t i) ^ 2 ≤
      (n : ℝ) * F0 / (2 * η * (1 - μ) ^ 2) := by
    have hshift : ∀ i : Fin n,
        ∑ t ∈ Finset.range T, r (t + 1) i * (m t i) ^ 2 ≤
          coordEnergyMomentumSum traj T i := by
      intro i
      have hanti : ∑ t ∈ Finset.range T, r (t + 1) i * (m t i) ^ 2 ≤
          ∑ t ∈ Finset.range T, r t i * (m t i) ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hr_anti t i) (sq_nonneg _)
      have hsc : ∑ t ∈ Finset.range T, r t i * (m t i) ^ 2 ≤ coordEnergyMomentumSum traj T i := by
        cases T with
        | zero => simp [coordEnergyMomentumSum_zero]
        | succ K =>
          rw [Finset.sum_range_succ', coordEnergyMomentumSum_succ]
          have hm0 : m 0 i = 0 := by simp [m, traj]
          simp only [hm0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero, coordEnergyMomentumSum_def]
          exact le_add_of_nonneg_right (mul_nonneg (hr_pos (K + 1) i).le (sq_nonneg _))
      exact hanti.trans hsc
    rw [Finset.sum_comm]
    calc ∑ i : Fin n, ∑ t ∈ Finset.range T, r (t + 1) i * (m t i) ^ 2
        ≤ ∑ i : Fin n, coordEnergyMomentumSum traj T i := Finset.sum_le_sum fun i _ ↦ hshift i
      _ ≤ ∑ _i : Fin n, (F0 / (2 * η * (1 - μ) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦
            aegdm_energy_momentum_sum_bound (fun k θ ↦ fStoch (ξ k) θ) hη hμ0 hμ1 c θ₀ T i
      _ = (n : ℝ) * F0 / (2 * η * (1 - μ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have h3 : ∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) i * g t i) ^ 2 ≤
      2 * (n : ℝ) * B * F0 ^ 2 / η := by
    have hstep : ∀ t i, (r (t + 1) i * g t i) ^ 2 ≤ F0 * (r (t + 1) i * (g t i) ^ 2) := by
      intro t i
      have hsq_eq : (r (t + 1) i * g t i) ^ 2 = r (t + 1) i * (r (t + 1) i * (g t i) ^ 2) := by
        ring
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_right (hr_le0 (t + 1) i)
        (mul_nonneg (hr_pos (t + 1) i).le (sq_nonneg _))
    calc ∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) i * g t i) ^ 2
        ≤ ∑ t ∈ Finset.range T, ∑ i : Fin n, F0 * (r (t + 1) i * (g t i) ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ hstep t i
      _ = F0 * ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) i * (g t i) ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ F0 * (2 * (n : ℝ) * B * F0 / η) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = 2 * (n : ℝ) * B * F0 ^ 2 / η := by ring
  have h4 : ∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) i * m t i) ^ 2 ≤
      (n : ℝ) * F0 ^ 2 / (2 * η * (1 - μ) ^ 2) := by
    have hstep : ∀ t i, (r (t + 1) i * m t i) ^ 2 ≤ F0 * (r (t + 1) i * (m t i) ^ 2) := by
      intro t i
      have hsq_eq : (r (t + 1) i * m t i) ^ 2 = r (t + 1) i * (r (t + 1) i * (m t i) ^ 2) := by
        ring
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_right (hr_le0 (t + 1) i)
        (mul_nonneg (hr_pos (t + 1) i).le (sq_nonneg _))
    calc ∑ t ∈ Finset.range T, ∑ i : Fin n, (r (t + 1) i * m t i) ^ 2
        ≤ ∑ t ∈ Finset.range T, ∑ i : Fin n, F0 * (r (t + 1) i * (m t i) ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ hstep t i
      _ = F0 * ∑ t ∈ Finset.range T, ∑ i : Fin n, r (t + 1) i * (m t i) ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ F0 * ((n : ℝ) * F0 / (2 * η * (1 - μ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = (n : ℝ) * F0 ^ 2 / (2 * η * (1 - μ) ^ 2) := by ring
  exact ⟨h1, h2, h3, h4⟩

/-- Cauchy–Schwarz expectation bound on summed inner products over `[0, T)` coordinates. -/
theorem integral_sum_abs_sum_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (T : ℕ) {a b : ℕ → Ω → Fin n → ℝ}
    (ha_m : ∀ t, Measurable (a t)) (hb_m : ∀ t, Measurable (b t))
    (ha_int : ∀ t, Integrable (fun ω ↦ ∑ i : Fin n, (a t ω i) ^ 2) P)
    (hb_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n, (b t ω i) ^ 2) P)
    {CA CB : ℝ} (hCA : 0 ≤ CA)
    (hA_le : ∀ t < T, ∫ ω, ∑ i : Fin n, (a t ω i) ^ 2 ∂P ≤ CA)
    (hB_le : ∫ ω, ∑ t ∈ Finset.range T, ∑ i : Fin n, (b t ω i) ^ 2 ∂P ≤ CB) :
    ∫ ω, ∑ t ∈ Finset.range T, |∑ i : Fin n, a t ω i * b t ω i| ∂P ≤
      Real.sqrt ((T : ℝ) * CA) * Real.sqrt CB := by
  let A : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, ∑ i : Fin n, (a t ω i) ^ 2)
  let Bfn : Ω → ℝ := fun ω ↦ Real.sqrt (∑ t ∈ Finset.range T, ∑ i : Fin n, (b t ω i) ^ 2)
  have hA_meas : Measurable A := by
    refine Measurable.sqrt (Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_)
    exact ((measurable_pi_apply i).comp (ha_m t)).pow_const 2
  have hB_meas : Measurable Bfn := by
    refine Measurable.sqrt (Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_)
    exact ((measurable_pi_apply i).comp (hb_m t)).pow_const 2
  have hAsq_int : Integrable (fun ω ↦ (A ω) ^ 2) P := by
    have h1 : (fun ω ↦ (A ω) ^ 2) = fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n, (a t ω i) ^ 2 := by
      ext ω
      exact Real.sq_sqrt (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [h1]
    exact integrable_finsetSum _ fun t _ ↦ ha_int t
  have hBsq_int : Integrable (fun ω ↦ (Bfn ω) ^ 2) P := by
    have h1 : (fun ω ↦ (Bfn ω) ^ 2) = fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n, (b t ω i) ^ 2 := by
      ext ω
      exact Real.sq_sqrt (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [h1]
    exact hb_int
  have hA_mem : MemLp A 2 P :=
    (memLp_two_iff_integrable_sq hA_meas.aestronglyMeasurable).mpr hAsq_int
  have hB_mem : MemLp Bfn 2 P :=
    (memLp_two_iff_integrable_sq hB_meas.aestronglyMeasurable).mpr hBsq_int
  have hprod_int : Integrable (fun ω ↦ A ω * Bfn ω) P := hA_mem.integrable_mul hB_mem
  have hL_meas : Measurable (fun ω ↦ ∑ t ∈ Finset.range T, |∑ i : Fin n, a t ω i * b t ω i|) := by
    refine Finset.measurable_sum _ fun t _ ↦ continuous_abs.measurable.comp ?_
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp (ha_m t)).mul ((measurable_pi_apply i).comp (hb_m t))
  have hpoint : ∀ ω, ∑ t ∈ Finset.range T, |∑ i : Fin n, a t ω i * b t ω i| ≤ A ω * Bfn ω := by
    intro ω
    have h1 : ∑ t ∈ Finset.range T, |∑ i : Fin n, a t ω i * b t ω i| ≤
        ∑ t ∈ Finset.range T,
          Real.sqrt (∑ i : Fin n, (a t ω i) ^ 2) * Real.sqrt (∑ i : Fin n, (b t ω i) ^ 2) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a t ω) (b t ω)
      have hsq : |∑ i : Fin n, a t ω i * b t ω i| ^ 2 ≤
          (Real.sqrt (∑ i : Fin n, (a t ω i) ^ 2) *
            Real.sqrt (∑ i : Fin n, (b t ω i) ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact hcs
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h2 : (∑ t ∈ Finset.range T,
          Real.sqrt (∑ i : Fin n, (a t ω i) ^ 2) * Real.sqrt (∑ i : Fin n, (b t ω i) ^ 2)) ^ 2 ≤
        (A ω * Bfn ω) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
        (fun t ↦ Real.sqrt (∑ i : Fin n, (a t ω i) ^ 2))
        (fun t ↦ Real.sqrt (∑ i : Fin n, (b t ω i) ^ 2))
      have hsqA : ∑ t ∈ Finset.range T, (Real.sqrt (∑ i : Fin n, (a t ω i) ^ 2)) ^ 2 =
          (A ω) ^ 2 := by
        have hs : ∀ t ∈ Finset.range T, (Real.sqrt (∑ i : Fin n, (a t ω i) ^ 2)) ^ 2 =
            ∑ i : Fin n, (a t ω i) ^ 2 :=
          fun t _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [Finset.sum_congr rfl hs]
        exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      have hsqB : ∑ t ∈ Finset.range T, (Real.sqrt (∑ i : Fin n, (b t ω i) ^ 2)) ^ 2 =
          (Bfn ω) ^ 2 := by
        have hs : ∀ t ∈ Finset.range T, (Real.sqrt (∑ i : Fin n, (b t ω i) ^ 2)) ^ 2 =
            ∑ i : Fin n, (b t ω i) ^ 2 :=
          fun t _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [Finset.sum_congr rfl hs]
        exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      rw [hsqA, hsqB, ← mul_pow] at hcs
      exact hcs
    exact h1.trans (le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hL_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, |∑ i : Fin n, a t ω i * b t ω i|) P :=
    hprod_int.mono' hL_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      exact hpoint ω)
  have hmono : ∫ ω, ∑ t ∈ Finset.range T, |∑ i : Fin n, a t ω i * b t ω i| ∂P ≤
      ∫ ω, A ω * Bfn ω ∂P :=
    integral_mono hL_int hprod_int hpoint
  have hcs_int := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := P) hA_mem hB_mem
  have hA_int_le : ∫ ω, (A ω) ^ 2 ∂P ≤ (T : ℝ) * CA := by
    have h1 : (fun ω ↦ (A ω) ^ 2) = fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n, (a t ω i) ^ 2 := by
      ext ω
      exact Real.sq_sqrt (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [h1, integral_finsetSum _ fun t _ ↦ ha_int t]
    calc ∑ t ∈ Finset.range T, ∫ ω, ∑ i : Fin n, (a t ω i) ^ 2 ∂P
        ≤ ∑ _t ∈ Finset.range T, CA :=
          Finset.sum_le_sum fun t ht ↦ hA_le t (Finset.mem_range.mp ht)
      _ = (T : ℝ) * CA := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hB_int_le : ∫ ω, (Bfn ω) ^ 2 ∂P ≤ CB := by
    have h1 : (fun ω ↦ (Bfn ω) ^ 2) = fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin n, (b t ω i) ^ 2 := by
      ext ω
      exact Real.sq_sqrt (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [h1]
    exact hB_le
  have hcs_prod : (∫ ω, A ω * Bfn ω ∂P) ^ 2 ≤ ((T : ℝ) * CA) * CB :=
    hcs_int.trans (mul_le_mul hA_int_le hB_int_le
      (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
  have hcs_sqrt : ∫ ω, A ω * Bfn ω ∂P ≤ Real.sqrt ((T : ℝ) * CA) * Real.sqrt CB := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hcs_prod
  exact hmono.trans hcs_sqrt


end Theorem46

end Papers.arxiv_2203_12191
