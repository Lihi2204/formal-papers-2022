module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Abdullah Naeem, Miroslav Pajic,
   "Transportation-Inequalities, Lyapunov Stability and Sampling for Dynamical Systems on
   Continuous State Space", arXiv:2205.12448 (v1), https://arxiv.org/abs/2205.12448. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.WeightedPinsker
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Exponential Lyapunov Conditions and Harris Wasserstein Contraction

Formalization of Section 3.1 (Lemma 3, Theorem 2, and the Harris ergodic Markov chain
contraction framework) of Naeem and Pajic (2022), *Transportation-Inequalities, Lyapunov Stability
and Sampling for Dynamical Systems on Continuous State Space* (`arXiv:2205.12448v1`), under
standard Lean axioms:

1. **Bolley–Villani weighted total-variation bound**: `weightedTVDist_le_sqrt_two_mul_log_exp_sq`
   bounds `ProbabilityTheory.weightedTVDist φ μ_π ν` by
   `√(2 * (1 + log ∫ exp(φ(x)²) dμ_π)) * √(klDiv ν μ_π)` for nonnegative `φ` with
   `exp(φ²)` integrable under `μ_π` and finite relative entropy `klDiv ν μ_π ≠ ∞`.
2. **Exponential Lyapunov condition and transport–entropy bounds**: `expLyapunovWeight`,
   `HasExponentialLyapunov`, the induced linear drift `exponentialLyapunov_drift`, $n$-step moment
   propagation `integrable_and_integral_pow_expLyapunov`, the $n$-step transport–entropy bounds
   `pow_hasTransportEntropy_of_exponentialLyapunov` and
   `pow_wassersteinEDist_le_of_exponentialLyapunov`, and the invariant-measure transport–entropy
   theorem `invariant_expLyapunov_integrable_and_hasTransportEntropy`.
3. **Hairer–Mattingly metric and Harris Wasserstein contraction**: the metric space
   `HairerMattinglySpace X V β` with distance `(2 + β V(x) + β V(y)) * 1_{x ≠ y}`, the exact
   identification `wassersteinEDist_hairerMattingly_eq_weightedTVDist` between `1`-Wasserstein
   distance on `HairerMattinglySpace X V β₀` and `ProbabilityTheory.weightedTVDist (1 + β₀ * V)`,
   and `harris_ergodic_wasserstein_contraction` establishing existence and uniqueness of the
   stationary probability measure and geometric convergence in the Hairer–Mattingly `1`-Wasserstein
   distance.

## Main declarations

* `Papers.arxiv_2205_12448.weightedTVDist_le_sqrt_two_mul_log_exp_sq`
* `Papers.arxiv_2205_12448.expLyapunovWeight`,
  `Papers.arxiv_2205_12448.HasExponentialLyapunov`,
  `Papers.arxiv_2205_12448.expLyapunovDriftConst`,
  `Papers.arxiv_2205_12448.exponentialLyapunov_drift`,
  `Papers.arxiv_2205_12448.integrable_and_integral_pow_expLyapunov`,
  `Papers.arxiv_2205_12448.pow_hasTransportEntropy_of_exponentialLyapunov`,
  `Papers.arxiv_2205_12448.pow_wassersteinEDist_sq_le_of_exponentialLyapunov`,
  `Papers.arxiv_2205_12448.pow_wassersteinEDist_le_of_exponentialLyapunov`,
  `Papers.arxiv_2205_12448.invariant_expLyapunov_integrable_and_hasTransportEntropy`,
  `Papers.arxiv_2205_12448.invariant_expLyapunov_wassersteinEDist_le`
* `Papers.arxiv_2205_12448.HairerMattinglySpace`,
  `Papers.arxiv_2205_12448.toHairerMattingly`,
  `Papers.arxiv_2205_12448.toHairerMattinglyMeasure`,
  `Papers.arxiv_2205_12448.wassersteinEDist_hairerMattingly_eq_weightedTVDist`,
  `Papers.arxiv_2205_12448.toReal_wassersteinEDist_hairerMattingly_eq_weightedTVDist`,
  `Papers.arxiv_2205_12448.harris_ergodic_wasserstein_contraction`,
  `Papers.arxiv_2205_12448.exists_hasExponentialLyapunov_gaussianAR1_real`,
  `Papers.arxiv_2205_12448.exists_harris_ergodic_wasserstein_contraction_real`

## Source correspondence

* `l4dc2023-sample.tex` (`arXiv:2205.12448v1`, Section 3.1,
  lines 307–372):
  - Lemma 3:
    `weightedTVDist_le_sqrt_two_mul_log_exp_sq`.
  - Exponential Lyapunov condition: `expLyapunovWeight`,
    `HasExponentialLyapunov`.
  - Theorem 2:
    `exponentialLyapunov_drift`, `integrable_and_integral_pow_expLyapunov`,
    `pow_hasTransportEntropy_of_exponentialLyapunov`,
    `pow_wassersteinEDist_le_of_exponentialLyapunov`,
    `invariant_expLyapunov_integrable_and_hasTransportEntropy`,
    `invariant_expLyapunov_wassersteinEDist_le`.
  - Harris ergodic Markov chains:
    `HairerMattinglySpace`, `wassersteinEDist_hairerMattingly_eq_weightedTVDist`,
    `harris_ergodic_wasserstein_contraction`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_12448

/-! ### 1. Bolley–Villani Weighted Total-Variation Bound -/

section WeightedTVBound

/-- **Bolley–Villani weighted total-variation bound**: for a measurable nonnegative function
`φ : X → ℝ` with `x ↦ Real.exp (φ x ^ 2)` integrable under a probability measure `μ_π` and any
probability measure `ν` with `klDiv ν μ_π ≠ ∞`,
`weightedTVDist φ μ_π ν ≤ √(2 * (1 + log ∫ exp(φ(x)²) dμ_π)) * √((klDiv ν μ_π).toReal)`. -/
theorem weightedTVDist_le_sqrt_two_mul_log_exp_sq {X : Type*} [MeasurableSpace X]
    {φ : X → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {μ_π : Measure X} [IsProbabilityMeasure μ_π]
    (hexp : Integrable (fun x ↦ Real.exp (φ x ^ 2)) μ_π)
    {ν : Measure X} [IsProbabilityMeasure ν] (hkl : InformationTheory.klDiv ν μ_π ≠ ∞) :
    ProbabilityTheory.weightedTVDist φ μ_π ν ≤
      Real.sqrt (2 * (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ_π))) *
        Real.sqrt (InformationTheory.klDiv ν μ_π).toReal := by
  have h1_le : 1 ≤ ∫ x, Real.exp (φ x ^ 2) ∂μ_π := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂μ_π := by simp
      _ ≤ ∫ x, Real.exp (φ x ^ 2) ∂μ_π :=
          integral_mono (integrable_const 1) hexp fun x ↦ one_le_exp (sq_nonneg (φ x))
  have hA0 : 0 ≤ 2 * (1 + Real.log (∫ x, Real.exp (φ x ^ 2) ∂μ_π)) :=
    mul_nonneg zero_le_two (by linarith [Real.log_nonneg h1_le])
  have hsq := Real.sqrt_le_sqrt
    (InformationTheory.weightedTVDist_sq_le_of_integrable_exp_sq hφ hφ0 hexp hkl)
  rw [Real.sqrt_sq (ProbabilityTheory.weightedTVDist_nonneg φ μ_π ν), Real.sqrt_mul hA0] at hsq
  exact hsq

end WeightedTVBound

/-! ### 2. Exponential Lyapunov Condition and Transport–Entropy Bounds -/

section ExponentialLyapunov

/-- Exponential Lyapunov weight `W_{αhat}(x) = exp(αhat * ‖x‖ ^ 2)`. -/
def expLyapunovWeight {X : Type*} [Norm X] (αhat : ℝ) (x : X) : ℝ :=
  Real.exp (αhat * ‖x‖ ^ 2)

/-- Definitional unfolding of `expLyapunovWeight`. -/
theorem expLyapunovWeight_def {X : Type*} [Norm X] (αhat : ℝ) :
    expLyapunovWeight (X := X) αhat = fun x ↦ Real.exp (αhat * ‖x‖ ^ 2) := rfl

/-- Pointwise evaluation of `expLyapunovWeight`. -/
@[simp]
theorem expLyapunovWeight_apply {X : Type*} [Norm X] (αhat : ℝ) (x : X) :
    expLyapunovWeight αhat x = Real.exp (αhat * ‖x‖ ^ 2) := rfl

/-- `expLyapunovWeight αhat` is strictly positive everywhere. -/
theorem expLyapunovWeight_pos {X : Type*} [Norm X] (αhat : ℝ) (x : X) :
    0 < expLyapunovWeight αhat x :=
  Real.exp_pos _

/-- For `0 ≤ αhat`, `1 ≤ expLyapunovWeight αhat x` everywhere. -/
theorem one_le_expLyapunovWeight {X : Type*} [Norm X] {αhat : ℝ} (hα : 0 ≤ αhat) (x : X) :
    1 ≤ expLyapunovWeight αhat x :=
  Real.one_le_exp (mul_nonneg hα (sq_nonneg _))

/-- Measurability of `expLyapunovWeight αhat` on a seminormed group with Borel-measurable open
sets. -/
theorem measurable_expLyapunovWeight {X : Type*} [SeminormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (αhat : ℝ) :
    Measurable (expLyapunovWeight (X := X) αhat) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable

/-- **Exponential Lyapunov condition** for a transition kernel `P` with parameters `(αhat, β, C)`:
`0 < αhat`, `0 < β < αhat`, `0 < C`, and for every `x`, `expLyapunovWeight αhat` is `P x`-integrable
with `∫ y, exp(αhat * ‖y‖²) d(P x)(y) ≤ C * exp(β * ‖x‖²)`. -/
def HasExponentialLyapunov {X : Type*} [Norm X] [MeasurableSpace X]
    (P : Kernel X X) (αhat β C : ℝ) : Prop :=
  0 < αhat ∧ 0 < β ∧ β < αhat ∧ 0 < C ∧
    ∀ x : X, Integrable (expLyapunovWeight αhat) (P x) ∧
      ∫ y, expLyapunovWeight αhat y ∂(P x) ≤ C * Real.exp (β * ‖x‖ ^ 2)

/-- Definitional unfolding of `HasExponentialLyapunov`. -/
theorem hasExponentialLyapunov_def {X : Type*} [Norm X] [MeasurableSpace X]
    (P : Kernel X X) (αhat β C : ℝ) :
    HasExponentialLyapunov P αhat β C =
      (0 < αhat ∧ 0 < β ∧ β < αhat ∧ 0 < C ∧
        ∀ x : X, Integrable (expLyapunovWeight αhat) (P x) ∧
          ∫ y, expLyapunovWeight αhat y ∂(P x) ≤ C * Real.exp (β * ‖x‖ ^ 2)) := rfl

/-- Defining characterization of `HasExponentialLyapunov`. -/
@[simp, grind =]
theorem hasExponentialLyapunov_iff {X : Type*} [Norm X] [MeasurableSpace X]
    {P : Kernel X X} {αhat β C : ℝ} :
    HasExponentialLyapunov P αhat β C ↔
      0 < αhat ∧ 0 < β ∧ β < αhat ∧ 0 < C ∧
        ∀ x : X, Integrable (expLyapunovWeight αhat) (P x) ∧
          ∫ y, expLyapunovWeight αhat y ∂(P x) ≤ C * Real.exp (β * ‖x‖ ^ 2) := Iff.rfl

/-- Strict positivity of `αhat` in `HasExponentialLyapunov P αhat β C`. -/
theorem HasExponentialLyapunov.αhat_pos {X : Type*} [Norm X] [MeasurableSpace X]
    {P : Kernel X X} {αhat β C : ℝ} (hP : HasExponentialLyapunov P αhat β C) : 0 < αhat :=
  hP.1

/-- Strict positivity of `β` in `HasExponentialLyapunov P αhat β C`. -/
theorem HasExponentialLyapunov.β_pos {X : Type*} [Norm X] [MeasurableSpace X]
    {P : Kernel X X} {αhat β C : ℝ} (hP : HasExponentialLyapunov P αhat β C) : 0 < β :=
  hP.2.1

/-- Strict ordering `β < αhat` in `HasExponentialLyapunov P αhat β C`. -/
theorem HasExponentialLyapunov.β_lt_αhat {X : Type*} [Norm X] [MeasurableSpace X]
    {P : Kernel X X} {αhat β C : ℝ} (hP : HasExponentialLyapunov P αhat β C) : β < αhat :=
  hP.2.2.1

/-- Strict positivity of `C` in `HasExponentialLyapunov P αhat β C`. -/
theorem HasExponentialLyapunov.C_pos {X : Type*} [Norm X] [MeasurableSpace X]
    {P : Kernel X X} {αhat β C : ℝ} (hP : HasExponentialLyapunov P αhat β C) : 0 < C :=
  hP.2.2.2.1

/-- One-step `P x`-integrability of `expLyapunovWeight αhat` under `HasExponentialLyapunov`. -/
theorem HasExponentialLyapunov.integrable {X : Type*} [Norm X] [MeasurableSpace X]
    {P : Kernel X X} {αhat β C : ℝ} (hP : HasExponentialLyapunov P αhat β C) (x : X) :
    Integrable (expLyapunovWeight αhat) (P x) :=
  (hP.2.2.2.2 x).1

/-- One-step exponential Lyapunov integral bound under `HasExponentialLyapunov`. -/
theorem HasExponentialLyapunov.integral_le {X : Type*} [Norm X] [MeasurableSpace X]
    {P : Kernel X X} {αhat β C : ℝ} (hP : HasExponentialLyapunov P αhat β C) (x : X) :
    ∫ y, expLyapunovWeight αhat y ∂(P x) ≤ C * Real.exp (β * ‖x‖ ^ 2) :=
  (hP.2.2.2.2 x).2

/-- Explicit additive drift constant `C * exp(β * max 0 (log (2 * C) / (αhat - β)))` induced by
`HasExponentialLyapunov P αhat β C` at contraction factor `ηhat = 1 / 2`. -/
def expLyapunovDriftConst (αhat β C : ℝ) : ℝ :=
  C * Real.exp (β * max 0 (Real.log (2 * C) / (αhat - β)))

/-- Definitional unfolding of `expLyapunovDriftConst`. -/
theorem expLyapunovDriftConst_def (αhat β C : ℝ) :
    expLyapunovDriftConst αhat β C =
      C * Real.exp (β * max 0 (Real.log (2 * C) / (αhat - β))) := rfl

/-- Positivity of `expLyapunovDriftConst` when `0 < C`. -/
theorem expLyapunovDriftConst_pos (αhat β : ℝ) {C : ℝ} (hC : 0 < C) :
    0 < expLyapunovDriftConst αhat β C :=
  mul_pos hC (Real.exp_pos _)

/-- **Explicit linear Foster–Lyapunov drift** with contraction factor `ηhat = 1 / 2` and additive
constant `Chat = expLyapunovDriftConst αhat β C` under `HasExponentialLyapunov`. -/
theorem exponentialLyapunov_drift_half {X : Type*} [Norm X] [MeasurableSpace X]
    {P : Kernel X X} {αhat β C : ℝ} (hP : HasExponentialLyapunov P αhat β C) :
    ∀ x : X, ∫ y, expLyapunovWeight αhat y ∂(P x) ≤
      (1 / 2 : ℝ) * expLyapunovWeight αhat x + expLyapunovDriftConst αhat β C := by
  obtain ⟨-, hβ, hβα, hC, hbd⟩ := hP
  have hδ : 0 < αhat - β := sub_pos.mpr hβα
  intro x
  refine (hbd x).2.trans ?_
  set r : ℝ := ‖x‖ ^ 2
  set R₀ : ℝ := max 0 (Real.log (2 * C) / (αhat - β))
  by_cases hr : R₀ ≤ r
  · have hlog_le : Real.log (2 * C) ≤ (αhat - β) * r := by
      have hdiv := (div_le_iff₀ hδ).mp ((le_max_right 0 _).trans hr)
      linarith
    have h2C_le : 2 * C ≤ Real.exp ((αhat - β) * r) := by
      calc 2 * C = Real.exp (Real.log (2 * C)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((αhat - β) * r) := Real.exp_le_exp.mpr hlog_le
    have hexp_split : Real.exp (αhat * r) = Real.exp ((αhat - β) * r) * Real.exp (β * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : C * Real.exp (β * r) ≤ (1 / 2 : ℝ) * expLyapunovWeight αhat x := by
      rw [expLyapunovWeight_apply]
      dsimp only [r]
      rw [hexp_split]
      have hmul := mul_le_mul_of_nonneg_right h2C_le (Real.exp_pos (β * r)).le
      linarith
    linarith [expLyapunovDriftConst_pos αhat β hC]
  · have hlt : r ≤ R₀ := le_of_not_ge hr
    have h1 : C * Real.exp (β * r) ≤ expLyapunovDriftConst αhat β C := by
      rw [expLyapunovDriftConst_def]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt hβ.le)) hC.le
    linarith [expLyapunovWeight_pos αhat x]

/-- Existential form of the induced linear Foster–Lyapunov drift for `expLyapunovWeight αhat`. -/
theorem exponentialLyapunov_drift {X : Type*} [Norm X] [MeasurableSpace X]
    {P : Kernel X X} {αhat β C : ℝ} (hP : HasExponentialLyapunov P αhat β C) :
    ∃ ηhat ∈ Ioo (0 : ℝ) 1, ∃ Chat > 0, ∀ x : X,
      ∫ y, expLyapunovWeight αhat y ∂(P x) ≤ ηhat * expLyapunovWeight αhat x + Chat :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, expLyapunovDriftConst αhat β C,
    expLyapunovDriftConst_pos αhat β hP.2.2.2.1, exponentialLyapunov_drift_half hP⟩

private lemma integrable_comp_of_drift_local {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {μ : Measure S} [IsFiniteMeasure μ] (hVμ : Integrable V μ) :
    Integrable V (κ ∘ₘ μ) := by
  refine (Measure.integrable_comp_iff hV.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x ↦ (hdrift x).1, ?_⟩
  have hsm : AEStronglyMeasurable (fun x ↦ ∫ y, ‖V y‖ ∂κ x) μ :=
    hV.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  refine ((hVμ.const_mul γ).add (integrable_const K)).mono' hsm (ae_of_all _ fun x ↦ ?_)
  have hnorm_eq : (∫ y, ‖V y‖ ∂κ x) = ∫ y, V y ∂κ x :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hV0 y)])
  rw [Real.norm_eq_abs, hnorm_eq, abs_of_nonneg (integral_nonneg hV0)]
  exact (hdrift x).2

private lemma integral_comp_measure_local {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    {μ : Measure S} {f : S → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ z, f z ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma integrable_and_integral_pow_of_drift {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (x₀ : S) (n : ℕ) :
    Integrable V ((κ ^ n) x₀) ∧ ∫ y, V y ∂((κ ^ n) x₀) ≤ γ ^ n * V x₀ + K / (1 - γ) := by
  induction n with
  | zero =>
    have h0 : (κ ^ 0 : Kernel S S) x₀ = Measure.dirac x₀ := by
      simp [Kernel.one_def, Kernel.id_apply]
    rw [h0, pow_zero, one_mul]
    refine ⟨integrable_dirac' hV.stronglyMeasurable (by simp), ?_⟩
    rw [integral_dirac' V x₀ hV.stronglyMeasurable]
    linarith [div_nonneg hK0 (sub_pos.mpr hγ1).le]
  | succ n ih =>
    have hstep : (κ ^ (n + 1) : Kernel S S) x₀ = κ ∘ₘ ((κ ^ n) x₀) := by
      rw [pow_succ']
      exact Kernel.comp_apply κ (κ ^ n) x₀
    rw [hstep]
    have hint : Integrable V (κ ∘ₘ ((κ ^ n) x₀)) :=
      integrable_comp_of_drift_local hV hV0 hdrift ih.1
    refine ⟨hint, ?_⟩
    rw [integral_comp_measure_local hint]
    have hdom : Integrable (fun y ↦ γ * V y + K) ((κ ^ n) x₀) :=
      (ih.1.const_mul γ).add (integrable_const K)
    have h1 : ∫ y, ∫ z, V z ∂κ y ∂((κ ^ n) x₀) ≤ ∫ y, (γ * V y + K) ∂((κ ^ n) x₀) :=
      integral_mono (by
        have h' : Integrable V ((κ ∘ₖ Kernel.const Unit ((κ ^ n) x₀)) ()) := by
          rwa [← Measure.comp_eq_comp_const_apply]
        simpa [Kernel.const_apply] using h'.integral_comp) hdom fun y ↦ (hdrift y).2
    rw [integral_add (ih.1.const_mul γ) (integrable_const K), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have h2 : γ * (γ ^ n * V x₀ + K / (1 - γ)) + K = γ ^ (n + 1) * V x₀ + K / (1 - γ) := by
      rw [pow_succ']
      field_simp [h1γ.ne']
      ring
    linarith [mul_le_mul_of_nonneg_left ih.2 hγ0]

/-- **$n$-step exponential Lyapunov integrability and moment bound**: for a Markov kernel `P`
satisfying `HasExponentialLyapunov P αhat β C`, every $n$-step law `(P ^ n) x` integrates
`expLyapunovWeight αhat` with moment at most `(1 / 2) ^ n * expLyapunovWeight αhat x +
expLyapunovDriftConst αhat β C / (1 - 1 / 2)`. -/
theorem integrable_and_integral_pow_expLyapunov {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {αhat β C : ℝ}
    (hP : HasExponentialLyapunov P αhat β C) (x : X) (n : ℕ) :
    Integrable (expLyapunovWeight αhat) ((P ^ n) x) ∧
      ∫ y, expLyapunovWeight αhat y ∂((P ^ n) x) ≤
        (1 / 2 : ℝ) ^ n * expLyapunovWeight αhat x +
          expLyapunovDriftConst αhat β C / (1 - 1 / 2 : ℝ) :=
  integrable_and_integral_pow_of_drift (measurable_expLyapunovWeight αhat)
    (fun y ↦ (expLyapunovWeight_pos αhat y).le) (by norm_num) (by norm_num)
    (expLyapunovDriftConst_pos αhat β hP.2.2.2.1).le
    (fun z ↦ ⟨(hP.2.2.2.2 z).1, exponentialLyapunov_drift_half hP z⟩) x n

/-- **$n$-step transportation–entropy inequality (`HasTransportEntropy` form)**: under
`HasExponentialLyapunov P αhat β C`, each $n$-step transition probability `(P ^ n) x` satisfies
Marton's `L¹` transportation–entropy inequality with constant
`(1 + log ∫ exp(αhat * ‖y‖²) d((P ^ n) x)) / αhat`. -/
theorem pow_hasTransportEntropy_of_exponentialLyapunov {X : Type*} [NormedAddCommGroup X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {αhat β C : ℝ}
    (hP : HasExponentialLyapunov P αhat β C) (x : X) (n : ℕ) :
    InformationTheory.HasTransportEntropy ((P ^ n) x)
      (Real.toNNReal ((1 + Real.log (∫ y, expLyapunovWeight αhat y ∂((P ^ n) x))) / αhat)) := by
  have hint : Integrable (fun y ↦ Real.exp (αhat * dist y (0 : X) ^ 2)) ((P ^ n) x) := by
    simpa only [dist_zero_right, ← expLyapunovWeight_apply] using
      (integrable_and_integral_pow_expLyapunov hP x n).1
  simpa only [dist_zero_right, ← expLyapunovWeight_apply] using
    InformationTheory.hasTransportEntropy_of_integrable_exp_mul_dist_sq_of_secondCountable
      (0 : X) hP.1 hint

/-- **$n$-step transportation–entropy inequality (`ENNReal` squared `W₁` form)**: under
`HasExponentialLyapunov P αhat β C`, for all `x : X`, `n : ℕ`, and probability measures `ν`,
`wassersteinEDist 1 ((P ^ n) x) ν ^ 2 ≤
  2 * ENNReal.ofReal ((1 + log ∫ exp(αhat * ‖y‖²) d((P ^ n) x)) / αhat) * klDiv ν ((P ^ n) x)`. -/
theorem pow_wassersteinEDist_sq_le_of_exponentialLyapunov {X : Type*} [NormedAddCommGroup X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {αhat β C : ℝ}
    (hP : HasExponentialLyapunov P αhat β C) (x : X) (n : ℕ)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 ((P ^ n) x) ν ^ 2 ≤
      2 * ENNReal.ofReal
          ((1 + Real.log (∫ y, expLyapunovWeight αhat y ∂((P ^ n) x))) / αhat) *
        InformationTheory.klDiv ν ((P ^ n) x) := by
  have hint : Integrable (fun y ↦ Real.exp (αhat * dist y (0 : X) ^ 2)) ((P ^ n) x) := by
    simpa only [dist_zero_right, ← expLyapunovWeight_apply] using
      (integrable_and_integral_pow_expLyapunov hP x n).1
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  simpa only [dist_zero_right, ← expLyapunovWeight_apply] using
    InformationTheory.wassersteinEDist_one_sq_le_of_integrable_exp_mul_dist_sq_of_secondCountable
      (0 : X) hP.1 hint ν

/-- **$n$-step transportation–entropy inequality (real-valued `W₁` form)**: for a Markov kernel `P`
satisfying `HasExponentialLyapunov P αhat β C`, `x : X`, `n : ℕ`, and any probability measure `ν`
with `klDiv ν ((P ^ n) x) ≠ ∞`,
`(TauCeti.wassersteinEDist 1 ((P ^ n) x) ν).toReal ≤
  √2 * √((1 + log ∫ W_{αhat} d((P ^ n) x)) / αhat) * √((klDiv ν ((P ^ n) x)).toReal)`. -/
theorem pow_wassersteinEDist_le_of_exponentialLyapunov {X : Type*} [NormedAddCommGroup X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {αhat β C : ℝ}
    (hP : HasExponentialLyapunov P αhat β C) (x : X) (n : ℕ)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hkl : InformationTheory.klDiv ν ((P ^ n) x) ≠ ∞) :
    (TauCeti.wassersteinEDist 1 ((P ^ n) x) ν).toReal ≤
      Real.sqrt 2 *
        Real.sqrt ((1 + Real.log (∫ y, expLyapunovWeight αhat y ∂((P ^ n) x))) / αhat) *
        Real.sqrt (InformationTheory.klDiv ν ((P ^ n) x)).toReal := by
  have h1_le : 1 ≤ ∫ y, expLyapunovWeight αhat y ∂((P ^ n) x) := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂((P ^ n) x) := by simp
      _ ≤ ∫ y, expLyapunovWeight αhat y ∂((P ^ n) x) :=
          integral_mono (integrable_const 1) (integrable_and_integral_pow_expLyapunov hP x n).1
            (fun y ↦ one_le_expLyapunovWeight hP.1.le y)
  set L : ℝ := (1 + Real.log (∫ y, expLyapunovWeight αhat y ∂((P ^ n) x))) / αhat
  have hL0 : 0 ≤ L := div_nonneg (by linarith [Real.log_nonneg h1_le]) hP.1.le
  have hed := pow_wassersteinEDist_sq_le_of_exponentialLyapunov hP x n ν
  have hrhs_ne : 2 * ENNReal.ofReal L * InformationTheory.klDiv ν ((P ^ n) x) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hkl
  have hw_ne : TauCeti.wassersteinEDist 1 ((P ^ n) x) ν ≠ ∞ := by
    intro htop
    have hsq_top : TauCeti.wassersteinEDist 1 ((P ^ n) x) ν ^ 2 = ∞ := by
      simp [htop]
    rw [hsq_top] at hed
    exact hrhs_ne (top_le_iff.mp hed)
  have htoReal := ENNReal.toReal_mono hrhs_ne hed
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hL0] at htoReal
  have hsqrt := Real.sqrt_le_sqrt htoReal
  rw [Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_mul (mul_nonneg zero_le_two hL0),
    Real.sqrt_mul zero_le_two] at hsqrt
  exact hsqrt

/-- **Invariant-measure exponential integrability and transportation–entropy inequality**: under
`HasExponentialLyapunov P αhat β C`, any `P`-invariant probability measure `μ_π` satisfies
`Integrable (expLyapunovWeight αhat) μ_π`, `∫ expLyapunovWeight αhat dμ_π ≤ Chat / (1 - 1 / 2)`,
and `HasTransportEntropy μ_π (Real.toNNReal L)` with strictly positive constant
`L = (1 + log (Chat / (1 - 1 / 2))) / αhat`. -/
theorem invariant_expLyapunov_integrable_and_hasTransportEntropy {X : Type*}
    [NormedAddCommGroup X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P] {αhat β C : ℝ}
    (hP : HasExponentialLyapunov P αhat β C)
    {μ_π : Measure X} [IsProbabilityMeasure μ_π] (hinv : P.Invariant μ_π) :
    let Chat := expLyapunovDriftConst αhat β C
    let ηhat : ℝ := 1 / 2
    let L := (1 + Real.log (Chat / (1 - ηhat))) / αhat
    Integrable (expLyapunovWeight αhat) μ_π ∧
      ∫ x, expLyapunovWeight αhat x ∂μ_π ≤ Chat / (1 - ηhat) ∧
      0 < Real.toNNReal L ∧
      InformationTheory.HasTransportEntropy μ_π (Real.toNNReal L) := by
  intro Chat ηhat L
  have hChat : 0 < Chat := expLyapunovDriftConst_pos αhat β hP.2.2.2.1
  have hm := ProbabilityTheory.integrable_and_integral_le_of_drift_invariant
    (measurable_expLyapunovWeight αhat) (fun x ↦ (expLyapunovWeight_pos αhat x).le)
    (γ := ηhat) (K := Chat) (by norm_num) hChat.le
    (fun x ↦ ⟨(hP.2.2.2.2 x).1, exponentialLyapunov_drift_half hP x⟩) hinv
  have h1_le : 1 ≤ ∫ x, expLyapunovWeight αhat x ∂μ_π := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂μ_π := by simp
      _ ≤ ∫ x, expLyapunovWeight αhat x ∂μ_π :=
          integral_mono (integrable_const 1) hm.1 (fun x ↦ one_le_expLyapunovWeight hP.1.le x)
  have hlog_le : Real.log (∫ x, expLyapunovWeight αhat x ∂μ_π) ≤
      Real.log (Chat / (1 - ηhat)) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one h1_le) hm.2
  have hL_le : (1 + Real.log (∫ x, expLyapunovWeight αhat x ∂μ_π)) / αhat ≤ L :=
    div_le_div_of_nonneg_right (by linarith) hP.1.le
  have hL_pos : 0 < L :=
    div_pos (by linarith [Real.log_nonneg (h1_le.trans hm.2)]) hP.1
  have hint_dist : Integrable (fun x ↦ Real.exp (αhat * dist x (0 : X) ^ 2)) μ_π := by
    simpa only [dist_zero_right, ← expLyapunovWeight_apply] using hm.1
  have hTE0 :=
    InformationTheory.hasTransportEntropy_of_integrable_exp_mul_dist_sq_of_secondCountable
      (0 : X) hP.1 hint_dist
  simp only [dist_zero_right, ← expLyapunovWeight_apply] at hTE0
  exact ⟨hm.1, hm.2, Real.toNNReal_pos.mpr hL_pos, hTE0.mono (Real.toNNReal_le_toNNReal hL_le)⟩

/-- Real-valued `W₁` transport–entropy bound for any invariant probability measure `μ_π` under
`HasExponentialLyapunov`: `(TauCeti.wassersteinEDist 1 μ_π ν).toReal ≤
  √(2 * L * (klDiv ν μ_π).toReal)` for `L = (1 + log (Chat / (1 - 1 / 2))) / αhat`. -/
theorem invariant_expLyapunov_wassersteinEDist_le {X : Type*} [NormedAddCommGroup X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {αhat β C : ℝ}
    (hP : HasExponentialLyapunov P αhat β C)
    {μ_π : Measure X} [IsProbabilityMeasure μ_π] (hinv : P.Invariant μ_π)
    (ν : Measure X) [IsProbabilityMeasure ν] (hkl : InformationTheory.klDiv ν μ_π ≠ ∞) :
    let Chat := expLyapunovDriftConst αhat β C
    let ηhat : ℝ := 1 / 2
    let L := (1 + Real.log (Chat / (1 - ηhat))) / αhat
    (TauCeti.wassersteinEDist 1 μ_π ν).toReal ≤
      Real.sqrt (2 * L * (InformationTheory.klDiv ν μ_π).toReal) := by
  intro Chat ηhat L
  obtain ⟨-, -, hLnn_pos, hTE⟩ :=
    invariant_expLyapunov_integrable_and_hasTransportEntropy hP hinv
  have hL0 : 0 ≤ L := (Real.toNNReal_pos.mp hLnn_pos).le
  have hsq := hTE.wassersteinEDist_sq_le ν hkl
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hsq
  have hrhs_ne : 2 * ((Real.toNNReal L : ℝ≥0) : ℝ≥0∞) * InformationTheory.klDiv ν μ_π ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hkl
  have htoReal := ENNReal.toReal_mono hrhs_ne hsq
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.coe_toReal, Real.coe_toNNReal L hL0] at htoReal
  have hsqrt := Real.sqrt_le_sqrt htoReal
  rwa [Real.sqrt_sq ENNReal.toReal_nonneg] at hsqrt

end ExponentialLyapunov

/-! ### 3. Hairer–Mattingly Metric and Harris Ergodic Wasserstein Contraction -/

section HairerMattinglyWasserstein

/-- Wrapper carrying the Hairer–Mattingly weighted metric
`d(x, y) = (2 + β * V x + β * V y) * 1_{x ≠ y}` (with `max 0` guards outside the `0 ≤ β`,
`0 ≤ V` regime) while preserving the underlying `MeasurableSpace X` and avoiding typeclass
clashes with any preexisting `MetricSpace X`. -/
@[ext]
structure HairerMattinglySpace (X : Type*) (_V : X → ℝ) (_β : ℝ) where
  /-- Construct a point in `HairerMattinglySpace X V β` from a point of `X`. -/
  ofX ::
  /-- Underlying point in `X`. -/
  toX : X

/-- Inherited measurable structure on `HairerMattinglySpace X V β` pulled back from `X`. -/
instance instMeasurableSpaceHairerMattinglySpace {X : Type*} [MeasurableSpace X]
    (V : X → ℝ) (β : ℝ) : MeasurableSpace (HairerMattinglySpace X V β) :=
  MeasurableSpace.comap HairerMattinglySpace.toX ‹MeasurableSpace X›

/-- Canonical measurable equivalence `X ≃ᵐ HairerMattinglySpace X V β`. -/
def toHairerMattingly {X : Type*} [MeasurableSpace X] (V : X → ℝ) (β : ℝ) :
    X ≃ᵐ HairerMattinglySpace X V β where
  toFun := HairerMattinglySpace.ofX
  invFun := HairerMattinglySpace.toX
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap HairerMattinglySpace.ofX
      (MeasurableSpace.comap HairerMattinglySpace.toX ‹MeasurableSpace X›) ≤ ‹MeasurableSpace X›
    rw [MeasurableSpace.comap_comp]
    exact le_of_eq MeasurableSpace.comap_id
  measurable_invFun := comap_measurable _

/-- Forward evaluation of `toHairerMattingly`. -/
@[simp]
theorem toHairerMattingly_apply {X : Type*} [MeasurableSpace X] (V : X → ℝ) (β : ℝ) (x : X) :
    (toHairerMattingly V β x).toX = x := rfl

/-- Inverse evaluation of `toHairerMattingly`. -/
@[simp]
theorem toHairerMattingly_symm_apply {X : Type*} [MeasurableSpace X] (V : X → ℝ) (β : ℝ)
    (x : HairerMattinglySpace X V β) : (toHairerMattingly V β).symm x = x.toX := rfl

/-- Pushforward of a measure on `X` to `HairerMattinglySpace X V β` along `toHairerMattingly`. -/
def toHairerMattinglyMeasure {X : Type*} [MeasurableSpace X] (V : X → ℝ) (β : ℝ)
    (μ : Measure X) : Measure (HairerMattinglySpace X V β) :=
  μ.map (toHairerMattingly V β)

/-- Definitional unfolding of `toHairerMattinglyMeasure`. -/
theorem toHairerMattinglyMeasure_def {X : Type*} [MeasurableSpace X] (V : X → ℝ) (β : ℝ)
    (μ : Measure X) :
    toHairerMattinglyMeasure V β μ = μ.map (toHairerMattingly V β) := rfl

/-- Pushforward of a probability measure to `HairerMattinglySpace X V β` is a probability measure.
-/
instance instIsProbabilityMeasureToHairerMattinglyMeasure {X : Type*} [MeasurableSpace X]
    (V : X → ℝ) (β : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (toHairerMattinglyMeasure V β μ) :=
  ⟨by
    rw [toHairerMattinglyMeasure_def,
      Measure.map_apply (toHairerMattingly V β).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- Diagonal measurability transfers from `X` to `HairerMattinglySpace X V β`. -/
instance instMeasurableEqHairerMattinglySpace {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (V : X → ℝ) (β : ℝ) : MeasurableEq (HairerMattinglySpace X V β) where
  measurableSet_diagonal := by
    have hdiag : Set.diagonal (HairerMattinglySpace X V β) =
        Prod.map HairerMattinglySpace.toX HairerMattinglySpace.toX ⁻¹' Set.diagonal X := by
      ext ⟨a, b⟩
      simp [Set.diagonal, HairerMattinglySpace.ext_iff]
    have htoX : Measurable (HairerMattinglySpace.toX : HairerMattinglySpace X V β → X) :=
      comap_measurable _
    rw [hdiag]
    exact measurableSet_diagonal.preimage (htoX.prodMap htoX)

/-- Nonemptiness transfers from `X` to `HairerMattinglySpace X V β`. -/
instance instNonemptyHairerMattinglySpace {X : Type*} [Nonempty X] (V : X → ℝ) (β : ℝ) :
    Nonempty (HairerMattinglySpace X V β) :=
  ⟨HairerMattinglySpace.ofX (Classical.arbitrary X)⟩

/-- The Hairer–Mattingly metric on `HairerMattinglySpace X V β`:
`dist x y = 0` if `x = y`, and `2 + max 0 β * max 0 (V x.toX) + max 0 β * max 0 (V y.toX)` if
`x ≠ y`. When `0 ≤ β` and `∀ x, 0 ≤ V x`, this equals `(2 + β * V x.toX + β * V y.toX) * 1_{x ≠ y}`.
-/
instance instMetricSpaceHairerMattinglySpace (X : Type*) (V : X → ℝ) (β : ℝ) :
    MetricSpace (HairerMattinglySpace X V β) where
  dist x y := @ite ℝ (x = y) (Classical.propDecidable _) 0
    (2 + max 0 β * max 0 (V x.toX) + max 0 β * max 0 (V y.toX))
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp only [h, h', ↓reduceIte]
      ring
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      have hnn : ∀ a b : HairerMattinglySpace X V β,
          0 ≤ @ite ℝ (a = b) (Classical.propDecidable _) 0
            (2 + max 0 β * max 0 (V a.toX) + max 0 β * max 0 (V b.toX)) := fun a b ↦ by
        split_ifs
        · exact le_rfl
        · have h1 := mul_nonneg (le_max_left 0 β) (le_max_left 0 (V a.toX))
          have h2 := mul_nonneg (le_max_left 0 β) (le_max_left 0 (V b.toX))
          linarith
      exact add_nonneg (hnn x y) (hnn y x)
    · by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, hxz, zero_add, le_rfl]
      · by_cases hyz : y = z
        · subst hyz
          simp only [↓reduceIte, hxz, add_zero, le_rfl]
        · simp only [hxz, hxy, hyz, ↓reduceIte]
          have hy_nn : 0 ≤ max 0 β * max 0 (V y.toX) :=
            mul_nonneg (le_max_left 0 β) (le_max_left 0 (V y.toX))
          linarith
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    have h1 := mul_nonneg (le_max_left 0 β) (le_max_left 0 (V x.toX))
    have h2 := mul_nonneg (le_max_left 0 β) (le_max_left 0 (V y.toX))
    linarith

/-- Explicit distance formula on `HairerMattinglySpace X V β` when `0 ≤ β` and `∀ x, 0 ≤ V x`. -/
@[simp]
theorem hairerMattinglySpace_dist_eq {X : Type*} {V : X → ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (hV0 : ∀ x, 0 ≤ V x) (x y : HairerMattinglySpace X V β) :
    dist x y = @ite ℝ (x = y) (Classical.propDecidable _) 0
      (2 + β * V x.toX + β * V y.toX) := by
  change @ite ℝ (x = y) (Classical.propDecidable _) 0
    (2 + max 0 β * max 0 (V x.toX) + max 0 β * max 0 (V y.toX)) = _
  rw [max_eq_right hβ, max_eq_right (hV0 _), max_eq_right (hV0 _)]

/-- Joint measurability of `edist` on `HairerMattinglySpace X V β` whenever `[MeasurableEq X]` and
`Measurable V`. -/
theorem measurable_edist_hairerMattinglySpace {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {V : X → ℝ} (hV : Measurable V) (β : ℝ) :
    Measurable (fun z : HairerMattinglySpace X V β × HairerMattinglySpace X V β ↦
      edist z.1 z.2) := by
  have hdiag : MeasurableSet {z : HairerMattinglySpace X V β × HairerMattinglySpace X V β |
      z.1 = z.2} :=
    measurableSet_diagonal
  have htoX : Measurable (HairerMattinglySpace.toX : HairerMattinglySpace X V β → X) :=
    comap_measurable _
  have hdist : Measurable (fun z : HairerMattinglySpace X V β × HairerMattinglySpace X V β ↦
      dist z.1 z.2) := by
    refine Measurable.ite hdiag measurable_const ?_
    exact (measurable_const.add
      (measurable_const.mul (measurable_const.max (hV.comp (htoX.comp measurable_fst))))).add
      (measurable_const.mul (measurable_const.max (hV.comp (htoX.comp measurable_snd))))
  simp only [edist_dist]
  exact ENNReal.measurable_ofReal.comp hdist

/-- **Exact Hairer–Mattingly Wasserstein / weighted-TV duality identity (`ℝ≥0∞` form)**: on any
measurable space with measurable diagonal `[MeasurableEq X]`, for `0 < β₀`, measurable `V ≥ 0`,
and probability measures `μ, ν` integrating `V`, the `1`-Wasserstein distance between
`toHairerMattinglyMeasure V β₀ μ` and `toHairerMattinglyMeasure V β₀ ν` equals
`ENNReal.ofReal (weightedTVDist (1 + β₀ * V) μ ν)`. -/
theorem wassersteinEDist_hairerMattingly_eq_weightedTVDist {X : Type*} [MeasurableSpace X]
    [MeasurableEq X] {V : X → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hVμ : Integrable V μ) (hVν : Integrable V ν) :
    TauCeti.wassersteinEDist 1
        (toHairerMattinglyMeasure V β₀ μ)
        (toHairerMattinglyMeasure V β₀ ν) =
      ENNReal.ofReal (ProbabilityTheory.weightedTVDist (fun x ↦ 1 + β₀ * V x) μ ν) := by
  let W : X → ℝ := fun x ↦ 1 + β₀ * V x
  let e : X ≃ᵐ HairerMattinglySpace X V β₀ := toHairerMattingly V β₀
  have hWm : Measurable W := measurable_const.add (hV.const_mul β₀)
  have hW0 : ∀ x, 0 ≤ W x := fun x ↦ by linarith [mul_nonneg hβ₀.le (hV0 x)]
  have hWμ : Integrable W μ := (integrable_const 1).add (hVμ.const_mul β₀)
  have hWν : Integrable W ν := (integrable_const 1).add (hVν.const_mul β₀)
  have hd : Measurable
      (fun z : HairerMattinglySpace X V β₀ × HairerMattinglySpace X V β₀ ↦ edist z.1 z.2) :=
    measurable_edist_hairerMattinglySpace hV β₀
  have hupper :
      TauCeti.wassersteinEDist 1
          (toHairerMattinglyMeasure V β₀ μ)
          (toHairerMattinglyMeasure V β₀ ν) ≤
        ENNReal.ofReal (ProbabilityTheory.weightedTVDist W μ ν) := by
    let coup : Measure (X × X) := ProbabilityTheory.dobrushinCoupling μ ν
    let σ : Measure X := μ ⊓ ν
    let P : Measure X := μ - σ
    let N : Measure X := ν - σ
    have hσ_fin : IsFiniteMeasure σ := isFiniteMeasure_of_le μ inf_le_left
    have hP_fin : IsFiniteMeasure P := isFiniteMeasure_of_le μ Measure.sub_le
    have hN_fin : IsFiniteMeasure N := isFiniteMeasure_of_le ν Measure.sub_le
    have hcoup0 : TauCeti.IsCoupling coup μ ν :=
      ProbabilityTheory.isCoupling_dobrushinCoupling (by simp)
    have hee_meas : Measurable (Prod.map e e) := e.measurable.prodMap e.measurable
    let coup' : Measure (HairerMattinglySpace X V β₀ × HairerMattinglySpace X V β₀) :=
      coup.map (Prod.map e e)
    have hcoup' : TauCeti.IsCoupling coup'
        (toHairerMattinglyMeasure V β₀ μ) (toHairerMattinglyMeasure V β₀ ν) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst hee_meas]
        change coup.map (e ∘ Prod.fst) = μ.map e
        rw [← Measure.map_map e.measurable measurable_fst, ← Measure.fst, hcoup0.fst_eq]
      · rw [Measure.snd, Measure.map_map measurable_snd hee_meas]
        change coup.map (e ∘ Prod.snd) = ν.map e
        rw [← Measure.map_map e.measurable measurable_snd, ← Measure.snd, hcoup0.snd_eq]
    refine (TauCeti.wassersteinEDist_le hcoup' 1).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm]
    swap
    · exact hd.aestronglyMeasurable
    have henorm : (fun z : HairerMattinglySpace X V β₀ × HairerMattinglySpace X V β₀ ↦
        ‖edist z.1 z.2‖ₑ) = fun z ↦ edist z.1 z.2 := by
      ext z; simp
    rw [henorm]
    dsimp only [coup']
    rw [lintegral_map hd hee_meas]
    dsimp only [Prod.map]
    have hed_eq (x y : X) : edist (e x) (e y) =
        @ite ℝ≥0∞ (x = y) (Classical.propDecidable _) 0 (ENNReal.ofReal (W x + W y)) := by
      classical
      rw [edist_dist, hairerMattinglySpace_dist_eq hβ₀.le hV0 (e x) (e y)]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ENNReal.ofReal_zero]
      · have hexy : e x ≠ e y := fun h ↦ hxy (e.injective h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hexy),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
        congr 1
        change 2 + β₀ * V x + β₀ * V y = (1 + β₀ * V x) + (1 + β₀ * V y)
        ring
    have hdiag_zero : ∫⁻ z, edist (e z.1) (e z.2) ∂σ.diagonalCoupling = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      rw [← σ.measurePreserving_diagonal.map_eq]
      exact (lintegral_map_le _ (measurable_id.prodMk measurable_id).aemeasurable).trans_eq
        (by simp)
    by_cases hP0 : P univ = 0
    · have hπ_eq : coup = σ.diagonalCoupling :=
        ProbabilityTheory.dobrushinCoupling_of_sub_univ_eq_zero hP0
      rw [show coup = σ.diagonalCoupling from hπ_eq, hdiag_zero]
      exact bot_le
    · have hP_top : P univ ≠ ∞ := measure_ne_top P univ
      have hPN : P univ = N univ := ProbabilityTheory.sub_inf_univ_eq (by simp)
      have hed_le : ∀ z : X × X,
          edist (e z.1) (e z.2) ≤ ENNReal.ofReal (W z.1) + ENNReal.ofReal (W z.2) := fun z ↦ by
        rw [hed_eq]
        split_ifs
        · exact bot_le
        · rw [ENNReal.ofReal_add (hW0 _) (hW0 _)]
      have hWP : Integrable W P := hWμ.mono_measure Measure.sub_le
      have hWN : Integrable W N := hWν.mono_measure Measure.sub_le
      have hlint_W (ρ : Measure X) (hWρ : Integrable W ρ) :
          ∫⁻ x, ENNReal.ofReal (W x) ∂ρ = ENNReal.ofReal (∫ x, W x ∂ρ) :=
        (ofReal_integral_eq_lintegral_ofReal hWρ (ae_of_all _ hW0)).symm
      have hprod_bound : ∫⁻ z, edist (e z.1) (e z.2) ∂(P.prod N) ≤
          P univ * ENNReal.ofReal (∫ x, W x ∂P + ∫ y, W y ∂N) := by
        have hm_sum :
            Measurable (fun z : X × X ↦ ENNReal.ofReal (W z.1) + ENNReal.ofReal (W z.2)) :=
          (hWm.comp measurable_fst).ennreal_ofReal.add
            (hWm.comp measurable_snd).ennreal_ofReal
        calc ∫⁻ z, edist (e z.1) (e z.2) ∂(P.prod N)
            ≤ ∫⁻ z : X × X, (ENNReal.ofReal (W z.1) + ENNReal.ofReal (W z.2)) ∂(P.prod N) :=
              lintegral_mono hed_le
          _ = ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (W x) + ENNReal.ofReal (W y)) ∂N ∂P :=
              lintegral_prod _ hm_sum.aemeasurable
          _ = ∫⁻ x, (ENNReal.ofReal (W x) * N univ + ∫⁻ y, ENNReal.ofReal (W y) ∂N) ∂P := by
              refine lintegral_congr fun x ↦ ?_
              rw [lintegral_add_left measurable_const, lintegral_const]
          _ = (∫⁻ x, ENNReal.ofReal (W x) ∂P) * N univ +
                (∫⁻ y, ENNReal.ofReal (W y) ∂N) * P univ := by
              rw [lintegral_add_right _ measurable_const,
                lintegral_mul_const (N univ) hWm.ennreal_ofReal,
                lintegral_const, mul_comm (∫⁻ y, ENNReal.ofReal (W y) ∂N) (P univ)]
          _ = P univ * (ENNReal.ofReal (∫ x, W x ∂P) + ENNReal.ofReal (∫ y, W y ∂N)) := by
              rw [hPN, hlint_W P hWP, hlint_W N hWN, mul_comm _ (N univ), mul_comm _ (N univ),
                ← mul_add]
          _ = P univ * ENNReal.ofReal (∫ x, W x ∂P + ∫ y, W y ∂N) := by
              rw [ENNReal.ofReal_add (integral_nonneg hW0) (integral_nonneg hW0)]
      rw [show coup = σ.diagonalCoupling + (P univ)⁻¹ • P.prod N from
          ProbabilityTheory.dobrushinCoupling_def μ ν,
        lintegral_add_measure, hdiag_zero, zero_add, lintegral_smul_measure, smul_eq_mul]
      calc (P univ)⁻¹ * ∫⁻ z, edist (e z.1) (e z.2) ∂(P.prod N)
          ≤ (P univ)⁻¹ * (P univ * ENNReal.ofReal (∫ x, W x ∂P + ∫ y, W y ∂N)) := by
            gcongr
        _ = ENNReal.ofReal (∫ x, W x ∂P + ∫ y, W y ∂N) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hP0 hP_top, one_mul]
        _ = ENNReal.ofReal (ProbabilityTheory.weightedTVDist W μ ν) := by
            rw [ProbabilityTheory.weightedTVDist_eq_integral_sub_inf hWm hW0 hWμ hWν]
  have hw_ne :
      TauCeti.wassersteinEDist 1
        (toHairerMattinglyMeasure V β₀ μ)
        (toHairerMattinglyMeasure V β₀ ν) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hlower :
      ENNReal.ofReal (ProbabilityTheory.weightedTVDist W μ ν) ≤
        TauCeti.wassersteinEDist 1
          (toHairerMattinglyMeasure V β₀ μ)
          (toHairerMattinglyMeasure V β₀ ν) := by
    rw [← ENNReal.ofReal_toReal hw_ne]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (ProbabilityTheory.weightedTVDist_le_iff hWμ hWν ENNReal.toReal_nonneg).mpr
      fun h hm hle ↦ ?_
    have hhμ : Integrable h μ := hWμ.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hhν : Integrable h ν := hWν.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    let h' : HairerMattinglySpace X V β₀ → ℝ := fun x ↦ h x.toX
    have h'm : Measurable h' := hm.comp (toHairerMattingly V β₀).symm.measurable
    have hhμ' : Integrable h' (toHairerMattinglyMeasure V β₀ μ) := by
      rw [toHairerMattinglyMeasure_def, integrable_map_measure h'm.aestronglyMeasurable
        e.measurable.aemeasurable]
      exact hhμ
    have hhν' : Integrable h' (toHairerMattinglyMeasure V β₀ ν) := by
      rw [toHairerMattinglyMeasure_def, integrable_map_measure h'm.aestronglyMeasurable
        e.measurable.aemeasurable]
      exact hhν
    have hint_eq (ρ : Measure X) :
        ∫ x, h' x ∂(toHairerMattinglyMeasure V β₀ ρ) = ∫ x, h x ∂ρ := by
      rw [toHairerMattinglyMeasure_def, integral_map e.measurable.aemeasurable
        h'm.aestronglyMeasurable]
      rfl
    have h'lip : LipschitzWith 1 h' := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq,
        hairerMattinglySpace_dist_eq hβ₀.le hV0 x y]
      split_ifs with hxy
      · subst hxy; simp
      · calc |h x.toX - h y.toX|
            ≤ |h x.toX| + |h y.toX| := abs_sub _ _
          _ ≤ W x.toX + W y.toX := add_le_add (hle _) (hle _)
          _ = 2 + β₀ * V x.toX + β₀ * V y.toX := by dsimp only [W]; ring
    have hw_pos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one h'lip hhμ' hhν'
    have hw_neg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one h'lip.neg
      hhμ'.neg hhν'.neg
    rw [hint_eq μ, hint_eq ν] at hw_pos
    simp only [Pi.neg_apply, integral_neg] at hw_neg
    rw [hint_eq μ, hint_eq ν] at hw_neg
    have habs :
        ENNReal.ofReal |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤
          TauCeti.wassersteinEDist 1
            (toHairerMattinglyMeasure V β₀ μ)
            (toHairerMattinglyMeasure V β₀ ν) := by
      rcases le_total 0 (∫ x, h x ∂μ - ∫ x, h x ∂ν) with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0]
        simpa only [show -(∫ x, h x ∂μ - ∫ x, h x ∂ν) = -∫ x, h x ∂μ - -∫ x, h x ∂ν by ring]
          using hw_neg
    have htr := ENNReal.toReal_mono hw_ne habs
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at htr
  exact le_antisymm hupper hlower

/-- Real-valued Hairer–Mattingly Wasserstein / weighted-TV duality identity. -/
theorem toReal_wassersteinEDist_hairerMattingly_eq_weightedTVDist {X : Type*}
    [MeasurableSpace X] [MeasurableEq X] {V : X → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hVμ : Integrable V μ) (hVν : Integrable V ν) :
    (TauCeti.wassersteinEDist 1
        (toHairerMattinglyMeasure V β₀ μ)
        (toHairerMattinglyMeasure V β₀ ν)).toReal =
      ProbabilityTheory.weightedTVDist (fun x ↦ 1 + β₀ * V x) μ ν := by
  rw [wassersteinEDist_hairerMattingly_eq_weightedTVDist hV hV0 hβ₀ hVμ hVν,
    ENNReal.toReal_ofReal (ProbabilityTheory.weightedTVDist_nonneg _ μ ν)]

/-- **Harris ergodic Wasserstein contraction (Hairer–Mattingly 2011)**: for a Markov kernel `P`
on `[Nonempty X] [MeasurableSpace X] [MeasurableEq X]` satisfying geometric Foster–Lyapunov drift
`∫ V ∂(P x) ≤ γhat * V x + K` (`0 ≤ γhat < 1`, `0 ≤ K`) and small-set Doeblin minorization on
`{x | V x ≤ R}` (`R > 2 * K / (1 - γhat)`, `0 < α`), there exist `β_star > 0`, a unique invariant
probability measure `μ_π`, `C > 0`, and `κ ∈ (0, 1)` such that for all `x : X` and `n ≥ 1`,
`W₁((P ^ n) x, μ_π) ≤ C * κ ^ n * W₁(P x, μ_π)` in the Hairer–Mattingly metric
`HairerMattinglySpace X V β_star` (and `W₁((P ^ n) x, μ_π) ≤ κ ^ n * W₁(δ_x, μ_π)` for all
`n : ℕ`). -/
theorem harris_ergodic_wasserstein_contraction {X : Type*} [Nonempty X] [MeasurableSpace X]
    [MeasurableEq X] {P : Kernel X X} [IsMarkovKernel P]
    {V : X → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γhat K R α : ℝ} {ν : Measure X}
    (hγ0 : 0 ≤ γhat) (hγ1 : γhat < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γhat) < R)
    (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (P x) ∧ ∫ y, V y ∂(P x) ≤ γhat * V x + K)
    (hmin : ProbabilityTheory.IsSmallSetDoeblinMinorized P {x | V x ≤ R} α ν) :
    ∃ β_star > 0, ∃ μ_π : Measure X,
      IsProbabilityMeasure μ_π ∧ P.Invariant μ_π ∧
      (∀ μ' : Measure X, IsProbabilityMeasure μ' → P.Invariant μ' → μ' = μ_π) ∧
      ∃ C > 0, ∃ κ ∈ Ioo (0 : ℝ) 1,
        (∀ (x : X) (n : ℕ), 1 ≤ n →
          (TauCeti.wassersteinEDist 1
              (toHairerMattinglyMeasure V β_star ((P ^ n) x))
              (toHairerMattinglyMeasure V β_star μ_π)).toReal ≤
            C * κ ^ n *
              (TauCeti.wassersteinEDist 1
                  (toHairerMattinglyMeasure V β_star (P x))
                  (toHairerMattinglyMeasure V β_star μ_π)).toReal) ∧
        (∀ (x : X) (n : ℕ),
          (TauCeti.wassersteinEDist 1
              (toHairerMattinglyMeasure V β_star ((P ^ n) x))
              (toHairerMattinglyMeasure V β_star μ_π)).toReal ≤
            κ ^ n *
              (TauCeti.wassersteinEDist 1
                  (toHairerMattinglyMeasure V β_star (Measure.dirac x))
                  (toHairerMattinglyMeasure V β_star μ_π)).toReal) := by
  obtain ⟨β_star, hβ_pos, κ, ⟨hκ0, hκ1⟩, hcontr⟩ :=
    ProbabilityTheory.weightedTVDist_comp_contraction_of_drift_minorization
      hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  obtain ⟨μ_π, ⟨hμ_prob, hμ_inv⟩, hμ_uniq⟩ :=
    ProbabilityTheory.existsUnique_invariant_of_drift_minorization
      hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  have hV_μπ : Integrable V μ_π :=
    (ProbabilityTheory.integrable_and_integral_le_of_drift_invariant
      hV hV0 hγ1 hK0 hdrift hμ_inv).1
  have hpow_comp : ∀ (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      Integrable V μ₁ → Integrable V μ₂ → ∀ m : ℕ,
      ProbabilityTheory.weightedTVDist (fun y ↦ 1 + β_star * V y)
          ((P ^ m : Kernel X X) ∘ₘ μ₁) ((P ^ m : Kernel X X) ∘ₘ μ₂) ≤
        κ ^ m * ProbabilityTheory.weightedTVDist (fun y ↦ 1 + β_star * V y) μ₁ μ₂ := by
    intro μ₁ μ₂ _ _ hV1 hV2 m
    induction m with
    | zero =>
      rw [pow_zero, Kernel.one_def, Measure.id_comp, Measure.id_comp, pow_zero, one_mul]
    | succ m ihm =>
      have hsucc (ρ : Measure X) :
          (P ^ (m + 1) : Kernel X X) ∘ₘ ρ = P ∘ₘ ((P ^ m : Kernel X X) ∘ₘ ρ) := by
        rw [pow_succ']
        change (P ∘ₖ (P ^ m)) ∘ₘ ρ = P ∘ₘ ((P ^ m) ∘ₘ ρ)
        rw [← Measure.comp_assoc]
      have hint_pow : ∀ k : ℕ, ∀ (ρ : Measure X) [IsFiniteMeasure ρ], Integrable V ρ →
          Integrable V ((P ^ k : Kernel X X) ∘ₘ ρ) := by
        intro k
        induction k with
        | zero =>
          intro ρ _ hVρ
          rw [pow_zero, Kernel.one_def, Measure.id_comp]
          exact hVρ
        | succ k ihk =>
          intro ρ _ hVρ
          have hk : (P ^ (k + 1) : Kernel X X) ∘ₘ ρ = P ∘ₘ ((P ^ k : Kernel X X) ∘ₘ ρ) := by
            rw [pow_succ']
            change (P ∘ₖ (P ^ k)) ∘ₘ ρ = P ∘ₘ ((P ^ k) ∘ₘ ρ)
            rw [← Measure.comp_assoc]
          rw [hk]
          exact integrable_comp_of_drift_local hV hV0 hdrift (ihk ρ hVρ)
      rw [hsucc μ₁, hsucc μ₂, pow_succ]
      calc ProbabilityTheory.weightedTVDist (fun y ↦ 1 + β_star * V y)
              (P ∘ₘ ((P ^ m : Kernel X X) ∘ₘ μ₁)) (P ∘ₘ ((P ^ m : Kernel X X) ∘ₘ μ₂))
          ≤ κ * ProbabilityTheory.weightedTVDist (fun y ↦ 1 + β_star * V y)
              ((P ^ m : Kernel X X) ∘ₘ μ₁) ((P ^ m : Kernel X X) ∘ₘ μ₂) :=
            hcontr _ _ (hint_pow m μ₁ hV1) (hint_pow m μ₂ hV2)
        _ ≤ κ * (κ ^ m * ProbabilityTheory.weightedTVDist (fun y ↦ 1 + β_star * V y) μ₁ μ₂) :=
            mul_le_mul_of_nonneg_left ihm hκ0.le
        _ = κ ^ m * κ * ProbabilityTheory.weightedTVDist (fun y ↦ 1 + β_star * V y) μ₁ μ₂ := by
            ring
  refine ⟨β_star, hβ_pos, μ_π, hμ_prob, hμ_inv, fun μ' h1 h2 ↦ hμ_uniq μ' ⟨h1, h2⟩,
    κ⁻¹, inv_pos.mpr hκ0, κ, ⟨hκ0, hκ1⟩, ?_, ?_⟩
  · intro x n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hVm1 : Integrable V ((P ^ (m + 1)) x) :=
      (integrable_and_integral_pow_of_drift hV hV0 hγ0 hγ1 hK0 hdrift x (m + 1)).1
    have hV1 : Integrable V (P x) := (hdrift x).1
    rw [toReal_wassersteinEDist_hairerMattingly_eq_weightedTVDist hV hV0 hβ_pos hVm1 hV_μπ,
      toReal_wassersteinEDist_hairerMattingly_eq_weightedTVDist hV hV0 hβ_pos hV1 hV_μπ]
    have hstep : (P ^ (m + 1)) x = (P ^ m : Kernel X X) ∘ₘ (P x) := by
      rw [pow_succ]
      change ((P ^ m : Kernel X X) ∘ₖ P) x = (P ^ m : Kernel X X) ∘ₘ (P x)
      exact Kernel.comp_apply (P ^ m) P x
    have hinv_m : (P ^ m : Kernel X X) ∘ₘ μ_π = μ_π := hμ_inv.pow_comp m
    have hbound := hpow_comp (P x) μ_π hV1 hV_μπ m
    rw [← hstep, hinv_m] at hbound
    have hκ_eq : κ ^ m = κ⁻¹ * κ ^ (m + 1) := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hκ0.ne', one_mul]
    rwa [hκ_eq] at hbound
  · intro x n
    have hVn : Integrable V ((P ^ n) x) :=
      (integrable_and_integral_pow_of_drift hV hV0 hγ0 hγ1 hK0 hdrift x n).1
    have hVdir : Integrable V (Measure.dirac x) :=
      integrable_dirac' hV.stronglyMeasurable (by simp)
    rw [toReal_wassersteinEDist_hairerMattingly_eq_weightedTVDist hV hV0 hβ_pos hVn hV_μπ,
      toReal_wassersteinEDist_hairerMattingly_eq_weightedTVDist hV hV0 hβ_pos hVdir hV_μπ]
    have hdir_eq : (P ^ n) x = (P ^ n : Kernel X X) ∘ₘ Measure.dirac x :=
      (Measure.dirac_bind (P ^ n).measurable x).symm
    have hinv_n : (P ^ n : Kernel X X) ∘ₘ μ_π = μ_π := hμ_inv.pow_comp n
    have hbound := hpow_comp (Measure.dirac x) μ_π hVdir hV_μπ n
    rwa [← hdir_eq, hinv_n] at hbound

end HairerMattinglyWasserstein

/-! ### 4. Concrete Non-Vacuity Witnesses on `ℝ` -/

section ConcreteWitnesses

/-- **Concrete non-vacuity witness for `HasExponentialLyapunov` on `ℝ`**: the Gaussian AR(1)
Markov kernel `P x = gaussianReal (x / 2) (1 / 4)` satisfies
`HasExponentialLyapunov P (1 / 2) (1 / 4) √2`. -/
theorem exists_hasExponentialLyapunov_gaussianAR1_real :
    ∃ (P : Kernel ℝ ℝ) (αhat β C : ℝ),
      IsMarkovKernel P ∧ HasExponentialLyapunov P αhat β C := by
  let P : Kernel ℝ ℝ :=
    ⟨fun x ↦ gaussianReal (x / 2) (1 / 4 : ℝ≥0),
      measurable_gaussianReal.comp ((measurable_id.div_const 2).prodMk measurable_const)⟩
  have hP_markov : IsMarkovKernel P :=
    ⟨fun x ↦ by change IsProbabilityMeasure (gaussianReal (x / 2) (1 / 4 : ℝ≥0)); infer_instance⟩
  refine ⟨P, 1 / 2, 1 / 4, √2, hP_markov, by norm_num, by norm_num, by norm_num,
    Real.sqrt_pos.mpr zero_lt_two, fun x ↦ ?_⟩
  have hmap : P x = (gaussianReal 0 1).map (fun z : ℝ ↦ x / 2 + (1 / 2 : ℝ) * z) := by
    change gaussianReal (x / 2) (1 / 4 : ℝ≥0) = _
    rw [show (fun z : ℝ ↦ x / 2 + (1 / 2 : ℝ) * z) =
        (fun w : ℝ ↦ x / 2 + w) ∘ (fun z : ℝ ↦ (1 / 2 : ℝ) * z) from rfl,
      ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; norm_num
  have hmeas : Measurable (fun z : ℝ ↦ x / 2 + (1 / 2 : ℝ) * z) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hbound : ∀ z : ℝ,
      expLyapunovWeight (1 / 2) (x / 2 + (1 / 2 : ℝ) * z) ≤
        Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * dist z 0 ^ 2) := fun z ↦ by
    rw [expLyapunovWeight_apply, ← Real.exp_add, Real.exp_le_exp]
    simp only [Real.norm_eq_abs, sq_abs, Real.dist_eq, sub_zero]
    nlinarith [sq_nonneg (x - z)]
  have hbase := InformationTheory.integrable_exp_quarter_dist_sq_gaussianReal_zero_one
  have hdom_int : Integrable
      (fun z : ℝ ↦ Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * dist z 0 ^ 2))
      (gaussianReal 0 1) :=
    hbase.const_mul _
  have hint_comp : Integrable (fun z : ℝ ↦ expLyapunovWeight (1 / 2) (x / 2 + (1 / 2 : ℝ) * z))
      (gaussianReal 0 1) :=
    hdom_int.mono' ((measurable_expLyapunovWeight (1 / 2)).comp hmeas).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (expLyapunovWeight_pos _ _).le]
        exact hbound z)
  rw [hmap]
  refine ⟨(integrable_map_measure (measurable_expLyapunovWeight _).aestronglyMeasurable
    hmeas.aemeasurable).mpr hint_comp, ?_⟩
  rw [integral_map hmeas.aemeasurable (measurable_expLyapunovWeight _).aestronglyMeasurable]
  calc ∫ z, expLyapunovWeight (1 / 2) (x / 2 + (1 / 2 : ℝ) * z) ∂gaussianReal 0 1
      ≤ ∫ z, Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp ((1 / 4 : ℝ) * dist z 0 ^ 2)
          ∂gaussianReal 0 1 := integral_mono hint_comp hdom_int hbound
    _ = Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) *
          ∫ z, Real.exp ((1 / 4 : ℝ) * dist z 0 ^ 2) ∂gaussianReal 0 1 :=
        integral_const_mul _ _
    _ = √2 * Real.exp ((1 / 4 : ℝ) * ‖x‖ ^ 2) := by
        rw [InformationTheory.integral_exp_quarter_dist_sq_gaussianReal_zero_one, mul_comm]

/-- **Concrete non-vacuity witness for `harris_ergodic_wasserstein_contraction` on `ℝ`**: the
reset mixture kernel `P x = (1 / 2) δ_x + (1 / 2) gaussianReal 0 1` with `V x = |x|` satisfies
geometric Foster–Lyapunov drift and small-set minorization, yielding a unique stationary law and
Hairer–Mattingly Wasserstein contraction. -/
theorem exists_harris_ergodic_wasserstein_contraction_real :
    ∃ (P : Kernel ℝ ℝ) (V : ℝ → ℝ) (β_star : ℝ) (μ_π : Measure ℝ),
      IsMarkovKernel P ∧ Measurable V ∧ (∀ x, 0 ≤ V x) ∧ 0 < β_star ∧
      IsProbabilityMeasure μ_π ∧ P.Invariant μ_π ∧
      ∃ C > 0, ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (x : ℝ) (n : ℕ), 1 ≤ n →
        (TauCeti.wassersteinEDist 1
            (toHairerMattinglyMeasure V β_star ((P ^ n) x))
            (toHairerMattinglyMeasure V β_star μ_π)).toReal ≤
          C * κ ^ n *
            (TauCeti.wassersteinEDist 1
                (toHairerMattinglyMeasure V β_star (P x))
                (toHairerMattinglyMeasure V β_star μ_π)).toReal := by
  let ν : Measure ℝ := gaussianReal 0 1
  let P : Kernel ℝ ℝ := ProbabilityTheory.resetMixtureKernel (1 / 2) ν
  let V : ℝ → ℝ := fun x ↦ |x|
  have hP : IsMarkovKernel P :=
    ProbabilityTheory.isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) ν
  have hV : Measurable V := continuous_abs.measurable
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ abs_nonneg x
  have hVν : Integrable V ν := by
    have hbd : ∀ x : ℝ, |x| ≤ Real.exp ((1 / 4 : ℝ) * dist x 0 ^ 2) := fun x ↦ by
      simp only [Real.dist_eq, sub_zero]
      calc |x| ≤ (1 / 4 : ℝ) * |x| ^ 2 + 1 := by
            nlinarith [sq_nonneg (|x| - 2), sq_abs x]
        _ ≤ Real.exp ((1 / 4 : ℝ) * |x| ^ 2) := Real.add_one_le_exp _
    exact InformationTheory.integrable_exp_quarter_dist_sq_gaussianReal_zero_one.mono'
      hV.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hV0 x)]
        exact hbd x)
  let K : ℝ := (1 / 2 : ℝ) * ∫ y, V y ∂ν
  have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (integral_nonneg hV0)
  have hdrift : ∀ x : ℝ, Integrable V (P x) ∧ ∫ y, V y ∂(P x) ≤ (1 / 2 : ℝ) * V x + K := by
    intro x
    have hp1 : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by norm_num
    have hPx : P x = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x +
        ENNReal.ofReal (1 / 2 : ℝ) • ν := by
      rw [ProbabilityTheory.resetMixtureKernel_apply, hp1]
    have hdir_int : Integrable V (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x) :=
      (integrable_dirac' hV.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hν_int : Integrable V (ENNReal.ofReal (1 / 2 : ℝ) • ν) :=
      hVν.smul_measure ENNReal.ofReal_ne_top
    rw [hPx]
    refine ⟨hdir_int.add_measure hν_int, ?_⟩
    rw [integral_add_measure hdir_int hν_int, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul,
      integral_dirac' V x hV.stronglyMeasurable]
  have hR : 2 * K / (1 - (1 / 2 : ℝ)) < 4 * K + 1 := by
    have h4 : 2 * K / (1 - (1 / 2 : ℝ)) = 4 * K := by ring
    linarith
  have hmin : ProbabilityTheory.IsSmallSetDoeblinMinorized P {x | V x ≤ 4 * K + 1} (1 / 2) ν :=
    ProbabilityTheory.isSmallSetDoeblinMinorized_resetMixtureKernel (by norm_num) _ ν
  obtain ⟨β_star, hβ_pos, μ_π, hμ_prob, hμ_inv, -, C, hC, κ, hκ, hbound, -⟩ :=
    harris_ergodic_wasserstein_contraction hV hV0 (by norm_num) (by norm_num) hK0 hR
      (by norm_num) hdrift hmin
  exact ⟨P, V, β_star, μ_π, hP, hV, hV0, hβ_pos, hμ_prob, hμ_inv, C, hC, κ, hκ, hbound⟩

end ConcreteWitnesses

end Papers.arxiv_2205_12448
