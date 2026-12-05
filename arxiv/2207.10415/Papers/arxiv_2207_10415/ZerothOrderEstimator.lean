module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.StochasticOracle
public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Zeroth-Order Stochastic Gradient Estimator and Smoothing Bias–Variance Bounds

Formalization of Sections 4.5.1–4.5.2 and Appendix D.5 of `arXiv:2207.10415`
(`ExtendedLogBarriers.tex`): the one-point spherical finite-difference zeroth-order gradient
estimator, mini-batch value and gradient estimators, unbiasedness for the ball-smoothed gradient
`∇ (NonsmoothOptimization.ballSmoothedFun ν f) x`, quadratic function smoothing bias, gradient
smoothing bias, single-sample and mini-batch variance bounds, and a concrete `Fin 2` Rademacher
witness.

## Main declarations

- `Papers.«arxiv-2207.10415».uniformSphereNoiseMeasure`,
  `Papers.«arxiv-2207.10415».zerothOrderSingleGrad`,
  `Papers.«arxiv-2207.10415».zerothOrderGradEst`,
  `Papers.«arxiv-2207.10415».zerothOrderValEst`,
  `Papers.«arxiv-2207.10415».zerothOrderStochasticOracle`
- `Papers.«arxiv-2207.10415».memLp_two_zerothOrderSingleGrad`,
  `Papers.«arxiv-2207.10415».integrable_zerothOrderSingleGrad`,
  `Papers.«arxiv-2207.10415».integral_zerothOrderSingleGrad_eq`,
  `Papers.«arxiv-2207.10415».integral_zerothOrderGradEst_eq`,
  `Papers.«arxiv-2207.10415».integral_zerothOrderValEst_eq`,
  `Papers.«arxiv-2207.10415».integral_sq_zerothOrderValEst_sub_le`
- `Papers.«arxiv-2207.10415».abs_ballSmoothedFun_sub_le_sq`,
  `Papers.«arxiv-2207.10415».abs_ballSmoothedFun_sub_le_sq_weak`,
  `Papers.«arxiv-2207.10415».gradient_ballSmoothedFun_eq_integral_gradient`,
  `Papers.«arxiv-2207.10415».norm_gradient_ballSmoothedFun_sub_le`
- `Papers.«arxiv-2207.10415».integral_norm_sq_zerothOrderSingleGrad_sub_le`,
  `Papers.«arxiv-2207.10415».integral_norm_sq_zerothOrderGradEst_sub_le`,
  `Papers.«arxiv-2207.10415».exists_rademacher_zerothOrderOracle_witness`

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{def:smoothed}`, `\label{alg:oracle}`,
  `\label{eq:gradient_estimator}`, L992–1040): `uniformSphereNoiseMeasure`,
  `zerothOrderSingleGrad`, `zerothOrderGradEst`, `zerothOrderValEst`,
  `zerothOrderStochasticOracle`.
- `ExtendedLogBarriers.tex` (`\label{lemma:G}`, L1043–1054): `integral_zerothOrderSingleGrad_eq`,
  `integral_zerothOrderGradEst_eq`.
- `ExtendedLogBarriers.tex` (`\label{lemma:zero-order-bias-var}`, `\label{eq:bias}`, L1057–1065):
  `abs_ballSmoothedFun_sub_le_sq`, `abs_ballSmoothedFun_sub_le_sq_weak`,
  `integral_sq_zerothOrderValEst_sub_le`, `gradient_ballSmoothedFun_eq_integral_gradient`,
  `norm_gradient_ballSmoothedFun_sub_le`.
- `ExtendedLogBarriers.tex` (`\label{eq:variance}`, `\label{Appendix:zero-order-estimator}`,
  L1066–1093, L1805–1843): `integral_norm_sq_zerothOrderSingleGrad_sub_le`,
  `integral_norm_sq_zerothOrderGradEst_sub_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Module Optimization ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Zeroth-Order Spherical Estimator Definitions -/

section Definitions

/-- Product probability measure sampling a uniform unit-sphere direction and additive noise. -/
noncomputable def uniformSphereNoiseMeasure (d : ℕ) {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    (μNoise : Measure ΩNoise) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod μNoise

/-- Definitional unfolding of `uniformSphereNoiseMeasure`. -/
theorem uniformSphereNoiseMeasure_def (d : ℕ) {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    (μNoise : Measure ΩNoise) :
    uniformSphereNoiseMeasure d μNoise =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod μNoise := rfl

private lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, NeZero.pos d⟩) h
    simp at h0⟩⟩

/-- `uniformSphereNoiseMeasure d μNoise` is a probability measure whenever `d ≠ 0` and
`μNoise` is a probability measure. -/
instance instIsProbabilityMeasureUniformSphereNoiseMeasure (d : ℕ) [NeZero d]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] (μNoise : Measure ΩNoise)
    [IsProbabilityMeasure μNoise] :
    IsProbabilityMeasure (uniformSphereNoiseMeasure d μNoise) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  rw [uniformSphereNoiseMeasure_def]; infer_instance

/-- Single-sample one-point spherical finite-difference gradient estimator with two-evaluation
additive noise. -/
noncomputable def zerothOrderSingleGrad {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξPlus ξMinus : ΩNoise → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / ν) •
    (((f (x + ν • (p.1 : EuclideanSpace ℝ (Fin d))) + ξPlus p.2) -
      (f x + ξMinus p.2)) • (p.1 : EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `zerothOrderSingleGrad`. -/
theorem zerothOrderSingleGrad_def {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξPlus ξMinus : ΩNoise → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    zerothOrderSingleGrad f ξPlus ξMinus ν x = fun p ↦
      ((d : ℝ) / ν) •
        (((f (x + ν • (p.1 : EuclideanSpace ℝ (Fin d))) + ξPlus p.2) -
          (f x + ξMinus p.2)) • (p.1 : EuclideanSpace ℝ (Fin d))) := rfl

@[simp, grind =]
theorem zerothOrderSingleGrad_apply {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξPlus ξMinus : ΩNoise → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    zerothOrderSingleGrad f ξPlus ξMinus ν x p =
      ((d : ℝ) / ν) •
        (((f (x + ν • (p.1 : EuclideanSpace ℝ (Fin d))) + ξPlus p.2) -
          (f x + ξMinus p.2)) • (p.1 : EuclideanSpace ℝ (Fin d))) := rfl

/-- Mini-batch zeroth-order gradient estimator averaged over `n` spherical-noise samples. -/
noncomputable def zerothOrderGradEst {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξPlus ξMinus : ΩNoise → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (ω : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    EuclideanSpace ℝ (Fin d) :=
  batchAvgVec (zerothOrderSingleGrad f ξPlus ξMinus ν x) n ω

/-- Definitional unfolding of `zerothOrderGradEst`. -/
theorem zerothOrderGradEst_def {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξPlus ξMinus : ΩNoise → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    zerothOrderGradEst f ξPlus ξMinus ν x n =
      batchAvgVec (zerothOrderSingleGrad f ξPlus ξMinus ν x) n := rfl

@[simp, grind =]
theorem zerothOrderGradEst_apply {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξPlus ξMinus : ΩNoise → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (ω : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    zerothOrderGradEst f ξPlus ξMinus ν x n ω =
      batchAvgVec (zerothOrderSingleGrad f ξPlus ξMinus ν x) n ω := rfl

/-- Mini-batch zeroth-order noisy value estimator averaged over `n` samples. -/
noncomputable def zerothOrderValEst {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξMinus : ΩNoise → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (ω : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) : ℝ :=
  batchAvgScalar (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
    f x + ξMinus p.2) n ω

/-- Definitional unfolding of `zerothOrderValEst`. -/
theorem zerothOrderValEst_def {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξMinus : ΩNoise → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    zerothOrderValEst f ξMinus x n =
      batchAvgScalar (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        f x + ξMinus p.2) n := rfl

@[simp, grind =]
theorem zerothOrderValEst_apply {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξMinus : ΩNoise → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (ω : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    zerothOrderValEst f ξMinus x n ω =
      batchAvgScalar (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        f x + ξMinus p.2) n ω := rfl

/-- First-order `StochasticOracle` induced by the zeroth-order finite-difference gradient and
value estimators on a constrained optimization problem `P`. -/
noncomputable def zerothOrderStochasticOracle {d m : ℕ} {ΩNoise : Type*}
    (P : BarrierProgram d m) (ξObjPlus ξObjMinus : ΩNoise → ℝ)
    (ξConPlus ξConMinus : Fin m → ΩNoise → ℝ) (ν : ℝ) :
    StochasticOracle d m (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) where
  valObj x p := P.obj x + ξObjMinus p.2
  valCon i x p := P.con i x + ξConMinus i p.2
  gradObj x p := zerothOrderSingleGrad P.obj ξObjPlus ξObjMinus ν x p
  gradCon i x p := zerothOrderSingleGrad (P.con i) (ξConPlus i) (ξConMinus i) ν x p

@[simp]
theorem zerothOrderStochasticOracle_valObj {d m : ℕ} {ΩNoise : Type*}
    (P : BarrierProgram d m) (ξObjPlus ξObjMinus : ΩNoise → ℝ)
    (ξConPlus ξConMinus : Fin m → ΩNoise → ℝ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    (zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν).valObj x p =
      P.obj x + ξObjMinus p.2 := rfl

@[simp]
theorem zerothOrderStochasticOracle_valCon {d m : ℕ} {ΩNoise : Type*}
    (P : BarrierProgram d m) (ξObjPlus ξObjMinus : ΩNoise → ℝ)
    (ξConPlus ξConMinus : Fin m → ΩNoise → ℝ) (ν : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    (zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν).valCon i x p =
      P.con i x + ξConMinus i p.2 := rfl

@[simp]
theorem zerothOrderStochasticOracle_gradObj {d m : ℕ} {ΩNoise : Type*}
    (P : BarrierProgram d m) (ξObjPlus ξObjMinus : ΩNoise → ℝ)
    (ξConPlus ξConMinus : Fin m → ΩNoise → ℝ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    (zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν).gradObj x p =
      zerothOrderSingleGrad P.obj ξObjPlus ξObjMinus ν x p := rfl

@[simp]
theorem zerothOrderStochasticOracle_gradCon {d m : ℕ} {ΩNoise : Type*}
    (P : BarrierProgram d m) (ξObjPlus ξObjMinus : ΩNoise → ℝ)
    (ξConPlus ξConMinus : Fin m → ΩNoise → ℝ) (ν : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    (zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν).gradCon i x p =
      zerothOrderSingleGrad (P.con i) (ξConPlus i) (ξConMinus i) ν x p := rfl

@[simp]
theorem batchAvgScalar_zerothOrderStochasticOracle_valObj {d m : ℕ} {ΩNoise : Type*}
    (P : BarrierProgram d m) (ξObjPlus ξObjMinus : ΩNoise → ℝ)
    (ξConPlus ξConMinus : Fin m → ΩNoise → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    batchAvgScalar
        ((zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν).valObj x) n =
      zerothOrderValEst P.obj ξObjMinus x n := rfl

@[simp]
theorem batchAvgScalar_zerothOrderStochasticOracle_valCon {d m : ℕ} {ΩNoise : Type*}
    (P : BarrierProgram d m) (ξObjPlus ξObjMinus : ΩNoise → ℝ)
    (ξConPlus ξConMinus : Fin m → ΩNoise → ℝ) (ν : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    batchAvgScalar
        ((zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν).valCon i x) n =
      zerothOrderValEst (P.con i) (ξConMinus i) x n := rfl

@[simp]
theorem batchAvgVec_zerothOrderStochasticOracle_gradObj {d m : ℕ} {ΩNoise : Type*}
    (P : BarrierProgram d m) (ξObjPlus ξObjMinus : ΩNoise → ℝ)
    (ξConPlus ξConMinus : Fin m → ΩNoise → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    batchAvgVec
        ((zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν).gradObj x) n =
      zerothOrderGradEst P.obj ξObjPlus ξObjMinus ν x n := rfl

@[simp]
theorem batchAvgVec_zerothOrderStochasticOracle_gradCon {d m : ℕ} {ΩNoise : Type*}
    (P : BarrierProgram d m) (ξObjPlus ξObjMinus : ΩNoise → ℝ)
    (ξConPlus ξConMinus : Fin m → ΩNoise → ℝ) (ν : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    batchAvgVec
        ((zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν).gradCon i x) n =
      zerothOrderGradEst (P.con i) (ξConPlus i) (ξConMinus i) ν x n := rfl

end Definitions

/-! ### 2. Integrability and Unbiasedness for the Smoothed Gradient -/

section Unbiasedness

private lemma uniformSphereNoiseMeasure_eq_zero_of_zero {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    (μNoise : Measure ΩNoise) : uniformSphereNoiseMeasure 0 μNoise = 0 := by
  have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 × ΩNoise) :=
    ⟨fun p ↦ by
      have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin 0))‖ = 1 := norm_eq_of_mem_sphere p.1
      have h0 : (p.1 : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
      simp [h0] at h1⟩
  exact Subsingleton.elim _ _

private lemma continuous_euclid_shift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ν : ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ x + ν • u) := by
  fun_prop

private lemma continuous_sphereDiffTerm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((d : ℝ) / ν) • ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
        (s : EuclideanSpace ℝ (Fin d)))) := by
  fun_prop

private lemma sphereDiffTerm_bound {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖((d : ℝ) / ν) • ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
        (s : EuclideanSpace ℝ (Fin d)))‖ ≤ C := by
  have hg_cont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
      ((d : ℝ) / ν) • ((f (x + ν • u) - f x) • u)) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    |>.exists_bound_of_continuousOn hg_cont.continuousOn
  exact ⟨C, fun s ↦ hC (s : EuclideanSpace ℝ (Fin d)) s.2⟩

private lemma memLp_two_sphereDiffTerm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ((d : ℝ) / ν) • ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
          (s : EuclideanSpace ℝ (Fin d))))
      2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨C, hC⟩ := sphereDiffTerm_bound hf ν x
  exact MemLp.of_bound (continuous_sphereDiffTerm hf ν x).aestronglyMeasurable C
    (Eventually.of_forall hC)

private lemma memLp_two_prodDetTerm {d : ℕ} {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    {μNoise : Measure ΩNoise} [IsFiniteMeasure μNoise]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        ((d : ℝ) / ν) • ((f (x + ν • (p.1 : EuclideanSpace ℝ (Fin d))) - f x) •
          (p.1 : EuclideanSpace ℝ (Fin d))))
      2 (uniformSphereNoiseMeasure d μNoise) := by
  have hfin : IsFiniteMeasure (uniformSphereNoiseMeasure d μNoise) := by
    rw [uniformSphereNoiseMeasure_def]; infer_instance
  obtain ⟨C, hC⟩ := sphereDiffTerm_bound hf ν x
  exact MemLp.of_bound
    ((continuous_sphereDiffTerm hf ν x).measurable.comp measurable_fst).aestronglyMeasurable C
    (Eventually.of_forall fun p ↦ hC p.1)

private lemma aestronglyMeasurable_noiseTerm {d : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsFiniteMeasure μNoise]
    {ξPlus ξMinus : ΩNoise → ℝ} (hξPlus : AEStronglyMeasurable ξPlus μNoise)
    (hξMinus : AEStronglyMeasurable ξMinus μNoise) (c : ℝ) :
    AEStronglyMeasurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        c • ((ξPlus p.2 - ξMinus p.2) • (p.1 : EuclideanSpace ℝ (Fin d))))
      (uniformSphereNoiseMeasure d μNoise) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hsnd : AEStronglyMeasurable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        ξPlus p.2 - ξMinus p.2) (uniformSphereNoiseMeasure d μNoise) := by
    rw [uniformSphereNoiseMeasure_def]
    exact (hξPlus.sub hξMinus).comp_measurePreserving measurePreserving_snd
  exact (hsnd.smul (measurable_subtype_coe.comp measurable_fst).aestronglyMeasurable).const_smul
    c

private lemma zerothOrderSingleGrad_split {d : ℕ} {ΩNoise : Type*}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξPlus ξMinus : ΩNoise → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :
    zerothOrderSingleGrad f ξPlus ξMinus ν x p =
      ((d : ℝ) / ν) • ((f (x + ν • (p.1 : EuclideanSpace ℝ (Fin d))) - f x) •
        (p.1 : EuclideanSpace ℝ (Fin d))) +
      ((d : ℝ) / ν) • ((ξPlus p.2 - ξMinus p.2) •
        (p.1 : EuclideanSpace ℝ (Fin d))) := by
  have h1 : (f (x + ν • (p.1 : EuclideanSpace ℝ (Fin d))) + ξPlus p.2) -
      (f x + ξMinus p.2) =
      (f (x + ν • (p.1 : EuclideanSpace ℝ (Fin d))) - f x) + (ξPlus p.2 - ξMinus p.2) := by
    ring
  rw [zerothOrderSingleGrad_apply, h1, add_smul, smul_add]

private lemma integral_sphereDiffTerm_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {ν : ℝ} (hν : 0 < ν)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((d : ℝ) / ν) • ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
          (s : EuclideanSpace ℝ (Fin d)))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x := by
  have hterm1_int : Integrable (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      f (x + ν • (s : EuclideanSpace ℝ (Fin d))) • (s : EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + ν • u) • u) := by
      fun_prop
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      |>.exists_bound_of_continuousOn hcont.continuousOn
    have hcont_s : Continuous fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        f (x + ν • (s : EuclideanSpace ℝ (Fin d))) • (s : EuclideanSpace ℝ (Fin d)) := by
      fun_prop
    exact Integrable.of_bound hcont_s.aestronglyMeasurable
      C (Eventually.of_forall fun s ↦ hC (s : EuclideanSpace ℝ (Fin d)) s.2)
  have hterm2_int : Integrable (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      f x • (s : EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    ((memLp_coe_uniformSphereMeasure 1).integrable le_rfl).smul (f x)
  have hsub : (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
        (s : EuclideanSpace ℝ (Fin d))) =
      fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        f (x + ν • (s : EuclideanSpace ℝ (Fin d))) • (s : EuclideanSpace ℝ (Fin d)) -
          f x • (s : EuclideanSpace ℝ (Fin d)) := by ext s; rw [sub_smul]
  rw [integral_smul, hsub, integral_sub hterm1_int hterm2_int, integral_smul,
    TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero, sub_zero,
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hf hν x,
    finrank_euclideanSpace_fin]

/-- Square-integrability of the single-sample zeroth-order gradient estimator under
`uniformSphereNoiseMeasure d μNoise`. -/
theorem memLp_two_zerothOrderSingleGrad {d : ℕ} {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    {μNoise : Measure ΩNoise} [IsFiniteMeasure μNoise]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ξPlus ξMinus : ΩNoise → ℝ}
    (hf : Continuous f) (hξPlus : MemLp ξPlus 2 μNoise) (hξMinus : MemLp ξMinus 2 μNoise)
    (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (zerothOrderSingleGrad f ξPlus ξMinus ν x) 2 (uniformSphereNoiseMeasure d μNoise) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [uniformSphereNoiseMeasure_eq_zero_of_zero μNoise]
    exact MemLp.of_bound (aestronglyMeasurable_zero_measure _) 0 (by simp)
  · have : NeZero d := ⟨hd⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
    have hnoise_sc : MemLp (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        ((d : ℝ) / ν) * (ξPlus p.2 - ξMinus p.2)) 2 (uniformSphereNoiseMeasure d μNoise) := by
      rw [uniformSphereNoiseMeasure_def]
      exact ((hξPlus.sub hξMinus).comp_measurePreserving measurePreserving_snd).const_mul _
    have hnoise := hnoise_sc.mono
      (aestronglyMeasurable_noiseTerm (d := d) hξPlus.aestronglyMeasurable
        hξMinus.aestronglyMeasurable ((d : ℝ) / ν))
      (Eventually.of_forall fun p ↦ by
        simp only [norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_eq_abs, abs_mul,
          le_rfl])
    have heq : zerothOrderSingleGrad f ξPlus ξMinus ν x = _ + _ :=
      funext fun p ↦ zerothOrderSingleGrad_split f ξPlus ξMinus ν x p
    rw [heq]
    exact (memLp_two_prodDetTerm hf ν x).add hnoise

/-- Integrability of the single-sample zeroth-order gradient estimator under
`uniformSphereNoiseMeasure d μNoise`. -/
theorem integrable_zerothOrderSingleGrad {d : ℕ} {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    {μNoise : Measure ΩNoise} [IsFiniteMeasure μNoise]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ξPlus ξMinus : ΩNoise → ℝ}
    (hf : Continuous f) (hξPlus : Integrable ξPlus μNoise) (hξMinus : Integrable ξMinus μNoise)
    (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (zerothOrderSingleGrad f ξPlus ξMinus ν x)
      (uniformSphereNoiseMeasure d μNoise) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [uniformSphereNoiseMeasure_eq_zero_of_zero μNoise]
    exact integrable_zero_measure
  · have : NeZero d := ⟨hd⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
    have hnoise_sc : Integrable
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
          ((d : ℝ) / ν) * (ξPlus p.2 - ξMinus p.2)) (uniformSphereNoiseMeasure d μNoise) := by
      rw [uniformSphereNoiseMeasure_def]
      exact (measurePreserving_snd.integrable_comp_of_integrable (hξPlus.sub hξMinus)).const_mul _
    have hnoise := hnoise_sc.mono
      (aestronglyMeasurable_noiseTerm (d := d) hξPlus.aestronglyMeasurable
        hξMinus.aestronglyMeasurable ((d : ℝ) / ν))
      (Eventually.of_forall fun p ↦ by
        simp only [norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_eq_abs, abs_mul,
          le_rfl])
    have heq : zerothOrderSingleGrad f ξPlus ξMinus ν x = _ + _ :=
      funext fun p ↦ zerothOrderSingleGrad_split f ξPlus ξMinus ν x p
    rw [heq]
    have : IsFiniteMeasure (uniformSphereNoiseMeasure d μNoise) := by
      rw [uniformSphereNoiseMeasure_def]; infer_instance
    exact ((memLp_two_prodDetTerm hf ν x).integrable one_le_two).add hnoise

/-- Exact unbiasedness of the single-sample zeroth-order gradient estimator for the gradient of
`NonsmoothOptimization.ballSmoothedFun ν f`. -/
theorem integral_zerothOrderSingleGrad_eq {d : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ξPlus ξMinus : ΩNoise → ℝ} {ν : ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hν : 0 < ν)
    (hξPlus : Integrable ξPlus μNoise) (hξPlus_mean : ∫ ω, ξPlus ω ∂μNoise = 0)
    (hξMinus : Integrable ξMinus μNoise) (hξMinus_mean : ∫ ω, ξMinus ω ∂μNoise = 0) :
    ∫ p, zerothOrderSingleGrad f ξPlus ξMinus ν x p ∂(uniformSphereNoiseMeasure d μNoise) =
      ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hint := integrable_zerothOrderSingleGrad hf hξPlus hξMinus ν x
  rw [uniformSphereNoiseMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  have hinner : ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ ω, zerothOrderSingleGrad f ξPlus ξMinus ν x (s, ω) ∂μNoise) =
        ((d : ℝ) / ν) • ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
          (s : EuclideanSpace ℝ (Fin d))) := fun s ↦ by
    have hsplit : (fun ω ↦ zerothOrderSingleGrad f ξPlus ξMinus ν x (s, ω)) =
        fun ω ↦ ((d : ℝ) / ν) • ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
          (s : EuclideanSpace ℝ (Fin d))) +
          (ξPlus ω - ξMinus ω) • (((d : ℝ) / ν) • (s : EuclideanSpace ℝ (Fin d))) := by
      ext ω; rw [zerothOrderSingleGrad_split, smul_comm ((d : ℝ) / ν) (ξPlus ω - ξMinus ω)]
    have hnoise_mean : ∫ ω, (ξPlus ω - ξMinus ω) ∂μNoise = 0 := by
      rw [integral_sub hξPlus hξMinus, hξPlus_mean, hξMinus_mean, sub_zero]
    have hnoise_term_int : Integrable (fun ω ↦ (ξPlus ω - ξMinus ω) •
        (((d : ℝ) / ν) • (s : EuclideanSpace ℝ (Fin d)))) μNoise :=
      (hξPlus.sub hξMinus).smul_const _
    rw [hsplit, integral_add (integrable_const _) hnoise_term_int,
      integral_const, probReal_univ, one_smul,
      integral_smul_const (f := fun ω ↦ ξPlus ω - ξMinus ω), hnoise_mean, zero_smul, add_zero]
  simp_rw [hinner]
  exact integral_sphereDiffTerm_eq hf hν x

/-- Exact unbiasedness of the mini-batch zeroth-order gradient estimator for
`∇ (NonsmoothOptimization.ballSmoothedFun ν f) x`. -/
theorem integral_zerothOrderGradEst_eq {d : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ξPlus ξMinus : ΩNoise → ℝ} {ν : ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hν : 0 < ν)
    (hξPlus : Integrable ξPlus μNoise) (hξPlus_mean : ∫ ω, ξPlus ω ∂μNoise = 0)
    (hξMinus : Integrable ξMinus μNoise) (hξMinus_mean : ∫ ω, ξMinus ω ∂μNoise = 0)
    {n : ℕ} (hn : 0 < n) :
    ∫ ω, zerothOrderGradEst f ξPlus ξMinus ν x n ω
        ∂(batchMeasure (uniformSphereNoiseMeasure d μNoise) n) =
      ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x := by
  rw [zerothOrderGradEst_def,
    integral_batchAvgVec_eq (integrable_zerothOrderSingleGrad hf hξPlus hξMinus ν x) hn,
    integral_zerothOrderSingleGrad_eq hf hν hξPlus hξPlus_mean hξMinus hξMinus_mean]

/-- Exact unbiasedness of the mini-batch zeroth-order value estimator for `f x`. -/
theorem integral_zerothOrderValEst_eq {d : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {ξMinus : ΩNoise → ℝ} (x : EuclideanSpace ℝ (Fin d))
    (hξMinus : Integrable ξMinus μNoise) (hξMinus_mean : ∫ ω, ξMinus ω ∂μNoise = 0)
    {n : ℕ} (hn : 0 < n) :
    ∫ ω, zerothOrderValEst f ξMinus x n ω
        ∂(batchMeasure (uniformSphereNoiseMeasure d μNoise) n) = f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hsingle_int : Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
      f x + ξMinus p.2) (uniformSphereNoiseMeasure d μNoise) := by
    rw [uniformSphereNoiseMeasure_def]
    exact (integrable_const _).add (measurePreserving_snd.integrable_comp_of_integrable hξMinus)
  have hsingle_mean : ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise,
      (f x + ξMinus p.2) ∂(uniformSphereNoiseMeasure d μNoise) = f x := by
    rw [uniformSphereNoiseMeasure_def] at hsingle_int ⊢
    rw [integral_prod _ hsingle_int]
    simp_rw [integral_add (integrable_const _) hξMinus, integral_const, probReal_univ, one_smul,
      hξMinus_mean, add_zero]
  rw [zerothOrderValEst_def, integral_batchAvgScalar_eq hsingle_int hn, hsingle_mean]

/-- Variance bound `σ ^ 2 / n` for the mini-batch zeroth-order value estimator. -/
theorem integral_sq_zerothOrderValEst_sub_le {d : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {ξMinus : ΩNoise → ℝ} (x : EuclideanSpace ℝ (Fin d))
    (hξMinus : MemLp ξMinus 2 μNoise) (hξMinus_mean : ∫ ω, ξMinus ω ∂μNoise = 0)
    {σ : ℝ} (hξMinus_var : ∫ ω, (ξMinus ω) ^ 2 ∂μNoise ≤ σ ^ 2) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (zerothOrderValEst f ξMinus x n ω - f x) ^ 2
        ∂(batchMeasure (uniformSphereNoiseMeasure d μNoise) n) ≤ σ ^ 2 / n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  let X : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise → ℝ := fun p ↦ f x + ξMinus p.2
  have hX_lp : MemLp X 2 (uniformSphereNoiseMeasure d μNoise) := by
    rw [uniformSphereNoiseMeasure_def]
    exact (memLp_const _).add (hξMinus.comp_measurePreserving measurePreserving_snd)
  have hX_mean : ∫ p, X p ∂(uniformSphereNoiseMeasure d μNoise) = f x := by
    have hX_int : Integrable X (uniformSphereNoiseMeasure d μNoise) := hX_lp.integrable one_le_two
    rw [uniformSphereNoiseMeasure_def] at hX_int ⊢
    rw [integral_prod _ hX_int]
    simp_rw [X, integral_add (integrable_const _) (hξMinus.integrable one_le_two),
      integral_const, probReal_univ, one_smul, hξMinus_mean, add_zero]
  have hX_var : ∫ p, (X p - ∫ p', X p' ∂(uniformSphereNoiseMeasure d μNoise)) ^ 2
      ∂(uniformSphereNoiseMeasure d μNoise) ≤ σ ^ 2 := by
    rw [hX_mean]
    have hsq_int : Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        (ξMinus p.2) ^ 2)
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod μNoise) :=
      measurePreserving_snd.integrable_comp_of_integrable
        (by simpa [Real.norm_eq_abs, sq_abs] using hξMinus.norm.integrable_sq)
    have hsub : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        (X p - f x) ^ 2) = fun p ↦ (ξMinus p.2) ^ 2 := by ext p; simp [X]
    rw [hsub, uniformSphereNoiseMeasure_def, integral_prod _ hsq_int]
    simp_rw [integral_const, probReal_univ, one_smul]; exact hξMinus_var
  simpa only [zerothOrderValEst_apply, hX_mean] using
    integral_sq_batchAvgScalar_sub_le hX_lp hn hX_var

end Unbiasedness

/-! ### 3. Function and Gradient Smoothing Bias Bounds -/

section SmoothingBias

/-- Quadratic approximation bound for ball smoothing of gradient-Lipschitz functions:
`|ballSmoothedFun ν f x - f x| ≤ ν ^ 2 * M / 2`. -/
theorem abs_ballSmoothedFun_sub_le_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ν M : ℝ}
    (hf : Continuous f) (hν : 0 ≤ ν) (hM : 0 ≤ M)
    (hsub : Metric.closedBall x ν ⊆ S) (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖∇ f y - ∇ f z‖ ≤ M * ‖y - z‖) :
    |NonsmoothOptimization.ballSmoothedFun ν f x - f x| ≤ ν ^ 2 * M / 2 := by
  let μB := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
  have : IsProbabilityMeasure μB :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hf_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + ν • u)) μB := by
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + ν • u)) :=
      hf.comp (continuous_euclid_shift x ν)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      |>.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (by filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
            with u hu
          exact hC u hu)
  have hid_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u) μB :=
    (memLp_id_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1 1).integrable le_rfl
  have hlin_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ν * ⟪∇ f x, u⟫_ℝ) μB :=
    ((innerSL ℝ (∇ f x)).integrable_comp hid_int).const_mul ν
  have hlin_zero : ∫ u : EuclideanSpace ℝ (Fin d), ν * ⟪∇ f x, u⟫_ℝ ∂μB = 0 := by
    rw [integral_const_mul, integral_inner hid_int (∇ f x),
      TauCeti.Probability.integral_id_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d))
        zero_le_one, inner_zero_right, mul_zero]
  have hdiff_eq : NonsmoothOptimization.ballSmoothedFun ν f x - f x =
      ∫ u : EuclideanSpace ℝ (Fin d), (f (x + ν • u) - f x - ν * ⟪∇ f x, u⟫_ℝ) ∂μB := by
    have h1 : (∫ u : EuclideanSpace ℝ (Fin d), f (x + ν • u) ∂μB) - f x =
        ∫ u : EuclideanSpace ℝ (Fin d), (f (x + ν • u) - f x) ∂μB := by
      rw [integral_sub hf_int (integrable_const (f x)), integral_const, probReal_univ, one_smul]
    rw [NonsmoothOptimization.ballSmoothedFun_def, h1,
      ← sub_zero (∫ u : EuclideanSpace ℝ (Fin d), (f (x + ν • u) - f x) ∂μB), ← hlin_zero]
    exact (integral_sub (hf_int.sub (integrable_const (f x))) hlin_int).symm
  rw [hdiff_eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (ν ^ 2 * M / 2)) ?_).trans_eq (by simp)
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
    with u hu
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  have hseg : ∀ t ∈ Icc 0 ν, x + t • u ∈ S := fun t ht ↦ hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hu1 ht.1).trans (by linarith [ht.2])
  have hrem := abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment hν hseg hdiff hlip
  rw [Real.norm_eq_abs]
  have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  calc |f (x + ν • u) - f x - ν * ⟪∇ f x, u⟫_ℝ| ≤ (M / 2) * ν ^ 2 * ‖u‖ ^ 2 := hrem
    _ ≤ (M / 2) * ν ^ 2 * 1 := by gcongr
    _ = ν ^ 2 * M / 2 := by ring

/-- Weak form of `abs_ballSmoothedFun_sub_le_sq`: `|ballSmoothedFun ν f x - f x| ≤ ν ^ 2 * M`. -/
theorem abs_ballSmoothedFun_sub_le_sq_weak {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ν M : ℝ}
    (hf : Continuous f) (hν : 0 ≤ ν) (hM : 0 ≤ M)
    (hsub : Metric.closedBall x ν ⊆ S) (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖∇ f y - ∇ f z‖ ≤ M * ‖y - z‖) :
    |NonsmoothOptimization.ballSmoothedFun ν f x - f x| ≤ ν ^ 2 * M := by
  have h := abs_ballSmoothedFun_sub_le_sq hf hν hM hsub hdiff hlip
  linarith [mul_nonneg (sq_nonneg ν) hM]

private lemma continuousOn_gradient_of_lipschitzOn {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (hlip : ∀ y ∈ U, ∀ z ∈ U, ‖∇ f y - ∇ f z‖ ≤ M * ‖y - z‖) :
    ContinuousOn (∇ f) U := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  let M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by positivity
  refine ⟨ε / M', div_pos hε hM', fun z hz hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖∇ f z - ∇ f y‖ ≤ M * ‖z - y‖ := hlip z hz y hy
    _ ≤ max M 0 * ‖z - y‖ := mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _)
    _ ≤ M' * ‖z - y‖ :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_right M 0]) (norm_nonneg _)
    _ < M' * (ε / M') := mul_lt_mul_of_pos_left hdist hM'
    _ = ε := mul_div_cancel₀ ε hM'.ne'

private lemma integrable_gradient_shift {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ν M : ℝ}
    (hν : 0 ≤ ν) (hsub : Metric.closedBall x ν ⊆ U)
    (hlip : ∀ y ∈ U, ∀ z ∈ U, ‖∇ f y - ∇ f z‖ ≤ M * ‖y - z‖) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ∇ f (x + ν • u))
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : IsProbabilityMeasure
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hx_mem : x ∈ U := hsub (Metric.mem_closedBall_self hν)
  have hgrad_cont : ContinuousOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ∇ f (x + ν • u))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    refine (continuousOn_gradient_of_lipschitzOn hlip).comp
      (continuous_euclid_shift x ν).continuousOn fun u hu ↦ hsub ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hν]
    have hu1 : ‖u‖ ≤ 1 := by simpa using hu
    nlinarith
  have hgrad_meas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ∇ f (x + ν • u))
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hr := hgrad_cont.aestronglyMeasurable measurableSet_closedBall
      (μ := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1)
    rwa [Measure.restrict_eq_self_of_ae_mem
      (ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1)] at hr
  refine Integrable.of_bound hgrad_meas (‖∇ f x‖ + max M 0 * ν) ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
    with u hu
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  have hnorm_u : ‖(x + ν • u) - x‖ ≤ ν := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hν]; nlinarith
  have hxu : x + ν • u ∈ U := hsub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm_u)
  calc ‖∇ f (x + ν • u)‖ ≤ ‖∇ f x‖ + ‖∇ f (x + ν • u) - ∇ f x‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (∇ f x) (∇ f (x + ν • u) - ∇ f x)
    _ ≤ ‖∇ f x‖ + M * ‖(x + ν • u) - x‖ := add_le_add le_rfl (hlip _ hxu x hx_mem)
    _ ≤ ‖∇ f x‖ + max M 0 * ‖(x + ν • u) - x‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _))
    _ ≤ ‖∇ f x‖ + max M 0 * ν :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_u (le_max_right M 0))

/-- Integral representation of the smoothed gradient when `f` is continuously differentiable with
locally Lipschitz gradient on an open neighborhood of `closedBall x ν`:
`∇ (ballSmoothedFun ν f) x = ∫ u, ∇ f (x + ν • u) ∂uniformBallMeasure 0 1`. -/
theorem gradient_ballSmoothedFun_eq_integral_gradient {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ν M : ℝ}
    (hf : Continuous f) (hν : 0 < ν) (hU : IsOpen U) (hsub : Metric.closedBall x ν ⊆ U)
    (hdiff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ U, ∀ z ∈ U, ‖∇ f y - ∇ f z‖ ≤ M * ‖y - z‖) :
    ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x =
      ∫ u, ∇ f (x + ν • u)
        ∂TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  let μB := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
  have : IsProbabilityMeasure μB :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := (isCompact_closedBall x ν).exists_thickening_subset_open hU hsub
  have hshift_mem : ∀ y ∈ Metric.ball x δ,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, y + ν • u ∈ U :=
    fun y hy u hu ↦ by
      refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨x + ν • u, ?_, ?_⟩)
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hν.le]
        have hu1 : ‖u‖ ≤ 1 := by simpa using hu
        nlinarith
      · simpa [dist_eq_norm] using hy
  have hx_mem : x ∈ U := hsub (Metric.mem_closedBall_self hν.le)
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun y u ↦ f (y + ν • u)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun y u ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ f (y + ν • u))
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μB :=
    Eventually.of_forall fun y ↦ (hf.comp (continuous_euclid_shift y ν)).aestronglyMeasurable
  have hF_int : Integrable (F x) μB := by
    have hcont : Continuous (F x) := hf.comp (continuous_euclid_shift x ν)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      |>.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (by filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
            with u hu
          exact hC u hu)
  have hgrad_int := integrable_gradient_shift hν.le hsub hlip
  have hF'_meas : AEStronglyMeasurable (F' x) μB :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable
      hgrad_int.aestronglyMeasurable
  let B : ℝ := ‖∇ f x‖ + max M 0 * (δ + ν)
  have h_bound : ∀ᵐ u ∂μB, ∀ y ∈ Metric.ball x δ, ‖F' y u‖ ≤ B := by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
      with u hu y hy
    have hyu : y + ν • u ∈ U := hshift_mem y hy u hu
    have hu1 : ‖u‖ ≤ 1 := by simpa using hu
    have hy1 : ‖y - x‖ ≤ δ := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le
    have hnorm_diff : ‖(y + ν • u) - x‖ ≤ δ + ν := by
      have htri : ‖(y - x) + ν • u‖ ≤ ‖y - x‖ + ‖ν • u‖ := norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg hν.le] at htri
      rw [show (y + ν • u) - x = (y - x) + ν • u by abel]
      linarith [mul_le_mul_of_nonneg_left hu1 hν.le]
    calc ‖F' y u‖ = ‖∇ f (y + ν • u)‖ := LinearIsometryEquiv.norm_map _ _
      _ ≤ ‖∇ f x‖ + ‖∇ f (y + ν • u) - ∇ f x‖ := by
          simpa [sub_eq_add_neg] using norm_add_le (∇ f x) (∇ f (y + ν • u) - ∇ f x)
      _ ≤ ‖∇ f x‖ + M * ‖(y + ν • u) - x‖ := add_le_add le_rfl (hlip _ hyu x hx_mem)
      _ ≤ ‖∇ f x‖ + max M 0 * ‖(y + ν • u) - x‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _))
      _ ≤ B := add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_diff (le_max_right M 0))
  have h_diff : ∀ᵐ u ∂μB, ∀ y ∈ Metric.ball x δ, HasFDerivAt (F · u) (F' y u) y := by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
      with u hu y hy
    have hfd : HasFDerivAt f (F' y u) (y + ν • u) :=
      hasGradientAt_iff_hasFDerivAt.mp (hdiff _ (hshift_mem y hy u hu)).hasGradientAt
    convert hfd.comp y ((hasFDerivAt_id y).add_const (ν • u)) using 1
    · rfl
    · ext v; simp
  have hfd_ball := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x hδ_pos)
    hF_meas hF_int hF'_meas h_bound (integrable_const B) h_diff
  have hcomm : ∫ u : EuclideanSpace ℝ (Fin d), F' x u ∂μB =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∫ u : EuclideanSpace ℝ (Fin d), ∇ f (x + ν • u) ∂μB) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
      |>.integral_comp_comm hgrad_int)
  have hgrad_ball : HasGradientAt (NonsmoothOptimization.ballSmoothedFun ν f)
      (∫ u : EuclideanSpace ℝ (Fin d), ∇ f (x + ν • u) ∂μB) x := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hcomm]
    exact hfd_ball.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ NonsmoothOptimization.ballSmoothedFun_def ν f y)
  exact hgrad_ball.gradient

/-- Gradient smoothing bias bound: `‖∇ (ballSmoothedFun ν f) x - ∇ f x‖ ≤ ν * M`. -/
theorem norm_gradient_ballSmoothedFun_sub_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {ν M : ℝ}
    (hf : Continuous f) (hν : 0 < ν) (hM : 0 ≤ M) (hU : IsOpen U)
    (hsub : Metric.closedBall x ν ⊆ U) (hdiff : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ U, ∀ z ∈ U, ‖∇ f y - ∇ f z‖ ≤ M * ‖y - z‖) :
    ‖∇ (NonsmoothOptimization.ballSmoothedFun ν f) x - ∇ f x‖ ≤ ν * M := by
  let μB := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
  have : IsProbabilityMeasure μB :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hx_mem : x ∈ U := hsub (Metric.mem_closedBall_self hν.le)
  have hgrad_int := integrable_gradient_shift hν.le hsub hlip
  rw [gradient_ballSmoothedFun_eq_integral_gradient hf hν hU hsub hdiff hlip,
    show ∇ f x = ∫ _ : EuclideanSpace ℝ (Fin d), ∇ f x ∂μB by simp,
    ← integral_sub hgrad_int (integrable_const (∇ f x))]
  refine (norm_integral_le_of_norm_le (integrable_const (ν * M)) ?_).trans_eq (by simp)
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1]
    with u hu
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  have hxu_mem : x + ν • u ∈ U := hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hν.le]
    nlinarith
  refine (hlip _ hxu_mem x hx_mem).trans ?_
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hν.le]
  nlinarith [mul_le_mul_of_nonneg_left hu1 hν.le]

end SmoothingBias

/-! ### 4. Variance Bounds for Single-Sample and Mini-Batch Zeroth-Order Estimators -/

section VarianceBounds

private lemma integral_sq_sphereDiffTerm_le {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ν M : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hν : 0 < ν) (hsub : Metric.closedBall x ν ⊆ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖∇ f y - ∇ f z‖ ≤ M * ‖y - z‖) :
    ∫ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖((d : ℝ) / ν) • ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
            (s : EuclideanSpace ℝ (Fin d))) -
          ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x‖ ^ 2
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≤
      3 * ((d : ℝ) * ‖∇ f x‖ ^ 2 + (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 4) := by
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  let X : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) := fun s ↦
    ((d : ℝ) / ν) • ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
      (s : EuclideanSpace ℝ (Fin d)))
  have hX_lp : MemLp X 2 μS := memLp_two_sphereDiffTerm hf ν x
  have hX_mean : ∫ s, X s ∂μS = ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x :=
    integral_sphereDiffTerm_eq hf hν x
  have hr_var : ∫ s, ‖X s - ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x‖ ^ 2 ∂μS ≤
      ∫ s, ‖X s‖ ^ 2 ∂μS := by
    simpa only [hX_mean] using NonsmoothOptimization.integral_norm_sub_mean_sq_le hX_lp
  have hX_pt : ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖X s‖ ^ 2 ≤ 2 * (d : ℝ) ^ 2 *
        (⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) +
        (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 2 := fun s ↦ by
    have hseg : ∀ t ∈ Icc 0 ν, x + t • (s : EuclideanSpace ℝ (Fin d)) ∈ S := fun t ht ↦ hsub <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1, norm_eq_of_mem_sphere s, mul_one]
      exact ht.2
    have hrem := abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment hν.le hseg hdiff hlip
    rw [norm_eq_of_mem_sphere s, one_pow, mul_one] at hrem
    have hrem_sq : (f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x -
        ν * ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) ^ 2 ≤ (M / 2 * ν ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrem 2
    have hdiff_sq : (f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) ^ 2 ≤
        2 * (ν * ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) ^ 2 + 2 * (M / 2 * ν ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) -
        2 * (ν * ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ))]
    have hnormX : ‖X s‖ ^ 2 =
        ((d : ℝ) / ν) ^ 2 * (f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) ^ 2 := by
      simp only [X, norm_smul, norm_eq_of_mem_sphere s, mul_one, mul_pow, Real.norm_eq_abs,
        sq_abs]
    have hν0 : ν ≠ 0 := hν.ne'
    calc ‖X s‖ ^ 2
        = ((d : ℝ) / ν) ^ 2 * (f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) ^ 2 := hnormX
      _ ≤ ((d : ℝ) / ν) ^ 2 *
            (2 * (ν * ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) ^ 2 +
              2 * (M / 2 * ν ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg _)
      _ = 2 * (d : ℝ) ^ 2 * (⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) +
            (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 2 := by field_simp [hν0]
  have hinner_int : Integrable (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      2 * (d : ℝ) ^ 2 *
        (⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ)) μS :=
    (((memLp_coe_uniformSphereMeasure 2).const_inner (∇ f x)).integrable_mul
      ((memLp_coe_uniformSphereMeasure 2).const_inner (∇ f x))).const_mul _
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hX_int_le : ∫ s, ‖X s‖ ^ 2 ∂μS ≤
      2 * (d : ℝ) * ‖∇ f x‖ ^ 2 + (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 2 := by
    calc ∫ s, ‖X s‖ ^ 2 ∂μS
        ≤ ∫ s, (2 * (d : ℝ) ^ 2 * (⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) +
            (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 2) ∂μS :=
          integral_mono hX_lp.norm.integrable_sq (hinner_int.add (integrable_const _)) hX_pt
      _ = 2 * (d : ℝ) ^ 2 * (∫ s, ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪∇ f x, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ ∂μS) +
            (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 2 := by
          rw [integral_add hinner_int (integrable_const _), integral_const_mul, integral_const,
            probReal_univ, one_smul]
      _ = 2 * (d : ℝ) ^ 2 * (‖∇ f x‖ ^ 2 / (d : ℝ)) + (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 2 := by
          rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
            real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin]
      _ = 2 * (d : ℝ) * ‖∇ f x‖ ^ 2 + (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 2 := by field_simp [hd0]
  have h1 : 0 ≤ (d : ℝ) * ‖∇ f x‖ ^ 2 := by positivity
  have h2 : 0 ≤ (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 := by positivity
  linarith [hr_var.trans hX_int_le]

/-- Single-sample variance bound for the zeroth-order gradient estimator around
`∇ (ballSmoothedFun ν f) x`. -/
theorem integral_norm_sq_zerothOrderSingleGrad_sub_le {d : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ξPlus ξMinus : ΩNoise → ℝ} {ν M σ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hν : 0 < ν) (hsub : Metric.closedBall x ν ⊆ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖∇ f y - ∇ f z‖ ≤ M * ‖y - z‖)
    (hξPlus_lp : MemLp ξPlus 2 μNoise) (hξMinus_lp : MemLp ξMinus 2 μNoise)
    (hξPlus_mean : ∫ ω, ξPlus ω ∂μNoise = 0) (hξMinus_mean : ∫ ω, ξMinus ω ∂μNoise = 0)
    (hξPlus_var : ∫ ω, (ξPlus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξMinus_var : ∫ ω, (ξMinus ω) ^ 2 ∂μNoise ≤ σ ^ 2) :
    ∫ p, ‖zerothOrderSingleGrad f ξPlus ξMinus ν x p -
        ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x‖ ^ 2
        ∂(uniformSphereNoiseMeasure d μNoise) ≤
      3 * ((d : ℝ) * ‖∇ f x‖ ^ 2 + (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 4) +
        4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hξPlus_int : Integrable ξPlus μNoise := hξPlus_lp.integrable one_le_two
  have hξMinus_int : Integrable ξMinus μNoise := hξMinus_lp.integrable one_le_two
  let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) := fun s ↦
    ((d : ℝ) / ν) • ((f (x + ν • (s : EuclideanSpace ℝ (Fin d))) - f x) •
      (s : EuclideanSpace ℝ (Fin d))) - ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ΩNoise → EuclideanSpace ℝ (Fin d) :=
    fun s ω ↦ ((d : ℝ) / ν) • ((ξPlus ω - ξMinus ω) • (s : EuclideanSpace ℝ (Fin d)))
  have hr_lp : MemLp r 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    (memLp_two_sphereDiffTerm hf ν x).sub (memLp_const _)
  have hr_prod_lp : MemLp
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦ r p.1) 2
      (uniformSphereNoiseMeasure d μNoise) := by
    rw [uniformSphereNoiseMeasure_def]; exact hr_lp.comp_measurePreserving measurePreserving_fst
  have hq_prod_lp : MemLp
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦ q p.1 p.2) 2
      (uniformSphereNoiseMeasure d μNoise) := by
    have hq_sc : MemLp (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        ((d : ℝ) / ν) * (ξPlus p.2 - ξMinus p.2)) 2 (uniformSphereNoiseMeasure d μNoise) := by
      rw [uniformSphereNoiseMeasure_def]
      exact ((hξPlus_lp.sub hξMinus_lp).comp_measurePreserving measurePreserving_snd).const_mul _
    refine hq_sc.mono (aestronglyMeasurable_noiseTerm (d := d) hξPlus_lp.aestronglyMeasurable
      hξMinus_lp.aestronglyMeasurable ((d : ℝ) / ν)) (Eventually.of_forall fun p ↦ by
        simp only [q, norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_eq_abs, abs_mul,
          le_rfl])
  have hsplit : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
      zerothOrderSingleGrad f ξPlus ξMinus ν x p -
        ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x) = fun p ↦ r p.1 + q p.1 p.2 := by
    ext p; rw [zerothOrderSingleGrad_split, sub_add_eq_add_sub, add_sub_right_comm]
  have hcross_int : Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
        2 * ⟪r p.1, q p.1 p.2⟫_ℝ) (uniformSphereNoiseMeasure d μNoise) := by
    refine ((hr_prod_lp.norm.integrable_mul hq_prod_lp.norm).const_mul 2).mono'
      ((hr_prod_lp.aestronglyMeasurable.inner hq_prod_lp.aestronglyMeasurable).const_mul 2)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (r p.1) (q p.1 p.2)) zero_le_two
  have hcross_zero : ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise,
      2 * ⟪r p.1, q p.1 p.2⟫_ℝ ∂(uniformSphereNoiseMeasure d μNoise) = 0 := by
    rw [uniformSphereNoiseMeasure_def] at hcross_int ⊢; rw [integral_prod _ hcross_int]
    have hzero : ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫ ω, 2 * ⟪r s, q s ω⟫_ℝ ∂μNoise = 0 := fun s ↦ by
      have heq : (fun ω ↦ 2 * ⟪r s, q s ω⟫_ℝ) =
          fun ω ↦ (2 * ((d : ℝ) / ν) * ⟪r s, (s : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
            (ξPlus ω - ξMinus ω) := by
        ext ω; simp only [q, real_inner_smul_right]; ring
      rw [heq, integral_const_mul, integral_sub hξPlus_int hξMinus_int, hξPlus_mean,
        hξMinus_mean, sub_zero, mul_zero]
    simp [hzero]
  have hsum_int : Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
      ‖r p.1‖ ^ 2 + 2 * ⟪r p.1, q p.1 p.2⟫_ℝ) (uniformSphereNoiseMeasure d μNoise) :=
    hr_prod_lp.norm.integrable_sq.add hcross_int
  have hsq_eq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
      ‖zerothOrderSingleGrad f ξPlus ξMinus ν x p -
        ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x‖ ^ 2) =
      fun p ↦ (‖r p.1‖ ^ 2 + 2 * ⟪r p.1, q p.1 p.2⟫_ℝ) + ‖q p.1 p.2‖ ^ 2 := by
    ext p; rw [congrFun hsplit p, norm_add_sq_real]
  have hr_bound : ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise, ‖r p.1‖ ^ 2
      ∂(uniformSphereNoiseMeasure d μNoise) ≤
      3 * ((d : ℝ) * ‖∇ f x‖ ^ 2 + (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 4) := by
    rw [uniformSphereNoiseMeasure_def, integral_prod _
      (by simpa [uniformSphereNoiseMeasure_def] using hr_prod_lp.norm.integrable_sq)]
    simp_rw [integral_const, probReal_univ, one_smul]
    exact integral_sq_sphereDiffTerm_le hf hν hsub hdiff hlip
  have hq_bound : ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise, ‖q p.1 p.2‖ ^ 2
      ∂(uniformSphereNoiseMeasure d μNoise) ≤ 4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 := by
    have hq_pt : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise,
        ‖q p.1 p.2‖ ^ 2 ≤ ((d : ℝ) / ν) ^ 2 * (2 * (ξPlus p.2) ^ 2 + 2 * (ξMinus p.2) ^ 2) :=
      fun p ↦ by
        have hnorm_q : ‖q p.1 p.2‖ ^ 2 = ((d : ℝ) / ν) ^ 2 * (ξPlus p.2 - ξMinus p.2) ^ 2 := by
          simp only [q, norm_smul, norm_eq_of_mem_sphere p.1, mul_one, mul_pow, Real.norm_eq_abs,
            sq_abs]
        rw [hnorm_q]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        nlinarith [sq_nonneg (ξPlus p.2 + ξMinus p.2)]
    have h_omega : Integrable (fun ω : ΩNoise ↦ 2 * (ξPlus ω) ^ 2 + 2 * (ξMinus ω) ^ 2) μNoise :=
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using hξPlus_lp.norm.integrable_sq.const_mul 2)
        (by simpa [Real.norm_eq_abs, sq_abs] using hξMinus_lp.norm.integrable_sq.const_mul 2)
    have hdom_snd : Integrable
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
          2 * (ξPlus p.2) ^ 2 + 2 * (ξMinus p.2) ^ 2)
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod μNoise) :=
      measurePreserving_snd.integrable_comp_of_integrable h_omega
    have hdom_int : Integrable
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦
          ((d : ℝ) / ν) ^ 2 * (2 * (ξPlus p.2) ^ 2 + 2 * (ξMinus p.2) ^ 2))
        (uniformSphereNoiseMeasure d μNoise) := by
      rw [uniformSphereNoiseMeasure_def]; exact hdom_snd.const_mul _
    calc ∫ p, ‖q p.1 p.2‖ ^ 2 ∂(uniformSphereNoiseMeasure d μNoise)
        ≤ ∫ p, ((d : ℝ) / ν) ^ 2 * (2 * (ξPlus p.2) ^ 2 + 2 * (ξMinus p.2) ^ 2)
            ∂(uniformSphereNoiseMeasure d μNoise) :=
          integral_mono hq_prod_lp.norm.integrable_sq hdom_int hq_pt
      _ = ((d : ℝ) / ν) ^ 2 * (2 * ∫ ω, (ξPlus ω) ^ 2 ∂μNoise +
            2 * ∫ ω, (ξMinus ω) ^ 2 ∂μNoise) := by
          rw [uniformSphereNoiseMeasure_def, integral_const_mul, integral_prod _ hdom_snd]
          simp_rw [integral_const, probReal_univ, one_smul]
          rw [integral_add
            (by simpa [Real.norm_eq_abs, sq_abs] using hξPlus_lp.norm.integrable_sq.const_mul 2)
            (by simpa [Real.norm_eq_abs, sq_abs] using hξMinus_lp.norm.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ ((d : ℝ) / ν) ^ 2 * (2 * σ ^ 2 + 2 * σ ^ 2) := by gcongr
      _ = 4 * (d : ℝ) ^ 2 * σ ^ 2 / ν ^ 2 := by ring
  rw [hsq_eq, integral_add hsum_int hq_prod_lp.norm.integrable_sq,
    integral_add hr_prod_lp.norm.integrable_sq hcross_int, hcross_zero, add_zero]
  exact add_le_add hr_bound hq_bound

/-- Mini-batch variance bound (`1 / n` scaling) for the zeroth-order gradient estimator around
`∇ (ballSmoothedFun ν f) x`. -/
theorem integral_norm_sq_zerothOrderGradEst_sub_le {d : ℕ} [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ξPlus ξMinus : ΩNoise → ℝ} {ν M σ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hν : 0 < ν) (hsub : Metric.closedBall x ν ⊆ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖∇ f y - ∇ f z‖ ≤ M * ‖y - z‖)
    (hξPlus_lp : MemLp ξPlus 2 μNoise) (hξMinus_lp : MemLp ξMinus 2 μNoise)
    (hξPlus_mean : ∫ ω, ξPlus ω ∂μNoise = 0) (hξMinus_mean : ∫ ω, ξMinus ω ∂μNoise = 0)
    (hξPlus_var : ∫ ω, (ξPlus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξMinus_var : ∫ ω, (ξMinus ω) ^ 2 ∂μNoise ≤ σ ^ 2) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ‖zerothOrderGradEst f ξPlus ξMinus ν x n ω -
        ∇ (NonsmoothOptimization.ballSmoothedFun ν f) x‖ ^ 2
        ∂(batchMeasure (uniformSphereNoiseMeasure d μNoise) n) ≤
      (3 / (n : ℝ)) * ((d : ℝ) * ‖∇ f x‖ ^ 2 + (d : ℝ) ^ 2 * M ^ 2 * ν ^ 2 / 4) +
        4 * (d : ℝ) ^ 2 * σ ^ 2 / (ν ^ 2 * n) := by
  have hsingle_lp := memLp_two_zerothOrderSingleGrad hf hξPlus_lp hξMinus_lp ν x
  have hsingle_mean := integral_zerothOrderSingleGrad_eq (x := x) hf hν
    (hξPlus_lp.integrable one_le_two) hξPlus_mean (hξMinus_lp.integrable one_le_two) hξMinus_mean
  have hsingle_var := integral_norm_sq_zerothOrderSingleGrad_sub_le hf hν hsub hdiff hlip
    hξPlus_lp hξMinus_lp hξPlus_mean hξMinus_mean hξPlus_var hξMinus_var
  rw [zerothOrderGradEst_def, ← hsingle_mean,
    integral_norm_sq_batchAvgVec_sub_eq hsingle_lp hn, hsingle_mean]
  refine (mul_le_mul_of_nonneg_left hsingle_var (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq ?_
  ring

end VarianceBounds

/-! ### 5. Concrete `Fin 2` Rademacher Zeroth-Order Witness -/

section Witness

private lemma hasGradientAt_half_norm_sq {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) z z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfd := ((hasFDerivAt_id z).norm_sq).mul_const (1 / 2 : ℝ)
  refine (hfd.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp [div_eq_mul_inv])
  ext v; simp

/-- Concrete Rademacher witness on `BarrierProgram 2 1` (`f(x) = ‖x‖ ^ 2 / 2` with `Fin 2 → Bool`
Rademacher noise): verifies strict feasibility, `zerothOrderStochasticOracle` unbiasedness for the
smoothed gradient, quadratic function bias `≤ ν ^ 2 / 2`, gradient bias `≤ ν`, and mini-batch
variance scaling. -/
theorem exists_rademacher_zerothOrderOracle_witness :
    ∃ (P : BarrierProgram 2 1) (ξPlus ξMinus : (Fin 2 → Bool) → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ P.strictFeasibleSet ∧
      (∀ {ν : ℝ}, 0 < ν →
        let O := zerothOrderStochasticOracle P ξPlus ξMinus (fun _ ↦ ξPlus) (fun _ ↦ ξMinus) ν
        let μ := uniformSphereNoiseMeasure 2 (rademacherProductMeasure (Fin 2))
        (∫ p, O.gradObj x p ∂μ = ∇ (NonsmoothOptimization.ballSmoothedFun ν P.obj) x) ∧
        |NonsmoothOptimization.ballSmoothedFun ν P.obj x - P.obj x| ≤ ν ^ 2 / 2 ∧
        ‖∇ (NonsmoothOptimization.ballSmoothedFun ν P.obj) x - ∇ P.obj x‖ ≤ ν ∧
        (∀ {n : ℕ}, 0 < n →
          (∫ ω, batchAvgVec (O.gradObj x) n ω ∂(batchMeasure μ n) =
            ∇ (NonsmoothOptimization.ballSmoothedFun ν P.obj) x) ∧
          (∫ ω, ‖batchAvgVec (O.gradObj x) n ω -
              ∇ (NonsmoothOptimization.ballSmoothedFun ν P.obj) x‖ ^ 2 ∂(batchMeasure μ n) ≤
            (3 / (n : ℝ)) * ((2 : ℝ) * ‖∇ P.obj x‖ ^ 2 + ν ^ 2) + 16 / (ν ^ 2 * n)))) := by
  let P : BarrierProgram 2 1 := ⟨fun z ↦ ‖z‖ ^ 2 / 2, fun _ z ↦ ‖z‖ ^ 2 - 1⟩
  let ξPlus : (Fin 2 → Bool) → ℝ := fun ω ↦ rademacherEuclideanVec (Fin 2) ω 0
  let ξMinus : (Fin 2 → Bool) → ℝ := fun ω ↦ rademacherEuclideanVec (Fin 2) ω 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hx_mem : x ∈ P.strictFeasibleSet := fun i ↦ by
    fin_cases i
    have hsq : ‖x‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x]
    change ‖x‖ ^ 2 - 1 < 0; linarith
  let μNoise := rademacherProductMeasure (Fin 2)
  have hrad_subG := isSubgaussianVec_rademacherEuclideanVec (Fin 2)
  have hξPlus_subG := hrad_subG.hasSubgaussianMGF_coord_euclideanSpace 0
  have hξMinus_subG := hrad_subG.hasSubgaussianMGF_coord_euclideanSpace 1
  have hξPlus_lp : MemLp ξPlus 2 μNoise := hξPlus_subG.memLp 2
  have hξMinus_lp : MemLp ξMinus 2 μNoise := hξMinus_subG.memLp 2
  have hξPlus_var : ∫ ω, (ξPlus ω) ^ 2 ∂μNoise ≤ 1 ^ 2 :=
    (hξPlus_subG.integral_sq_le).trans (by norm_num)
  have hξMinus_var : ∫ ω, (ξMinus ω) ^ 2 ∂μNoise ≤ 1 ^ 2 :=
    (hξMinus_subG.integral_sq_le).trans (by norm_num)
  have hobj_cont : Continuous P.obj := (continuous_norm.pow 2).div_const 2
  have hobj_diff : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      DifferentiableAt ℝ P.obj z := fun z _ ↦ (hasGradientAt_half_norm_sq z).differentiableAt
  have hobj_grad : ∀ z : EuclideanSpace ℝ (Fin 2), ∇ P.obj z = z :=
    fun z ↦ (hasGradientAt_half_norm_sq z).gradient
  have hobj_lip : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ P.obj y - ∇ P.obj z‖ ≤ 1 * ‖y - z‖ :=
    fun y _ z _ ↦ by rw [hobj_grad y, hobj_grad z, one_mul]
  refine ⟨P, ξPlus, ξMinus, x, hx_mem, fun {ν} hν ↦ ?_⟩
  refine ⟨?_, ?_, ?_, fun {n} hn ↦ ⟨?_, ?_⟩⟩
  · simpa using integral_zerothOrderSingleGrad_eq hobj_cont hν (hξPlus_lp.integrable one_le_two)
      hξPlus_subG.integral_eq_zero (hξMinus_lp.integrable one_le_two)
      hξMinus_subG.integral_eq_zero (x := x)
  · simpa using abs_ballSmoothedFun_sub_le_sq hobj_cont hν.le zero_le_one (subset_univ _)
      hobj_diff hobj_lip
  · simpa using norm_gradient_ballSmoothedFun_sub_le hobj_cont hν zero_le_one isOpen_univ
      (subset_univ _) hobj_diff hobj_lip
  · simpa using integral_zerothOrderGradEst_eq hobj_cont hν (hξPlus_lp.integrable one_le_two)
      hξPlus_subG.integral_eq_zero (hξMinus_lp.integrable one_le_two)
      hξMinus_subG.integral_eq_zero (x := x) hn
  · have hvar : ∫ ω, ‖batchAvgVec ((zerothOrderStochasticOracle P ξPlus ξMinus
          (fun _ ↦ ξPlus) (fun _ ↦ ξMinus) ν).gradObj x) n ω -
          ∇ (NonsmoothOptimization.ballSmoothedFun ν P.obj) x‖ ^ 2
        ∂(batchMeasure (uniformSphereNoiseMeasure 2 μNoise) n) ≤
        (3 / (n : ℝ)) * ((2 : ℝ) * ‖∇ P.obj x‖ ^ 2 + (2 : ℝ) ^ 2 * 1 ^ 2 * ν ^ 2 / 4) +
          4 * (2 : ℝ) ^ 2 * 1 ^ 2 / (ν ^ 2 * n) := by
      simpa using integral_norm_sq_zerothOrderGradEst_sub_le hobj_cont hν (subset_univ _)
        hobj_diff hobj_lip hξPlus_lp hξMinus_lp hξPlus_subG.integral_eq_zero
        hξMinus_subG.integral_eq_zero hξPlus_var hξMinus_var hn (x := x)
    refine hvar.trans_eq ?_; ring

end Witness

end Papers.arxiv_2207_10415
