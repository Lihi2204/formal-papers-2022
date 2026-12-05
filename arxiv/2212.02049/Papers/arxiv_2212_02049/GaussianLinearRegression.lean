module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Basar Akbay, Cihan
   Tepedelenlioglu, "Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic
   Agents", arXiv:2212.02049 (v1), https://arxiv.org/abs/2212.02049. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2212_02049.GaussianSampleSpace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Linear Regression Model for Distributed SGD

This module formalizes the Gaussian linear regression model from Section V, proving closed-form
formulas for the population objective and single-sample stochastic gradient variance and verifying
all regularity (`IsDifferentiableLoss`) and square-integrability (`MemLp`) hypotheses.

## Main declarations

* `Papers.arxiv_2212_02049.linRegLoss`, `Papers.arxiv_2212_02049.linRegMeasure`,
  `Papers.arxiv_2212_02049.instIsProbabilityMeasureLinRegMeasure`: squared-error sample loss
  `(⟪Y, θ⟫ - V)²` and Gaussian data distribution `V = ⟪Y, θStar⟫ + N` with `Y ∼ 𝒩(0, I_d)`
  and `N ∼ 𝒩(0, 1)`.
* `Papers.arxiv_2212_02049.sampleGrad_linRegLoss`,
  `Papers.arxiv_2212_02049.populationLoss_linRegLoss`: closed-form single-sample gradient
  `2 (⟪Y, θ⟫ - V) Y` and population objective `‖θ - θStar‖² + 1`.
* `Papers.arxiv_2212_02049.memLp_sampleGrad_linRegLoss`,
  `Papers.arxiv_2212_02049.isDifferentiableLoss_linRegLoss`: `L²` integrability of the
  single-sample gradient and verification of `IsDifferentiableLoss`.
* `Papers.arxiv_2212_02049.singleSampleGradVar_linRegLoss`,
  `Papers.arxiv_2212_02049.singleSampleGradVar_linRegLoss_pos`: closed-form single-sample
  stochastic gradient variance `4 ((d + 1) ‖θ - θStar‖² + d)` and strict positivity for `0 < d`.

## Source correspondence

Formalized from `05_Experiments.tex` (,
`arXiv:2212.02049v1`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2212_02049

section LinearRegressionModel

/-- Squared-error sample loss `(⟪z.2, θ⟫ - z.1)^2` for `d`-dimensional linear regression. -/
noncomputable def linRegLoss {d : ℕ} (_θStar : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟪z.2, θ⟫ - z.1) ^ 2

/-- Definitional unfolding of `linRegLoss`. -/
theorem linRegLoss_def {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    linRegLoss θStar θ z = (⟪z.2, θ⟫ - z.1) ^ 2 :=
  rfl

/-- The squared-error sample loss is nonnegative. -/
theorem linRegLoss_nonneg {d : ℕ} (θStar θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 ≤ linRegLoss θStar θ z :=
  sq_nonneg _

/-- Gaussian linear regression data law on `ℝ × EuclideanSpace ℝ (Fin d)` generating pairs
`(⟪Y, θStar⟫ + N, Y)` where `Y ∼ stdGaussian` and `N ∼ gaussianReal 0 1` are independent. -/
noncomputable def linRegMeasure (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Measure.map (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (⟪p.1, θStar⟫ + p.2, p.1))
    ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (ProbabilityTheory.gaussianReal 0 1))

/-- Definitional unfolding of `linRegMeasure`. -/
theorem linRegMeasure_def (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    linRegMeasure d θStar =
      Measure.map (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (⟪p.1, θStar⟫ + p.2, p.1))
        ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (ProbabilityTheory.gaussianReal 0 1)) :=
  rfl

private lemma isGaussian_linRegMeasure (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    IsGaussian (linRegMeasure d θStar) := by
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  let L : EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ((innerSL ℝ θStar).comp fstL + sndL).prod fstL
  have h : linRegMeasure d θStar =
      Measure.map L ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 1)) := by
    rw [linRegMeasure_def]
    congr 1
    funext p
    simp [L, fstL, sndL, real_inner_comm]
  rw [h]
  infer_instance

/-- For every dimension `d` and true parameter `θStar`, `linRegMeasure d θStar` is a probability
measure. -/
instance instIsProbabilityMeasureLinRegMeasure (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (linRegMeasure d θStar) :=
  have : IsGaussian (linRegMeasure d θStar) := isGaussian_linRegMeasure d θStar
  inferInstance

private lemma continuous_linRegLoss {d : ℕ} (θStar θ : EuclideanSpace ℝ (Fin d)) :
    Continuous (linRegLoss θStar θ) := by
  rw [show linRegLoss θStar θ = fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ (⟪z.2, θ⟫ - z.1) ^ 2
    from funext (linRegLoss_def θStar θ)]
  fun_prop

/-- Closed-form single-sample gradient of `linRegLoss`: `(2 * (⟪z.2, θ⟫ - z.1)) • z.2`. -/
theorem sampleGrad_linRegLoss {d : ℕ} (θStar θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    sampleGrad (linRegLoss θStar) θ z = (2 * (⟪z.2, θ⟫ - z.1)) • z.2 := by
  rw [sampleGrad_def]
  have hf : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin d) ↦ linRegLoss θStar θ' z)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        ((2 * (⟪z.2, θ⟫ - z.1)) • z.2)) θ := by
    have h1 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin d) ↦ ⟪z.2, θ'⟫ - z.1)
        (innerSL ℝ z.2) θ :=
      (innerSL ℝ z.2).hasFDerivAt.sub_const z.1
    have h2 := h1.pow 2
    have hdual : ((2 • (⟪z.2, θ⟫ - z.1) ^ (2 - 1)) • innerSL ℝ z.2) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
          ((2 * (⟪z.2, θ⟫ - z.1)) • z.2) := by
      ext θ'
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rw [hdual] at h2
    exact h2
  exact (hasGradientAt_iff_hasFDerivAt.2 hf).gradient

/-- Closed-form population objective of Gaussian linear regression:
`populationLoss (linRegLoss θStar) (linRegMeasure d θStar) θ = ‖θ - θStar‖² + 1`. -/
theorem populationLoss_linRegLoss {d : ℕ} (θStar θ : EuclideanSpace ℝ (Fin d)) :
    populationLoss (linRegLoss θStar) (linRegMeasure d θStar) θ = ‖θ - θStar‖ ^ 2 + 1 := by
  rw [populationLoss_def, linRegMeasure_def,
    integral_map (by fun_prop) (continuous_linRegLoss θStar θ).aestronglyMeasurable]
  set μY := stdGaussian (EuclideanSpace ℝ (Fin d))
  set μN := gaussianReal 0 1
  set Δ := θ - θStar
  have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      linRegLoss θStar θ (⟪p.1, θStar⟫ + p.2, p.1) =
        ⟪p.1, Δ⟫ ^ 2 - 2 * (⟪p.1, Δ⟫ * p.2) + p.2 ^ 2 := by
    intro p
    rw [linRegLoss_def]
    have hsub : ⟪p.1, θ⟫ - (⟪p.1, θStar⟫ + p.2) = ⟪p.1, Δ⟫ - p.2 := by
      rw [inner_sub_right]
      ring
    rw [hsub]
    ring
  simp_rw [hpt]
  have hy1 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫) 2 μY :=
    memLp_inner_right_stdGaussian Δ 2 (by simp)
  have hn1 : Integrable (fun n : ℝ ↦ n) μN :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hn2 : Integrable (fun n : ℝ ↦ n ^ 2) μN :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  have hY2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, Δ⟫ ^ 2) (μY.prod μN) :=
    hy1.integrable_sq.comp_fst μN
  have hN2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) (μY.prod μN) :=
    hn2.comp_snd μY
  have hYN : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * (⟪p.1, Δ⟫ * p.2))
      (μY.prod μN) :=
    ((hy1.integrable one_le_two).mul_prod hn1).const_mul 2
  erw [integral_add (hY2.sub hYN) hN2, integral_sub hY2 hYN]
  rw [integral_const_mul]
  have i1 : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ⟪p.1, Δ⟫ ^ 2 ∂(μY.prod μN) = ‖Δ‖ ^ 2 := by
    have hm := integral_prod_mul (μ := μY) (ν := μN)
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
    simp only [μN, mul_one, integral_const, measureReal_def, MeasureTheory.measure_univ,
      ENNReal.toReal_one, smul_eq_mul] at hm
    rw [hm, show (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ ^ 2) = fun y ↦ ⟪Δ, y⟫ ^ 2 from
      funext fun y ↦ by rw [real_inner_comm], integral_inner_sq_stdGaussian]
  have i2 : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ⟪p.1, Δ⟫ * p.2 ∂(μY.prod μN) = 0 := by
    rw [integral_prod_mul (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫) (g := fun n : ℝ ↦ n)]
    rw [integral_id_gaussianReal, mul_zero]
  have i3 : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, p.2 ^ 2 ∂(μY.prod μN) = 1 := by
    have hm := integral_prod_mul (μ := μY) (ν := μN)
      (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (g := fun n : ℝ ↦ n ^ 2)
    simp only [μY, one_mul, integral_const, measureReal_def, MeasureTheory.measure_univ,
      ENNReal.toReal_one, smul_eq_mul] at hm
    rw [hm]
    have hsq := TauCeti.Probability.integral_sq_gaussianReal 0 1
    norm_num at hsq
    exact hsq
  rw [i1, i2, i3]
  ring

/-- The single-sample gradient of Gaussian linear regression belongs to
`L²(linRegMeasure d θStar)`. -/
theorem memLp_sampleGrad_linRegLoss {d : ℕ} (θStar θ : EuclideanSpace ℝ (Fin d)) :
    MemLp (sampleGrad (linRegLoss θStar) θ) 2 (linRegMeasure d θStar) := by
  have : IsGaussian (linRegMeasure d θStar) := isGaussian_linRegMeasure d θStar
  have := holderTriple_four_four_two
  let φ : StrongDual ℝ (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (2 : ℝ) • ((innerSL ℝ θ).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) -
      ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  have hφ : MemLp φ 4 (linRegMeasure d θStar) :=
    IsGaussian.memLp_dual (linRegMeasure d θStar) φ 4 (by simp)
  have hz2 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.2) 4 (linRegMeasure d θStar) :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp_memLp'
      (IsGaussian.memLp_id (linRegMeasure d θStar) 4 (by simp))
  have hsmul : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ φ z • z.2) 2
      (linRegMeasure d θStar) :=
    hφ.smul hz2
  refine hsmul.ae_eq (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [sampleGrad_linRegLoss]
  simp [φ, innerSL_apply_apply, real_inner_comm]

private lemma continuous_sampleGrad_linRegLoss {d : ℕ} (θStar θ : EuclideanSpace ℝ (Fin d)) :
    Continuous (sampleGrad (linRegLoss θStar) θ) := by
  rw [show sampleGrad (linRegLoss θStar) θ =
      fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ (2 * (⟪z.2, θ⟫ - z.1)) • z.2
    from funext (sampleGrad_linRegLoss θStar θ)]
  fun_prop

private lemma hasGradientAt_populationLoss_linRegLoss {d : ℕ}
    (θStar θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (populationLoss (linRegLoss θStar) (linRegMeasure d θStar))
      ((2 : ℝ) • (θ - θStar)) θ := by
  have hfn : populationLoss (linRegLoss θStar) (linRegMeasure d θStar) =
      fun θ' : EuclideanSpace ℝ (Fin d) ↦ ‖θ' - θStar‖ ^ 2 + 1 :=
    funext (populationLoss_linRegLoss θStar)
  rw [hfn]
  have h1 := (HasFDerivAt.norm_sq ((hasFDerivAt_id θ).sub_const θStar)).add_const 1
  simp only [id_eq] at h1
  have hdual : (2 • (innerSL ℝ) (θ - θStar) ∘SL ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin d))) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • (θ - θStar)) := by
    ext θ'
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [hdual] at h1
  exact hasGradientAt_iff_hasFDerivAt.2 h1

private lemma integral_sampleGrad_linRegLoss {d : ℕ} (θStar θ : EuclideanSpace ℝ (Fin d)) :
    ∫ z, sampleGrad (linRegLoss θStar) θ z ∂(linRegMeasure d θStar) =
      (2 : ℝ) • (θ - θStar) := by
  rw [linRegMeasure_def, integral_map (by fun_prop)
    (continuous_sampleGrad_linRegLoss θStar θ).aestronglyMeasurable]
  set μY := stdGaussian (EuclideanSpace ℝ (Fin d))
  set μN := gaussianReal 0 1
  set Δ := θ - θStar
  have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      sampleGrad (linRegLoss θStar) θ (⟪p.1, θStar⟫ + p.2, p.1) =
        (2 : ℝ) • (⟪p.1, Δ⟫ • p.1) - (2 : ℝ) • (p.2 • p.1) := by
    intro p
    rw [sampleGrad_linRegLoss]
    have hsub : ⟪p.1, θ⟫ - (⟪p.1, θStar⟫ + p.2) = ⟪p.1, Δ⟫ - p.2 := by
      rw [inner_sub_right]
      ring
    rw [hsub]
    module
  simp_rw [hpt]
  have hy1 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫) 2 μY :=
    memLp_inner_right_stdGaussian Δ 2 (by simp)
  have hy : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ • y) μY :=
    (hy1.smul IsGaussian.memLp_two_id).integrable le_rfl
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (2 : ℝ) • (⟪p.1, Δ⟫ • p.1))
      (μY.prod μN) :=
    (hy.comp_fst μN).smul (2 : ℝ)
  have hn : Integrable (fun n : ℝ ↦ n) μN :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
  have hy_id : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y) μY :=
    IsGaussian.integrable_id
  have hp2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 • p.1) (μY.prod μN) := by
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨Filter.Eventually.of_forall fun y ↦ hn.smul_const y, ?_⟩
    simp_rw [norm_smul, integral_mul_const]
    exact hy_id.norm.const_mul _
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (2 : ℝ) • (p.2 • p.1))
      (μY.prod μN) :=
    hp2.smul (2 : ℝ)
  erw [integral_sub hint1 hint2]
  rw [integral_smul, integral_smul]
  have i1 : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ⟪p.1, Δ⟫ • p.1 ∂(μY.prod μN) = Δ := by
    rw [integral_fun_fst (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ • y)]
    simp only [μN, measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ • y) = fun y ↦ ⟪Δ, y⟫ • y from
      funext fun y ↦ by rw [real_inner_comm], integral_inner_smul_stdGaussian]
  have i2 : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, p.2 • p.1 ∂(μY.prod μN) = 0 := by
    rw [integral_prod _ hp2]
    have hzero : ∀ y : EuclideanSpace ℝ (Fin d), ∫ n : ℝ, n • y ∂μN = 0 := by
      intro y
      rw [integral_smul_const, integral_id_gaussianReal, zero_smul]
    simp [hzero]
  rw [i1, i2, smul_zero, sub_zero]

/-- The Gaussian linear regression pair `(linRegLoss θStar, linRegMeasure d θStar)` satisfies all
regularity assumptions of `IsDifferentiableLoss`. -/
theorem isDifferentiableLoss_linRegLoss {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) :
    IsDifferentiableLoss (linRegLoss θStar) (linRegMeasure d θStar) := by
  rw [isDifferentiableLoss_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    rw [show (fun θ : EuclideanSpace ℝ (Fin d) ↦ linRegLoss θStar θ z) =
        fun θ : EuclideanSpace ℝ (Fin d) ↦ (⟪z.2, θ⟫ - z.1) ^ 2
      from funext fun θ ↦ linRegLoss_def θStar θ z]
    exact ((innerSL ℝ z.2).contDiff.sub contDiff_const).pow 2
  · intro θ
    have : IsGaussian (linRegMeasure d θStar) := isGaussian_linRegMeasure d θStar
    let L : StrongDual ℝ (ℝ × EuclideanSpace ℝ (Fin d)) :=
      (innerSL ℝ θ).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) -
        ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hL : MemLp L 2 (linRegMeasure d θStar) :=
      IsGaussian.memLp_dual (linRegMeasure d θStar) L 2 (by simp)
    simpa [linRegLoss_def, L, innerSL_apply_apply, real_inner_comm θ] using hL.integrable_sq
  · intro θ
    exact (memLp_sampleGrad_linRegLoss θStar θ).integrable one_le_two
  · intro θ
    rw [integral_sampleGrad_linRegLoss]
    exact hasGradientAt_populationLoss_linRegLoss θStar θ

/-- Closed-form single-sample stochastic gradient variance of Gaussian linear regression, equal to
`4 * ((d + 1) * ‖θ - θStar‖² + d)`. -/
theorem singleSampleGradVar_linRegLoss {d : ℕ} (θStar θ : EuclideanSpace ℝ (Fin d)) :
    singleSampleGradVar (linRegLoss θStar) (linRegMeasure d θStar) θ =
      4 * (((d : ℝ) + 1) * ‖θ - θStar‖ ^ 2 + (d : ℝ)) := by
  rw [singleSampleGradVar_def, (isDifferentiableLoss_linRegLoss θStar).populationGrad_eq,
    integral_sampleGrad_linRegLoss]
  have hcont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖sampleGrad (linRegLoss θStar) θ z - (2 : ℝ) • (θ - θStar)‖ ^ 2) :=
    (continuous_sampleGrad_linRegLoss θStar θ).sub continuous_const |>.norm.pow 2
  rw [linRegMeasure_def, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  set μY := stdGaussian (EuclideanSpace ℝ (Fin d))
  set μN := gaussianReal 0 1
  set Δ := θ - θStar
  have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      ‖sampleGrad (linRegLoss θStar) θ (⟪p.1, θStar⟫ + p.2, p.1) - (2 : ℝ) • Δ‖ ^ 2 =
        4 * (⟪p.1, Δ⟫ ^ 2 * ‖p.1‖ ^ 2 - 2 * ⟪p.1, Δ⟫ ^ 2 + ‖Δ‖ ^ 2 -
          2 * ((⟪p.1, Δ⟫ * ‖p.1‖ ^ 2 - ⟪p.1, Δ⟫) * p.2) + ‖p.1‖ ^ 2 * p.2 ^ 2) := by
    intro p
    rw [sampleGrad_linRegLoss]
    have hsub : ⟪p.1, θ⟫ - (⟪p.1, θStar⟫ + p.2) = ⟪p.1, Δ⟫ - p.2 := by
      rw [inner_sub_right]
      ring
    have hvec : (2 * (⟪p.1, θ⟫ - (⟪p.1, θStar⟫ + p.2))) • p.1 - (2 : ℝ) • Δ =
        (2 : ℝ) • ((⟪p.1, Δ⟫ • p.1 - Δ) - p.2 • p.1) := by
      rw [hsub]
      module
    rw [hvec, norm_smul, Real.norm_ofNat, mul_pow,
      ← real_inner_self_eq_norm_sq ((⟪p.1, Δ⟫ • p.1 - Δ) - p.2 • p.1)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm Δ p.1, starRingEnd_apply, star_trivial]
    ring
  simp_rw [hpt, integral_const_mul]
  congr 1
  have hy4 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫) 4 μY :=
    memLp_inner_right_stdGaussian Δ 4 (by simp)
  have hy_in2 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ ^ 2) 2 μY := by
    have := holderTriple_four_four_two
    have hmul : MemLp ((fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫) *
        fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫) 2 μY := hy4.mul hy4
    exact hmul.ae_eq (Filter.Eventually.of_forall fun y ↦ by simp [sq])
  have hy_in1 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫) 2 μY :=
    memLp_inner_right_stdGaussian Δ 2 (by simp)
  have hy_norm2 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) 2 μY :=
    memLp_norm_sq_stdGaussian d
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, Δ⟫ ^ 2 * ‖p.1‖ ^ 2)
      (μY.prod μN) :=
    (hy_in2.integrable_mul hy_norm2).comp_fst μN
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * ⟪p.1, Δ⟫ ^ 2)
      (μY.prod μN) :=
    ((hy_in2.integrable one_le_two).comp_fst μN).const_mul 2
  have h3 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖Δ‖ ^ 2) (μY.prod μN) :=
    integrable_const _
  have h4 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      2 * ((⟪p.1, Δ⟫ * ‖p.1‖ ^ 2 - ⟪p.1, Δ⟫) * p.2)) (μY.prod μN) := by
    have hy_sub : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ * ‖y‖ ^ 2 - ⟪y, Δ⟫) μY :=
      (hy_in1.integrable_mul hy_norm2).sub (hy_in1.integrable one_le_two)
    have hn1 : Integrable (fun n : ℝ ↦ n) μN :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
    exact (hy_sub.mul_prod hn1).const_mul 2
  have h5 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.1‖ ^ 2 * p.2 ^ 2)
      (μY.prod μN) := by
    have hn2 : Integrable (fun n : ℝ ↦ n ^ 2) μN :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
    exact (hy_norm2.integrable one_le_two).mul_prod hn2
  erw [integral_add (((h1.sub h2).add h3).sub h4) h5,
    integral_sub ((h1.sub h2).add h3) h4,
    integral_add (h1.sub h2) h3,
    integral_sub h1 h2]
  rw [integral_const_mul, integral_const_mul]
  have i1 : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ⟪p.1, Δ⟫ ^ 2 * ‖p.1‖ ^ 2 ∂(μY.prod μN) =
      ((d : ℝ) + 2) * ‖Δ‖ ^ 2 := by
    rw [integral_fun_fst (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ ^ 2 * ‖y‖ ^ 2)]
    simp only [μN, measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ ^ 2 * ‖y‖ ^ 2) =
      fun y ↦ ⟪Δ, y⟫ ^ 2 * ‖y‖ ^ 2 from funext fun y ↦ by rw [real_inner_comm],
      integral_inner_sq_mul_norm_sq_stdGaussian]
  have i2 : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ⟪p.1, Δ⟫ ^ 2 ∂(μY.prod μN) = ‖Δ‖ ^ 2 := by
    rw [integral_fun_fst (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ ^ 2)]
    simp only [μN, measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ ^ 2) = fun y ↦ ⟪Δ, y⟫ ^ 2 from
      funext fun y ↦ by rw [real_inner_comm], integral_inner_sq_stdGaussian]
  have i3 : ∫ _ : EuclideanSpace ℝ (Fin d) × ℝ, ‖Δ‖ ^ 2 ∂(μY.prod μN) = ‖Δ‖ ^ 2 := by
    simp [μY, μN, measureReal_def]
  have i4 : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      (⟪p.1, Δ⟫ * ‖p.1‖ ^ 2 - ⟪p.1, Δ⟫) * p.2 ∂(μY.prod μN) = 0 := by
    rw [integral_prod_mul
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, Δ⟫ * ‖y‖ ^ 2 - ⟪y, Δ⟫)
      (g := fun n : ℝ ↦ n)]
    rw [integral_id_gaussianReal, mul_zero]
  have i5 : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, ‖p.1‖ ^ 2 * p.2 ^ 2 ∂(μY.prod μN) = (d : ℝ) := by
    rw [integral_prod_mul
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      (g := fun n : ℝ ↦ n ^ 2)]
    rw [integral_norm_sq_stdGaussian]
    have hsq := TauCeti.Probability.integral_sq_gaussianReal 0 1
    norm_num at hsq
    rw [hsq, mul_one]
  rw [i1, i2, i3, i4, i5]
  ring

/-- For every positive dimension `0 < d`, the single-sample stochastic gradient variance of Gaussian
linear regression is strictly positive at every parameter `θ`. -/
theorem singleSampleGradVar_linRegLoss_pos {d : ℕ} (hd : 0 < d)
    (θStar θ : EuclideanSpace ℝ (Fin d)) :
    0 < singleSampleGradVar (linRegLoss θStar) (linRegMeasure d θStar) θ := by
  rw [singleSampleGradVar_linRegLoss]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hsq_nonneg : 0 ≤ ((d : ℝ) + 1) * ‖θ - θStar‖ ^ 2 := by positivity
  linarith

end LinearRegressionModel

end Papers.arxiv_2212_02049
