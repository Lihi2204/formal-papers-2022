module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Kangzhi Wang, Tingting Fan, "A
   stochastic gradient descent approach with partitioned-truncated singular value decomposition
   for large-scale inverse problems of magnetic modulus data", arXiv:2201.03964,
   https://arxiv.org/abs/2201.03964, DOI: https://doi.org/10.1088/1361-6420/ac6a03. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2201_03964.PartitionedSVD
public import Papers.arxiv_2201_03964.VariationalSGD

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Synthetic Gaussian Noise Model, Quantitative Survey Parameters, and Benchmark Geometry

This module formalizes Section 5 (*Results*) of `paper.tex`:

1. **Multiplicative Gaussian component noise and unbiased squared-modulus estimator**:
   componentwise Gaussian perturbation `noisyFieldComponent B η ξ r ω s = B r s * (1 + η * ξ s ω)`,
   synthesized vector field `noisyField`, nonlinear modulus `noisyModulus`, exact component mean
   `B r s` and variance `(B r s * η) ^ 2` under independent standard normal coordinate noise, second
   moment `(1 + η ^ 2) * (B r s) ^ 2`, total squared-modulus expectation
   (1 + η ^ 2) * (magneticModulus (B r)) ^ 2, unbiased squared-modulus estimator
   (1 + η ^ 2)⁻¹ * ∫ ω, noisyModulus ... ^ 2 ∂P, and a concrete 3D standard-Gaussian witness on
   Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1) with η = 0.05 and B0 = 59500.
2. **Benchmark parameters, survey meshes, and shallow/cubic benchmark geometries**: exact
   inducing strength `59500`, susceptibility `0.05`, SVD threshold `1e-5`, measurement count
   `10000 = 50 * 200`, shallow `41 × 41 × 21 = 35301` and cubic `41 × 41 × 41 = 68921`
   discretizations with `zLayerAscending`, `cubicSurveyDomain`, `shallowMeasurementSurface`,
   `cubicMeasurementSurface`, Example 1 cube/sphere inclusions in `shallowSurveyDomain`, Example 3
   4-source geometry, Example 4 deep sphere `(0.75, 0.75, -0.7)` inside `cubicSurveyDomain`, and
   exact inverse-cubic vertical kernel depth attenuation (`-2000 / 27` at `z = -0.2` vs `-125 / 32`
   at `z = -0.7`, ratio `512 / 27`).
3. **Initial level-set geometry repairs**: disproofs of the
   sign-inverted depth terms `(z - 0.25) ^ 2` in `shallowInitialPhiPaper` and `(z - 0.5) ^ 2` in
   `cubicInitialPhiPaper` (showing `φ < 0` on all of `shallowSurveyDomain` and `cubicSurveyDomain`,
   so no zero level set lies inside either domain), paired with repaired ellipsoidal/spherical
   functions `shallowInitialPhiRepaired` and `cubicInitialPhiRepaired` whose centers have positive
   `φ` and whose zero level sets intersect the respective domains in explicit points.

## Main declarations

* `noisyFieldComponent`, `noisyField`, `noisyModulus`, `integral_noisyFieldComponent`,
  `memLp_noisyFieldComponent`, `variance_noisyFieldComponent`, `integral_noisyFieldComponent_sq`,
  `integral_noisyModulus_sq`, `unbiased_noisyModulus_sq_estimator`,
  `noisyModulus_shallowSensor_gaussian_witness`.
* `shallowGridCellCount`, `cubicGridCellCount`, `shallowSurveyBatchCount`, `cubicSurveyDomain`,
  `shallowMeasurementSurface`, `cubicMeasurementSurface`, `shallowZLayerAscending`,
  `cubicZLayerAscending`, `example1Cube`, `example1Sphere`, `example3Cube`, `example3Sphere`,
  `example3PrismRegion`, `example4DeepSphere`, `kernel_vertical_depth_attenuation_ratio`.
* `shallowInitialPhiPaper`, `shallowInitialPhiPaper_neg_on_shallowSurveyDomain`,
  `shallowInitialPhiRepaired`, `shallowInitialPhiRepaired_center_pos`,
  `shallowInitialPhiRepaired_zeroLevel_mem`, `cubicInitialPhiPaper`,
  `cubicInitialPhiPaper_neg_on_cubicSurveyDomain`, `cubicInitialPhiRepaired`,
  `cubicInitialPhiRepaired_center_pos`, `cubicInitialPhiRepaired_zeroLevel_mem`.

## Source correspondence

* Gaussian noise model and benchmark parameters (`paper.tex`,
  lines 343–357): `noisyFieldComponent`, `noisyField`, `noisyModulus`,
  `integral_noisyFieldComponent`, `memLp_noisyFieldComponent`, `variance_noisyFieldComponent`,
  `integral_noisyFieldComponent_sq`, `integral_noisyModulus_sq`,
  `unbiased_noisyModulus_sq_estimator`, `noisyModulus_shallowSensor_gaussian_witness`.
* Shallow setup, initial guess, and Examples 1 & 3 (`paper.tex`, lines 358–459):
  `shallowGridCellCount`, `shallowSurveyBatchCount`, `shallowMeasurementSurface`,
  `shallowZLayerAscending`, `example1Cube`, `example1Sphere`, `example3Cube`, `example3Sphere`,
  `example3PrismRegion`, `shallowInitialPhiPaper`,
  `shallowInitialPhiPaper_neg_on_shallowSurveyDomain`, `shallowInitialPhiRepaired`,
  `shallowInitialPhiRepaired_center_pos`, `shallowInitialPhiRepaired_zeroLevel_mem`.
* Cubic setup, depth attenuation, and Example 4 (`paper.tex`, lines 468–507):
  `cubicGridCellCount`, `cubicSurveyDomain`, `cubicMeasurementSurface`, `cubicZLayerAscending`,
  `example4DeepSphere`, `kernel_vertical_depth_attenuation_ratio`, `cubicInitialPhiPaper`,
  `cubicInitialPhiPaper_neg_on_cubicSurveyDomain`, `cubicInitialPhiRepaired`,
  `cubicInitialPhiRepaired_center_pos`, `cubicInitialPhiRepaired_zeroLevel_mem`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_03964

/-! ### 1. Multiplicative Gaussian component noise and modulus moments -/

section NoiseModel

/-- Noisy magnetic field component `B_s^*(r) = B_s(r) * (1 + η * ξ_s(ω))` under relative noise level
`η` and componentwise perturbation `ξ`. -/
def noisyFieldComponent {Ω : Type*} (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : ℝ) (ξ : Fin 3 → Ω → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (ω : Ω) (s : Fin 3) : ℝ :=
  B r s * (1 + η * ξ s ω)

lemma noisyFieldComponent_def {Ω : Type*}
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ) (ξ : Fin 3 → Ω → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (ω : Ω) (s : Fin 3) :
    noisyFieldComponent B η ξ r ω s = B r s * (1 + η * ξ s ω) := rfl

/-- Synthesized 3D noisy magnetic field vector `B^*(r)` at sample `ω`. -/
noncomputable def noisyField {Ω : Type*} (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : ℝ) (ξ : Fin 3 → Ω → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun s ↦ noisyFieldComponent B η ξ r ω s

lemma noisyField_def {Ω : Type*} (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : ℝ) (ξ : Fin 3 → Ω → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    noisyField B η ξ r ω = WithLp.toLp 2 fun s ↦ noisyFieldComponent B η ξ r ω s := rfl

@[simp, grind =] lemma noisyField_apply {Ω : Type*}
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ) (ξ : Fin 3 → Ω → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (ω : Ω) (s : Fin 3) :
    noisyField B η ξ r ω s = noisyFieldComponent B η ξ r ω s := rfl

/-- Synthesized noisy nonlinear magnetic modulus `d^*(r) = ‖B^*(r)‖`. -/
noncomputable def noisyModulus {Ω : Type*}
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ) (ξ : Fin 3 → Ω → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (ω : Ω) : ℝ :=
  magneticModulus (noisyField B η ξ r ω)

lemma noisyModulus_def {Ω : Type*} (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : ℝ) (ξ : Fin 3 → Ω → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    noisyModulus B η ξ r ω = magneticModulus (noisyField B η ξ r ω) := rfl

/-- Squared noisy magnetic modulus equals the sum of squared noisy field components across
`s : Fin 3`. -/
lemma noisyModulus_sq {Ω : Type*} (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : ℝ) (ξ : Fin 3 → Ω → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    noisyModulus B η ξ r ω ^ 2 = ∑ s : Fin 3, (noisyFieldComponent B η ξ r ω s) ^ 2 := by
  rw [noisyModulus_def, magneticModulus_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, noisyField_apply]

private lemma integrable_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : Integrable X P := by
  have hmap : Integrable id (P.map X) := by
    rw [hX.map_eq]; exact (memLp_id_gaussianReal 1).integrable le_rfl
  exact (integrable_map_measure hmap.aestronglyMeasurable hX.aemeasurable).mp hmap

/-- Unbiasedness of the noisy component `B_s^*(r)` under standard normal coordinate noise. -/
theorem integral_noisyFieldComponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ)
    {ξ : Fin 3 → Ω → ℝ} (hξ : ∀ s, HasLaw (ξ s) (gaussianReal 0 1) P)
    (r : EuclideanSpace ℝ (Fin 3)) (s : Fin 3) :
    ∫ ω, noisyFieldComponent B η ξ r ω s ∂P = B r s := by
  have hint : Integrable (ξ s) P := integrable_stdGaussian (hξ s)
  have hmean : ∫ ω, ξ s ω ∂P = 0 := by
    calc ∫ ω, ξ s ω ∂P
        = ∫ x, x ∂(P.map (ξ s)) := (integral_map (hξ s).aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, x ∂gaussianReal 0 1 := by rw [(hξ s).map_eq]
      _ = 0 := integral_id_gaussianReal
  simp only [noisyFieldComponent_def]
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hint.const_mul η),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hmean, mul_zero,
    add_zero, mul_one]

/-- Square-integrability of `noisyFieldComponent B η ξ r · s` under standard normal noise. -/
theorem memLp_noisyFieldComponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ)
    {ξ : Fin 3 → Ω → ℝ} (hξ : ∀ s, HasLaw (ξ s) (gaussianReal 0 1) P)
    (r : EuclideanSpace ℝ (Fin 3)) (s : Fin 3) :
    MemLp (fun ω ↦ noisyFieldComponent B η ξ r ω s) 2 P := by
  have hL2 : MemLp (ξ s) 2 P := by
    have hm : MemLp id 2 (P.map (ξ s)) := by
      rw [(hξ s).map_eq]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hξ s).aemeasurable).mp hm
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  have heq : (fun ω ↦ noisyFieldComponent B η ξ r ω s) =
      fun ω ↦ B r s * (1 + η * ξ s ω) := funext fun ω ↦ noisyFieldComponent_def B η ξ r ω s
  rw [heq]
  exact (h1.add (hL2.const_mul η)).const_mul (B r s)

/-- Exact variance `(B r s * η) ^ 2` of `noisyFieldComponent B η ξ r · s` under standard normal
coordinate noise. -/
theorem variance_noisyFieldComponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ)
    {ξ : Fin 3 → Ω → ℝ} (hξ : ∀ s, HasLaw (ξ s) (gaussianReal 0 1) P)
    (r : EuclideanSpace ℝ (Fin 3)) (s : Fin 3) :
    Var[fun ω ↦ noisyFieldComponent B η ξ r ω s; P] = (B r s * η) ^ 2 := by
  have hvarξ : Var[ξ s; P] = 1 := by
    rw [← variance_id_map (μ := P) (X := ξ s) (hξ s).aemeasurable, (hξ s).map_eq,
      variance_id_gaussianReal, NNReal.coe_one]
  have heq : (fun ω ↦ noisyFieldComponent B η ξ r ω s) =
      fun ω ↦ B r s * (1 + η * ξ s ω) := funext fun ω ↦ noisyFieldComponent_def B η ξ r ω s
  rw [heq, variance_const_mul,
    variance_const_add ((hξ s).aemeasurable.aestronglyMeasurable.const_mul η) 1,
    variance_const_mul, hvarξ]
  ring

/-- Second moment of the noisy component: `𝔼[(B_s^*(r))^2] = (1 + η^2) * B_s(r)^2`. -/
theorem integral_noisyFieldComponent_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ)
    {ξ : Fin 3 → Ω → ℝ} (hξ : ∀ s, HasLaw (ξ s) (gaussianReal 0 1) P)
    (r : EuclideanSpace ℝ (Fin 3)) (s : Fin 3) :
    ∫ ω, (noisyFieldComponent B η ξ r ω s) ^ 2 ∂P = (1 + η ^ 2) * (B r s) ^ 2 := by
  have hv := variance_eq_sub (memLp_noisyFieldComponent B η hξ r s)
  rw [variance_noisyFieldComponent B η hξ r s, integral_noisyFieldComponent B η hξ r s] at hv
  change (B r s * η) ^ 2 =
    ∫ ω, (noisyFieldComponent B η ξ r ω s) ^ 2 ∂P - (B r s) ^ 2 at hv
  linarith

/-- Squared-modulus second moment: `𝔼[d^*(r)^2] = (1 + η^2) * ‖B(r)‖^2`, holding for arbitrary
marginal standard normal components without assuming inter-component independence. -/
theorem integral_noisyModulus_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ)
    {ξ : Fin 3 → Ω → ℝ} (hξ : ∀ s, HasLaw (ξ s) (gaussianReal 0 1) P)
    (r : EuclideanSpace ℝ (Fin 3)) :
    ∫ ω, noisyModulus B η ξ r ω ^ 2 ∂P = (1 + η ^ 2) * (magneticModulus (B r)) ^ 2 := by
  have hint : ∀ s : Fin 3, Integrable (fun ω ↦ (noisyFieldComponent B η ξ r ω s) ^ 2) P :=
    fun s ↦ (memLp_noisyFieldComponent B η hξ r s).integrable_sq
  have hsum : (fun ω ↦ noisyModulus B η ξ r ω ^ 2) =
      fun ω ↦ (noisyFieldComponent B η ξ r ω 0) ^ 2 +
        ((noisyFieldComponent B η ξ r ω 1) ^ 2 + (noisyFieldComponent B η ξ r ω 2) ^ 2) := by
    ext ω; rw [noisyModulus_sq, Fin.sum_univ_three, add_assoc]
  have h12 : Integrable (fun ω ↦ (noisyFieldComponent B η ξ r ω 1) ^ 2 +
      (noisyFieldComponent B η ξ r ω 2) ^ 2) P := (hint 1).add (hint 2)
  have hint_eq : ∫ ω, noisyModulus B η ξ r ω ^ 2 ∂P =
      ∫ ω, (noisyFieldComponent B η ξ r ω 0) ^ 2 ∂P +
        (∫ ω, (noisyFieldComponent B η ξ r ω 1) ^ 2 ∂P +
          ∫ ω, (noisyFieldComponent B η ξ r ω 2) ^ 2 ∂P) := by
    rw [hsum, integral_add (f := fun ω ↦ (noisyFieldComponent B η ξ r ω 0) ^ 2)
        (g := fun ω ↦ (noisyFieldComponent B η ξ r ω 1) ^ 2 +
          (noisyFieldComponent B η ξ r ω 2) ^ 2) (hint 0) h12,
      integral_add (f := fun ω ↦ (noisyFieldComponent B η ξ r ω 1) ^ 2)
        (g := fun ω ↦ (noisyFieldComponent B η ξ r ω 2) ^ 2) (hint 1) (hint 2)]
  rw [hint_eq, integral_noisyFieldComponent_sq B η hξ r 0,
    integral_noisyFieldComponent_sq B η hξ r 1, integral_noisyFieldComponent_sq B η hξ r 2,
    magneticModulus_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Unbiasedness of the noise-variance-rescaled squared-modulus estimator
`(1 + η ^ 2)⁻¹ * ∫ ω, noisyModulus ... ^ 2 ∂P = (magneticModulus (B r)) ^ 2`. -/
theorem unbiased_noisyModulus_sq_estimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (η : ℝ)
    {ξ : Fin 3 → Ω → ℝ} (hξ : ∀ s, HasLaw (ξ s) (gaussianReal 0 1) P)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (1 + η ^ 2)⁻¹ * ∫ ω, noisyModulus B η ξ r ω ^ 2 ∂P = (magneticModulus (B r)) ^ 2 := by
  rw [integral_noisyModulus_sq B η hξ r, inv_mul_cancel_left₀ (by positivity)]

/-- Concrete 3D product standard-Gaussian witness on
`Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)` with `η = 0.05`, `B0 = 59500`, `κ₀ = 0.05`, and
shallow spherical anomaly at `shallowSensorPoint`. -/
theorem noisyModulus_shallowSensor_gaussian_witness :
    let P : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1)
    let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      magneticField 59500 (inducingDir (Real.pi / 2) 0) shallowSurveyDomain
        (piecewiseSusceptibility 0.05 shallowAnomalyBall)
    let ξ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun s ω ↦ ω s
    IsProbabilityMeasure P ∧
      (∀ s, HasLaw (ξ s) (gaussianReal 0 1) P) ∧
      0 < (magneticModulus (B shallowSensorPoint)) ^ 2 ∧
      ∫ ω, noisyModulus B 0.05 ξ shallowSensorPoint ω ^ 2 ∂P =
        (1 + (0.05 : ℝ) ^ 2) * (magneticModulus (B shallowSensorPoint)) ^ 2 := by
  intro P B ξ
  have hP : IsProbabilityMeasure P := inferInstance
  have hξ : ∀ s, HasLaw (ξ s) (gaussianReal 0 1) P := fun s ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 3 ↦ (gaussianReal 0 1 : Measure ℝ)) s
    exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  exact ⟨hP, hξ, sq_pos_of_pos magneticModulus_shallowSurveyDomain_pos,
    integral_noisyModulus_sq B 0.05 hξ shallowSensorPoint⟩

end NoiseModel

/-! ### 2. Numerical setup, meshes, geometry, and depth attenuation -/

section BenchmarkGeometry

/-- Shallow rectangular mesh cell count `41 * 41 * 21 = 35301`. -/
def shallowGridCellCount : ℕ := 41 * 41 * 21

/-- Explicit evaluation `shallowGridCellCount = 35301` of the `41 × 41 × 21` mesh cell count. -/
theorem shallowGridCellCount_eq : shallowGridCellCount = 35301 := by norm_num [shallowGridCellCount]

/-- Cubic deep rectangular mesh cell count `41 * 41 * 41 = 68921`. -/
def cubicGridCellCount : ℕ := 41 * 41 * 41

/-- Explicit evaluation `cubicGridCellCount = 68921` of the `41 × 41 × 41` mesh cell count. -/
theorem cubicGridCellCount_eq : cubicGridCellCount = 68921 := by norm_num [cubicGridCellCount]

/-- Shallow and cubic measurement count `10000 = 50 * 200` (`n = 50` batches of size `b = 200`). -/
theorem shallowSurveyBatchCount : (10000 : ℕ) = 50 * 200 := by norm_num

/-- Deep cubic computational domain `[0, 1] × [0, 1] × [-1, 0]` in `ℝ³`. -/
def cubicSurveyDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r' : EuclideanSpace ℝ (Fin 3) |
    r' 0 ∈ Set.Icc (0 : ℝ) 1 ∧ r' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ r' 2 ∈ Set.Icc (-1 : ℝ) 0}

lemma cubicSurveyDomain_def :
    cubicSurveyDomain =
      {r' : EuclideanSpace ℝ (Fin 3) |
        r' 0 ∈ Set.Icc (0 : ℝ) 1 ∧ r' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ r' 2 ∈ Set.Icc (-1 : ℝ) 0} := rfl

/-- Inclusion of `shallowSurveyDomain` (`[0, 1] × [0, 1] × [-0.5, 0]`) inside
`cubicSurveyDomain` (`[0, 1] × [0, 1] × [-1, 0]`). -/
theorem shallowSurveyDomain_subset_cubicSurveyDomain :
    shallowSurveyDomain ⊆ cubicSurveyDomain := by
  intro r' hr'
  rw [shallowSurveyDomain_def] at hr'
  rw [cubicSurveyDomain_def]
  exact ⟨hr'.1, hr'.2.1, ⟨by linarith [hr'.2.2.1], hr'.2.2.2⟩⟩

/-- Shallow measurement surface `[0, 1] × [0, 1] × {0.1}` at elevation `z = 0.1`. -/
def shallowMeasurementSurface : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r : EuclideanSpace ℝ (Fin 3) |
    r 0 ∈ Set.Icc (0 : ℝ) 1 ∧ r 1 ∈ Set.Icc (0 : ℝ) 1 ∧ r 2 = (0.1 : ℝ)}

lemma shallowMeasurementSurface_def :
    shallowMeasurementSurface =
      {r : EuclideanSpace ℝ (Fin 3) |
        r 0 ∈ Set.Icc (0 : ℝ) 1 ∧ r 1 ∈ Set.Icc (0 : ℝ) 1 ∧ r 2 = (0.1 : ℝ)} := rfl

/-- The reference sensor point `shallowSensorPoint` lies on `shallowMeasurementSurface`. -/
theorem shallowSensorPoint_mem_shallowMeasurementSurface :
    shallowSensorPoint ∈ shallowMeasurementSurface := by
  rw [shallowMeasurementSurface_def]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp; norm_num

/-- Wide cubic measurement surface `[-1, 2] × [-1, 2] × {0.1}` at elevation `z = 0.1`. -/
def cubicMeasurementSurface : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r : EuclideanSpace ℝ (Fin 3) |
    r 0 ∈ Set.Icc (-1 : ℝ) 2 ∧ r 1 ∈ Set.Icc (-1 : ℝ) 2 ∧ r 2 = (0.1 : ℝ)}

lemma cubicMeasurementSurface_def :
    cubicMeasurementSurface =
      {r : EuclideanSpace ℝ (Fin 3) |
        r 0 ∈ Set.Icc (-1 : ℝ) 2 ∧ r 1 ∈ Set.Icc (-1 : ℝ) 2 ∧ r 2 = (0.1 : ℝ)} := rfl

/-- Inclusion of `shallowMeasurementSurface` (`[0, 1] × [0, 1] × {0.1}`) inside
`cubicMeasurementSurface` (`[-1, 2] × [-1, 2] × {0.1}`). -/
theorem shallowMeasurementSurface_subset_cubicMeasurementSurface :
    shallowMeasurementSurface ⊆ cubicMeasurementSurface := by
  intro r hr
  rw [shallowMeasurementSurface_def] at hr
  rw [cubicMeasurementSurface_def]
  exact ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩,
    ⟨by linarith [hr.2.1.1], by linarith [hr.2.1.2]⟩, hr.2.2⟩

/-- Repaired ascending `21`-layer depth coordinates `z ∈ [-0.5, 0]` for the shallow `41 × 41 × 21`
mesh. -/
noncomputable def shallowZLayerAscending (h : Fin 21) : ℝ := zLayerAscending 0.5 21 h

/-- Every depth coordinate `shallowZLayerAscending h` (`h : Fin 21`) lies in `[-0.5, 0]`. -/
theorem shallowZLayerAscending_mem (h : Fin 21) :
    shallowZLayerAscending h ∈ Set.Icc (-0.5 : ℝ) 0 :=
  zLayerAscending_mem_depthInterval (by norm_num : (0 : ℝ) ≤ 0.5) (by omega) h

/-- The `21`-layer shallow depth grid `shallowZLayerAscending` is strictly increasing. -/
theorem strictMono_shallowZLayerAscending : StrictMono shallowZLayerAscending :=
  strictMono_zLayerAscending (by norm_num : (0 : ℝ) < 0.5) (by omega)

/-- Repaired ascending `41`-layer depth coordinates `z ∈ [-1, 0]` for the cubic `41 × 41 × 41`
mesh. -/
noncomputable def cubicZLayerAscending (h : Fin 41) : ℝ := zLayerAscending 1 41 h

/-- Every depth coordinate `cubicZLayerAscending h` (`h : Fin 41`) lies in `[-1, 0]`. -/
theorem cubicZLayerAscending_mem (h : Fin 41) :
    cubicZLayerAscending h ∈ Set.Icc (-1 : ℝ) 0 :=
  zLayerAscending_mem_depthInterval (by norm_num : (0 : ℝ) ≤ 1) (by omega) h

/-- The `41`-layer cubic depth grid `cubicZLayerAscending` is strictly increasing. -/
theorem strictMono_cubicZLayerAscending : StrictMono cubicZLayerAscending :=
  strictMono_zLayerAscending (by norm_num : (0 : ℝ) < 1) (by omega)

/-- Axis-aligned cubic anomaly source `[0.675, 0.825] × [0.125, 0.275] × [-0.375, -0.225]`
centered at `(0.75, 0.2, -0.3)` with side length `0.15`. -/
def example1Cube : Set (EuclideanSpace ℝ (Fin 3)) :=
  boxRegion ![0.675, 0.125, -0.375] ![0.825, 0.275, -0.225]

/-- Open spherical anomaly source centered at `(0.8, 0.75, -0.2)` with radius `0.1`. -/
noncomputable def example1Sphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball (WithLp.toLp 2 ![0.8, 0.75, -0.2]) 0.1

/-- The cubic anomaly region `example1Cube` is contained in `shallowSurveyDomain`. -/
theorem example1Cube_subset_shallowSurveyDomain : example1Cube ⊆ shallowSurveyDomain := by
  intro r' hr'
  rw [example1Cube, mem_boxRegion_iff] at hr'
  rw [shallowSurveyDomain_def]
  have h0 := hr' 0; have h1 := hr' 1; have h2 := hr' 2
  dsimp at h0 h1 h2
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

private lemma coord_sub_lt_of_mem_ball {c r' : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ}
    (hr' : r' ∈ Metric.ball c ρ) (i : Fin 3) : |r' i - c i| < ρ := by
  rw [Metric.mem_ball, dist_eq_norm] at hr'
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (r' - c) i).trans_lt hr'

/-- The spherical anomaly ball `example1Sphere` is contained in `shallowSurveyDomain`. -/
theorem example1Sphere_subset_shallowSurveyDomain : example1Sphere ⊆ shallowSurveyDomain := by
  intro r' hr'
  have h0 := abs_lt.mp (coord_sub_lt_of_mem_ball hr' 0)
  have h1 := abs_lt.mp (coord_sub_lt_of_mem_ball hr' 1)
  have h2 := abs_lt.mp (coord_sub_lt_of_mem_ball hr' 2)
  change -0.1 < r' 0 - 0.8 ∧ r' 0 - 0.8 < 0.1 at h0
  change -0.1 < r' 1 - 0.75 ∧ r' 1 - 0.75 < 0.1 at h1
  change -0.1 < r' 2 - (-0.2) ∧ r' 2 - (-0.2) < 0.1 at h2
  rw [shallowSurveyDomain_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Axis-aligned cubic anomaly source `[0.675, 0.825] × [0.125, 0.275] × [-0.275, -0.125]`
centered at `(0.75, 0.2, -0.2)` with side length `0.15`. -/
def example3Cube : Set (EuclideanSpace ℝ (Fin 3)) :=
  boxRegion ![0.675, 0.125, -0.275] ![0.825, 0.275, -0.125]

/-- Open spherical anomaly source centered at `(0.8, 0.75, -0.35)` with radius `0.1`. -/
noncomputable def example3Sphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball (WithLp.toLp 2 ![0.8, 0.75, -0.35]) 0.1

/-- Open vertical slab `{r' | r' 0 ∈ (0.1, 0.3)}` in `ℝ³`. -/
def example3PrismRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r' : EuclideanSpace ℝ (Fin 3) | r' 0 ∈ Set.Ioo (0.1 : ℝ) 0.3}

/-- The cubic anomaly region `example3Cube` is contained in `shallowSurveyDomain`. -/
theorem example3Cube_subset_shallowSurveyDomain : example3Cube ⊆ shallowSurveyDomain := by
  intro r' hr'
  rw [example3Cube, mem_boxRegion_iff] at hr'
  rw [shallowSurveyDomain_def]
  have h0 := hr' 0; have h1 := hr' 1; have h2 := hr' 2
  dsimp at h0 h1 h2
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- The spherical anomaly ball `example3Sphere` is contained in `shallowSurveyDomain`. -/
theorem example3Sphere_subset_shallowSurveyDomain : example3Sphere ⊆ shallowSurveyDomain := by
  intro r' hr'
  have h0 := abs_lt.mp (coord_sub_lt_of_mem_ball hr' 0)
  have h1 := abs_lt.mp (coord_sub_lt_of_mem_ball hr' 1)
  have h2 := abs_lt.mp (coord_sub_lt_of_mem_ball hr' 2)
  change -0.1 < r' 0 - 0.8 ∧ r' 0 - 0.8 < 0.1 at h0
  change -0.1 < r' 1 - 0.75 ∧ r' 1 - 0.75 < 0.1 at h1
  change -0.1 < r' 2 - (-0.35) ∧ r' 2 - (-0.35) < 0.1 at h2
  rw [shallowSurveyDomain_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The slab `example3PrismRegion` (`0.1 < x < 0.3`) is disjoint from both `example3Cube` and
`example3Sphere`. -/
theorem example3_disjoint_prism_and_bodies :
    Disjoint example3PrismRegion example3Cube ∧ Disjoint example3PrismRegion example3Sphere := by
  refine ⟨Set.disjoint_left.mpr fun r' hrp hrc ↦ ?_, Set.disjoint_left.mpr fun r' hrp hrs ↦ ?_⟩
  · rw [example3Cube, mem_boxRegion_iff] at hrc
    have hx := hrc 0; dsimp at hx; exact absurd hrp.2 (not_lt.mpr (by linarith [hx.1]))
  · have h0 := abs_lt.mp (coord_sub_lt_of_mem_ball hrs 0)
    change -0.1 < r' 0 - 0.8 ∧ r' 0 - 0.8 < 0.1 at h0
    exact absurd hrp.2 (not_lt.mpr (by linarith))

/-- Deep open spherical anomaly source centered at `(0.75, 0.75, -0.7)` with radius `0.1`. -/
noncomputable def example4DeepSphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball (WithLp.toLp 2 ![0.75, 0.75, -0.7]) 0.1

/-- The deep spherical anomaly ball `example4DeepSphere` is contained in `cubicSurveyDomain`. -/
theorem example4DeepSphere_subset_cubicSurveyDomain :
    example4DeepSphere ⊆ cubicSurveyDomain := by
  intro r' hr'
  have h0 := abs_lt.mp (coord_sub_lt_of_mem_ball hr' 0)
  have h1 := abs_lt.mp (coord_sub_lt_of_mem_ball hr' 1)
  have h2 := abs_lt.mp (coord_sub_lt_of_mem_ball hr' 2)
  change -0.1 < r' 0 - 0.75 ∧ r' 0 - 0.75 < 0.1 at h0
  change -0.1 < r' 1 - 0.75 ∧ r' 1 - 0.75 < 0.1 at h1
  change -0.1 < r' 2 - (-0.7) ∧ r' 2 - (-0.7) < 0.1 at h2
  rw [cubicSurveyDomain_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact inverse-cubic vertical kernel attenuation between shallow (`z = -0.2`, distance `0.3`
from `z = 0.1`) and deep (`z = -0.7`, distance `0.8` from `z = 0.1`) sources directly beneath a
vertical-field sensor: `|K_2(shallow)| / |K_2(deep)| = (0.8 / 0.3)^3 = 512 / 27`. -/
theorem kernel_vertical_depth_attenuation_ratio :
    let b0Hat := inducingDir (Real.pi / 2) 0
    let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.75, 0.75, 0.1]
    let rShallow : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.75, 0.75, -0.2]
    let rDeep : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.75, 0.75, -0.7]
    magneticKernel b0Hat r rShallow 2 = -2000 / 27 ∧
      magneticKernel b0Hat r rDeep 2 = -125 / 32 ∧
      magneticKernel b0Hat r rShallow 2 / magneticKernel b0Hat r rDeep 2 = 512 / 27 := by
  intro b0Hat r rShallow rDeep
  have hdS : r - rShallow = WithLp.toLp 2 ![0, 0, (0.3 : ℝ)] := by
    ext i; fin_cases i
    · simp [r, rShallow]
    · simp [r, rShallow]
    · simp [r, rShallow]; norm_num
  have hdD : r - rDeep = WithLp.toLp 2 ![0, 0, (0.8 : ℝ)] := by
    ext i; fin_cases i
    · simp [r, rDeep]
    · simp [r, rDeep]
    · simp [r, rDeep]; norm_num
  have hnS : ‖r - rShallow‖ = (0.3 : ℝ) := by
    rw [hdS, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hs : (‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0.3 : ℝ)‖ ^ 2 : ℝ) = (0.3 : ℝ) ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]; norm_num
    change Real.sqrt (‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0.3 : ℝ)‖ ^ 2) = 0.3
    rw [hs, Real.sqrt_sq (by norm_num)]
  have hnD : ‖r - rDeep‖ = (0.8 : ℝ) := by
    rw [hdD, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hs : (‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0.8 : ℝ)‖ ^ 2 : ℝ) = (0.8 : ℝ) ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]; norm_num
    change Real.sqrt (‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0.8 : ℝ)‖ ^ 2) = 0.8
    rw [hs, Real.sqrt_sq (by norm_num)]
  have hkS : magneticKernel b0Hat r rShallow 2 = -2000 / 27 := by
    rw [show b0Hat = inducingDir (Real.pi / 2) 0 from rfl, inducingDir_pi_div_two_zero,
      magneticKernel_def, hnS]
    change (0.3 : ℝ)⁻¹ ^ 3 * ((3 * ⟪-EuclideanSpace.single 2 (1 : ℝ), r - rShallow⟫ /
        (0.3 : ℝ) ^ 2) * (r - rShallow) 2 -
        (-(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2)) = -2000 / 27
    simp only [inner_neg_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one,
      one_mul, PiLp.single_apply, ↓reduceIte, hdS]
    change (0.3 : ℝ)⁻¹ ^ 3 * ((3 * (-((0.3 : ℝ))) / (0.3 : ℝ) ^ 2) * (0.3 : ℝ) - (-1)) =
      -2000 / 27
    norm_num
  have hkD : magneticKernel b0Hat r rDeep 2 = -125 / 32 := by
    rw [show b0Hat = inducingDir (Real.pi / 2) 0 from rfl, inducingDir_pi_div_two_zero,
      magneticKernel_def, hnD]
    change (0.8 : ℝ)⁻¹ ^ 3 * ((3 * ⟪-EuclideanSpace.single 2 (1 : ℝ), r - rDeep⟫ /
        (0.8 : ℝ) ^ 2) * (r - rDeep) 2 -
        (-(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2)) = -125 / 32
    simp only [inner_neg_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one,
      one_mul, PiLp.single_apply, ↓reduceIte, hdD]
    change (0.8 : ℝ)⁻¹ ^ 3 * ((3 * (-((0.8 : ℝ))) / (0.8 : ℝ) ^ 2) * (0.8 : ℝ) - (-1)) =
      -125 / 32
    norm_num
  refine ⟨hkS, hkD, by rw [hkS, hkD]; norm_num⟩

end BenchmarkGeometry

/-! ### 3. Initial level-set errata and repaired initial geometries (Errata 5 and 6) -/

section InitialLevelSets

/-- Sign-inverted shallow ellipsoidal level-set function
`1 - √((x - 0.5)^2 / 0.35^2 + (y - 0.5)^2 / 0.35^2 + (z - 0.25)^2 / 0.15^2)` centered at elevation
`z = 0.25` above `shallowSurveyDomain`. -/
noncomputable def shallowInitialPhiPaper (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - Real.sqrt ((r 0 - 0.5) ^ 2 / 0.35 ^ 2 + (r 1 - 0.5) ^ 2 / 0.35 ^ 2 +
    (r 2 - 0.25) ^ 2 / 0.15 ^ 2)

lemma shallowInitialPhiPaper_def (r : EuclideanSpace ℝ (Fin 3)) :
    shallowInitialPhiPaper r =
      1 - Real.sqrt ((r 0 - 0.5) ^ 2 / 0.35 ^ 2 + (r 1 - 0.5) ^ 2 / 0.35 ^ 2 +
        (r 2 - 0.25) ^ 2 / 0.15 ^ 2) := rfl

/-- On `shallowSurveyDomain` (`z ∈ [-0.5, 0]`), `shallowInitialPhiPaper r < 0` holds everywhere,
so the zero level set of `shallowInitialPhiPaper` does not intersect `shallowSurveyDomain`. -/
theorem shallowInitialPhiPaper_neg_on_shallowSurveyDomain :
    ∀ r ∈ shallowSurveyDomain, shallowInitialPhiPaper r < 0 := by
  intro r hr
  rw [shallowSurveyDomain_def] at hr
  have hz : r 2 ≤ 0 := hr.2.2.2
  have hz_sq : (0.25 : ℝ) ^ 2 ≤ (r 2 - 0.25) ^ 2 := by nlinarith
  have h2 : (5 / 3 : ℝ) ^ 2 ≤ (r 2 - 0.25) ^ 2 / 0.15 ^ 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.15 ^ 2)]; nlinarith
  have hrad : (5 / 3 : ℝ) ^ 2 ≤ (r 0 - 0.5) ^ 2 / 0.35 ^ 2 + (r 1 - 0.5) ^ 2 / 0.35 ^ 2 +
      (r 2 - 0.25) ^ 2 / 0.15 ^ 2 := by
    have h0 : 0 ≤ (r 0 - 0.5) ^ 2 / 0.35 ^ 2 := by positivity
    have h1 : 0 ≤ (r 1 - 0.5) ^ 2 / 0.35 ^ 2 := by positivity
    linarith
  have hsqrt : (5 / 3 : ℝ) ≤ Real.sqrt ((r 0 - 0.5) ^ 2 / 0.35 ^ 2 +
      (r 1 - 0.5) ^ 2 / 0.35 ^ 2 + (r 2 - 0.25) ^ 2 / 0.15 ^ 2) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)] using Real.sqrt_le_sqrt hrad
  rw [shallowInitialPhiPaper_def]; linarith

/-- Ellipsoidal initial level-set function
`1 - √((x - 0.5)^2 / 0.35^2 + (y - 0.5)^2 / 0.35^2 + (z + 0.25)^2 / 0.15^2)` centered at
`(0.5, 0.5, -0.25)` inside `shallowSurveyDomain`. -/
noncomputable def shallowInitialPhiRepaired (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - Real.sqrt ((r 0 - 0.5) ^ 2 / 0.35 ^ 2 + (r 1 - 0.5) ^ 2 / 0.35 ^ 2 +
    (r 2 + 0.25) ^ 2 / 0.15 ^ 2)

lemma shallowInitialPhiRepaired_def (r : EuclideanSpace ℝ (Fin 3)) :
    shallowInitialPhiRepaired r =
      1 - Real.sqrt ((r 0 - 0.5) ^ 2 / 0.35 ^ 2 + (r 1 - 0.5) ^ 2 / 0.35 ^ 2 +
        (r 2 + 0.25) ^ 2 / 0.15 ^ 2) := rfl

/-- The ellipsoid center `shallowAnomalyCenter` lies in `shallowSurveyDomain` and satisfies
`shallowInitialPhiRepaired shallowAnomalyCenter = 1`. -/
theorem shallowInitialPhiRepaired_center_pos :
    shallowAnomalyCenter ∈ shallowSurveyDomain ∧
      shallowInitialPhiRepaired shallowAnomalyCenter = 1 := by
  refine ⟨shallowAnomalyBall_subset_shallowSurveyDomain
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10)), ?_⟩
  rw [shallowInitialPhiRepaired_def]
  norm_num

/-- The point `(0.5, 0.5, -0.1)` lies in `shallowSurveyDomain` and on the zero level set of
`shallowInitialPhiRepaired`. -/
theorem shallowInitialPhiRepaired_zeroLevel_mem :
    let pTop : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.5, 0.5, -0.1]
    pTop ∈ shallowSurveyDomain ∧ shallowInitialPhiRepaired pTop = 0 := by
  intro pTop
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · change (0 : ℝ) ≤ 0.5; norm_num
  · change (0.5 : ℝ) ≤ 1; norm_num
  · change (0 : ℝ) ≤ 0.5; norm_num
  · change (0.5 : ℝ) ≤ 1; norm_num
  · change (-0.5 : ℝ) ≤ -0.1; norm_num
  · change (-0.1 : ℝ) ≤ 0; norm_num
  · rw [shallowInitialPhiRepaired_def]
    simp only [pTop, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-- Sign-inverted cubic spherical level-set function
`0.4 - √((x - 0.5)^2 + (y - 0.5)^2 + (z - 0.5)^2)` centered at elevation `z = 0.5` above
`cubicSurveyDomain`. -/
noncomputable def cubicInitialPhiPaper (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  0.4 - Real.sqrt ((r 0 - 0.5) ^ 2 + (r 1 - 0.5) ^ 2 + (r 2 - 0.5) ^ 2)

lemma cubicInitialPhiPaper_def (r : EuclideanSpace ℝ (Fin 3)) :
    cubicInitialPhiPaper r =
      0.4 - Real.sqrt ((r 0 - 0.5) ^ 2 + (r 1 - 0.5) ^ 2 + (r 2 - 0.5) ^ 2) := rfl

/-- On `cubicSurveyDomain` (`z ∈ [-1, 0]`), `cubicInitialPhiPaper r < 0` holds everywhere, so the
zero level set of `cubicInitialPhiPaper` does not intersect `cubicSurveyDomain`. -/
theorem cubicInitialPhiPaper_neg_on_cubicSurveyDomain :
    ∀ r ∈ cubicSurveyDomain, cubicInitialPhiPaper r < 0 := by
  intro r hr
  rw [cubicSurveyDomain_def] at hr
  have hz : r 2 ≤ 0 := hr.2.2.2
  have h2 : (0.5 : ℝ) ^ 2 ≤ (r 2 - 0.5) ^ 2 := by nlinarith
  have hrad : (0.5 : ℝ) ^ 2 ≤ (r 0 - 0.5) ^ 2 + (r 1 - 0.5) ^ 2 + (r 2 - 0.5) ^ 2 := by
    have h0 : 0 ≤ (r 0 - 0.5) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (r 1 - 0.5) ^ 2 := sq_nonneg _
    linarith
  have hsqrt : (0.5 : ℝ) ≤ Real.sqrt ((r 0 - 0.5) ^ 2 + (r 1 - 0.5) ^ 2 + (r 2 - 0.5) ^ 2) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.5)] using Real.sqrt_le_sqrt hrad
  rw [cubicInitialPhiPaper_def]; linarith

/-- Spherical initial level-set function `0.4 - √((x - 0.5)^2 + (y - 0.5)^2 + (z + 0.5)^2)` of
radius `0.4` centered at `(0.5, 0.5, -0.5)` inside `cubicSurveyDomain`. -/
noncomputable def cubicInitialPhiRepaired (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  0.4 - Real.sqrt ((r 0 - 0.5) ^ 2 + (r 1 - 0.5) ^ 2 + (r 2 + 0.5) ^ 2)

lemma cubicInitialPhiRepaired_def (r : EuclideanSpace ℝ (Fin 3)) :
    cubicInitialPhiRepaired r =
      0.4 - Real.sqrt ((r 0 - 0.5) ^ 2 + (r 1 - 0.5) ^ 2 + (r 2 + 0.5) ^ 2) := rfl

/-- The sphere center `(0.5, 0.5, -0.5)` lies in `cubicSurveyDomain` and satisfies
`cubicInitialPhiRepaired (0.5, 0.5, -0.5) = 0.4`. -/
theorem cubicInitialPhiRepaired_center_pos :
    let pCenter : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.5, 0.5, -0.5]
    pCenter ∈ cubicSurveyDomain ∧ cubicInitialPhiRepaired pCenter = 0.4 := by
  intro pCenter
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · change (0 : ℝ) ≤ 0.5; norm_num
  · change (0.5 : ℝ) ≤ 1; norm_num
  · change (0 : ℝ) ≤ 0.5; norm_num
  · change (0.5 : ℝ) ≤ 1; norm_num
  · change (-1 : ℝ) ≤ -0.5; norm_num
  · change (-0.5 : ℝ) ≤ 0; norm_num
  · rw [cubicInitialPhiRepaired_def]
    simp only [pCenter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-- The point `(0.5, 0.5, -0.1)` lies in `cubicSurveyDomain` and on the zero level set of
`cubicInitialPhiRepaired`. -/
theorem cubicInitialPhiRepaired_zeroLevel_mem :
    let pTop : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.5, 0.5, -0.1]
    pTop ∈ cubicSurveyDomain ∧ cubicInitialPhiRepaired pTop = 0 := by
  intro pTop
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · change (0 : ℝ) ≤ 0.5; norm_num
  · change (0.5 : ℝ) ≤ 1; norm_num
  · change (0 : ℝ) ≤ 0.5; norm_num
  · change (0.5 : ℝ) ≤ 1; norm_num
  · change (-1 : ℝ) ≤ -0.1; norm_num
  · change (-0.1 : ℝ) ≤ 0; norm_num
  · rw [cubicInitialPhiRepaired_def]
    simp only [pTop, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hsq :
        (0.5 - 0.5 : ℝ) ^ 2 + (0.5 - 0.5) ^ 2 + (-0.1 + 0.5) ^ 2 = (0.4 : ℝ) ^ 2 := by
      norm_num
    change (0.4 : ℝ) - Real.sqrt
      ((0.5 - 0.5 : ℝ) ^ 2 + (0.5 - 0.5) ^ 2 + (-0.1 + 0.5) ^ 2) = 0
    rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num

end InitialLevelSets

end Papers.arxiv_2201_03964
