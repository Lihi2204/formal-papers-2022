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

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Papers.arxiv_2201_03964.ForwardModel

import PaperLib.Geometry.Euclidean.SignedDistance.Differential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Variational Data-Fitting Objective, First Variations, and Mini-Batch Operators

Continuous variational objective, rigorous directional first variations, empirical discretization,
and mini-batch stochastic gradient operators for level-set inversion of three-dimensional magnetic
modulus data:

1. **Continuous data misfit, surface probability measure, and $H^1$ regularization**:
   `pointwiseMisfit`, `surfaceMisfit`, `surfaceProbabilityMeasure`, `h1Regularization`, and
   `totalObjective`, with probability normalization, expectation equivalence, nonnegativity, and
   almost-everywhere identifiability of zero misfit.
2. **Rigorous first variations and 3D rectangular Green's first identity**:
   `firstVariation_h1Regularization`, divergence integration by parts
   `integral_inner_gradient_boxRegion_eq` on `boxRegion a b` yielding
   `firstVariation_h1Regularization_eq_neg_laplacian_of_zeroBoundary`, susceptibility chain-rule
   variations `hasDerivAt_magneticComponent_add_smul` and
   `hasDerivAt_magneticModulus_and_pointwiseMisfit`, surface integral differentiation
   `hasDerivAt_surfaceMisfit`, smoothed-Heaviside forward variation
   `hasDerivAt_pointwiseMisfit_smoothedHeaviside`, and the coupled total-objective variation
   `hasDerivAt_smoothedTotalObjective_eq_zeroBoundary` with 3D shallow-survey witnesses.
3. **Empirical discretization and mini-batch gradient operators**: `empiricalMisfit`,
   `miniBatchMisfit`, `pointwiseMisfitGrad`, `empiricalGradient`, `miniBatchGradient`, and
   `miniBatchEvolutionRHS`, together with coordinate double-sum expansions matching the discrete
   evolution PDE.

## Main declarations

* `pointwiseMisfit`, `surfaceMisfit`, `surfaceProbabilityMeasure`, `h1Regularization`,
  `totalObjective`, `isProbabilityMeasure_surfaceProbabilityMeasure`,
  `surfaceProbabilityMeasure_expectation_eq_surfaceMisfit`, `surfaceMisfit_eq_zero_iff_ae`.
* `firstVariation_h1Regularization`, `boxRegion`, `boxBoundaryFlux`,
  `integral_inner_gradient_boxRegion_eq`,
  `firstVariation_h1Regularization_eq_neg_laplacian_of_zeroBoundary`.
* `hasDerivAt_pointwiseMisfit_left`, `hasDerivAt_magneticComponent_add_smul`,
  `hasDerivAt_magneticField_add_smul`, `hasDerivAt_magneticModulus_and_pointwiseMisfit`,
  `hasDerivAt_surfaceMisfit`, `pointwiseMisfitGrad`,
  `hasDerivAt_pointwiseMisfit_smoothedHeaviside`, `smoothedTotalObjective`,
  `hasDerivAt_smoothedTotalObjective_eq_zeroBoundary`,
  `hasDerivAt_pointwiseMisfit_shallowAnomalyBall_logistic`,
  `hasDerivAt_smoothedTotalObjective_shallow_witness`.
* `empiricalMisfit`, `miniBatchMisfit`, `empiricalGradient`, `miniBatchGradient`,
  `empiricalGradient_pointwiseMisfitGrad_apply`, `miniBatchGradient_pointwiseMisfitGrad_apply`,
  `miniBatchEvolutionRHS`.

## Source correspondence

* `\label{eqn7}`–`\label{eqn11}` (`paper.tex`, lines 113–136):
  `pointwiseMisfit`, `surfaceMisfit`, `surfaceProbabilityMeasure`,
  `isProbabilityMeasure_surfaceProbabilityMeasure`,
  `surfaceProbabilityMeasure_expectation_eq_surfaceMisfit`, `surfaceMisfit_eq_zero_iff_ae`,
  `h1Regularization`, `totalObjective`.
* `\label{eqn12}`–`\label{eqn17}`, `\label{eqn_gradient}` (`paper.tex`, lines 139–168):
  `firstVariation_h1Regularization`, `boxRegion`, `boxBoundaryFlux`,
  `integral_inner_gradient_boxRegion_eq`,
  `firstVariation_h1Regularization_eq_neg_laplacian_of_zeroBoundary`,
  `hasDerivAt_pointwiseMisfit_left`, `hasDerivAt_magneticComponent_add_smul`,
  `hasDerivAt_magneticField_add_smul`, `hasDerivAt_magneticModulus_and_pointwiseMisfit`,
  `hasDerivAt_surfaceMisfit`, `pointwiseMisfitGrad`,
  `hasDerivAt_pointwiseMisfit_smoothedHeaviside`, `smoothedTotalObjective`,
  `hasDerivAt_smoothedTotalObjective_eq_zeroBoundary`,
  `hasDerivAt_smoothedTotalObjective_shallow_witness`.
* `\label{eqn18}`–`\label{eqn22}` (`paper.tex`, lines 169–187): `empiricalMisfit`,
  `miniBatchMisfit`, `empiricalGradient`, `miniBatchGradient`,
  `empiricalGradient_pointwiseMisfitGrad_apply`, `miniBatchGradient_pointwiseMisfitGrad_apply`,
  `miniBatchEvolutionRHS`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2201_03964

/-! ### Continuous data misfit, surface probability measure, and $H^1$ regularization -/

/-- Pointwise quadratic data misfit `(1 / 2) * (d - dStar) ^ 2` between predicted modulus `d`
and measured modulus `dStar`. -/
noncomputable def pointwiseMisfit (d dStar : ℝ) : ℝ := (1 / 2) * (d - dStar) ^ 2

lemma pointwiseMisfit_def (d dStar : ℝ) : pointwiseMisfit d dStar = (1 / 2) * (d - dStar) ^ 2 := rfl
@[simp, grind =] lemma pointwiseMisfit_self (d : ℝ) : pointwiseMisfit d d = 0 := by
  simp [pointwiseMisfit_def]

/-- `pointwiseMisfit` is symmetric in predicted and measured values. -/
theorem pointwiseMisfit_symm (d dStar : ℝ) : pointwiseMisfit d dStar = pointwiseMisfit dStar d := by
  rw [pointwiseMisfit_def, pointwiseMisfit_def]; ring

/-- `pointwiseMisfit d dStar` is nonnegative for all `d, dStar : ℝ`. -/
theorem pointwiseMisfit_nonneg (d dStar : ℝ) : 0 ≤ pointwiseMisfit d dStar := by
  rw [pointwiseMisfit_def]; positivity

/-- `pointwiseMisfit d dStar` vanishes if and only if `d = dStar`. -/
@[simp, grind =] theorem pointwiseMisfit_eq_zero_iff {d dStar : ℝ} :
    pointwiseMisfit d dStar = 0 ↔ d = dStar := by
  rw [pointwiseMisfit_def, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]; norm_num

/-- Surface-averaged $L^2$ data-fitting functional
`(μ Γ).toReal⁻¹ * ∫ r in Γ, pointwiseMisfit (d r) (dStar r) ∂μ` over `Γ ⊆ ℝ³`. -/
noncomputable def surfaceMisfit (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) (d dStar : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (μ Γ).toReal⁻¹ * ∫ r in Γ, pointwiseMisfit (d r) (dStar r) ∂μ

lemma surfaceMisfit_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) (d dStar : EuclideanSpace ℝ (Fin 3) → ℝ) :
    surfaceMisfit μ Γ d dStar =
      (μ Γ).toReal⁻¹ * ∫ r in Γ, pointwiseMisfit (d r) (dStar r) ∂μ := rfl

@[simp, grind =] lemma surfaceMisfit_self (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) (d : EuclideanSpace ℝ (Fin 3) → ℝ) :
    surfaceMisfit μ Γ d d = 0 := by simp [surfaceMisfit_def]

/-- `surfaceMisfit μ Γ d dStar` is always nonnegative. -/
theorem surfaceMisfit_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) (d dStar : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ surfaceMisfit μ Γ d dStar :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun r ↦ pointwiseMisfit_nonneg (d r) (dStar r))

/-- Uniform probability measure `(μ Γ)⁻¹ • μ.restrict Γ` on the measurement surface `Γ ⊆ ℝ³`. -/
noncomputable def surfaceProbabilityMeasure (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (μ Γ)⁻¹ • μ.restrict Γ

lemma surfaceProbabilityMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) :
    surfaceProbabilityMeasure μ Γ = (μ Γ)⁻¹ • μ.restrict Γ := rfl

/-- When `μ Γ ≠ 0` and `μ Γ ≠ ⊤`, `surfaceProbabilityMeasure μ Γ` is a probability measure. -/
theorem isProbabilityMeasure_surfaceProbabilityMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    (hμ0 : μ Γ ≠ 0) (hμtop : μ Γ ≠ ⊤) :
    IsProbabilityMeasure (surfaceProbabilityMeasure μ Γ) where
  measure_univ := by
    rw [surfaceProbabilityMeasure_def, smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel hμ0 hμtop]

/-- Integrating against `surfaceProbabilityMeasure μ Γ` equals the `(μ Γ).toReal⁻¹`-normalized
surface integral over `Γ`. -/
theorem integral_surfaceProbabilityMeasure (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ : Set (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ r, g r ∂surfaceProbabilityMeasure μ Γ = (μ Γ).toReal⁻¹ * ∫ r in Γ, g r ∂μ := by
  rw [surfaceProbabilityMeasure_def, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

/-- The expectation of `r ↦ pointwiseMisfit (d r) (dStar r)` under `surfaceProbabilityMeasure μ Γ`
equals `surfaceMisfit μ Γ d dStar`. -/
theorem surfaceProbabilityMeasure_expectation_eq_surfaceMisfit
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (Γ : Set (EuclideanSpace ℝ (Fin 3)))
    (d dStar : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (∫ r, pointwiseMisfit (d r) (dStar r) ∂surfaceProbabilityMeasure μ Γ) =
      surfaceMisfit μ Γ d dStar :=
  integral_surfaceProbabilityMeasure μ Γ (fun r ↦ pointwiseMisfit (d r) (dStar r))

/-- On `Γ` with `μ Γ ≠ 0` and `μ Γ ≠ ⊤`, an integrable `surfaceMisfit μ Γ d dStar` vanishes iff
`d =ᵐ[μ.restrict Γ] dStar`. -/
theorem surfaceMisfit_eq_zero_iff_ae {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    {Γ : Set (EuclideanSpace ℝ (Fin 3))} {d dStar : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hμ0 : μ Γ ≠ 0) (hμtop : μ Γ ≠ ⊤)
    (hInt : IntegrableOn (fun r ↦ pointwiseMisfit (d r) (dStar r)) Γ μ) :
    surfaceMisfit μ Γ d dStar = 0 ↔ d =ᵐ[μ.restrict Γ] dStar := by
  have hpos : 0 < (μ Γ).toReal := ENNReal.toReal_pos hμ0 hμtop
  rw [surfaceMisfit_def, mul_eq_zero, inv_eq_zero]
  simp only [hpos.ne', false_or]
  rw [integral_eq_zero_iff_of_nonneg (fun r ↦ pointwiseMisfit_nonneg (d r) (dStar r)) hInt]
  exact ⟨fun h ↦ h.mono fun _ hr ↦ pointwiseMisfit_eq_zero_iff.mp hr,
    fun h ↦ h.mono fun _ hr ↦ pointwiseMisfit_eq_zero_iff.mpr hr⟩

/-- $H^1$-seminorm regularization `(1 / 2) * ∫ r' in Ω, ‖gradient φ r'‖ ^ 2` on `Ω ⊆ ℝ³`. -/
noncomputable def h1Regularization (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / 2) * ∫ r' in Ω, ‖gradient φ r'‖ ^ 2

lemma h1Regularization_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    h1Regularization Ω φ = (1 / 2) * ∫ r' in Ω, ‖gradient φ r'‖ ^ 2 := rfl

@[simp, grind =] lemma h1Regularization_empty (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    h1Regularization ∅ φ = 0 := by simp [h1Regularization_def]

@[simp] lemma h1Regularization_const (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    h1Regularization Ω (fun _ ↦ c) = 0 := by
  have h0 : ∀ r' : EuclideanSpace ℝ (Fin 3),
      gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) r' = 0 := fun _ ↦ by simp [gradient]
  simp [h1Regularization_def, h0]

/-- `h1Regularization Ω φ` is nonnegative for every domain `Ω` and function `φ`. -/
theorem h1Regularization_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) : 0 ≤ h1Regularization Ω φ :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Total variational level-set objective `E_t(φ) = E(φ) + α * E_r(φ)`. -/
noncomputable def totalObjective (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ Ω : Set (EuclideanSpace ℝ (Fin 3))) (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ α : ℝ) (φ dStar : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  surfaceMisfit μ Γ
      (fun r ↦ magneticModulus (magneticField B0 b0Hat Ω (levelSetSusceptibility κ₀ φ) r)) dStar +
    α * h1Regularization Ω φ

lemma totalObjective_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ Ω : Set (EuclideanSpace ℝ (Fin 3))) (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ α : ℝ) (φ dStar : EuclideanSpace ℝ (Fin 3) → ℝ) :
    totalObjective μ Γ Ω B0 b0Hat κ₀ α φ dStar =
      surfaceMisfit μ Γ
        (fun r ↦ magneticModulus (magneticField B0 b0Hat Ω (levelSetSusceptibility κ₀ φ) r)) dStar +
      α * h1Regularization Ω φ := rfl

/-- When `0 ≤ α`, `totalObjective` is nonnegative. -/
theorem totalObjective_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ Ω : Set (EuclideanSpace ℝ (Fin 3))) (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ : ℝ) {α : ℝ} (hα : 0 ≤ α) (φ dStar : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ totalObjective μ Γ Ω B0 b0Hat κ₀ α φ dStar :=
  add_nonneg (surfaceMisfit_nonneg _ _ _ _) (mul_nonneg hα (h1Regularization_nonneg _ _))

/-! ### First variations of $H^1$ regularization and 3D rectangular Green's first identity -/

private lemma gradient_add_const_mul {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (t : ℝ)
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    gradient (fun y ↦ φ y + t * ψ y) x = gradient φ x + t • gradient ψ x := by
  have h1 := hasGradientAt_iff_hasFDerivAt.mp hφ.hasGradientAt
  have h2 := hasGradientAt_iff_hasFDerivAt.mp hψ.hasGradientAt
  have h12 := h1.fun_add (h2.const_mul t)
  refine (hasGradientAt_iff_hasFDerivAt.mpr (h12.congr_fderiv ?_)).gradient
  ext v; simp

/-- Exact directional first variation of `h1Regularization Ω` along `t ↦ φ + t • ψ` at `t = 0`. -/
theorem firstVariation_h1Regularization {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΩ : MeasurableSet Ω)
    (hφ : ∀ r' ∈ Ω, DifferentiableAt ℝ φ r') (hψ : ∀ r' ∈ Ω, DifferentiableAt ℝ ψ r')
    (hIntφ : IntegrableOn (fun r' ↦ ‖gradient φ r'‖ ^ 2) Ω)
    (hIntInner : IntegrableOn (fun r' ↦ ⟪gradient φ r', gradient ψ r'⟫) Ω)
    (hIntψ : IntegrableOn (fun r' ↦ ‖gradient ψ r'‖ ^ 2) Ω) :
    HasDerivAt (fun t ↦ h1Regularization Ω (fun r' ↦ φ r' + t * ψ r'))
      (∫ r' in Ω, ⟪gradient φ r', gradient ψ r'⟫) 0 := by
  set I₁ : ℝ := ∫ r' in Ω, ⟪gradient φ r', gradient ψ r'⟫
  set I₂ : ℝ := ∫ r' in Ω, ‖gradient ψ r'‖ ^ 2
  have hquad : ∀ t : ℝ, h1Regularization Ω (fun r' ↦ φ r' + t * ψ r') =
      (h1Regularization Ω φ + t * I₁) + (1 / 2) * (t ^ 2 * I₂) := fun t ↦ by
    have hcongr : ∫ r' in Ω, ‖gradient (fun y ↦ φ y + t * ψ y) r'‖ ^ 2 =
        ∫ r' in Ω, ((‖gradient φ r'‖ ^ 2 + (2 * t) * ⟪gradient φ r', gradient ψ r'⟫) +
          t ^ 2 * ‖gradient ψ r'‖ ^ 2) :=
      setIntegral_congr_fun hΩ fun r' hr' ↦ by
        rw [gradient_add_const_mul t (hφ r' hr') (hψ r' hr'), norm_add_sq_real,
          real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have ha1 := integral_add (hIntφ.add (hIntInner.const_mul (2 * t))) (hIntψ.const_mul (t ^ 2))
    have ha2 := integral_add hIntφ (hIntInner.const_mul (2 * t))
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [h1Regularization_def, h1Regularization_def, hcongr, ha1, ha2,
      integral_const_mul, integral_const_mul]
    dsimp [I₁, I₂]; ring
  rw [funext hquad]
  have hd1 := ((hasDerivAt_id (0 : ℝ)).mul_const I₁).const_add (h1Regularization Ω φ)
  have hd2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const I₂).const_mul (1 / 2)
  exact (hd1.fun_add hd2).congr_deriv (by ring)

/-- Closed three-dimensional rectangular box `{x ∈ ℝ³ | ∀ i, x i ∈ [a i, b i]}`. -/
def boxRegion (a b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | ∀ i, x i ∈ Set.Icc (a i) (b i)}

lemma boxRegion_def (a b : Fin 3 → ℝ) :
    boxRegion a b = {x : EuclideanSpace ℝ (Fin 3) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

@[simp, grind =] lemma mem_boxRegion_iff {a b : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ boxRegion a b ↔ ∀ i, x i ∈ Set.Icc (a i) (b i) := Iff.rfl

/-- `boxRegion a b` equals the preimage of `Set.Icc a b` under `WithLp.ofLp`. -/
lemma boxRegion_eq_preimage_ofLp (a b : Fin 3 → ℝ) :
    boxRegion a b = WithLp.ofLp ⁻¹' Set.Icc a b := by
  ext x; simp only [mem_boxRegion_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def]; exact forall_and

/-- `boxRegion a b` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_boxRegion (a b : Fin 3 → ℝ) : IsCompact (boxRegion a b) := by
  let eL : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have himg : boxRegion a b = eL.symm '' Set.Icc a b := by
    rw [boxRegion_eq_preimage_ofLp]
    change eL.toHomeomorph ⁻¹' Set.Icc a b = _
    rw [← Homeomorph.image_symm eL.toHomeomorph]; rfl
  rw [himg]; exact isCompact_Icc.image eL.symm.continuous

/-- `boxRegion a b` is measurable in `EuclideanSpace ℝ (Fin 3)`. -/
theorem measurableSet_boxRegion (a b : Fin 3 → ℝ) : MeasurableSet (boxRegion a b) :=
  (isCompact_boxRegion a b).isClosed.measurableSet

/-- `shallowSurveyDomain` coincides with `boxRegion ![0, 0, -0.5] ![1, 1, 0]`. -/
theorem shallowSurveyDomain_eq_boxRegion :
    shallowSurveyDomain = boxRegion ![0, 0, -0.5] ![1, 1, 0] := by
  ext r'
  rw [shallowSurveyDomain_def, Set.mem_ofPred_eq, mem_boxRegion_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩

/-- Outward normal boundary flux of `ψ • gradient φ` across the six faces of `boxRegion a b`. -/
noncomputable def boxBoundaryFlux (a b : Fin 3 → ℝ) (φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ψ (WithLp.toLp 2 (i.insertNth (b i) y)) *
          gradient φ (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
      ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ψ (WithLp.toLp 2 (i.insertNth (a i) y)) *
          gradient φ (WithLp.toLp 2 (i.insertNth (a i) y)) i)

lemma boxBoundaryFlux_def (a b : Fin 3 → ℝ) (φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    boxBoundaryFlux a b φ ψ =
      ∑ i : Fin 3,
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            ψ (WithLp.toLp 2 (i.insertNth (b i) y)) *
              gradient φ (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
          ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            ψ (WithLp.toLp 2 (i.insertNth (a i) y)) *
              gradient φ (WithLp.toLp 2 (i.insertNth (a i) y)) i) := rfl

/-- Three-dimensional Green's first identity on `boxRegion a b`: integrating `⟪∇φ, ∇ψ⟫` over
`boxRegion a b` (`a ≤ b`) equals `-∫ ψ * Δφ` plus `boxBoundaryFlux a b φ ψ`. -/
theorem integral_inner_gradient_boxRegion_eq {a b : Fin 3 → ℝ} (hle : a ≤ b)
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hgrad : ∀ x ∈ boxRegion a b, DifferentiableAt ℝ (gradient φ) x)
    (hψ : ∀ x ∈ boxRegion a b, DifferentiableAt ℝ ψ x)
    (hInt_inner : IntegrableOn (fun x ↦ ⟪gradient φ x, gradient ψ x⟫) (boxRegion a b))
    (hInt_div : IntegrableOn
      (fun x ↦ ψ x * EuclideanGeometry.euclideanDiv (gradient φ) x) (boxRegion a b)) :
    (∫ x in boxRegion a b, ⟪gradient φ x, gradient ψ x⟫) =
      -(∫ x in boxRegion a b, ψ x * EuclideanGeometry.euclideanDiv (gradient φ) x) +
        boxBoundaryFlux a b φ ψ := by
  let eL : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
  have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ ψ x • gradient φ x
  have hdiv_pt : ∀ x ∈ boxRegion a b, EuclideanGeometry.euclideanDiv F x =
      ⟪gradient φ x, gradient ψ x⟫ + ψ x * EuclideanGeometry.euclideanDiv (gradient φ) x :=
    fun x hx ↦ by rw [EuclideanGeometry.euclideanDiv_smul (hψ x hx) (hgrad x hx), real_inner_comm]
  have hInt_Fdiv : IntegrableOn (EuclideanGeometry.euclideanDiv F) (boxRegion a b) :=
    (hInt_inner.add hInt_div).congr_fun
      (fun x hx ↦ (hdiv_pt x hx).symm) (measurableSet_boxRegion a b)
  have hsum_eq : (∫ x in boxRegion a b, ⟪gradient φ x, gradient ψ x⟫) +
      (∫ x in boxRegion a b, ψ x * EuclideanGeometry.euclideanDiv (gradient φ) x) =
      ∫ x in boxRegion a b, EuclideanGeometry.euclideanDiv F x := by
    rw [← integral_add hInt_inner hInt_div]
    exact setIntegral_congr_fun (measurableSet_boxRegion a b) fun x hx ↦ (hdiv_pt x hx).symm
  have hsingle : ∀ i : Fin 3,
      eL.symm (Pi.single i 1) = (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)) := by
    intro i; ext j; simp [eL, PiLp.single_apply]
  have htrans : ∫ x in boxRegion a b, EuclideanGeometry.euclideanDiv F x =
      ∫ y in Set.Icc a b, EuclideanGeometry.euclideanDiv F (eL.symm y) := by
    rw [boxRegion_eq_preimage_ofLp]
    change ∫ x in eL ⁻¹' Set.Icc a b, EuclideanGeometry.euclideanDiv F x = _
    rw [← he_vol.setIntegral_preimage_emb he_emb
      (fun y ↦ EuclideanGeometry.euclideanDiv F (eL.symm y))]
    simp [eL]
  have hdiv_box : ∫ y in Set.Icc a b, EuclideanGeometry.euclideanDiv F (eL.symm y) =
      boxBoundaryFlux a b φ ψ := by
    let f : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i y ↦ F (eL.symm y) i
    let f' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ :=
      fun i y ↦ (fderiv ℝ (fun z ↦ F z i) (eL.symm y)).comp eL.symm.toContinuousLinearMap
    have hmem : ∀ {y : Fin 3 → ℝ}, y ∈ Set.Icc a b → eL.symm y ∈ boxRegion a b := fun hy ↦ by
      rw [boxRegion_eq_preimage_ofLp]; exact hy
    have hHc : ∀ i : Fin 3, ContinuousOn (f i) (Set.Icc a b) := fun i y hy ↦ by
      have hx := hmem hy
      have hFi : ContinuousAt (fun z ↦ F z i) (eL.symm y) :=
        (hψ _ hx).continuousAt.mul
          (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.continuousAt).comp
            (hgrad _ hx).continuousAt)
      exact (hFi.comp eL.symm.continuous.continuousAt).continuousWithinAt
    have hHd : ∀ y ∈ (Set.pi Set.univ fun i : Fin 3 ↦ Set.Ioo (a i) (b i)) \ (∅ : Set (Fin 3 → ℝ)),
        ∀ i : Fin 3, HasFDerivAt (f i) (f' i y) y := fun y hy i ↦ by
      have hx := hmem ⟨fun j ↦ (hy.1 j trivial).1.le, fun j ↦ (hy.1 j trivial).2.le⟩
      have hFdiff : DifferentiableAt ℝ (fun z ↦ F z i) (eL.symm y) :=
        (hψ _ hx).mul (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt).comp _
          (hgrad _ hx))
      exact hFdiff.hasFDerivAt.comp y eL.symm.hasFDerivAt
    have hDF_eq : (fun y ↦ ∑ i : Fin 3, f' i y (Pi.single i 1)) =
        fun y ↦ EuclideanGeometry.euclideanDiv F (eL.symm y) := by
      ext y; rw [EuclideanGeometry.euclideanDiv_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [f', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsingle]
    have hHi : IntegrableOn (fun y ↦ ∑ i : Fin 3, f' i y (Pi.single i 1)) (Set.Icc a b) := by
      rw [hDF_eq]
      have hpre := hInt_Fdiv
      rw [boxRegion_eq_preimage_ofLp] at hpre
      have hcomp : (fun x ↦ EuclideanGeometry.euclideanDiv F (eL.symm (eL x))) =
          EuclideanGeometry.euclideanDiv F := funext fun x ↦ by simp
      rw [← hcomp] at hpre
      exact (he_vol.integrableOn_comp_preimage he_emb).mp hpre
    have hmain := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle
      f f' ∅ Set.countable_empty hHc hHd hHi
    rw [hDF_eq] at hmain
    exact hmain
  linarith [hsum_eq, htrans, hdiv_box]

/-- When either `ψ` vanishes or the normal coordinate of `gradient φ` vanishes on all six faces of
`boxRegion a b`, `boxBoundaryFlux a b φ ψ` equals `0`. -/
theorem boxBoundaryFlux_eq_zero {a b : Fin 3 → ℝ} {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hbc : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
        (ψ (WithLp.toLp 2 (i.insertNth (b i) y)) = 0 ∨
          gradient φ (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0) ∧
        (ψ (WithLp.toLp 2 (i.insertNth (a i) y)) = 0 ∨
          gradient φ (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0)) :
    boxBoundaryFlux a b φ ψ = 0 := by
  rw [boxBoundaryFlux_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hup : ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ψ (WithLp.toLp 2 (i.insertNth (b i) y)) *
        gradient φ (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro y hy; rcases (hbc i y hy).1 with h0 | h0 <;> simp [h0]
  have hlo : ∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      ψ (WithLp.toLp 2 (i.insertNth (a i) y)) *
        gradient φ (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro y hy; rcases (hbc i y hy).2 with h0 | h0 <;> simp [h0]
  rw [hup, hlo, sub_self]

/-- On `boxRegion a b` (`a ≤ b`) under vanishing Dirichlet (`ψ = 0`) or homogeneous Neumann
(`(∇φ)_i = 0`) boundary conditions on all six faces, the first variation of `h1Regularization`
equals `-∫ r' in boxRegion a b, ψ r' * Δφ(r')`. -/
theorem firstVariation_h1Regularization_eq_neg_laplacian_of_zeroBoundary
    {a b : Fin 3 → ℝ} (hle : a ≤ b) {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : ∀ x ∈ boxRegion a b, DifferentiableAt ℝ φ x)
    (hgrad : ∀ x ∈ boxRegion a b, DifferentiableAt ℝ (gradient φ) x)
    (hψ : ∀ x ∈ boxRegion a b, DifferentiableAt ℝ ψ x)
    (hInt_ψ_sq : IntegrableOn (fun x ↦ ‖gradient ψ x‖ ^ 2) (boxRegion a b))
    (hInt_inner : IntegrableOn (fun x ↦ ⟪gradient φ x, gradient ψ x⟫) (boxRegion a b))
    (hInt_div : IntegrableOn
      (fun x ↦ ψ x * EuclideanGeometry.euclideanDiv (gradient φ) x) (boxRegion a b))
    (hbc : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
        (ψ (WithLp.toLp 2 (i.insertNth (b i) y)) = 0 ∨
          gradient φ (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0) ∧
        (ψ (WithLp.toLp 2 (i.insertNth (a i) y)) = 0 ∨
          gradient φ (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0)) :
    HasDerivAt (fun t ↦ h1Regularization (boxRegion a b) (fun r' ↦ φ r' + t * ψ r'))
      (-∫ r' in boxRegion a b, ψ r' * EuclideanGeometry.euclideanDiv (gradient φ) r') 0 := by
  have hInt_φ_sq : IntegrableOn (fun x ↦ ‖gradient φ x‖ ^ 2) (boxRegion a b) :=
    ((continuous_norm.pow 2).comp_continuousOn
      fun x hx ↦ (hgrad x hx).continuousAt.continuousWithinAt).integrableOn_compact
      (isCompact_boxRegion a b)
  have hvar := firstVariation_h1Regularization (measurableSet_boxRegion a b) hφ hψ
    hInt_φ_sq hInt_inner hInt_ψ_sq
  have hgreen := integral_inner_gradient_boxRegion_eq hle hgrad hψ hInt_inner hInt_div
  rw [boxBoundaryFlux_eq_zero hbc, add_zero] at hgreen
  rwa [hgreen] at hvar

/-! ### Forward magnetic susceptibility and smoothed-Heaviside directional variations -/

/-- Derivative of `u ↦ pointwiseMisfit u dStar` with respect to `u`. -/
theorem hasDerivAt_pointwiseMisfit_left (d dStar : ℝ) :
    HasDerivAt (fun u ↦ pointwiseMisfit u dStar) (d - dStar) d :=
  ((((hasDerivAt_id d).sub_const dStar).pow 2).const_mul (1 / 2)).congr_deriv
    (by dsimp only [id_eq]; ring)

private lemma hasDerivAt_pointwiseMisfit_comp {f : ℝ → ℝ} {f' dStar t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t ↦ pointwiseMisfit (f t) dStar) ((f t₀ - dStar) * f') t₀ :=
  ((((hf.sub_const dStar).pow 2).const_mul (1 / 2)).congr_deriv (by ring))

/-- Directional derivative of `magneticComponent` under `κ + t • η` at `t = 0`. -/
theorem hasDerivAt_magneticComponent_add_smul (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {κ η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (s : Fin 3) {r : EuclideanSpace ℝ (Fin 3)}
    (hInt_κ : IntegrableOn (fun r' ↦ κ r' * magneticKernel b0Hat r r' s) Ω)
    (hInt_η : IntegrableOn (fun r' ↦ η r' * magneticKernel b0Hat r r' s) Ω) :
    HasDerivAt (fun t ↦ magneticComponent B0 b0Hat Ω (fun r' ↦ κ r' + t * η r') s r)
      (magneticComponent B0 b0Hat Ω η s r) 0 := by
  have hlin : ∀ t : ℝ, magneticComponent B0 b0Hat Ω (fun r' ↦ κ r' + t * η r') s r =
      magneticComponent B0 b0Hat Ω κ s r + t * magneticComponent B0 b0Hat Ω η s r := fun t ↦ by
    have ht_int : IntegrableOn (fun r' ↦ (t • η) r' * magneticKernel b0Hat r r' s) Ω :=
      (integrable_congr (Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)).mp
        (hInt_η.const_mul t)
    change magneticComponent B0 b0Hat Ω (κ + t • η) s r = _
    rw [magneticComponent_add B0 b0Hat s hInt_κ ht_int, magneticComponent_smul]
  rw [funext hlin]
  exact (((hasDerivAt_id (0 : ℝ)).mul_const
    (magneticComponent B0 b0Hat Ω η s r)).const_add
    (magneticComponent B0 b0Hat Ω κ s r)).congr_deriv (one_mul _)

/-- Directional derivative of `magneticField` under `κ + t • η` at `t = 0`. -/
theorem hasDerivAt_magneticField_add_smul (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {κ η : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)}
    (hInt_κ : IntegrableOn (fun r' ↦ κ r' • magneticKernel b0Hat r r') Ω)
    (hInt_η : IntegrableOn (fun r' ↦ η r' • magneticKernel b0Hat r r') Ω) :
    HasDerivAt (fun t ↦ magneticField B0 b0Hat Ω (fun r' ↦ κ r' + t * η r') r)
      (magneticField B0 b0Hat Ω η r) 0 := by
  have hlin : ∀ t : ℝ, magneticField B0 b0Hat Ω (fun r' ↦ κ r' + t * η r') r =
      magneticField B0 b0Hat Ω κ r + t • magneticField B0 b0Hat Ω η r := fun t ↦ by
    have ht_int : IntegrableOn (fun r' ↦ (t • η) r' • magneticKernel b0Hat r r') Ω :=
      (integrable_congr (Eventually.of_forall fun _ ↦ (mul_smul _ _ _).symm)).mp
        (hInt_η.smul t)
    change magneticField B0 b0Hat Ω (κ + t • η) r = _
    rw [magneticField_add B0 b0Hat hInt_κ ht_int, magneticField_smul]
  rw [funext hlin]
  exact (((hasDerivAt_id (0 : ℝ)).smul_const
    (magneticField B0 b0Hat Ω η r)).const_add
    (magneticField B0 b0Hat Ω κ r)).congr_deriv (one_smul _ _)

private lemma hasDerivAt_magneticModulus_comp {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {g' : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ} (hg : HasDerivAt g g' t₀) (hne : g t₀ ≠ 0) :
    HasDerivAt (fun t ↦ magneticModulus (g t))
      (∑ s : Fin 3, (g t₀ s / magneticModulus (g t₀)) * g' s) t₀ := by
  have hnorm_ne : ‖g t₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hsqrt := (hg.hasFDerivAt.norm_sq.sqrt (pow_ne_zero 2 hnorm_ne)).hasDerivAt
  rw [show (fun t ↦ √(‖g t‖ ^ 2)) = fun t ↦ magneticModulus (g t) from
      funext fun _ ↦ by rw [Real.sqrt_sq (norm_nonneg _), magneticModulus_def],
    Real.sqrt_sq (norm_nonneg _)] at hsqrt
  refine hsqrt.congr_deriv ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply, smul_eq_mul]
  rw [nsmul_eq_mul, Nat.cast_ofNat, one_div, PiLp.inner_apply, magneticModulus_def]
  simp only [RCLike.inner_apply, conj_trivial]
  calc (2 * ‖g t₀‖)⁻¹ * (2 * ∑ x : Fin 3, g' x * g t₀ x)
      = (∑ x : Fin 3, g' x * g t₀ x) / ‖g t₀‖ := by field_simp
    _ = ∑ s : Fin 3, g t₀ s / ‖g t₀‖ * g' s := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Chain-rule first variation of `magneticModulus` and `pointwiseMisfit` along `κ + t • η` at an
observation point `r` where `B(r) ≠ 0`. -/
theorem hasDerivAt_magneticModulus_and_pointwiseMisfit
    (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {κ η dStar : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)}
    (hInt_κ : IntegrableOn (fun r' ↦ κ r' • magneticKernel b0Hat r r') Ω)
    (hInt_η : IntegrableOn (fun r' ↦ η r' • magneticKernel b0Hat r r') Ω)
    (hB : magneticField B0 b0Hat Ω κ r ≠ 0) :
    HasDerivAt
        (fun t ↦ magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ r' + t * η r') r))
        ((B0 / (4 * Real.pi)) *
          ∑ s : Fin 3,
            (magneticField B0 b0Hat Ω κ r s /
                magneticModulus (magneticField B0 b0Hat Ω κ r)) *
              ∫ r' in Ω, η r' * magneticKernel b0Hat r r' s) 0 ∧
      HasDerivAt
        (fun t ↦ pointwiseMisfit
          (magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ r' + t * η r') r)) (dStar r))
        ((magneticModulus (magneticField B0 b0Hat Ω κ r) - dStar r) * (B0 / (4 * Real.pi)) *
          ∑ s : Fin 3,
            (magneticField B0 b0Hat Ω κ r s /
                magneticModulus (magneticField B0 b0Hat Ω κ r)) *
              ∫ r' in Ω, η r' * magneticKernel b0Hat r r' s) 0 := by
  have hB0_eq : magneticField B0 b0Hat Ω (fun r' ↦ κ r' + (0 : ℝ) * η r') r =
      magneticField B0 b0Hat Ω κ r := by simp
  have hmod_raw := hasDerivAt_magneticModulus_comp
    (hasDerivAt_magneticField_add_smul B0 b0Hat hInt_κ hInt_η) (by rwa [hB0_eq])
  rw [hB0_eq] at hmod_raw
  have hmod : HasDerivAt
      (fun t ↦ magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ r' + t * η r') r))
      ((B0 / (4 * Real.pi)) *
        ∑ s : Fin 3,
          (magneticField B0 b0Hat Ω κ r s /
              magneticModulus (magneticField B0 b0Hat Ω κ r)) *
            ∫ r' in Ω, η r' * magneticKernel b0Hat r r' s) 0 :=
    hmod_raw.congr_deriv <| by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [magneticField_apply_eq_magneticComponent B0 b0Hat s hInt_η, magneticComponent_def]; ring
  refine ⟨hmod, (hasDerivAt_pointwiseMisfit_comp (dStar := dStar r) hmod).congr_deriv ?_⟩
  rw [hB0_eq]; ring

/-- Differentiation of `surfaceMisfit μ Γ (d t) dStar` under the surface integral at `t = 0`. -/
theorem hasDerivAt_surfaceMisfit {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    {Γ : Set (EuclideanSpace ℝ (Fin 3))} {d d' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {dStar bound : EuclideanSpace ℝ (Fin 3) → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ))
    (hmeas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun r ↦ pointwiseMisfit (d t r) (dStar r)) (μ.restrict Γ))
    (hint0 : IntegrableOn (fun r ↦ pointwiseMisfit (d 0 r) (dStar r)) Γ μ)
    (hmeas' : AEStronglyMeasurable (fun r ↦ (d 0 r - dStar r) * d' 0 r) (μ.restrict Γ))
    (hbound : ∀ᵐ r ∂μ.restrict Γ, ∀ t ∈ s, |(d t r - dStar r) * d' t r| ≤ bound r)
    (hbound_int : IntegrableOn bound Γ μ)
    (hdiff : ∀ᵐ r ∂μ.restrict Γ, ∀ t ∈ s, HasDerivAt (d · r) (d' t r) t) :
    HasDerivAt (fun t ↦ surfaceMisfit μ Γ (d t) dStar)
      (∫ r, (d 0 r - dStar r) * d' 0 r ∂surfaceProbabilityMeasure μ Γ) 0 := by
  have hF_diff : ∀ᵐ r ∂μ.restrict Γ, ∀ t ∈ s,
      HasDerivAt (fun u ↦ pointwiseMisfit (d u r) (dStar r))
        ((d t r - dStar r) * d' t r) t :=
    hdiff.mono fun r hr t ht ↦ hasDerivAt_pointwiseMisfit_comp (hr t ht)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint0 hmeas'
    (by simpa [Real.norm_eq_abs] using hbound) hbound_int hF_diff).2
  rw [integral_surfaceProbabilityMeasure]
  exact hmain.const_mul (μ Γ).toReal⁻¹

/-- Pointwise spatial sensitivity field
`((B0 * κ₀) / (4 * π)) * deltaPhi r' * ∑ s : Fin 3, (B(r)_s / d(r)) * (d(r) - d*(r)) * K_s(r, r')`
for sensor location `r` and domain point `r'`. -/
noncomputable def pointwiseMisfitGrad (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ : ℝ) (deltaPhi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (r r' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((B0 * κ₀) / (4 * Real.pi)) * deltaPhi r' *
    ∑ s : Fin 3,
      (B r s / magneticModulus (B r)) * (magneticModulus (B r) - dStar r) *
        magneticKernel b0Hat r r' s

lemma pointwiseMisfitGrad_def (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ : ℝ) (deltaPhi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (r r' : EuclideanSpace ℝ (Fin 3)) :
    pointwiseMisfitGrad B0 b0Hat κ₀ deltaPhi B dStar r r' =
      ((B0 * κ₀) / (4 * Real.pi)) * deltaPhi r' *
        ∑ s : Fin 3,
          (B r s / magneticModulus (B r)) * (magneticModulus (B r) - dStar r) *
            magneticKernel b0Hat r r' s := rfl

@[simp, grind =] lemma pointwiseMisfitGrad_zero_left (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ : ℝ) (deltaPhi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (r r' : EuclideanSpace ℝ (Fin 3)) :
    pointwiseMisfitGrad 0 b0Hat κ₀ deltaPhi B dStar r r' = 0 := by
  simp [pointwiseMisfitGrad_def]

@[simp, grind =] lemma pointwiseMisfitGrad_zero_kappa (B0 : ℝ)
    (b0Hat : EuclideanSpace ℝ (Fin 3)) (deltaPhi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (r r' : EuclideanSpace ℝ (Fin 3)) :
    pointwiseMisfitGrad B0 b0Hat 0 deltaPhi B dStar r r' = 0 := by
  simp [pointwiseMisfitGrad_def]

private lemma hasDerivAt_magneticField_smoothedHeaviside_at
    (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    {Hε hε : ℝ → ℝ} {L δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)} (t₀ : ℝ)
    (hHε : ∀ u, HasDerivAt Hε (hε u) u) (hhε_bdd : ∀ u, |hε u| ≤ L)
    (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤)
    (hδ : 0 < δ) (hdist : ∀ r' ∈ Ω, δ ≤ ‖r - r'‖)
    (hφ : IntegrableOn φ Ω) (hψ : IntegrableOn ψ Ω) :
    IntegrableOn (fun r' ↦ (κ₀ * hε (φ r' + t₀ * ψ r') * ψ r') • magneticKernel b0Hat r r') Ω ∧
      HasDerivAt
        (fun t ↦ magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r)
        (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * hε (φ r' + t₀ * ψ r') * ψ r') r) t₀ := by
  have hL0 : 0 ≤ L := (abs_nonneg (hε 0)).trans (hhε_bdd 0)
  have hH_cont : Continuous Hε := continuous_iff_continuousAt.mpr fun u ↦ (hHε u).continuousAt
  have hH_growth : ∀ u : ℝ, |Hε u| ≤ |Hε 0| + L * |u| := fun u ↦ by
    have hsub := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ ↦ (hHε v).hasDerivWithinAt)
      (fun v _ ↦ by simpa [Real.norm_eq_abs] using hhε_bdd v) trivial trivial (x := 0) (y := u)
    simp only [Real.norm_eq_abs, sub_zero] at hsub
    linarith [abs_sub_abs_le_abs_sub (Hε u) (Hε 0)]
  have hsub_ne : Ω ⊆ {r' | r ≠ r'} := fun r' hr' heq ↦ by
    have hle := hdist r' hr'; rw [heq, sub_self, norm_zero] at hle; linarith
  have hK_meas : AEStronglyMeasurable (magneticKernel b0Hat r) (volume.restrict Ω) :=
    ((continuousOn_magneticKernel b0Hat r).mono hsub_ne).aestronglyMeasurable hΩ
  let φₜ : EuclideanSpace ℝ (Fin 3) → ℝ := fun r' ↦ φ r' + t₀ * ψ r'
  have hφₜ : IntegrableOn φₜ Ω := hφ.add (hψ.const_mul t₀)
  have hκ_int : IntegrableOn (fun r' ↦ κ₀ * Hε (φₜ r')) Ω := by
    refine ((integrableOn_const (C := |κ₀| * |Hε 0|) (hs := hvol)).add
      (hφₜ.norm.const_mul (|κ₀| * L))).mono'
      ((hH_cont.comp_aestronglyMeasurable hφₜ.aestronglyMeasurable).const_mul κ₀) ?_
    filter_upwards [ae_restrict_mem hΩ] with r' _
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    nlinarith [hH_growth (φₜ r'), abs_nonneg κ₀]
  have hF0_int := integrableOn_smul_magneticKernel_of_dist b0Hat hΩ hδ hdist hκ_int
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun t r' ↦ (κ₀ * Hε (φ r' + t * ψ r')) • magneticKernel b0Hat r r'
  let F' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun t r' ↦ (κ₀ * hε (φ r' + t * ψ r') * ψ r') • magneticKernel b0Hat r r'
  let C : ℝ := |κ₀| * L * (2 * ‖b0Hat‖ * δ⁻¹ ^ 3)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict Ω) :=
    Eventually.of_forall fun t ↦
      ((hH_cont.comp_aestronglyMeasurable
        (hφ.aestronglyMeasurable.add (hψ.aestronglyMeasurable.const_mul t))).const_mul κ₀).smul
        hK_meas
  have hhε_eq : hε = deriv Hε := funext fun u ↦ (hHε u).deriv.symm
  have hF'0_meas : AEStronglyMeasurable (F' t₀) (volume.restrict Ω) := by
    have hcomp : AEStronglyMeasurable (fun r' ↦ hε (φₜ r')) (volume.restrict Ω) :=
      ((hhε_eq ▸ measurable_deriv Hε).comp_aemeasurable
        hφₜ.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact ((hcomp.const_mul κ₀).mul hψ.aestronglyMeasurable).smul hK_meas
  have hF'_bound : ∀ᵐ r' ∂volume.restrict Ω, ∀ t ∈ (Set.univ : Set ℝ), ‖F' t r'‖ ≤ C * ‖ψ r'‖ := by
    filter_upwards [ae_restrict_mem hΩ] with r' hr' t _
    have hK_le : ‖magneticKernel b0Hat r r'‖ ≤ 2 * ‖b0Hat‖ * δ⁻¹ ^ 3 :=
      (norm_magneticKernel_le b0Hat r r').trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hδ (hdist r' hr')) 3)
        (by positivity))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs (ψ r')]
    calc |κ₀| * |hε (φ r' + t * ψ r')| * ‖ψ r'‖ * ‖magneticKernel b0Hat r r'‖
        ≤ (|κ₀| * L) * ‖ψ r'‖ * (2 * ‖b0Hat‖ * δ⁻¹ ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hhε_bdd _) (abs_nonneg _)) (norm_nonneg _)) hK_le
            (norm_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) hL0) (norm_nonneg _))
      _ = C * ‖ψ r'‖ := by dsimp [C]; ring
  have hF_diff : ∀ᵐ r' ∂volume.restrict Ω, ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · r') (F' t r') t := Eventually.of_forall fun r' t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ φ r' + u * ψ r') (ψ r') t :=
      (((hasDerivAt_id t).mul_const (ψ r')).const_add (φ r')).congr_deriv (one_mul _)
    exact (((hHε (φ r' + t * ψ r')).comp t hlin).const_mul κ₀
      |>.smul_const (magneticKernel b0Hat r r')).congr_deriv (by dsimp [F']; rw [mul_assoc])
  obtain ⟨hF'0_int, hInt_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    Filter.univ_mem hF_meas hF0_int hF'0_meas hF'_bound (hψ.norm.const_mul C) hF_diff
  refine ⟨hF'0_int, (hInt_deriv.const_smul (B0 / (4 * Real.pi))).congr_deriv ?_⟩
  rw [magneticField_def]

private lemma hasDerivAt_magneticModulus_smoothedHeaviside_at
    (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    {Hε hε : ℝ → ℝ} {L δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)} (t₀ : ℝ)
    (hHε : ∀ u, HasDerivAt Hε (hε u) u) (hhε_bdd : ∀ u, |hε u| ≤ L)
    (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤)
    (hδ : 0 < δ) (hdist : ∀ r' ∈ Ω, δ ≤ ‖r - r'‖)
    (hφ : IntegrableOn φ Ω) (hψ : IntegrableOn ψ Ω)
    (hB : magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t₀ * ψ r')) r ≠ 0) :
    IntegrableOn (fun r' ↦ (κ₀ * hε (φ r' + t₀ * ψ r') * ψ r') • magneticKernel b0Hat r r') Ω ∧
      HasDerivAt
        (fun t ↦ magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r))
        ((B0 * κ₀ / (4 * Real.pi)) *
          ∑ s : Fin 3,
            (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t₀ * ψ r')) r s /
              magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t₀ * ψ r')) r)) *
            ∫ r' in Ω, hε (φ r' + t₀ * ψ r') * ψ r' * magneticKernel b0Hat r r' s) t₀ := by
  obtain ⟨hη_int, hB_deriv⟩ := hasDerivAt_magneticField_smoothedHeaviside_at B0 b0Hat κ₀ t₀
    hHε hhε_bdd hΩ hvol hδ hdist hφ hψ
  refine ⟨hη_int, (hasDerivAt_magneticModulus_comp hB_deriv hB).congr_deriv ?_⟩
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [magneticField_apply_eq_magneticComponent B0 b0Hat s hη_int, magneticComponent_def]
  have hpull : ∫ r' in Ω, κ₀ * hε (φ r' + t₀ * ψ r') * ψ r' * magneticKernel b0Hat r r' s =
      κ₀ * ∫ r' in Ω, hε (φ r' + t₀ * ψ r') * ψ r' * magneticKernel b0Hat r r' s := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun hΩ fun _ _ ↦ by ring
  rw [hpull]; ring

/-- Rigorous smoothed-Heaviside forward variation: differentiating
`t ↦ pointwiseMisfit ‖B_ε(φ + t • ψ)(r)‖ (dStar r)` at `t = 0` under bounded derivative
`|hε u| ≤ L`, positive separation `δ > 0`, finite volume `volume Ω ≠ ⊤`, integrable `φ, ψ`, and
nonzero `B_ε(r) ≠ 0` yields the exact Dirac-regularized sensitivity integral against `ψ`. -/
theorem hasDerivAt_pointwiseMisfit_smoothedHeaviside
    (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    {Hε hε : ℝ → ℝ} {L δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ ψ dStar : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hHε : ∀ u, HasDerivAt Hε (hε u) u) (hhε_bdd : ∀ u, |hε u| ≤ L)
    (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤)
    (hδ : 0 < δ) (hdist : ∀ r' ∈ Ω, δ ≤ ‖r - r'‖)
    (hφ : IntegrableOn φ Ω) (hψ : IntegrableOn ψ Ω)
    (hB : magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r')) r ≠ 0) :
    HasDerivAt
        (fun t ↦ pointwiseMisfit
          (magneticModulus
            (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r))
          (dStar r))
        (((B0 * κ₀) / (4 * Real.pi)) *
          ∑ s : Fin 3,
            (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r')) r s /
                magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r')) r)) *
              (magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r')) r) - dStar r) *
              ∫ r' in Ω, hε (φ r') * ψ r' * magneticKernel b0Hat r r' s) 0 ∧
      HasDerivAt
        (fun t ↦ pointwiseMisfit
          (magneticModulus
            (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r))
          (dStar r))
        (∫ r' in Ω,
          pointwiseMisfitGrad B0 b0Hat κ₀ (fun r' ↦ hε (φ r'))
            (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r'))) dStar r r' * ψ r') 0 := by
  have hB0 : magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + (0 : ℝ) * ψ r')) r ≠ 0 := by
    simpa using hB
  obtain ⟨hη_int0, hmod⟩ := hasDerivAt_magneticModulus_smoothedHeaviside_at B0 b0Hat κ₀ 0
    hHε hhε_bdd hΩ hvol hδ hdist hφ hψ hB0
  have hη_int : IntegrableOn
      (fun r' ↦ (κ₀ * hε (φ r') * ψ r') • magneticKernel b0Hat r r') Ω := by
    simpa using hη_int0
  let Bfield := magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r'))
  let B₀ := Bfield r
  have hfirst : HasDerivAt
      (fun t ↦ pointwiseMisfit
        (magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r))
        (dStar r))
      (((B0 * κ₀) / (4 * Real.pi)) *
        ∑ s : Fin 3,
          (B₀ s / magneticModulus B₀) * (magneticModulus B₀ - dStar r) *
            ∫ r' in Ω, hε (φ r') * ψ r' * magneticKernel b0Hat r r' s) 0 := by
    refine (hasDerivAt_pointwiseMisfit_comp (dStar := dStar r) hmod).congr_deriv ?_
    simp only [zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by dsimp [B₀, Bfield]; ring
  refine ⟨hfirst, hfirst.congr_deriv ?_⟩
  let g : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun s r' ↦
    ((B0 / (4 * Real.pi)) * (B₀ s / magneticModulus B₀) * (magneticModulus B₀ - dStar r)) *
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) s)
        ((κ₀ * hε (φ r') * ψ r') • magneticKernel b0Hat r r'))
  have hg_int : ∀ s : Fin 3, IntegrableOn (g s) Ω := fun s ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) s).integrable_comp hη_int).const_mul _
  have hpt : ∀ r' : EuclideanSpace ℝ (Fin 3),
      pointwiseMisfitGrad B0 b0Hat κ₀ (fun r' ↦ hε (φ r')) Bfield dStar r r' * ψ r' =
        (g 0 r' + g 1 r') + g 2 r' := fun r' ↦ by
    rw [pointwiseMisfitGrad_def, Fin.sum_univ_three]; dsimp [g, B₀, Bfield]; ring
  have ha1 := integral_add ((hg_int 0).add (hg_int 1)) (hg_int 2)
  have ha2 := integral_add (hg_int 0) (hg_int 1)
  dsimp only [Pi.add_apply] at ha1 ha2
  rw [setIntegral_congr_fun hΩ fun r' _ ↦ hpt r', ha1, ha2, Fin.sum_univ_three, mul_add, mul_add]
  have hterm : ∀ s : Fin 3, ∫ r' in Ω, g s r' =
      ((B0 * κ₀) / (4 * Real.pi)) *
        ((B₀ s / magneticModulus B₀) * (magneticModulus B₀ - dStar r) *
          ∫ r' in Ω, hε (φ r') * ψ r' * magneticKernel b0Hat r r' s) := fun s ↦ by
    have hpull : ∫ r' in Ω, (κ₀ * hε (φ r') * ψ r') * magneticKernel b0Hat r r' s =
        κ₀ * ∫ r' in Ω, hε (φ r') * ψ r' * magneticKernel b0Hat r r' s := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hΩ fun _ _ ↦ by ring
    dsimp only [g]
    rw [integral_const_mul,
      show ∫ a in Ω, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) s)
          ((κ₀ * hε (φ a) * ψ a) • magneticKernel b0Hat r a) =
        ∫ r' in Ω, (κ₀ * hε (φ r') * ψ r') * magneticKernel b0Hat r r' s from rfl,
      hpull]
    ring
  rw [hterm 0, hterm 1, hterm 2]

/-- Smooth logistic Heaviside regularization `(1 + exp (-u))⁻¹` taking values in `(0, 1)`. -/
noncomputable def logisticHeaviside (u : ℝ) : ℝ := (1 + Real.exp (-u))⁻¹

lemma logisticHeaviside_def (u : ℝ) : logisticHeaviside u = (1 + Real.exp (-u))⁻¹ := rfl

/-- Derivative `exp (-u) / (1 + exp (-u)) ^ 2` of `logisticHeaviside`. -/
noncomputable def logisticDirac (u : ℝ) : ℝ := Real.exp (-u) / (1 + Real.exp (-u)) ^ 2

lemma logisticDirac_def (u : ℝ) : logisticDirac u = Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := rfl

/-- `logisticHeaviside u` is strictly positive for all `u : ℝ`. -/
lemma logisticHeaviside_pos (u : ℝ) : 0 < logisticHeaviside u := by
  rw [logisticHeaviside_def]; positivity

/-- `logisticHeaviside u` is bounded above by `1` for all `u : ℝ`. -/
lemma logisticHeaviside_le_one (u : ℝ) : logisticHeaviside u ≤ 1 := by
  rw [logisticHeaviside_def]; exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-u)])

/-- `logisticHeaviside` has derivative `logisticDirac u` at every `u : ℝ`. -/
lemma hasDerivAt_logisticHeaviside (u : ℝ) :
    HasDerivAt logisticHeaviside (logisticDirac u) u :=
  (((hasDerivAt_neg u).exp.const_add 1).inv (by positivity)).congr_deriv (by
    rw [logisticDirac_def]; ring)

/-- `|logisticDirac u|` is bounded above by `1` for all `u : ℝ`. -/
lemma abs_logisticDirac_le_one (u : ℝ) : |logisticDirac u| ≤ 1 := by
  rw [logisticDirac_def, abs_of_pos (by positivity), div_le_one (by positivity)]
  nlinarith [Real.exp_pos (-u), sq_nonneg (Real.exp (-u))]

private lemma magneticField_logisticHeaviside_ne_zero_of_subset_shallowAnomalyBall
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsub : Ω ⊆ shallowAnomalyBall) (hΩ_meas : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) (hΩ_vol : volume Ω ≠ ⊤) (hθ : Continuous θ) :
    magneticField 59500 (inducingDir (Real.pi / 2) 0) Ω
      (fun r' ↦ 0.05 * logisticHeaviside (θ r')) shallowSensorPoint ≠ 0 := by
  let b0Hat := inducingDir (Real.pi / 2) 0
  intro hzero
  have hH_cont : Continuous logisticHeaviside :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_logisticHeaviside u).continuousAt
  have hdist : ∀ r' ∈ Ω, (1 / 10 : ℝ) ≤ ‖shallowSensorPoint - r'‖ := fun r' hr' ↦
    dist_shallowSensorPoint_ge_of_mem_shallowSurveyDomain r'
      (shallowAnomalyBall_subset_shallowSurveyDomain (hsub hr'))
  have hκ_int : IntegrableOn (fun r' ↦ 0.05 * logisticHeaviside (θ r')) Ω := by
    refine (integrableOn_const (C := (0.05 : ℝ)) (hs := hΩ_vol)).mono'
      ((hH_cont.comp hθ).aestronglyMeasurable.const_mul 0.05) ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with r' _
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (logisticHeaviside_pos _))]
    linarith [logisticHeaviside_le_one (θ r')]
  have hInt_vec := integrableOn_smul_magneticKernel_of_dist b0Hat hΩ_meas (by norm_num)
    hdist hκ_int
  have h2 := magneticField_apply_eq_magneticComponent 59500 b0Hat 2 hInt_vec
  rw [hzero] at h2
  have hproj : IntegrableOn
      (fun r' ↦ -(0.05 * logisticHeaviside (θ r') *
        magneticKernel b0Hat shallowSensorPoint r' 2)) Ω :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).integrable_comp hInt_vec).neg
  have hpos : 0 < ∫ r' in Ω,
      -(0.05 * logisticHeaviside (θ r') * magneticKernel b0Hat shallowSensorPoint r' 2) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hproj]
    · rw [inter_eq_self_of_subset_right fun r' hr' ↦ Function.mem_support.mpr <| ne_of_gt <| by
        have hk := magneticKernel_shallowAnomalyBall_two_neg r' (hsub hr')
        have hl := logisticHeaviside_pos (θ r')
        dsimp [b0Hat] at hk ⊢; nlinarith]
      exact hΩ_pos
    · filter_upwards [ae_restrict_mem hΩ_meas] with r' hr'
      have hk := magneticKernel_shallowAnomalyBall_two_neg r' (hsub hr')
      have hl := logisticHeaviside_pos (θ r')
      dsimp only [Pi.zero_apply, b0Hat] at hk ⊢; nlinarith
  rw [integral_neg] at hpos
  have hcomp_neg : magneticComponent 59500 b0Hat Ω
      (fun r' ↦ 0.05 * logisticHeaviside (θ r')) 2 shallowSensorPoint < 0 := by
    rw [magneticComponent_def]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  rw [← h2] at hcomp_neg; simp at hcomp_neg

/-- Concrete non-degenerate 3D shallow-survey witness verifying joint satisfiability of all
hypotheses of `hasDerivAt_pointwiseMisfit_smoothedHeaviside` on `shallowAnomalyBall`. -/
theorem hasDerivAt_pointwiseMisfit_shallowAnomalyBall_logistic :
    let b0Hat := inducingDir (Real.pi / 2) 0
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun r' ↦ 1 / 100 - ‖r' - shallowAnomalyCenter‖ ^ 2
    magneticField 59500 b0Hat shallowAnomalyBall
        (fun r' ↦ 0.05 * logisticHeaviside (φ r')) shallowSensorPoint ≠ 0 ∧
      HasDerivAt
        (fun t ↦ pointwiseMisfit
          (magneticModulus
            (magneticField 59500 b0Hat shallowAnomalyBall
              (fun r' ↦ 0.05 * logisticHeaviside (φ r' + t * (1 : ℝ))) shallowSensorPoint))
          0)
        (∫ r' in shallowAnomalyBall,
          pointwiseMisfitGrad 59500 b0Hat 0.05 (fun r' ↦ logisticDirac (φ r'))
            (magneticField 59500 b0Hat shallowAnomalyBall
              (fun r' ↦ 0.05 * logisticHeaviside (φ r')))
            (fun _ ↦ 0) shallowSensorPoint r' * (1 : ℝ)) 0 := by
  intro b0Hat φ
  have hmeas_ball : MeasurableSet shallowAnomalyBall := shallowAnomalyBall_def ▸ measurableSet_ball
  have hvol_ball : volume shallowAnomalyBall ≠ ⊤ := by
    rw [shallowAnomalyBall_def]; exact measure_ball_lt_top.ne
  have hdist_ball : ∀ r' ∈ shallowAnomalyBall, (1 / 10 : ℝ) ≤ ‖shallowSensorPoint - r'‖ :=
    fun r' hr' ↦ dist_shallowSensorPoint_ge_of_mem_shallowSurveyDomain r'
      (shallowAnomalyBall_subset_shallowSurveyDomain hr')
  have hφ_cont : Continuous φ :=
    continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)
  have hφ_int : IntegrableOn φ shallowAnomalyBall := by
    rw [shallowAnomalyBall_def]
    exact (hφ_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall shallowAnomalyCenter (1 / 10))).mono_set Metric.ball_subset_closedBall
  have hψ_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) shallowAnomalyBall :=
    integrableOn_const (hs := hvol_ball)
  have hB_ne : magneticField 59500 b0Hat shallowAnomalyBall
      (fun r' ↦ 0.05 * logisticHeaviside (φ r')) shallowSensorPoint ≠ 0 :=
    magneticField_logisticHeaviside_ne_zero_of_subset_shallowAnomalyBall Subset.rfl hmeas_ball
      volume_shallowAnomalyBall_pos hvol_ball hφ_cont
  exact ⟨hB_ne, (hasDerivAt_pointwiseMisfit_smoothedHeaviside 59500 b0Hat 0.05
    (dStar := fun _ ↦ 0) hasDerivAt_logisticHeaviside abs_logisticDirac_le_one hmeas_ball
    hvol_ball (by norm_num) hdist_ball hφ_int hψ_int hB_ne).2⟩

/-- Smoothed total variational level-set objective
`surfaceMisfit μ Γ ‖B_ε(φ)‖ dStar + α * h1Regularization Ω φ` replacing the discontinuous
Heaviside step with a smooth regularization `Hε`. -/
noncomputable def smoothedTotalObjective (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ Ω : Set (EuclideanSpace ℝ (Fin 3))) (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ α : ℝ) (Hε : ℝ → ℝ) (φ dStar : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  surfaceMisfit μ Γ
      (fun r ↦ magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r')) r)) dStar +
    α * h1Regularization Ω φ

lemma smoothedTotalObjective_def (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Γ Ω : Set (EuclideanSpace ℝ (Fin 3))) (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ α : ℝ) (Hε : ℝ → ℝ) (φ dStar : EuclideanSpace ℝ (Fin 3) → ℝ) :
    smoothedTotalObjective μ Γ Ω B0 b0Hat κ₀ α Hε φ dStar =
      surfaceMisfit μ Γ
        (fun r ↦ magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r')) r)) dStar +
      α * h1Regularization Ω φ := rfl

private lemma aestronglyMeasurable_of_hasDerivAt_zero {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {d : ℝ → α → ℝ} {d'₀ : α → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ))
    (hd_meas : ∀ t ∈ s, AEStronglyMeasurable (d t) ν)
    (hd_diff : ∀ᵐ r ∂ν, HasDerivAt (d · r) (d'₀ r) 0) :
    AEStronglyMeasurable d'₀ ν := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hpt_seq : ∀ n : ℕ, ∃ t : ℝ, t ∈ s ∧ t ≠ 0 ∧ |t| < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    let δt := min (ε / 2) (((n : ℝ) + 1)⁻¹ / 2)
    refine ⟨δt, hball ?_, (lt_min (half_pos hε) (half_pos hpos)).ne', ?_⟩
    · rw [Metric.mem_ball, dist_zero_right,
        Real.norm_of_nonneg (le_min (by positivity) (by positivity))]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · rw [abs_of_pos (lt_min (half_pos hε) (half_pos hpos))]
      exact (min_le_right _ _).trans_lt (half_lt_self hpos)
  choose seq hseq_s hseq_ne hseq_lt using hpt_seq
  have htend : Tendsto seq atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_atTop.mpr fun ε₀ hε₀ ↦ ?_, Eventually.of_forall hseq_ne⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε₀
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    have hle_N : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact (hseq_lt n).trans_le (hle_N.trans hN.le)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n r ↦ (seq n)⁻¹ * (d (seq n) r - d 0 r))
    (fun n ↦ ((hd_meas (seq n) (hseq_s n)).sub
      (hd_meas 0 (mem_of_mem_nhds hs))).const_mul (seq n)⁻¹) ?_
  filter_upwards [hd_diff] with r hr
  simpa [slope_def_field, Function.comp_def, div_eq_inv_mul] using
    hr.tendsto_slope_zero.comp htend

private lemma abs_deriv_magneticModulus_smoothedHeaviside_le
    (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    {Hε hε : ℝ → ℝ} {L δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)} (t : ℝ)
    (hHε : ∀ u, HasDerivAt Hε (hε u) u) (hhε_bdd : ∀ u, |hε u| ≤ L)
    (hΩ : MeasurableSet Ω) (hδ : 0 < δ) (hdist : ∀ r' ∈ Ω, δ ≤ ‖r - r'‖)
    (hφ_int : IntegrableOn φ Ω) (hψ_int : IntegrableOn ψ Ω)
    (hBr : magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r ≠ 0) :
    |(B0 * κ₀ / (4 * Real.pi)) * ∑ k : Fin 3,
        (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r k /
          magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r)) *
          ∫ r' in Ω, hε (φ r' + t * ψ r') * ψ r' * magneticKernel b0Hat r r' k| ≤
      3 * ((|B0 * κ₀| / (4 * Real.pi)) *
        (L * (2 * ‖b0Hat‖ * δ⁻¹ ^ 3) * ∫ r' in Ω, ‖ψ r'‖)) := by
  let Kmax : ℝ := 2 * ‖b0Hat‖ * δ⁻¹ ^ 3
  let Btr := magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r
  let dtr := magneticModulus Btr
  have hK_le : ∀ r' ∈ Ω, ‖magneticKernel b0Hat r r'‖ ≤ Kmax := fun r' hr' ↦
    (norm_magneticKernel_le b0Hat r r').trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hδ (hdist r' hr')) 3)
      (by positivity))
  have hdt_pos : 0 < dtr := magneticModulus_pos_iff.mpr hBr
  have hratio : ∀ k : Fin 3, |Btr k / dtr| ≤ 1 := fun k ↦ by
    rw [abs_div, abs_of_pos hdt_pos, div_le_one hdt_pos]
    simpa [dtr, magneticModulus_def, Real.norm_eq_abs] using PiLp.norm_apply_le Btr k
  have hint_k : ∀ k : Fin 3,
      |∫ r' in Ω, hε (φ r' + t * ψ r') * ψ r' * magneticKernel b0Hat r r' k| ≤
        L * Kmax * ∫ r' in Ω, ‖ψ r'‖ := fun k ↦ by
    have hsub_ne : Ω ⊆ {r' | r ≠ r'} := fun r' hr' heq ↦ by
      have hle := hdist r' hr'; rw [heq, sub_self, norm_zero] at hle; linarith
    have hK_k : AEStronglyMeasurable (fun r' ↦ magneticKernel b0Hat r r' k)
        (volume.restrict Ω) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp_continuousOn
        ((continuousOn_magneticKernel b0Hat r).mono hsub_ne)).aestronglyMeasurable hΩ
    have hcomp : AEStronglyMeasurable (fun r' ↦ hε (φ r' + t * ψ r')) (volume.restrict Ω) :=
      (((funext fun u ↦ (hHε u).deriv.symm : hε = deriv Hε) ▸
        measurable_deriv Hε).comp_aemeasurable
        (hφ_int.aestronglyMeasurable.add
          (hψ_int.aestronglyMeasurable.const_mul t)).aemeasurable).aestronglyMeasurable
    have hL0 : 0 ≤ L := (abs_nonneg _).trans (hhε_bdd 0)
    have hpt_le : ∀ r' ∈ Ω, ‖hε (φ r' + t * ψ r') * ψ r' * magneticKernel b0Hat r r' k‖ ≤
        (L * Kmax) * ‖ψ r'‖ := fun r' hr' ↦ by
      have hKk : |magneticKernel b0Hat r r' k| ≤ Kmax :=
        (PiLp.norm_apply_le (magneticKernel b0Hat r r') k).trans (hK_le r' hr')
      have hεb : |hε (φ r' + t * ψ r')| ≤ L := hhε_bdd _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs (ψ r')]
      calc |hε (φ r' + t * ψ r')| * ‖ψ r'‖ * |magneticKernel b0Hat r r' k|
          ≤ (L * ‖ψ r'‖) * Kmax :=
            mul_le_mul (mul_le_mul_of_nonneg_right hεb (norm_nonneg _)) hKk
              (abs_nonneg _) (mul_nonneg hL0 (norm_nonneg _))
        _ = (L * Kmax) * ‖ψ r'‖ := by ring
    have hfun_int : IntegrableOn
        (fun r' ↦ hε (φ r' + t * ψ r') * ψ r' * magneticKernel b0Hat r r' k) Ω :=
      (hψ_int.norm.const_mul (L * Kmax)).mono'
        ((hcomp.mul hψ_int.aestronglyMeasurable).mul hK_k) ((ae_restrict_mem hΩ).mono hpt_le)
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hfun_int.norm
      (hψ_int.norm.const_mul (L * Kmax)) hΩ hpt_le).trans_eq (integral_const_mul _ _))
  rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have hsum_le : |∑ k : Fin 3, (Btr k / dtr) *
        ∫ r' in Ω, hε (φ r' + t * ψ r') * ψ r' * magneticKernel b0Hat r r' k| ≤
      3 * (L * Kmax * ∫ r' in Ω, ‖ψ r'‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin 3, |(Btr k / dtr) *
            ∫ r' in Ω, hε (φ r' + t * ψ r') * ψ r' * magneticKernel b0Hat r r' k|
        ≤ ∑ _k : Fin 3, (L * Kmax * ∫ r' in Ω, ‖ψ r'‖) := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hratio k) (hint_k k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = 3 * (L * Kmax * ∫ r' in Ω, ‖ψ r'‖) := by simp
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by dsimp [Kmax]; ring)

/-- Full directional first variation of `smoothedTotalObjective` on `Ω = boxRegion a b` (`a ≤ b`)
under vanishing Dirichlet (`ψ = 0`) or homogeneous Neumann (`(∇φ)_i = 0`) boundary conditions on
all six faces, combining the surface sensitivity integral and `-α * Δφ`. -/
theorem hasDerivAt_smoothedTotalObjective_eq_zeroBoundary
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {a b : Fin 3 → ℝ} (hle : a ≤ b) (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ α : ℝ)
    {Hε hε : ℝ → ℝ} {L δ : ℝ} {φ ψ dStar : EuclideanSpace ℝ (Fin 3) → ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ))
    (hHε : ∀ u, HasDerivAt Hε (hε u) u) (hhε_bdd : ∀ u, |hε u| ≤ L)
    (hδ : 0 < δ) (hdist : ∀ r ∈ Γ, ∀ r' ∈ boxRegion a b, δ ≤ ‖r - r'‖)
    (hφ_int : IntegrableOn φ (boxRegion a b)) (hψ_int : IntegrableOn ψ (boxRegion a b))
    (hΓ : MeasurableSet Γ) (hΓ_fin : μ Γ ≠ ⊤)
    (hdStar_meas : AEStronglyMeasurable dStar (μ.restrict Γ))
    (hB_meas : ∀ t ∈ s, AEStronglyMeasurable
      (fun r ↦ magneticField B0 b0Hat (boxRegion a b) (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r)
      (μ.restrict Γ))
    (hH_bdd : ∃ M_H : ℝ, ∀ u, |Hε u| ≤ M_H)
    (hdStar_bdd : ∃ M_d : ℝ, ∀ᵐ r ∂μ.restrict Γ, |dStar r| ≤ M_d)
    (hB_ne : ∀ᵐ r ∂μ.restrict Γ, ∀ t ∈ s,
      magneticField B0 b0Hat (boxRegion a b) (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r ≠ 0)
    (hφ : ∀ x ∈ boxRegion a b, DifferentiableAt ℝ φ x)
    (hgrad : ∀ x ∈ boxRegion a b, DifferentiableAt ℝ (gradient φ) x)
    (hψ : ∀ x ∈ boxRegion a b, DifferentiableAt ℝ ψ x)
    (hInt_ψ_sq : IntegrableOn (fun x ↦ ‖gradient ψ x‖ ^ 2) (boxRegion a b))
    (hInt_inner : IntegrableOn (fun x ↦ ⟪gradient φ x, gradient ψ x⟫) (boxRegion a b))
    (hInt_div : IntegrableOn
      (fun x ↦ ψ x * EuclideanGeometry.euclideanDiv (gradient φ) x) (boxRegion a b))
    (hbc : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
        (ψ (WithLp.toLp 2 (i.insertNth (b i) y)) = 0 ∨
          gradient φ (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0) ∧
        (ψ (WithLp.toLp 2 (i.insertNth (a i) y)) = 0 ∨
          gradient φ (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0)) :
    let Bfield := magneticField B0 b0Hat (boxRegion a b) (fun r' ↦ κ₀ * Hε (φ r'))
    HasDerivAt
      (fun t ↦ smoothedTotalObjective μ Γ (boxRegion a b) B0 b0Hat κ₀ α Hε
        (fun r' ↦ φ r' + t * ψ r') dStar)
      ((∫ r, (∫ r' in boxRegion a b,
          pointwiseMisfitGrad B0 b0Hat κ₀ (fun r' ↦ hε (φ r')) Bfield dStar r r' * ψ r')
          ∂surfaceProbabilityMeasure μ Γ) -
        α * ∫ r' in boxRegion a b, ψ r' * EuclideanGeometry.euclideanDiv (gradient φ) r') 0 := by
  intro Bfield
  let Ω := boxRegion a b
  have hΩ : MeasurableSet Ω := measurableSet_boxRegion a b
  have hvol : volume Ω ≠ ⊤ := ((isCompact_boxRegion a b).measure_lt_top).ne
  have hH_cont : Continuous Hε := continuous_iff_continuousAt.mpr fun u ↦ (hHε u).continuousAt
  obtain ⟨M_H, hM_H⟩ := hH_bdd
  obtain ⟨M_d, hM_d⟩ := hdStar_bdd
  have hM_H0 : 0 ≤ M_H := (abs_nonneg _).trans (hM_H 0)
  let Kmax : ℝ := 2 * ‖b0Hat‖ * δ⁻¹ ^ 3
  let M_d_pred : ℝ := (|B0| / (4 * Real.pi)) * Kmax * (|κ₀| * M_H * (volume Ω).toReal)
  let M_d' : ℝ := 3 * ((|B0 * κ₀| / (4 * Real.pi)) * (L * Kmax * ∫ r' in Ω, ‖ψ r'‖))
  let d : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t r ↦
    magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r)
  let d' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t r ↦
    (B0 * κ₀ / (4 * Real.pi)) * ∑ k : Fin 3,
      (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r k / d t r) *
        ∫ r' in Ω, hε (φ r' + t * ψ r') * ψ r' * magneticKernel b0Hat r r' k
  have hd_bdd_pt : ∀ r ∈ Γ, ∀ t : ℝ, |d t r| ≤ M_d_pred := fun r hr t ↦ by
    have hκ_int : IntegrableOn (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) Ω := by
      refine (integrableOn_const (C := |κ₀| * M_H) (hs := hvol)).mono'
        ((hH_cont.comp_aestronglyMeasurable
          (hφ_int.aestronglyMeasurable.add
            (hψ_int.aestronglyMeasurable.const_mul t))).const_mul κ₀) ?_
      filter_upwards [ae_restrict_mem hΩ] with r' _
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hM_H _) (abs_nonneg _)
    have hint_le : ∫ r' in Ω, |κ₀ * Hε (φ r' + t * ψ r')| ≤ |κ₀| * M_H * (volume Ω).toReal := by
      have hmono : ∫ r' in Ω, |κ₀ * Hε (φ r' + t * ψ r')| ≤ ∫ _r' in Ω, |κ₀| * M_H :=
        setIntegral_mono_on hκ_int.abs (integrableOn_const (C := |κ₀| * M_H) (hs := hvol)) hΩ
          fun r' _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM_H _) (abs_nonneg _)
      exact hmono.trans_eq (by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm])
    have hmod_le : |d t r| = ‖magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r' + t * ψ r')) r‖ := by
      dsimp only [d]; rw [magneticModulus_def, abs_of_nonneg (norm_nonneg _)]
    exact hmod_le.symm ▸ (norm_magneticField_le_of_dist B0 b0Hat hΩ hδ (hdist r hr) hκ_int).trans
      (mul_le_mul_of_nonneg_left hint_le (by positivity))
  have hd_meas : ∀ t ∈ s, AEStronglyMeasurable (d t) (μ.restrict Γ) := fun t ht ↦ by
    simpa [d, magneticModulus_def] using (hB_meas t ht).norm
  have hmeas_misfit : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun r ↦ pointwiseMisfit (d t r) (dStar r)) (μ.restrict Γ) := by
    filter_upwards [hs] with t ht
    refine (((hd_meas t ht).sub hdStar_meas).pow 2).const_mul (1 / 2) |>.congr
      (Eventually.of_forall fun _ ↦ (pointwiseMisfit_def _ _).symm)
  have hint0 : IntegrableOn (fun r ↦ pointwiseMisfit (d 0 r) (dStar r)) Γ μ := by
    refine (integrableOn_const (C := (1 / 2 : ℝ) * (M_d_pred + |M_d|) ^ 2)
      (hs := hΓ_fin)).mono' hmeas_misfit.self_of_nhds ?_
    filter_upwards [ae_restrict_mem hΓ, hM_d] with r hrΓ hr2
    rw [Real.norm_eq_abs, pointwiseMisfit_def, abs_of_nonneg (by positivity)]
    have hsq : (d 0 r - dStar r) ^ 2 ≤ (M_d_pred + |M_d|) ^ 2 := by
      rw [← sq_abs (d 0 r - dStar r)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hd_bdd_pt r hrΓ 0) (hr2.trans (le_abs_self M_d)))) 2
    linarith
  have hd_diff_all : ∀ᵐ r ∂μ.restrict Γ, ∀ t ∈ s, HasDerivAt (d · r) (d' t r) t := by
    filter_upwards [ae_restrict_mem hΓ, hB_ne] with r hr hBr t ht
    exact (hasDerivAt_magneticModulus_smoothedHeaviside_at B0 b0Hat κ₀ t hHε hhε_bdd hΩ hvol hδ
      (hdist r hr) hφ_int hψ_int (hBr t ht)).2
  have hderiv_lim : AEStronglyMeasurable (fun r ↦ d' 0 r) (μ.restrict Γ) :=
    aestronglyMeasurable_of_hasDerivAt_zero hs hd_meas
      (hd_diff_all.mono fun _ hr ↦ hr 0 (mem_of_mem_nhds hs))
  have hmeas' : AEStronglyMeasurable (fun r ↦ (d 0 r - dStar r) * d' 0 r) (μ.restrict Γ) :=
    ((hd_meas 0 (mem_of_mem_nhds hs)).sub hdStar_meas).mul hderiv_lim
  have hbound :
      ∀ᵐ r ∂μ.restrict Γ, ∀ t ∈ s, |(d t r - dStar r) * d' t r| ≤ (M_d_pred + |M_d|) * M_d' := by
    filter_upwards [ae_restrict_mem hΓ, hB_ne, hM_d] with r hr hBr hdSt t ht
    have hd'_r : |d' t r| ≤ M_d' :=
      abs_deriv_magneticModulus_smoothedHeaviside_le B0 b0Hat κ₀ t hHε hhε_bdd hΩ hδ
        (hdist r hr) hφ_int hψ_int (hBr t ht)
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hd_bdd_pt r hr t)
      (hdSt.trans (le_abs_self M_d)))) hd'_r (abs_nonneg _)
      (add_nonneg (by positivity) (abs_nonneg _))
  have hsurf := hasDerivAt_surfaceMisfit hs hmeas_misfit hint0 hmeas' hbound
    (integrableOn_const (hs := hΓ_fin)) (hd_diff_all.mono fun r hr t ht ↦ hr t ht)
  have hsurf_eq :
      (∫ r, (d 0 r - dStar r) * d' 0 r ∂surfaceProbabilityMeasure μ Γ) =
        ∫ r, (∫ r' in Ω, pointwiseMisfitGrad B0 b0Hat κ₀ (fun r' ↦ hε (φ r'))
          Bfield dStar r r' * ψ r') ∂surfaceProbabilityMeasure μ Γ := by
    rw [integral_surfaceProbabilityMeasure, integral_surfaceProbabilityMeasure]
    congr 1; refine setIntegral_congr_ae hΓ ?_
    filter_upwards [(ae_restrict_iff' hΓ).mp hd_diff_all, (ae_restrict_iff' hΓ).mp hB_ne] with
      r hdr hBr hrΓ
    have hBr0 : magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * Hε (φ r')) r ≠ 0 := by
      simpa using hBr hrΓ 0 (mem_of_mem_nhds hs)
    have hpt := hasDerivAt_pointwiseMisfit_smoothedHeaviside B0 b0Hat κ₀ (dStar := dStar) hHε
      hhε_bdd hΩ hvol hδ (hdist r hrΓ) hφ_int hψ_int hBr0
    have h1 : HasDerivAt (fun t ↦ pointwiseMisfit (d t r) (dStar r))
        ((d 0 r - dStar r) * d' 0 r) 0 :=
      hasDerivAt_pointwiseMisfit_comp (hdr hrΓ 0 (mem_of_mem_nhds hs))
    simpa [Bfield] using h1.unique hpt.2
  have hreg := (firstVariation_h1Regularization_eq_neg_laplacian_of_zeroBoundary hle hφ hgrad hψ
    hInt_ψ_sq hInt_inner hInt_div hbc).const_mul α
  have hobj_eq : (fun t ↦ smoothedTotalObjective μ Γ (boxRegion a b) B0 b0Hat κ₀ α Hε
        (fun r' ↦ φ r' + t * ψ r') dStar) =
      fun t ↦ surfaceMisfit μ Γ (d t) dStar +
        α * h1Regularization (boxRegion a b) (fun r' ↦ φ r' + t * ψ r') := by
    ext t; exact smoothedTotalObjective_def μ Γ Ω B0 b0Hat κ₀ α Hε _ dStar
  rw [hobj_eq]
  exact ((hsurf.congr_deriv hsurf_eq).fun_add hreg).congr_deriv (by ring)

private lemma differentiable_and_div_gradient_const_sub_norm_sq (c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun r' ↦ c - ‖r' - x₀‖ ^ 2
    Differentiable ℝ φ ∧ Differentiable ℝ (gradient φ) ∧
      EuclideanGeometry.euclideanDiv (gradient φ) = fun _ ↦ (-6 : ℝ) := by
  intro φ
  have hφ_diff : Differentiable ℝ φ :=
    (differentiable_const c).sub ((differentiable_id.sub (differentiable_const x₀)).norm_sq ℝ)
  have hgrad_eq : gradient φ = fun r' ↦ (-2 : ℝ) • (r' - x₀) := by
    ext r' k
    have hfg : HasFDerivAt φ (-((2 : ℝ) • innerSL ℝ (r' - x₀))) r' := by
      have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - x₀‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ (r' - x₀)) r' := by
        refine (((hasFDerivAt_id r').sub_const x₀).norm_sq).congr_fderiv ?_
        ext v; simp [nsmul_eq_mul]
      exact ((hasFDerivAt_const c r').sub hsq).congr_fderiv (by simp)
    have hgr : HasGradientAt φ ((-2 : ℝ) • (r' - x₀)) r' := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfg.congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    rw [hgr.gradient]
  have hgrad_diff : Differentiable ℝ (gradient φ) := by
    rw [hgrad_eq]
    exact (differentiable_id.sub (differentiable_const x₀)).const_smul (-2 : ℝ)
  refine ⟨hφ_diff, hgrad_diff, ?_⟩
  ext x
  rw [EuclideanGeometry.euclideanDiv_def, hgrad_eq]
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (-2 : ℝ) • (y - x₀))
      ((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    ((hasFDerivAt_id x).sub_const x₀).const_smul (-2 : ℝ)
  have hproj : ∀ i : Fin 3, fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((-2 : ℝ) • (y - x₀)) i) x =
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).comp
          ((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) := fun i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp x hfd).fderiv
  simp only [hproj, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.id_apply, PiLp.proj_apply, Fin.sum_univ_three]
  norm_num

/-- Concrete non-degenerate 3D shallow-box witness verifying joint satisfiability of all
hypotheses of `hasDerivAt_smoothedTotalObjective_eq_zeroBoundary` with a genuinely non-zero
Dirichlet-zero perturbation `ψ` on `boxRegion ![0.45, 0.45, -0.3] ![0.55, 0.55, -0.2]` (contained
in `shallowAnomalyBall ⊆ shallowSurveyDomain`). -/
theorem hasDerivAt_smoothedTotalObjective_shallow_witness :
    let a : Fin 3 → ℝ := ![0.45, 0.45, -0.3]
    let b : Fin 3 → ℝ := ![0.55, 0.55, -0.2]
    let b0Hat := inducingDir (Real.pi / 2) 0
    let Γ : Set (EuclideanSpace ℝ (Fin 3)) := {shallowSensorPoint}
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) := Measure.dirac shallowSensorPoint
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun r' ↦ 1 / 100 - ‖r' - shallowAnomalyCenter‖ ^ 2
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun r' ↦
      (r' 0 - 0.45) * (0.55 - r' 0) * (r' 1 - 0.45) * (0.55 - r' 1) *
        (r' 2 + 0.3) * (-0.2 - r' 2)
    HasDerivAt
      (fun t ↦ smoothedTotalObjective μ Γ (boxRegion a b) 59500 b0Hat 0.05 1 logisticHeaviside
        (fun r' ↦ φ r' + t * ψ r') (fun _ ↦ 0))
      ((∫ r, (∫ r' in boxRegion a b,
          pointwiseMisfitGrad 59500 b0Hat 0.05 (fun r' ↦ logisticDirac (φ r'))
            (magneticField 59500 b0Hat (boxRegion a b)
              (fun r' ↦ 0.05 * logisticHeaviside (φ r')))
            (fun _ ↦ 0) r r' * ψ r') ∂surfaceProbabilityMeasure μ Γ) -
        (1 : ℝ) *
          ∫ r' in boxRegion a b, ψ r' * EuclideanGeometry.euclideanDiv (gradient φ) r') 0 := by
  intro a b b0Hat Γ μ φ ψ
  have hle : a ≤ b := fun i ↦ by fin_cases i <;> dsimp [a, b] <;> norm_num
  have hsub_ball : boxRegion a b ⊆ shallowAnomalyBall := fun r' hr' ↦ by
    rw [shallowAnomalyBall_def, Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    have h0 := (mem_boxRegion_iff.mp hr') 0
    have h1 := (mem_boxRegion_iff.mp hr') 1
    have h2 := (mem_boxRegion_iff.mp hr') 2
    change r' 0 ∈ Set.Icc (0.45 : ℝ) 0.55 at h0
    change r' 1 ∈ Set.Icc (0.45 : ℝ) 0.55 at h1
    change r' 2 ∈ Set.Icc (-0.3 : ℝ) (-0.2) at h2
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, shallowAnomalyCenter_apply_zero,
      shallowAnomalyCenter_apply_one, shallowAnomalyCenter_apply_two]
    have hsq :
        (r' 0 - 1 / 2) ^ 2 + (r' 1 - 1 / 2) ^ 2 + (r' 2 - -1 / 4) ^ 2 < (1 / 10 : ℝ) ^ 2 := by
      nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    exact (Real.sqrt_lt_sqrt (by positivity) hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hΩ_meas : MeasurableSet (boxRegion a b) := measurableSet_boxRegion a b
  have hΩ_vol : volume (boxRegion a b) ≠ ⊤ := ((isCompact_boxRegion a b).measure_lt_top).ne
  have hΩ_pos : 0 < volume (boxRegion a b) := by
    refine lt_of_lt_of_le ?_ (measure_mono
      ((Metric.ball_subset_closedBall (x := shallowAnomalyCenter) (ε := (1 / 25 : ℝ))).trans ?_))
    · exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))
    · intro r' hr'
      rw [Metric.mem_closedBall, dist_eq_norm] at hr'; rw [mem_boxRegion_iff]; intro i
      have hi := (PiLp.norm_apply_le (r' - shallowAnomalyCenter) i).trans hr'
      rw [Real.norm_eq_abs, PiLp.sub_apply] at hi
      fin_cases i
      · change |r' 0 - 1 / 2| ≤ 1 / 25 at hi; rw [abs_le] at hi
        change (0.45 : ℝ) ≤ r' 0 ∧ r' 0 ≤ (0.55 : ℝ); constructor <;> linarith
      · change |r' 1 - 1 / 2| ≤ 1 / 25 at hi; rw [abs_le] at hi
        change (0.45 : ℝ) ≤ r' 1 ∧ r' 1 ≤ (0.55 : ℝ); constructor <;> linarith
      · change |r' 2 - -1 / 4| ≤ 1 / 25 at hi; rw [abs_le] at hi
        change (-0.3 : ℝ) ≤ r' 2 ∧ r' 2 ≤ (-0.2 : ℝ); constructor <;> linarith
  have hdist : ∀ r ∈ Γ, ∀ r' ∈ boxRegion a b, (1 / 10 : ℝ) ≤ ‖r - r'‖ := fun r hr r' hr' ↦ by
    rw [mem_singleton_iff.mp hr]
    exact dist_shallowSensorPoint_ge_of_mem_shallowSurveyDomain r'
      (shallowAnomalyBall_subset_shallowSurveyDomain (hsub_ball hr'))
  obtain ⟨hφ_diff, hgrad_diff, hdiv_eq⟩ :=
    differentiable_and_div_gradient_const_sub_norm_sq (1 / 100) shallowAnomalyCenter
  have hc : ∀ k : Fin 3, Differentiable ℝ (fun r' : EuclideanSpace ℝ (Fin 3) ↦ r' k) := fun k ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) k).differentiable
  have hψ_diff : Differentiable ℝ ψ := by dsimp [ψ]; fun_prop
  have hgrad_ψ_cont : Continuous (gradient ψ) := by
    change Continuous (fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      (fderiv ℝ ψ x))
    refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp ?_
    have hc_cont : ∀ k : Fin 3, ContDiff ℝ 2 (fun r' : EuclideanSpace ℝ (Fin 3) ↦ r' k) :=
      fun k ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) k).contDiff
    have hψ_c2 : ContDiff ℝ 2 ψ := by dsimp [ψ]; fun_prop
    exact hψ_c2.continuous_fderiv (by decide)
  have hφ_int : IntegrableOn φ (boxRegion a b) :=
    hφ_diff.continuous.continuousOn.integrableOn_compact (isCompact_boxRegion a b)
  have hψ_int : IntegrableOn ψ (boxRegion a b) :=
    hψ_diff.continuous.continuousOn.integrableOn_compact (isCompact_boxRegion a b)
  have hInt_ψ_sq : IntegrableOn (fun x ↦ ‖gradient ψ x‖ ^ 2) (boxRegion a b) :=
    (hgrad_ψ_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_boxRegion a b)
  have hInt_inner : IntegrableOn (fun x ↦ ⟪gradient φ x, gradient ψ x⟫) (boxRegion a b) :=
    (hgrad_diff.continuous.inner hgrad_ψ_cont).continuousOn.integrableOn_compact
      (isCompact_boxRegion a b)
  have hInt_div : IntegrableOn
      (fun x ↦ ψ x * EuclideanGeometry.euclideanDiv (gradient φ) x) (boxRegion a b) :=
    (hψ_diff.continuous.mul (hdiv_eq.symm ▸ continuous_const)).continuousOn.integrableOn_compact
      (isCompact_boxRegion a b)
  have hbc : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
        (ψ (WithLp.toLp 2 (i.insertNth (b i) y)) = 0 ∨
          gradient φ (WithLp.toLp 2 (i.insertNth (b i) y)) i = 0) ∧
        (ψ (WithLp.toLp 2 (i.insertNth (a i) y)) = 0 ∨
          gradient φ (WithLp.toLp 2 (i.insertNth (a i) y)) i = 0) := fun i y _ ↦ by
    fin_cases i <;> refine ⟨Or.inl ?_, Or.inl ?_⟩ <;> simp [ψ, a, b]
  have hB_meas : ∀ t ∈ (Set.univ : Set ℝ), AEStronglyMeasurable
      (fun r ↦ magneticField 59500 b0Hat (boxRegion a b)
        (fun r' ↦ 0.05 * logisticHeaviside (φ r' + t * ψ r')) r) (μ.restrict Γ) := fun t _ ↦ by
    let g := fun r ↦ magneticField 59500 b0Hat (boxRegion a b)
      (fun r' ↦ 0.05 * logisticHeaviside (φ r' + t * ψ r')) r
    refine ⟨fun _ ↦ g shallowSensorPoint, stronglyMeasurable_const, ?_⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_singleton _)]
    exact Eventually.of_forall fun r hr ↦ by rw [mem_singleton_iff.mp hr]
  have hB_ne : ∀ᵐ r ∂μ.restrict Γ, ∀ t ∈ (Set.univ : Set ℝ),
      magneticField 59500 b0Hat (boxRegion a b)
        (fun r' ↦ 0.05 * logisticHeaviside (φ r' + t * ψ r')) r ≠ 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_singleton _)] with r hr t _
    rw [mem_singleton_iff.mp hr]
    exact magneticField_logisticHeaviside_ne_zero_of_subset_shallowAnomalyBall hsub_ball
      hΩ_meas hΩ_pos hΩ_vol
      (hφ_diff.continuous.add (continuous_const.mul hψ_diff.continuous))
  exact hasDerivAt_smoothedTotalObjective_eq_zeroBoundary hle 59500 b0Hat 0.05 1 Filter.univ_mem
    hasDerivAt_logisticHeaviside abs_logisticDirac_le_one (by norm_num) hdist hφ_int hψ_int
    (measurableSet_singleton _) (by simp [μ, Γ]) aestronglyMeasurable_const hB_meas
    ⟨1, fun u ↦ by rw [abs_of_pos (logisticHeaviside_pos u)]; exact logisticHeaviside_le_one u⟩
    ⟨0, Eventually.of_forall fun _ ↦ by simp⟩ hB_ne
    (fun x _ ↦ hφ_diff.differentiableAt) (fun x _ ↦ hgrad_diff.differentiableAt)
    (fun x _ ↦ hψ_diff.differentiableAt) hInt_ψ_sq hInt_inner hInt_div hbc

/-! ### Empirical discretization and mini-batch SGD operators -/

/-- Finite-sample empirical data misfit `(M : ℝ)⁻¹ * ∑ i : Fin M, fVal i` across `M` sensors. -/
noncomputable def empiricalMisfit {M : ℕ} (fVal : Fin M → ℝ) : ℝ :=
  ProbabilityTheory.miniBatchAvg fVal Finset.univ

lemma empiricalMisfit_def {M : ℕ} (fVal : Fin M → ℝ) :
    empiricalMisfit fVal = ProbabilityTheory.miniBatchAvg fVal Finset.univ := rfl

/-- `empiricalMisfit fVal` equals `(M : ℝ)⁻¹ * ∑ i : Fin M, fVal i`. -/
lemma empiricalMisfit_eq_sum {M : ℕ} (fVal : Fin M → ℝ) :
    empiricalMisfit fVal = (M : ℝ)⁻¹ * ∑ i : Fin M, fVal i := by
  simp [empiricalMisfit_def, ProbabilityTheory.miniBatchAvg_def]

/-- `empiricalMisfit fVal` is nonnegative when every sensor misfit `fVal i` is nonnegative. -/
theorem empiricalMisfit_nonneg {M : ℕ} {fVal : Fin M → ℝ} (hf : ∀ i, 0 ≤ fVal i) :
    0 ≤ empiricalMisfit fVal := by
  rw [empiricalMisfit_eq_sum]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hf i)

/-- Mini-batch data misfit `(#S : ℝ)⁻¹ * ∑ i ∈ S, fVal i` over a sensor index subset `S`. -/
noncomputable def miniBatchMisfit {M : ℕ} (fVal : Fin M → ℝ) (S : Finset (Fin M)) : ℝ :=
  ProbabilityTheory.miniBatchAvg fVal S

lemma miniBatchMisfit_def {M : ℕ} (fVal : Fin M → ℝ) (S : Finset (Fin M)) :
    miniBatchMisfit fVal S = ProbabilityTheory.miniBatchAvg fVal S := rfl
@[simp, grind =] lemma miniBatchMisfit_empty {M : ℕ} (fVal : Fin M → ℝ) :
    miniBatchMisfit fVal ∅ = 0 := by simp [miniBatchMisfit_def]
@[simp, grind =] lemma miniBatchMisfit_singleton {M : ℕ} (fVal : Fin M → ℝ) (i : Fin M) :
    miniBatchMisfit fVal {i} = fVal i := by simp [miniBatchMisfit_def]
@[simp, grind =] lemma miniBatchMisfit_univ {M : ℕ} (fVal : Fin M → ℝ) :
    miniBatchMisfit fVal Finset.univ = empiricalMisfit fVal := rfl

/-- Empirical gradient `(M : ℝ)⁻¹ • ∑ i : Fin M, gVal i` in a real vector space `E`. -/
noncomputable def empiricalGradient {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gVal : Fin M → E) : E :=
  ProbabilityTheory.miniBatchAvg gVal Finset.univ

lemma empiricalGradient_def {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gVal : Fin M → E) :
    empiricalGradient gVal = ProbabilityTheory.miniBatchAvg gVal Finset.univ := rfl

/-- Mini-batch stochastic gradient `(#S : ℝ)⁻¹ • ∑ i ∈ S, gVal i` over `S ⊆ Fin M`. -/
noncomputable def miniBatchGradient {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gVal : Fin M → E) (S : Finset (Fin M)) : E :=
  ProbabilityTheory.miniBatchAvg gVal S

lemma miniBatchGradient_def {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gVal : Fin M → E) (S : Finset (Fin M)) :
    miniBatchGradient gVal S = ProbabilityTheory.miniBatchAvg gVal S := rfl
@[simp, grind =] lemma miniBatchGradient_empty {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gVal : Fin M → E) : miniBatchGradient gVal ∅ = 0 := by simp [miniBatchGradient_def]
@[simp, grind =] lemma miniBatchGradient_singleton {M : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (gVal : Fin M → E) (i : Fin M) : miniBatchGradient gVal {i} = gVal i := by
  simp [miniBatchGradient_def]
@[simp, grind =] lemma miniBatchGradient_univ {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gVal : Fin M → E) : miniBatchGradient gVal Finset.univ = empiricalGradient gVal := rfl

/-- Coordinate double-sum expansion of `miniBatchGradient` applied to `pointwiseMisfitGrad`. -/
theorem miniBatchGradient_pointwiseMisfitGrad_apply {M : ℕ}
    (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    (deltaPhi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) (r' : EuclideanSpace ℝ (Fin 3)) :
    miniBatchGradient
        (fun i ↦ pointwiseMisfitGrad B0 b0Hat κ₀ deltaPhi B dStar (sensor i)) S r' =
      ((B0 * κ₀) / (4 * Real.pi * (#S : ℝ))) * deltaPhi r' *
        ∑ s : Fin 3, ∑ i ∈ S,
          (B (sensor i) s / magneticModulus (B (sensor i))) *
            (magneticModulus (B (sensor i)) - dStar (sensor i)) *
            magneticKernel b0Hat (sensor i) r' s := by
  rw [miniBatchGradient_def, ProbabilityTheory.miniBatchAvg_def, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Finset.sum_comm]
  simp only [pointwiseMisfitGrad_def, ← Finset.mul_sum]
  rw [div_eq_mul_inv (B0 * κ₀) (4 * Real.pi * (#S : ℝ)), mul_inv]; ring

/-- Coordinate double-sum expansion of `empiricalGradient` applied to `pointwiseMisfitGrad`. -/
theorem empiricalGradient_pointwiseMisfitGrad_apply {M : ℕ}
    (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    (deltaPhi : EuclideanSpace ℝ (Fin 3) → ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (r' : EuclideanSpace ℝ (Fin 3)) :
    empiricalGradient
        (fun i ↦ pointwiseMisfitGrad B0 b0Hat κ₀ deltaPhi B dStar (sensor i)) r' =
      ((B0 * κ₀) / (4 * Real.pi * (M : ℝ))) * deltaPhi r' *
        ∑ s : Fin 3, ∑ i : Fin M,
          (B (sensor i) s / magneticModulus (B (sensor i))) *
            (magneticModulus (B (sensor i)) - dStar (sensor i)) *
            magneticKernel b0Hat (sensor i) r' s := by
  simpa [Finset.card_univ] using miniBatchGradient_pointwiseMisfitGrad_apply
    B0 b0Hat κ₀ deltaPhi B dStar sensor Finset.univ r'

/-- Mini-batch pseudo-time evolution velocity `-miniBatchGradient gVal S r' + α * Δφ(r')`. -/
noncomputable def miniBatchEvolutionRHS {M : ℕ}
    (gVal : Fin M → EuclideanSpace ℝ (Fin 3) → ℝ) (S : Finset (Fin M)) (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -miniBatchGradient gVal S r' + α * EuclideanGeometry.euclideanDiv (gradient φ) r'

lemma miniBatchEvolutionRHS_def {M : ℕ}
    (gVal : Fin M → EuclideanSpace ℝ (Fin 3) → ℝ) (S : Finset (Fin M)) (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r' : EuclideanSpace ℝ (Fin 3)) :
    miniBatchEvolutionRHS gVal S α φ r' =
      -miniBatchGradient gVal S r' + α * EuclideanGeometry.euclideanDiv (gradient φ) r' := rfl

end Papers.arxiv_2201_03964
