module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Papers.arxiv_2208_07610.KummerMGF
public import Papers.arxiv_2208_07610.LinearRegression
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Bhowmik–King Confluent Hypergeometric Conditional Spherical Density

This module derives Bhowmik and King's (2013) closed-form conditional density of the maximal
invariant unit direction `U_n = A_nᵀ Y_n / ‖A_nᵀ Y_n‖₂` given `(X_n, Z^n)` in the Gaussian linear
regression model of Section 6.2 (`sec:regression`) of Pérez-Ortiz, Lardy, de Heide, and Grünwald
(arXiv:2208.07610):

1. **Bhowmik–King density definitions**:
   - `a_reg X A u δ := δ * (X ⬝ᵥ (A *ᵥ u))` and
     `c_reg X A δ := -(1 / 2) * δ ^ 2 * (X ⬝ᵥ ((A * Aᵀ) *ᵥ X))`.
   - `bhowmikKingSphereDensity k X A δ u` (density with respect to spherical surface measure
     `(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere`) and
     `bhowmikKingUniformSphereDensity k X A δ u` (density with respect to the normalized uniform
     sphere probability measure `TauCeti.Probability.uniformSphereMeasure`), expressed via
     `Complex.kummerM`.
2. **Orthonormal projection of the Gaussian regression law (`regCondLaw_map_scaled_orthProj`)**:
   via characteristic functions (`Measure.ext_of_charFun` and `charFun_stdGaussian`), for any
   `A : Matrix (Fin n) (Fin k) ℝ` with `Aᵀ * A = 1` and `Aᵀ * Z = 0`, the rescaled projection
   `σ⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ Y)` under `regCondLaw X Z (δ * σ, β, σ)` has isotropic Gaussian
   density `(2 π)^(-k/2) exp (-‖w - δ (Aᵀ X)‖₂² / 2)` on `EuclideanSpace ℝ (Fin k)`.
3. **Exact Bhowmik–King spherical density derivation (`regSphereDirection_hasDensity_toSphere`,
   `regSphereDirection_hasDensity_uniformSphereMeasure`)**:
   integrating out the positive radius via `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`,
   substituting `r = √x` via `integral_comp_rpow_Ioi`, and evaluating the resulting chi MGF via
   `chi_mgf_eq_kummerM` (`KummerMGF.lean`) yields the exact conditional density of
   `U_n = TauCeti.sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ Y))` with respect to both
   `(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere` and
   `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))`.
4. **Concrete intended-domain witness (`linearRegression_bhowmikKing_witness_fin_two_one`)**:
   for `n = 2, d = 1, k = 1`, `Z = !![0; 1]`, `A = !![1; 0]`, `X = ![1, 0]`, verifies
   `Aᵀ * A = 1`, `Aᵀ * Z = 0`, `A * Aᵀ = 1 - Z * (gramMatrix Z)⁻¹ * Zᵀ`,
   `bhowmikKingSphereDensity 1 ![1, 0] A 0 u = (1 / 2) * Real.Gamma (1 / 2) * π ^ (-(1 / 2)) = 1/2`,
   and instantiates both pushforward density theorems.

## Main declarations

* `Papers.«arxiv-2208.07610».a_reg`, `Papers.«arxiv-2208.07610».c_reg`,
  `Papers.«arxiv-2208.07610».bhowmikKingUniformSphereDensity`,
  `Papers.«arxiv-2208.07610».bhowmikKingSphereDensity`,
  `Papers.«arxiv-2208.07610».bhowmikKingSphereDensity_zero`,
  `Papers.«arxiv-2208.07610».bhowmikKingUniformSphereDensity_zero`.
* `Papers.«arxiv-2208.07610».stdGaussian_map_transpose_mulVec`,
  `Papers.«arxiv-2208.07610».regCondLaw_map_scaled_orthProj`.
* `Papers.«arxiv-2208.07610».regSphereDirection_hasDensity_toSphere`,
  `Papers.«arxiv-2208.07610».regSphereDirection_hasDensity_uniformSphereMeasure`,
  `Papers.«arxiv-2208.07610».regSphereDirection_hasDensity_toSphere_regOrthMatrix`,
  `Papers.«arxiv-2208.07610».regSphereDirection_map_zero_eq_uniformSphereMeasure`.
* `Papers.«arxiv-2208.07610».linearRegression_bhowmikKing_witness_fin_two_one`.

## Source correspondence

* `HaarPaper.tex` (`sec:regression`, lines 1597–1615):
  - Quantities `a(u, δ) = δ X_n' A^n u` and `c(δ) = -(1/2) δ² X_n' A^n A^{n'} X_n`
    (lines 1610–1612): `a_reg`, `c_reg`.
  - Bhowmik–King (2013) conditional density `p_δ^{U_n}(u | X_n, Z^n)` (lines 1601–1610):
    `bhowmikKingSphereDensity`, `bhowmikKingUniformSphereDensity`,
    `regSphereDirection_hasDensity_toSphere`,
    `regSphereDirection_hasDensity_uniformSphereMeasure`,
    `regSphereDirection_hasDensity_toSphere_regOrthMatrix`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2208_07610

/-! ### 1. Bhowmik–King Conditional Spherical Density Definitions -/

section BhowmikKingDefs

/-- The linear inner-product parameter `a(u, δ) = δ * (X ⬝ᵥ (A *ᵥ u))` in Bhowmik–King's
conditional spherical density (`sec:regression`). -/
def a_reg {n k : ℕ} (X : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ) (u : Fin k → ℝ) (δ : ℝ) : ℝ :=
  δ * dotProduct X (A *ᵥ u)

lemma a_reg_def {n k : ℕ} (X : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ) (u : Fin k → ℝ)
    (δ : ℝ) : a_reg X A u δ = δ * dotProduct X (A *ᵥ u) := rfl

@[simp, grind =]
lemma a_reg_zero {n k : ℕ} (X : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ) (u : Fin k → ℝ) :
    a_reg X A u 0 = 0 := by
  simp [a_reg]

/-- The quadratic norm parameter `c(δ) = -(1 / 2) * δ² * (X ⬝ᵥ ((A * Aᵀ) *ᵥ X))` in Bhowmik–King's
conditional spherical density (`sec:regression`). -/
def c_reg {n k : ℕ} (X : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ) (δ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * δ ^ 2 * dotProduct X ((A * Aᵀ) *ᵥ X)

lemma c_reg_def {n k : ℕ} (X : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ) (δ : ℝ) :
    c_reg X A δ = -(1 / 2 : ℝ) * δ ^ 2 * dotProduct X ((A * Aᵀ) *ᵥ X) := rfl

@[simp, grind =]
lemma c_reg_zero {n k : ℕ} (X : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ) :
    c_reg X A 0 = 0 := by
  simp [c_reg]

/-- Bhowmik–King (2013) conditional density of `U_n` with respect to the normalized uniform
probability measure `uniformSphereMeasure (EuclideanSpace ℝ (Fin k))`. -/
def bhowmikKingUniformSphereDensity {n : ℕ} (k : ℕ) (X : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ)
    (δ : ℝ) (u : Fin k → ℝ) : ℝ :=
  Real.exp (c_reg X A δ) *
    ((Complex.kummerM (((k : ℝ) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
        ((a_reg X A u δ ^ 2 / 2 : ℝ) : ℂ)).re +
      Real.sqrt 2 * a_reg X A u δ *
        (Real.Gamma ((1 + (k : ℝ)) / 2) / Real.Gamma ((k : ℝ) / 2)) *
        (Complex.kummerM (((1 + (k : ℝ)) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
          ((a_reg X A u δ ^ 2 / 2 : ℝ) : ℂ)).re)

/-- Bhowmik–King (2013) conditional density `p_δ^{U_n}(u | X_n, Z^n)` with respect to spherical
surface measure `(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere` (`sec:regression`). -/
def bhowmikKingSphereDensity {n : ℕ} (k : ℕ) (X : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ)
    (δ : ℝ) (u : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.Gamma ((k : ℝ) / 2) * π ^ (-(k : ℝ) / 2) * Real.exp (c_reg X A δ) *
    ((Complex.kummerM (((k : ℝ) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
        ((a_reg X A u δ ^ 2 / 2 : ℝ) : ℂ)).re +
      Real.sqrt 2 * a_reg X A u δ *
        (Real.Gamma ((1 + (k : ℝ)) / 2) / Real.Gamma ((k : ℝ) / 2)) *
        (Complex.kummerM (((1 + (k : ℝ)) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
          ((a_reg X A u δ ^ 2 / 2 : ℝ) : ℂ)).re)

lemma bhowmikKingSphereDensity_eq_const_mul {n : ℕ} (k : ℕ) (X : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (δ : ℝ) (u : Fin k → ℝ) :
    bhowmikKingSphereDensity k X A δ u =
      ((1 / 2 : ℝ) * Real.Gamma ((k : ℝ) / 2) * π ^ (-(k : ℝ) / 2)) *
        bhowmikKingUniformSphereDensity k X A δ u := by
  simp only [bhowmikKingSphereDensity, bhowmikKingUniformSphereDensity]
  ring

/-- At `δ = 0`, `bhowmikKingUniformSphereDensity` is identically `1`. -/
@[simp]
theorem bhowmikKingUniformSphereDensity_zero {n : ℕ} (k : ℕ) (X : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (u : Fin k → ℝ) :
    bhowmikKingUniformSphereDensity k X A 0 u = 1 := by
  simp [bhowmikKingUniformSphereDensity, Complex.kummerM_zero_right]

/-- At `δ = 0`, `bhowmikKingSphereDensity` equals the reciprocal unit-sphere surface area
`(1 / 2) * Γ(k / 2) * π ^ (-k / 2)`. -/
@[simp]
theorem bhowmikKingSphereDensity_zero {n : ℕ} (k : ℕ) (X : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (u : Fin k → ℝ) :
    bhowmikKingSphereDensity k X A 0 u =
      (1 / 2 : ℝ) * Real.Gamma ((k : ℝ) / 2) * π ^ (-(k : ℝ) / 2) := by
  rw [bhowmikKingSphereDensity_eq_const_mul, bhowmikKingUniformSphereDensity_zero, mul_one]

end BhowmikKingDefs

/-! ### 2. Orthonormal Projection of the Conditional Gaussian Law -/

section GaussianProjection

/-- Pushing `stdGaussian (EuclideanSpace ℝ (Fin n))` forward along `Aᵀ` for any matrix `A` with
orthonormal columns (`Aᵀ * A = 1`) yields `stdGaussian (EuclideanSpace ℝ (Fin k))`. -/
theorem stdGaussian_map_transpose_mulVec {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hAA : Aᵀ * A = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)) =
      stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)) :=
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable.comp
      ((continuous_const.matrix_mulVec continuous_id).measurable.comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable)
  have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp))) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop), charFun_stdGaussian]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp), t⟫ = ⟪x, WithLp.toLp 2 (A *ᵥ t.ofLp)⟫ := fun x ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have hdot : (Aᵀ *ᵥ x.ofLp) ⬝ᵥ t.ofLp = x.ofLp ⬝ᵥ (A *ᵥ t.ofLp) := by
      rw [dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, dotProduct_comm,
        Matrix.transpose_transpose]
    simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using hdot
  have hchar : (∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp ((⟪WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp), t⟫ : ℂ) * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin n))) (WithLp.toLp 2 (A *ᵥ t.ofLp)) := by
    rw [charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hinner x]
  rw [hchar, charFun_stdGaussian]
  have hnorm : ‖WithLp.toLp 2 (A *ᵥ t.ofLp)‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hsq : (∑ i : Fin n, (A *ᵥ t.ofLp) i ^ 2) = (A *ᵥ t.ofLp) ⬝ᵥ (A *ᵥ t.ofLp) := by
      simp [dotProduct, sq]
    have hsqt : (∑ j : Fin k, t.ofLp j ^ 2) = t.ofLp ⬝ᵥ t.ofLp := by
      simp [dotProduct, sq]
    rw [hsq, hsqt, Matrix.dotProduct_mulVec (A *ᵥ t.ofLp) A t.ofLp, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hnorm]

/-- **Rescaled orthonormal projection of the conditional Gaussian regression law**:
under `regCondLaw X Z (δ * σ, β, σ)` with `Aᵀ * A = 1` and `Aᵀ * Z = 0`, the projected vector
`σ⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ Y)` has isotropic Gaussian density
`(2 π) ^ (-k / 2) * exp (-‖w - δ • (Aᵀ *ᵥ X)‖₂² / 2)` on `EuclideanSpace ℝ (Fin k)`. -/
theorem regCondLaw_map_scaled_orthProj {n d k : ℕ} (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ)
    {A : Matrix (Fin n) (Fin k) ℝ} (hAA : Aᵀ * A = 1) (hAZ : Aᵀ * Z = 0)
    (δ : ℝ) (β : Fin d → ℝ) (σ : {σ : ℝ // 0 < σ}) :
    (regCondLaw X Z (δ * σ.1, β, σ)).map
        (fun y : Fin n → ℝ ↦ σ.1⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)) =
      (volume : Measure (EuclideanSpace ℝ (Fin k))).withDensity fun w ↦
        ENNReal.ofReal ((2 * π) ^ (-(k : ℝ) / 2) *
          Real.exp (-‖w - WithLp.toLp 2 (δ • (Aᵀ *ᵥ X))‖ ^ 2 / 2)) := by
  let μ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (δ • (Aᵀ *ᵥ X))
  have hlaw : regCondLaw X Z (δ * σ.1, β, σ) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun ε : Fin n → ℝ ↦ σ.1 • ε + ((δ * σ.1) • X + Z *ᵥ β)) := by
    rw [regCondLaw_eq_pi_gaussianReal]
    change _ = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun ε i ↦ σ.1 * ε i + (δ * σ.1 * X i + (Z *ᵥ β) i))
    rw [Measure.pi_map_pi (f := fun i t ↦ σ.1 * t + (δ * σ.1 * X i + (Z *ᵥ β) i))
      fun _ ↦ by fun_prop]
    congr 1; funext i
    have hcomp : (fun t : ℝ ↦ σ.1 * t + (δ * σ.1 * X i + (Z *ᵥ β) i)) =
        (fun t ↦ t + (δ * σ.1 * X i + (Z *ᵥ β) i)) ∘ (fun t ↦ σ.1 * t) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    simp [mul_zero, zero_add]
  have hmeas_proj : Measurable (fun y : Fin n → ℝ ↦ σ.1⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)) :=
    (measurable_const_smul σ.1⁻¹).comp ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable.comp
      (continuous_const.matrix_mulVec continuous_id).measurable)
  have hmeas_aff : Measurable (fun ε : Fin n → ℝ ↦ σ.1 • ε + ((δ * σ.1) • X + Z *ᵥ β)) :=
    (measurable_id.const_smul σ.1).add measurable_const
  have hcomp_eq : (fun y : Fin n → ℝ ↦ σ.1⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)) ∘
        (fun ε : Fin n → ℝ ↦ σ.1 • ε + ((δ * σ.1) • X + Z *ᵥ β)) =
      (fun z : EuclideanSpace ℝ (Fin k) ↦ z + μ) ∘
        ((fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)) ∘
          (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) := by
    funext ε
    simp only [Function.comp_apply, μ]
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAZ, Matrix.zero_mulVec, add_zero, smul_add,
      smul_smul, inv_mul_cancel₀ σ.2.ne', one_smul]
    congr 1
    have hδ : σ.1⁻¹ * (δ * σ.1) = δ := by field_simp [σ.2.ne']
    rw [hδ]
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  have hmeas_A : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)) :=
    (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable.comp
      ((continuous_const.matrix_mulVec continuous_id).measurable.comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable)
  rw [hlaw, Measure.map_map hmeas_proj hmeas_aff, hcomp_eq,
    ← Measure.map_map (measurable_add_const μ) (hmeas_A.comp hmeas_toLp),
    ← Measure.map_map hmeas_A hmeas_toLp,
    map_pi_eq_stdGaussian, stdGaussian_map_transpose_mulVec hAA, stdGaussian_eq_withDensity]
  let eadd : EuclideanSpace ℝ (Fin k) ≃ᵐ EuclideanSpace ℝ (Fin k) := MeasurableEquiv.addRight μ
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin k))).map eadd = volume :=
    (measurePreserving_add_right volume μ).map_eq
  change ((volume : Measure (EuclideanSpace ℝ (Fin k))).withDensity _).map eadd = _
  rw [eadd.map_withDensity, hvol]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [eadd, Fintype.card_fin, sub_eq_add_neg, μ]

end GaussianProjection

/-! ### 3. Radial Chi-MGF Integration and Bhowmik–King Spherical Density -/

section BhowmikKingTheorem

/-- Integrability of `r ↦ r ^ (k - 1) * exp (-r² / 2 + a * r)` on `(0, ∞)`. -/
private lemma integrableOn_radial_gaussian {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (k - 1) * Real.exp (-r ^ 2 / 2 + a * r)) (Ioi 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hdom : IntegrableOn
      (fun r : ℝ ↦ Real.exp (a ^ 2 + 1) * (r ^ ((k : ℝ) - 1) * Real.exp (-(1 * r)))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ)) (r := 1)
      hk_pos zero_lt_one).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (Real.exp_nonneg _))]
    have hrpow : r ^ (k - 1) = r ^ ((k : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one]
    have hquad : -r ^ 2 / 2 + a * r ≤ a ^ 2 + 1 + -(1 * r) := by
      nlinarith [sq_nonneg (r / 2 - a), sq_nonneg (r / 2 - 1)]
    rw [hrpow]
    calc r ^ ((k : ℝ) - 1) * Real.exp (-r ^ 2 / 2 + a * r)
        ≤ r ^ ((k : ℝ) - 1) * Real.exp (a ^ 2 + 1 + -(1 * r)) := by gcongr
      _ = Real.exp (a ^ 2 + 1) * (r ^ ((k : ℝ) - 1) * Real.exp (-(1 * r))) := by
          rw [Real.exp_add]; ring

/-- Exact closed-form evaluation of the radial Gaussian integral along a ray via
`chi_mgf_eq_kummerM` (`KummerMGF.lean`). -/
private lemma integral_radial_gaussian_eq {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    (2 * π) ^ (-(k : ℝ) / 2) *
        ∫ r in Ioi (0 : ℝ), r ^ (k - 1) * Real.exp (-r ^ 2 / 2 + a * r) =
      (1 / 2 : ℝ) * Real.Gamma ((k : ℝ) / 2) * π ^ (-(k : ℝ) / 2) *
        ((Complex.kummerM (((k : ℝ) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
            ((a ^ 2 / 2 : ℝ) : ℂ)).re +
          Real.sqrt 2 * a * (Real.Gamma ((1 + (k : ℝ)) / 2) / Real.Gamma ((k : ℝ) / 2)) *
            (Complex.kummerM (((1 + (k : ℝ)) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
              ((a ^ 2 / 2 : ℝ) : ℂ)).re) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsub := integral_comp_rpow_Ioi
    (fun r : ℝ ↦ r ^ (k - 1) * Real.exp (-r ^ 2 / 2 + a * r)) (p := (1 / 2 : ℝ)) (by norm_num)
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      (|(1 / 2 : ℝ)| * x ^ ((1 / 2 : ℝ) - 1)) •
          ((x ^ (1 / 2 : ℝ)) ^ (k - 1) *
            Real.exp (-(x ^ (1 / 2 : ℝ)) ^ 2 / 2 + a * x ^ (1 / 2 : ℝ))) =
        (1 / 2 : ℝ) * (x ^ ((k : ℝ) / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x)) := by
    intro x (hx : 0 < x)
    simp only [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [← Real.sqrt_eq_rpow x, Real.sq_sqrt hx.le, Real.sqrt_eq_rpow x, ← Real.rpow_natCast,
      ← Real.rpow_mul hx.le, mul_assoc, ← mul_assoc (x ^ ((1 / 2 : ℝ) - 1)), ← Real.rpow_add hx,
      Nat.cast_sub hk, Nat.cast_one, ← Real.sqrt_eq_rpow x]
    congr 2; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at hsub
  have hmgf := chi_mgf_eq_kummerM hk_pos a
  have h2Γ_ne : (2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' (Real.Gamma_pos_of_pos (half_pos hk_pos)).ne'
  have hchi_int : ∫ x in Ioi (0 : ℝ), x ^ ((k : ℝ) / 2 - 1) * Real.exp (-x / 2 + a * Real.sqrt x) =
      ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) *
        ((Complex.kummerM (((k : ℝ) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
            ((a ^ 2 / 2 : ℝ) : ℂ)).re +
          Real.sqrt 2 * a * (Real.Gamma ((1 + (k : ℝ)) / 2) / Real.Gamma ((k : ℝ) / 2)) *
            (Complex.kummerM (((1 + (k : ℝ)) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
              ((a ^ 2 / 2 : ℝ) : ℂ)).re) := by
    have hre : (Complex.kummerM (((k : ℝ) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
          ((a ^ 2 / 2 : ℝ) : ℂ) +
        ((Real.sqrt 2 * a * (Real.Gamma (((k : ℝ) + 1) / 2) / Real.Gamma ((k : ℝ) / 2)) : ℝ) : ℂ) *
          Complex.kummerM ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
            ((a ^ 2 / 2 : ℝ) : ℂ)).re =
        (Complex.kummerM (((k : ℝ) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) ((a ^ 2 / 2 : ℝ) : ℂ)).re +
          Real.sqrt 2 * a * (Real.Gamma ((1 + (k : ℝ)) / 2) / Real.Gamma ((k : ℝ) / 2)) *
            (Complex.kummerM (((1 + (k : ℝ)) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
              ((a ^ 2 / 2 : ℝ) : ℂ)).re := by
      rw [Complex.add_re, Complex.re_ofReal_mul, add_comm (k : ℝ) 1]
    rw [hre] at hmgf
    have hmul := congrArg (((2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) * ·) hmgf
    rw [← mul_assoc, one_div, mul_inv_cancel₀ h2Γ_ne, one_mul] at hmul
    exact hmul
  rw [← hsub, hchi_int]
  have h2π : (2 * π) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) = π ^ (-(k : ℝ) / 2) := by
    rw [Real.mul_rpow two_pos.le pi_pos.le, mul_right_comm, ← Real.rpow_add two_pos,
      show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  set K : ℝ := (Complex.kummerM (((k : ℝ) / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
      ((a ^ 2 / 2 : ℝ) : ℂ)).re +
    Real.sqrt 2 * a * (Real.Gamma ((1 + (k : ℝ)) / 2) / Real.Gamma ((k : ℝ) / 2)) *
      (Complex.kummerM (((1 + (k : ℝ)) / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
        ((a ^ 2 / 2 : ℝ) : ℂ)).re
  calc (2 * π) ^ (-(k : ℝ) / 2) *
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) * K))
      = (1 / 2 : ℝ) * Real.Gamma ((k : ℝ) / 2) *
          ((2 * π) ^ (-(k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2)) * K := by ring
    _ = (1 / 2 : ℝ) * Real.Gamma ((k : ℝ) / 2) * π ^ (-(k : ℝ) / 2) * K := by rw [h2π]

/-- Quadratic expansion `-‖r • u - δ • (Aᵀ *ᵥ X)‖² / 2 = c_reg X A δ + (-r² / 2 + a_reg * r)`
for any unit vector `u ∈ S^{k-1}`. -/
private lemma neg_norm_sub_sq_div_two_eq {n k : ℕ} (X : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ)
    (δ r : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    -‖r • (u : EuclideanSpace ℝ (Fin k)) - WithLp.toLp 2 (δ • (Aᵀ *ᵥ X))‖ ^ 2 / 2 =
      c_reg X A δ + (-r ^ 2 / 2 + a_reg X A u.1.ofLp δ * r) := by
  let μ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (δ • (Aᵀ *ᵥ X))
  have hu : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := norm_eq_of_mem_sphere u
  have hnorm_ru : ‖r • (u : EuclideanSpace ℝ (Fin k))‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  have hinner : ⟪r • (u : EuclideanSpace ℝ (Fin k)), μ⟫ = a_reg X A u.1.ofLp δ * r := by
    rw [real_inner_smul_left, PiLp.inner_apply, a_reg_def]
    have hdot : (∑ j : Fin k, (δ * (Aᵀ *ᵥ X) j) * u.1.ofLp j) =
        δ * dotProduct X (A *ᵥ u.1.ofLp) := by
      have h1 : (∑ j : Fin k, (δ * (Aᵀ *ᵥ X) j) * u.1.ofLp j) =
          δ * ((Aᵀ *ᵥ X) ⬝ᵥ u.1.ofLp) := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.transpose_transpose]
    have hsum : (∑ j : Fin k, inner ℝ (u.1.ofLp j) (μ.ofLp j)) =
        ∑ j : Fin k, (δ * (Aᵀ *ᵥ X) j) * u.1.ofLp j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [μ]
    rw [hsum, hdot]; ring
  have hnorm_μ : ‖μ‖ ^ 2 = δ ^ 2 * dotProduct X ((A * Aᵀ) *ᵥ X) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h1 : (∑ j : Fin k, (δ * (Aᵀ *ᵥ X) j) ^ 2) =
        δ ^ 2 * ((Aᵀ *ᵥ X) ⬝ᵥ (Aᵀ *ᵥ X)) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (Aᵀ *ᵥ X) ⬝ᵥ (Aᵀ *ᵥ X) = dotProduct X ((A * Aᵀ) *ᵥ X) := by
      rw [Matrix.dotProduct_mulVec (Aᵀ *ᵥ X) Aᵀ X, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    simpa [μ] using h1.trans (congrArg (δ ^ 2 * ·) h2)
  rw [norm_sub_sq_real, hnorm_ru, hinner, hnorm_μ, c_reg_def]
  ring

/-- Nonnegativity of `bhowmikKingSphereDensity` for `1 ≤ k` and every `u : Fin k → ℝ`. -/
theorem bhowmikKingSphereDensity_nonneg {n k : ℕ} (hk : 1 ≤ k) (X : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (δ : ℝ) (u : Fin k → ℝ) :
    0 ≤ bhowmikKingSphereDensity k X A δ u := by
  have heq := integral_radial_gaussian_eq hk (a_reg X A u δ)
  have hden : bhowmikKingSphereDensity k X A δ u =
      Real.exp (c_reg X A δ) * ((2 * π) ^ (-(k : ℝ) / 2) *
        ∫ r in Ioi (0 : ℝ), r ^ (k - 1) * Real.exp (-r ^ 2 / 2 + a_reg X A u δ * r)) := by
    rw [heq, bhowmikKingSphereDensity]; ring
  rw [hden]
  refine mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.rpow_nonneg (by positivity) _) ?_)
  exact setIntegral_nonneg measurableSet_Ioi fun r hr ↦
    mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_nonneg _)

/-- Exact radial `lintegral` evaluation yielding `ENNReal.ofReal (bhowmikKingSphereDensity ...)`. -/
private lemma radial_gaussian_lintegral_eq_bhowmikKing {n k : ℕ} (hk : 1 ≤ k) (X : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin k) ℝ) (δ : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (k - 1)) *
        ENNReal.ofReal ((2 * π) ^ (-(k : ℝ) / 2) *
          Real.exp (-‖r • (u : EuclideanSpace ℝ (Fin k)) -
            WithLp.toLp 2 (δ • (Aᵀ *ᵥ X))‖ ^ 2 / 2)) =
      ENNReal.ofReal (bhowmikKingSphereDensity k X A δ u.1.ofLp) := by
  let C : ℝ := (2 * π) ^ (-(k : ℝ) / 2) * Real.exp (c_reg X A δ)
  have hC_nn : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (k - 1)) *
          ENNReal.ofReal ((2 * π) ^ (-(k : ℝ) / 2) *
            Real.exp (-‖r • (u : EuclideanSpace ℝ (Fin k)) -
              WithLp.toLp 2 (δ • (Aᵀ *ᵥ X))‖ ^ 2 / 2)) =
        ENNReal.ofReal C *
          ENNReal.ofReal (r ^ (k - 1) * Real.exp (-r ^ 2 / 2 + a_reg X A u.1.ofLp δ * r)) := by
    intro r (hr : 0 < r)
    rw [neg_norm_sub_sq_div_two_eq X A δ r u, Real.exp_add,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← ENNReal.ofReal_mul hC_nn]
    congr 1; simp only [C]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_radial_gaussian hk (a_reg X A u.1.ofLp δ))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        exact mul_nonneg (pow_nonneg hr.le _) (Real.exp_nonneg _)),
    ← ENNReal.ofReal_mul hC_nn]
  congr 1
  have heq := integral_radial_gaussian_eq hk (a_reg X A u.1.ofLp δ)
  calc C * ∫ r in Ioi (0 : ℝ), r ^ (k - 1) * Real.exp (-r ^ 2 / 2 + a_reg X A u.1.ofLp δ * r)
      = Real.exp (c_reg X A δ) * ((2 * π) ^ (-(k : ℝ) / 2) *
          ∫ r in Ioi (0 : ℝ), r ^ (k - 1) * Real.exp (-r ^ 2 / 2 + a_reg X A u.1.ofLp δ * r)) := by
        simp only [C]; ring
    _ = bhowmikKingSphereDensity k X A δ u.1.ofLp := by
        rw [heq, bhowmikKingSphereDensity]; ring

/-- **Bhowmik–King (2013) conditional spherical density theorem (`toSphere`)**:
under `regCondLaw X Z (δ * σ, β, σ)` with `1 ≤ k`, `Aᵀ * A = 1`, and `Aᵀ * Z = 0`, the unit
direction `U_n = TauCeti.sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ Y))` has density
`ENNReal.ofReal (bhowmikKingSphereDensity k X A δ u.1.ofLp)` with respect to spherical surface
measure `(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere` (`sec:regression`). -/
theorem regSphereDirection_hasDensity_toSphere {n d k : ℕ} (hk : 1 ≤ k)
    (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ) {A : Matrix (Fin n) (Fin k) ℝ}
    (hAA : Aᵀ * A = 1) (hAZ : Aᵀ * Z = 0) (δ : ℝ) (β : Fin d → ℝ) (σ : {σ : ℝ // 0 < σ})
    (e : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (regCondLaw X Z (δ * σ.1, β, σ)).map
        (fun y : Fin n → ℝ ↦ sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
      ((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere).withDensity fun u ↦
        ENNReal.ofReal (bhowmikKingSphereDensity k X A δ u.1.ofLp) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  have hscale_dir : (fun y : Fin n → ℝ ↦ sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
      sphereDirection e ∘ (fun y : Fin n → ℝ ↦ σ.1⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)) := by
    funext y
    simp only [Function.comp_apply]
    rcases eq_or_ne (WithLp.toLp 2 (Aᵀ *ᵥ y)) 0 with h0 | hne
    · rw [h0, smul_zero]
    · ext1
      rw [coe_sphereDirection_of_ne_zero e hne,
        coe_sphereDirection_of_ne_zero e (smul_ne_zero (inv_pos.mpr σ.2).ne' hne),
        NormedSpace.normalize_smul_of_pos (inv_pos.mpr σ.2)]
  have hmeas_proj : Measurable (fun y : Fin n → ℝ ↦ σ.1⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)) :=
    (measurable_const_smul σ.1⁻¹).comp ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable.comp
      (continuous_const.matrix_mulVec continuous_id).measurable)
  rw [hscale_dir, ← Measure.map_map (measurable_sphereDirection e) hmeas_proj,
    regCondLaw_map_scaled_orthProj X Z hAA hAZ δ β σ]
  let G : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal ((2 * π) ^ (-(k : ℝ) / 2) *
      Real.exp (-‖w - WithLp.toLp 2 (δ • (Aᵀ *ᵥ X))‖ ^ 2 / 2))
  have hG_meas : Measurable G := by fun_prop
  ext s hs
  have hpre : MeasurableSet (sphereDirection e ⁻¹' s) := measurable_sphereDirection e hs
  rw [Measure.map_apply (measurable_sphereDirection e) hs, withDensity_apply _ hpre,
    withDensity_apply _ hs, ← lintegral_indicator hpre, ← lintegral_indicator hs,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi (hG_meas.indicator hpre)]
  refine lintegral_congr fun u ↦ ?_
  have hslice : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) - 1)) *
          (sphereDirection e ⁻¹' s).indicator G (r • (u : EuclideanSpace ℝ (Fin k))) =
        s.indicator (fun _ ↦ ENNReal.ofReal (r ^ (k - 1)) *
          G (r • (u : EuclideanSpace ℝ (Fin k)))) u := fun r hr ↦ by
    rw [finrank_euclideanSpace_fin]
    have hdir : sphereDirection e (r • (u : EuclideanSpace ℝ (Fin k))) = u :=
      sphereDirection_smul_of_pos e (mem_Ioi.mp hr) u
    by_cases hu : u ∈ s <;> simp [hdir, hu]
  rw [setLIntegral_congr_fun measurableSet_Ioi hslice]
  by_cases hu : u ∈ s
  · simp only [indicator_of_mem hu]
    exact radial_gaussian_lintegral_eq_bhowmikKing hk X A δ u
  · simp [indicator_of_notMem hu]

/-- **Bhowmik–King (2013) conditional spherical density theorem (`uniformSphereMeasure`)**:
with respect to the normalized uniform probability measure on `S^{k-1}`, `U_n` has density
`ENNReal.ofReal (bhowmikKingUniformSphereDensity k X A δ u.1.ofLp)`. -/
theorem regSphereDirection_hasDensity_uniformSphereMeasure {n d k : ℕ} (hk : 1 ≤ k)
    (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ) {A : Matrix (Fin n) (Fin k) ℝ}
    (hAA : Aᵀ * A = 1) (hAZ : Aᵀ * Z = 0) (δ : ℝ) (β : Fin d → ℝ) (σ : {σ : ℝ // 0 < σ})
    (e : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (regCondLaw X Z (δ * σ.1, β, σ)).map
        (fun y : Fin n → ℝ ↦ sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin k))).withDensity fun u ↦
        ENNReal.ofReal (bhowmikKingUniformSphereDensity k X A δ u.1.ofLp) := by
  rw [regSphereDirection_hasDensity_toSphere hk X Z hAA hAZ δ β σ e, uniformSphereMeasure_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hΓ_pos : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (half_pos hk_pos)
  have hπ_pos : 0 < π ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos pi_pos _
  have hsurf_pos : 0 < 2 * π ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) := by positivity
  have hinv_area : ((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere univ)⁻¹ =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.Gamma ((k : ℝ) / 2) * π ^ (-(k : ℝ) / 2)) := by
    rw [toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_inv_of_pos hsurf_pos]
    congr 1
    rw [inv_div, neg_div, Real.rpow_neg pi_pos.le]
    field_simp [hπ_pos.ne']
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul, hinv_area, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hs fun u _ ↦ ?_
  rw [bhowmikKingSphereDensity_eq_const_mul,
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hΓ_pos.le)
      (Real.rpow_nonneg pi_pos.le _))]

/-- Specialization of `regSphereDirection_hasDensity_toSphere` to the canonical orthonormal
complement matrix `A_n = regOrthMatrix Z hZ` when `d < n`. -/
theorem regSphereDirection_hasDensity_toSphere_regOrthMatrix {n d : ℕ} (hdn : d < n)
    (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ) (hZ : Function.Injective Z.mulVec)
    (δ : ℝ) (β : Fin d → ℝ) (σ : {σ : ℝ // 0 < σ})
    (e : sphere (0 : EuclideanSpace ℝ (Fin (n - d))) 1) :
    (regCondLaw X Z (δ * σ.1, β, σ)).map
        (fun y : Fin n → ℝ ↦ sphereDirection e (WithLp.toLp 2 ((regOrthMatrix Z hZ)ᵀ *ᵥ y))) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (n - d)))).toSphere).withDensity fun u ↦
        ENNReal.ofReal (bhowmikKingSphereDensity (n - d) X (regOrthMatrix Z hZ) δ u.1.ofLp) :=
  regSphereDirection_hasDensity_toSphere (Nat.sub_pos_of_lt hdn) X Z
    (transpose_mul_self_regOrthMatrix Z hZ) (transpose_mul_design_regOrthMatrix Z hZ) δ β σ e

/-- Under the null hypothesis `δ = 0`, `U_n` is uniformly distributed on `S^{k-1}`. -/
theorem regSphereDirection_map_zero_eq_uniformSphereMeasure {n d k : ℕ} (hk : 1 ≤ k)
    (X : Fin n → ℝ) (Z : Matrix (Fin n) (Fin d) ℝ) {A : Matrix (Fin n) (Fin k) ℝ}
    (hAA : Aᵀ * A = 1) (hAZ : Aᵀ * Z = 0) (β : Fin d → ℝ) (σ : {σ : ℝ // 0 < σ})
    (e : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (regCondLaw X Z (0, β, σ)).map
        (fun y : Fin n → ℝ ↦ sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin k)) := by
  have h := regSphereDirection_hasDensity_uniformSphereMeasure hk X Z hAA hAZ 0 β σ e
  simp only [zero_mul, bhowmikKingUniformSphereDensity_zero, ENNReal.ofReal_one] at h
  exact h.trans withDensity_one

end BhowmikKingTheorem

/-! ### 4. Concrete Non-Vacuity Witness (`n = 2, d = 1, k = 1`) -/

section ConcreteWitness

/-- **Concrete intended-domain witness (`n = 2, d = 1, k = 1`)**: for `Z = !![0; 1]`,
`A = !![1; 0]`, and `X = ![1, 0]`, verifies full column rank of `Z`, the orthonormal complement
and projector identities `Aᵀ * A = 1`, `Aᵀ * Z = 0`, `A * Aᵀ = 1 - Z (Zᵀ Z)⁻¹ Zᵀ`, the exact
null density `bhowmikKingSphereDensity 1 ![1, 0] A 0 u = (1 / 2) Γ(1 / 2) π ^ (-1 / 2) = 1 / 2`
on `S⁰ = {-1, 1}`, and both pushforward spherical density theorems. -/
theorem linearRegression_bhowmikKing_witness_fin_two_one :
    let Z : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let X : Fin 2 → ℝ := ![1, 0]
    let e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨WithLp.toLp 2 ![1], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp⟩
    Function.Injective Z.mulVec ∧
      Aᵀ * A = 1 ∧
      Aᵀ * Z = 0 ∧
      A * Aᵀ = 1 - Z * (ProbabilityTheory.gramMatrix Z)⁻¹ * Zᵀ ∧
      (∀ u : Fin 1 → ℝ,
        bhowmikKingSphereDensity 1 X A 0 u =
          (1 / 2 : ℝ) * Real.Gamma (1 / 2) * π ^ (-(1 / 2 : ℝ))) ∧
      (∀ u : Fin 1 → ℝ, bhowmikKingSphereDensity 1 X A 0 u = 1 / 2) ∧
      (regCondLaw X Z (0, ![0], ⟨1, zero_lt_one⟩)).map
          (fun y ↦ sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere).withDensity
          (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) ∧
      (regCondLaw X Z (0, ![0], ⟨1, zero_lt_one⟩)).map
          (fun y ↦ sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) := by
  intro Z A X e
  have hZ : Function.Injective Z.mulVec := by
    intro v₁ v₂ h
    ext j; fin_cases j
    have h1 := congrFun h 1
    simpa [Z, Matrix.mulVec, dotProduct] using h1
  have hAA : Aᵀ * A = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hAZ : Aᵀ * Z = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [A, Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hG : ProbabilityTheory.gramMatrix Z = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Z, ProbabilityTheory.gramMatrix_apply, Fin.sum_univ_two]
  have hProj : A * Aᵀ = 1 - Z * (ProbabilityTheory.gramMatrix Z)⁻¹ * Zᵀ := by
    rw [hG, Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin 1) (Fin 1) ℝ)), Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Z, Matrix.mul_apply, Matrix.vecHead, Function.swap]
  have hdens₁ : ∀ u : Fin 1 → ℝ,
      bhowmikKingSphereDensity 1 X A 0 u =
        (1 / 2 : ℝ) * Real.Gamma (1 / 2) * π ^ (-(1 / 2 : ℝ)) := fun u ↦ by
    rw [bhowmikKingSphereDensity_zero]; norm_num
  have hdens₂ : ∀ u : Fin 1 → ℝ, bhowmikKingSphereDensity 1 X A 0 u = 1 / 2 := fun u ↦ by
    rw [hdens₁ u, Real.Gamma_one_half_eq, Real.rpow_neg pi_pos.le, ← Real.sqrt_eq_rpow,
      mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr pi_pos).ne', mul_one]
  have hlaw_toSphere :
      (regCondLaw X Z (0, ![0], ⟨1, zero_lt_one⟩)).map
          (fun y ↦ sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere).withDensity
          (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) := by
    have h := regSphereDirection_hasDensity_toSphere le_rfl X Z hAA hAZ 0 ![0] ⟨1, zero_lt_one⟩ e
    simpa only [zero_mul, hdens₂] using h
  have hlaw_unif :
      (regCondLaw X Z (0, ![0], ⟨1, zero_lt_one⟩)).map
          (fun y ↦ sphereDirection e (WithLp.toLp 2 (Aᵀ *ᵥ y))) =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) :=
    regSphereDirection_map_zero_eq_uniformSphereMeasure le_rfl X Z hAA hAZ ![0] ⟨1, zero_lt_one⟩ e
  exact ⟨hZ, hAA, hAZ, hProj, hdens₁, hdens₂, hlaw_toSphere, hlaw_unif⟩

end ConcreteWitness

end Papers.arxiv_2208_07610
