module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiFourier
public import PaperLib.NumericalAnalysis.Approximation.Shepard.Classical
public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Beta

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Definitions and Basic Properties for Least-Squares Jacobi Polynomial Regression

Formalizes the foundational mathematical objects of BenSaber, Dabo-Niang, and Karoui
(`arXiv:2202.01283v1`, Sections 1–3):

1. **Univariate and tensor-product Jacobi polynomials (`\eqref{Eq0.1}`–`\eqref{Eq1.4}`)**:
   the symmetric Jacobi weight `omegaWeight α x = x ^ α * (1 - x) ^ α` on `[0, 1]`, the product
   weight `tensorWeight d α x`, the normalization constant
   `gammaConst d α = (B(α + 1, α + 1)) ^ d`, the multivariate symmetric Beta product measure
   `betaProdMeasure d α`, the weighted `L²([0, 1]^d, ω_α)` inner product and norm, the
   `L²([0, 1], ω_α)`-orthonormal shifted Jacobi polynomials `normShiftedJacobi α k`, and their
   tensor-product basis `tensorJacobiBasis d α m` (`m : Fin d → ℕ`).
2. **Orthogonal projection onto `ℋ_N` (`\eqref{Eq1.2}`, `\eqref{expansion_coeffs}`)**:
   Fourier–Jacobi coefficients `jacobiCoeff d α f m`, orthogonal projection
   `jacobiProj d α N f`, and finite-dimensional Parseval identity.
3. **Random design matrix, Gram matrix, and least-squares estimator
   (`\eqref{Eq1.3}`–`\eqref{minimization}`, `\eqref{1'}`)**:
   the rescaled design matrix `designMatrix α N X`, the Gram matrix
   `ProbabilityTheory.gramMatrix (designMatrix α N X)`, the least-squares coefficient vector
   `jacobiOlsCoeffs α N X Y`, the regression estimator `jacobiOlsEstimator α N X Y`, equivalence
   with minimizing the empirical sum of squares on `ℋ_N`, and the truncated estimator
   `truncJacobiEstimator α N M_f X Y`.
4. **Shepard scattered data interpolation (`\eqref{Ineq2.2}`–`\eqref{Ineq2.4}`)**:
   classical Shepard interpolation `shepardInterp`, modified compactly-supported Shepard
   interpolation `modShepardInterp`, and combined Shepard–Taylor interpolation
   `shepardTaylorInterp` on `Fin d → ℝ` via `Shepard.classicalOp`,
   `Shepard.frankeNielsonWeight`, and `Shepard.taylorPoly`.

## Main declarations

* Weights, measures, and weighted norms: `omegaWeight`, `tensorWeight`, `unitCube`, `gammaConst`,
  `betaProdMeasure`, `isProbabilityMeasure_betaProdMeasure`, `jacobiWeightedInner`,
  `jacobiWeightedNormSq`, `jacobiWeightedNorm`, `normShiftedJacobi`, `tensorJacobiBasis`.
* Orthonormality and spectral projection: `integral_normShiftedJacobi_mul`,
  `jacobiWeightedInner_tensorJacobiBasis`, `jacobiCoeff`, `jacobiProj`,
  `jacobiWeightedNormSq_jacobiProj`.
* Least-squares regression estimator: `christoffelConstant`, `etaConstant`, `designMatrix`,
  `jacobiOlsCoeffs`, `jacobiOlsEstimator`, `isMinOn_sq_err_iff_eq_jacobiOlsCoeffs`,
  `truncJacobiEstimator`.
* Shepard interpolation: `toEuclid`, `shepardInterp`, `modShepardInterp`, `shepardTaylorInterp`.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* `\eqref{notation}`, `\eqref{Eq0.1}`–`\eqref{Eq1.4}`: `omegaWeight`, `tensorWeight`,
  `unitCube`, `gammaConst`, `betaProdMeasure`, `normShiftedJacobi`, `tensorJacobiBasis`.
* `\eqref{Eq1.3}`–`\eqref{minimization}`: `designMatrix`, `jacobiOlsCoeffs`,
  `jacobiOlsEstimator`, `isMinOn_sq_err_iff_eq_jacobiOlsCoeffs`.
* `\eqref{Ineq2.1}`, `\eqref{Ineq2.2}`–`\eqref{Ineq2.4}`: `etaConstant`, `shepardInterp`,
  `modShepardInterp`, `shepardTaylorInterp`.
* `\eqref{expansion_coeffs}`, `\eqref{1'}`: `jacobiCoeff`, `jacobiProj`,
  `truncJacobiEstimator`.

## Formalization notes

None in this definitions module. See `Papers/arxiv_2202_01283/README.md` (`## Formalization Notes`)
for statement discrepancies in the main theorems.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial ProbabilityTheory Set

namespace Papers.arxiv_2202_01283

/-! ### 1. Weights, Multivariate Beta Measure, and Orthonormal Shifted Jacobi Basis -/

/-- Univariate symmetric Jacobi weight `ω_α(x) = x ^ α * (1 - x) ^ α` on `[0, 1]`. -/
def omegaWeight (α x : ℝ) : ℝ :=
  x ^ α * (1 - x) ^ α

theorem omegaWeight_def (α x : ℝ) : omegaWeight α x = x ^ α * (1 - x) ^ α := by rfl

/-- Nonnegativity of `omegaWeight α x` for `x ∈ [0, 1]`. -/
lemma omegaWeight_nonneg {α x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ omegaWeight α x := by
  rw [omegaWeight_def]
  exact mul_nonneg (Real.rpow_nonneg hx0 α) (Real.rpow_nonneg (sub_nonneg.mpr hx1) α)

/-- Tensor-product Jacobi weight `ω_α(x₁, ..., x_d) = ∏ j, ω_α(x j)` on `[0, 1]^d`. -/
def tensorWeight (d : ℕ) (α : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, omegaWeight α (x j)

theorem tensorWeight_def (d : ℕ) (α : ℝ) (x : Fin d → ℝ) :
    tensorWeight d α x = ∏ j : Fin d, omegaWeight α (x j) := by rfl

/-- The `d`-dimensional unit cube `I^d = [0, 1]^d`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1

theorem unitCube_def (d : ℕ) :
    unitCube d = Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by rfl

/-- Coordinatewise characterization of membership in `unitCube d`. -/
@[simp]
theorem mem_unitCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCube_def, Set.mem_univ_pi]

/-- Measurability of the unit cube `unitCube d`. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  rw [unitCube_def]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Nonnegativity of `tensorWeight d α x` on `unitCube d`. -/
lemma tensorWeight_nonneg {d : ℕ} {α : ℝ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    0 ≤ tensorWeight d α x := by
  rw [tensorWeight_def]
  exact Finset.prod_nonneg fun j _ ↦ omegaWeight_nonneg (mem_unitCube_iff.mp hx j).1
    (mem_unitCube_iff.mp hx j).2

/-- The normalization constant `γ_{α, d} = B(α + 1, α + 1)^d`. -/
def gammaConst (d : ℕ) (α : ℝ) : ℝ :=
  (ProbabilityTheory.beta (α + 1) (α + 1)) ^ d

theorem gammaConst_def (d : ℕ) (α : ℝ) :
    gammaConst d α = (ProbabilityTheory.beta (α + 1) (α + 1)) ^ d := by rfl

/-- Positivity of `gammaConst d α` for `α > -1`. -/
lemma gammaConst_pos (d : ℕ) {α : ℝ} (hα : -1 < α) : 0 < gammaConst d α := by
  rw [gammaConst_def]
  exact pow_pos (ProbabilityTheory.beta_pos (by linarith) (by linarith)) d

/-- The `d`-dimensional symmetric Beta product probability measure with parameters
`(α + 1, α + 1)` on each coordinate. -/
def betaProdMeasure (d : ℕ) (α : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ betaMeasure (α + 1) (α + 1)

theorem betaProdMeasure_def (d : ℕ) (α : ℝ) :
    betaProdMeasure d α = Measure.pi fun _ : Fin d ↦ betaMeasure (α + 1) (α + 1) := by rfl

/-- `betaProdMeasure d α` is a probability measure for `α > -1`. -/
theorem isProbabilityMeasure_betaProdMeasure (d : ℕ) {α : ℝ} (hα : -1 < α) :
    IsProbabilityMeasure (betaProdMeasure d α) := by
  have : IsProbabilityMeasure (betaMeasure (α + 1) (α + 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta (by linarith) (by linarith)
  rw [betaProdMeasure_def]
  infer_instance

/-- Samples from `betaProdMeasure d α` lie in `unitCube d` almost surely (`α > -1`). -/
lemma ae_mem_unitCube_betaProdMeasure (d : ℕ) {α : ℝ} (hα : -1 < α) :
    ∀ᵐ x ∂betaProdMeasure d α, x ∈ unitCube d := by
  have : IsProbabilityMeasure (betaMeasure (α + 1) (α + 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta (by linarith) (by linarith)
  rw [betaProdMeasure_def, unitCube_def, ae_iff]
  have hsub : {x : Fin d → ℝ | x ∉ Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1} ⊆
      ⋃ j : Fin d, Function.eval j ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin d ↦ betaMeasure (α + 1) (α + 1)) j
  rw [hmp.measure_preimage measurableSet_Icc.compl.nullMeasurableSet]
  exact ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure (α + 1) (α + 1))

/-- The `L²([0, 1]^d, ω_α)` weighted inner product `∫_{I^d} f(x) g(x) ω_α(x) dx`. -/
def jacobiWeightedInner (d : ℕ) (α : ℝ) (f g : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in unitCube d, f x * g x * tensorWeight d α x

theorem jacobiWeightedInner_def (d : ℕ) (α : ℝ) (f g : (Fin d → ℝ) → ℝ) :
    jacobiWeightedInner d α f g = ∫ x in unitCube d, f x * g x * tensorWeight d α x := by rfl

/-- The squared weighted norm `‖f‖_α^2 = ∫_{I^d} f(x)^2 ω_α(x) dx`. -/
def jacobiWeightedNormSq (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in unitCube d, (f x) ^ 2 * tensorWeight d α x

theorem jacobiWeightedNormSq_def (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) :
    jacobiWeightedNormSq d α f = ∫ x in unitCube d, (f x) ^ 2 * tensorWeight d α x := by rfl

/-- Self inner product equals `jacobiWeightedNormSq`. -/
lemma jacobiWeightedInner_self (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) :
    jacobiWeightedInner d α f f = jacobiWeightedNormSq d α f := by
  simp only [jacobiWeightedInner_def, jacobiWeightedNormSq_def, sq]

/-- Nonnegativity of `jacobiWeightedNormSq`. -/
lemma jacobiWeightedNormSq_nonneg {d : ℕ} {α : ℝ} (f : (Fin d → ℝ) → ℝ) :
    0 ≤ jacobiWeightedNormSq d α f := by
  rw [jacobiWeightedNormSq_def]
  refine setIntegral_nonneg (measurableSet_unitCube d) fun x hx ↦ ?_
  exact mul_nonneg (sq_nonneg _) (tensorWeight_nonneg hx)

/-- The weighted `L²([0, 1]^d, ω_α)` norm `‖f‖_α = √(‖f‖_α^2)`. -/
def jacobiWeightedNorm (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (jacobiWeightedNormSq d α f)

theorem jacobiWeightedNorm_def (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) :
    jacobiWeightedNorm d α f = Real.sqrt (jacobiWeightedNormSq d α f) := by rfl

/-- Nonnegativity of `jacobiWeightedNorm`. -/
lemma jacobiWeightedNorm_nonneg (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) :
    0 ≤ jacobiWeightedNorm d α f := by
  rw [jacobiWeightedNorm_def]
  exact Real.sqrt_nonneg _

/-- Square of `jacobiWeightedNorm` equals `jacobiWeightedNormSq`. -/
lemma jacobiWeightedNorm_sq (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) :
    (jacobiWeightedNorm d α f) ^ 2 = jacobiWeightedNormSq d α f := by
  rw [jacobiWeightedNorm_def]
  exact Real.sq_sqrt (jacobiWeightedNormSq_nonneg f)

/-- The `k`-th `L²([0, 1], ω_α)`-orthonormal shifted symmetric Jacobi polynomial
`P̃_k^{(α, α)}(x) = shiftedJacobiPoly ℝ (α + 1) (α + 1) k (x) / √h_k`. -/
def normShiftedJacobi (α : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x /
    Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) k)

theorem normShiftedJacobi_def (α : ℝ) (k : ℕ) (x : ℝ) :
    normShiftedJacobi α k x =
      (shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x /
        Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) k) := by rfl

/-- Continuity of the orthonormal shifted Jacobi polynomial `normShiftedJacobi α k`. -/
@[fun_prop]
lemma continuous_normShiftedJacobi (α : ℝ) (k : ℕ) : Continuous (normShiftedJacobi α k) := by
  rw [show normShiftedJacobi α k = fun x ↦
    (shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x /
      Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) k) from funext (normShiftedJacobi_def α k)]
  exact (shiftedJacobiPoly ℝ (α + 1) (α + 1) k).continuous.div_const _

/-- Univariate `L²([0, 1], ω_α)` orthonormality of `normShiftedJacobi α` (`α > -1`). -/
lemma integral_normShiftedJacobi_mul {α : ℝ} (hα : -1 < α) (j k : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, normShiftedJacobi α j x * normShiftedJacobi α k x *
      omegaWeight α x = if j = k then 1 else 0 := by
  have ha : 0 < α + 1 := by linarith
  have hrew :
      (fun x : ℝ ↦ normShiftedJacobi α j x * normShiftedJacobi α k x * omegaWeight α x) =
      fun x : ℝ ↦
        (Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) j) *
          Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) k))⁻¹ *
        (x ^ ((α + 1) - 1) * (1 - x) ^ ((α + 1) - 1) *
          (shiftedJacobiPoly ℝ (α + 1) (α + 1) j).eval x *
          (shiftedJacobiPoly ℝ (α + 1) (α + 1) k).eval x) := by
    ext x
    simp only [normShiftedJacobi_def, omegaWeight_def, add_sub_cancel_right]
    ring
  rw [hrew, integral_const_mul]
  split_ifs with hjk
  · subst hjk
    have hns := shiftedJacobiNormSq_pos ha ha j
    rw [Real.mul_self_sqrt hns.le]
    have hsq :
        ∫ x in Set.Icc (0 : ℝ) 1,
          x ^ ((α + 1) - 1) * (1 - x) ^ ((α + 1) - 1) *
            (shiftedJacobiPoly ℝ (α + 1) (α + 1) j).eval x *
            (shiftedJacobiPoly ℝ (α + 1) (α + 1) j).eval x =
          shiftedJacobiNormSq (α + 1) (α + 1) j := by
      simpa [sq, mul_assoc] using integral_Icc_shiftedJacobiPoly_sq ha ha j
    rw [hsq, inv_mul_cancel₀ hns.ne']
  · rw [integral_Icc_shiftedJacobiPoly_mul_eq_zero ha ha hjk, mul_zero]

/-- The `d`-variate tensor-product Jacobi polynomial `Φ_m^α(x) = ∏ j, P̃_{m j}^{(α, α)}(x j)`. -/
def tensorJacobiBasis (d : ℕ) (α : ℝ) (m : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, normShiftedJacobi α (m j) (x j)

theorem tensorJacobiBasis_def (d : ℕ) (α : ℝ) (m : Fin d → ℕ) (x : Fin d → ℝ) :
    tensorJacobiBasis d α m x = ∏ j : Fin d, normShiftedJacobi α (m j) (x j) := by rfl

/-- Continuity of the tensor-product Jacobi polynomial `tensorJacobiBasis d α m`. -/
@[fun_prop]
lemma continuous_tensorJacobiBasis (d : ℕ) (α : ℝ) (m : Fin d → ℕ) :
    Continuous (tensorJacobiBasis d α m) := by
  rw [show tensorJacobiBasis d α m = fun x ↦ ∏ j : Fin d, normShiftedJacobi α (m j) (x j) from
    funext (tensorJacobiBasis_def d α m)]
  fun_prop

/-! ### 2. Measure-Integral Bridge and Multivariate Orthonormality -/

private lemma integral_betaProdMeasure_prod {d : ℕ} {α : ℝ} (hα : -1 < α)
    (g : Fin d → ℝ → ℝ) :
    ∫ x, (∏ j : Fin d, g j (x j)) ∂betaProdMeasure d α =
      (gammaConst d α)⁻¹ * ∫ x in unitCube d, (∏ j : Fin d, g j (x j)) * tensorWeight d α x := by
  have ha : 0 < α + 1 := by linarith
  have : IsProbabilityMeasure (betaMeasure (α + 1) (α + 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha ha
  have h1d (j : Fin d) :
      ∫ t, g j t ∂betaMeasure (α + 1) (α + 1) =
        (ProbabilityTheory.beta (α + 1) (α + 1))⁻¹ *
          ∫ t in Set.Icc (0 : ℝ) 1, g j t * omegaWeight α t := by
    rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha ha, smul_eq_mul, one_div,
      MeasureTheory.integral_Icc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [smul_eq_mul, omegaWeight_def, add_sub_cancel_right]
    ring
  have hpi :
      ∫ x, (∏ j : Fin d, g j (x j)) ∂betaProdMeasure d α =
        ∏ j : Fin d, ∫ t, g j t ∂betaMeasure (α + 1) (α + 1) := by
    rw [betaProdMeasure_def]
    exact MeasureTheory.integral_fintype_prod_eq_prod g
  have hcube :
      ∫ x in unitCube d, (∏ j : Fin d, g j (x j)) * tensorWeight d α x =
        ∏ j : Fin d, ∫ t in Set.Icc (0 : ℝ) 1, g j t * omegaWeight α t := by
    rw [unitCube_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
    have hprod_eq :
        (fun x : Fin d → ℝ ↦ (∏ j : Fin d, g j (x j)) * tensorWeight d α x) =
          fun x : Fin d → ℝ ↦ ∏ j : Fin d, (g j (x j) * omegaWeight α (x j)) := by
      ext x
      simp only [tensorWeight_def, Finset.prod_mul_distrib]
    rw [hprod_eq]
    exact MeasureTheory.integral_fintype_prod_eq_prod (fun j t ↦ g j t * omegaWeight α t)
  rw [hpi, hcube, gammaConst_def]
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow]

/-- Orthogonality integral `∫ Φ_{m₁}^α Φ_{m₂}^α d(betaProdMeasure d α) = δ_{m₁, m₂} γ_{α, d}⁻¹`. -/
lemma integral_betaProdMeasure_tensorJacobiBasis_mul {d : ℕ} {α : ℝ} (hα : -1 < α)
    (m₁ m₂ : Fin d → ℕ) :
    ∫ x, tensorJacobiBasis d α m₁ x * tensorJacobiBasis d α m₂ x ∂betaProdMeasure d α =
      if m₁ = m₂ then (gammaConst d α)⁻¹ else 0 := by
  let g : Fin d → ℝ → ℝ := fun j t ↦ normShiftedJacobi α (m₁ j) t * normShiftedJacobi α (m₂ j) t
  have hprod :
      (fun x : Fin d → ℝ ↦ tensorJacobiBasis d α m₁ x * tensorJacobiBasis d α m₂ x) =
        fun x : Fin d → ℝ ↦ ∏ j : Fin d, g j (x j) := by
    ext x
    simp only [tensorJacobiBasis_def, g, Finset.prod_mul_distrib]
  rw [hprod, integral_betaProdMeasure_prod hα g,
    unitCube_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  have hprod2 :
      (fun x : Fin d → ℝ ↦ (∏ j : Fin d, g j (x j)) * tensorWeight d α x) =
        fun x : Fin d → ℝ ↦ ∏ j : Fin d, (g j (x j) * omegaWeight α (x j)) := by
    ext x
    simp only [tensorWeight_def, Finset.prod_mul_distrib]
  rw [hprod2, MeasureTheory.integral_fintype_prod_eq_prod (fun j t ↦ g j t * omegaWeight α t)]
  simp_rw [g, integral_normShiftedJacobi_mul hα]
  by_cases hm : m₁ = m₂
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    have hex : ∃ j : Fin d, m₁ j ≠ m₂ j := by
      by_contra! h
      exact hm (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    rw [mul_eq_zero]
    right
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Multivariate `L²([0, 1]^d, ω_α)`-orthonormality of `tensorJacobiBasis d α` (`\eqref{Eq1.1}`). -/
theorem jacobiWeightedInner_tensorJacobiBasis {d : ℕ} {α : ℝ} (hα : -1 < α)
    (m₁ m₂ : Fin d → ℕ) :
    jacobiWeightedInner d α (tensorJacobiBasis d α m₁) (tensorJacobiBasis d α m₂) =
      if m₁ = m₂ then 1 else 0 := by
  let g : Fin d → ℝ → ℝ := fun j t ↦ normShiftedJacobi α (m₁ j) t * normShiftedJacobi α (m₂ j) t
  have h1 := integral_betaProdMeasure_prod hα g
  have h2 := integral_betaProdMeasure_tensorJacobiBasis_mul hα m₁ m₂
  have hprod :
      (fun x : Fin d → ℝ ↦ tensorJacobiBasis d α m₁ x * tensorJacobiBasis d α m₂ x) =
        fun x : Fin d → ℝ ↦ ∏ j : Fin d, g j (x j) := by
    ext x
    simp only [tensorJacobiBasis_def, g, Finset.prod_mul_distrib]
  rw [hprod] at h2
  rw [jacobiWeightedInner_def]
  have hprod' :
      (fun x : Fin d → ℝ ↦
        tensorJacobiBasis d α m₁ x * tensorJacobiBasis d α m₂ x * tensorWeight d α x) =
      fun x : Fin d → ℝ ↦ (∏ j : Fin d, g j (x j)) * tensorWeight d α x := by
    ext x
    rw [congrFun hprod x]
  rw [hprod']
  have hgam_ne : gammaConst d α ≠ 0 := (gammaConst_pos d hα).ne'
  rw [h2] at h1
  split_ifs at h1 ⊢ with hm
  · exact mul_left_cancel₀ (inv_ne_zero hgam_ne) (h1.symm.trans (mul_one _).symm)
  · exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero hgam_ne)

/-! ### 3. Orthogonal Projection onto `ℋ_N` and Parseval Identity -/

/-- The `m`-th Fourier–Jacobi expansion coefficient `C_m(f) = ⟨f, Φ_m^α⟩_α`. -/
def jacobiCoeff (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ) : ℝ :=
  jacobiWeightedInner d α f (tensorJacobiBasis d α m)

theorem jacobiCoeff_def (d : ℕ) (α : ℝ) (f : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ) :
    jacobiCoeff d α f m = jacobiWeightedInner d α f (tensorJacobiBasis d α m) := by rfl

/-- The orthogonal projection `π_N f` onto `ℋ_N = span { Φ_m^α : m ∈ [[0, N]]^d }`
(`\eqref{Eq1.2}`, `\eqref{Eq3.9}`). -/
def jacobiProj (d : ℕ) (α : ℝ) (N : ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ m : Fin d → Fin (N + 1),
    jacobiCoeff d α f (fun j ↦ (m j).val) * tensorJacobiBasis d α (fun j ↦ (m j).val) x

theorem jacobiProj_def (d : ℕ) (α : ℝ) (N : ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    jacobiProj d α N f x =
      ∑ m : Fin d → Fin (N + 1),
        jacobiCoeff d α f (fun j ↦ (m j).val) * tensorJacobiBasis d α (fun j ↦ (m j).val) x := by
  rfl

/-- Any polynomial expansion `g(x) = ∑_{m ∈ [[0, N]]^d} c_m Φ_m^α(x)` satisfies
`‖g‖_α^2 = ∑_{m ∈ [[0, N]]^d} c_m^2` (finite-dimensional Parseval identity). -/
theorem jacobiWeightedNormSq_linComb {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    (c : (Fin d → Fin (N + 1)) → ℝ) :
    jacobiWeightedNormSq d α
        (fun x ↦ ∑ m : Fin d → Fin (N + 1), c m * tensorJacobiBasis d α (fun j ↦ (m j).val) x) =
      ∑ m : Fin d → Fin (N + 1), (c m) ^ 2 := by
  have hint_term (m₁ m₂ : Fin d → Fin (N + 1)) :
      IntegrableOn
        (fun x : Fin d → ℝ ↦
          c m₁ * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
            (c m₂ * tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x) * tensorWeight d α x)
        (unitCube d) volume := by
    have hcont :
        Continuous (fun x : Fin d → ℝ ↦
          c m₁ * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
            (c m₂ * tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x)) := by
      fun_prop
    have hae : ∀ᵐ x ∂Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1),
        x ∈ Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
      rw [← MeasureTheory.Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]
      exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    rw [IntegrableOn, unitCube_def, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
    have hprod :
        (fun x : Fin d → ℝ ↦
          c m₁ * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
            (c m₂ * tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x) * tensorWeight d α x) =
        fun x : Fin d → ℝ ↦
          (c m₁ * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
            (c m₂ * tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x)) *
            ∏ j : Fin d, (x j ^ ((α + 1) - 1) * (1 - x j) ^ ((α + 1) - 1)) := by
      ext x
      simp only [tensorWeight_def, omegaWeight_def, add_sub_cancel_right]
    rw [hprod]
    have ha : 0 < α + 1 := by linarith
    have hdom :
        Integrable (fun x : Fin d → ℝ ↦
          ∏ j : Fin d, (x j ^ ((α + 1) - 1) * (1 - x j) ^ ((α + 1) - 1)))
          (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine Integrable.fintype_prod
        (f := fun (_ : Fin d) (t : ℝ) ↦ t ^ ((α + 1) - 1) * (1 - t) ^ ((α + 1) - 1))
        (μ := fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) fun _ ↦ ?_
      simpa [IntegrableOn, add_sub_cancel_right] using
        (integrableOn_Icc_betaWeight_mul (f := fun _ ↦ (1 : ℝ)) ha ha continuousOn_const)
    have hmeas :
        AEStronglyMeasurable (fun x : Fin d → ℝ ↦
          (c m₁ * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
            (c m₂ * tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x)) *
            ∏ j : Fin d, (x j ^ ((α + 1) - 1) * (1 - x j) ^ ((α + 1) - 1)))
          (Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      hcont.aestronglyMeasurable.mul hdom.aestronglyMeasurable
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine (hdom.const_mul (max M 0)).mono' hmeas ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hp_nn : 0 ≤ ∏ j : Fin d, (x j ^ ((α + 1) - 1) * (1 - x j) ^ ((α + 1) - 1)) :=
      Finset.prod_nonneg fun j _ ↦ mul_nonneg
        (Real.rpow_nonneg (Set.mem_univ_pi.mp hx j).1 _)
        (Real.rpow_nonneg (sub_nonneg.mpr (Set.mem_univ_pi.mp hx j).2) _)
    rw [abs_of_nonneg hp_nn, ← mul_assoc,
      mul_assoc (c m₁ * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x) (c m₂)]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left M 0)) hp_nn
  rw [jacobiWeightedNormSq_def]
  have hsq_exp :
      (fun x : Fin d → ℝ ↦
        (∑ m : Fin d → Fin (N + 1), c m * tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 *
          tensorWeight d α x) =
      fun x : Fin d → ℝ ↦
        ∑ m₁ : Fin d → Fin (N + 1), ∑ m₂ : Fin d → Fin (N + 1),
          c m₁ * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
            (c m₂ * tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x) * tensorWeight d α x := by
    ext x
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hsq_exp, integral_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦ hint_term m₁ m₂]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hint_term m₁ m₂]
  have hinner (m₂ : Fin d → Fin (N + 1)) :
      (∫ x in unitCube d,
        c m₁ * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
          (c m₂ * tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x) * tensorWeight d α x) =
      if m₁ = m₂ then (c m₁) ^ 2 else 0 := by
    have hpull :
        (fun x : Fin d → ℝ ↦
          c m₁ * tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
            (c m₂ * tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x) * tensorWeight d α x) =
        fun x : Fin d → ℝ ↦
          (c m₁ * c m₂) *
            (tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x *
              tensorJacobiBasis d α (fun j ↦ (m₂ j).val) x * tensorWeight d α x) := by
      ext x; ring
    rw [hpull, integral_const_mul, ← jacobiWeightedInner_def,
      jacobiWeightedInner_tensorJacobiBasis hα]
    by_cases hm : m₁ = m₂
    · subst hm; simp [sq]
    · have hval : (fun j : Fin d ↦ (m₁ j).val) ≠ (fun j : Fin d ↦ (m₂ j).val) := by
        intro h; exact hm (funext fun j ↦ Fin.ext (congrFun h j))
      simp [hm, hval]
  simp_rw [hinner]
  simp

/-- Parseval's identity for `π_N f`: `‖π_N f‖_α^2 = ∑_{m ∈ [[0, N]]^d} C_m(f)^2`. -/
theorem jacobiWeightedNormSq_jacobiProj {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    jacobiWeightedNormSq d α (jacobiProj d α N f) =
      ∑ m : Fin d → Fin (N + 1), (jacobiCoeff d α f (fun j ↦ (m j).val)) ^ 2 := by
  rw [show jacobiProj d α N f = fun x ↦ ∑ m : Fin d → Fin (N + 1),
    jacobiCoeff d α f (fun j ↦ (m j).val) * tensorJacobiBasis d α (fun j ↦ (m j).val) x from
      funext (jacobiProj_def d α N f)]
  exact jacobiWeightedNormSq_linComb hα N (fun m ↦ jacobiCoeff d α f (fun j ↦ (m j).val))

/-! ### 4. Design Matrix, Gram Matrix, and Least-Squares Estimator -/

/-- The Christoffel endpoint constant `B_α`: `1` for `α ≥ 0` and `2` for `-1/2 ≤ α < 0`.
See `Papers/arxiv_2202_01283/README.md` (`## Formalization Notes`) for why `B_α ≤ 2` rather than
`B_α ≤ 1` is required when `-1/2 ≤ α < 0`. -/
def christoffelConstant (α : ℝ) : ℝ :=
  if 0 ≤ α then 1 else 2

theorem christoffelConstant_def (α : ℝ) :
    christoffelConstant α = if 0 ≤ α then 1 else 2 := by rfl

/-- Positivity of `christoffelConstant α`. -/
lemma christoffelConstant_pos (α : ℝ) : 0 < christoffelConstant α := by
  rw [christoffelConstant_def]; split_ifs <;> norm_num

/-- The uniform Jacobi supremum constant `η_α = (√2 / Γ(α + 1)) exp(max(0, α)/6 + α^2 / 4)`
(`\eqref{Ineq2.1}`). -/
def etaConstant (α : ℝ) : ℝ :=
  Real.sqrt 2 / Real.Gamma (α + 1) * Real.exp (max 0 α / 6 + α ^ 2 / 4)

theorem etaConstant_def (α : ℝ) :
    etaConstant α =
      Real.sqrt 2 / Real.Gamma (α + 1) * Real.exp (max 0 α / 6 + α ^ 2 / 4) := by rfl

/-- Positivity of `etaConstant α` for `α > -1`. -/
lemma etaConstant_pos {α : ℝ} (hα : -1 < α) : 0 < etaConstant α := by
  rw [etaConstant_def]
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.exp_pos _)

/-- The `n × (N + 1)^d` rescaled random design matrix `F_{d, N}^α` (`\eqref{matrixG}`). -/
def designMatrix {d n : ℕ} (α : ℝ) (N : ℕ) (X : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin d → Fin (N + 1)) ℝ :=
  Matrix.of fun i m ↦
    Real.sqrt (gammaConst d α / (n : ℝ)) * tensorJacobiBasis d α (fun j ↦ (m j).val) (X i)

theorem designMatrix_def {d n : ℕ} (α : ℝ) (N : ℕ) (X : Fin n → Fin d → ℝ) :
    designMatrix α N X = Matrix.of fun i m ↦
      Real.sqrt (gammaConst d α / (n : ℝ)) * tensorJacobiBasis d α (fun j ↦ (m j).val) (X i) := by
  rfl

/-- Entrywise formula for the rescaled design matrix `designMatrix α N X`. -/
@[simp]
theorem designMatrix_apply {d n : ℕ} (α : ℝ) (N : ℕ) (X : Fin n → Fin d → ℝ)
    (i : Fin n) (m : Fin d → Fin (N + 1)) :
    designMatrix α N X i m =
      Real.sqrt (gammaConst d α / (n : ℝ)) * tensorJacobiBasis d α (fun j ↦ (m j).val) (X i) := by
  rfl

/-- The least-squares expansion coefficient vector `Ĉ = (G_{d, N}^α)⁻¹ (F_{d, N}^α)^T y`
(`\eqref{solution1}`) via `ProbabilityTheory.multipleOlsEstimate`. -/
def jacobiOlsCoeffs {d n : ℕ} (α : ℝ) (N : ℕ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) :
    (Fin d → Fin (N + 1)) → ℝ :=
  ProbabilityTheory.multipleOlsEstimate (designMatrix α N X)
    (fun i : Fin n ↦ Real.sqrt (gammaConst d α / (n : ℝ)) * Y i)

theorem jacobiOlsCoeffs_def {d n : ℕ} (α : ℝ) (N : ℕ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) :
    jacobiOlsCoeffs α N X Y =
      ProbabilityTheory.multipleOlsEstimate (designMatrix α N X)
        (fun i : Fin n ↦ Real.sqrt (gammaConst d α / (n : ℝ)) * Y i) := by rfl

/-- The least-squares Jacobi polynomial regression estimator
`f̂_N^α(x) = ∑_{m ∈ [[0, N]]^d} Ĉ_m Φ_m^α(x)` (`\eqref{Eq1.3}`). -/
def jacobiOlsEstimator {d n : ℕ} (α : ℝ) (N : ℕ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ m : Fin d → Fin (N + 1),
    jacobiOlsCoeffs α N X Y m * tensorJacobiBasis d α (fun j ↦ (m j).val) x

theorem jacobiOlsEstimator_def {d n : ℕ} (α : ℝ) (N : ℕ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ)
    (x : Fin d → ℝ) :
    jacobiOlsEstimator α N X Y x =
      ∑ m : Fin d → Fin (N + 1),
        jacobiOlsCoeffs α N X Y m * tensorJacobiBasis d α (fun j ↦ (m j).val) x := by rfl

/-- Equivalence between `jacobiOlsCoeffs` and minimizing the empirical squared error
`∑_{i=1}^n (∑_m C_m Φ_m^α(X_i) - Y_i)^2` (`\eqref{minimization}`). -/
theorem isMinOn_sq_err_iff_eq_jacobiOlsCoeffs {d n : ℕ} (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (N : ℕ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ)
    (hG : IsUnit (ProbabilityTheory.gramMatrix (designMatrix α N X)).det)
    (c : (Fin d → Fin (N + 1)) → ℝ) :
    IsMinOn (fun β : (Fin d → Fin (N + 1)) → ℝ ↦
        ∑ i : Fin n, ((∑ m : Fin d → Fin (N + 1),
          β m * tensorJacobiBasis d α (fun j ↦ (m j).val) (X i)) - Y i) ^ 2)
      Set.univ c ↔ c = jacobiOlsCoeffs α N X Y := by
  let s : ℝ := Real.sqrt (gammaConst d α / (n : ℝ))
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos (gammaConst_pos d hα) (Nat.cast_pos.mpr hn))
  let F := designMatrix α N X
  let y : Fin n → ℝ := fun i ↦ s * Y i
  have hobj (β : (Fin d → Fin (N + 1)) → ℝ) :
      ProbabilityTheory.olsObjective F y β =
        s ^ 2 * ∑ i : Fin n, ((∑ m : Fin d → Fin (N + 1),
          β m * tensorJacobiBasis d α (fun j ↦ (m j).val) (X i)) - Y i) ^ 2 := by
    rw [ProbabilityTheory.olsObjective_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [y, F, Matrix.mulVec, dotProduct, designMatrix_apply, s]
    have hlin :
        Real.sqrt (gammaConst d α / (n : ℝ)) * Y i -
          ∑ m : Fin d → Fin (N + 1),
            Real.sqrt (gammaConst d α / (n : ℝ)) *
              tensorJacobiBasis d α (fun j ↦ (m j).val) (X i) * β m =
        -(Real.sqrt (gammaConst d α / (n : ℝ)) *
          ((∑ m : Fin d → Fin (N + 1),
            β m * tensorJacobiBasis d α (fun j ↦ (m j).val) (X i)) - Y i)) := by
      symm
      rw [← mul_neg, neg_sub, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hlin, neg_sq, mul_pow]
  have hmin_iff :
      IsMinOn (fun β ↦ ∑ i : Fin n, ((∑ m : Fin d → Fin (N + 1),
        β m * tensorJacobiBasis d α (fun j ↦ (m j).val) (X i)) - Y i) ^ 2) Set.univ c ↔
      IsMinOn (ProbabilityTheory.olsObjective F y) Set.univ c := by
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
      hobj]
    exact ⟨fun h β ↦ mul_le_mul_of_nonneg_left (h β) (sq_nonneg s),
      fun h β ↦ le_of_mul_le_mul_left (h β) (sq_pos_of_pos hs)⟩
  exact hmin_iff.trans (ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hG y c)

/-- The truncated least-squares Jacobi estimator
`F̂_N(x) = sign(f̂_N^α(x)) * min(M_f, |f̂_N^α(x)|)` (`\eqref{1'}`). -/
def truncJacobiEstimator {d n : ℕ} (α : ℝ) (N : ℕ) (M_f : ℝ)
    (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sign (jacobiOlsEstimator α N X Y x) * min M_f (|jacobiOlsEstimator α N X Y x|)

theorem truncJacobiEstimator_def {d n : ℕ} (α : ℝ) (N : ℕ) (M_f : ℝ)
    (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) (x : Fin d → ℝ) :
    truncJacobiEstimator α N M_f X Y x =
      Real.sign (jacobiOlsEstimator α N X Y x) * min M_f (|jacobiOlsEstimator α N X Y x|) := by
  rfl

/-- Uniform bound `|truncJacobiEstimator α N M_f X Y x| ≤ M_f` for `M_f ≥ 0`. -/
lemma abs_truncJacobiEstimator_le {d n : ℕ} (α : ℝ) (N : ℕ) {M_f : ℝ} (hM : 0 ≤ M_f)
    (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) (x : Fin d → ℝ) :
    |truncJacobiEstimator α N M_f X Y x| ≤ M_f := by
  rw [truncJacobiEstimator_def, abs_mul]
  rcases lt_trichotomy (jacobiOlsEstimator α N X Y x) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_neg, abs_one, one_mul,
      abs_of_nonneg (le_min hM (abs_nonneg _))]
    exact min_le_left _ _
  · rw [hzero, Real.sign_zero, abs_zero, zero_mul]
    exact hM
  · rw [Real.sign_of_pos hpos, abs_one, one_mul,
      abs_of_nonneg (le_min hM (abs_nonneg _))]
    exact min_le_left _ _

/-- Truncation contraction `|y - truncJacobiEstimator ...| ≤ |y - jacobiOlsEstimator ...|`
whenever `|y| ≤ M_f`. -/
lemma abs_sub_truncJacobiEstimator_le {d n : ℕ} (α : ℝ) (N : ℕ) {M_f : ℝ}
    (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) {y : ℝ} (hy : |y| ≤ M_f) (x : Fin d → ℝ) :
    |y - truncJacobiEstimator α N M_f X Y x| ≤ |y - jacobiOlsEstimator α N X Y x| := by
  set u := jacobiOlsEstimator α N X Y x
  have hMf : 0 ≤ M_f := (abs_nonneg y).trans hy
  have hy_bounds : -M_f ≤ y ∧ y ≤ M_f := abs_le.mp hy
  rw [truncJacobiEstimator_def]
  change |y - Real.sign u * min M_f (|u|)| ≤ |y - u|
  rcases lt_trichotomy u 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    by_cases hle : M_f ≤ -u
    · rw [min_eq_left hle, neg_one_mul, sub_neg_eq_add,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at hle
      rw [min_eq_right hle.le, neg_one_mul, neg_neg]
  · rw [hzero, Real.sign_zero, zero_mul]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]
    by_cases hle : M_f ≤ u
    · rw [min_eq_left hle, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · push Not at hle
      rw [min_eq_right hle.le]

/-! ### 5. Shepard Scattered Data Interpolation Operators (`\eqref{Ineq2.2}`–`\eqref{Ineq2.4}`) -/

/-- Canonical embedding of `Fin d → ℝ` into `EuclideanSpace ℝ (Fin d)` via `WithLp.equiv`. -/
def toEuclid {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm x

theorem toEuclid_def {d : ℕ} (x : Fin d → ℝ) :
    toEuclid x = (WithLp.equiv 2 (Fin d → ℝ)).symm x := by rfl

/-- Injectivity of the canonical Euclidean embedding `toEuclid`. -/
lemma toEuclid_injective (d : ℕ) : Function.Injective (toEuclid (d := d)) := by
  rw [show (toEuclid (d := d)) = (WithLp.equiv 2 (Fin d → ℝ)).symm from funext toEuclid_def]
  exact (WithLp.equiv 2 (Fin d → ℝ)).symm.injective

/-- Classical Shepard scattered interpolation `S_μ(f)(x)` (`\eqref{Ineq2.2}`) via
`Shepard.classicalOp`. -/
def shepardInterp {d n : ℕ} (nodes : Fin n → Fin d → ℝ) (μ : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Shepard.classicalOp (fun i ↦ toEuclid (nodes i)) μ
    (fun z ↦ f (WithLp.equiv 2 (Fin d → ℝ) z)) (toEuclid x)

theorem shepardInterp_def {d n : ℕ} (nodes : Fin n → Fin d → ℝ) (μ : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    shepardInterp nodes μ f x =
      Shepard.classicalOp (fun i ↦ toEuclid (nodes i)) μ
        (fun z ↦ f (WithLp.equiv 2 (Fin d → ℝ) z)) (toEuclid x) := by rfl

/-- Node-interpolation property of `shepardInterp` for injective nodes. -/
theorem shepardInterp_node {d n : ℕ} {nodes : Fin n → Fin d → ℝ}
    (hnodes : Function.Injective nodes) (μ : ℝ) (f : (Fin d → ℝ) → ℝ) (j : Fin n) :
    shepardInterp nodes μ f (nodes j) = f (nodes j) := by
  rw [shepardInterp_def]
  change Shepard.classicalOp (toEuclid ∘ nodes) μ
    (fun z ↦ f (WithLp.equiv 2 (Fin d → ℝ) z)) ((toEuclid ∘ nodes) j) = f (nodes j)
  rw [Shepard.classicalOp_node ((toEuclid_injective d).comp hnodes) μ _ j]
  simp [toEuclid_def]

/-- Modified compactly-supported Franke–Nielson Shepard interpolation `S_μ^R(f)(x)`
(`\eqref{Ineq2.3}`) via `Shepard.frankeNielsonWeight`. -/
def modShepardInterp {d n : ℕ} (nodes : Fin n → Fin d → ℝ) (R μ : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin n,
    Shepard.frankeNielsonWeight (fun k ↦ toEuclid (nodes k)) (fun _ ↦ R) μ i (toEuclid x) *
      f (nodes i)

theorem modShepardInterp_def {d n : ℕ} (nodes : Fin n → Fin d → ℝ) (R μ : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    modShepardInterp nodes R μ f x =
      ∑ i : Fin n,
        Shepard.frankeNielsonWeight (fun k ↦ toEuclid (nodes k)) (fun _ ↦ R) μ i (toEuclid x) *
          f (nodes i) := by rfl

/-- Node-interpolation property of `modShepardInterp` for injective nodes. -/
theorem modShepardInterp_node {d n : ℕ} {nodes : Fin n → Fin d → ℝ}
    (hnodes : Function.Injective nodes) (R μ : ℝ) (f : (Fin d → ℝ) → ℝ) (j : Fin n) :
    modShepardInterp nodes R μ f (nodes j) = f (nodes j) := by
  classical
  rw [modShepardInterp_def]
  have hcomp : Function.Injective (fun k ↦ toEuclid (nodes k)) :=
    (toEuclid_injective d).comp hnodes
  rw [Finset.sum_eq_single j]
  · rw [Shepard.frankeNielsonWeight_node_self, one_mul]
  · intro i _ hij
    rw [Shepard.frankeNielsonWeight_node_of_ne hcomp (fun _ ↦ R) μ hij.symm, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Combined Shepard–multivariate Taylor interpolation `S_{μ, r}(f)(x)` (`\eqref{Ineq2.4}`)
via `Shepard.classicalWeight` and `Shepard.taylorPoly`. -/
def shepardTaylorInterp {d n : ℕ} (nodes : Fin n → Fin d → ℝ) (μ : ℝ) (r : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin n,
    Shepard.classicalWeight (fun k ↦ toEuclid (nodes k)) μ i (toEuclid x) *
      Shepard.taylorPoly r (toEuclid (nodes i))
        (fun z ↦ f (WithLp.equiv 2 (Fin d → ℝ) z)) (toEuclid x)

theorem shepardTaylorInterp_def {d n : ℕ} (nodes : Fin n → Fin d → ℝ) (μ : ℝ) (r : ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    shepardTaylorInterp nodes μ r f x =
      ∑ i : Fin n,
        Shepard.classicalWeight (fun k ↦ toEuclid (nodes k)) μ i (toEuclid x) *
          Shepard.taylorPoly r (toEuclid (nodes i))
            (fun z ↦ f (WithLp.equiv 2 (Fin d → ℝ) z)) (toEuclid x) := by rfl

/-- Node-interpolation property of `shepardTaylorInterp` for injective nodes. -/
theorem shepardTaylorInterp_node {d n : ℕ} {nodes : Fin n → Fin d → ℝ}
    (hnodes : Function.Injective nodes) (μ : ℝ) (r : ℕ) (f : (Fin d → ℝ) → ℝ) (j : Fin n) :
    shepardTaylorInterp nodes μ r f (nodes j) = f (nodes j) := by
  rw [shepardTaylorInterp_def]
  have hcomp : Function.Injective (fun k ↦ toEuclid (nodes k)) :=
    (toEuclid_injective d).comp hnodes
  rw [Finset.sum_eq_single j]
  · rw [Shepard.classicalWeight_node_self, Shepard.taylorPoly_self, one_mul]
    simp [toEuclid_def]
  · intro i _ hij
    rw [Shepard.classicalWeight_node_of_ne hcomp μ hij.symm, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end Papers.arxiv_2202_01283
