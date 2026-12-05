module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, Pinaki Roy, "Zero energy
   states of Dirac equation in $(2+1)$-dimensional curved spacetime", arXiv:2206.14005 (v1),
   https://arxiv.org/abs/2206.14005, DOI: https://doi.org/10.1142/S0217732322502340. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Core Definitions for the $(2+1)$-Dimensional Curved-Spacetime Dirac Model

This module defines the geometric, spinorial, differential-operator, and normalization objects
for the $(2+1)$-dimensional curved spacetime with line element
`ds² = Ω(x)² (dt² - dx²) - dy²`, using the Pauli matrices `TauCeti.pauli` and Levi-Civita
Christoffel symbols `TauCeti.Manifold.christoffelSecondKind`.

## Main declarations

* `Papers.arxiv_2206_14005.minkowskiMetric`: Minkowski metric `η = diag(1, -1, -1)`.
* `Papers.arxiv_2206_14005.sigma1`, `sigma2`, `sigma3`: Pauli matrices via `TauCeti.pauli`.
* `Papers.arxiv_2206_14005.gammaBar`: flat-space Dirac matrices `γ̄⁰ = σ₃, γ̄¹ = iσ₂, γ̄² = iσ₁`.
* `Papers.arxiv_2206_14005.spacetimeMetricMatrix`, `spacetimeMetricBilin`, `vielbein`,
  `invVielbein`: metric tensor `g_μν`, bilinear form field, vielbein `e^a_μ`, inverse `E_a^μ`.
* `Papers.arxiv_2206_14005.curvedGamma`, `christoffelCoeff`, `spinConnection`,
  `spinConnectionLower`, `spinorConnection`: curved Dirac matrices, Christoffel symbols, spin
  connection, and spinor affine connection.
* `Papers.arxiv_2206_14005.diracOp`, `reducedDiracOp`, `separationAnsatz`, `reduced1DOp`:
  curved-space Dirac operator and its $(1+1)$-dimensional reduction.
* `Papers.arxiv_2206_14005.zeroEnergyMatrix`, `zeroEnergyEigval`, `zeroEnergySpinor`,
  `zeroEnergySpatialFactor`, `zeroEnergyState`: zero-energy factorization objects.
* `Papers.arxiv_2206_14005.spatialMetricMatrix`, `probDensityComplex`, `probDensity`,
  `cauchyNormSq`, `scaledProbDensity`, `normalizationConst`: Cauchy-hypersurface density and
  normalization.
* `Papers.arxiv_2206_14005.polyConformalFactor`, `coshConformalFactor`: the two families of
  conformal factors `Ω(x) = ω x^(2n) + c` and `Ω(x) = cosh(α x)^n`.

## Source correspondence

* `HR_DCST_6.28__arXiv.tex` (`arXiv:2206.14005v1`):
  - Section 2: metric, vielbeins, Christoffel symbols,
    spin connections, curved gamma matrices, spinor affine connections, and Dirac operators.
  - Section 3: Pauli
    representation, separation ansatz, zero-energy eigensystem, probability density,
    Cauchy-hypersurface norm, and polynomial / hyperbolic-cosine conformal factor families.

## Formalization notes

See `Papers/arxiv_2206_14005/README.md` (`## Formalization Notes`) for compiled statement
discrepancies regarding the factor of `2` in the curved Clifford relation, the induced spatial
metric exponent, and total spinor branch degeneracy.
-/

public section

noncomputable section

open Matrix MeasureTheory Set

namespace Papers.arxiv_2206_14005

/-! ### 1. Minkowski Metric, Pauli Matrices, and Flat-Space Dirac Matrices -/

/-- The $(2+1)$-dimensional Minkowski metric `η = diag(1, -1, -1)` in mostly-minus signature. -/
def minkowskiMetric : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -1, -1]

/-- Evaluation of `minkowskiMetric`. -/
@[simp]
theorem minkowskiMetric_apply (a b : Fin 3) :
    minkowskiMetric a b = Matrix.diagonal ![1, -1, -1] a b := by rfl

/-- The first Pauli matrix `σ₁`, obtained from `TauCeti.pauli`. -/
def sigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single 0 1)

/-- The second Pauli matrix `σ₂`, obtained from `TauCeti.pauli`. -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single 1 1)

/-- The third Pauli matrix `σ₃`, obtained from `TauCeti.pauli`. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single 2 1)

theorem sigma1_def : sigma1 = TauCeti.pauli (Pi.single 0 1) := by rfl

theorem sigma2_def : sigma2 = TauCeti.pauli (Pi.single 1 1) := by rfl

theorem sigma3_def : sigma3 = TauCeti.pauli (Pi.single 2 1) := by rfl

/-- The flat-space Minkowski Dirac gamma matrices `γ̄⁰ = σ₃`, `γ̄¹ = i σ₂`, `γ̄² = i σ₁`. -/
def gammaBar : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => sigma3
  | 1 => Complex.I • sigma2
  | 2 => Complex.I • sigma1

@[simp]
theorem gammaBar_zero : gammaBar 0 = sigma3 := by rfl

@[simp]
theorem gammaBar_one : gammaBar 1 = Complex.I • sigma2 := by rfl

@[simp]
theorem gammaBar_two : gammaBar 2 = Complex.I • sigma1 := by rfl

/-! ### 2. Curved Spacetime Metric, Vielbeins, and Connections -/

/-- The coordinate projection `Fin 3 → ℝ →L[ℝ] ℝ`. -/
private def coordProj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

/-- The curved spacetime metric matrix `g_μν(x) = diag(Ω(x)², -Ω(x)², -1)` corresponding to
`ds² = Ω(x)² (dt² - dx²) - dy²`. -/
def spacetimeMetricMatrix (Ω : ℝ → ℝ) (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![Ω x ^ 2, -(Ω x ^ 2), -1]

/-- Evaluation of `spacetimeMetricMatrix`. -/
@[simp]
theorem spacetimeMetricMatrix_apply (Ω : ℝ → ℝ) (x : ℝ) (μ ν : Fin 3) :
    spacetimeMetricMatrix Ω x μ ν = Matrix.diagonal ![Ω x ^ 2, -(Ω x ^ 2), -1] μ ν := by rfl

/-- The inverse curved spacetime metric matrix `g^μν(x) = diag(Ω(x)⁻², -Ω(x)⁻², -1)`. -/
def invSpacetimeMetricMatrix (Ω : ℝ → ℝ) (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(Ω x ^ 2)⁻¹, -((Ω x ^ 2)⁻¹), -1]

/-- Evaluation of `invSpacetimeMetricMatrix`. -/
@[simp]
theorem invSpacetimeMetricMatrix_apply (Ω : ℝ → ℝ) (x : ℝ) (μ ν : Fin 3) :
    invSpacetimeMetricMatrix Ω x μ ν =
      Matrix.diagonal ![(Ω x ^ 2)⁻¹, -((Ω x ^ 2)⁻¹), -1] μ ν := by rfl

/-- The curved spacetime metric as a smooth-type bilinear form field on coordinate space
`Fin 3 → ℝ`, with coordinates `(t, x, y) = (p 0, p 1, p 2)`. -/
def spacetimeMetricBilin (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (Ω (p 1) ^ 2) • ((coordProj 0).smulRight (coordProj 0)) -
    (Ω (p 1) ^ 2) • ((coordProj 1).smulRight (coordProj 1)) -
    ((coordProj 2).smulRight (coordProj 2))

/-- Evaluation of `spacetimeMetricBilin` on tangent vectors `v` and `w`. -/
@[simp]
theorem spacetimeMetricBilin_apply (Ω : ℝ → ℝ) (p v w : Fin 3 → ℝ) :
    spacetimeMetricBilin Ω p v w =
      Ω (p 1) ^ 2 * (v 0 * w 0) - Ω (p 1) ^ 2 * (v 1 * w 1) - v 2 * w 2 := by
  simp only [spacetimeMetricBilin, coordProj, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- The diagonal vielbein matrix `e^a_μ(x) = diag(Ω(x), Ω(x), 1)`. -/
def vielbein (Ω : ℝ → ℝ) (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![Ω x, Ω x, 1]

/-- Evaluation of `vielbein`. -/
@[simp]
theorem vielbein_apply (Ω : ℝ → ℝ) (x : ℝ) (a μ : Fin 3) :
    vielbein Ω x a μ = Matrix.diagonal ![Ω x, Ω x, 1] a μ := by rfl

/-- The inverse vielbein matrix `E_a^μ(x) = diag(Ω(x)⁻¹, Ω(x)⁻¹, 1)`. -/
def invVielbein (Ω : ℝ → ℝ) (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(Ω x)⁻¹, (Ω x)⁻¹, 1]

/-- Evaluation of `invVielbein`. -/
@[simp]
theorem invVielbein_apply (Ω : ℝ → ℝ) (x : ℝ) (a μ : Fin 3) :
    invVielbein Ω x a μ = Matrix.diagonal ![(Ω x)⁻¹, (Ω x)⁻¹, 1] a μ := by rfl

/-- The index-lowered/raised vielbein `e_b^ν(x) = ∑_{c,ρ} η_{bc} g^{νρ}(x) e^c_ρ(x)`. -/
def vielbeinLowerUpper (Ω : ℝ → ℝ) (x : ℝ) (b ν : Fin 3) : ℝ :=
  ∑ c : Fin 3, ∑ ρ : Fin 3,
    minkowskiMetric b c * invSpacetimeMetricMatrix Ω x ν ρ * vielbein Ω x c ρ

theorem vielbeinLowerUpper_def (Ω : ℝ → ℝ) (x : ℝ) (b ν : Fin 3) :
    vielbeinLowerUpper Ω x b ν =
      ∑ c : Fin 3, ∑ ρ : Fin 3,
        minkowskiMetric b c * invSpacetimeMetricMatrix Ω x ν ρ * vielbein Ω x c ρ := by rfl

/-- The curved-spacetime Dirac gamma matrices `γ^μ(x) = ∑_a E_a^μ(x) γ̄^a`. -/
def curvedGamma (Ω : ℝ → ℝ) (x : ℝ) (μ : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, (invVielbein Ω x a μ : ℂ) • gammaBar a

theorem curvedGamma_def (Ω : ℝ → ℝ) (x : ℝ) (μ : Fin 3) :
    curvedGamma Ω x μ = ∑ a : Fin 3, (invVielbein Ω x a μ : ℂ) • gammaBar a := by rfl

/-- The Levi-Civita Christoffel symbol `Γ^ν_{σμ}(p)` of `spacetimeMetricBilin Ω`, computed via
`TauCeti.Manifold.christoffelSecondKind` in the standard coordinate basis of `Fin 3 → ℝ`. -/
def christoffelCoeff (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) (ν σ μ : Fin 3) : ℝ :=
  (Pi.basisFun ℝ (Fin 3)).repr
    (TauCeti.Manifold.christoffelSecondKind (spacetimeMetricBilin Ω) p
      (Pi.single σ 1) (Pi.single μ 1)) ν

theorem christoffelCoeff_def (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) (ν σ μ : Fin 3) :
    christoffelCoeff Ω p ν σ μ =
      (Pi.basisFun ℝ (Fin 3)).repr
        (TauCeti.Manifold.christoffelSecondKind (spacetimeMetricBilin Ω) p
          (Pi.single σ 1) (Pi.single μ 1)) ν := by rfl

/-- The spin connection `ω^a_{bμ}(p) = ∑_ν e^a_ν (∂_μ E_b^ν + ∑_σ Γ^ν_{σμ} E_b^σ)`. -/
def spinConnection (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) (a b μ : Fin 3) : ℝ :=
  ∑ ν : Fin 3, vielbein Ω (p 1) a ν *
    (fderiv ℝ (fun q : Fin 3 → ℝ ↦ invVielbein Ω (q 1) b ν) p (Pi.single μ 1) +
      ∑ σ : Fin 3, christoffelCoeff Ω p ν σ μ * invVielbein Ω (p 1) b σ)

theorem spinConnection_def (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) (a b μ : Fin 3) :
    spinConnection Ω p a b μ =
      ∑ ν : Fin 3, vielbein Ω (p 1) a ν *
        (fderiv ℝ (fun q : Fin 3 → ℝ ↦ invVielbein Ω (q 1) b ν) p (Pi.single μ 1) +
          ∑ σ : Fin 3, christoffelCoeff Ω p ν σ μ * invVielbein Ω (p 1) b σ) := by rfl

/-- The lowered-index spin connection `ω_{abμ}(p) = ∑_c η_{ac} ω^c_{bμ}(p)`. -/
def spinConnectionLower (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) (a b μ : Fin 3) : ℝ :=
  ∑ c : Fin 3, minkowskiMetric a c * spinConnection Ω p c b μ

theorem spinConnectionLower_def (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) (a b μ : Fin 3) :
    spinConnectionLower Ω p a b μ =
      ∑ c : Fin 3, minkowskiMetric a c * spinConnection Ω p c b μ := by rfl

/-- The spinor affine connection `Γ_μ(p) = (1/8) ∑_{a,b} ω_{abμ}(p) [γ̄^a, γ̄^b]`. -/
def spinorConnection (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) (μ : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((8 : ℂ)⁻¹) • ∑ a : Fin 3, ∑ b : Fin 3,
    (spinConnectionLower Ω p a b μ : ℂ) • (gammaBar a * gammaBar b - gammaBar b * gammaBar a)

theorem spinorConnection_def (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) (μ : Fin 3) :
    spinorConnection Ω p μ =
      ((8 : ℂ)⁻¹) • ∑ a : Fin 3, ∑ b : Fin 3,
        (spinConnectionLower Ω p a b μ : ℂ) •
          (gammaBar a * gammaBar b - gammaBar b * gammaBar a) := by rfl

/-! ### 3. Dirac Differential Operators and Separation Ansatz -/

/-- The coordinate partial derivative `∂_μ Ψ(p)` of a two-component spinor field on `Fin 3 → ℝ`. -/
def partialDeriv (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (μ : Fin 3) (p : Fin 3 → ℝ) : Fin 2 → ℂ :=
  fderiv ℝ Ψ p (Pi.single μ 1)

@[simp]
theorem partialDeriv_apply (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (μ : Fin 3) (p : Fin 3 → ℝ) :
    partialDeriv Ψ μ p = fderiv ℝ Ψ p (Pi.single μ 1) := by rfl

/-- The spinor covariant derivative `(∂_μ + Γ_μ) Ψ(p)`. -/
def covariantDeriv (Ω : ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (μ : Fin 3) (p : Fin 3 → ℝ) :
    Fin 2 → ℂ :=
  partialDeriv Ψ μ p + (spinorConnection Ω p μ).mulVec (Ψ p)

theorem covariantDeriv_def (Ω : ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ))
    (μ : Fin 3) (p : Fin 3 → ℝ) :
    covariantDeriv Ω Ψ μ p = partialDeriv Ψ μ p + (spinorConnection Ω p μ).mulVec (Ψ p) := by rfl

/-- The curved-spacetime Dirac operator with general electromagnetic potential `A_μ(t, x, y)`
and charge `e`: `[i γ^μ (∂_μ + Γ_μ) - e γ^μ A_μ - M] Ψ`. -/
def diracOpEM (Ω : ℝ → ℝ) (e : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (M : ℝ)
    (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (p : Fin 3 → ℝ) : Fin 2 → ℂ :=
  (∑ μ : Fin 3, Complex.I • (curvedGamma Ω (p 1) μ).mulVec (covariantDeriv Ω Ψ μ p)) -
    (∑ μ : Fin 3, ((e * A p μ : ℝ) : ℂ) • (curvedGamma Ω (p 1) μ).mulVec (Ψ p)) -
    (M : ℂ) • Ψ p

theorem diracOpEM_def (Ω : ℝ → ℝ) (e : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (M : ℝ)
    (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (p : Fin 3 → ℝ) :
    diracOpEM Ω e A M Ψ p =
      (∑ μ : Fin 3, Complex.I • (curvedGamma Ω (p 1) μ).mulVec (covariantDeriv Ω Ψ μ p)) -
        (∑ μ : Fin 3, ((e * A p μ : ℝ) : ℂ) • (curvedGamma Ω (p 1) μ).mulVec (Ψ p)) -
        (M : ℂ) • Ψ p := by rfl

/-- The curved-spacetime Dirac operator `[i γ^μ (∂_μ + Γ_μ) - γ^0 V(x) - M] Ψ` for a pure
scalar potential `e A_μ = (V(x), 0, 0)`. -/
def diracOp (Ω V : ℝ → ℝ) (M : ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (p : Fin 3 → ℝ) :
    Fin 2 → ℂ :=
  (∑ μ : Fin 3, Complex.I • (curvedGamma Ω (p 1) μ).mulVec (covariantDeriv Ω Ψ μ p)) -
    (V (p 1) : ℂ) • (curvedGamma Ω (p 1) 0).mulVec (Ψ p) -
    (M : ℂ) • Ψ p

theorem diracOp_def (Ω V : ℝ → ℝ) (M : ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (p : Fin 3 → ℝ) :
    diracOp Ω V M Ψ p =
      (∑ μ : Fin 3, Complex.I • (curvedGamma Ω (p 1) μ).mulVec (covariantDeriv Ω Ψ μ p)) -
        (V (p 1) : ℂ) • (curvedGamma Ω (p 1) 0).mulVec (Ψ p) -
        (M : ℂ) • Ψ p := by rfl

/-- The left-multiplied curved Dirac operator
`{i (∂_0 + (Ω'/(2Ω)) γ̄⁰γ̄¹) - V(x) + i γ̄⁰γ̄¹ ∂_1 + i Ω γ̄⁰γ̄² ∂_2 - Ω γ̄⁰ M} Ψ`. -/
def reducedDiracOp (Ω V : ℝ → ℝ) (M : ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (p : Fin 3 → ℝ) :
    Fin 2 → ℂ :=
  Complex.I • (partialDeriv Ψ 0 p +
      (((deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ) • (gammaBar 0 * gammaBar 1)).mulVec (Ψ p)) -
    (V (p 1) : ℂ) • Ψ p +
    Complex.I • (gammaBar 0 * gammaBar 1).mulVec (partialDeriv Ψ 1 p) +
    (Complex.I * (Ω (p 1) : ℂ)) • (gammaBar 0 * gammaBar 2).mulVec (partialDeriv Ψ 2 p) -
    ((Ω (p 1) * M : ℝ) : ℂ) • (gammaBar 0).mulVec (Ψ p)

theorem reducedDiracOp_def (Ω V : ℝ → ℝ) (M : ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ))
    (p : Fin 3 → ℝ) :
    reducedDiracOp Ω V M Ψ p =
      Complex.I • (partialDeriv Ψ 0 p +
          (((deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ) • (gammaBar 0 * gammaBar 1)).mulVec (Ψ p)) -
        (V (p 1) : ℂ) • Ψ p +
        Complex.I • (gammaBar 0 * gammaBar 1).mulVec (partialDeriv Ψ 1 p) +
        (Complex.I * (Ω (p 1) : ℂ)) • (gammaBar 0 * gammaBar 2).mulVec (partialDeriv Ψ 2 p) -
        ((Ω (p 1) * M : ℝ) : ℂ) • (gammaBar 0).mulVec (Ψ p) := by rfl

/-- The stationary plane-wave separation ansatz
`Ψ(t, x, y) = (√(Ω(x)))⁻¹ exp(-i E t + i k_y y) ψ(x)`. -/
def separationAnsatz (Ω : ℝ → ℝ) (E ky : ℝ) (ψ : ℝ → Fin 2 → ℂ) (p : Fin 3 → ℝ) :
    Fin 2 → ℂ :=
  (((Real.sqrt (Ω (p 1)))⁻¹ : ℝ) : ℂ) •
    (Complex.exp (Complex.I * ((-E * p 0 + ky * p 2 : ℝ) : ℂ)) • ψ (p 1))

@[simp]
theorem separationAnsatz_apply (Ω : ℝ → ℝ) (E ky : ℝ) (ψ : ℝ → Fin 2 → ℂ) (p : Fin 3 → ℝ) :
    separationAnsatz Ω E ky ψ p =
      (((Real.sqrt (Ω (p 1)))⁻¹ : ℝ) : ℂ) •
        (Complex.exp (Complex.I * ((-E * p 0 + ky * p 2 : ℝ) : ℂ)) • ψ (p 1)) := by rfl

/-- The reduced one-dimensional Dirac operator
`[-i σ₁ ∂_x - σ₂ (k_y Ω(x)) + σ₃ (M Ω(x)) + V(x) - E] ψ(x)`. -/
def reduced1DOp (Ω V : ℝ → ℝ) (M E ky : ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  (-Complex.I) • sigma1.mulVec (deriv ψ x) -
    ((ky * Ω x : ℝ) : ℂ) • sigma2.mulVec (ψ x) +
    ((M * Ω x : ℝ) : ℂ) • sigma3.mulVec (ψ x) +
    ((V x - E : ℝ) : ℂ) • ψ x

theorem reduced1DOp_def (Ω V : ℝ → ℝ) (M E ky : ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    reduced1DOp Ω V M E ky ψ x =
      (-Complex.I) • sigma1.mulVec (deriv ψ x) -
        ((ky * Ω x : ℝ) : ℂ) • sigma2.mulVec (ψ x) +
        ((M * Ω x : ℝ) : ℂ) • sigma3.mulVec (ψ x) +
        ((V x - E : ℝ) : ℂ) • ψ x := by rfl

/-! ### 4. Zero-Energy Eigensystem and Explicit Wavefunctions -/

/-- The `2 × 2` zero-energy coefficient matrix `σ₃ k_y + σ₂ M + i σ₁ k_v`. -/
def zeroEnergyMatrix (ky M kv : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ky : ℂ) • sigma3 + (M : ℂ) • sigma2 + (Complex.I * (kv : ℂ)) • sigma1

theorem zeroEnergyMatrix_def (ky M kv : ℝ) :
    zeroEnergyMatrix ky M kv =
      (ky : ℂ) • sigma3 + (M : ℂ) • sigma2 + (Complex.I * (kv : ℂ)) • sigma1 := by rfl

/-- The eigenvalue `λ_σ = σ √(k_y² + M² - k_v²)` of `zeroEnergyMatrix ky M kv`, taking the real
branch when `k_y² + M² ≥ k_v²` and the pure imaginary branch `i σ √(k_v² - k_y² - M²)` when
`k_v² ≥ k_y² + M²`. -/
def zeroEnergyEigval (ky M kv σ : ℝ) : ℂ :=
  if 0 ≤ ky ^ 2 + M ^ 2 - kv ^ 2 then
    ((σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) : ℝ) : ℂ)
  else
    Complex.I * ((σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) : ℂ)

theorem zeroEnergyEigval_def (ky M kv σ : ℝ) :
    zeroEnergyEigval ky M kv σ =
      if 0 ≤ ky ^ 2 + M ^ 2 - kv ^ 2 then
        ((σ * Real.sqrt (ky ^ 2 + M ^ 2 - kv ^ 2) : ℝ) : ℂ)
      else
        Complex.I * ((σ * Real.sqrt (kv ^ 2 - ky ^ 2 - M ^ 2) : ℝ) : ℂ) := by rfl

/-- The constant spinor eigenvector `χ_σ = (1, i (λ_σ - k_y) / (M - k_v))ᵀ`. -/
def zeroEnergySpinor (ky M kv σ : ℝ) : Fin 2 → ℂ :=
  ![1, Complex.I * (zeroEnergyEigval ky M kv σ - (ky : ℂ)) / ((M - kv : ℝ) : ℂ)]

@[simp]
theorem zeroEnergySpinor_zero (ky M kv σ : ℝ) :
    zeroEnergySpinor ky M kv σ 0 = 1 := by rfl

@[simp]
theorem zeroEnergySpinor_one (ky M kv σ : ℝ) :
    zeroEnergySpinor ky M kv σ 1 =
      Complex.I * (zeroEnergyEigval ky M kv σ - (ky : ℂ)) / ((M - kv : ℝ) : ℂ) := by rfl

/-- Nonsingular polynomial-entry zero-energy spinor `(λ_σ + k_y, i (M + k_v))ᵀ`, agreeing with
`-i (M - k_v)` or `(λ_σ + k_y)` scaling of `χ_σ` and remaining smooth across `M = k_v`. -/
def zeroEnergySpinorAlt (ky M kv σ : ℝ) : Fin 2 → ℂ :=
  ![zeroEnergyEigval ky M kv σ + (ky : ℂ), Complex.I * ((M + kv : ℝ) : ℂ)]

@[simp]
theorem zeroEnergySpinorAlt_zero (ky M kv σ : ℝ) :
    zeroEnergySpinorAlt ky M kv σ 0 = zeroEnergyEigval ky M kv σ + (ky : ℂ) := by rfl

@[simp]
theorem zeroEnergySpinorAlt_one (ky M kv σ : ℝ) :
    zeroEnergySpinorAlt ky M kv σ 1 = Complex.I * ((M + kv : ℝ) : ℂ) := by rfl

/-- The spatial phase/exponential factor `φ_σ(x) = exp(-λ_σ ∫₀ˣ Ω(s) ds)`. -/
def zeroEnergySpatialFactor (Ω : ℝ → ℝ) (ky M kv σ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-zeroEnergyEigval ky M kv σ * ((∫ s in (0 : ℝ)..x, Ω s : ℝ) : ℂ))

@[simp]
theorem zeroEnergySpatialFactor_apply (Ω : ℝ → ℝ) (ky M kv σ : ℝ) (x : ℝ) :
    zeroEnergySpatialFactor Ω ky M kv σ x =
      Complex.exp (-zeroEnergyEigval ky M kv σ * ((∫ s in (0 : ℝ)..x, Ω s : ℝ) : ℂ)) := by rfl

/-- The full zero-energy spinor wavefunction
`Ψ_σ(t, x, y) = N (√(Ω(x)))⁻¹ exp(i k_y y) φ_σ(x) χ_σ`. -/
def zeroEnergyState (Ω : ℝ → ℝ) (ky M kv σ N : ℝ) (p : Fin 3 → ℝ) : Fin 2 → ℂ :=
  (N : ℂ) • separationAnsatz Ω 0 ky
    (fun x ↦ zeroEnergySpatialFactor Ω ky M kv σ x • zeroEnergySpinor ky M kv σ) p

theorem zeroEnergyState_def (Ω : ℝ → ℝ) (ky M kv σ N : ℝ) (p : Fin 3 → ℝ) :
    zeroEnergyState Ω ky M kv σ N p =
      (N : ℂ) • separationAnsatz Ω 0 ky
        (fun x ↦ zeroEnergySpatialFactor Ω ky M kv σ x • zeroEnergySpinor ky M kv σ) p := by rfl

/-- Admissible periodic spinor-mode index set `(m, b) : ℤ × Bool` for period `L`, mass `M`, and
potential coupling `k_v`, deduplicating the boundary mode `k_y² + M² = k_v²` where `χ_{+1} =
  χ_{-1}`. -/
abbrev ZeroEnergyModeIndex (L M kv : ℝ) : Type :=
  {p : ℤ × Bool //
    (2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 ≤ kv ^ 2 ∧
      ((2 * Real.pi * (p.1 : ℝ) / L) ^ 2 + M ^ 2 = kv ^ 2 → p.2 = true)}

/-! ### 5. Cauchy-Hypersurface Probability Density and Conformal Factor Families -/

/-- The induced spatial metric `g_ij = diag(-Ω(x)², -1)` on a constant-time Cauchy hypersurface
`x⁰ = const` of `ds² = Ω(x)² (dt² - dx²) - dy²`. -/
def spatialMetricMatrix (Ω : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-(Ω x ^ 2), -1]

@[simp]
theorem spatialMetricMatrix_apply (Ω : ℝ → ℝ) (x : ℝ) (i j : Fin 2) :
    spatialMetricMatrix Ω x i j = Matrix.diagonal ![-(Ω x ^ 2), -1] i j := by rfl

/-- The complex-valued probability density `Ψ† γ̄⁰ γ⁰ Ψ`. -/
def probDensityComplex (Ω : ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (p : Fin 3 → ℝ) : ℂ :=
  star (Ψ p) ⬝ᵥ (gammaBar 0 * curvedGamma Ω (p 1) 0).mulVec (Ψ p)

theorem probDensityComplex_def (Ω : ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (p : Fin 3 → ℝ) :
    probDensityComplex Ω Ψ p =
      star (Ψ p) ⬝ᵥ (gammaBar 0 * curvedGamma Ω (p 1) 0).mulVec (Ψ p) := by rfl

/-- The real probability density `ρ(p) = Re(Ψ† γ̄⁰ γ⁰ Ψ)`. -/
def probDensity (Ω : ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (p : Fin 3 → ℝ) : ℝ :=
  (probDensityComplex Ω Ψ p).re

theorem probDensity_def (Ω : ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (p : Fin 3 → ℝ) :
    probDensity Ω Ψ p = (probDensityComplex Ω Ψ p).re := by rfl

/-- The Cauchy-hypersurface inner product `⟨Ψ | Ψ⟩ = ∫₀ᴸ dy ∫_{-∞}^∞ dx √g₂ ρ(t, x, y)`. -/
def cauchyNormSq (Ω : ℝ → ℝ) (L : ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (t : ℝ) : ℝ :=
  ∫ y in Set.Icc (0 : ℝ) L, ∫ x : ℝ,
    Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) * probDensity Ω Ψ ![t, x, y]

theorem cauchyNormSq_def (Ω : ℝ → ℝ) (L : ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (t : ℝ) :
    cauchyNormSq Ω L Ψ t =
      ∫ y in Set.Icc (0 : ℝ) L, ∫ x : ℝ,
        Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) * probDensity Ω Ψ ![t, x, y] := by rfl

/-- The scaled probability density `P(x) = √g₂ L ρ(t, x, y)`. -/
def scaledProbDensity (Ω : ℝ → ℝ) (L : ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ))
    (t x y : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) * L * probDensity Ω Ψ ![t, x, y]

theorem scaledProbDensity_def (Ω : ℝ → ℝ) (L : ℝ) (Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ))
    (t x y : ℝ) :
    scaledProbDensity Ω L Ψ t x y =
      Real.sqrt (Matrix.det (spatialMetricMatrix Ω x)) * L * probDensity Ω Ψ ![t, x, y] := by rfl

/-- The positive normalization constant `N = √((k_v - M) / (2 k_v L ∫ Ω(x)⁻¹ dx))`. -/
def normalizationConst (Ω : ℝ → ℝ) (M kv L : ℝ) : ℝ :=
  Real.sqrt ((kv - M) / (2 * kv * L * ∫ x : ℝ, (Ω x)⁻¹))

theorem normalizationConst_def (Ω : ℝ → ℝ) (M kv L : ℝ) :
    normalizationConst Ω M kv L =
      Real.sqrt ((kv - M) / (2 * kv * L * ∫ x : ℝ, (Ω x)⁻¹)) := by rfl

/-- Case 1 conformal factor family `Ω(x) = ω x^(2n) + c`. -/
def polyConformalFactor (ω c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ω * x ^ (2 * n) + c

@[simp]
theorem polyConformalFactor_apply (ω c : ℝ) (n : ℕ) (x : ℝ) :
    polyConformalFactor ω c n x = ω * x ^ (2 * n) + c := by rfl

/-- Case 2 conformal factor family `Ω(x) = cosh(α x)^n`. -/
def coshConformalFactor (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.cosh (α * x) ^ n

@[simp]
theorem coshConformalFactor_apply (α : ℝ) (n : ℕ) (x : ℝ) :
    coshConformalFactor α n x = Real.cosh (α * x) ^ n := by rfl

end Papers.arxiv_2206_14005

end
