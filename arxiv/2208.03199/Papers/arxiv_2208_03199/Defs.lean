module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core 1+1D Scalar Field, Moduli-Space, and Bullough–Dodd Potential Definitions

Core carriers, field functionals, collective-coordinate reductions, and Bullough–Dodd potential
and `\mathcal{PT}`-symmetry definitions for the formalization of `arXiv:2208.03199v1` under
standard Lean axioms.

## Main declarations

- **General 1+1D scalar field & collective-coordinate reduction**:
  `fieldLagrangianDensity`, `IsStaticFieldSolution`, `IsFieldEquationSolution`, `lorentzBoost`,
  `moduliPartial`, `moduliMetric`, `moduliKineticEnergy`, `reducedPotential`,
  `printedReducedPotential`, `reducedLagrangian`, `reducedEulerLagrangeResidual`, `moduliMetric1D`,
  `reducedPotential1D`, `printedReducedPotential1D`, `reducedLagrangian1D`, `reducedEnergy1D`,
  `moduliQuadratureIntegral`, `repairedReducedAccel1D`, `printedReducedAccel1D`,
  `fieldEnergyDensity`, `fieldEnergy`, `fieldMomentumDensity`, `positionExpectation`.
- **Bullough–Dodd potential & `\mathcal{PT}` symmetry**:
  `bulloughDoddPotential`, `bulloughDoddForce`, `ptTransform`, `IsPTSymmetric`.

## Source correspondence

Corresponds to `NHModuli.tex` (`arXiv:2208.03199v1`):
- Section 2.
- Section 3 opening.

## Formalization Notes

Both repaired and literally printed expressions are defined where `arXiv:2208.03199v1` contains a
sign or coefficient discrepancy (`reducedPotential` vs `printedReducedPotential`,
`repairedReducedAccel1D` vs `printedReducedAccel1D`); see `README.md#formalization-notes` and
`Papers/arxiv_2208_03199/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex MeasureTheory
open scoped Real Interval

/-! ### Section 2: 1+1D scalar field theory and collective coordinates -/

/-- Lorentzian 1+1D scalar field Lagrangian density
`\frac{1}{2}(\partial_t \varphi)^2 - \frac{1}{2}(\partial_x \varphi)^2 - V(\varphi)` under metric
`\mathrm{diag}(1, -1)`. -/
def fieldLagrangianDensity (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (φ x) t) ^ 2 - (1 / 2 : ℂ) * (deriv (fun y ↦ φ y t) x) ^ 2 - V (φ x t)

theorem fieldLagrangianDensity_def (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) :
    fieldLagrangianDensity V φ = fun x t ↦
      (1 / 2 : ℂ) * (deriv (φ x) t) ^ 2 -
        (1 / 2 : ℂ) * (deriv (fun y ↦ φ y t) x) ^ 2 - V (φ x t) := by rfl

@[simp]
theorem fieldLagrangianDensity_apply (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (x t : ℝ) :
    fieldLagrangianDensity V φ x t =
      (1 / 2 : ℂ) * (deriv (φ x) t) ^ 2 -
        (1 / 2 : ℂ) * (deriv (fun y ↦ φ y t) x) ^ 2 - V (φ x t) := by rfl

/-- Static 1D scalar field Euler–Lagrange equation `\phi''(x) - V'(\phi(x)) = 0`. -/
def IsStaticFieldSolution (V' : ℂ → ℂ) (φ : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, deriv (deriv φ) x - V' (φ x) = 0

@[simp]
theorem isStaticFieldSolution_iff (V' : ℂ → ℂ) (φ : ℝ → ℂ) :
    IsStaticFieldSolution V' φ ↔ ∀ x : ℝ, deriv (deriv φ) x - V' (φ x) = 0 := by rfl

/-- Time-dependent 1+1D scalar field equation `\partial_t^2 \varphi - \partial_x^2 \varphi +
V'(\varphi) = 0`. -/
def IsFieldEquationSolution (V' : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, deriv (deriv (φ x)) t - deriv (deriv (fun y ↦ φ y t)) x + V' (φ x t) = 0

@[simp]
theorem isFieldEquationSolution_iff (V' : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) :
    IsFieldEquationSolution V' φ ↔
      ∀ x t : ℝ, deriv (deriv (φ x)) t - deriv (deriv (fun y ↦ φ y t)) x + V' (φ x t) = 0 := by rfl

/-- Lorentz boost `\varphi(x, t) = \phi((x - v t) / \sqrt{1 - v^2})` of a static profile `\phi`. -/
def lorentzBoost (φ : ℝ → ℂ) (v x t : ℝ) : ℂ :=
  φ ((x - v * t) / √(1 - v ^ 2))

theorem lorentzBoost_def (φ : ℝ → ℂ) (v : ℝ) :
    lorentzBoost φ v = fun x t ↦ φ ((x - v * t) / √(1 - v ^ 2)) := by rfl

@[simp]
theorem lorentzBoost_apply (φ : ℝ → ℂ) (v x t : ℝ) :
    lorentzBoost φ v x t = φ ((x - v * t) / √(1 - v ^ 2)) := by rfl

/-- Partial derivative `\partial \phi(x, \mathbf{u}) / \partial u^i` with respect to the `i`-th
collective coordinate. -/
def moduliPartial (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (i : Fin n) (x : ℝ) (u : Fin n → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ φ x (Function.update u i s)) (u i)

theorem moduliPartial_def (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (i : Fin n) :
    moduliPartial n φ i = fun x u ↦ deriv (fun s : ℝ ↦ φ x (Function.update u i s)) (u i) := by rfl

@[simp]
theorem moduliPartial_apply (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (i : Fin n) (x : ℝ)
    (u : Fin n → ℝ) :
    moduliPartial n φ i x u = deriv (fun s : ℝ ↦ φ x (Function.update u i s)) (u i) := by rfl

/-- Moduli-space target metric `g_{ij}(\mathbf{u}) = \int_{-\infty}^\infty (\partial_{u^i}\phi)
(\partial_{u^j}\phi)\,dx`. -/
def moduliMetric (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ∫ x : ℝ, moduliPartial n φ i x u * moduliPartial n φ j x u

theorem moduliMetric_def (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) :
    moduliMetric n φ u =
      Matrix.of fun i j ↦ ∫ x : ℝ, moduliPartial n φ i x u * moduliPartial n φ j x u := by rfl

@[simp]
theorem moduliMetric_apply (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) (i j : Fin n) :
    moduliMetric n φ u i j = ∫ x : ℝ, moduliPartial n φ i x u * moduliPartial n φ j x u := by rfl

/-- Reduced moduli kinetic energy `T = \frac{1}{2} \sum_{i,j} g_{ij}(\mathbf{u}) \dot{u}^i
\dot{u}^j`. -/
def moduliKineticEnergy (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u uDot : Fin n → ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n, moduliMetric n φ u i j * (uDot i : ℂ) * (uDot j : ℂ)

theorem moduliKineticEnergy_def (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) :
    moduliKineticEnergy n φ = fun u uDot ↦
      (1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
        moduliMetric n φ u i j * (uDot i : ℂ) * (uDot j : ℂ) := by rfl

@[simp]
theorem moduliKineticEnergy_apply (n : ℕ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u uDot : Fin n → ℝ) :
    moduliKineticEnergy n φ u uDot =
      (1 / 2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
        moduliMetric n φ u i j * (uDot i : ℂ) * (uDot j : ℂ) := by rfl

/-- Reduced potential `V_{\mathrm{red}}(\mathbf{u}) = \int_{-\infty}^\infty [\frac{1}{2}(\phi')^2 +
V(\phi)]\,dx` compatible with `L_{\mathrm{red}} = \int \mathcal{L}\,dx = T - V_{\mathrm{red}}`. -/
def reducedPotential (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) : ℂ :=
  ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 + V (φ x u))

theorem reducedPotential_def (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ) :
    reducedPotential n V φ = fun u ↦
      ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 + V (φ x u)) := by rfl

@[simp]
theorem reducedPotential_apply (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) :
    reducedPotential n V φ u =
      ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 + V (φ x u)) := by rfl

/-- Literally printed spatial integral `\int_{-\infty}^\infty [\frac{1}{2}(\phi')^2 - V(\phi)]\,dx`
with minus sign before `V(\phi)`. -/
def printedReducedPotential (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) : ℂ :=
  ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 - V (φ x u))

theorem printedReducedPotential_def (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ) :
    printedReducedPotential n V φ = fun u ↦
      ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 - V (φ x u)) := by rfl

@[simp]
theorem printedReducedPotential_apply (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ)
    (u : Fin n → ℝ) :
    printedReducedPotential n V φ u =
      ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 - V (φ x u)) := by rfl

/-- Reduced collective-coordinate Lagrangian `L_{\mathrm{red}} = T - V_{\mathrm{red}}`. -/
def reducedLagrangian (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ) (u uDot : Fin n → ℝ) : ℂ :=
  moduliKineticEnergy n φ u uDot - reducedPotential n V φ u

theorem reducedLagrangian_def (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ) :
    reducedLagrangian n V φ = fun u uDot ↦
      moduliKineticEnergy n φ u uDot - reducedPotential n V φ u := by rfl

@[simp]
theorem reducedLagrangian_apply (n : ℕ) (V : ℂ → ℂ) (φ : ℝ → (Fin n → ℝ) → ℂ)
    (u uDot : Fin n → ℝ) :
    reducedLagrangian n V φ u uDot =
      moduliKineticEnergy n φ u uDot - reducedPotential n V φ u := by rfl

/-- `i`-th Euler–Lagrange residual `\partial_{u^i} L(\mathbf{u}, \dot{\mathbf{u}}) -
\frac{d}{dt}(\partial_{\dot{u}^i} L(\mathbf{u}, \dot{\mathbf{u}}))` for an `n`-coordinate reduced
Lagrangian `L(\mathbf{u}, \dot{\mathbf{u}})`. -/
def reducedEulerLagrangeResidual (n : ℕ) (L : (Fin n → ℝ) → (Fin n → ℝ) → ℂ)
    (u : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ L (Function.update (u t) i s) (fun j ↦ deriv (fun r ↦ u r j) t)) (u t i) -
    deriv (fun τ : ℝ ↦ deriv (fun v : ℝ ↦
      L (u τ) (Function.update (fun j ↦ deriv (fun r ↦ u r j) τ) i v))
        (deriv (fun r ↦ u r i) τ)) t

theorem reducedEulerLagrangeResidual_def (n : ℕ) (L : (Fin n → ℝ) → (Fin n → ℝ) → ℂ)
    (u : ℝ → Fin n → ℝ) (i : Fin n) :
    reducedEulerLagrangeResidual n L u i = fun t ↦
      deriv (fun s : ℝ ↦ L (Function.update (u t) i s) (fun j ↦ deriv (fun r ↦ u r j) t)) (u t i) -
        deriv (fun τ : ℝ ↦ deriv (fun v : ℝ ↦
          L (u τ) (Function.update (fun j ↦ deriv (fun r ↦ u r j) τ) i v))
            (deriv (fun r ↦ u r i) τ)) t := by rfl

@[simp]
theorem reducedEulerLagrangeResidual_apply (n : ℕ) (L : (Fin n → ℝ) → (Fin n → ℝ) → ℂ)
    (u : ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) :
    reducedEulerLagrangeResidual n L u i t =
      deriv (fun s : ℝ ↦ L (Function.update (u t) i s) (fun j ↦ deriv (fun r ↦ u r j) t)) (u t i) -
        deriv (fun τ : ℝ ↦ deriv (fun v : ℝ ↦
          L (u τ) (Function.update (fun j ↦ deriv (fun r ↦ u r j) τ) i v))
            (deriv (fun r ↦ u r i) τ)) t := by rfl

/-- One-dimensional moduli metric `g(u) = \int_{-\infty}^\infty (\partial_u \phi(x, u))^2\,dx`. -/
def moduliMetric1D (φ : ℝ → ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ x : ℝ, (deriv (φ x) u) ^ 2

theorem moduliMetric1D_def (φ : ℝ → ℝ → ℂ) :
    moduliMetric1D φ = fun u ↦ ∫ x : ℝ, (deriv (φ x) u) ^ 2 := by rfl

@[simp]
theorem moduliMetric1D_apply (φ : ℝ → ℝ → ℂ) (u : ℝ) :
    moduliMetric1D φ u = ∫ x : ℝ, (deriv (φ x) u) ^ 2 := by rfl

/-- One-dimensional reduced potential `V_{\mathrm{red}}(u) = \int_{-\infty}^\infty
[\frac{1}{2}(\partial_x \phi)^2 + V(\phi)]\,dx`. -/
def reducedPotential1D (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 + V (φ x u))

theorem reducedPotential1D_def (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) :
    reducedPotential1D V φ = fun u ↦
      ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 + V (φ x u)) := by rfl

@[simp]
theorem reducedPotential1D_apply (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (u : ℝ) :
    reducedPotential1D V φ u =
      ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 + V (φ x u)) := by rfl

/-- Literally printed 1D spatial integral `\int_{-\infty}^\infty [\frac{1}{2}(\partial_x \phi)^2 -
V(\phi)]\,dx`. -/
def printedReducedPotential1D (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 - V (φ x u))

theorem printedReducedPotential1D_def (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) :
    printedReducedPotential1D V φ = fun u ↦
      ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 - V (φ x u)) := by rfl

@[simp]
theorem printedReducedPotential1D_apply (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (u : ℝ) :
    printedReducedPotential1D V φ u =
      ∫ x : ℝ, ((1 / 2 : ℂ) * (deriv (fun y ↦ φ y u) x) ^ 2 - V (φ x u)) := by rfl

/-- One-dimensional mechanical Lagrangian `L(v, u, t) = \frac{1}{2} g(u) v^2 - V(u)` formatted for
`TauCeti.eulerLagrange1D`. -/
def reducedLagrangian1D (g V : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ (1 / 2 : ℝ) * g p.2.1 * p.1 ^ 2 - V p.2.1

theorem reducedLagrangian1D_def (g V : ℝ → ℝ) :
    reducedLagrangian1D g V = fun p ↦ (1 / 2 : ℝ) * g p.2.1 * p.1 ^ 2 - V p.2.1 := by rfl

@[simp]
theorem reducedLagrangian1D_apply (g V : ℝ → ℝ) (v u t : ℝ) :
    reducedLagrangian1D g V (v, u, t) = (1 / 2 : ℝ) * g u * v ^ 2 - V u := by rfl

/-- One-dimensional mechanical energy `E(v, u) = \frac{1}{2} g(u) v^2 + V(u)`. -/
def reducedEnergy1D (g V : ℝ → ℝ) (v u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * g u * v ^ 2 + V u

theorem reducedEnergy1D_def (g V : ℝ → ℝ) :
    reducedEnergy1D g V = fun v u ↦ (1 / 2 : ℝ) * g u * v ^ 2 + V u := by rfl

@[simp]
theorem reducedEnergy1D_apply (g V : ℝ → ℝ) (v u : ℝ) :
    reducedEnergy1D g V v u = (1 / 2 : ℝ) * g u * v ^ 2 + V u := by rfl

/-- Separation-of-variables quadrature integral `\int_{u_0}^{u_1} \sqrt{g(\tilde{u}) /
(2(E - V(\tilde{u})))}\,d\tilde{u}` for 1D collective-coordinate motion. -/
def moduliQuadratureIntegral (g V : ℝ → ℝ) (E u₀ u₁ : ℝ) : ℝ :=
  ∫ u in u₀..u₁, √(g u / (2 * (E - V u)))

theorem moduliQuadratureIntegral_def (g V : ℝ → ℝ) (E : ℝ) :
    moduliQuadratureIntegral g V E = fun u₀ u₁ ↦ ∫ u in u₀..u₁, √(g u / (2 * (E - V u))) := by rfl

@[simp]
theorem moduliQuadratureIntegral_apply (g V : ℝ → ℝ) (E u₀ u₁ : ℝ) :
    moduliQuadratureIntegral g V E u₀ u₁ = ∫ u in u₀..u₁, √(g u / (2 * (E - V u))) := by rfl

/-- Acceleration `-\frac{1}{g(u)}(\frac{1}{2} g'(u) v^2 + V'(u))` given by the true Euler–Lagrange
equation of `reducedLagrangian1D g V`. -/
def repairedReducedAccel1D (g V : ℝ → ℝ) (v u : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * deriv g u * v ^ 2 + deriv V u) / g u

theorem repairedReducedAccel1D_def (g V : ℝ → ℝ) :
    repairedReducedAccel1D g V = fun v u ↦
      -((1 / 2 : ℝ) * deriv g u * v ^ 2 + deriv V u) / g u := by rfl

@[simp]
theorem repairedReducedAccel1D_apply (g V : ℝ → ℝ) (v u : ℝ) :
    repairedReducedAccel1D g V v u =
      -((1 / 2 : ℝ) * deriv g u * v ^ 2 + deriv V u) / g u := by rfl

/-- Literally printed acceleration `\frac{1}{g(u)}(g'(u) v^2 + V'(u))` for the 1D reduced theory. -/
def printedReducedAccel1D (g V : ℝ → ℝ) (v u : ℝ) : ℝ :=
  (deriv g u * v ^ 2 + deriv V u) / g u

theorem printedReducedAccel1D_def (g V : ℝ → ℝ) :
    printedReducedAccel1D g V = fun v u ↦ (deriv g u * v ^ 2 + deriv V u) / g u := by rfl

@[simp]
theorem printedReducedAccel1D_apply (g V : ℝ → ℝ) (v u : ℝ) :
    printedReducedAccel1D g V v u = (deriv g u * v ^ 2 + deriv V u) / g u := by rfl

/-- Scalar field energy density `\varepsilon(\varphi) = \frac{1}{2}\dot{\varphi}^2 +
\frac{1}{2}(\varphi')^2 + V(\varphi)`. -/
def fieldEnergyDensity (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (φ x) t) ^ 2 + (1 / 2 : ℂ) * (deriv (fun y ↦ φ y t) x) ^ 2 + V (φ x t)

theorem fieldEnergyDensity_def (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) :
    fieldEnergyDensity V φ = fun x t ↦
      (1 / 2 : ℂ) * (deriv (φ x) t) ^ 2 +
        (1 / 2 : ℂ) * (deriv (fun y ↦ φ y t) x) ^ 2 + V (φ x t) := by rfl

@[simp]
theorem fieldEnergyDensity_apply (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (x t : ℝ) :
    fieldEnergyDensity V φ x t =
      (1 / 2 : ℂ) * (deriv (φ x) t) ^ 2 +
        (1 / 2 : ℂ) * (deriv (fun y ↦ φ y t) x) ^ 2 + V (φ x t) := by rfl

/-- Total field energy `E[\varphi](t) = \int_{-\infty}^\infty \varepsilon(\varphi)(x, t)\,dx`. -/
def fieldEnergy (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, fieldEnergyDensity V φ x t

theorem fieldEnergy_def (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) :
    fieldEnergy V φ = fun t ↦ ∫ x : ℝ, fieldEnergyDensity V φ x t := by rfl

@[simp]
theorem fieldEnergy_apply (V : ℂ → ℂ) (φ : ℝ → ℝ → ℂ) (t : ℝ) :
    fieldEnergy V φ t = ∫ x : ℝ, fieldEnergyDensity V φ x t := by rfl

/-- Scalar field momentum density `\varrho_{\mathrm{mom}}[\varphi](x, t) =
\varphi'(x, t)\dot{\varphi}(x, t)`. -/
def fieldMomentumDensity (φ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ φ y t) x * deriv (φ x) t

theorem fieldMomentumDensity_def (φ : ℝ → ℝ → ℂ) :
    fieldMomentumDensity φ = fun x t ↦ deriv (fun y ↦ φ y t) x * deriv (φ x) t := by rfl

@[simp]
theorem fieldMomentumDensity_apply (φ : ℝ → ℝ → ℂ) (x t : ℝ) :
    fieldMomentumDensity φ x t = deriv (fun y ↦ φ y t) x * deriv (φ x) t := by rfl

/-- First-moment position expectation `\langle x \rangle = (\int_{-\infty}^\infty x \varrho(x)\,dx)
/ (\int_{-\infty}^\infty \varrho(x)\,dx)` with respect to a density `\varrho`. -/
def positionExpectation (ρ : ℝ → ℂ) : ℂ :=
  (∫ x : ℝ, (x : ℂ) * ρ x) / (∫ x : ℝ, ρ x)

theorem positionExpectation_def :
    positionExpectation = fun ρ : ℝ → ℂ ↦ (∫ x : ℝ, (x : ℂ) * ρ x) / (∫ x : ℝ, ρ x) := by rfl

@[simp]
theorem positionExpectation_apply (ρ : ℝ → ℂ) :
    positionExpectation ρ = (∫ x : ℝ, (x : ℂ) * ρ x) / (∫ x : ℝ, ρ x) := by rfl

/-! ### Section 3 & 3.1: Bullough–Dodd model and Type-I one-solitons -/

/-- Bullough–Dodd scalar potential `V_{\mathrm{BD}}(\varphi) = e^\varphi + \frac{1}{2}e^{-2\varphi}
- \frac{3}{2}`. -/
def bulloughDoddPotential (z : ℂ) : ℂ :=
  Complex.exp z + (1 / 2 : ℂ) * Complex.exp (-2 * z) - (3 / 2 : ℂ)

theorem bulloughDoddPotential_def :
    bulloughDoddPotential = fun z : ℂ ↦
      Complex.exp z + (1 / 2 : ℂ) * Complex.exp (-2 * z) - (3 / 2 : ℂ) := by rfl

@[simp]
theorem bulloughDoddPotential_apply (z : ℂ) :
    bulloughDoddPotential z =
      Complex.exp z + (1 / 2 : ℂ) * Complex.exp (-2 * z) - (3 / 2 : ℂ) := by rfl

/-- Nonlinear restoring term `V_{\mathrm{BD}}'(\varphi) = e^\varphi - e^{-2\varphi}` in the
Bullough–Dodd wave equation. -/
def bulloughDoddForce (z : ℂ) : ℂ :=
  Complex.exp z - Complex.exp (-2 * z)

theorem bulloughDoddForce_def :
    bulloughDoddForce = fun z : ℂ ↦ Complex.exp z - Complex.exp (-2 * z) := by rfl

@[simp]
theorem bulloughDoddForce_apply (z : ℂ) :
    bulloughDoddForce z = Complex.exp z - Complex.exp (-2 * z) := by rfl

/-- Space-time reflection with complex conjugation `(\mathcal{PT}\varphi)(x, t) =
\overline{\varphi(-x, -t)}`. -/
def ptTransform (φ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  starRingEnd ℂ (φ (-x) (-t))

theorem ptTransform_def (φ : ℝ → ℝ → ℂ) :
    ptTransform φ = fun x t ↦ starRingEnd ℂ (φ (-x) (-t)) := by rfl

@[simp]
theorem ptTransform_apply (φ : ℝ → ℝ → ℂ) (x t : ℝ) :
    ptTransform φ x t = starRingEnd ℂ (φ (-x) (-t)) := by rfl

/-- Invariance of a spacetime field `\varphi` under `\mathcal{PT}` symmetry. -/
def IsPTSymmetric (φ : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, ptTransform φ x t = φ x t

@[simp]
theorem isPTSymmetric_iff (φ : ℝ → ℝ → ℂ) :
    IsPTSymmetric φ ↔ ∀ x t : ℝ, ptTransform φ x t = φ x t := by rfl

end Papers.arxiv_2208_03199
