module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Pasiecznik, Simone Servadio, Richard
   Linares, "A Lambert's Problem Solution via the Koopman Operator with Orthogonal Polynomials",
   arXiv:2212.01390 (v1), https://arxiv.org/abs/2212.01390. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Galerkin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce

/-!
# Shared Definitions and Canonical Carriers (`arXiv:2212.01390`)

Core phase-space structures, coordinate transformations, dynamical predicates, and orbital energy
quantities shared across the formalization of Pasiecznik, Servadio, and Linares (*A Lambert's
Problem Solution via the Koopman Operator with Orthogonal Polynomials*, `arXiv:2212.01390v1`).
-/

@[expose] public section

namespace Papers.arxiv_2212_01390

/-! ### 1. Geocentric Spherical State and Arnas–Linares Orbital Elements -/

/-- Phase-space state `(r, φ, λ, p_r, p_φ, p_λ)` in geocentric spherical coordinates:
radial distance `r`, latitude `φ`, longitude `lam`, and conjugate momenta `pr = ṙ`,
`pφ = r² φ̇`, `plam = r² cos²(φ) λ̇`. -/
@[ext]
structure SphericalState where
  /-- Radial distance `r` from Earth's center. -/
  r : ℝ
  /-- Geocentric latitude `φ`. -/
  φ : ℝ
  /-- Geocentric longitude `λ`. -/
  lam : ℝ
  /-- Radial conjugate momentum `p_r = ṙ`. -/
  pr : ℝ
  /-- Latitudinal conjugate momentum `p_φ = r² φ̇`. -/
  pφ : ℝ
  /-- Longitudinal conjugate momentum `p_λ = r² cos²(φ) λ̇`. -/
  plam : ℝ

/-- Cartesian position vector `r ∈ ℝ³` corresponding to a spherical state `(r, φ, λ)`. -/
noncomputable def sphericalPos (q : SphericalState) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.r * Real.cos q.φ * Real.cos q.lam,
     q.r * Real.cos q.φ * Real.sin q.lam,
     q.r * Real.sin q.φ]

theorem sphericalPos_def (q : SphericalState) :
    sphericalPos q = !₂[q.r * Real.cos q.φ * Real.cos q.lam,
      q.r * Real.cos q.φ * Real.sin q.lam, q.r * Real.sin q.φ] := rfl

@[simp] theorem sphericalPos_zero (q : SphericalState) :
    sphericalPos q 0 = q.r * Real.cos q.φ * Real.cos q.lam := rfl
@[simp] theorem sphericalPos_one (q : SphericalState) :
    sphericalPos q 1 = q.r * Real.cos q.φ * Real.sin q.lam := rfl
@[simp] theorem sphericalPos_two (q : SphericalState) : sphericalPos q 2 = q.r * Real.sin q.φ := rfl

/-- Cartesian velocity vector `v ∈ ℝ³` corresponding to `(r, φ, λ, p_r, p_φ, p_λ)` via
`ṙ = p_r`, `φ̇ = p_φ / r²`, and `λ̇ = p_λ / (r² cos²(φ))`. -/
noncomputable def sphericalVel (q : SphericalState) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.pr * Real.cos q.φ * Real.cos q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.cos q.lam -
       (q.plam / (q.r * Real.cos q.φ)) * Real.sin q.lam,
     q.pr * Real.cos q.φ * Real.sin q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.sin q.lam +
       (q.plam / (q.r * Real.cos q.φ)) * Real.cos q.lam,
     q.pr * Real.sin q.φ + (q.pφ / q.r) * Real.cos q.φ]

theorem sphericalVel_def (q : SphericalState) :
    sphericalVel q =
      !₂[q.pr * Real.cos q.φ * Real.cos q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.cos q.lam -
           (q.plam / (q.r * Real.cos q.φ)) * Real.sin q.lam,
         q.pr * Real.cos q.φ * Real.sin q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.sin q.lam +
           (q.plam / (q.r * Real.cos q.φ)) * Real.cos q.lam,
         q.pr * Real.sin q.φ + (q.pφ / q.r) * Real.cos q.φ] := rfl

@[simp] theorem sphericalVel_zero (q : SphericalState) :
    sphericalVel q 0 = q.pr * Real.cos q.φ * Real.cos q.lam -
      (q.pφ / q.r) * Real.sin q.φ * Real.cos q.lam -
      (q.plam / (q.r * Real.cos q.φ)) * Real.sin q.lam := rfl
@[simp] theorem sphericalVel_one (q : SphericalState) :
    sphericalVel q 1 = q.pr * Real.cos q.φ * Real.sin q.lam -
      (q.pφ / q.r) * Real.sin q.φ * Real.sin q.lam +
      (q.plam / (q.r * Real.cos q.φ)) * Real.cos q.lam := rfl
@[simp] theorem sphericalVel_two (q : SphericalState) :
    sphericalVel q 2 = q.pr * Real.sin q.φ + (q.pφ / q.r) * Real.cos q.φ := rfl

/-- Total orbital angular momentum magnitude `p_θ = √(p_φ² + p_λ² / cos²(φ))` (Eq. (24)). -/
noncomputable def angularMomentumMag (q : SphericalState) : ℝ :=
  Real.sqrt (q.pφ ^ 2 + q.plam ^ 2 / (Real.cos q.φ) ^ 2)
theorem angularMomentumMag_def (q : SphericalState) :
    angularMomentumMag q = Real.sqrt (q.pφ ^ 2 + q.plam ^ 2 / (Real.cos q.φ) ^ 2) := rfl

/-- Spherical Hamiltonian with Earth oblateness (`J₂`) zonal harmonic perturbation (Eq. (21)):
`ℋ = ½(p_r² + p_φ²/r² + p_λ²/(r² cos²(φ))) - μ/r + ½ μ R⊕² J₂ r⁻³ (3 sin²(φ) - 1)`. -/
noncomputable def sphericalJ2Hamiltonian (μ Rₑ J₂ : ℝ) (q : SphericalState) : ℝ :=
  (1 / 2 : ℝ) * (q.pr ^ 2 + q.pφ ^ 2 / q.r ^ 2 + q.plam ^ 2 / (q.r ^ 2 * (Real.cos q.φ) ^ 2)) -
    μ / q.r + (1 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / q.r ^ 3) * (3 * (Real.sin q.φ) ^ 2 - 1)

theorem sphericalJ2Hamiltonian_def (μ Rₑ J₂ : ℝ) (q : SphericalState) :
    sphericalJ2Hamiltonian μ Rₑ J₂ q =
      (1 / 2 : ℝ) * (q.pr ^ 2 + q.pφ ^ 2 / q.r ^ 2 + q.plam ^ 2 / (q.r ^ 2 * (Real.cos q.φ) ^ 2)) -
        μ / q.r + (1 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / q.r ^ 3) * (3 * (Real.sin q.φ) ^ 2 - 1) :=
  rfl

/-- The eight orbital elements `(Λ, η, s, γ, κ, β, χ, ρ)` introduced by Arnas and Linares
for polynomial linearization of the zonal harmonics problem (Eq. (23)). -/
@[ext]
structure ArnasLinaresElements where
  /-- Radial-eccentricity coordinate `Λ = √(R⊕/μ)(p_θ/r - μ/p_θ)`. -/
  lamElem : ℝ
  /-- Radial-velocity coordinate `η = p_r √(R⊕/μ)`. -/
  eta : ℝ
  /-- Sine of latitude `s = sin(φ)`. -/
  s : ℝ
  /-- Latitudinal momentum projection `γ = (p_φ / p_θ) cos(φ)`. -/
  gamma : ℝ
  /-- Inverse angular-momentum scale `κ = √(μ R⊕) / p_θ`. -/
  kappa : ℝ
  /-- Ascending-node longitude parameter `β`. -/
  beta : ℝ
  /-- Auxiliary polynomial-closure variable `χ = (p_λ/p_θ⁴) (μ R⊕)^{3/2} / (s² + γ²)`. -/
  chi : ℝ
  /-- Polar-to-total angular momentum ratio `ρ = p_λ / p_θ`. -/
  rho : ℝ

/-- Convert `ArnasLinaresElements` to an 8-component coordinate vector `Fin 8 → ℝ`. -/
def ArnasLinaresElements.toVec (y : ArnasLinaresElements) : Fin 8 → ℝ :=
  ![y.lamElem, y.eta, y.s, y.gamma, y.kappa, y.beta, y.chi, y.rho]

/-- Construct `ArnasLinaresElements` from an 8-component coordinate vector `Fin 8 → ℝ`. -/
def ArnasLinaresElements.ofVec (v : Fin 8 → ℝ) : ArnasLinaresElements where
  lamElem := v 0; eta := v 1; s := v 2; gamma := v 3
  kappa := v 4; beta := v 5; chi := v 6; rho := v 7

@[simp] theorem ArnasLinaresElements.ofVec_toVec (y : ArnasLinaresElements) :
    ArnasLinaresElements.ofVec y.toVec = y := by ext <;> rfl
@[simp] theorem ArnasLinaresElements.toVec_ofVec (v : Fin 8 → ℝ) :
    (ArnasLinaresElements.ofVec v).toVec = v := by ext i; fin_cases i <;> rfl

/-- Transformation from spherical phase-space coordinates `(r, φ, λ, p_r, p_φ, p_λ)` to the
Arnas–Linares orbital elements `(Λ, η, s, γ, κ, β, χ, ρ)` (Eq. (23)). -/
noncomputable def toArnasLinares (μ Rₑ : ℝ) (q : SphericalState) : ArnasLinaresElements :=
  let pθ := angularMomentumMag q
  { lamElem := Real.sqrt (Rₑ / μ) * (pθ / q.r - μ / pθ)
    eta := q.pr * Real.sqrt (Rₑ / μ)
    s := Real.sin q.φ
    gamma := (q.pφ / pθ) * Real.cos q.φ
    kappa := Real.sqrt (μ * Rₑ / (q.pφ ^ 2 + q.plam ^ 2 / (Real.cos q.φ) ^ 2))
    beta := q.lam - Real.arcsin (Real.tan q.φ * Real.sqrt (q.plam ^ 2 / (pθ ^ 2 - q.plam ^ 2)))
    chi := (q.plam / pθ ^ 4) *
      ((μ * Rₑ) ^ ((3 : ℝ) / 2) / ((Real.sin q.φ) ^ 2 + (q.pφ / pθ) ^ 2 * (Real.cos q.φ) ^ 2))
    rho := q.plam / pθ }

/-- Inverse transformation from Arnas–Linares orbital elements `(Λ, η, s, γ, κ, β, χ, ρ)` back
to spherical phase-space coordinates `(r, φ, λ, p_r, p_φ, p_λ)` (Section 3, line 306). -/
noncomputable def fromArnasLinares (μ Rₑ : ℝ) (y : ArnasLinaresElements) : SphericalState :=
  let pθ := Real.sqrt (μ * Rₑ) / y.kappa
  { r := Rₑ / (y.kappa * (y.lamElem + y.kappa))
    φ := Real.arcsin y.s
    lam := y.beta + Real.arcsin ((y.s / Real.sqrt (1 - y.s ^ 2)) *
      Real.sqrt (y.rho ^ 2 / (1 - y.rho ^ 2)))
    pr := y.eta * Real.sqrt (μ / Rₑ)
    pφ := (y.gamma * pθ) / Real.sqrt (1 - y.s ^ 2)
    plam := y.rho * pθ }

/-! ### 2. Shared Dynamical, Geometric, and Orbital-Energy Definitions -/

/-- A trajectory `x : ℝ → E` is a global solution to the autonomous ODE `dx/dt = f(x)`. -/
def IsAutonomousOdeSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (f (x t)) t

@[simp] theorem isAutonomousOdeSol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : ℝ → E) :
    IsAutonomousOdeSol f x ↔ ∀ t : ℝ, HasDerivAt x (f (x t)) t := Iff.rfl

/-- A global two-body Keplerian trajectory `(r, v)` in Cartesian coordinates solving
`ṙ = v` and `v̇ = -(μ / ‖r‖³) r`. -/
def IsTwoBodyCartesianOrbit (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t : ℝ, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t) t

@[simp] theorem isTwoBodyCartesianOrbit_iff (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsTwoBodyCartesianOrbit μ r v ↔
      ∀ t : ℝ, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t) t := Iff.rfl

/-- 3D Euclidean cross product `a × b` lifted from Mathlib's canonical `crossProduct`. -/
noncomputable def crossVec (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

theorem crossVec_def (a b : EuclideanSpace ℝ (Fin 3)) :
    crossVec a b = WithLp.toLp 2 (crossProduct a.ofLp b.ofLp) := rfl
@[simp] theorem crossVec_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    crossVec a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
@[simp] theorem crossVec_one (a b : EuclideanSpace ℝ (Fin 3)) :
    crossVec a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
@[simp] theorem crossVec_two (a b : EuclideanSpace ℝ (Fin 3)) :
    crossVec a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

/-- True anomaly deviation `Δθ = arccos((r₀ · r_f) / (‖r₀‖ ‖r_f‖))` (Eq. (26)). -/
noncomputable def trueAnomalyDeviation (r₀ rf : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos (inner ℝ r₀ rf / (‖r₀‖ * ‖rf‖))
theorem trueAnomalyDeviation_def (r₀ rf : EuclideanSpace ℝ (Fin 3)) :
    trueAnomalyDeviation r₀ rf = Real.arccos (inner ℝ r₀ rf / (‖r₀‖ * ‖rf‖)) := rfl

/-- Multi-revolution transfer angle `Δθ_N = Δθ + 2π N` for `N : ℕ` complete revolutions. -/
noncomputable def multiRevTransferAngle (r₀ rf : EuclideanSpace ℝ (Fin 3)) (N : ℕ) : ℝ :=
  trueAnomalyDeviation r₀ rf + 2 * Real.pi * (N : ℝ)
theorem multiRevTransferAngle_def (r₀ rf : EuclideanSpace ℝ (Fin 3)) (N : ℕ) :
    multiRevTransferAngle r₀ rf N = trueAnomalyDeviation r₀ rf + 2 * Real.pi * (N : ℝ) := rfl

/-- Orbital semi-major axis `a = (2 / ‖r₀‖ - ‖v₀‖² / μ)⁻¹` (Eq. (28)). -/
noncomputable def semiMajorAxis (μ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / (2 / ‖r₀‖ - ‖v₀‖ ^ 2 / μ)
theorem semiMajorAxis_def (μ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) :
    semiMajorAxis μ r₀ v₀ = 1 / (2 / ‖r₀‖ - ‖v₀‖ ^ 2 / μ) := rfl

/-- Specific orbital energy `E = -μ / (2 a)` (Eq. (27)). -/
noncomputable def specificEnergy (μ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -μ / (2 * semiMajorAxis μ r₀ v₀)
theorem specificEnergy_def (μ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) :
    specificEnergy μ r₀ v₀ = -μ / (2 * semiMajorAxis μ r₀ v₀) := rfl

/-- Direct vis-viva specific mechanical energy `‖v₀‖² / 2 - μ / ‖r₀‖`. -/
noncomputable def visVivaEnergy (μ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖v₀‖ ^ 2 / 2 - μ / ‖r₀‖
theorem visVivaEnergy_def (μ : ℝ) (r₀ v₀ : EuclideanSpace ℝ (Fin 3)) :
    visVivaEnergy μ r₀ v₀ = ‖v₀‖ ^ 2 / 2 - μ / ‖r₀‖ := rfl

/-- Semi-major axis `a_min = (‖r₀‖ + ‖r_f‖ + ‖r_f - r₀‖) / 4` of the minimum-energy transfer. -/
noncomputable def minEnergySemiMajorAxis (r₀ rf : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (‖r₀‖ + ‖rf‖ + ‖rf - r₀‖) / 4
theorem minEnergySemiMajorAxis_def (r₀ rf : EuclideanSpace ℝ (Fin 3)) :
    minEnergySemiMajorAxis r₀ rf = (‖r₀‖ + ‖rf‖ + ‖rf - r₀‖) / 4 := rfl

/-- Minimum specific orbital energy `E_min = -μ / (2 a_min)`. -/
noncomputable def minSpecificEnergy (μ : ℝ) (r₀ rf : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -μ / (2 * minEnergySemiMajorAxis r₀ rf)
theorem minSpecificEnergy_def (μ : ℝ) (r₀ rf : EuclideanSpace ℝ (Fin 3)) :
    minSpecificEnergy μ r₀ rf = -μ / (2 * minEnergySemiMajorAxis r₀ rf) := rfl

/-- Keplerian orbital period `T = 2π √(a³ / μ)` of an elliptical orbit with semi-major axis `a`. -/
noncomputable def orbitalPeriod (μ a : ℝ) : ℝ := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
theorem orbitalPeriod_def (μ a : ℝ) :
    orbitalPeriod μ a = 2 * Real.pi * Real.sqrt (a ^ 3 / μ) := rfl

end Papers.arxiv_2212_01390
