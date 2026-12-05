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

public import Papers.arxiv_2212_01390.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Spherical $J_2$ Hamiltonian, Canonical Equations, and Two-Body Equivalence

Formalizes Section 3 (Eqs. (21)–(22), (24)) of Pasiecznik, Servadio, and Linares (*A Lambert's
Problem Solution via the Koopman Operator with Orthogonal Polynomials*, `arXiv:2212.01390v1`):
1. Spherical position/velocity inner-product and norm identities, cross-product angular momentum
   identity `‖r × v‖² = p_θ²`, and basic properties of `angularMomentumMag`.
2. Equivalence of `sphericalJ2Hamiltonian` with Cartesian kinetic plus Newtonian and $J_2$ zonal
   harmonic potentials, and exact reduction at `J₂ = 0` to `TauCeti.centralForceHamiltonian`.
3. Canonical spherical Hamilton's equations `IsSphericalJ2HamiltonTraj` (Eqs. (21)–(22)) and
   verification that their right-hand sides equal the partial derivatives
   `(∂ℋ/∂p_r, ∂ℋ/∂p_φ, ∂ℋ/∂p_λ, -∂ℋ/∂r, -∂ℋ/∂φ, -∂ℋ/∂λ)`.
4. Exact conservation of `sphericalJ2Hamiltonian` and the $J_2$ torque law for
   `angularMomentumMag` (showing `p_θ` is conserved when `J₂ = 0`).
5. Equivalence of unperturbed (`J₂ = 0`) spherical Hamilton trajectories with Cartesian two-body
   Keplerian orbits `IsTwoBodyCartesianOrbit`, symplectic Hamiltonian vector field characterization
   via `TauCeti.stdSymplecticForm`, and conservation of angular momentum magnitude squared and the
   Laplace–Runge–Lenz vector.
6. Bridge from `IsTwoBodyCartesianOrbit` to `IsAutonomousOdeSol` (`twoBodyCartesianVecField`) and
   non-vacuity witnesses via equatorial circular orbits (`equatorialCircularSphericalTraj`) for
   both `J₂ ≠ 0` and `J₂ = 0`.
7. Closed-form global inclined circular Keplerian orbit (`inclinedCircularSphericalTraj`,
   inclination `π/4`, `p_θ = 1`, `p_λ = √2/2`) with `0 < p_φ`, `0 < p_λ`, and `|p_λ| < p_θ` on
   `[-π/4, π/4]`.
-/

@[expose] public section

namespace Papers.arxiv_2212_01390

open InnerProductSpace

/-! ### 1. Spherical Kinematics and Orbital Angular Momentum Magnitude -/

/-- `angularMomentumMag` is always nonnegative. -/
theorem angularMomentumMag_nonneg (q : SphericalState) : 0 ≤ angularMomentumMag q :=
  Real.sqrt_nonneg _

/-- Square of `angularMomentumMag`: `p_θ² = p_φ² + p_λ² / cos²(φ)` (Eq. (24)). -/
theorem angularMomentumMag_sq (q : SphericalState) :
    (angularMomentumMag q) ^ 2 = q.pφ ^ 2 + q.plam ^ 2 / (Real.cos q.φ) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Euclidean norm squared of the spherical position vector equals `r²`. -/
theorem norm_sq_sphericalPos (q : SphericalState) : ‖sphericalPos q‖ ^ 2 = q.r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, sphericalPos_zero, sphericalPos_one, sphericalPos_two]
  have h1 : (q.r * Real.cos q.φ * Real.cos q.lam) ^ 2 +
      (q.r * Real.cos q.φ * Real.sin q.lam) ^ 2 + (q.r * Real.sin q.φ) ^ 2 =
      q.r ^ 2 * ((Real.cos q.φ) ^ 2 * ((Real.cos q.lam) ^ 2 + (Real.sin q.lam) ^ 2) +
        (Real.sin q.φ) ^ 2) := by ring
  rw [h1, Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq, mul_one]

/-- Euclidean norm of the spherical position vector equals `r` when `0 ≤ r`. -/
theorem norm_sphericalPos {q : SphericalState} (hr : 0 ≤ q.r) : ‖sphericalPos q‖ = q.r := by
  have hsq : ‖sphericalPos q‖ ^ 2 = q.r ^ 2 := norm_sq_sphericalPos q
  nlinarith [norm_nonneg (sphericalPos q)]

/-- Inner product of Cartesian position and velocity equals `r * p_r`. -/
theorem inner_sphericalPos_sphericalVel (q : SphericalState) :
    inner ℝ (sphericalPos q) (sphericalVel q) = q.r * q.pr := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, sphericalPos_zero, sphericalPos_one, sphericalPos_two,
    sphericalVel_zero, sphericalVel_one, sphericalVel_two]
  have halg : (q.r * Real.cos q.φ * Real.cos q.lam) *
      (q.pr * Real.cos q.φ * Real.cos q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.cos q.lam -
        (q.plam / (q.r * Real.cos q.φ)) * Real.sin q.lam) +
      (q.r * Real.cos q.φ * Real.sin q.lam) *
        (q.pr * Real.cos q.φ * Real.sin q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.sin q.lam +
          (q.plam / (q.r * Real.cos q.φ)) * Real.cos q.lam) +
      (q.r * Real.sin q.φ) * (q.pr * Real.sin q.φ + (q.pφ / q.r) * Real.cos q.φ) =
      q.r * q.pr * ((Real.cos q.φ) ^ 2 * ((Real.cos q.lam) ^ 2 + (Real.sin q.lam) ^ 2) +
        (Real.sin q.φ) ^ 2) -
      (q.r * (q.pφ / q.r)) * Real.cos q.φ * Real.sin q.φ *
        ((Real.cos q.lam) ^ 2 + (Real.sin q.lam) ^ 2) +
      (q.r * (q.pφ / q.r)) * Real.sin q.φ * Real.cos q.φ := by ring
  rw [halg, Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq, mul_one]
  ring

/-- Euclidean norm squared of the Cartesian velocity equals `p_r² + p_θ² / r²`. -/
theorem norm_sq_sphericalVel {q : SphericalState} (hr : q.r ≠ 0) (hc : Real.cos q.φ ≠ 0) :
    ‖sphericalVel q‖ ^ 2 = q.pr ^ 2 + (angularMomentumMag q) ^ 2 / q.r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, angularMomentumMag_sq]
  simp only [Real.norm_eq_abs, sq_abs, sphericalVel_zero, sphericalVel_one, sphericalVel_two]
  have halg : (q.pr * Real.cos q.φ * Real.cos q.lam -
      (q.pφ / q.r) * Real.sin q.φ * Real.cos q.lam -
      (q.plam / (q.r * Real.cos q.φ)) * Real.sin q.lam) ^ 2 +
      (q.pr * Real.cos q.φ * Real.sin q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.sin q.lam +
        (q.plam / (q.r * Real.cos q.φ)) * Real.cos q.lam) ^ 2 +
      (q.pr * Real.sin q.φ + (q.pφ / q.r) * Real.cos q.φ) ^ 2 =
      (q.pr * Real.cos q.φ - (q.pφ / q.r) * Real.sin q.φ) ^ 2 *
        ((Real.cos q.lam) ^ 2 + (Real.sin q.lam) ^ 2) +
      (q.plam / (q.r * Real.cos q.φ)) ^ 2 *
        ((Real.sin q.lam) ^ 2 + (Real.cos q.lam) ^ 2) +
      (q.pr * Real.sin q.φ + (q.pφ / q.r) * Real.cos q.φ) ^ 2 := by ring
  rw [halg, Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq, mul_one, mul_one]
  have halg2 : (q.pr * Real.cos q.φ - (q.pφ / q.r) * Real.sin q.φ) ^ 2 +
      (q.pr * Real.sin q.φ + (q.pφ / q.r) * Real.cos q.φ) ^ 2 =
      (q.pr ^ 2 + (q.pφ / q.r) ^ 2) * ((Real.cos q.φ) ^ 2 + (Real.sin q.φ) ^ 2) := by ring
  rw [add_right_comm, halg2, Real.cos_sq_add_sin_sq, mul_one]
  field_simp [hr, hc]
  ring

/-- Euclidean norm squared of the specific angular momentum vector `r × v` equals `p_θ²`. -/
theorem norm_sq_crossVec_sphericalPos_sphericalVel {q : SphericalState}
    (hr : q.r ≠ 0) (hc : Real.cos q.φ ≠ 0) :
    ‖crossVec (sphericalPos q) (sphericalVel q)‖ ^ 2 = (angularMomentumMag q) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, angularMomentumMag_sq]
  simp only [Real.norm_eq_abs, sq_abs, crossVec_zero, crossVec_one, crossVec_two,
    sphericalPos_zero, sphericalPos_one, sphericalPos_two,
    sphericalVel_zero, sphericalVel_one, sphericalVel_two]
  have hc0 : (q.r * Real.cos q.φ * Real.sin q.lam) *
      (q.pr * Real.sin q.φ + (q.pφ / q.r) * Real.cos q.φ) -
      (q.r * Real.sin q.φ) *
        (q.pr * Real.cos q.φ * Real.sin q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.sin q.lam +
          (q.plam / (q.r * Real.cos q.φ)) * Real.cos q.lam) =
      q.pφ * Real.sin q.lam - (q.plam / Real.cos q.φ) * Real.sin q.φ * Real.cos q.lam := by
    field_simp [hr, hc]
    linear_combination q.pφ * Real.sin q.lam * Real.cos q.φ * Real.cos_sq_add_sin_sq q.φ
  have hc1 : (q.r * Real.sin q.φ) *
      (q.pr * Real.cos q.φ * Real.cos q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.cos q.lam -
        (q.plam / (q.r * Real.cos q.φ)) * Real.sin q.lam) -
      (q.r * Real.cos q.φ * Real.cos q.lam) *
        (q.pr * Real.sin q.φ + (q.pφ / q.r) * Real.cos q.φ) =
      -q.pφ * Real.cos q.lam - (q.plam / Real.cos q.φ) * Real.sin q.φ * Real.sin q.lam := by
    field_simp [hr, hc]
    linear_combination -q.pφ * Real.cos q.lam * Real.cos q.φ * Real.cos_sq_add_sin_sq q.φ
  have hc2 : (q.r * Real.cos q.φ * Real.cos q.lam) *
      (q.pr * Real.cos q.φ * Real.sin q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.sin q.lam +
        (q.plam / (q.r * Real.cos q.φ)) * Real.cos q.lam) -
      (q.r * Real.cos q.φ * Real.sin q.lam) *
        (q.pr * Real.cos q.φ * Real.cos q.lam - (q.pφ / q.r) * Real.sin q.φ * Real.cos q.lam -
          (q.plam / (q.r * Real.cos q.φ)) * Real.sin q.lam) =
      q.plam := by
    field_simp [hr, hc]
    linear_combination q.plam * Real.cos_sq_add_sin_sq q.lam
  rw [hc0, hc1, hc2]
  have halg : (q.pφ * Real.sin q.lam -
      (q.plam / Real.cos q.φ) * Real.sin q.φ * Real.cos q.lam) ^ 2 +
      (-q.pφ * Real.cos q.lam - (q.plam / Real.cos q.φ) * Real.sin q.φ * Real.sin q.lam) ^ 2 +
      q.plam ^ 2 =
      q.pφ ^ 2 * ((Real.sin q.lam) ^ 2 + (Real.cos q.lam) ^ 2) +
      (q.plam / Real.cos q.φ) ^ 2 * (Real.sin q.φ) ^ 2 *
        ((Real.cos q.lam) ^ 2 + (Real.sin q.lam) ^ 2) + q.plam ^ 2 := by ring
  rw [halg, Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one]
  field_simp [hc]
  linear_combination q.plam ^ 2 * Real.sin_sq_add_cos_sq q.φ

/-! ### 2. Spherical $J_2$ Hamiltonian and Canonical `TauCeti` Bridge -/

/-- Identification of `sphericalJ2Hamiltonian` with the Cartesian kinetic plus Newtonian and `J₂`
potential energy `‖v‖² / 2 - μ / r + ½ μ R⊕² J₂ r⁻³ (3 sin²(φ) - 1)`. -/
theorem sphericalJ2Hamiltonian_eq_cartesian {μ Rₑ J₂ : ℝ} {q : SphericalState}
    (hr : q.r ≠ 0) (hc : Real.cos q.φ ≠ 0) :
    sphericalJ2Hamiltonian μ Rₑ J₂ q =
      ‖sphericalVel q‖ ^ 2 / 2 - μ / q.r +
        (1 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / q.r ^ 3) * (3 * (Real.sin q.φ) ^ 2 - 1) := by
  rw [sphericalJ2Hamiltonian_def, norm_sq_sphericalVel hr hc, angularMomentumMag_sq]
  field_simp [hr, hc]
  ring

/-- At `J₂ = 0`, `sphericalJ2Hamiltonian` coincides with `TauCeti.centralForceHamiltonian` for unit
mass and the Keplerian central potential `r ↦ -μ / r`. -/
theorem sphericalJ2Hamiltonian_zero_eq_centralForceHamiltonian {μ Rₑ : ℝ} {q : SphericalState}
    (hr0 : 0 ≤ q.r) (hr : q.r ≠ 0) (hc : Real.cos q.φ ≠ 0) :
    sphericalJ2Hamiltonian μ Rₑ 0 q =
      TauCeti.centralForceHamiltonian 1 (fun r ↦ -μ / r) (sphericalPos q, sphericalVel q) := by
  rw [sphericalJ2Hamiltonian_eq_cartesian hr hc, TauCeti.centralForceHamiltonian_apply,
    norm_sphericalPos hr0]
  ring

/-! ### 3. Canonical Spherical Hamilton's Equations and Partial Derivatives -/

/-- A trajectory `q : ℝ → SphericalState` satisfies the canonical spherical Hamilton's equations
for `sphericalJ2Hamiltonian μ Rₑ J₂` (Eqs. (21)–(22)) away from the coordinate singularities
`r = 0` and `cos(φ) = 0`. -/
def IsSphericalJ2HamiltonTraj (μ Rₑ J₂ : ℝ) (q : ℝ → SphericalState) : Prop :=
  ∀ t : ℝ, (q t).r ≠ 0 ∧ Real.cos (q t).φ ≠ 0 ∧
    HasDerivAt (fun s ↦ (q s).r) (q t).pr t ∧
    HasDerivAt (fun s ↦ (q s).φ) ((q t).pφ / (q t).r ^ 2) t ∧
    HasDerivAt (fun s ↦ (q s).lam) ((q t).plam / ((q t).r ^ 2 * (Real.cos (q t).φ) ^ 2)) t ∧
    HasDerivAt (fun s ↦ (q s).pr)
      ((q t).pφ ^ 2 / (q t).r ^ 3 +
        (q t).plam ^ 2 / ((q t).r ^ 3 * (Real.cos (q t).φ) ^ 2) -
        μ / (q t).r ^ 2 +
        (3 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / (q t).r ^ 4) * (3 * (Real.sin (q t).φ) ^ 2 - 1)) t ∧
    HasDerivAt (fun s ↦ (q s).pφ)
      (-((q t).plam ^ 2 * Real.sin (q t).φ / ((q t).r ^ 2 * (Real.cos (q t).φ) ^ 3)) -
        3 * μ * Rₑ ^ 2 * J₂ * Real.sin (q t).φ * Real.cos (q t).φ / (q t).r ^ 3) t ∧
    HasDerivAt (fun s ↦ (q s).plam) 0 t

private lemma hasDerivAt_var (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y) 1 x :=
  hasDerivAt_id x

private lemma hasDerivAt_const_div {f : ℝ → ℝ} {f' x : ℝ} (a : ℝ)
    (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun y ↦ a / f y) (-a * f' / f x ^ 2) x := by
  refine ((hf.inv hx).const_mul a).congr_of_eventuallyEq (.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · simp [div_eq_mul_inv]
  · ring

private lemma hasDerivAt_sq_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * f') t := by
  refine ((hasDerivAt_pow 2 (f t)).comp t hf).congr_deriv ?_
  norm_num

private lemma hasDerivAt_cube_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ f s ^ 3) (3 * f t ^ 2 * f') t := by
  refine ((hasDerivAt_pow 3 (f t)).comp t hf).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  norm_num

private lemma hasDerivAt_cos_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.cos (f s)) (-Real.sin (f t) * f') t :=
  (Real.hasDerivAt_cos (f t)).comp t hf

private lemma hasDerivAt_sin_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.sin (f s)) (Real.cos (f t) * f') t :=
  (Real.hasDerivAt_sin (f t)).comp t hf

private lemma hasDerivAt_sphericalJ2Hamiltonian_pr (μ Rₑ J₂ : ℝ) (q : SphericalState) :
    HasDerivAt (fun pr ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with pr := pr }) q.pr q.pr := by
  have h1 := (((((hasDerivAt_sq_comp (hasDerivAt_var q.pr)).add_const
    (q.pφ ^ 2 / q.r ^ 2)).add_const
    (q.plam ^ 2 / (q.r ^ 2 * (Real.cos q.φ) ^ 2))).const_mul (1 / 2 : ℝ)).sub_const
    (μ / q.r)).add_const
    ((1 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / q.r ^ 3) * (3 * (Real.sin q.φ) ^ 2 - 1))
  refine (h1.congr_of_eventuallyEq (.of_forall fun pr ↦ ?_)).congr_deriv (by ring)
  exact (sphericalJ2Hamiltonian_def μ Rₑ J₂ { q with pr := pr }).symm

private lemma hasDerivAt_sphericalJ2Hamiltonian_pφ (μ Rₑ J₂ : ℝ) (q : SphericalState) :
    HasDerivAt (fun pφ ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with pφ := pφ })
      (q.pφ / q.r ^ 2) q.pφ := by
  have h1 := ((((((hasDerivAt_sq_comp (hasDerivAt_var q.pφ)).div_const (q.r ^ 2)).const_add
    (q.pr ^ 2)).add_const (q.plam ^ 2 / (q.r ^ 2 * (Real.cos q.φ) ^ 2))).const_mul
    (1 / 2 : ℝ)).sub_const (μ / q.r)).add_const
    ((1 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / q.r ^ 3) * (3 * (Real.sin q.φ) ^ 2 - 1))
  refine (h1.congr_of_eventuallyEq (.of_forall fun pφ ↦ ?_)).congr_deriv (by ring)
  exact (sphericalJ2Hamiltonian_def μ Rₑ J₂ { q with pφ := pφ }).symm

private lemma hasDerivAt_sphericalJ2Hamiltonian_plam (μ Rₑ J₂ : ℝ) (q : SphericalState) :
    HasDerivAt (fun plam ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with plam := plam })
      (q.plam / (q.r ^ 2 * (Real.cos q.φ) ^ 2)) q.plam := by
  have h1 := (((((hasDerivAt_sq_comp (hasDerivAt_var q.plam)).div_const
    (q.r ^ 2 * (Real.cos q.φ) ^ 2)).const_add (q.pr ^ 2 + q.pφ ^ 2 / q.r ^ 2)).const_mul
    (1 / 2 : ℝ)).sub_const (μ / q.r)).add_const
    ((1 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / q.r ^ 3) * (3 * (Real.sin q.φ) ^ 2 - 1))
  refine (h1.congr_of_eventuallyEq (.of_forall fun plam ↦ ?_)).congr_deriv (by ring)
  exact (sphericalJ2Hamiltonian_def μ Rₑ J₂ { q with plam := plam }).symm

private lemma hasDerivAt_sphericalJ2Hamiltonian_r (μ Rₑ J₂ : ℝ) (q : SphericalState)
    (hr : q.r ≠ 0) (hc : Real.cos q.φ ≠ 0) :
    HasDerivAt (fun r ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with r := r })
      (-((q.pφ ^ 2 / q.r ^ 3 + q.plam ^ 2 / (q.r ^ 3 * (Real.cos q.φ) ^ 2) - μ / q.r ^ 2 +
        (3 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / q.r ^ 4) * (3 * (Real.sin q.φ) ^ 2 - 1)))) q.r := by
  have ht1 := hasDerivAt_const_div (q.pφ ^ 2) (hasDerivAt_sq_comp (hasDerivAt_var q.r))
    (pow_ne_zero 2 hr)
  have ht2 := hasDerivAt_const_div (q.plam ^ 2)
    ((hasDerivAt_sq_comp (hasDerivAt_var q.r)).mul_const ((Real.cos q.φ) ^ 2))
    (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hc))
  have ht3 := hasDerivAt_const_div μ (hasDerivAt_var q.r) hr
  have ht4 := hasDerivAt_const_div 1 (hasDerivAt_cube_comp (hasDerivAt_var q.r))
    (pow_ne_zero 3 hr)
  have htot := (((((ht1.const_add (q.pr ^ 2)).add ht2).const_mul (1 / 2 : ℝ)).sub ht3).add
    ((ht4.const_mul ((1 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂)).mul_const (3 * (Real.sin q.φ) ^ 2 - 1)))
  refine (htot.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).congr_deriv ?_
  · exact (sphericalJ2Hamiltonian_def μ Rₑ J₂ { q with r := r }).symm
  · field_simp [hr, hc]
    ring

private lemma hasDerivAt_sphericalJ2Hamiltonian_φ (μ Rₑ J₂ : ℝ) (q : SphericalState)
    (hr : q.r ≠ 0) (hc : Real.cos q.φ ≠ 0) :
    HasDerivAt (fun φ ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with φ := φ })
      (-(-(q.plam ^ 2 * Real.sin q.φ / (q.r ^ 2 * (Real.cos q.φ) ^ 3)) -
        3 * μ * Rₑ ^ 2 * J₂ * Real.sin q.φ * Real.cos q.φ / q.r ^ 3)) q.φ := by
  have hcos2 := hasDerivAt_sq_comp (hasDerivAt_cos_comp (hasDerivAt_var q.φ))
  have ht1 := hasDerivAt_const_div (q.plam ^ 2) (hcos2.const_mul (q.r ^ 2))
    (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hc))
  have hsin2 := (((hasDerivAt_sq_comp (hasDerivAt_sin_comp (hasDerivAt_var q.φ))).const_mul
    3).sub_const 1)
  have htot := (((ht1.const_add (q.pr ^ 2 + q.pφ ^ 2 / q.r ^ 2)).const_mul (1 / 2 : ℝ)).sub_const
    (μ / q.r)).add (hsin2.const_mul ((1 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / q.r ^ 3)))
  refine (htot.congr_of_eventuallyEq (.of_forall fun φ ↦ ?_)).congr_deriv ?_
  · exact (sphericalJ2Hamiltonian_def μ Rₑ J₂ { q with φ := φ }).symm
  · field_simp [hr, hc]
    ring

/-- Verification via `HasDerivAt` that the six right-hand sides of `IsSphericalJ2HamiltonTraj`
equal the canonical Hamiltonian partial derivatives
`(∂ℋ/∂p_r, ∂ℋ/∂p_φ, ∂ℋ/∂p_λ, -∂ℋ/∂r, -∂ℋ/∂φ, -∂ℋ/∂λ)`. -/
theorem hasDerivAt_sphericalJ2Hamiltonian_partial (μ Rₑ J₂ : ℝ) (q : SphericalState)
    (hr : q.r ≠ 0) (hc : Real.cos q.φ ≠ 0) :
    HasDerivAt (fun pr ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with pr := pr }) q.pr q.pr ∧
    HasDerivAt (fun pφ ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with pφ := pφ })
      (q.pφ / q.r ^ 2) q.pφ ∧
    HasDerivAt (fun plam ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with plam := plam })
      (q.plam / (q.r ^ 2 * (Real.cos q.φ) ^ 2)) q.plam ∧
    HasDerivAt (fun r ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with r := r })
      (-((q.pφ ^ 2 / q.r ^ 3 + q.plam ^ 2 / (q.r ^ 3 * (Real.cos q.φ) ^ 2) - μ / q.r ^ 2 +
        (3 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / q.r ^ 4) * (3 * (Real.sin q.φ) ^ 2 - 1)))) q.r ∧
    HasDerivAt (fun φ ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with φ := φ })
      (-(-(q.plam ^ 2 * Real.sin q.φ / (q.r ^ 2 * (Real.cos q.φ) ^ 3)) -
        3 * μ * Rₑ ^ 2 * J₂ * Real.sin q.φ * Real.cos q.φ / q.r ^ 3)) q.φ ∧
    HasDerivAt (fun lam ↦ sphericalJ2Hamiltonian μ Rₑ J₂ { q with lam := lam }) (-0) q.lam := by
  refine ⟨hasDerivAt_sphericalJ2Hamiltonian_pr μ Rₑ J₂ q,
    hasDerivAt_sphericalJ2Hamiltonian_pφ μ Rₑ J₂ q,
    hasDerivAt_sphericalJ2Hamiltonian_plam μ Rₑ J₂ q,
    hasDerivAt_sphericalJ2Hamiltonian_r μ Rₑ J₂ q hr hc,
    hasDerivAt_sphericalJ2Hamiltonian_φ μ Rₑ J₂ q hr hc, ?_⟩
  refine ((hasDerivAt_const q.lam (sphericalJ2Hamiltonian μ Rₑ J₂ q)).congr_of_eventuallyEq
    (.of_forall fun lam ↦ ?_)).congr_deriv neg_zero.symm
  rw [sphericalJ2Hamiltonian_def, sphericalJ2Hamiltonian_def]

/-- Direct recovery of the conjugate momenta `(p_r, p_φ, p_λ)` from time derivatives along any
canonical spherical Hamilton trajectory (Eq. (22)):
`p_r = ṙ`, `p_φ = r² φ̇`, and `p_λ = r² cos²(φ) λ̇`. -/
theorem conjugateMomenta_eq_of_isSphericalJ2HamiltonTraj {μ Rₑ J₂ : ℝ}
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) (t : ℝ) :
    (q t).pr = deriv (fun s ↦ (q s).r) t ∧
      (q t).pφ = (q t).r ^ 2 * deriv (fun s ↦ (q s).φ) t ∧
      (q t).plam = (q t).r ^ 2 * (Real.cos (q t).φ) ^ 2 * deriv (fun s ↦ (q s).lam) t := by
  obtain ⟨hr, hc, hdr, hdφ, hdlam, _, _, _⟩ := hq t
  rw [hdr.deriv, hdφ.deriv, hdlam.deriv]
  refine ⟨rfl, ?_, ?_⟩ <;> field_simp [hr, hc]

/-! ### 4. Conservation Laws Along Spherical Hamilton Trajectories -/

private lemma hasDerivAt_plam_sq_div_cos_sq {μ Rₑ J₂ : ℝ} {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) (t : ℝ) :
    HasDerivAt (fun s ↦ (q s).plam ^ 2 / (Real.cos (q s).φ) ^ 2)
      (2 * (q t).pφ * (q t).plam ^ 2 * Real.sin (q t).φ /
        ((q t).r ^ 2 * (Real.cos (q t).φ) ^ 3)) t := by
  obtain ⟨hr, hc, _, hdφ, _, _, _, hdplam⟩ := hq t
  have hcos2 := hasDerivAt_sq_comp (hasDerivAt_cos_comp hdφ)
  refine ((hasDerivAt_sq_comp hdplam).div hcos2 (pow_ne_zero 2 hc)).congr_deriv ?_
  field_simp [hr, hc]
  ring

private lemma hasDerivAt_sphericalJ2Hamiltonian_traj {μ Rₑ J₂ : ℝ} {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) (t : ℝ) :
    HasDerivAt (fun s ↦ sphericalJ2Hamiltonian μ Rₑ J₂ (q s)) 0 t := by
  obtain ⟨hr, hc, hdr, hdφ, _, hdpr, hdpφ, _⟩ := hq t
  have h1 := hasDerivAt_sq_comp hdpr
  have h2 := (hasDerivAt_sq_comp hdpφ).div (hasDerivAt_sq_comp hdr) (pow_ne_zero 2 hr)
  have h3 := (hasDerivAt_plam_sq_div_cos_sq hq t).div (hasDerivAt_sq_comp hdr) (pow_ne_zero 2 hr)
  have h4 := hasDerivAt_const_div μ hdr hr
  have h5a := hasDerivAt_const_div 1 (hasDerivAt_cube_comp hdr) (pow_ne_zero 3 hr)
  have h5b := (((hasDerivAt_sq_comp (hasDerivAt_sin_comp hdφ)).const_mul 3).sub_const 1)
  have htot := ((((h1.add h2).add h3).const_mul (1 / 2 : ℝ)).sub h4).add
    ((h5a.const_mul ((1 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂)).mul h5b)
  refine (htot.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · rw [sphericalJ2Hamiltonian_def]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
    ring
  · field_simp [hr, hc]
    ring

/-- **Conservation of total energy** along any canonical spherical Hamilton trajectory:
`ℋ(q(t)) = ℋ(q(0))` for all `t : ℝ`. -/
theorem sphericalJ2Hamiltonian_const_of_isSphericalJ2HamiltonTraj {μ Rₑ J₂ : ℝ}
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) (t : ℝ) :
    sphericalJ2Hamiltonian μ Rₑ J₂ (q t) = sphericalJ2Hamiltonian μ Rₑ J₂ (q 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_sphericalJ2Hamiltonian_traj hq s).differentiableAt)
    (fun s ↦ (hasDerivAt_sphericalJ2Hamiltonian_traj hq s).deriv) t 0

/-- Time derivative of `angularMomentumMag (q s)` along a canonical spherical Hamilton trajectory:
`dp_θ/dt = -3 μ R⊕² J₂ p_φ sin(φ) cos(φ) / (p_θ r³)` whenever `0 < p_θ`. -/
theorem hasDerivAt_angularMomentumMag_of_isSphericalJ2HamiltonTraj {μ Rₑ J₂ : ℝ}
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) {t : ℝ}
    (hpθ : 0 < angularMomentumMag (q t)) :
    HasDerivAt (fun s ↦ angularMomentumMag (q s))
      (-3 * μ * Rₑ ^ 2 * J₂ * (q t).pφ * Real.sin (q t).φ * Real.cos (q t).φ /
        (angularMomentumMag (q t) * (q t).r ^ 3)) t := by
  obtain ⟨hr, hc, _, _, _, _, hdpφ, _⟩ := hq t
  have hg := (hasDerivAt_sq_comp hdpφ).add (hasDerivAt_plam_sq_div_cos_sq hq t)
  have hg_pos : 0 < (q t).pφ ^ 2 + (q t).plam ^ 2 / (Real.cos (q t).φ) ^ 2 := by
    rw [← angularMomentumMag_sq]
    exact sq_pos_of_pos hpθ
  refine ((hg.sqrt hg_pos.ne').congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · exact (angularMomentumMag_def (q s)).symm
  · have hpθ_ne : angularMomentumMag (q t) ≠ 0 := hpθ.ne'
    simp only [Pi.add_apply, ← angularMomentumMag_def (q t)]
    field_simp [hr, hc, hpθ_ne]
    ring

/-- When `J₂ = 0`, `angularMomentumMag` is conserved along any spherical Hamilton trajectory
with strictly positive angular momentum. -/
theorem angularMomentumMag_const_of_isSphericalJ2HamiltonTraj_zero {μ Rₑ : ℝ}
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ 0 q)
    (hpθ : ∀ t : ℝ, 0 < angularMomentumMag (q t)) (t : ℝ) :
    angularMomentumMag (q t) = angularMomentumMag (q 0) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ angularMomentumMag (q u)) 0 s := by
    intro s
    simpa using hasDerivAt_angularMomentumMag_of_isSphericalJ2HamiltonTraj hq (hpθ s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-! ### 5. Equivalence with Two-Body Cartesian Orbits and `TauCeti` Symplectic Bridge -/

private lemma hasDerivAt_r_mul_cos_φ {μ Rₑ J₂ : ℝ} {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) (t : ℝ) :
    HasDerivAt (fun s ↦ (q s).r * Real.cos (q s).φ)
      ((q t).pr * Real.cos (q t).φ - ((q t).pφ / (q t).r) * Real.sin (q t).φ) t := by
  obtain ⟨hr, _, hdr, hdφ, _, _, _, _⟩ := hq t
  refine (hdr.mul (hasDerivAt_cos_comp hdφ)).congr_deriv ?_
  field_simp [hr]
  ring

private lemma hasDerivAt_pφ_div_r {μ Rₑ : ℝ} {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ 0 q) (t : ℝ) :
    HasDerivAt (fun s ↦ (q s).pφ / (q s).r)
      (-((q t).plam ^ 2 * Real.sin (q t).φ / ((q t).r ^ 3 * (Real.cos (q t).φ) ^ 3)) -
        (q t).pr * (q t).pφ / (q t).r ^ 2) t := by
  obtain ⟨hr, hc, hdr, _, _, _, hdpφ, _⟩ := hq t
  refine (hdpφ.div hdr hr).congr_deriv ?_
  field_simp [hr, hc]
  ring

private lemma hasDerivAt_plam_div_r_cos_φ {μ Rₑ : ℝ} {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ 0 q) (t : ℝ) :
    HasDerivAt (fun s ↦ (q s).plam / ((q s).r * Real.cos (q s).φ))
      (-((q t).plam * ((q t).pr * Real.cos (q t).φ - ((q t).pφ / (q t).r) * Real.sin (q t).φ)) /
        ((q t).r * Real.cos (q t).φ) ^ 2) t := by
  obtain ⟨hr, hc, _, _, _, _, _, hdplam⟩ := hq t
  refine (hdplam.div (hasDerivAt_r_mul_cos_φ hq t) (mul_ne_zero hr hc)).congr_deriv ?_
  ring

private lemma hasDerivAt_sphericalPos_coord {μ Rₑ J₂ : ℝ} {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ J₂ q) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s ↦ sphericalPos (q s) i) (sphericalVel (q t) i) t := by
  obtain ⟨hr, hc, hdr, hdφ, hdlam, _, _, _⟩ := hq t
  have hrcos := hasDerivAt_r_mul_cos_φ hq t
  fin_cases i
  · change HasDerivAt (fun s ↦ sphericalPos (q s) 0) (sphericalVel (q t) 0) t
    refine ((hrcos.mul (hasDerivAt_cos_comp hdlam)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (sphericalPos_zero (q s)).symm)).congr_deriv ?_
    rw [sphericalVel_zero]
    field_simp [hr, hc]
    ring
  · change HasDerivAt (fun s ↦ sphericalPos (q s) 1) (sphericalVel (q t) 1) t
    refine ((hrcos.mul (hasDerivAt_sin_comp hdlam)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (sphericalPos_one (q s)).symm)).congr_deriv ?_
    rw [sphericalVel_one]
    field_simp [hr, hc]
  · change HasDerivAt (fun s ↦ sphericalPos (q s) 2) (sphericalVel (q t) 2) t
    refine ((hdr.mul (hasDerivAt_sin_comp hdφ)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (sphericalPos_two (q s)).symm)).congr_deriv ?_
    rw [sphericalVel_two]
    field_simp [hr]

private lemma hasDerivAt_sphericalVel_coord {μ Rₑ : ℝ} {q : ℝ → SphericalState}
    (hq : IsSphericalJ2HamiltonTraj μ Rₑ 0 q) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s ↦ sphericalVel (q s) i)
      ((-(μ / (q t).r ^ 3)) * sphericalPos (q t) i) t := by
  obtain ⟨hr, hc, _, hdφ, hdlam, hdpr, _, _⟩ := hq t
  have hpφr := hasDerivAt_pφ_div_r hq t
  have hplam := hasDerivAt_plam_div_r_cos_φ hq t
  have hA := (hdpr.mul (hasDerivAt_cos_comp hdφ)).sub (hpφr.mul (hasDerivAt_sin_comp hdφ))
  fin_cases i
  · change HasDerivAt (fun s ↦ sphericalVel (q s) 0)
      ((-(μ / (q t).r ^ 3)) * sphericalPos (q t) 0) t
    refine (((hA.mul (hasDerivAt_cos_comp hdlam)).sub
      (hplam.mul (hasDerivAt_sin_comp hdlam))).congr_of_eventuallyEq
      (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [sphericalVel_zero]
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    · simp only [Pi.sub_apply, Pi.mul_apply, sphericalPos_zero]
      field_simp [hr, hc]
      linear_combination 2 * (q t).r * (q t).plam ^ 2 * Real.cos (q t).lam *
        Real.cos_sq_add_sin_sq (q t).φ
  · change HasDerivAt (fun s ↦ sphericalVel (q s) 1)
      ((-(μ / (q t).r ^ 3)) * sphericalPos (q t) 1) t
    refine (((hA.mul (hasDerivAt_sin_comp hdlam)).add
      (hplam.mul (hasDerivAt_cos_comp hdlam))).congr_of_eventuallyEq
      (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [sphericalVel_one]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    · simp only [Pi.sub_apply, Pi.mul_apply, sphericalPos_one]
      field_simp [hr, hc]
      linear_combination 2 * (q t).r * (q t).plam ^ 2 * Real.sin (q t).lam *
        Real.cos_sq_add_sin_sq (q t).φ
  · change HasDerivAt (fun s ↦ sphericalVel (q s) 2)
      ((-(μ / (q t).r ^ 3)) * sphericalPos (q t) 2) t
    refine (((hdpr.mul (hasDerivAt_sin_comp hdφ)).add
      (hpφr.mul (hasDerivAt_cos_comp hdφ))).congr_of_eventuallyEq
      (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [sphericalVel_two]
      simp only [Pi.add_apply, Pi.mul_apply]
    · rw [sphericalPos_two]
      field_simp [hr, hc]
      ring

/-- **Cartesian two-body orbit equivalence at `J₂ = 0`**: every unperturbed (`J₂ = 0`) spherical
Hamilton trajectory with `0 < r(t)` projects via `(sphericalPos, sphericalVel)` to a global
Cartesian two-body Keplerian trajectory `IsTwoBodyCartesianOrbit μ`. -/
theorem isTwoBodyCartesianOrbit_of_sphericalJ2HamiltonTraj_zero {μ Rₑ : ℝ}
    {q : ℝ → SphericalState} (hq : IsSphericalJ2HamiltonTraj μ Rₑ 0 q)
    (hr_pos : ∀ t : ℝ, 0 < (q t).r) :
    IsTwoBodyCartesianOrbit μ (fun t ↦ sphericalPos (q t)) (fun t ↦ sphericalVel (q t)) := by
  rw [isTwoBodyCartesianOrbit_iff]
  intro t
  let toEuc := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  have hpos_ne : sphericalPos (q t) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_sphericalPos (hr_pos t).le]
    exact (hr_pos t).ne'
  have hdr_pi : HasDerivAt (fun s i ↦ sphericalPos (q s) i) (fun i ↦ sphericalVel (q t) i) t :=
    hasDerivAt_pi.mpr (hasDerivAt_sphericalPos_coord hq t)
  have hdv_pi : HasDerivAt (fun s i ↦ sphericalVel (q s) i)
      (fun i ↦ (-(μ / (q t).r ^ 3)) * sphericalPos (q t) i) t :=
    hasDerivAt_pi.mpr (hasDerivAt_sphericalVel_coord hq t)
  refine ⟨hpos_ne, ?_, ?_⟩
  · refine (toEuc.hasFDerivAt.comp_hasDerivAt t hdr_pi).congr_of_eventuallyEq
      (.of_forall fun s ↦ ?_) |>.congr_deriv ?_ <;> (ext i; rfl)
  · refine (toEuc.hasFDerivAt.comp_hasDerivAt t hdv_pi).congr_of_eventuallyEq
      (.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · ext i; rfl
    · ext i; simp [toEuc, norm_sphericalPos (hr_pos t).le]

/-- Equivalence between `IsTwoBodyCartesianOrbit μ r v` and integral curves of the Hamiltonian
vector field of `TauCeti.centralForceHamiltonian 1 (fun u ↦ -μ / u)` under
`TauCeti.stdSymplecticForm`. -/
theorem isTwoBodyCartesianOrbit_iff_hamiltonianVectorField
    (μ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsTwoBodyCartesianOrbit μ r v ↔
      ∀ t : ℝ, r t ≠ 0 ∧
        HasDerivAt (fun s ↦ (r s, v s))
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
            (TauCeti.centralForceHamiltonian 1 (fun u ↦ -μ / u)) (r t, v t)) t := by
  rw [isTwoBodyCartesianOrbit_iff]
  refine forall_congr' fun t ↦ and_congr_right fun hrt ↦ ?_
  have hU := TauCeti.hasDerivAt_kepler_potential μ (norm_ne_zero_iff.2 hrt)
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField_centralForceHamiltonian (m := 1) hU hrt]
  have hvf : ((1 : ℝ)⁻¹ • v t, -(((μ / ‖r t‖ ^ 2) / ‖r t‖) • r t)) =
      (v t, -(μ / ‖r t‖ ^ 3) • r t) := by
    ext1
    · simp
    · rw [inv_one, one_smul, div_div, ← pow_succ, neg_smul]
  rw [hvf]
  exact ⟨fun ⟨hdr, hdv⟩ ↦ hdr.prodMk hdv, fun h ↦ ⟨h.fst, h.snd⟩⟩

/-- **Conservation of squared angular momentum magnitude** along any Cartesian two-body orbit,
derived from `TauCeti.sq_sub_inner_sq_eq_of_hasDerivAt`. -/
theorem sq_sub_inner_sq_const_of_isTwoBodyCartesianOrbit {μ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsTwoBodyCartesianOrbit μ r v) (t : ℝ) :
    ‖r t‖ ^ 2 * ‖v t‖ ^ 2 - ⟪r t, v t⟫_ℝ ^ 2 =
      ‖r 0‖ ^ 2 * ‖v 0‖ ^ 2 - ⟪r 0, v 0⟫_ℝ ^ 2 :=
  TauCeti.sq_sub_inner_sq_eq_of_hasDerivAt isPreconnected_univ
    (fun s _ ↦ ((isTwoBodyCartesianOrbit_iff_hamiltonianVectorField μ r v).mp h s).2)
    (Set.mem_univ 0) (Set.mem_univ t)

/-- **Conservation of the Laplace–Runge–Lenz vector** along any Cartesian two-body orbit,
proved via `TauCeti.hasFDerivAt_inner_rungeLenz`. -/
theorem rungeLenz_const_of_isTwoBodyCartesianOrbit {μ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsTwoBodyCartesianOrbit μ r v) (t : ℝ) :
    TauCeti.rungeLenz 1 μ (r t, v t) = TauCeti.rungeLenz 1 μ (r 0, v 0) := by
  refine ext_inner_right ℝ fun e ↦ ?_
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ ⟪TauCeti.rungeLenz 1 μ (r u, v u), e⟫_ℝ) 0 s := by
    intro s
    obtain ⟨hrs, hdr, hdv⟩ := (isTwoBodyCartesianOrbit_iff μ r v).mp h s
    have hrn : ‖r s‖ ≠ 0 := norm_ne_zero_iff.2 hrs
    refine ((TauCeti.hasFDerivAt_inner_rungeLenz 1 μ e hrs).comp_hasDerivAt s
      (hdr.prodMk hdv)).congr_deriv ?_
    rw [ContinuousLinearMap.coprod_apply]
    change ⟪‖v s‖ ^ 2 • e - ⟪v s, e⟫_ℝ • v s - (1 * μ / ‖r s‖) • e +
        (1 * μ * ⟪r s, e⟫_ℝ / ‖r s‖ ^ 3) • r s, v s⟫_ℝ +
      ⟪(2 * ⟪r s, e⟫_ℝ) • v s - ⟪v s, e⟫_ℝ • r s - ⟪r s, v s⟫_ℝ • e,
        -(μ / ‖r s‖ ^ 3) • r s⟫_ℝ = 0
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm e (v s), real_inner_comm (v s) (r s), real_inner_comm e (r s)]
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-! ### 6. Autonomous ODE Bridge and Equatorial Circular Orbit Witnesses -/

/-- Autonomous two-body Cartesian phase-space vector field `(r, v) ↦ (v, -(μ / ‖r‖³) r)` on
`ℝ³ × ℝ³`. -/
noncomputable def twoBodyCartesianVecField (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (x.2, -(μ / ‖x.1‖ ^ 3) • x.1)

theorem twoBodyCartesianVecField_def (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    twoBodyCartesianVecField μ x = (x.2, -(μ / ‖x.1‖ ^ 3) • x.1) := rfl

/-- Bridge from a Cartesian two-body Keplerian orbit `IsTwoBodyCartesianOrbit μ r v` to Section 2's
autonomous ODE solution predicate `IsAutonomousOdeSol (twoBodyCartesianVecField μ)`. -/
theorem isAutonomousOdeSol_of_isTwoBodyCartesianOrbit {μ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsTwoBodyCartesianOrbit μ r v) :
    IsAutonomousOdeSol (twoBodyCartesianVecField μ) (fun t ↦ (r t, v t)) := by
  intro t
  obtain ⟨_, hdr, hdv⟩ := (isTwoBodyCartesianOrbit_iff μ r v).mp h t
  exact hdr.prodMk hdv

/-- Equatorial circular spherical trajectory of constant radius `r₀`, zero latitude `φ = 0`,
and constant angular rate `ω`: `(r(t), φ(t), λ(t), p_r(t), p_φ(t), p_λ(t)) =
(r₀, 0, ω t, 0, 0, ω r₀²)`. -/
noncomputable def equatorialCircularSphericalTraj (r₀ ω : ℝ) (t : ℝ) : SphericalState :=
  { r := r₀, φ := 0, lam := ω * t, pr := 0, pφ := 0, plam := ω * r₀ ^ 2 }

theorem equatorialCircularSphericalTraj_def (r₀ ω t : ℝ) :
    equatorialCircularSphericalTraj r₀ ω t =
      { r := r₀, φ := 0, lam := ω * t, pr := 0, pφ := 0, plam := ω * r₀ ^ 2 } := rfl

@[simp] theorem equatorialCircularSphericalTraj_r (r₀ ω t : ℝ) :
    (equatorialCircularSphericalTraj r₀ ω t).r = r₀ := rfl
@[simp] theorem equatorialCircularSphericalTraj_φ (r₀ ω t : ℝ) :
    (equatorialCircularSphericalTraj r₀ ω t).φ = 0 := rfl
@[simp] theorem equatorialCircularSphericalTraj_lam (r₀ ω t : ℝ) :
    (equatorialCircularSphericalTraj r₀ ω t).lam = ω * t := rfl
@[simp] theorem equatorialCircularSphericalTraj_pr (r₀ ω t : ℝ) :
    (equatorialCircularSphericalTraj r₀ ω t).pr = 0 := rfl
@[simp] theorem equatorialCircularSphericalTraj_pφ (r₀ ω t : ℝ) :
    (equatorialCircularSphericalTraj r₀ ω t).pφ = 0 := rfl
@[simp] theorem equatorialCircularSphericalTraj_plam (r₀ ω t : ℝ) :
    (equatorialCircularSphericalTraj r₀ ω t).plam = ω * r₀ ^ 2 := rfl

/-- Exact equatorial circular solution to the `J₂`-perturbed spherical Hamilton equations
`IsSphericalJ2HamiltonTraj μ Rₑ J₂` whenever `r₀ ≠ 0` and
`ω² r₀³ = μ + (3 / 2) μ R⊕² J₂ / r₀²`. -/
theorem isSphericalJ2HamiltonTraj_equatorialCircular {μ Rₑ J₂ r₀ ω : ℝ} (hr₀ : r₀ ≠ 0)
    (hω : ω ^ 2 * r₀ ^ 3 = μ + (3 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ / r₀ ^ 2) :
    IsSphericalJ2HamiltonTraj μ Rₑ J₂ (equatorialCircularSphericalTraj r₀ ω) := by
  intro t
  refine ⟨hr₀, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hasDerivAt_const t r₀
  · simpa using hasDerivAt_const t (0 : ℝ)
  · have hd : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    refine hd.congr_deriv ?_
    simp only [equatorialCircularSphericalTraj_r, equatorialCircularSphericalTraj_φ,
      equatorialCircularSphericalTraj_plam, Real.cos_zero, one_pow, mul_one]
    field_simp [hr₀]
  · have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    refine hd0.congr_deriv ?_
    simp only [equatorialCircularSphericalTraj_r, equatorialCircularSphericalTraj_φ,
      equatorialCircularSphericalTraj_pφ, equatorialCircularSphericalTraj_plam,
      Real.cos_zero, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_add, one_pow, mul_one, mul_zero, zero_sub]
    have hbal : (ω * r₀ ^ 2) ^ 2 / r₀ ^ 3 - μ / r₀ ^ 2 +
        (3 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / r₀ ^ 4) * (-1) = 0 := by
      have hdiv : (ω * r₀ ^ 2) ^ 2 / r₀ ^ 3 - μ / r₀ ^ 2 +
          (3 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ * (1 / r₀ ^ 4) * (-1) =
          (ω ^ 2 * r₀ ^ 3 - (μ + (3 / 2 : ℝ) * μ * Rₑ ^ 2 * J₂ / r₀ ^ 2)) / r₀ ^ 2 := by
        field_simp [hr₀]
        ring
      rw [hdiv, hω, sub_self, zero_div]
    exact hbal.symm
  · have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    refine hd0.congr_deriv ?_
    simp
  · simpa using hasDerivAt_const t (ω * r₀ ^ 2)

/-- Non-vacuity witness for `IsSphericalJ2HamiltonTraj` with `J₂ ≠ 0` and strictly positive
angular momentum `angularMomentumMag` (`μ = 1, R⊕ = 1, J₂ = 1, r₀ = 1, ω = √(5/2)`). -/
theorem exists_isSphericalJ2HamiltonTraj_j2_nonzero :
    ∃ (μ Rₑ J₂ : ℝ) (q : ℝ → SphericalState),
      J₂ ≠ 0 ∧ IsSphericalJ2HamiltonTraj μ Rₑ J₂ q ∧ ∀ t : ℝ, 0 < angularMomentumMag (q t) := by
  refine ⟨1, 1, 1, equatorialCircularSphericalTraj 1 (Real.sqrt (5 / 2)), one_ne_zero, ?_, ?_⟩
  · refine isSphericalJ2HamiltonTraj_equatorialCircular one_ne_zero ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · intro t
    rw [angularMomentumMag_def]
    simp only [equatorialCircularSphericalTraj_pφ, equatorialCircularSphericalTraj_plam,
      equatorialCircularSphericalTraj_φ, Real.cos_zero, one_pow, div_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_one]
    exact Real.sqrt_pos.mpr (sq_pos_of_pos (Real.sqrt_pos.mpr (by norm_num)))

/-- Specialization of `equatorialCircularSphericalTraj` to `J₂ = 0`, producing a global Cartesian
two-body circular orbit `IsTwoBodyCartesianOrbit μ` whenever `0 < r₀` and `ω² r₀³ = μ`. -/
theorem isTwoBodyCartesianOrbit_circular {μ r₀ ω : ℝ} (hr₀ : 0 < r₀) (hω : ω ^ 2 * r₀ ^ 3 = μ) :
    IsTwoBodyCartesianOrbit μ
      (fun t ↦ sphericalPos (equatorialCircularSphericalTraj r₀ ω t))
      (fun t ↦ sphericalVel (equatorialCircularSphericalTraj r₀ ω t)) := by
  refine isTwoBodyCartesianOrbit_of_sphericalJ2HamiltonTraj_zero (Rₑ := 1) ?_ (fun _ ↦ hr₀)
  refine isSphericalJ2HamiltonTraj_equatorialCircular hr₀.ne' ?_
  simpa using hω

/-- Concrete unit-circle witness (`μ = 1, r₀ = 1, ω = 1`) inhabiting `IsTwoBodyCartesianOrbit`. -/
theorem isTwoBodyCartesianOrbit_unit_circle :
    IsTwoBodyCartesianOrbit 1
      (fun t ↦ sphericalPos (equatorialCircularSphericalTraj 1 1 t))
      (fun t ↦ sphericalVel (equatorialCircularSphericalTraj 1 1 t)) :=
  isTwoBodyCartesianOrbit_circular zero_lt_one (by norm_num)

/-! ### 7. Inclined Circular Keplerian Orbit Witness (`i = π / 4`) -/

private lemma sqrt_two_div_two_sq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sqrt_two_div_two_pos : 0 < Real.sqrt 2 / 2 := by positivity

private lemma sqrt_two_div_two_lt_one : Real.sqrt 2 / 2 < 1 := by
  have h : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

private lemma abs_sqrt_two_div_two_mul_sin_lt_one (t : ℝ) :
    |(Real.sqrt 2 / 2) * Real.sin t| < 1 := by
  rw [abs_mul, abs_of_pos sqrt_two_div_two_pos]
  calc
    Real.sqrt 2 / 2 * |Real.sin t| ≤ Real.sqrt 2 / 2 * 1 := by
      gcongr
      exact abs_le.mpr ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩
    _ < 1 := by simpa using sqrt_two_div_two_lt_one

/-- Closed-form global inclined circular Keplerian orbit (`i = π/4`, `r = 1`, `μ = 1`,
`R⊕ = 1`, `J₂ = 0`, `p_θ = 1`, `p_λ = √2/2`), corresponding in Cartesian coordinates to
`t ↦ (cos t, (√2/2) sin t, (√2/2) sin t)`. -/
noncomputable def inclinedCircularSphericalTraj (t : ℝ) : SphericalState where
  r := 1
  φ := Real.arcsin ((Real.sqrt 2 / 2) * Real.sin t)
  lam := t + Real.arctan (((Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t) /
    (Real.cos t ^ 2 + (Real.sqrt 2 / 2) * Real.sin t ^ 2))
  pr := 0
  pφ := (Real.sqrt 2 / 2) * Real.cos t / Real.cos (Real.arcsin ((Real.sqrt 2 / 2) * Real.sin t))
  plam := Real.sqrt 2 / 2

theorem inclinedCircularSphericalTraj_def (t : ℝ) :
    inclinedCircularSphericalTraj t =
      { r := 1
        φ := Real.arcsin ((Real.sqrt 2 / 2) * Real.sin t)
        lam := t + Real.arctan (((Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t) /
          (Real.cos t ^ 2 + (Real.sqrt 2 / 2) * Real.sin t ^ 2))
        pr := 0
        pφ := (Real.sqrt 2 / 2) * Real.cos t /
          Real.cos (Real.arcsin ((Real.sqrt 2 / 2) * Real.sin t))
        plam := Real.sqrt 2 / 2 } := rfl

@[simp] theorem inclinedCircularSphericalTraj_r (t : ℝ) :
    (inclinedCircularSphericalTraj t).r = 1 := rfl

@[simp] theorem inclinedCircularSphericalTraj_φ (t : ℝ) :
    (inclinedCircularSphericalTraj t).φ = Real.arcsin ((Real.sqrt 2 / 2) * Real.sin t) := rfl

@[simp] theorem inclinedCircularSphericalTraj_lam (t : ℝ) :
    (inclinedCircularSphericalTraj t).lam = t +
      Real.arctan (((Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t) /
        (Real.cos t ^ 2 + (Real.sqrt 2 / 2) * Real.sin t ^ 2)) := rfl

@[simp] theorem inclinedCircularSphericalTraj_pr (t : ℝ) :
    (inclinedCircularSphericalTraj t).pr = 0 := rfl

@[simp] theorem inclinedCircularSphericalTraj_pφ (t : ℝ) :
    (inclinedCircularSphericalTraj t).pφ =
      (Real.sqrt 2 / 2) * Real.cos t /
        Real.cos (Real.arcsin ((Real.sqrt 2 / 2) * Real.sin t)) := rfl

@[simp] theorem inclinedCircularSphericalTraj_plam (t : ℝ) :
    (inclinedCircularSphericalTraj t).plam = Real.sqrt 2 / 2 := rfl

/-- Along `inclinedCircularSphericalTraj`, `sin φ = (√2/2) sin t`. -/
theorem inclinedCircularSphericalTraj_sin_φ (t : ℝ) :
    Real.sin (inclinedCircularSphericalTraj t).φ = (Real.sqrt 2 / 2) * Real.sin t := by
  have hlt := abs_sqrt_two_div_two_mul_sin_lt_one t
  obtain ⟨h1, h2⟩ := abs_lt.mp hlt
  exact Real.sin_arcsin h1.le h2.le

/-- Along `inclinedCircularSphericalTraj`, `cos² φ = cos² t + ½ sin² t`. -/
private lemma inclinedCircularSphericalTraj_cos_φ_sq (t : ℝ) :
    (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 2 =
      Real.cos t ^ 2 + (1 / 2 : ℝ) * Real.sin t ^ 2 := by
  rw [inclinedCircularSphericalTraj_φ, Real.cos_arcsin]
  have h1 : 1 - ((Real.sqrt 2 / 2) * Real.sin t) ^ 2 =
      Real.cos t ^ 2 + (1 / 2 : ℝ) * Real.sin t ^ 2 := by
    rw [mul_pow, sqrt_two_div_two_sq]
    linear_combination -Real.cos_sq_add_sin_sq t
  rw [h1, Real.sq_sqrt]
  positivity

/-- Along `inclinedCircularSphericalTraj`, `√2/2 ≤ cos φ`. -/
theorem inclinedCircularSphericalTraj_cos_φ_ge (t : ℝ) :
    Real.sqrt 2 / 2 ≤ Real.cos (inclinedCircularSphericalTraj t).φ := by
  have hcos_nonneg : 0 ≤ Real.cos (inclinedCircularSphericalTraj t).φ := by
    rw [inclinedCircularSphericalTraj_φ, Real.cos_arcsin]
    exact Real.sqrt_nonneg _
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 2 := by
    rw [inclinedCircularSphericalTraj_cos_φ_sq, sqrt_two_div_two_sq]
    nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.cos t)]
  nlinarith [sqrt_two_div_two_pos]

/-- Along `inclinedCircularSphericalTraj`, `0 < cos φ`. -/
theorem inclinedCircularSphericalTraj_cos_φ_pos (t : ℝ) :
    0 < Real.cos (inclinedCircularSphericalTraj t).φ :=
  lt_of_lt_of_le sqrt_two_div_two_pos (inclinedCircularSphericalTraj_cos_φ_ge t)

/-- Along `inclinedCircularSphericalTraj`, the latitude stays strictly inside `(-π/2, π/2)`. -/
theorem inclinedCircularSphericalTraj_φ_mem_Ioo (t : ℝ) :
    -(Real.pi / 2) < (inclinedCircularSphericalTraj t).φ ∧
      (inclinedCircularSphericalTraj t).φ < Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp (abs_sqrt_two_div_two_mul_sin_lt_one t)
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr h1, Real.arcsin_lt_pi_div_two.mpr h2⟩

/-- Total angular momentum magnitude along `inclinedCircularSphericalTraj` is identically `1`. -/
theorem angularMomentumMag_inclinedCircular (t : ℝ) :
    angularMomentumMag (inclinedCircularSphericalTraj t) = 1 := by
  have hcpos := inclinedCircularSphericalTraj_cos_φ_pos t
  have hsq : (angularMomentumMag (inclinedCircularSphericalTraj t)) ^ 2 = 1 := by
    rw [angularMomentumMag_sq]
    simp only [inclinedCircularSphericalTraj_pφ, inclinedCircularSphericalTraj_plam,
      ← inclinedCircularSphericalTraj_φ]
    have hcos_sq := inclinedCircularSphericalTraj_cos_φ_sq t
    field_simp [hcpos.ne']
    rw [Real.sq_sqrt (by norm_num), hcos_sq]
    nlinarith [Real.cos_sq_add_sin_sq t]
  nlinarith [angularMomentumMag_nonneg (inclinedCircularSphericalTraj t)]

private lemma inclinedCircular_denom_pos (t : ℝ) :
    0 < Real.cos t ^ 2 + (Real.sqrt 2 / 2) * Real.sin t ^ 2 := by
  have h1 : Real.sqrt 2 / 2 ≤ Real.cos t ^ 2 + (Real.sqrt 2 / 2) * Real.sin t ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.cos t), sqrt_two_div_two_lt_one]
  exact lt_of_lt_of_le sqrt_two_div_two_pos h1

private lemma inclinedCircular_denom_sq_add_num_sq (t : ℝ) :
    (Real.cos t ^ 2 + (Real.sqrt 2 / 2) * Real.sin t ^ 2) ^ 2 +
      ((Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t) ^ 2 =
      (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 2 := by
  rw [inclinedCircularSphericalTraj_cos_φ_sq]
  have hk2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := sqrt_two_div_two_sq
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  linear_combination (Real.cos t ^ 2 + (1 / 2 : ℝ) * Real.sin t ^ 2) * hcs +
    (Real.sin t ^ 4 + 2 * Real.cos t ^ 2 * Real.sin t ^ 2) * hk2 -
    Real.sin t ^ 2 * Real.cos t ^ 2 * hk2

private lemma inclinedCircular_cos_lam (t : ℝ) :
    Real.cos (inclinedCircularSphericalTraj t).lam =
      Real.cos t / Real.cos (inclinedCircularSphericalTraj t).φ := by
  rw [inclinedCircularSphericalTraj_lam]
  let D : ℝ := Real.cos t ^ 2 + (Real.sqrt 2 / 2) * Real.sin t ^ 2
  let N : ℝ := (Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t
  change Real.cos (t + Real.arctan (N / D)) =
    Real.cos t / Real.cos (inclinedCircularSphericalTraj t).φ
  have hDpos : 0 < D := inclinedCircular_denom_pos t
  have hcpos := inclinedCircularSphericalTraj_cos_φ_pos t
  have hsum : 1 + (N / D) ^ 2 = (Real.cos (inclinedCircularSphericalTraj t).φ / D) ^ 2 := by
    have hDN := inclinedCircular_denom_sq_add_num_sq t
    field_simp [hDpos.ne']
    exact hDN
  have hsqrt : Real.sqrt (1 + (N / D) ^ 2) = Real.cos (inclinedCircularSphericalTraj t).φ / D := by
    rw [hsum, Real.sqrt_sq (div_nonneg hcpos.le hDpos.le)]
  rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, hsqrt]
  field_simp [hDpos.ne', hcpos.ne']
  dsimp [D, N]
  linear_combination Real.cos t * Real.cos_sq_add_sin_sq t

private lemma inclinedCircular_sin_lam (t : ℝ) :
    Real.sin (inclinedCircularSphericalTraj t).lam =
      (Real.sqrt 2 / 2) * Real.sin t / Real.cos (inclinedCircularSphericalTraj t).φ := by
  rw [inclinedCircularSphericalTraj_lam]
  let D : ℝ := Real.cos t ^ 2 + (Real.sqrt 2 / 2) * Real.sin t ^ 2
  let N : ℝ := (Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t
  change Real.sin (t + Real.arctan (N / D)) =
    (Real.sqrt 2 / 2) * Real.sin t / Real.cos (inclinedCircularSphericalTraj t).φ
  have hDpos : 0 < D := inclinedCircular_denom_pos t
  have hcpos := inclinedCircularSphericalTraj_cos_φ_pos t
  have hsum : 1 + (N / D) ^ 2 = (Real.cos (inclinedCircularSphericalTraj t).φ / D) ^ 2 := by
    have hDN := inclinedCircular_denom_sq_add_num_sq t
    field_simp [hDpos.ne']
    exact hDN
  have hsqrt : Real.sqrt (1 + (N / D) ^ 2) = Real.cos (inclinedCircularSphericalTraj t).φ / D := by
    rw [hsum, Real.sqrt_sq (div_nonneg hcpos.le hDpos.le)]
  have halg : Real.sin t * D + Real.cos t * N = (Real.sqrt 2 / 2) * Real.sin t := by
    dsimp [D, N]
    calc
      Real.sin t * (Real.cos t ^ 2 + Real.sqrt 2 / 2 * Real.sin t ^ 2) +
          Real.cos t * ((Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t)
        = (Real.sqrt 2 / 2) * Real.sin t * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = (Real.sqrt 2 / 2) * Real.sin t := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan, hsqrt]
  calc
    Real.sin t * (1 / (Real.cos (inclinedCircularSphericalTraj t).φ / D)) +
        Real.cos t * (N / D / (Real.cos (inclinedCircularSphericalTraj t).φ / D))
      = (Real.sin t * D + Real.cos t * N) / Real.cos (inclinedCircularSphericalTraj t).φ := by
        field_simp [hDpos.ne', hcpos.ne']
    _ = (Real.sqrt 2 / 2) * Real.sin t / Real.cos (inclinedCircularSphericalTraj t).φ := by
        rw [halg]

/-- Cartesian position along `inclinedCircularSphericalTraj`:
`t ↦ (cos t, (√2/2) sin t, (√2/2) sin t)`. -/
theorem sphericalPos_inclinedCircular (t : ℝ) :
    sphericalPos (inclinedCircularSphericalTraj t) =
      !₂[Real.cos t, (Real.sqrt 2 / 2) * Real.sin t, (Real.sqrt 2 / 2) * Real.sin t] := by
  have hcne := (inclinedCircularSphericalTraj_cos_φ_pos t).ne'
  ext i
  fin_cases i
  · change sphericalPos (inclinedCircularSphericalTraj t) 0 = Real.cos t
    rw [sphericalPos_zero, inclinedCircularSphericalTraj_r, inclinedCircular_cos_lam, one_mul,
      mul_div_cancel₀ _ hcne]
  · change sphericalPos (inclinedCircularSphericalTraj t) 1 = (Real.sqrt 2 / 2) * Real.sin t
    rw [sphericalPos_one, inclinedCircularSphericalTraj_r, inclinedCircular_sin_lam, one_mul,
      mul_div_cancel₀ _ hcne]
  · change sphericalPos (inclinedCircularSphericalTraj t) 2 = (Real.sqrt 2 / 2) * Real.sin t
    rw [sphericalPos_two, inclinedCircularSphericalTraj_r, inclinedCircularSphericalTraj_sin_φ,
      one_mul]

private lemma hasDerivAt_inclinedCircular_φ (t : ℝ) :
    HasDerivAt (fun s ↦ (inclinedCircularSphericalTraj s).φ)
      ((inclinedCircularSphericalTraj t).pφ / (inclinedCircularSphericalTraj t).r ^ 2) t := by
  obtain ⟨h1, h2⟩ := abs_lt.mp (abs_sqrt_two_div_two_mul_sin_lt_one t)
  have hasin := Real.hasDerivAt_arcsin h1.ne' h2.ne
  have hs : HasDerivAt (fun s ↦ (Real.sqrt 2 / 2) * Real.sin s)
      ((Real.sqrt 2 / 2) * Real.cos t) t := (Real.hasDerivAt_sin t).const_mul _
  refine (hasin.comp t hs).congr_deriv ?_
  rw [← Real.cos_arcsin]
  simp [inclinedCircularSphericalTraj_r, inclinedCircularSphericalTraj_pφ]
  ring

private lemma hasDerivAt_inclinedCircular_lam (t : ℝ) :
    HasDerivAt (fun s ↦ (inclinedCircularSphericalTraj s).lam)
      ((inclinedCircularSphericalTraj t).plam /
        ((inclinedCircularSphericalTraj t).r ^ 2 *
          (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 2)) t := by
  let N : ℝ → ℝ := fun s ↦ (Real.sqrt 2 / 2 - 1) * Real.sin s * Real.cos s
  let D : ℝ → ℝ := fun s ↦ Real.cos s ^ 2 + (Real.sqrt 2 / 2) * Real.sin s ^ 2
  have hN : HasDerivAt N ((Real.sqrt 2 / 2 - 1) * (Real.cos t ^ 2 - Real.sin t ^ 2)) t := by
    have hsc := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)
    refine (hsc.const_mul (Real.sqrt 2 / 2 - 1)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by simp [N, mul_assoc]) |>.congr_deriv ?_
    ring
  have hD : HasDerivAt D (2 * (Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t) t := by
    have h1 := hasDerivAt_sq_comp (Real.hasDerivAt_cos t)
    have h2 := (hasDerivAt_sq_comp (Real.hasDerivAt_sin t)).const_mul (Real.sqrt 2 / 2)
    refine (h1.add h2).congr_deriv ?_
    ring
  have hDne : D t ≠ 0 := (inclinedCircular_denom_pos t).ne'
  have hatan := (Real.hasDerivAt_arctan (N t / D t)).comp t (hN.div hD hDne)
  have hlam := (hasDerivAt_id t).add hatan
  refine hlam.congr_deriv ?_
  have hDN : D t ^ 2 + N t ^ 2 = (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 2 :=
    inclinedCircular_denom_sq_add_num_sq t
  have hnum : D t ^ 2 + N t ^ 2 +
      ((Real.sqrt 2 / 2 - 1) * (Real.cos t ^ 2 - Real.sin t ^ 2) * D t -
        N t * (2 * (Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t)) =
      Real.sqrt 2 / 2 := by
    dsimp [N, D]
    calc
      (Real.cos t ^ 2 + Real.sqrt 2 / 2 * Real.sin t ^ 2) ^ 2 +
          ((Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t) ^ 2 +
          ((Real.sqrt 2 / 2 - 1) * (Real.cos t ^ 2 - Real.sin t ^ 2) *
            (Real.cos t ^ 2 + Real.sqrt 2 / 2 * Real.sin t ^ 2) -
            (Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t *
              (2 * (Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t))
        = (Real.sqrt 2 / 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) ^ 2 := by ring
      _ = Real.sqrt 2 / 2 := by rw [Real.cos_sq_add_sin_sq, one_pow, mul_one]
  simp only [inclinedCircularSphericalTraj_r, inclinedCircularSphericalTraj_plam, one_pow,
    one_mul]
  have hdiv : 1 + 1 / (1 + (N t / D t) ^ 2) *
      (((Real.sqrt 2 / 2 - 1) * (Real.cos t ^ 2 - Real.sin t ^ 2) * D t -
        N t * (2 * (Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t)) / D t ^ 2) =
      (D t ^ 2 + N t ^ 2 +
        ((Real.sqrt 2 / 2 - 1) * (Real.cos t ^ 2 - Real.sin t ^ 2) * D t -
          N t * (2 * (Real.sqrt 2 / 2 - 1) * Real.sin t * Real.cos t))) / (D t ^ 2 + N t ^ 2) := by
    have hpos : 0 < D t ^ 2 + N t ^ 2 := by positivity
    field_simp [hDne, hpos.ne']
  rw [hdiv, hnum, hDN]

/-- Global verification that `inclinedCircularSphericalTraj` satisfies the unperturbed (`J₂ = 0`)
canonical spherical Hamilton's equations `IsSphericalJ2HamiltonTraj 1 1 0`. -/
theorem isSphericalJ2HamiltonTraj_inclinedCircular :
    IsSphericalJ2HamiltonTraj 1 1 0 inclinedCircularSphericalTraj := by
  intro t
  have hcpos := inclinedCircularSphericalTraj_cos_φ_pos t
  have hcne := hcpos.ne'
  have hdφ := hasDerivAt_inclinedCircular_φ t
  have hdlam := hasDerivAt_inclinedCircular_lam t
  refine ⟨one_ne_zero, hcne, ?_, hdφ, hdlam, ?_, ?_, ?_⟩
  · simpa using hasDerivAt_const t (1 : ℝ)
  · have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    refine hd0.congr_deriv ?_
    have hmag : (angularMomentumMag (inclinedCircularSphericalTraj t)) ^ 2 = 1 := by
      rw [angularMomentumMag_inclinedCircular t, one_pow]
    rw [angularMomentumMag_sq] at hmag
    simp only [inclinedCircularSphericalTraj_r, one_pow, div_one, one_mul, mul_zero, zero_mul,
      add_zero]
    linarith
  · have hnum : HasDerivAt (fun s ↦ (Real.sqrt 2 / 2) * Real.cos s)
        (-(Real.sqrt 2 / 2) * Real.sin t) t := by
      refine ((Real.hasDerivAt_cos t).const_mul (Real.sqrt 2 / 2)).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun s ↦ Real.cos (inclinedCircularSphericalTraj s).φ)
        (-Real.sin (inclinedCircularSphericalTraj t).φ *
          ((inclinedCircularSphericalTraj t).pφ / (inclinedCircularSphericalTraj t).r ^ 2)) t :=
      hasDerivAt_cos_comp hdφ
    have hdiv := hnum.div hden hcne
    refine (hdiv.congr_of_eventuallyEq (.of_forall fun s ↦ rfl)).congr_deriv ?_
    have hmag : (angularMomentumMag (inclinedCircularSphericalTraj t)) ^ 2 = 1 := by
      rw [angularMomentumMag_inclinedCircular t, one_pow]
    rw [angularMomentumMag_sq] at hmag
    have hpφ_eq :
        (inclinedCircularSphericalTraj t).pφ * Real.cos (inclinedCircularSphericalTraj t).φ =
          (Real.sqrt 2 / 2) * Real.cos t := by
      simp only [inclinedCircularSphericalTraj_pφ, ← inclinedCircularSphericalTraj_φ]
      field_simp [hcne]
    have hsin_eq :
        (Real.sqrt 2 / 2) * Real.sin t = Real.sin (inclinedCircularSphericalTraj t).φ :=
      (inclinedCircularSphericalTraj_sin_φ t).symm
    simp only [inclinedCircularSphericalTraj_r, one_pow, div_one, one_mul, mul_zero, zero_mul]
    have hsq_rel : (inclinedCircularSphericalTraj t).pφ ^ 2 - 1 =
        -((inclinedCircularSphericalTraj t).plam ^ 2 /
          (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 2) := by
      linarith
    calc
      (-(Real.sqrt 2 / 2) * Real.sin t * Real.cos (inclinedCircularSphericalTraj t).φ -
          (Real.sqrt 2 / 2) * Real.cos t *
            (-Real.sin (inclinedCircularSphericalTraj t).φ *
              (inclinedCircularSphericalTraj t).pφ)) /
          (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 2
        = (-Real.sin (inclinedCircularSphericalTraj t).φ *
            Real.cos (inclinedCircularSphericalTraj t).φ +
            ((inclinedCircularSphericalTraj t).pφ *
              Real.cos (inclinedCircularSphericalTraj t).φ) *
              Real.sin (inclinedCircularSphericalTraj t).φ *
              (inclinedCircularSphericalTraj t).pφ) /
            (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 2 := by
          rw [← hsin_eq, ← hpφ_eq]
          ring
      _ = (Real.sin (inclinedCircularSphericalTraj t).φ *
            Real.cos (inclinedCircularSphericalTraj t).φ *
            ((inclinedCircularSphericalTraj t).pφ ^ 2 - 1)) /
            (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 2 := by ring
      _ = -((inclinedCircularSphericalTraj t).plam ^ 2 *
            Real.sin (inclinedCircularSphericalTraj t).φ /
            (Real.cos (inclinedCircularSphericalTraj t).φ) ^ 3) - 0 := by
          rw [hsq_rel]
          field_simp [hcne]
          ring
  · simpa using hasDerivAt_const t (Real.sqrt 2 / 2)

/-- On the time interval `[-π/4, π/4]`, `inclinedCircularSphericalTraj` satisfies the strict
positivity and non-polar chart bounds `0 < p_φ`, `0 < p_λ`, and `|p_λ| < p_θ`. -/
theorem inclinedCircularSphericalTraj_pos_chart {t : ℝ}
    (ht : t ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    0 < (inclinedCircularSphericalTraj t).pφ ∧
      0 < (inclinedCircularSphericalTraj t).plam ∧
      |(inclinedCircularSphericalTraj t).plam| <
        angularMomentumMag (inclinedCircularSphericalTraj t) := by
  have ht_Ioo : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht_Ioo
  have hcos_φ : 0 < Real.cos (inclinedCircularSphericalTraj t).φ :=
    inclinedCircularSphericalTraj_cos_φ_pos t
  refine ⟨?_, sqrt_two_div_two_pos, ?_⟩
  · simp only [inclinedCircularSphericalTraj_pφ, ← inclinedCircularSphericalTraj_φ]
    exact div_pos (mul_pos sqrt_two_div_two_pos hcos_t) hcos_φ
  · rw [inclinedCircularSphericalTraj_plam, abs_of_pos sqrt_two_div_two_pos,
      angularMomentumMag_inclinedCircular t]
    exact sqrt_two_div_two_lt_one

end Papers.arxiv_2212_01390


