module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Conserved currents from
   nonlocal constants in relativistic scalar field theories", arXiv:2208.04442 (v1),
   https://arxiv.org/abs/2208.04442. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04442.NonlocalConstants
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Nonlinear Interacting Complex Scalar Field Theory

Four-dimensional nonlinear interacting complex scalar field theories on flat Minkowski spacetime
`EuclideanSpace ℝ (Fin 4)`: complex d'Alembertian and kinetic density, power-series potentials
`U_{(m,v)}(|φ|²)`, the repaired complex Euler-Lagrange equation and its equivalence with the
real/imaginary component Euler-Lagrange equations, the repaired conserved energy-momentum tensor,
the free complex Klein-Gordon degeneracy `K = T`, the repaired massless `|φ|⁴` currents `J^μ` and
`H^{μν}` and spacetime modulus identity `‖φ(x)‖`, exact `U(1)` phase invariance and its conserved
current, and a smooth plane-wave non-vacuity witness.

## Source correspondence

* `manuscript.tex` (`arXiv:2208.04442v1`),
  Subsection `\ref{sub:CKG}`:
  - Lagrangian `\eqref{eq:nlC}`, potential `\eqref{eq:nl2C}`, repaired EOM `\eqref{eq:EOMC1}`
  - Repaired energy-momentum tensor `\eqref{eq:tTC}` and free KG degeneracy (`ρ = -m⁻²`)
  - Repaired massless `|φ|⁴` currents `\eqref{eq:jkl}`, `\eqref{eq:homHfdfdC}`, and modulus
    identity `\eqref{eq:DISTmassc}`
  - Unitary `U(1)` invariance and conserved particle-number current `\eqref{eq:aw}`

## Formalization Notes

In Subsection `\ref{sub:CKG}` of `arXiv:2208.04442v1`:
* `\eqref{eq:EOMC1}`: `(2/(n-1)!) v_{2n} |φ|^{2n-1}` is repaired to `(1/(n-1)!) v_{2n} |φ|^{2n-2}`.
* `\eqref{eq:tTC}`: `+ ∑_{n=2}^∞` inside the bracket is repaired to `- ∑_{n=2}^∞`.
* `\eqref{eq:jkl}`: `+ δ^α_μ L_{(0,v_4)}` is repaired to `- δ^μ_α L_{(0,v_4)}`.
* `\eqref{eq:homHfdfdC}` and `\eqref{eq:DISTmassc}`: `(1/2) η^{μν} |φ|²` is repaired to
  `η^{μν} |φ|²`, yielding prefactor `1 / (2 √2)` and `+ 2 x_μ J^μ` in the modulus identity.

## Main declarations

* `complexNonlinearLagrangian`, `IsComplexNonlinearSolOn`,
  `isComplexNonlinearSolOn_iff_re_im_eulerLagrange`: complex nonlinear scalar field Lagrangian,
  repaired complex Euler-Lagrange equation, and real/imaginary component equivalence.
* `complexEnergyMomentumCurrent_conserved`: conservation of the repaired complex energy-momentum
  tensor `T^μ_{ν,(m,v)}`.
* `complexProportionalDerivTensor_eq_energyMomentum`, `complexProportionalDerivCurrent_conserved`:
  free complex Klein-Gordon degeneracy `K = T` with `ρ = -m⁻²`.
* `complexPhi4CurrentJ_conserved`, `complexPhi4CurrentH_conserved`, `norm_complexPhi4_eq_sqrt`:
  repaired massless `|φ|⁴` currents `J^μ`, `H^{μν}` and spacetime modulus identity.
* `complexU1_lagrangian_invariant`, `complexU1Current_conserved`, `complexPhi4_planeWave_witness`:
  exact `U(1)` invariance, conserved particle-number current, and smooth plane-wave witness.
-/

public section

noncomputable section

open scoped ContDiff Real Topology
open Filter Set

namespace Papers.arxiv_2208_04442

/-! ### Complex Scalar Field Calculus on Minkowski Spacetime -/

section ComplexCalculus

variable {D : ℕ}

private theorem contDiffAt_re {n : WithTop ℕ∞} {φ : EuclideanSpace ℝ (Fin D) → ℂ}
    {x : EuclideanSpace ℝ (Fin D)} (hφ : ContDiffAt ℝ n φ x) :
    ContDiffAt ℝ n (fun y ↦ (φ y).re) x :=
  Complex.reCLM.contDiff.contDiffAt.comp x hφ

private theorem contDiffAt_im {n : WithTop ℕ∞} {φ : EuclideanSpace ℝ (Fin D) → ℂ}
    {x : EuclideanSpace ℝ (Fin D)} (hφ : ContDiffAt ℝ n φ x) :
    ContDiffAt ℝ n (fun y ↦ (φ y).im) x :=
  Complex.imCLM.contDiff.contDiffAt.comp x hφ

/-- The real part of a coordinate partial derivative equals the partial derivative of the real
part. -/
theorem partialCoord_re {φ : EuclideanSpace ℝ (Fin D) → ℂ} {x : EuclideanSpace ℝ (Fin D)}
    (μ : Fin D) (hφ : DifferentiableAt ℝ φ x) :
    (partialCoord μ φ x).re = partialCoord μ (fun y ↦ (φ y).re) x := by
  have hcomp : HasFDerivAt (fun y ↦ (φ y).re) (Complex.reCLM.comp (fderiv ℝ φ x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hφ.hasFDerivAt
  rw [partialCoord_def, partialCoord_def, hcomp.fderiv]; rfl

/-- The imaginary part of a coordinate partial derivative equals the partial derivative of the
imaginary part. -/
theorem partialCoord_im {φ : EuclideanSpace ℝ (Fin D) → ℂ} {x : EuclideanSpace ℝ (Fin D)}
    (μ : Fin D) (hφ : DifferentiableAt ℝ φ x) :
    (partialCoord μ φ x).im = partialCoord μ (fun y ↦ (φ y).im) x := by
  have hcomp : HasFDerivAt (fun y ↦ (φ y).im) (Complex.imCLM.comp (fderiv ℝ φ x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hφ.hasFDerivAt
  rw [partialCoord_def, partialCoord_def, hcomp.fderiv]; rfl

/-- Coordinate partial differentiation commutes unconditionally with complex conjugation. -/
theorem partialCoord_conj (μ : Fin D) (φ : EuclideanSpace ℝ (Fin D) → ℂ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun y ↦ starRingEnd ℂ (φ y)) x = starRingEnd ℂ (partialCoord μ φ x) := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · have hcomp : HasFDerivAt (fun y ↦ starRingEnd ℂ (φ y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ φ x)) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hφ.hasFDerivAt
    rw [partialCoord_def, partialCoord_def, hcomp.fderiv]; rfl
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (φ y)) x := fun hd ↦ hφ <| by
      have heq : φ = fun y ↦ starRingEnd ℂ (starRingEnd ℂ (φ y)) := by funext y; simp
      rw [heq]; exact Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x hd
    simp [partialCoord_def, fderiv_zero_of_not_differentiableAt hnd,
      fderiv_zero_of_not_differentiableAt hφ]

/-- Coordinate partial differentiation commutes unconditionally with complex scalar
multiplication. -/
theorem partialCoord_const_mul_complex (μ : Fin D) (c : ℂ) (φ : EuclideanSpace ℝ (Fin D) → ℂ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialCoord μ (fun y ↦ c * φ y) x = c * partialCoord μ φ x := by
  by_cases hc : c = 0
  · subst hc; simp
  · let M : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ c)
    by_cases hφ : DifferentiableAt ℝ φ x
    · have hcomp : HasFDerivAt (fun y ↦ c * φ y) (M.comp (fderiv ℝ φ x)) x :=
        M.hasFDerivAt.comp x hφ.hasFDerivAt
      rw [partialCoord_def, partialCoord_def, hcomp.fderiv]; rfl
    · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ c * φ y) x := fun hd ↦ hφ <| by
        let Minv : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ c⁻¹)
        have heq : φ = fun y ↦ Minv (c * φ y) := by funext y; simp [Minv, hc]
        rw [heq]; exact Minv.differentiableAt.comp x hd
      simp [partialCoord_def, fderiv_zero_of_not_differentiableAt hnd,
        fderiv_zero_of_not_differentiableAt hφ]

private theorem diff_re {f : EuclideanSpace ℝ (Fin D) → ℂ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y ↦ (f y).re) x :=
  Complex.reCLM.differentiableAt.comp x hf

private theorem diff_im {f : EuclideanSpace ℝ (Fin D) → ℂ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun y ↦ (f y).im) x :=
  Complex.imCLM.differentiableAt.comp x hf

private theorem diff_realDot {f g : EuclideanSpace ℝ (Fin D) → ℂ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ (f y).re * (g y).re + (f y).im * (g y).im) x :=
  ((diff_re hf).fun_mul (diff_re hg)).fun_add ((diff_im hf).fun_mul (diff_im hg))

private theorem partialCoord_realDot {f g : EuclideanSpace ℝ (Fin D) → ℂ}
    {x : EuclideanSpace ℝ (Fin D)} (μ : Fin D)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ (f y).re * (g y).re + (f y).im * (g y).im) x =
      (partialCoord μ f x).re * (g x).re + (f x).re * (partialCoord μ g x).re +
        (partialCoord μ f x).im * (g x).im + (f x).im * (partialCoord μ g x).im := by
  rw [partialCoord_add μ ((diff_re hf).fun_mul (diff_re hg)) ((diff_im hf).fun_mul (diff_im hg)),
    partialCoord_mul μ (diff_re hf) (diff_re hg), partialCoord_mul μ (diff_im hf) (diff_im hg),
    ← partialCoord_re μ hf, ← partialCoord_re μ hg, ← partialCoord_im μ hf, ← partialCoord_im μ hg]
  ring

private theorem diff_realCross {f g : EuclideanSpace ℝ (Fin D) → ℂ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ (f y).re * (g y).im - (f y).im * (g y).re) x :=
  ((diff_re hf).fun_mul (diff_im hg)).fun_sub ((diff_im hf).fun_mul (diff_re hg))

private theorem partialCoord_realCross {f g : EuclideanSpace ℝ (Fin D) → ℂ}
    {x : EuclideanSpace ℝ (Fin D)} (μ : Fin D)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ (f y).re * (g y).im - (f y).im * (g y).re) x =
      (partialCoord μ f x).re * (g x).im + (f x).re * (partialCoord μ g x).im -
        (partialCoord μ f x).im * (g x).re - (f x).im * (partialCoord μ g x).re := by
  rw [partialCoord_sub μ ((diff_re hf).fun_mul (diff_im hg)) ((diff_im hf).fun_mul (diff_re hg)),
    partialCoord_mul μ (diff_re hf) (diff_im hg), partialCoord_mul μ (diff_im hf) (diff_re hg),
    ← partialCoord_re μ hf, ← partialCoord_re μ hg, ← partialCoord_im μ hf, ← partialCoord_im μ hg]
  ring

private theorem diff_normSq {φ : EuclideanSpace ℝ (Fin D) → ℂ} {x : EuclideanSpace ℝ (Fin D)}
    (hφ : DifferentiableAt ℝ φ x) : DifferentiableAt ℝ (fun y ↦ Complex.normSq (φ y)) x := by
  have heq : (fun y ↦ Complex.normSq (φ y)) = fun y ↦ (φ y).re * (φ y).re + (φ y).im * (φ y).im :=
    funext fun y ↦ Complex.normSq_apply (φ y)
  rw [heq]; exact diff_realDot hφ hφ

private theorem diff_euclideanVec {f : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hf : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y ↦ f y μ) x) :
    DifferentiableAt ℝ (fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm (f y)) x :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x
    (differentiableAt_pi.mpr hf)

/-- Coordinate partial derivative of the squared modulus `|φ(x)|²`. -/
theorem partialCoord_normSq {φ : EuclideanSpace ℝ (Fin D) → ℂ} {x : EuclideanSpace ℝ (Fin D)}
    (μ : Fin D) (hφ : DifferentiableAt ℝ φ x) :
    partialCoord μ (fun y ↦ Complex.normSq (φ y)) x =
      2 * ((φ x).re * (partialCoord μ φ x).re + (φ x).im * (partialCoord μ φ x).im) := by
  have heq : (fun y ↦ Complex.normSq (φ y)) = fun y ↦ (φ y).re * (φ y).re + (φ y).im * (φ y).im :=
    funext fun y ↦ Complex.normSq_apply (φ y)
  rw [heq, partialCoord_realDot μ hφ hφ]; ring

/-- Complex d'Alembertian operator `□ φ(x) = ∑_μ η_{μμ} ∂_μ ∂_μ φ(x)` on 4D Minkowski
spacetime. -/
def complexDalembertian (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ∑ μ : Fin 4, (minkowskiSign μ : ℂ) * partialCoord μ (partialCoord μ φ) x

theorem complexDalembertian_def (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    complexDalembertian φ x =
      ∑ μ : Fin 4, (minkowskiSign μ : ℂ) * partialCoord μ (partialCoord μ φ) x := by
  rw [complexDalembertian]

private theorem complexDalembertian_re_eq_sum (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (complexDalembertian φ x).re =
      ∑ μ : Fin 4, minkowskiSign μ * (partialCoord μ (partialCoord μ φ) x).re := by
  rw [complexDalembertian_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by simp

private theorem complexDalembertian_im_eq_sum (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (complexDalembertian φ x).im =
      ∑ μ : Fin 4, minkowskiSign μ * (partialCoord μ (partialCoord μ φ) x).im := by
  rw [complexDalembertian_def, Complex.im_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by simp

/-- The real part of the complex d'Alembertian equals the real d'Alembertian of the real part. -/
theorem complexDalembertian_re {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ : ContDiffAt ℝ 2 φ x) :
    (complexDalembertian φ x).re = dalembertian (fun y ↦ (φ y).re) x := by
  rw [complexDalembertian_re_eq_sum, dalembertian_def]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg (minkowskiSign μ * ·) ?_
  rw [partialCoord_re μ (differentiableAt_partialCoord hφ μ)]
  refine partialCoord_congr_eventuallyEq μ ?_
  filter_upwards [(hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)] with y hy
  exact partialCoord_re μ (hy.differentiableAt (by simp))

/-- The imaginary part of the complex d'Alembertian equals the real d'Alembertian of the
imaginary part. -/
theorem complexDalembertian_im {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ : ContDiffAt ℝ 2 φ x) :
    (complexDalembertian φ x).im = dalembertian (fun y ↦ (φ y).im) x := by
  rw [complexDalembertian_im_eq_sum, dalembertian_def]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg (minkowskiSign μ * ·) ?_
  rw [partialCoord_im μ (differentiableAt_partialCoord hφ μ)]
  refine partialCoord_congr_eventuallyEq μ ?_
  filter_upwards [(hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)] with y hy
  exact partialCoord_im μ (hy.differentiableAt (by simp))

/-- The complex d'Alembertian commutes unconditionally with complex conjugation. -/
theorem complexDalembertian_conj (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    complexDalembertian (fun y ↦ starRingEnd ℂ (φ y)) x =
      starRingEnd ℂ (complexDalembertian φ x) := by
  rw [complexDalembertian_def, complexDalembertian_def, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hinner : partialCoord μ (fun y ↦ starRingEnd ℂ (φ y)) =
      fun y ↦ starRingEnd ℂ (partialCoord μ φ y) := funext fun y ↦ partialCoord_conj μ φ y
  rw [hinner, partialCoord_conj, map_mul, Complex.conj_ofReal]

/-- Real-valued kinetic density `∂_μ φ ∂^μ φ* = ∑_μ η_{μμ} ((∂_μ φ).re² + (∂_μ φ).im²)`. -/
def complexKineticTerm (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ μ : Fin 4, minkowskiSign μ * ((partialCoord μ φ x).re ^ 2 + (partialCoord μ φ x).im ^ 2)

theorem complexKineticTerm_def (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    complexKineticTerm φ x =
      ∑ μ : Fin 4,
        minkowskiSign μ * ((partialCoord μ φ x).re ^ 2 + (partialCoord μ φ x).im ^ 2) := by
  rw [complexKineticTerm]

/-- Identification of the real kinetic density with the complex Hermitian sum
`∑_μ η_{μμ} (∂_μ φ) (∂_μ φ)*`. -/
theorem complexKineticTerm_eq_complex_sum (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (complexKineticTerm φ x : ℂ) =
      ∑ μ : Fin 4,
        (minkowskiSign μ : ℂ) * partialCoord μ φ x * starRingEnd ℂ (partialCoord μ φ x) := by
  rw [complexKineticTerm_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_apply]; push_cast; ring

end ComplexCalculus

/-! ### Nonlinear Interacting Complex Scalar Field Theory -/

section ComplexNonlinearTheory

/-- Radial power-series potential `r ↦ m² r + ∑_{n ≥ 2} (1/n!) v_{2n} rⁿ`. -/
def complexPotentialSeries (m : ℝ) (v : ℕ → ℝ) (r : ℝ) : ℝ :=
  m ^ 2 * r + ∑' n : ℕ, if 2 ≤ n then (1 / (n.factorial : ℝ)) * v n * r ^ n else 0

theorem complexPotentialSeries_def (m : ℝ) (v : ℕ → ℝ) (r : ℝ) :
    complexPotentialSeries m v r =
      m ^ 2 * r + ∑' n : ℕ, if 2 ≤ n then (1 / (n.factorial : ℝ)) * v n * r ^ n else 0 := by
  rw [complexPotentialSeries]

/-- Termwise derivative series `r ↦ m² + ∑_{n ≥ 2} (1/(n-1)!) v_{2n} r^{n-1}`. -/
def complexPotentialDerivSeries (m : ℝ) (v : ℕ → ℝ) (r : ℝ) : ℝ :=
  m ^ 2 + ∑' n : ℕ, if 2 ≤ n then (1 / ((n - 1).factorial : ℝ)) * v n * r ^ (n - 1) else 0

theorem complexPotentialDerivSeries_def (m : ℝ) (v : ℕ → ℝ) (r : ℝ) :
    complexPotentialDerivSeries m v r =
      m ^ 2 +
        ∑' n : ℕ, if 2 ≤ n then (1 / ((n - 1).factorial : ℝ)) * v n * r ^ (n - 1) else 0 := by
  rw [complexPotentialDerivSeries]

/-- Nonlinear interacting complex scalar potential `U_{(m,v)}(z)`. -/
def complexNonlinearPotential (m : ℝ) (v : ℕ → ℝ) (z : ℂ) : ℝ :=
  complexPotentialSeries m v (Complex.normSq z)

theorem complexNonlinearPotential_def (m : ℝ) (v : ℕ → ℝ) (z : ℂ) :
    complexNonlinearPotential m v z = complexPotentialSeries m v (Complex.normSq z) := by
  rw [complexNonlinearPotential]

/-- Nonlinear interacting complex scalar Lagrangian density
`L_{(m,v)}(φ, ∂φ) = ∂_μ φ ∂^μ φ* - U_{(m,v)}(|φ|²)`. -/
def complexNonlinearLagrangian (m : ℝ) (v : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  complexKineticTerm φ x - complexNonlinearPotential m v (φ x)

theorem complexNonlinearLagrangian_def (m : ℝ) (v : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    complexNonlinearLagrangian m v φ x =
      complexKineticTerm φ x - complexNonlinearPotential m v (φ x) := by
  rw [complexNonlinearLagrangian]

/-- Coupling sequence selecting the pure `|φ|⁴` interaction (`n = 2`, coupling `v₄`). -/
def complexPhi4Coupling (v₄ : ℝ) : ℕ → ℝ := Function.update (0 : ℕ → ℝ) 2 v₄

theorem complexPhi4Coupling_def (v₄ : ℝ) :
    complexPhi4Coupling v₄ = Function.update (0 : ℕ → ℝ) 2 v₄ := by
  rw [complexPhi4Coupling]

@[simp]
theorem complexPhi4Coupling_apply (v₄ : ℝ) (n : ℕ) :
    complexPhi4Coupling v₄ n = if n = 2 then v₄ else 0 := by
  rw [complexPhi4Coupling_def, Function.update_apply]; simp

theorem complexPotentialSeries_zero (m r : ℝ) : complexPotentialSeries m 0 r = m ^ 2 * r := by
  simp [complexPotentialSeries_def]

theorem complexPotentialDerivSeries_zero (m r : ℝ) :
    complexPotentialDerivSeries m 0 r = m ^ 2 := by
  simp [complexPotentialDerivSeries_def]

theorem complexNonlinearPotential_zero (m : ℝ) (z : ℂ) :
    complexNonlinearPotential m 0 z = m ^ 2 * Complex.normSq z := by
  rw [complexNonlinearPotential_def, complexPotentialSeries_zero]

theorem complexPotentialSeries_phi4 (v₄ r : ℝ) :
    complexPotentialSeries 0 (complexPhi4Coupling v₄) r = (1 / 2 : ℝ) * v₄ * r ^ 2 := by
  rw [complexPotentialSeries_def, tsum_eq_single (2 : ℕ)]
  · norm_num [Nat.factorial]
  · intro n hn; simp [hn]

theorem complexPotentialDerivSeries_phi4 (v₄ r : ℝ) :
    complexPotentialDerivSeries 0 (complexPhi4Coupling v₄) r = v₄ * r := by
  rw [complexPotentialDerivSeries_def, tsum_eq_single (2 : ℕ)]
  · norm_num [Nat.factorial]
  · intro n hn; simp [hn]

theorem complexNonlinearPotential_phi4 (v₄ : ℝ) (z : ℂ) :
    complexNonlinearPotential 0 (complexPhi4Coupling v₄) z =
      (1 / 2 : ℝ) * v₄ * (Complex.normSq z) ^ 2 := by
  rw [complexNonlinearPotential_def, complexPotentialSeries_phi4]

/-- Termwise differentiability of `complexPotentialSeries` for any finitely supported coupling
sequence. -/
theorem hasDerivAt_complexPotentialSeries_of_finSupport (m : ℝ) {v : ℕ → ℝ}
    (hv : ∃ N : ℕ, ∀ n, N ≤ n → v n = 0) (r : ℝ) :
    HasDerivAt (complexPotentialSeries m v) (complexPotentialDerivSeries m v r) r := by
  rcases hv with ⟨N, hN⟩
  have hfun : complexPotentialSeries m v = fun s ↦ m ^ 2 * s +
      ∑ n ∈ Finset.range N, if 2 ≤ n then (1 / (n.factorial : ℝ)) * v n * s ^ n else 0 := by
    funext s; rw [complexPotentialSeries_def]; congr 1
    rw [tsum_eq_sum (s := Finset.range N)]
    intro n hn; simp [hN n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hn))]
  have hval : complexPotentialDerivSeries m v r = m ^ 2 +
      ∑ n ∈ Finset.range N,
        if 2 ≤ n then (1 / ((n - 1).factorial : ℝ)) * v n * r ^ (n - 1) else 0 := by
    rw [complexPotentialDerivSeries_def]; congr 1
    rw [tsum_eq_sum (s := Finset.range N)]
    intro n hn; simp [hN n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hn))]
  rw [hfun, hval]
  refine (by simpa using (hasDerivAt_id r).const_mul (m ^ 2) :
    HasDerivAt (fun s : ℝ ↦ m ^ 2 * s) (m ^ 2) r).fun_add (HasDerivAt.fun_sum fun n _ ↦ ?_)
  by_cases h2 : 2 ≤ n
  · simp only [h2, ↓reduceIte]
    have hterm := (hasDerivAt_pow n r).const_mul ((1 / (n.factorial : ℝ)) * v n)
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      simp [Nat.factorial_succ]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hfac0 : ((n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 1)
    have hcoeff : (1 / (n.factorial : ℝ)) * v n * ((n : ℝ) * r ^ (n - 1)) =
        (1 / ((n - 1).factorial : ℝ)) * v n * r ^ (n - 1) := by rw [hfac]; field_simp
    rwa [hcoeff] at hterm
  · simp only [h2, ↓reduceIte]; exact hasDerivAt_const r (0 : ℝ)

/-- Differentiability of the free complex Klein-Gordon potential (`v = 0`). -/
theorem hasDerivAt_complexPotentialSeries_zero (m r : ℝ) :
    HasDerivAt (complexPotentialSeries m 0) (complexPotentialDerivSeries m 0 r) r :=
  hasDerivAt_complexPotentialSeries_of_finSupport m ⟨0, fun _ _ ↦ rfl⟩ r

/-- Differentiability of the massless complex `|φ|⁴` potential. -/
theorem hasDerivAt_complexPotentialSeries_phi4 (v₄ r : ℝ) :
    HasDerivAt (complexPotentialSeries 0 (complexPhi4Coupling v₄))
      (complexPotentialDerivSeries 0 (complexPhi4Coupling v₄) r) r :=
  hasDerivAt_complexPotentialSeries_of_finSupport 0
    ⟨3, fun n hn ↦ by simp [show n ≠ 2 by omega]⟩ r

/-- Repaired complex nonlinear Euler-Lagrange equation on `Ω`:
`□ φ + (m² + ∑_{n ≥ 2} (1/(n-1)!) v_{2n} |φ|^{2n-2}) φ = 0`. -/
def IsComplexNonlinearSolOn (m : ℝ) (v : ℕ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 4))) (φ : EuclideanSpace ℝ (Fin 4) → ℂ) : Prop :=
  ∀ x ∈ Ω, complexDalembertian φ x +
    (complexPotentialDerivSeries m v (Complex.normSq (φ x)) : ℂ) * φ x = 0

theorem isComplexNonlinearSolOn_def (m : ℝ) (v : ℕ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 4))) (φ : EuclideanSpace ℝ (Fin 4) → ℂ) :
    IsComplexNonlinearSolOn m v Ω φ =
      ∀ x ∈ Ω, complexDalembertian φ x +
        (complexPotentialDerivSeries m v (Complex.normSq (φ x)) : ℂ) * φ x = 0 := by
  rw [IsComplexNonlinearSolOn]

@[simp]
theorem isComplexNonlinearSolOn_iff (m : ℝ) (v : ℕ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 4))) (φ : EuclideanSpace ℝ (Fin 4) → ℂ) :
    IsComplexNonlinearSolOn m v Ω φ ↔
      ∀ x ∈ Ω, complexDalembertian φ x +
        (complexPotentialDerivSeries m v (Complex.normSq (φ x)) : ℂ) * φ x = 0 := by
  rw [isComplexNonlinearSolOn_def]

/-- Equivalence between the complex field equation for `φ` and its complex-conjugate equation for
`φ*`. -/
theorem isComplexNonlinearSolOn_iff_conj (m : ℝ) (v : ℕ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 4))) (φ : EuclideanSpace ℝ (Fin 4) → ℂ) :
    IsComplexNonlinearSolOn m v Ω (fun y ↦ starRingEnd ℂ (φ y)) ↔
      IsComplexNonlinearSolOn m v Ω φ := by
  simp only [isComplexNonlinearSolOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [complexDalembertian_conj, Complex.normSq_conj]
  have hconj : starRingEnd ℂ (complexDalembertian φ x) +
      (complexPotentialDerivSeries m v (Complex.normSq (φ x)) : ℂ) * starRingEnd ℂ (φ x) =
      starRingEnd ℂ (complexDalembertian φ x +
        (complexPotentialDerivSeries m v (Complex.normSq (φ x)) : ℂ) * φ x) := by
    rw [map_add, map_mul, Complex.conj_ofReal]
  rw [hconj]; exact map_eq_zero (starRingEnd ℂ)

/-- Real-component first-order Lagrangian for varying one real component (`re ∘ φ` or `im ∘ φ`)
of `L_{(m,v)}` while holding the complementary real component `other` fixed. -/
def complexComponentLagrangian (m : ℝ) (v : ℕ → ℝ)
    (other : EuclideanSpace ℝ (Fin 4) → ℝ) : Lagrangian 4 := fun z ↦
  minkowskiInner z.2.2 z.2.2 + minkowskiInner (spacetimeGrad other z.1) (spacetimeGrad other z.1) -
    complexPotentialSeries m v (z.2.1 ^ 2 + (other z.1) ^ 2)

theorem complexComponentLagrangian_def (m : ℝ) (v : ℕ → ℝ)
    (other : EuclideanSpace ℝ (Fin 4) → ℝ) :
    complexComponentLagrangian m v other = fun z ↦
      minkowskiInner z.2.2 z.2.2 +
        minkowskiInner (spacetimeGrad other z.1) (spacetimeGrad other z.1) -
        complexPotentialSeries m v (z.2.1 ^ 2 + (other z.1) ^ 2) := by
  funext z; rw [complexComponentLagrangian]

@[simp]
theorem complexComponentLagrangian_apply (m : ℝ) (v : ℕ → ℝ)
    (other : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    complexComponentLagrangian m v other (x, u, p) =
      minkowskiInner p p + minkowskiInner (spacetimeGrad other x) (spacetimeGrad other x) -
        complexPotentialSeries m v (u ^ 2 + (other x) ^ 2) := by
  rw [complexComponentLagrangian_def]

/-- Evaluating `complexComponentLagrangian` on the real and imaginary parts of `φ` recovers
`complexNonlinearLagrangian`. -/
theorem lagrangianEval_complexComponentLagrangian_re (m : ℝ) (v : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : DifferentiableAt ℝ φ x) :
    lagrangianEval (complexComponentLagrangian m v (fun y ↦ (φ y).im))
      (fun y ↦ (φ y).re) x = complexNonlinearLagrangian m v φ x := by
  rw [lagrangianEval_def, complexComponentLagrangian_apply, complexNonlinearLagrangian_def,
    complexKineticTerm_def, complexNonlinearPotential_def, minkowskiInner_def, minkowskiInner_def,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [spacetimeGrad_apply, ← partialCoord_re μ hφ, ← partialCoord_im μ hφ]; ring
  · congr 1; rw [Complex.normSq_apply]; ring

private theorem eulerLagrangeOp_complexComponentLagrangian (m : ℝ) (v : ℕ → ℝ)
    {u w : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hu : ContDiffAt ℝ 2 u x)
    (hV : HasDerivAt (complexPotentialSeries m v)
      (complexPotentialDerivSeries m v (u x ^ 2 + w x ^ 2)) (u x ^ 2 + w x ^ 2)) :
    eulerLagrangeOp (complexComponentLagrangian m v w) u x =
      -2 * (dalembertian u x + complexPotentialDerivSeries m v (u x ^ 2 + w x ^ 2) * u x) := by
  have hfield : lagrangianFieldDeriv (complexComponentLagrangian m v w)
      x (u x) (spacetimeGrad u x) =
      -2 * complexPotentialDerivSeries m v (u x ^ 2 + w x ^ 2) * u x := by
    have hsq : HasDerivAt (fun a : ℝ ↦ a ^ 2 + w x ^ 2) (2 * u x) (u x) := by
      simpa using (hasDerivAt_pow 2 (u x)).fun_add (hasDerivAt_const (u x) (w x ^ 2))
    have hcomp : HasDerivAt (fun a : ℝ ↦ complexPotentialSeries m v (a ^ 2 + w x ^ 2))
        (complexPotentialDerivSeries m v (u x ^ 2 + w x ^ 2) * (2 * u x)) (u x) := by
      simpa [Function.comp_def] using hV.comp (u x) hsq
    have htot : HasDerivAt
        (fun a : ℝ ↦ complexComponentLagrangian m v w (x, a, spacetimeGrad u x))
        (0 - complexPotentialDerivSeries m v (u x ^ 2 + w x ^ 2) * (2 * u x)) (u x) := by
      have heq : (fun a ↦ complexComponentLagrangian m v w (x, a, spacetimeGrad u x)) =
          fun a ↦ (minkowskiInner (spacetimeGrad u x) (spacetimeGrad u x) +
            minkowskiInner (spacetimeGrad w x) (spacetimeGrad w x)) -
            complexPotentialSeries m v (a ^ 2 + w x ^ 2) :=
        funext fun a ↦ complexComponentLagrangian_apply m v w x a (spacetimeGrad u x)
      rw [heq]; exact (hasDerivAt_const (u x) _).fun_sub hcomp
    rw [lagrangianFieldDeriv_def, htot.deriv]; ring
  have hgrad : ∀ (μ : Fin 4) (y : EuclideanSpace ℝ (Fin 4)),
      lagrangianGradDeriv (complexComponentLagrangian m v w) μ y (u y) (spacetimeGrad u y) =
        2 * minkowskiSign μ * partialCoord μ u y := fun μ y ↦ by
    have heq : (fun q ↦ complexComponentLagrangian m v w (y, u y, q)) =
        fun q ↦ minkowskiInner q q + (minkowskiInner (spacetimeGrad w y) (spacetimeGrad w y) -
          complexPotentialSeries m v (u y ^ 2 + w y ^ 2)) :=
      funext fun q ↦ by rw [complexComponentLagrangian_apply]; ring
    rw [lagrangianGradDeriv_def, heq, ← partialCoord_def,
      partialCoord_add μ (contDiff_minkowskiInner_self (n := 1).differentiable (by simp) _)
        (differentiableAt_const _),
      partialCoord_minkowskiInner_self, partialCoord_const, add_zero, spacetimeGrad_apply]
  have hmom : momentumDensity (complexComponentLagrangian m v w) u =
      fun y ↦ (2 : ℝ) • raiseIndex (spacetimeGrad u y) := by
    funext y; ext μ
    simp [momentumDensity_apply, hgrad, PiLp.smul_apply, smul_eq_mul, raiseIndex_apply,
      spacetimeGrad_apply, mul_assoc]
  have hdiff : DifferentiableAt ℝ (fun y ↦ raiseIndex (spacetimeGrad u y)) x :=
    differentiable_raiseIndex.differentiableAt.comp x (differentiableAt_spacetimeGrad hu)
  have hdiv : TauCeti.PDE.divVec (momentumDensity (complexComponentLagrangian m v w) u) x =
      2 * dalembertian u x := by
    rw [hmom, divVec_eq_sum_partialCoord (hdiff.fun_const_smul (2 : ℝ)),
      dalembertian_eq_divVec_raiseIndex_spacetimeGrad hu, divVec_eq_sum_partialCoord hdiff,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hc : DifferentiableAt ℝ (fun y ↦ raiseIndex (spacetimeGrad u y) μ) x :=
      (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt.comp x hdiff
    have heq : (fun y ↦ ((2 : ℝ) • raiseIndex (spacetimeGrad u y)) μ) =
        fun y ↦ 2 * raiseIndex (spacetimeGrad u y) μ :=
      funext fun y ↦ by simp [PiLp.smul_apply, smul_eq_mul]
    rw [heq, partialCoord_const_mul μ 2 _ hc]
  rw [eulerLagrangeOp_def, hfield, hdiv]; ring

/-- Equivalence between the repaired complex nonlinear Euler-Lagrange equation and the paired
real Euler-Lagrange equations for the real and imaginary components of `φ`. -/
theorem isComplexNonlinearSolOn_iff_re_im_eulerLagrange (m : ℝ) (v : ℕ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hV : ∀ x ∈ Ω, HasDerivAt (complexPotentialSeries m v)
      (complexPotentialDerivSeries m v (Complex.normSq (φ x))) (Complex.normSq (φ x))) :
    IsComplexNonlinearSolOn m v Ω φ ↔
      IsEulerLagrangeSolOn (complexComponentLagrangian m v (fun y ↦ (φ y).im)) Ω
        (fun y ↦ (φ y).re) ∧
      IsEulerLagrangeSolOn (complexComponentLagrangian m v (fun y ↦ (φ y).re)) Ω
        (fun y ↦ (φ y).im) := by
  simp only [isComplexNonlinearSolOn_iff, isEulerLagrangeSolOn_iff, ← forall_and]
  refine forall₂_congr fun x hx ↦ ?_
  have hnorm : (φ x).re ^ 2 + (φ x).im ^ 2 = Complex.normSq (φ x) := by
    rw [Complex.normSq_apply]; ring
  have hnorm' : (φ x).im ^ 2 + (φ x).re ^ 2 = Complex.normSq (φ x) := by
    rw [Complex.normSq_apply]; ring
  have hre_el := eulerLagrangeOp_complexComponentLagrangian m v (w := fun y ↦ (φ y).im)
    (contDiffAt_re (hφ x hx)) (by rw [hnorm]; exact hV x hx)
  have him_el := eulerLagrangeOp_complexComponentLagrangian m v (w := fun y ↦ (φ y).re)
    (contDiffAt_im (hφ x hx)) (by rw [hnorm']; exact hV x hx)
  rw [hre_el, him_el, hnorm, hnorm', ← complexDalembertian_re (hφ x hx),
    ← complexDalembertian_im (hφ x hx), Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Complex.zero_re, Complex.zero_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

end ComplexNonlinearTheory

/-! ### Repaired Energy-Momentum Tensor for Complex Scalar Fields -/

section ComplexEnergyMomentum

/-- Repaired energy-momentum tensor `T^μ_{ν,(m,v)}` for the nonlinear interacting complex scalar
field theory. -/
def complexEnergyMomentumTensor (m : ℝ) (v : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) : ℝ :=
  2 * minkowskiSign μ *
      ((partialCoord μ φ x).re * (partialCoord ν φ x).re +
        (partialCoord μ φ x).im * (partialCoord ν φ x).im) -
    if μ = ν then complexNonlinearLagrangian m v φ x else 0

theorem complexEnergyMomentumTensor_def (m : ℝ) (v : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    complexEnergyMomentumTensor m v φ x μ ν =
      2 * minkowskiSign μ *
          ((partialCoord μ φ x).re * (partialCoord ν φ x).re +
            (partialCoord μ φ x).im * (partialCoord ν φ x).im) -
        if μ = ν then complexNonlinearLagrangian m v φ x else 0 := by
  rw [complexEnergyMomentumTensor]

/-- Complex Hermitian form of the energy-momentum tensor:
`T^μ_{ν,(m,v)} = ∂^μ φ* ∂_ν φ + ∂^μ φ ∂_ν φ* - δ^μ_ν L_{(m,v)}` (purely real). -/
theorem complexEnergyMomentumTensor_eq_complex (m : ℝ) (v : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    (complexEnergyMomentumTensor m v φ x μ ν : ℂ) =
      (minkowskiSign μ : ℂ) * starRingEnd ℂ (partialCoord μ φ x) * partialCoord ν φ x +
        (minkowskiSign μ : ℂ) * partialCoord μ φ x * starRingEnd ℂ (partialCoord ν φ x) -
        if μ = ν then (complexNonlinearLagrangian m v φ x : ℂ) else 0 := by
  rw [complexEnergyMomentumTensor_def]
  apply Complex.ext <;> (split_ifs <;> simp <;> ring)

/-- Symmetry of the contravariant energy-momentum tensor `T^{μν} = T^{νμ}`. -/
theorem complexEnergyMomentumTensor_symm (m : ℝ) (v : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    minkowskiSign ν * complexEnergyMomentumTensor m v φ x μ ν =
      minkowskiSign μ * complexEnergyMomentumTensor m v φ x ν μ := by
  simp only [complexEnergyMomentumTensor_def]
  by_cases h : μ = ν
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte, sub_zero]; ring

/-- The `ν`-th spacetime column `μ ↦ T^μ_{ν,(m,v)}` viewed as a vector field on Minkowski
spacetime. -/
def complexEnergyMomentumCurrent (m : ℝ) (v : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (ν : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun μ ↦ complexEnergyMomentumTensor m v φ x μ ν)

theorem complexEnergyMomentumCurrent_def (m : ℝ) (v : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (ν : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    complexEnergyMomentumCurrent m v φ ν x =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        (fun μ ↦ complexEnergyMomentumTensor m v φ x μ ν) := by
  rw [complexEnergyMomentumCurrent]

@[simp]
theorem complexEnergyMomentumCurrent_apply (m : ℝ) (v : ℕ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (ν : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    complexEnergyMomentumCurrent m v φ ν x μ = complexEnergyMomentumTensor m v φ x μ ν := by
  rw [complexEnergyMomentumCurrent_def]; rfl

private theorem diff_complexKineticTerm {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (complexKineticTerm φ) x := by
  have heq : complexKineticTerm φ = fun y ↦ ∑ α : Fin 4, minkowskiSign α *
      ((partialCoord α φ y).re * (partialCoord α φ y).re +
        (partialCoord α φ y).im * (partialCoord α φ y).im) :=
    funext fun y ↦ by rw [complexKineticTerm_def]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [heq]
  exact DifferentiableAt.fun_sum fun α _ ↦
    (diff_realDot (differentiableAt_partialCoord hφ α)
      (differentiableAt_partialCoord hφ α)).const_mul _

private theorem diff_complexNonlinearPotential (m : ℝ) (v : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ1 : DifferentiableAt ℝ φ x)
    (hV : HasDerivAt (complexPotentialSeries m v)
      (complexPotentialDerivSeries m v (Complex.normSq (φ x))) (Complex.normSq (φ x))) :
    DifferentiableAt ℝ (fun y ↦ complexNonlinearPotential m v (φ y)) x := by
  have heq : (fun y ↦ complexNonlinearPotential m v (φ y)) =
      complexPotentialSeries m v ∘ fun y ↦ Complex.normSq (φ y) :=
    funext fun y ↦ complexNonlinearPotential_def m v (φ y)
  rw [heq]; exact hV.differentiableAt.comp x (diff_normSq hφ1)

private theorem diff_complexNonlinearLagrangian (m : ℝ) (v : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ : ContDiffAt ℝ 2 φ x)
    (hV : HasDerivAt (complexPotentialSeries m v)
      (complexPotentialDerivSeries m v (Complex.normSq (φ x))) (Complex.normSq (φ x))) :
    DifferentiableAt ℝ (complexNonlinearLagrangian m v φ) x := by
  have heq : complexNonlinearLagrangian m v φ =
      fun y ↦ complexKineticTerm φ y - complexNonlinearPotential m v (φ y) :=
    funext fun y ↦ complexNonlinearLagrangian_def m v φ y
  rw [heq]
  exact (diff_complexKineticTerm hφ).fun_sub
    (diff_complexNonlinearPotential m v (hφ.differentiableAt (by simp)) hV)

private theorem diff_complexEnergyMomentumTensor (m : ℝ) (v : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)} (μ ν : Fin 4)
    (hφ : ContDiffAt ℝ 2 φ x)
    (hV : HasDerivAt (complexPotentialSeries m v)
      (complexPotentialDerivSeries m v (Complex.normSq (φ x))) (Complex.normSq (φ x))) :
    DifferentiableAt ℝ (fun y ↦ complexEnergyMomentumTensor m v φ y μ ν) x := by
  have heq : (fun y ↦ complexEnergyMomentumTensor m v φ y μ ν) = fun y ↦
      2 * minkowskiSign μ * ((partialCoord μ φ y).re * (partialCoord ν φ y).re +
        (partialCoord μ φ y).im * (partialCoord ν φ y).im) -
      if μ = ν then complexNonlinearLagrangian m v φ y else 0 :=
    funext fun y ↦ complexEnergyMomentumTensor_def m v φ y μ ν
  rw [heq]
  refine ((diff_realDot (differentiableAt_partialCoord hφ μ)
    (differentiableAt_partialCoord hφ ν)).const_mul _).fun_sub ?_
  by_cases h : μ = ν
  · simp [h, diff_complexNonlinearLagrangian m v hφ hV]
  · simp [h]

private theorem diff_complexEnergyMomentumCurrent (m : ℝ) (v : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)} (ν : Fin 4)
    (hφ : ContDiffAt ℝ 2 φ x)
    (hV : HasDerivAt (complexPotentialSeries m v)
      (complexPotentialDerivSeries m v (Complex.normSq (φ x))) (Complex.normSq (φ x))) :
    DifferentiableAt ℝ (complexEnergyMomentumCurrent m v φ ν) x := by
  have heq : complexEnergyMomentumCurrent m v φ ν = fun y ↦
      (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun μ ↦ complexEnergyMomentumTensor m v φ y μ ν) :=
    funext fun y ↦ complexEnergyMomentumCurrent_def m v φ ν y
  rw [heq]; exact diff_euclideanVec fun μ ↦ diff_complexEnergyMomentumTensor m v μ ν hφ hV

/-- Off-shell divergence identity for `complexEnergyMomentumCurrent`:
`∂_μ T^μ_{ν,(m,v)} = 2 Re((□φ + U'(|φ|²) φ)* ∂_ν φ)`. -/
theorem divVec_complexEnergyMomentumCurrent (m : ℝ) (v : ℕ → ℝ)
    {φ : EuclideanSpace ℝ (Fin 4) → ℂ} {x : EuclideanSpace ℝ (Fin 4)} (ν : Fin 4)
    (hφ : ContDiffAt ℝ 2 φ x)
    (hV : HasDerivAt (complexPotentialSeries m v)
      (complexPotentialDerivSeries m v (Complex.normSq (φ x))) (Complex.normSq (φ x))) :
    TauCeti.PDE.divVec (complexEnergyMomentumCurrent m v φ ν) x =
      2 * ((complexDalembertian φ x +
          (complexPotentialDerivSeries m v (Complex.normSq (φ x)) : ℂ) * φ x).re *
          (partialCoord ν φ x).re +
        (complexDalembertian φ x +
          (complexPotentialDerivSeries m v (Complex.normSq (φ x)) : ℂ) * φ x).im *
          (partialCoord ν φ x).im) := by
  have hφ1 : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hlag_diff := diff_complexNonlinearLagrangian m v hφ hV
  rw [divVec_eq_sum_partialCoord (diff_complexEnergyMomentumCurrent m v ν hφ hV)]
  have hterm : ∀ μ : Fin 4,
      partialCoord μ (fun y ↦ complexEnergyMomentumCurrent m v φ ν y μ) x =
        2 * minkowskiSign μ *
          ((partialCoord μ (partialCoord μ φ) x).re * (partialCoord ν φ x).re +
            (partialCoord μ φ x).re * (partialCoord ν (partialCoord μ φ) x).re +
            (partialCoord μ (partialCoord μ φ) x).im * (partialCoord ν φ x).im +
            (partialCoord μ φ x).im * (partialCoord ν (partialCoord μ φ) x).im) -
        if μ = ν then partialCoord ν (complexNonlinearLagrangian m v φ) x else 0 := fun μ ↦ by
    have hμ := differentiableAt_partialCoord hφ μ
    have hν := differentiableAt_partialCoord hφ ν
    have hfun : (fun y ↦ complexEnergyMomentumCurrent m v φ ν y μ) = fun y ↦
        2 * minkowskiSign μ * ((partialCoord μ φ y).re * (partialCoord ν φ y).re +
          (partialCoord μ φ y).im * (partialCoord ν φ y).im) -
        if μ = ν then complexNonlinearLagrangian m v φ y else 0 :=
      funext fun y ↦ by rw [complexEnergyMomentumCurrent_apply, complexEnergyMomentumTensor_def]
    have h2 : DifferentiableAt ℝ
        (fun y ↦ if μ = ν then complexNonlinearLagrangian m v φ y else 0) x := by
      by_cases h : μ = ν
      · simp [h, hlag_diff]
      · simp [h]
    rw [hfun, partialCoord_sub μ ((diff_realDot hμ hν).const_mul _) h2,
      partialCoord_const_mul μ _ _ (diff_realDot hμ hν), partialCoord_realDot μ hμ hν,
      partialCoord_comm hφ μ ν]
    congr 1; by_cases h : μ = ν
    · subst h; simp
    · simp [h]
  have hlag_deriv : partialCoord ν (complexNonlinearLagrangian m v φ) x =
      (∑ μ : Fin 4, 2 * minkowskiSign μ *
        ((partialCoord μ φ x).re * (partialCoord ν (partialCoord μ φ) x).re +
          (partialCoord μ φ x).im * (partialCoord ν (partialCoord μ φ) x).im)) -
      2 * complexPotentialDerivSeries m v (Complex.normSq (φ x)) *
        ((φ x).re * (partialCoord ν φ x).re + (φ x).im * (partialCoord ν φ x).im) := by
    have hlag_eq : complexNonlinearLagrangian m v φ =
        fun y ↦ complexKineticTerm φ y - complexNonlinearPotential m v (φ y) :=
      funext fun y ↦ complexNonlinearLagrangian_def m v φ y
    rw [hlag_eq, partialCoord_sub ν (diff_complexKineticTerm hφ)
      (diff_complexNonlinearPotential m v hφ1 hV)]
    congr 1
    · have hkin_eq : complexKineticTerm φ = fun y ↦ ∑ μ : Fin 4, minkowskiSign μ *
          ((partialCoord μ φ y).re * (partialCoord μ φ y).re +
            (partialCoord μ φ y).im * (partialCoord μ φ y).im) :=
        funext fun y ↦ by rw [complexKineticTerm_def]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
      rw [hkin_eq, partialCoord_finset_sum _ ν fun μ _ ↦
        (diff_realDot (differentiableAt_partialCoord hφ μ)
          (differentiableAt_partialCoord hφ μ)).const_mul _]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hμ := differentiableAt_partialCoord hφ μ
      rw [partialCoord_const_mul ν _ _ (diff_realDot hμ hμ), partialCoord_realDot ν hμ hμ]; ring
    · have hpot_eq : (fun y ↦ complexNonlinearPotential m v (φ y)) =
          fun y ↦ complexPotentialSeries m v (Complex.normSq (φ y)) :=
        funext fun y ↦ complexNonlinearPotential_def m v (φ y)
      rw [hpot_eq, partialCoord_comp_real ν hV.differentiableAt (diff_normSq hφ1),
        hV.deriv, partialCoord_normSq ν hφ1]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [hlag_deriv]
  have hcancel :
      (∑ μ : Fin 4, 2 * minkowskiSign μ *
        ((partialCoord μ (partialCoord μ φ) x).re * (partialCoord ν φ x).re +
          (partialCoord μ φ x).re * (partialCoord ν (partialCoord μ φ) x).re +
          (partialCoord μ (partialCoord μ φ) x).im * (partialCoord ν φ x).im +
          (partialCoord μ φ x).im * (partialCoord ν (partialCoord μ φ) x).im)) -
      (∑ μ : Fin 4, 2 * minkowskiSign μ *
        ((partialCoord μ φ x).re * (partialCoord ν (partialCoord μ φ) x).re +
          (partialCoord μ φ x).im * (partialCoord ν (partialCoord μ φ) x).im)) =
      2 * ((complexDalembertian φ x).re * (partialCoord ν φ x).re +
        (complexDalembertian φ x).im * (partialCoord ν φ x).im) := by
    rw [← Finset.sum_sub_distrib, complexDalembertian_re_eq_sum, complexDalembertian_im_eq_sum,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linarith

/-- Conservation of the repaired energy-momentum tensor `∂_μ T^μ_{ν,(m,v)} = 0` for any `C²`
solution of the nonlinear complex scalar field equation. -/
theorem complexEnergyMomentumCurrent_conserved (m : ℝ) (v : ℕ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hV : ∀ x ∈ Ω, HasDerivAt (complexPotentialSeries m v)
      (complexPotentialDerivSeries m v (Complex.normSq (φ x))) (Complex.normSq (φ x)))
    (hsol : IsComplexNonlinearSolOn m v Ω φ) :
    ∀ ν : Fin 4, IsConservedCurrentOn Ω (complexEnergyMomentumCurrent m v φ ν) := by
  intro ν; rw [isConservedCurrentOn_iff]; intro x hx
  rw [divVec_complexEnergyMomentumCurrent m v ν (hφ x hx) (hV x hx),
    (isComplexNonlinearSolOn_iff m v Ω φ).mp hsol x hx]; simp

end ComplexEnergyMomentum

/-! ### Free Complex Klein-Gordon Proportional-Derivative Degeneracy -/

section ComplexFreeKGDegeneracy

/-- Wirtinger/Hermitian proportional-derivative tensor `K^μ_{ν,(m,0)}` for the free complex
Klein-Gordon Lagrangian with proportionality constant `ρ = -(m²)⁻¹`. -/
def complexProportionalDerivTensor (m : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) : ℝ :=
  (((minkowskiSign μ : ℂ) * starRingEnd ℂ (partialCoord μ φ x)) * partialCoord ν φ x +
    ((minkowskiSign μ : ℂ) * partialCoord μ φ x) * starRingEnd ℂ (partialCoord ν φ x) -
    if μ = ν then
      ((-(m ^ 2)⁻¹ : ℝ) : ℂ) * (-((m ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (φ x)) *
        (-((m ^ 2 : ℝ) : ℂ) * φ x) +
      ∑ α : Fin 4,
        ((minkowskiSign α : ℂ) * starRingEnd ℂ (partialCoord α φ x)) * partialCoord α φ x
    else 0).re

theorem complexProportionalDerivTensor_def (m : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    complexProportionalDerivTensor m φ x μ ν =
      (((minkowskiSign μ : ℂ) * starRingEnd ℂ (partialCoord μ φ x)) * partialCoord ν φ x +
        ((minkowskiSign μ : ℂ) * partialCoord μ φ x) * starRingEnd ℂ (partialCoord ν φ x) -
        if μ = ν then
          ((-(m ^ 2)⁻¹ : ℝ) : ℂ) * (-((m ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (φ x)) *
            (-((m ^ 2 : ℝ) : ℂ) * φ x) +
          ∑ α : Fin 4,
            ((minkowskiSign α : ℂ) * starRingEnd ℂ (partialCoord α φ x)) * partialCoord α φ x
        else 0).re := by
  rw [complexProportionalDerivTensor]

/-- Column vector field `μ ↦ K^μ_{ν,(m,0)}` associated to `complexProportionalDerivTensor`. -/
def complexProportionalDerivCurrent (m : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (ν : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun μ ↦ complexProportionalDerivTensor m φ x μ ν)

theorem complexProportionalDerivCurrent_def (m : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (ν : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    complexProportionalDerivCurrent m φ ν x =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm
        (fun μ ↦ complexProportionalDerivTensor m φ x μ ν) := by
  rw [complexProportionalDerivCurrent]

@[simp]
theorem complexProportionalDerivCurrent_apply (m : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (ν : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    complexProportionalDerivCurrent m φ ν x μ = complexProportionalDerivTensor m φ x μ ν := by
  rw [complexProportionalDerivCurrent_def]; rfl

/-- Verification of the Wirtinger proportionality identity `δL/δ(∂^μ φ) = ρ ∂_μ(δL/δφ)` with
`ρ = -(m²)⁻¹` for the free complex Klein-Gordon theory. -/
theorem complexFreeKG_proportionalDeriv_cond {m : ℝ} (hm : m ≠ 0)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    starRingEnd ℂ (partialCoord μ φ x) =
      ((-(m ^ 2)⁻¹ : ℝ) : ℂ) *
        partialCoord μ (fun y ↦ -((m ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (φ y)) x := by
  rw [partialCoord_const_mul_complex, partialCoord_conj]
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  push_cast; field_simp

/-- Free complex Klein-Gordon degeneracy: for `m ≠ 0`, `K^μ_{ν,(m,0)} = T^μ_{ν,(m,0)}`. -/
theorem complexProportionalDerivTensor_eq_energyMomentum {m : ℝ} (hm : m ≠ 0)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    complexProportionalDerivTensor m φ x μ ν = complexEnergyMomentumTensor m 0 φ x μ ν := by
  rw [complexProportionalDerivTensor_def, complexEnergyMomentumTensor_def,
    complexNonlinearLagrangian_def, complexNonlinearPotential_zero, complexKineticTerm_def]
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hmass :
      (((-(m ^ 2)⁻¹ : ℝ) : ℂ) * (-((m ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (φ x)) *
        (-((m ^ 2 : ℝ) : ℂ) * φ x)).re = -(m ^ 2 * Complex.normSq (φ x)) := by
    have hprod :
        (((-(m ^ 2)⁻¹ : ℝ) : ℂ) * (-((m ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (φ x)) *
          (-((m ^ 2 : ℝ) : ℂ) * φ x)) =
          ((-(m ^ 2)⁻¹ * (m ^ 2 * m ^ 2) : ℝ) : ℂ) * (φ x * starRingEnd ℂ (φ x)) := by
      push_cast; ring
    rw [hprod, Complex.mul_conj, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; field_simp
  have hkin : (∑ α : Fin 4, ((minkowskiSign α : ℂ) * starRingEnd ℂ (partialCoord α φ x)) *
      partialCoord α φ x).re = ∑ α : Fin 4, minkowskiSign α *
        ((partialCoord α φ x).re ^ 2 + (partialCoord α φ x).im ^ 2) := by
    rw [Complex.re_sum]; exact Finset.sum_congr rfl fun α _ ↦ by simp [mul_assoc]; ring
  by_cases h : μ = ν
  · subst h; simp only [↓reduceIte, Complex.sub_re, Complex.add_re, hmass, hkin]; simp; ring
  · simp only [h, ↓reduceIte, sub_zero, Complex.add_re]; simp; ring

/-- Conservation of `K^μ_{ν,(m,0)}` for any `C²` free complex Klein-Gordon solution with `m ≠ 0`.
-/
theorem complexProportionalDerivCurrent_conserved {m : ℝ} (hm : m ≠ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x) (hsol : IsComplexNonlinearSolOn m 0 Ω φ) :
    ∀ ν : Fin 4, IsConservedCurrentOn Ω (complexProportionalDerivCurrent m φ ν) := by
  intro ν
  have heq : complexProportionalDerivCurrent m φ ν = complexEnergyMomentumCurrent m 0 φ ν := by
    funext x; ext μ; simp [complexProportionalDerivTensor_eq_energyMomentum hm]
  rw [heq]
  exact complexEnergyMomentumCurrent_conserved m 0 hφ
    (fun x _ ↦ hasDerivAt_complexPotentialSeries_zero m (Complex.normSq (φ x))) hsol ν

end ComplexFreeKGDegeneracy

/-! ### Massless Complex `|φ|⁴`-Theory: Conserved Currents and Modulus Identity -/

section ComplexPhi4Theory

/-- Repaired dilatation conserved current `J^μ_{(0,v₄)}` for 4D massless complex `|φ|⁴`-theory. -/
def complexPhi4CurrentJ (v₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
    2 * minkowskiSign μ *
        ((φ x).re * (partialCoord μ φ x).re + (φ x).im * (partialCoord μ φ x).im) +
      ∑ α : Fin 4, x α * complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ α

theorem complexPhi4CurrentJ_def (v₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    complexPhi4CurrentJ v₄ φ x =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        2 * minkowskiSign μ *
            ((φ x).re * (partialCoord μ φ x).re + (φ x).im * (partialCoord μ φ x).im) +
          ∑ α : Fin 4, x α * complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ α := by
  rw [complexPhi4CurrentJ]

@[simp]
theorem complexPhi4CurrentJ_apply (v₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    complexPhi4CurrentJ v₄ φ x μ =
      2 * minkowskiSign μ *
          ((φ x).re * (partialCoord μ φ x).re + (φ x).im * (partialCoord μ φ x).im) +
        ∑ α : Fin 4, x α * complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ α := by
  rw [complexPhi4CurrentJ_def]; rfl

/-- Complex Hermitian form of `J^μ_{(0,v₄)}`:
`J^μ_{(0,v₄)} = φ ∂^μ φ* + φ* ∂^μ φ + x^α T^μ_{α,(0,v₄)}`. -/
theorem complexPhi4CurrentJ_apply_eq_complex (v₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    (complexPhi4CurrentJ v₄ φ x μ : ℂ) =
      φ x * ((minkowskiSign μ : ℂ) * starRingEnd ℂ (partialCoord μ φ x)) +
        starRingEnd ℂ (φ x) * ((minkowskiSign μ : ℂ) * partialCoord μ φ x) +
        ∑ α : Fin 4,
          (x α : ℂ) * (complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ α : ℂ) := by
  rw [complexPhi4CurrentJ_apply]; push_cast; congr 1; apply Complex.ext <;> simp <;> ring

private theorem diff_complexPhi4CurrentJ_coord (v₄ : ℝ) {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (μ : Fin 4) (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (fun y ↦ complexPhi4CurrentJ v₄ φ y μ) x := by
  have hV := hasDerivAt_complexPotentialSeries_phi4 v₄ (Complex.normSq (φ x))
  have heq : (fun y ↦ complexPhi4CurrentJ v₄ φ y μ) = fun y ↦
      2 * minkowskiSign μ * ((φ y).re * (partialCoord μ φ y).re +
        (φ y).im * (partialCoord μ φ y).im) +
      ∑ α : Fin 4, y α * complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ y μ α :=
    funext fun y ↦ complexPhi4CurrentJ_apply v₄ φ y μ
  rw [heq]
  refine ((diff_realDot (hφ.differentiableAt (by simp))
    (differentiableAt_partialCoord hφ μ)).const_mul _).fun_add
      (DifferentiableAt.fun_sum fun α _ ↦ ?_)
  exact (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt.fun_mul
    (diff_complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) μ α hφ hV)

private theorem diff_complexPhi4CurrentJ (v₄ : ℝ) {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (complexPhi4CurrentJ v₄ φ) x := by
  have heq : complexPhi4CurrentJ v₄ φ =
      fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun μ ↦ complexPhi4CurrentJ v₄ φ y μ) :=
    funext fun y ↦ by ext μ; rfl
  rw [heq]; exact diff_euclideanVec fun μ ↦ diff_complexPhi4CurrentJ_coord v₄ μ hφ

private theorem trace_complexEnergyMomentumTensor_phi4 (v₄ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ μ : Fin 4, complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ μ =
      -2 * complexKineticTerm φ x + 2 * v₄ * (Complex.normSq (φ x)) ^ 2 := by
  have hterm : ∀ μ : Fin 4, complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ μ =
      2 * minkowskiSign μ * ((partialCoord μ φ x).re ^ 2 + (partialCoord μ φ x).im ^ 2) -
        (complexKineticTerm φ x - (1 / 2 : ℝ) * v₄ * (Complex.normSq (φ x)) ^ 2) := fun μ ↦ by
    rw [complexEnergyMomentumTensor_def]
    simp only [↓reduceIte, complexNonlinearLagrangian_def, complexNonlinearPotential_phi4]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2K : (∑ μ : Fin 4, 2 * minkowskiSign μ *
      ((partialCoord μ φ x).re ^ 2 + (partialCoord μ φ x).im ^ 2)) =
      2 * complexKineticTerm φ x := by
    rw [complexKineticTerm_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [h2K]; norm_num; ring

/-- Conservation of `J^μ_{(0,v₄)}` for any `C²` solution of 4D massless complex `|φ|⁴`-theory. -/
theorem complexPhi4CurrentJ_conserved (v₄ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsComplexNonlinearSolOn 0 (complexPhi4Coupling v₄) Ω φ) :
    IsConservedCurrentOn Ω (complexPhi4CurrentJ v₄ φ) := by
  rw [isConservedCurrentOn_iff]; intro x hx
  let T := complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ
  have hφx := hφ x hx
  have hφ1 : DifferentiableAt ℝ φ x := hφx.differentiableAt (by simp)
  have hV := hasDerivAt_complexPotentialSeries_phi4 v₄ (Complex.normSq (φ x))
  rw [divVec_eq_sum_partialCoord (diff_complexPhi4CurrentJ v₄ hφx)]
  have hsplit : ∀ μ : Fin 4, partialCoord μ (fun y ↦ complexPhi4CurrentJ v₄ φ y μ) x =
      2 * minkowskiSign μ * (((partialCoord μ φ x).re ^ 2 + (partialCoord μ φ x).im ^ 2) +
          ((φ x).re * (partialCoord μ (partialCoord μ φ) x).re +
            (φ x).im * (partialCoord μ (partialCoord μ φ) x).im)) +
      (T x μ μ + ∑ α : Fin 4, x α * partialCoord μ (fun y ↦ T y μ α) x) := fun μ ↦ by
    have hμ := differentiableAt_partialCoord hφx μ
    have hxα : ∀ α : Fin 4, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y α) x :=
      fun α ↦ (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
    have hTμ : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ T y μ α) x :=
      fun α ↦ diff_complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) μ α hφx hV
    have hfun : (fun y ↦ complexPhi4CurrentJ v₄ φ y μ) = fun y ↦ 2 * minkowskiSign μ *
        ((φ y).re * (partialCoord μ φ y).re + (φ y).im * (partialCoord μ φ y).im) +
        ∑ α : Fin 4, y α * T y μ α := funext fun y ↦ complexPhi4CurrentJ_apply v₄ φ y μ
    rw [hfun, partialCoord_add μ ((diff_realDot hφ1 hμ).const_mul _)
      (DifferentiableAt.fun_sum fun α _ ↦ (hxα α).fun_mul (hTμ α))]
    congr 1
    · rw [partialCoord_const_mul μ _ _ (diff_realDot hφ1 hμ), partialCoord_realDot μ hφ1 hμ]; ring
    · rw [partialCoord_finset_sum _ μ (fun α _ ↦ (hxα α).fun_mul (hTμ α))]
      have hα_term : ∀ α : Fin 4, partialCoord μ (fun y ↦ y α * T y μ α) x =
          (if μ = α then T x μ μ else 0) + x α * partialCoord μ (fun y ↦ T y μ α) x := fun α ↦ by
        rw [partialCoord_mul μ (hxα α) (hTμ α), partialCoord_coord μ α x]
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hα_term]; rw [Finset.sum_add_distrib]; simp
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdivT : ∀ α : Fin 4, ∑ μ : Fin 4, partialCoord μ (fun y ↦ T y μ α) x = 0 := fun α ↦ by
    have hcons := (isConservedCurrentOn_iff Ω _).mp
      (complexEnergyMomentumCurrent_conserved 0 (complexPhi4Coupling v₄) hφ
        (fun y _ ↦ hasDerivAt_complexPotentialSeries_phi4 v₄ (Complex.normSq (φ y))) hsol α) x hx
    rw [divVec_eq_sum_partialCoord
      (diff_complexEnergyMomentumCurrent 0 (complexPhi4Coupling v₄) α hφx hV)] at hcons
    simpa only [complexEnergyMomentumCurrent_apply] using hcons
  have hswap : (∑ μ : Fin 4, ∑ α : Fin 4, x α * partialCoord μ (fun y ↦ T y μ α) x) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [← Finset.mul_sum, hdivT α, mul_zero]
  rw [hswap, add_zero, trace_complexEnergyMomentumTensor_phi4]
  have hfirst : (∑ μ : Fin 4, 2 * minkowskiSign μ *
      (((partialCoord μ φ x).re ^ 2 + (partialCoord μ φ x).im ^ 2) +
        ((φ x).re * (partialCoord μ (partialCoord μ φ) x).re +
          (φ x).im * (partialCoord μ (partialCoord μ φ) x).im))) =
      2 * complexKineticTerm φ x +
        2 * ((φ x).re * (complexDalembertian φ x).re +
          (φ x).im * (complexDalembertian φ x).im) := by
    rw [complexKineticTerm_def, complexDalembertian_re_eq_sum, complexDalembertian_im_eq_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hfirst]
  have heom := (isComplexNonlinearSolOn_iff _ _ _ _).mp hsol x hx
  rw [complexPotentialDerivSeries_phi4] at heom
  have heom_re : (complexDalembertian φ x).re = -(v₄ * Complex.normSq (φ x) * (φ x).re) := by
    have h := congrArg Complex.re heom
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at h; linarith
  have heom_im : (complexDalembertian φ x).im = -(v₄ * Complex.normSq (φ x) * (φ x).im) := by
    have h := congrArg Complex.im heom
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at h; linarith
  rw [heom_re, heom_im]
  have hns : (φ x).re ^ 2 + (φ x).im ^ 2 = Complex.normSq (φ x) := by
    rw [Complex.normSq_apply]; ring
  linear_combination -2 * v₄ * Complex.normSq (φ x) * hns

/-- Repaired conformal conserved current `H^{μν}_{(0,v₄)}` (with leading term `η^{μν} |φ|²`) for
4D massless complex `|φ|⁴`-theory. -/
def complexPhi4CurrentH (v₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (ν : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
    minkowskiMetric 4 μ ν * Complex.normSq (φ x) +
      (1 / 2 : ℝ) * minkowskiInner x x *
        (minkowskiSign ν * complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ ν) -
      x ν * complexPhi4CurrentJ v₄ φ x μ

theorem complexPhi4CurrentH_def (v₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (ν : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    complexPhi4CurrentH v₄ φ ν x =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        minkowskiMetric 4 μ ν * Complex.normSq (φ x) +
          (1 / 2 : ℝ) * minkowskiInner x x *
            (minkowskiSign ν * complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ ν) -
          x ν * complexPhi4CurrentJ v₄ φ x μ := by
  rw [complexPhi4CurrentH]

@[simp]
theorem complexPhi4CurrentH_apply (v₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (ν : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    complexPhi4CurrentH v₄ φ ν x μ =
      minkowskiMetric 4 μ ν * Complex.normSq (φ x) +
        (1 / 2 : ℝ) * minkowskiInner x x *
          (minkowskiSign ν * complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ ν) -
        x ν * complexPhi4CurrentJ v₄ φ x μ := by
  rw [complexPhi4CurrentH_def]; rfl

/-- Conservation `∂_μ H^{μν}_{(0,v₄)} = 0` for any `C²` solution of 4D massless complex
`|φ|⁴`-theory. -/
theorem complexPhi4CurrentH_conserved (v₄ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsComplexNonlinearSolOn 0 (complexPhi4Coupling v₄) Ω φ) :
    ∀ ν : Fin 4, IsConservedCurrentOn Ω (complexPhi4CurrentH v₄ φ ν) := by
  intro ν; rw [isConservedCurrentOn_iff]; intro x hx
  let T := complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ
  let J := complexPhi4CurrentJ v₄ φ
  have hφx := hφ x hx
  have hφ1 : DifferentiableAt ℝ φ x := hφx.differentiableAt (by simp)
  have hV := hasDerivAt_complexPotentialSeries_phi4 v₄ (Complex.normSq (φ x))
  have hns := diff_normSq hφ1
  have hxx : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ minkowskiInner y y) x :=
    contDiff_minkowskiInner_self (n := 1).differentiable (by simp) x
  have hxν : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y ν) x :=
    (EuclideanSpace.proj ν : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
  have hTμ : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y ↦ T y μ ν) x :=
    fun μ ↦ diff_complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) μ ν hφx hV
  have hJμ : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y ↦ J y μ) x :=
    fun μ ↦ diff_complexPhi4CurrentJ_coord v₄ μ hφx
  have hdiffH : DifferentiableAt ℝ (complexPhi4CurrentH v₄ φ ν) x := by
    have heq : complexPhi4CurrentH v₄ φ ν = fun y ↦
        (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun μ ↦ complexPhi4CurrentH v₄ φ ν y μ) :=
      funext fun y ↦ by ext μ; rfl
    rw [heq]; refine diff_euclideanVec fun μ ↦ ?_
    have hfun : (fun y ↦ complexPhi4CurrentH v₄ φ ν y μ) = fun y ↦
        minkowskiMetric 4 μ ν * Complex.normSq (φ y) +
          (1 / 2 : ℝ) * minkowskiInner y y * (minkowskiSign ν * T y μ ν) - y ν * J y μ :=
      funext fun y ↦ complexPhi4CurrentH_apply v₄ φ ν y μ
    rw [hfun]
    exact ((hns.const_mul _).fun_add ((hxx.const_mul _).fun_mul ((hTμ μ).const_mul _))).fun_sub
      (hxν.fun_mul (hJμ μ))
  rw [divVec_eq_sum_partialCoord hdiffH]
  have hterm : ∀ μ : Fin 4, partialCoord μ (fun y ↦ complexPhi4CurrentH v₄ φ ν y μ) x =
      (if μ = ν then 2 * minkowskiSign ν *
          ((φ x).re * (partialCoord ν φ x).re + (φ x).im * (partialCoord ν φ x).im) else 0) +
      (x μ * T x ν μ +
        (1 / 2 : ℝ) * minkowskiInner x x * minkowskiSign ν * partialCoord μ (fun y ↦ T y μ ν) x) -
      ((if μ = ν then J x ν else 0) + x ν * partialCoord μ (fun y ↦ J y μ) x) := fun μ ↦ by
    let c : ℝ := minkowskiMetric 4 μ ν
    have hfun : (fun y ↦ complexPhi4CurrentH v₄ φ ν y μ) = fun y ↦ c * Complex.normSq (φ y) +
        (1 / 2 : ℝ) * minkowskiInner y y * (minkowskiSign ν * T y μ ν) - y ν * J y μ :=
      funext fun y ↦ complexPhi4CurrentH_apply v₄ φ ν y μ
    rw [hfun,
      partialCoord_sub μ
        ((hns.const_mul c).fun_add ((hxx.const_mul _).fun_mul ((hTμ μ).const_mul _)))
        (hxν.fun_mul (hJμ μ)),
      partialCoord_add μ (hns.const_mul c) ((hxx.const_mul _).fun_mul ((hTμ μ).const_mul _)),
      partialCoord_const_mul μ c _ hns, partialCoord_normSq μ hφ1,
      partialCoord_mul μ (hxx.const_mul _) ((hTμ μ).const_mul _),
      partialCoord_const_mul μ _ _ hxx, partialCoord_minkowskiInner_self μ x,
      partialCoord_const_mul μ _ _ (hTμ μ),
      partialCoord_mul μ hxν (hJμ μ), partialCoord_coord μ ν x]
    have hc : c = if μ = ν then minkowskiSign μ else 0 := minkowskiMetric_apply μ ν
    have hmul : minkowskiSign μ * (minkowskiSign ν * T x μ ν) = T x ν μ := by
      rw [complexEnergyMomentumTensor_symm, ← mul_assoc, minkowskiSign_mul_self, one_mul]
    rw [hc]; split_ifs with h
    · subst h; linear_combination x μ * hmul
    · linear_combination x μ * hmul
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdivT : ∑ μ : Fin 4, partialCoord μ (fun y ↦ T y μ ν) x = 0 := by
    have hcons := (isConservedCurrentOn_iff Ω _).mp
      (complexEnergyMomentumCurrent_conserved 0 (complexPhi4Coupling v₄) hφ
        (fun y _ ↦ hasDerivAt_complexPotentialSeries_phi4 v₄ (Complex.normSq (φ y))) hsol ν) x hx
    rw [divVec_eq_sum_partialCoord
      (diff_complexEnergyMomentumCurrent 0 (complexPhi4Coupling v₄) ν hφx hV)] at hcons
    simpa only [complexEnergyMomentumCurrent_apply] using hcons
  have hdivJ : ∑ μ : Fin 4, partialCoord μ (fun y ↦ J y μ) x = 0 := by
    have hcons := (isConservedCurrentOn_iff Ω _).mp
      (complexPhi4CurrentJ_conserved v₄ hφ hsol) x hx
    rwa [divVec_eq_sum_partialCoord (diff_complexPhi4CurrentJ v₄ hφx)] at hcons
  rw [← Finset.mul_sum, hdivT, mul_zero, add_zero, ← Finset.mul_sum, hdivJ, mul_zero, add_zero]
  simp only [J, complexPhi4CurrentJ_apply, T]; ring

/-- Repaired spacetime modulus identity for 4D massless complex `|φ|⁴`-theory expressing `‖φ x‖`
algebraically in terms of `H^μ_μ`, `T^μ_μ`, and `x_μ J^μ`. -/
theorem norm_complexPhi4_eq_sqrt (v₄ : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ‖φ x‖ =
      (1 / (2 * Real.sqrt 2)) *
        Real.sqrt
          (2 * (∑ μ : Fin 4, minkowskiSign μ * complexPhi4CurrentH v₄ φ μ x μ) -
            minkowskiInner x x *
              (∑ μ : Fin 4, complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ μ) +
            2 * minkowskiInner x (complexPhi4CurrentJ v₄ φ x)) := by
  have htraceH : (∑ μ : Fin 4, minkowskiSign μ * complexPhi4CurrentH v₄ φ μ x μ) =
      4 * Complex.normSq (φ x) + (1 / 2 : ℝ) * minkowskiInner x x *
          (∑ μ : Fin 4, complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ μ) -
        minkowskiInner x (complexPhi4CurrentJ v₄ φ x) := by
    have hterm : ∀ μ : Fin 4, minkowskiSign μ * complexPhi4CurrentH v₄ φ μ x μ =
        Complex.normSq (φ x) + (1 / 2 : ℝ) * minkowskiInner x x *
            complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ μ -
          minkowskiSign μ * x μ * complexPhi4CurrentJ v₄ φ x μ := fun μ ↦ by
      rw [complexPhi4CurrentH_apply, minkowskiMetric_apply]; simp only [↓reduceIte]
      have hs := minkowskiSign_mul_self μ
      linear_combination Complex.normSq (φ x) * hs +
        (1 / 2 : ℝ) * minkowskiInner x x *
          complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ μ * hs
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← minkowskiInner_def]; norm_num
  have hrad :
      2 * (∑ μ : Fin 4, minkowskiSign μ * complexPhi4CurrentH v₄ φ μ x μ) -
        minkowskiInner x x *
          (∑ μ : Fin 4, complexEnergyMomentumTensor 0 (complexPhi4Coupling v₄) φ x μ μ) +
        2 * minkowskiInner x (complexPhi4CurrentJ v₄ φ x) = (2 * Real.sqrt 2 * ‖φ x‖) ^ 2 := by
    rw [htraceH, Complex.normSq_eq_norm_sq]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hnonneg : 0 ≤ 2 * Real.sqrt 2 * ‖φ x‖ := by positivity
  have hpos : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [hrad, Real.sqrt_sq hnonneg]; field_simp

end ComplexPhi4Theory

/-! ### `U(1)` Unitary Invariance and Particle-Number Current -/

section ComplexU1Invariance

/-- Conserved `U(1)` Noether current `j^μ = i (φ ∂^μ φ* - (∂^μ φ) φ*)` written in explicit real
form `2 η_{μμ} (φ.re (∂_μ φ).im - φ.im (∂_μ φ).re)`. -/
def complexU1Current (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
    2 * minkowskiSign μ *
      ((φ x).re * (partialCoord μ φ x).im - (φ x).im * (partialCoord μ φ x).re)

theorem complexU1Current_def (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    complexU1Current φ x =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        2 * minkowskiSign μ *
          ((φ x).re * (partialCoord μ φ x).im - (φ x).im * (partialCoord μ φ x).re) := by
  rw [complexU1Current]

@[simp]
theorem complexU1Current_apply (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    complexU1Current φ x μ =
      2 * minkowskiSign μ *
        ((φ x).re * (partialCoord μ φ x).im - (φ x).im * (partialCoord μ φ x).re) := by
  rw [complexU1Current_def]; rfl

/-- Complex form of the `U(1)` current: `j^μ = i (φ ∂^μ φ* - (∂^μ φ) φ*)`. -/
theorem complexU1Current_eq_complex (φ : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    (complexU1Current φ x μ : ℂ) =
      Complex.I *
        (φ x * starRingEnd ℂ ((minkowskiSign μ : ℂ) * partialCoord μ φ x) -
          ((minkowskiSign μ : ℂ) * partialCoord μ φ x) * starRingEnd ℂ (φ x)) := by
  rw [complexU1Current_apply]; apply Complex.ext <;> simp <;> ring

/-- Infinitesimal variation of the unitary phase family `ε ↦ e^{i ε} φ(x)` at `ε = 0`. -/
theorem hasDerivAt_complexU1_phase (z : ℂ) :
    HasDerivAt (fun ε : ℝ ↦ Complex.exp (Complex.I * (ε : ℂ)) * z) (Complex.I * z) 0 := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ Complex.I * (ε : ℂ)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul Complex.I
  simpa using hlin.cexp.mul_const z

/-- Exact `U(1)` invariance of `complexNonlinearLagrangian` under global phase rotations
`φ ↦ e^{i ε} φ` for every `ε ∈ ℝ`. -/
theorem complexU1_lagrangian_invariant (m : ℝ) (v : ℕ → ℝ) (ε : ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → ℂ) (x : EuclideanSpace ℝ (Fin 4)) :
    complexNonlinearLagrangian m v (fun y ↦ Complex.exp (Complex.I * (ε : ℂ)) * φ y) x =
      complexNonlinearLagrangian m v φ x := by
  have hnorm_phase : Complex.normSq (Complex.exp (Complex.I * (ε : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [complexNonlinearLagrangian_def, complexNonlinearLagrangian_def, complexKineticTerm_def,
    complexKineticTerm_def, complexNonlinearPotential_def, complexNonlinearPotential_def,
    map_mul, hnorm_phase, one_mul]
  congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [partialCoord_const_mul_complex]
  have hsq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = Complex.normSq z := fun z ↦ by
    rw [Complex.normSq_apply]; ring
  rw [hsq, hsq, map_mul, hnorm_phase, one_mul]

/-- Off-shell divergence identity `∂_μ j^μ = 2 (φ.re (□φ).im - φ.im (□φ).re)` for the `U(1)`
current. -/
theorem divVec_complexU1Current {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ : ContDiffAt ℝ 2 φ x) :
    TauCeti.PDE.divVec (complexU1Current φ) x =
      2 * ((φ x).re * (complexDalembertian φ x).im - (φ x).im * (complexDalembertian φ x).re) := by
  have hφ1 : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hdiffU : DifferentiableAt ℝ (complexU1Current φ) x := by
    have heq : complexU1Current φ = fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        2 * minkowskiSign μ *
          ((φ y).re * (partialCoord μ φ y).im - (φ y).im * (partialCoord μ φ y).re) :=
      funext fun y ↦ complexU1Current_def φ y
    rw [heq]
    exact diff_euclideanVec fun μ ↦
      (diff_realCross hφ1 (differentiableAt_partialCoord hφ μ)).const_mul _
  rw [divVec_eq_sum_partialCoord hdiffU, complexDalembertian_re_eq_sum,
    complexDalembertian_im_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hμ := differentiableAt_partialCoord hφ μ
  have hfun : (fun y ↦ complexU1Current φ y μ) = fun y ↦ 2 * minkowskiSign μ *
      ((φ y).re * (partialCoord μ φ y).im - (φ y).im * (partialCoord μ φ y).re) :=
    funext fun y ↦ complexU1Current_apply φ y μ
  rw [hfun, partialCoord_const_mul μ _ _ (diff_realCross hφ1 hμ), partialCoord_realCross μ hφ1 hμ]
  ring

/-- Conservation of the `U(1)` current `∂_μ j^μ = 0` for any `C²` solution of the nonlinear
interacting complex scalar field equation. -/
theorem complexU1Current_conserved (m : ℝ) (v : ℕ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 4))} {φ : EuclideanSpace ℝ (Fin 4) → ℂ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x) (hsol : IsComplexNonlinearSolOn m v Ω φ) :
    IsConservedCurrentOn Ω (complexU1Current φ) := by
  rw [isConservedCurrentOn_iff]; intro x hx
  rw [divVec_complexU1Current (hφ x hx)]
  have heom := (isComplexNonlinearSolOn_iff m v Ω φ).mp hsol x hx
  have hre : (complexDalembertian φ x).re =
      -(complexPotentialDerivSeries m v (Complex.normSq (φ x)) * (φ x).re) := by
    have h := congrArg Complex.re heom
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at h; linarith
  have him : (complexDalembertian φ x).im =
      -(complexPotentialDerivSeries m v (Complex.normSq (φ x)) * (φ x).im) := by
    have h := congrArg Complex.im heom
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at h; linarith
  rw [hre, him]; ring

end ComplexU1Invariance

/-! ### Intended-Domain Non-Vacuity Witness -/

section ComplexNonVacuity

/-- Plane-wave solution `φ(x) = exp(i x⁰)` of 4D massless complex `|φ|⁴`-theory (`m = 0`,
`v₄ = 1`). -/
def complexPhi4PlaneWave (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  Complex.exp (Complex.I * (x 0 : ℂ))

theorem complexPhi4PlaneWave_def (x : EuclideanSpace ℝ (Fin 4)) :
    complexPhi4PlaneWave x = Complex.exp (Complex.I * (x 0 : ℂ)) := by
  rw [complexPhi4PlaneWave]

private theorem partialCoord_complexPhi4PlaneWave (μ : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    partialCoord μ complexPhi4PlaneWave x =
      if μ = 0 then Complex.I * complexPhi4PlaneWave x else 0 := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ Complex.I)).comp
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 4)))
  have hexp : HasFDerivAt complexPhi4PlaneWave (complexPhi4PlaneWave x • L) x := by
    have hfn : complexPhi4PlaneWave = fun y ↦ Complex.exp (L y) :=
      funext fun y ↦ by simp [complexPhi4PlaneWave_def, L]
    rw [hfn]
    exact L.hasFDerivAt.cexp
  rw [partialCoord_def, hexp.fderiv]
  simp only [smul_apply, smul_eq_mul, L, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply, Complex.ofRealCLM_apply]
  split_ifs with h
  · subst h; simp [mul_comm]
  · simp [Ne.symm h]

/-- Intended-domain non-vacuity witness: `φ(x) = exp(i x⁰)` is a `C²` exact solution of 4D
massless complex `|φ|⁴`-theory (`m = 0`, `v₄ = 1`) on `Set.univ` with nonvanishing `U(1)` charge
density `j⁰(x) = 2 ≠ 0`, and all four currents (`T^μ_ν`, `J^μ`, `H^{μν}`, `j^μ`) are conserved. -/
theorem complexPhi4_planeWave_witness :
    ContDiff ℝ 2 complexPhi4PlaneWave ∧
      IsComplexNonlinearSolOn 0 (complexPhi4Coupling 1) Set.univ complexPhi4PlaneWave ∧
      (∀ x, complexU1Current complexPhi4PlaneWave x 0 = 2) ∧
      (∀ ν, IsConservedCurrentOn Set.univ
        (complexEnergyMomentumCurrent 0 (complexPhi4Coupling 1) complexPhi4PlaneWave ν)) ∧
      IsConservedCurrentOn Set.univ (complexPhi4CurrentJ 1 complexPhi4PlaneWave) ∧
      (∀ ν, IsConservedCurrentOn Set.univ (complexPhi4CurrentH 1 complexPhi4PlaneWave ν)) ∧
      IsConservedCurrentOn Set.univ (complexU1Current complexPhi4PlaneWave) := by
  have hcd : ContDiff ℝ 2 complexPhi4PlaneWave := by
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
      (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ Complex.I)).comp
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 4)))
    have hfn : complexPhi4PlaneWave = Complex.exp ∘ L :=
      funext fun y ↦ by simp [complexPhi4PlaneWave_def, L]
    rw [hfn]
    exact (Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ |>.comp L.contDiff
  have hsign0 : minkowskiSign (0 : Fin 4) = 1 := by simp [minkowskiSign_def]
  have hnorm : ∀ x, Complex.normSq (complexPhi4PlaneWave x) = 1 := fun x ↦ by
    rw [complexPhi4PlaneWave_def, Complex.normSq_eq_norm_sq, mul_comm,
      Complex.norm_exp_ofReal_mul_I]; norm_num
  have hsol : IsComplexNonlinearSolOn 0 (complexPhi4Coupling 1) Set.univ complexPhi4PlaneWave := by
    rw [isComplexNonlinearSolOn_iff]; intro x _
    have hdal : complexDalembertian complexPhi4PlaneWave x = -complexPhi4PlaneWave x := by
      rw [complexDalembertian_def, Fin.sum_univ_four]
      have h0 : partialCoord 0 (partialCoord 0 complexPhi4PlaneWave) x =
          -complexPhi4PlaneWave x := by
        have hfn : partialCoord 0 complexPhi4PlaneWave =
            fun y ↦ Complex.I * complexPhi4PlaneWave y :=
          funext fun y ↦ by simp [partialCoord_complexPhi4PlaneWave]
        rw [hfn, partialCoord_const_mul_complex, partialCoord_complexPhi4PlaneWave]
        simp only [↓reduceIte]; rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      have hne : ∀ μ : Fin 4, μ ≠ 0 →
          partialCoord μ (partialCoord μ complexPhi4PlaneWave) x = 0 := fun μ hμ ↦ by
        have hfn : partialCoord μ complexPhi4PlaneWave = fun _ ↦ (0 : ℂ) :=
          funext fun y ↦ by simp [partialCoord_complexPhi4PlaneWave, hμ]
        rw [hfn, partialCoord_const]
      rw [h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hsign0]; simp
    rw [hdal, complexPotentialDerivSeries_phi4, hnorm]; simp
  have hU1_zero : ∀ x, complexU1Current complexPhi4PlaneWave x 0 = 2 := fun x ↦ by
    have hC := complexU1Current_eq_complex complexPhi4PlaneWave x 0
    rw [partialCoord_complexPhi4PlaneWave, hsign0] at hC; simp only [↓reduceIte] at hC
    have hmul : complexPhi4PlaneWave x * starRingEnd ℂ (complexPhi4PlaneWave x) = 1 := by
      rw [Complex.mul_conj, hnorm]; norm_num
    have hC' : (complexU1Current complexPhi4PlaneWave x 0 : ℂ) = (2 : ℂ) := by
      rw [hC]; simp only [Complex.ofReal_one, one_mul, map_mul, Complex.conj_I]
      have h1 : complexPhi4PlaneWave x * (-Complex.I * starRingEnd ℂ (complexPhi4PlaneWave x)) -
          Complex.I * complexPhi4PlaneWave x * starRingEnd ℂ (complexPhi4PlaneWave x) =
          -(2 * Complex.I) * (complexPhi4PlaneWave x * starRingEnd ℂ (complexPhi4PlaneWave x)) := by
        ring
      rw [h1, hmul, mul_one]; linear_combination -2 * Complex.I_mul_I
    exact_mod_cast hC'
  have hcdAt : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 4))),
      ContDiffAt ℝ 2 complexPhi4PlaneWave x := fun x _ ↦ hcd.contDiffAt
  exact ⟨hcd, hsol, hU1_zero,
    complexEnergyMomentumCurrent_conserved 0 (complexPhi4Coupling 1) hcdAt
      (fun x _ ↦ hasDerivAt_complexPotentialSeries_phi4 1 (Complex.normSq (complexPhi4PlaneWave x)))
      hsol,
    complexPhi4CurrentJ_conserved 1 hcdAt hsol,
    complexPhi4CurrentH_conserved 1 hcdAt hsol,
    complexU1Current_conserved 0 (complexPhi4Coupling 1) hcdAt hsol⟩

end ComplexNonVacuity

end Papers.arxiv_2208_04442
