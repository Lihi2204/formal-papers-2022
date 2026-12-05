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

public import Papers.arxiv_2208_04442.HomogeneousDissipative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dissipative Klein-Gordon Theory and Spacetime-Dependent Degeneracy Removal

Formalizes two applications of the nonlocal-constant framework for relativistic scalar field
theories under standard Lean axioms:

1. **Dissipative (real) Klein-Gordon theory**: the exponentially damped quadratic theory
   `L_h(x, φ, ∂φ) = exp(h_λ x^λ) ((1 / 2) ∂_μ φ ∂^μ φ - (1 / 2) m² φ²)`, its Euler-Lagrange
   equation `□φ + h_μ ∂^μ φ + m² φ = 0`, the repaired conserved current built from the
   contravariant canonical energy-momentum tensor `T_L^{μν}`, a non-vacuous four-dimensional
   on-shell witness, and an on-shell counterexample to the printed mixed-index formula.
2. **Spacetime-dependent field theories and degeneracy removal**: the non-canonical family
   `L(x, φ, ∂φ) = (1 / 2) ∂^μ φ ∂_μ φ + ∂^μ a(x) ∂_μ φ - (1 / 2) σ φ² - σ a(x) φ + c`, its
   shifted Klein-Gordon field equation `□A + σ A = 0` (`A = φ + a`), verification of the
   proportional-derivative condition with `ρ = -σ⁻¹`, the explicit formula for `2 K^μ_ν`,
   conservation of `K^μ_ν`, and an explicit four-dimensional witness showing that `K^μ_ν` is
   conserved while `L` is not spacetime-independent and the canonical energy-momentum current
   `T^μ_0` has non-vanishing divergence.

## Main declarations

* `Papers.arxiv_2208_04442.kleinGordonPotential`,
  `Papers.arxiv_2208_04442.isPosHomogeneous_kleinGordonPotential`,
  `Papers.arxiv_2208_04442.contDiff_kleinGordonPotential`,
  `Papers.arxiv_2208_04442.deriv_kleinGordonPotential`
* `Papers.arxiv_2208_04442.dissipativeKGLagrangian`,
  `Papers.arxiv_2208_04442.eulerLagrangeOp_dissipativeKGLagrangian`,
  `Papers.arxiv_2208_04442.isEulerLagrangeSolOn_dissipativeKGLagrangian_iff`
* `Papers.arxiv_2208_04442.dissipativeKGCurrent`,
  `Papers.arxiv_2208_04442.dissipativeKGCurrent_apply`,
  `Papers.arxiv_2208_04442.dissipativeKGCurrent_conserved`,
  `Papers.arxiv_2208_04442.dissipativeKGCurrent_conserved_of_nonnull`,
  `Papers.arxiv_2208_04442.dissipativeKG_witness`,
  `Papers.arxiv_2208_04442.exists_dissipativeKG_printed_mixed_counterexample`
* `Papers.arxiv_2208_04442.spacetimeDepLagrangian`,
  `Papers.arxiv_2208_04442.lagrangianFieldDeriv_spacetimeDepLagrangian`,
  `Papers.arxiv_2208_04442.lagrangianGradDeriv_spacetimeDepLagrangian`,
  `Papers.arxiv_2208_04442.contDiffAt_spacetimeDepLagrangian`
* `Papers.arxiv_2208_04442.eulerLagrangeOp_spacetimeDepLagrangian`,
  `Papers.arxiv_2208_04442.isEulerLagrangeSolOn_spacetimeDepLagrangian_iff`
* `Papers.arxiv_2208_04442.satisfiesProportionalDerivCondOn_spacetimeDep`,
  `Papers.arxiv_2208_04442.two_mul_proportionalDerivTensor_spacetimeDep`,
  `Papers.arxiv_2208_04442.proportionalDerivCurrent_spacetimeDep_conserved`,
  `Papers.arxiv_2208_04442.spacetimeDep_degeneracy_removal_witness`

## Source correspondence

* `manuscript.tex` (`arXiv:2208.04442v1`):
  - Subsection `\ref{sec:dissKG}`, equations `\eqref{eq:disskgrd}` and `\eqref{eq:dissjs}`
    (repaired; `kleinGordonPotential`, `dissipativeKGLagrangian`,
    `eulerLagrangeOp_dissipativeKGLagrangian`, `isEulerLagrangeSolOn_dissipativeKGLagrangian_iff`,
    `dissipativeKGCurrent`, `dissipativeKGCurrent_conserved`,
    `dissipativeKGCurrent_conserved_of_nonnull`, `dissipativeKG_witness`,
    `exists_dissipativeKG_printed_mixed_counterexample`)
  - Subsection `\ref{sub:spacetimeex}`, equations `\eqref{eq:Lspacetilev}` and
    `\eqref{eq:eomLspacetime}` (`spacetimeDepLagrangian`,
    `eulerLagrangeOp_spacetimeDepLagrangian`,
    `isEulerLagrangeSolOn_spacetimeDepLagrangian_iff`,
    `satisfiesProportionalDerivCondOn_spacetimeDep`,
    `two_mul_proportionalDerivTensor_spacetimeDep`,
    `proportionalDerivCurrent_spacetimeDep_conserved`, `spacetimeDep_degeneracy_removal_witness`)

## Formalization Notes

* Subsection `\ref{sec:dissKG}`, equation `\eqref{eq:dissjs}` in `arXiv:2208.04442v1`: the
  general dissipative theorem `\eqref{eq:jjj}` contracts `h^{-1}_ν` with the contravariant
  canonical tensor `T_L^{μν} = ∂^μ φ ∂^ν φ - η^{μν} L`, whereas `\eqref{eq:dissjs}` prints the
  mixed-index combination `∂^μ φ ∂_ν φ - δ^μ_ν L`. Both the repaired contravariant current
  (`dissipativeKGCurrent`, `dissipativeKGCurrent_conserved`) and an on-shell four-dimensional
  counterexample to the printed mixed-index expression
  (`exists_dissipativeKG_printed_mixed_counterexample`) are formalized below.
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace Real Topology
open Filter Set

namespace Papers.arxiv_2208_04442

section Helpers

variable {D : ℕ}

private theorem divVec_congr_eventuallyEq
    {F G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (h : F =ᶠ[𝓝 x] G) :
    TauCeti.PDE.divVec F x = TauCeti.PDE.divVec G x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin D) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin D) ℝ), h.fderiv_eq]

private theorem contDiff_cos_coord0 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) :=
  Real.contDiff_cos.comp
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff

private theorem partialCoord_cos_coord0 (μ : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) x =
      if μ = 0 then -Real.sin (x 0) else 0 := by
  have hproj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) x :=
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
  rw [partialCoord_comp_real μ (Real.differentiableAt_cos (x := x 0)) hproj,
    Real.deriv_cos, partialCoord_coord μ 0 x]
  split_ifs <;> ring

private theorem partialCoord_neg_sin_coord0 (μ : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ -Real.sin (y 0)) x =
      if μ = 0 then -Real.cos (x 0) else 0 := by
  have hproj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) x :=
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
  rw [partialCoord_neg, partialCoord_comp_real μ (Real.differentiableAt_sin (x := x 0)) hproj,
    Real.deriv_sin, partialCoord_coord μ 0 x]
  split_ifs <;> ring

private theorem dalembertian_cos_coord0 (x : EuclideanSpace ℝ (Fin 4)) :
    dalembertian (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) x = -Real.cos (x 0) := by
  rw [dalembertian_def, Fin.sum_univ_four]
  have h0 : partialCoord (0 : Fin 4) (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) =
      fun y ↦ -Real.sin (y 0) := by
    funext y
    simpa using partialCoord_cos_coord0 0 y
  have hi : ∀ μ : Fin 4, μ ≠ 0 →
      partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) = fun _ ↦ 0 := by
    intro μ hμ
    funext y
    simpa [hμ] using partialCoord_cos_coord0 μ y
  rw [h0, hi 1 (by decide), hi 2 (by decide), hi 3 (by decide),
    partialCoord_neg_sin_coord0 0 x, partialCoord_const, partialCoord_const, partialCoord_const]
  simp [minkowskiSign_def]

private theorem differentiableAt_fin4_of_coords
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)}
    (h0 : DifferentiableAt ℝ (fun y ↦ F y 0) x)
    (h1 : DifferentiableAt ℝ (fun y ↦ F y 1) x)
    (h2 : DifferentiableAt ℝ (fun y ↦ F y 2) x)
    (h3 : DifferentiableAt ℝ (fun y ↦ F y 3) x) :
    DifferentiableAt ℝ F x := by
  have hcomp : F = (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv ∘
      fun y ↦ fun μ : Fin 4 ↦ F y μ := by
    funext y; ext μ; rfl
  rw [hcomp]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x
    (differentiableAt_pi.mpr fun μ ↦ ?_)
  match μ with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

end Helpers

/-! ### Dissipative (Real) Klein-Gordon Theory -/

section DissipativeKleinGordon

variable {D : ℕ}

/-- Quadratic Klein-Gordon potential `U_m(u) = (1 / 2) m² u²` for a real scalar field of mass
parameter `m`. -/
def kleinGordonPotential (m : ℝ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m ^ 2 * u ^ 2

theorem kleinGordonPotential_def (m : ℝ) :
    kleinGordonPotential m = fun u : ℝ ↦ (1 / 2 : ℝ) * m ^ 2 * u ^ 2 := by
  funext u
  rw [kleinGordonPotential]

@[simp]
theorem kleinGordonPotential_apply (m u : ℝ) :
    kleinGordonPotential m u = (1 / 2 : ℝ) * m ^ 2 * u ^ 2 := by
  rw [kleinGordonPotential_def]

/-- The Klein-Gordon potential `u ↦ (1 / 2) m² u²` is positively homogeneous of degree `2`. -/
theorem isPosHomogeneous_kleinGordonPotential (m : ℝ) :
    IsPosHomogeneous 2 (kleinGordonPotential m) := by
  rw [isPosHomogeneous_iff]
  intro u s _
  simp only [kleinGordonPotential_apply]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- The Klein-Gordon potential `u ↦ (1 / 2) m² u²` is smooth of arbitrary order. -/
theorem contDiff_kleinGordonPotential {n : WithTop ℕ∞} (m : ℝ) :
    ContDiff ℝ n (kleinGordonPotential m) := by
  rw [kleinGordonPotential_def]
  exact contDiff_const.mul (contDiff_id.pow 2)

/-- Derivative `U_m'(u) = m² u` of the Klein-Gordon potential. -/
theorem deriv_kleinGordonPotential (m u : ℝ) :
    deriv (kleinGordonPotential m) u = m ^ 2 * u := by
  rw [kleinGordonPotential_def]
  have hd : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * m ^ 2 * v ^ 2)
      ((1 / 2 : ℝ) * m ^ 2 * ((2 : ℕ) * u ^ (2 - 1))) u :=
    ((hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * m ^ 2))
  rw [hd.deriv]
  ring

/-- Dissipative real Klein-Gordon Lagrangian density
`L_h(x, u, p) = exp(h_λ x^λ) ((1 / 2) η(p, p) - (1 / 2) m² u²)`. -/
def dissipativeKGLagrangian (h : EuclideanSpace ℝ (Fin D)) (m : ℝ) : Lagrangian D :=
  dissipativeLagrangian h (kleinGordonPotential m)

theorem dissipativeKGLagrangian_def (h : EuclideanSpace ℝ (Fin D)) (m : ℝ) :
    dissipativeKGLagrangian h m = dissipativeLagrangian h (kleinGordonPotential m) := by
  rw [dissipativeKGLagrangian]

@[simp]
theorem dissipativeKGLagrangian_apply (h : EuclideanSpace ℝ (Fin D)) (m : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    dissipativeKGLagrangian h m (x, u, p) =
      Real.exp ⟪h, x⟫_ℝ * ((1 / 2 : ℝ) * minkowskiInner p p - (1 / 2 : ℝ) * m ^ 2 * u ^ 2) := by
  rw [dissipativeKGLagrangian_def, dissipativeLagrangian_apply, kleinGordonPotential_apply]

/-- Euler-Lagrange operator of the dissipative real Klein-Gordon theory:
`EL(L_h, φ) = -exp(h_λ x^λ) (□φ + h_μ ∂^μ φ + m² φ)`. -/
theorem eulerLagrangeOp_dissipativeKGLagrangian (h : EuclideanSpace ℝ (Fin D)) (m : ℝ)
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    eulerLagrangeOp (dissipativeKGLagrangian h m) φ x =
      -Real.exp ⟪h, x⟫_ℝ *
        (dalembertian φ x + minkowskiInner h (spacetimeGrad φ x) + m ^ 2 * φ x) := by
  rw [dissipativeKGLagrangian_def,
    eulerLagrangeOp_dissipativeLagrangian h
      ((contDiff_kleinGordonPotential (n := 1) m).differentiable (by simp) (φ x)) hφ,
    deriv_kleinGordonPotential]

/-- Characterization of Euler-Lagrange solutions of the dissipative real Klein-Gordon theory:
`□φ + h_μ ∂^μ φ + m² φ = 0` on `Ω`. -/
theorem isEulerLagrangeSolOn_dissipativeKGLagrangian_iff (h : EuclideanSpace ℝ (Fin D)) (m : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x) :
    IsEulerLagrangeSolOn (dissipativeKGLagrangian h m) Ω φ ↔
      ∀ x ∈ Ω, dalembertian φ x + minkowskiInner h (spacetimeGrad φ x) + m ^ 2 * φ x = 0 := by
  rw [isEulerLagrangeSolOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  rw [eulerLagrangeOp_dissipativeKGLagrangian h m (hφ x hx)]
  simp

/-- Conserved current for the dissipative real Klein-Gordon theory built from the contravariant
canonical energy-momentum tensor `T_L^{μν}`:
`j^μ = exp(h_λ x^λ) (φ ∂^μ φ + 2 h^{-1}_ν (∂^μ φ ∂^ν φ - η^{μν} L))`
where `L = (1 / 2) ∂_α φ ∂^α φ - (1 / 2) m² φ²`. -/
def dissipativeKGCurrent (h hInv : EuclideanSpace ℝ (Fin D)) (m : ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) :
    EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
  dissipativeCurrent h hInv (kleinGordonPotential m) φ

theorem dissipativeKGCurrent_def (h hInv : EuclideanSpace ℝ (Fin D)) (m : ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) :
    dissipativeKGCurrent h hInv m φ = dissipativeCurrent h hInv (kleinGordonPotential m) φ := by
  rw [dissipativeKGCurrent]

/-- Explicit component formula for the dissipative real Klein-Gordon conserved current. -/
@[simp]
theorem dissipativeKGCurrent_apply (h hInv : EuclideanSpace ℝ (Fin D)) (m : ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    dissipativeKGCurrent h hInv m φ x μ =
      Real.exp ⟪h, x⟫_ℝ *
        (φ x * (minkowskiSign μ * partialCoord μ φ x) +
          2 * ∑ ν : Fin D, hInv ν *
            (minkowskiSign μ * partialCoord μ φ x * (minkowskiSign ν * partialCoord ν φ x) -
              minkowskiMetric D μ ν *
                ((1 / 2 : ℝ) * minkowskiInner (spacetimeGrad φ x) (spacetimeGrad φ x) -
                  (1 / 2 : ℝ) * m ^ 2 * φ x ^ 2))) := by
  rw [dissipativeKGCurrent_def, dissipativeCurrent_apply]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1
  rw [energyMomentumTensorUpper_def, energyMomentumTensor_def,
    lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply, lagrangianEval_def,
    canonicalLagrangian_apply, kleinGordonPotential_apply, minkowskiMetric_apply]
  split_ifs with hμν
  · subst hμν; ring
  · ring

/-- Conservation of the dissipative real Klein-Gordon current for any `C²` solution of the
dissipative Klein-Gordon equation when `η(h, hInv) = 1`. -/
theorem dissipativeKGCurrent_conserved {h hInv : EuclideanSpace ℝ (Fin D)} {m : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hhInv : minkowskiInner h hInv = 1)
    (hsol : IsEulerLagrangeSolOn (dissipativeKGLagrangian h m) Ω φ) :
    IsConservedCurrentOn Ω (dissipativeKGCurrent h hInv m φ) := by
  rw [dissipativeKGCurrent_def]
  rw [dissipativeKGLagrangian_def] at hsol
  exact dissipativeCurrent_conserved
    (isPosHomogeneous_kleinGordonPotential m)
    (fun x _ ↦ (contDiff_kleinGordonPotential (n := 2) m).contDiffAt)
    hφ hhInv hsol

/-- Canonical specialization of `dissipativeKGCurrent_conserved` for any non-null damping covector
`h` (`η(h, h) ≠ 0`), taking `hInv = η(h, h)⁻¹ • h`. -/
theorem dissipativeKGCurrent_conserved_of_nonnull {h : EuclideanSpace ℝ (Fin D)} {m : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hh : minkowskiInner h h ≠ 0)
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn (dissipativeKGLagrangian h m) Ω φ) :
    IsConservedCurrentOn Ω (dissipativeKGCurrent h ((minkowskiInner h h)⁻¹ • h) m φ) := by
  rw [dissipativeKGCurrent_def]
  rw [dissipativeKGLagrangian_def] at hsol
  exact dissipativeCurrent_conserved_of_nonnull hh
    (isPosHomogeneous_kleinGordonPotential m)
    (fun x _ ↦ (contDiff_kleinGordonPotential (n := 2) m).contDiffAt)
    hφ hsol

/-- Intended-domain non-vacuity witness for the dissipative real Klein-Gordon theory in four
spacetime dimensions: with `m = 1`, spacelike damping covector `h = e_1`, dual covector
`hInv = -e_1`, and exact solution `φ(x) = cos(x^0)`, all hypotheses of
`dissipativeKGCurrent_conserved` hold globally on `ℝ⁴` and the conserved current is non-vanishing
with `j^1(0) = 1`. -/
theorem dissipativeKG_witness :
    let h : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (1 : Fin 4) 1
    let hInv : EuclideanSpace ℝ (Fin 4) := -h
    let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.cos (x 0)
    (∀ x, ContDiffAt ℝ 2 φ x) ∧
    IsEulerLagrangeSolOn (dissipativeKGLagrangian h 1) Set.univ φ ∧
    minkowskiInner h hInv = 1 ∧
    IsConservedCurrentOn Set.univ (dissipativeKGCurrent h hInv 1 φ) ∧
    dissipativeKGCurrent h hInv 1 φ 0 1 = 1 ∧
    dissipativeKGCurrent h hInv 1 φ 0 1 ≠ 0 := by
  intro h hInv φ
  have hφ_cd : ∀ x, ContDiffAt ℝ 2 φ x := fun x ↦ contDiff_cos_coord0.contDiffAt
  have hhInv : minkowskiInner h hInv = 1 := by
    simp [minkowskiInner_def, h, hInv, minkowskiSign_def]
  have hsol : IsEulerLagrangeSolOn (dissipativeKGLagrangian h 1) Set.univ φ := by
    rw [isEulerLagrangeSolOn_dissipativeKGLagrangian_iff h 1 (fun x _ ↦ hφ_cd x)]
    intro x _
    have hinner : minkowskiInner h (spacetimeGrad φ x) = 0 := by
      simp [minkowskiInner_def, h, φ, partialCoord_cos_coord0]
    rw [dalembertian_cos_coord0, hinner]
    ring
  have hcons : IsConservedCurrentOn Set.univ (dissipativeKGCurrent h hInv 1 φ) :=
    dissipativeKGCurrent_conserved (fun x _ ↦ hφ_cd x) hhInv hsol
  have hj1 : dissipativeKGCurrent h hInv 1 φ 0 1 = 1 := by
    rw [dissipativeKGCurrent_apply]
    simp [h, hInv, φ, minkowskiInner_def, minkowskiSign_def, partialCoord_cos_coord0]
  exact ⟨hφ_cd, hsol, hhInv, hcons, hj1, by rw [hj1]; norm_num⟩

/-- On-shell counterexample in four spacetime dimensions showing that replacing the contravariant
tensor `T_L^{μν}` in `dissipativeKGCurrent` with the mixed-index tensor `T_L^μ_ν` produces a
current whose divergence fails to vanish at the origin (`div = -2 ≠ 0`) on a smooth global
solution of the dissipative Klein-Gordon equation. -/
theorem exists_dissipativeKG_printed_mixed_counterexample :
    ∃ (h hInv : EuclideanSpace ℝ (Fin 4)) (m : ℝ) (φ : EuclideanSpace ℝ (Fin 4) → ℝ),
      (∀ x, ContDiffAt ℝ 2 φ x) ∧
      minkowskiInner h hInv = 1 ∧
      IsEulerLagrangeSolOn (dissipativeKGLagrangian h m) Set.univ φ ∧
      let jMixed : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
        fun x ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
          Real.exp ⟪h, x⟫_ℝ *
            (φ x * (minkowskiSign μ * partialCoord μ φ x) +
              2 * ∑ ν : Fin 4, hInv ν *
                energyMomentumTensor (canonicalLagrangian (kleinGordonPotential m)) φ x μ ν)
      TauCeti.PDE.divVec jMixed 0 = -2 ∧ ¬ IsConservedCurrentOn Set.univ jMixed := by
  let h : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (1 : Fin 4) 1
  let hInv : EuclideanSpace ℝ (Fin 4) := -h
  let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.cos (x 0)
  rcases dissipativeKG_witness with ⟨hφ_cd, hsol, hhInv, _, _, _⟩
  refine ⟨h, hInv, 1, φ, hφ_cd, hhInv, hsol, ?_⟩
  dsimp only
  set jMixed : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun x ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
      Real.exp ⟪h, x⟫_ℝ *
        (φ x * (minkowskiSign μ * partialCoord μ φ x) +
          2 * ∑ ν : Fin 4, hInv ν *
            energyMomentumTensor (canonicalLagrangian (kleinGordonPotential 1)) φ x μ ν)
  have hinner_h : ∀ y : EuclideanSpace ℝ (Fin 4), ⟪h, y⟫_ℝ = y 1 := fun y ↦ by
    rw [inner_eq_sum_mul, Fin.sum_univ_four]
    simp [h]
  have hj0 : (fun y : EuclideanSpace ℝ (Fin 4) ↦ jMixed y 0) =
      fun y ↦ -Real.exp (y 1) * (Real.cos (y 0) * Real.sin (y 0)) := by
    funext y
    change Real.exp ⟪h, y⟫_ℝ * _ = _
    rw [hinner_h]
    simp [energyMomentumTensor_def, lagrangianGradDeriv_canonicalLagrangian,
      partialCoord_cos_coord0, hInv, h, φ, minkowskiSign_def]
  have hj1 : (fun y : EuclideanSpace ℝ (Fin 4) ↦ jMixed y 1) =
      fun y ↦ Real.exp (y 1) * (Real.sin (y 0) ^ 2 - Real.cos (y 0) ^ 2) := by
    funext y
    change Real.exp ⟪h, y⟫_ℝ * _ = _
    rw [hinner_h]
    simp [energyMomentumTensor_def, lagrangianGradDeriv_canonicalLagrangian, lagrangianEval_def,
      minkowskiInner_def, partialCoord_cos_coord0, hInv, h, φ, minkowskiSign_def]
    ring
  have hj2 : (fun y : EuclideanSpace ℝ (Fin 4) ↦ jMixed y 2) = fun _ ↦ 0 := by
    funext y
    change Real.exp ⟪h, y⟫_ℝ * _ = _
    simp [energyMomentumTensor_def, lagrangianGradDeriv_canonicalLagrangian,
      partialCoord_cos_coord0, hInv, h, φ, minkowskiSign_def]
  have hj3 : (fun y : EuclideanSpace ℝ (Fin 4) ↦ jMixed y 3) = fun _ ↦ 0 := by
    funext y
    change Real.exp ⟪h, y⟫_ℝ * _ = _
    simp [energyMomentumTensor_def, lagrangianGradDeriv_canonicalLagrangian,
      partialCoord_cos_coord0, hInv, h, φ, minkowskiSign_def]
  have hp0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) 0 :=
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) 0 :=
    (EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
  have hexp1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (y 1)) 0 :=
    Real.differentiableAt_exp.comp 0 hp1
  have hcos0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) 0 :=
    Real.differentiableAt_cos.comp 0 hp0
  have hsin0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (y 0)) 0 :=
    Real.differentiableAt_sin.comp 0 hp0
  have hj_diff : DifferentiableAt ℝ jMixed 0 :=
    differentiableAt_fin4_of_coords
      (by rw [hj0]; exact hexp1.fun_neg.fun_mul (hcos0.fun_mul hsin0))
      (by rw [hj1]; exact hexp1.fun_mul ((hsin0.fun_pow 2).fun_sub (hcos0.fun_pow 2)))
      (by rw [hj2]; exact differentiableAt_const (0 : ℝ))
      (by rw [hj3]; exact differentiableAt_const (0 : ℝ))
  have hpc0 : partialCoord (0 : Fin 4) (fun y ↦ jMixed y 0) 0 = -1 := by
    rw [hj0, partialCoord_mul (0 : Fin 4) hexp1.fun_neg (hcos0.fun_mul hsin0),
      partialCoord_neg, partialCoord_comp_real (0 : Fin 4) Real.differentiableAt_exp hp1,
      partialCoord_coord (0 : Fin 4) 1 0,
      partialCoord_mul (0 : Fin 4) hcos0 hsin0, partialCoord_cos_coord0,
      partialCoord_comp_real (0 : Fin 4) Real.differentiableAt_sin hp0,
      Real.deriv_sin, partialCoord_coord_self]
    simp
  have hpc1 : partialCoord (1 : Fin 4) (fun y ↦ jMixed y 1) 0 = -1 := by
    have hs2 :
        partialCoord (1 : Fin 4) (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (y 0) ^ 2) 0 = 0 := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (y 0) ^ 2) =
          fun y ↦ Real.sin (y 0) * Real.sin (y 0) by funext y; ring,
        partialCoord_mul (1 : Fin 4) hsin0 hsin0,
        partialCoord_comp_real (1 : Fin 4) Real.differentiableAt_sin hp0,
        partialCoord_coord (1 : Fin 4) 0 0]
      simp
    have hc2 :
        partialCoord (1 : Fin 4) (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0) ^ 2) 0 = 0 := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0) ^ 2) =
          fun y ↦ Real.cos (y 0) * Real.cos (y 0) by funext y; ring,
        partialCoord_mul (1 : Fin 4) hcos0 hcos0, partialCoord_cos_coord0]
      simp
    rw [hj1, partialCoord_mul (1 : Fin 4) hexp1 ((hsin0.fun_pow 2).fun_sub (hcos0.fun_pow 2)),
      partialCoord_comp_real (1 : Fin 4) Real.differentiableAt_exp hp1, Real.deriv_exp,
      partialCoord_coord_self,
      partialCoord_sub (1 : Fin 4) (hsin0.fun_pow 2) (hcos0.fun_pow 2), hs2, hc2]
    simp
  have hdiv : TauCeti.PDE.divVec jMixed 0 = -2 := by
    rw [divVec_eq_sum_partialCoord hj_diff, Fin.sum_univ_four, hpc0, hpc1, hj2, hj3,
      partialCoord_const, partialCoord_const]
    norm_num
  refine ⟨hdiv, ?_⟩
  intro hcons
  have h0 := (isConservedCurrentOn_iff _ _).mp hcons 0 (Set.mem_univ _)
  rw [hdiv] at h0
  norm_num at h0

end DissipativeKleinGordon

/-! ### Spacetime-Dependent Field Theories and Degeneracy Removal -/

section SpacetimeDependent

variable {D : ℕ}

/-- Non-canonical spacetime-dependent scalar field Lagrangian density
`L(x, u, p) = (1 / 2) η(p, p) + η(∂a(x), p) - (1 / 2) σ u² - σ a(x) u + c`. -/
def spacetimeDepLagrangian (a : EuclideanSpace ℝ (Fin D) → ℝ) (σ c : ℝ) : Lagrangian D :=
  fun z ↦
    (1 / 2 : ℝ) * minkowskiInner z.2.2 z.2.2 +
      minkowskiInner (spacetimeGrad a z.1) z.2.2 -
      (1 / 2 : ℝ) * σ * z.2.1 ^ 2 -
      σ * a z.1 * z.2.1 + c

theorem spacetimeDepLagrangian_def (a : EuclideanSpace ℝ (Fin D) → ℝ) (σ c : ℝ) :
    spacetimeDepLagrangian a σ c = fun z ↦
      (1 / 2 : ℝ) * minkowskiInner z.2.2 z.2.2 +
        minkowskiInner (spacetimeGrad a z.1) z.2.2 -
        (1 / 2 : ℝ) * σ * z.2.1 ^ 2 -
        σ * a z.1 * z.2.1 + c := by
  funext z
  rw [spacetimeDepLagrangian]

@[simp]
theorem spacetimeDepLagrangian_apply (a : EuclideanSpace ℝ (Fin D) → ℝ) (σ c : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    spacetimeDepLagrangian a σ c (x, u, p) =
      (1 / 2 : ℝ) * minkowskiInner p p +
        minkowskiInner (spacetimeGrad a x) p -
        (1 / 2 : ℝ) * σ * u ^ 2 -
        σ * a x * u + c := by
  rw [spacetimeDepLagrangian_def]

/-- Field derivative `δL/δφ = -σ (u + a(x))` of the spacetime-dependent Lagrangian. -/
theorem lagrangianFieldDeriv_spacetimeDepLagrangian (a : EuclideanSpace ℝ (Fin D) → ℝ) (σ c : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    lagrangianFieldDeriv (spacetimeDepLagrangian a σ c) x u p = -σ * (u + a x) := by
  rw [lagrangianFieldDeriv_def]
  have heq : (fun v : ℝ ↦ spacetimeDepLagrangian a σ c (x, v, p)) =
      fun v ↦ (1 / 2 : ℝ) * minkowskiInner p p + minkowskiInner (spacetimeGrad a x) p -
        (1 / 2 : ℝ) * σ * v ^ 2 - σ * a x * v + c := by
    funext v; simp
  have hd : HasDerivAt
      (fun v : ℝ ↦ (1 / 2 : ℝ) * minkowskiInner p p + minkowskiInner (spacetimeGrad a x) p -
        (1 / 2 : ℝ) * σ * v ^ 2 - σ * a x * v + c)
      (0 - (1 / 2 : ℝ) * σ * ((2 : ℕ) * u ^ (2 - 1)) - σ * a x * 1 + 0) u :=
    ((((hasDerivAt_const u ((1 / 2 : ℝ) * minkowskiInner p p +
          minkowskiInner (spacetimeGrad a x) p)).fun_sub
        ((hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * σ))).fun_sub
      ((hasDerivAt_id u).const_mul (σ * a x))).fun_add (hasDerivAt_const u c))
  rw [heq, hd.deriv]
  ring

/-- Gradient derivative `δL/δ(∂_μ φ) = η_{μμ} (p_μ + ∂_μ a(x))` of the spacetime-dependent
Lagrangian. -/
theorem lagrangianGradDeriv_spacetimeDepLagrangian (a : EuclideanSpace ℝ (Fin D) → ℝ) (σ c : ℝ)
    (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    lagrangianGradDeriv (spacetimeDepLagrangian a σ c) μ x u p =
      minkowskiSign μ * (p μ + partialCoord μ a x) := by
  rw [lagrangianGradDeriv_def, ← partialCoord_def]
  have heq : (fun q : EuclideanSpace ℝ (Fin D) ↦ spacetimeDepLagrangian a σ c (x, u, q)) =
      fun q ↦ (1 / 2 : ℝ) * minkowskiInner q q +
        (∑ α : Fin D, (minkowskiSign α * partialCoord α a x) * q α) +
        (-(1 / 2 : ℝ) * σ * u ^ 2 - σ * a x * u + c) := by
    funext q
    simp only [spacetimeDepLagrangian_apply, minkowskiInner_def, spacetimeGrad_apply]
    ring
  have hmink : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin D) ↦ minkowskiInner q q) p :=
    (contDiff_minkowskiInner_self (n := 1)).differentiable (by simp) p
  have hproj : ∀ α : Fin D, DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin D) ↦ q α) p :=
    fun α ↦ (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt
  have hlin : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin D) ↦
        ∑ α : Fin D, (minkowskiSign α * partialCoord α a x) * q α) p :=
    DifferentiableAt.fun_sum fun α _ ↦ (hproj α).const_mul _
  rw [heq, partialCoord_add μ ((hmink.const_mul _).fun_add hlin) (differentiableAt_const _),
    partialCoord_add μ (hmink.const_mul _) hlin, partialCoord_const_mul μ _ _ hmink,
    partialCoord_minkowskiInner_self, partialCoord_const, partialCoord_finset_sum]
  · have hterm : ∀ α : Fin D,
        partialCoord μ
          (fun q : EuclideanSpace ℝ (Fin D) ↦ (minkowskiSign α * partialCoord α a x) * q α) p =
          if μ = α then minkowskiSign α * partialCoord α a x else 0 := fun α ↦ by
      rw [partialCoord_const_mul μ _ _ (hproj α), partialCoord_coord μ α p]
      split_ifs <;> ring
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  · intro α _
    exact (hproj α).const_mul _

/-- Smoothness of `spacetimeDepLagrangian a σ c`: if `a` is `C^{n+1}` at `x`, then the Lagrangian
is `C^n` at `(x, u, p)`. -/
theorem contDiffAt_spacetimeDepLagrangian {n : ℕ∞} {a : EuclideanSpace ℝ (Fin D) → ℝ}
    (σ c : ℝ) {x : EuclideanSpace ℝ (Fin D)} {u : ℝ} {p : EuclideanSpace ℝ (Fin D)}
    (ha : ContDiffAt ℝ (n + 1) a x) :
    ContDiffAt ℝ n (spacetimeDepLagrangian a σ c) (x, u, p) := by
  rw [spacetimeDepLagrangian_def]
  have h1 : ContDiffAt ℝ n
      (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
        (1 / 2 : ℝ) * minkowskiInner z.2.2 z.2.2) (x, u, p) :=
    contDiffAt_const.mul
      ((contDiff_minkowskiInner_self (n := n)).contDiffAt.comp (x, u, p)
        (contDiffAt_snd.comp (x, u, p) contDiffAt_snd))
  have h2 : ContDiffAt ℝ n
      (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
        minkowskiInner (spacetimeGrad a z.1) z.2.2) (x, u, p) := by
    have hsum : (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
          minkowskiInner (spacetimeGrad a z.1) z.2.2) =
        fun z ↦ ∑ μ : Fin D, minkowskiSign μ * partialCoord μ a z.1 * z.2.2 μ := by
      funext z; simp [minkowskiInner_def]
    rw [hsum]
    refine ContDiffAt.sum fun μ _ ↦ ?_
    have hda : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
        partialCoord μ a z.1) (x, u, p) :=
      (contDiffAt_partialCoord ha μ).comp (x, u, p) contDiffAt_fst
    have hpμ : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
        z.2.2 μ) (x, u, p) :=
      (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).contDiff.contDiffAt.comp
        (x, u, p) (contDiffAt_snd.comp (x, u, p) contDiffAt_snd)
    exact (contDiffAt_const.mul hda).mul hpμ
  have hu : ContDiffAt ℝ n
      (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦ z.2.1) (x, u, p) :=
    contDiffAt_fst.comp (x, u, p) contDiffAt_snd
  have ha0 : ContDiffAt ℝ n
      (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦ a z.1) (x, u, p) :=
    (ha.of_le (by exact_mod_cast le_self_add)).comp (x, u, p) contDiffAt_fst
  have h3 : ContDiffAt ℝ n
      (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
        (1 / 2 : ℝ) * σ * z.2.1 ^ 2) (x, u, p) :=
    contDiffAt_const.mul (hu.pow 2)
  have h4 : ContDiffAt ℝ n
      (fun z : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
        σ * a z.1 * z.2.1) (x, u, p) :=
    (contDiffAt_const.mul ha0).mul hu
  exact (((h1.add h2).sub h3).sub h4).add contDiffAt_const

/-- Euler-Lagrange operator of the spacetime-dependent Lagrangian in terms of the shifted field
`A(y) = φ(y) + a(y)`: `EL(L, φ) = -(□A + σ A)`. -/
theorem eulerLagrangeOp_spacetimeDepLagrangian {a : EuclideanSpace ℝ (Fin D) → ℝ}
    (σ c : ℝ) {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (ha : ContDiffAt ℝ 2 a x) (hφ : ContDiffAt ℝ 2 φ x) :
    eulerLagrangeOp (spacetimeDepLagrangian a σ c) φ x =
      -(dalembertian (fun y ↦ φ y + a y) x + σ * (φ x + a x)) := by
  have ha1 : ContDiffAt ℝ 1 a x := ha.of_le (by norm_num)
  have hφ1 : ContDiffAt ℝ 1 φ x := hφ.of_le (by norm_num)
  have hmom_ev : momentumDensity (spacetimeDepLagrangian a σ c) φ =ᶠ[𝓝 x]
      fun y ↦ raiseIndex (spacetimeGrad (fun z ↦ φ z + a z) y) := by
    filter_upwards [ha1.eventually (by simp), hφ1.eventually (by simp)] with y hay hφy
    ext μ
    rw [momentumDensity_apply, lagrangianGradDeriv_spacetimeDepLagrangian, raiseIndex_apply,
      spacetimeGrad_apply, spacetimeGrad_apply,
      partialCoord_add μ (hφy.differentiableAt (by simp)) (hay.differentiableAt (by simp))]
  rw [eulerLagrangeOp_def, lagrangianFieldDeriv_spacetimeDepLagrangian,
    divVec_congr_eventuallyEq hmom_ev,
    ← dalembertian_eq_divVec_raiseIndex_spacetimeGrad (hφ.add ha)]
  ring

/-- Characterization of Euler-Lagrange solutions of the spacetime-dependent Lagrangian:
`□(φ + a) + σ (φ + a) = 0` on `Ω`. -/
theorem isEulerLagrangeSolOn_spacetimeDepLagrangian_iff {a : EuclideanSpace ℝ (Fin D) → ℝ}
    (σ c : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (ha : ∀ x ∈ Ω, ContDiffAt ℝ 2 a x) (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x) :
    IsEulerLagrangeSolOn (spacetimeDepLagrangian a σ c) Ω φ ↔
      ∀ x ∈ Ω, dalembertian (fun y ↦ φ y + a y) x + σ * (φ x + a x) = 0 := by
  rw [isEulerLagrangeSolOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  rw [eulerLagrangeOp_spacetimeDepLagrangian σ c (ha x hx) (hφ x hx), neg_eq_zero]

/-- For every nonzero `σ`, the spacetime-dependent Lagrangian `spacetimeDepLagrangian a σ c`
satisfies the proportional-derivative condition with constant `ρ = -σ⁻¹` along any differentiable
field `φ`. -/
theorem satisfiesProportionalDerivCondOn_spacetimeDep {a : EuclideanSpace ℝ (Fin D) → ℝ}
    {σ : ℝ} (c : ℝ) {W : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hσ : σ ≠ 0) (ha : ∀ x ∈ W, DifferentiableAt ℝ a x) (hφ : ∀ x ∈ W, DifferentiableAt ℝ φ x) :
    SatisfiesProportionalDerivCondOn (spacetimeDepLagrangian a σ c) (-σ⁻¹) W φ := by
  rw [satisfiesProportionalDerivCondOn_iff]
  intro x hx μ
  have hfun : (fun y ↦ lagrangianFieldDeriv (spacetimeDepLagrangian a σ c) y (φ y)
        (spacetimeGrad φ y)) = fun y ↦ -σ * (φ y + a y) := by
    funext y; exact lagrangianFieldDeriv_spacetimeDepLagrangian a σ c y (φ y) (spacetimeGrad φ y)
  rw [lagrangianGradDeriv_spacetimeDepLagrangian, spacetimeGrad_apply, hfun,
    partialCoord_const_mul μ (-σ) (fun y ↦ φ y + a y) ((hφ x hx).fun_add (ha x hx)),
    partialCoord_add μ (hφ x hx) (ha x hx), ← mul_assoc, minkowskiSign_mul_self, one_mul]
  field_simp [hσ]

/-- Explicit formula for `2 K^μ_ν` of the spacetime-dependent Lagrangian with `ρ = -σ⁻¹` in terms
of the shifted field `A(y) = φ(y) + a(y)`:
`2 K^μ_ν = 2 ∂^μ A ∂_ν A + δ^μ_ν (σ A² - ∂^α A ∂_α A)`. -/
theorem two_mul_proportionalDerivTensor_spacetimeDep {a : EuclideanSpace ℝ (Fin D) → ℝ}
    {σ : ℝ} (c : ℝ) {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hσ : σ ≠ 0) (ha : DifferentiableAt ℝ a x) (hφ : DifferentiableAt ℝ φ x) (μ ν : Fin D) :
    2 * proportionalDerivTensor (spacetimeDepLagrangian a σ c) (-σ⁻¹) φ x μ ν =
      2 * (minkowskiSign μ * partialCoord μ (fun y ↦ φ y + a y) x) *
          partialCoord ν (fun y ↦ φ y + a y) x +
        if μ = ν then
          σ * (φ x + a x) ^ 2 -
            minkowskiInner (spacetimeGrad (fun y ↦ φ y + a y) x)
              (spacetimeGrad (fun y ↦ φ y + a y) x)
        else 0 := by
  have hgrad : ∀ α : Fin D,
      lagrangianGradDeriv (spacetimeDepLagrangian a σ c) α x (φ x) (spacetimeGrad φ x) =
        minkowskiSign α * partialCoord α (fun y ↦ φ y + a y) x := fun α ↦ by
    rw [lagrangianGradDeriv_spacetimeDepLagrangian, spacetimeGrad_apply,
      partialCoord_add α hφ ha]
  have hsum :
      (∑ α : Fin D, minkowskiSign α *
          (minkowskiSign α * partialCoord α (fun y ↦ φ y + a y) x) ^ 2) =
        minkowskiInner (spacetimeGrad (fun y ↦ φ y + a y) x)
          (spacetimeGrad (fun y ↦ φ y + a y) x) := by
    rw [minkowskiInner_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [spacetimeGrad_apply, mul_pow, minkowskiSign_sq, one_mul]
    ring
  rw [proportionalDerivTensor_def, lagrangianFieldDeriv_spacetimeDepLagrangian, hgrad μ, hgrad ν]
  simp_rw [hgrad]
  rw [hsum]
  have hν : minkowskiSign ν * minkowskiSign ν = 1 := minkowskiSign_mul_self ν
  have hσ_term : -σ⁻¹ * (-σ * (φ x + a x)) ^ 2 = -(σ * (φ x + a x) ^ 2) := by
    field_simp [hσ]
  split_ifs with hμν
  · calc
      2 * (minkowskiSign μ * partialCoord μ (fun y ↦ φ y + a y) x *
            (minkowskiSign ν * (minkowskiSign ν * partialCoord ν (fun y ↦ φ y + a y) x)) -
          (1 / 2 : ℝ) * (-σ⁻¹ * (-σ * (φ x + a x)) ^ 2 +
            minkowskiInner (spacetimeGrad (fun y ↦ φ y + a y) x)
              (spacetimeGrad (fun y ↦ φ y + a y) x)))
        = 2 * (minkowskiSign μ * partialCoord μ (fun y ↦ φ y + a y) x) *
            ((minkowskiSign ν * minkowskiSign ν) * partialCoord ν (fun y ↦ φ y + a y) x) -
          (-σ⁻¹ * (-σ * (φ x + a x)) ^ 2 +
            minkowskiInner (spacetimeGrad (fun y ↦ φ y + a y) x)
              (spacetimeGrad (fun y ↦ φ y + a y) x)) := by ring
      _ = _ := by rw [hν, one_mul, hσ_term]; ring
  · calc
      2 * (minkowskiSign μ * partialCoord μ (fun y ↦ φ y + a y) x *
            (minkowskiSign ν * (minkowskiSign ν * partialCoord ν (fun y ↦ φ y + a y) x)) - 0)
        = 2 * (minkowskiSign μ * partialCoord μ (fun y ↦ φ y + a y) x) *
            ((minkowskiSign ν * minkowskiSign ν) * partialCoord ν (fun y ↦ φ y + a y) x) := by
          ring
      _ = _ := by rw [hν, one_mul, add_zero]

/-- Conservation of every column `K^μ_ν` of `proportionalDerivCurrent` for the spacetime-dependent
Lagrangian `spacetimeDepLagrangian a σ c` with `σ ≠ 0` along any `C³` Euler-Lagrange solution `φ`
on `Ω ⊆ W` (`W` open) with `a` of class `C⁴` on `W`. -/
theorem proportionalDerivCurrent_spacetimeDep_conserved {a : EuclideanSpace ℝ (Fin D) → ℝ}
    {σ : ℝ} (c : ℝ) {Ω W : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hσ : σ ≠ 0) (hW : IsOpen W) (hsub : Ω ⊆ W)
    (ha : ∀ x ∈ W, ContDiffAt ℝ 4 a x) (hφ : ∀ x ∈ W, ContDiffAt ℝ 3 φ x)
    (hsol : IsEulerLagrangeSolOn (spacetimeDepLagrangian a σ c) Ω φ) :
    ∀ ν : Fin D,
      IsConservedCurrentOn Ω
        (proportionalDerivCurrent (spacetimeDepLagrangian a σ c) (-σ⁻¹) φ ν) := by
  refine proportionalDerivCurrent_conserved hW hsub ?_ hφ ?_ hsol
  · intro x hx
    exact contDiffAt_spacetimeDepLagrangian (n := 3) σ c (ha x hx)
  · exact satisfiesProportionalDerivCondOn_spacetimeDep c hσ
      (fun x hx ↦ (ha x hx).differentiableAt (by simp))
      (fun x hx ↦ (hφ x hx).differentiableAt (by simp))

/-- Degeneracy-removal witness in four spacetime dimensions: for `σ = 1`, `c = 0`, `a(x) = x^0`,
and exact solution `φ(x) = cos(x^0) - x^0`, the Lagrangian `spacetimeDepLagrangian a 1 0` is not
spacetime-independent, every proportional-derivative current `K^μ_ν` (`ρ = -1`) is globally
conserved on `ℝ⁴`, while the canonical energy-momentum current `T^μ_0` is not conserved
(`div(T^·_0)(0) = 1 ≠ 0`). -/
theorem spacetimeDep_degeneracy_removal_witness :
    let a : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x 0
    let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.cos (x 0) - x 0
    ¬ IsSpacetimeIndependent (spacetimeDepLagrangian a 1 0) ∧
    (∀ x, ContDiffAt ℝ 4 a x) ∧
    (∀ x, ContDiffAt ℝ 3 φ x) ∧
    IsEulerLagrangeSolOn (spacetimeDepLagrangian a 1 0) Set.univ φ ∧
    (∀ ν : Fin 4,
      IsConservedCurrentOn Set.univ
        (proportionalDerivCurrent (spacetimeDepLagrangian a 1 0) (-1) φ ν)) ∧
    TauCeti.PDE.divVec (energyMomentumCurrent (spacetimeDepLagrangian a 1 0) φ 0) 0 = 1 ∧
    ¬ IsConservedCurrentOn Set.univ
        (energyMomentumCurrent (spacetimeDepLagrangian a 1 0) φ 0) := by
  intro a φ
  have ha_cd4 : ∀ x, ContDiffAt ℝ 4 a x := fun x ↦
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt
  have hφ_cd3 : ∀ x, ContDiffAt ℝ 3 φ x := fun x ↦
    contDiff_cos_coord0.contDiffAt.sub
      (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt
  have hnot_indep : ¬ IsSpacetimeIndependent (spacetimeDepLagrangian a 1 0) := by
    rw [isSpacetimeIndependent_iff]
    intro hindep
    have heq := hindep 0 (EuclideanSpace.single (0 : Fin 4) 1) 1 0
    simp only [spacetimeDepLagrangian_apply, minkowskiInner_zero_right, a] at heq
    simp at heq
    norm_num at heq
  have hsum_A : (fun y : EuclideanSpace ℝ (Fin 4) ↦ φ y + a y) = fun y ↦ Real.cos (y 0) := by
    funext y; dsimp only [φ, a]; ring
  have hsol : IsEulerLagrangeSolOn (spacetimeDepLagrangian a 1 0) Set.univ φ := by
    rw [isEulerLagrangeSolOn_spacetimeDepLagrangian_iff 1 0
      (fun x _ ↦ (ha_cd4 x).of_le (by norm_num))
      (fun x _ ↦ (hφ_cd3 x).of_le (by norm_num))]
    intro x _
    rw [hsum_A, dalembertian_cos_coord0]
    dsimp only [φ, a]
    ring
  have hKcons : ∀ ν : Fin 4,
      IsConservedCurrentOn Set.univ
        (proportionalDerivCurrent (spacetimeDepLagrangian a 1 0) (-1) φ ν) := by
    have h := proportionalDerivCurrent_spacetimeDep_conserved (a := a) (σ := 1) (c := 0)
      one_ne_zero isOpen_univ (Set.Subset.refl _) (fun x _ ↦ ha_cd4 x) (fun x _ ↦ hφ_cd3 x) hsol
    simpa only [inv_one] using h
  have hpc_a : ∀ (μ : Fin 4) (y : EuclideanSpace ℝ (Fin 4)),
      partialCoord μ a y = if μ = 0 then 1 else 0 := fun μ y ↦ partialCoord_coord μ 0 y
  have hpc_φ : ∀ (μ : Fin 4) (y : EuclideanSpace ℝ (Fin 4)),
      partialCoord μ φ y = if μ = 0 then -Real.sin (y 0) - 1 else 0 := fun μ y ↦ by
    have hcos_d : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (z 0)) y :=
      (contDiff_cos_coord0 (n := 1)).differentiable (by simp) y
    have ha_d : DifferentiableAt ℝ a y :=
      (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
    rw [partialCoord_sub μ hcos_d ha_d, partialCoord_cos_coord0, hpc_a]
    split_ifs <;> ring
  have hT0 : (fun y : EuclideanSpace ℝ (Fin 4) ↦
        energyMomentumCurrent (spacetimeDepLagrangian a 1 0) φ 0 y 0) =
      fun y ↦ 1 + Real.sin (y 0) - (1 / 2 : ℝ) * (y 0) ^ 2 := by
    funext y
    rw [energyMomentumCurrent_apply, energyMomentumTensor_def,
      lagrangianGradDeriv_spacetimeDepLagrangian, lagrangianEval_def,
      spacetimeDepLagrangian_apply, spacetimeGrad_apply]
    simp [minkowskiInner_def, hpc_φ, hpc_a, minkowskiSign_def, φ, a]
    have hsc : Real.sin (y 0) ^ 2 + Real.cos (y 0) ^ 2 = 1 := Real.sin_sq_add_cos_sq (y 0)
    ring_nf
    linarith [hsc]
  have hTi : ∀ μ : Fin 4, μ ≠ 0 →
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        energyMomentumCurrent (spacetimeDepLagrangian a 1 0) φ 0 y μ) = fun _ ↦ 0 := by
    intro μ hμ
    funext y
    rw [energyMomentumCurrent_apply, energyMomentumTensor_def,
      lagrangianGradDeriv_spacetimeDepLagrangian, spacetimeGrad_apply, hpc_φ, hpc_a]
    simp [hμ]
  have hp0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) 0 :=
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
  have hsin0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (y 0)) 0 :=
    Real.differentiableAt_sin.comp 0 hp0
  have hT_diff : DifferentiableAt ℝ
      (energyMomentumCurrent (spacetimeDepLagrangian a 1 0) φ 0) 0 :=
    differentiableAt_fin4_of_coords
      (by
        rw [hT0]
        exact ((differentiableAt_const (1 : ℝ)).fun_add hsin0).fun_sub
          ((hp0.fun_pow 2).const_mul (1 / 2 : ℝ)))
      (by rw [hTi 1 (by decide)]; exact differentiableAt_const (0 : ℝ))
      (by rw [hTi 2 (by decide)]; exact differentiableAt_const (0 : ℝ))
      (by rw [hTi 3 (by decide)]; exact differentiableAt_const (0 : ℝ))
  have hdiv :
      TauCeti.PDE.divVec (energyMomentumCurrent (spacetimeDepLagrangian a 1 0) φ 0) 0 = 1 := by
    rw [divVec_eq_sum_partialCoord hT_diff, Fin.sum_univ_four,
      hT0, hTi 1 (by decide), hTi 2 (by decide), hTi 3 (by decide),
      partialCoord_const, partialCoord_const, partialCoord_const,
      partialCoord_sub (0 : Fin 4) ((differentiableAt_const (1 : ℝ)).fun_add hsin0)
        ((hp0.fun_pow 2).const_mul (1 / 2 : ℝ)),
      partialCoord_add (0 : Fin 4) (differentiableAt_const (1 : ℝ)) hsin0,
      partialCoord_const, partialCoord_comp_real (0 : Fin 4) Real.differentiableAt_sin hp0,
      Real.deriv_sin, partialCoord_coord_self,
      partialCoord_const_mul (0 : Fin 4) (1 / 2 : ℝ) _ (hp0.fun_pow 2)]
    have hsq0 :
        partialCoord (0 : Fin 4) (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0) ^ 2) 0 = 0 := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0) ^ 2) = fun y ↦ y 0 * y 0 by
            funext y; ring,
        partialCoord_mul (0 : Fin 4) hp0 hp0]
      simp
    rw [hsq0]
    simp
  have hnot_cons :
      ¬ IsConservedCurrentOn Set.univ
          (energyMomentumCurrent (spacetimeDepLagrangian a 1 0) φ 0) := by
    intro hcons
    have h0 := (isConservedCurrentOn_iff _ _).mp hcons 0 (Set.mem_univ _)
    rw [hdiv] at h0
    norm_num at h0
  exact ⟨hnot_indep, ha_cd4, hφ_cd3, hsol, hKcons, hdiv, hnot_cons⟩

end SpacetimeDependent

end Papers.arxiv_2208_04442
