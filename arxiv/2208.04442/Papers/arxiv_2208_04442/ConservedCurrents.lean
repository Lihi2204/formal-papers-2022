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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Conserved Currents in Relativistic Scalar Field Theories

Derives conserved currents from the total divergence theorem for four classes of relativistic
scalar field Lagrangians: spacetime-independent theories (yielding the canonical energy-momentum
tensor), theories satisfying the proportional-derivative condition
`δL/δ(∂^μ φ) = ρ ∂_μ(δL/δφ)`, mixed spacetime-and-field shifts generating currents from the
energy-momentum tensor, and theories with finite invariances.

## Main declarations

* `Papers.arxiv_2208_04442.IsSpacetimeIndependent`,
  `Papers.arxiv_2208_04442.lagrangianCoordDeriv_eq_zero_of_isSpacetimeIndependent`
* `Papers.arxiv_2208_04442.energyMomentumTensor`,
  `Papers.arxiv_2208_04442.energyMomentumCurrent`,
  `Papers.arxiv_2208_04442.energyMomentumTensorUpper`,
  `Papers.arxiv_2208_04442.energyMomentumUpperCurrent`
* `Papers.arxiv_2208_04442.energyMomentumCurrent_conserved`,
  `Papers.arxiv_2208_04442.energyMomentumUpperCurrent_conserved`,
  `Papers.arxiv_2208_04442.energyMomentumTensorUpper_symm_of_grad_proportional`
* `Papers.arxiv_2208_04442.SatisfiesProportionalDerivCondOn`,
  `Papers.arxiv_2208_04442.proportionalDerivTensor`,
  `Papers.arxiv_2208_04442.proportionalDerivCurrent`,
  `Papers.arxiv_2208_04442.proportionalDerivTensorUpper`,
  `Papers.arxiv_2208_04442.proportionalDerivTensorUpper_symm`,
  `Papers.arxiv_2208_04442.proportionalDerivCurrent_conserved`
* `Papers.arxiv_2208_04442.mixedShiftCurrent`,
  `Papers.arxiv_2208_04442.mixedShiftCurrent_conserved`,
  `Papers.arxiv_2208_04442.energyMomentumGeneratedCurrent`,
  `Papers.arxiv_2208_04442.energyMomentumGeneratedCurrent_conserved`
* `Papers.arxiv_2208_04442.finiteInvarianceCurrent`,
  `Papers.arxiv_2208_04442.finiteInvarianceCurrent_conserved`,
  `Papers.arxiv_2208_04442.strictInvarianceCurrent_conserved`,
  `Papers.arxiv_2208_04442.finiteInvarianceCurrent_conserved_one`

## Source correspondence

* `manuscript.tex` (`arXiv:2208.04442v1`):
  - Subsection `\ref{sec:1}`, Theorem `\ref{teo:trasl}`, equation `\eqref{eq:T}`
    (`IsSpacetimeIndependent`, `energyMomentumTensor`, `energyMomentumCurrent`,
    `energyMomentumTensorUpper`, `energyMomentumUpperCurrent`, `energyMomentumCurrent_conserved`,
    `energyMomentumUpperCurrent_conserved`, `energyMomentumTensorUpper_symm_of_grad_proportional`)
  - Subsection `\ref{sec:2}`, Theorem `\ref{teo:ssf}`, equations `\eqref{eq:ssfcondition}`,
    `\eqref{eq:D}` (`SatisfiesProportionalDerivCondOn`, `proportionalDerivTensor`,
    `proportionalDerivCurrent`, `proportionalDerivTensorUpper`,
    `proportionalDerivTensorUpper_symm`, `proportionalDerivCurrent_conserved`)
  - Subsection `\ref{sec:3}`, Theorem `\ref{teo:ssf2}` and Corollary `\ref{teo:ssf3}`, equations
    `\eqref{eq:cond2d}`, `\eqref{eq:d}`, `\eqref{eq:cond2.1}`, `\eqref{eq:xx}` (repaired;
    `mixedShiftCurrent`, `mixedShiftCurrent_conserved`, `energyMomentumGeneratedCurrent`,
    `energyMomentumGeneratedCurrent_conserved`)
  - Subsection `\ref{sec:5}`, Theorem `\ref{teo:J}`, equations `\eqref{eq:lxcr}`, `\eqref{eq:lxc}`
    (repaired; `finiteInvarianceCurrent`, `finiteInvarianceCurrent_conserved`,
    `strictInvarianceCurrent_conserved`, `finiteInvarianceCurrent_conserved_one`)

## Formalization Notes

* Subsection `\ref{sec:3}` (Theorem `\ref{teo:ssf2}`, `\eqref{eq:cond2d}` and Corollary
  `\ref{teo:ssf3}`, `\eqref{eq:cond2.1}` in `arXiv:2208.04442v1`): the condition is written as
  `∂_ε L(x, φ_ε, ∂φ_ε)|_{ε=0}` with `φ_0 = 0`, whereas the proof evaluates the variation around
  `φ`, i.e. `∂_ε L(x, φ + φ_ε, ∂(φ + φ_ε))|_{ε=0}`. Both statements are formalized with the
  variation around `φ`.
* Subsection `\ref{sec:5}` (Theorem `\ref{teo:J}`, `\eqref{eq:lxc}` in `arXiv:2208.04442v1`):
  `∂_μ (ξ x^μ) = D ξ` in `D` spacetime dimensions rather than `ξ`. For `D ≠ 0`, the conserved
  current is `j^μ = (δL/δ(∂_μ φ))(∂Φ/∂ε|_{ε=0}) - (ξ / D) x^μ`, recovering `\eqref{eq:lxc}` for
  `D = 1` or `ξ = 0`.
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2208_04442

section Helpers

variable {D : ℕ}

private theorem divVec_congr_eventuallyEq
    {F G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (h : F =ᶠ[𝓝 x] G) :
    TauCeti.PDE.divVec F x = TauCeti.PDE.divVec G x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin D) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin D) ℝ), h.fderiv_eq]

private theorem differentiableAt_lagrangianEval {L : Lagrangian D}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hL : DifferentiableAt ℝ L (x, φ x, spacetimeGrad φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (lagrangianEval L φ) x := by
  have harg : DifferentiableAt ℝ (fun y ↦ (y, φ y, spacetimeGrad φ y)) x :=
    differentiableAt_id.prodMk ((hφ.differentiableAt (by simp)).prodMk
      (differentiableAt_spacetimeGrad hφ))
  have heq : lagrangianEval L φ = L ∘ fun y ↦ (y, φ y, spacetimeGrad φ y) := by
    funext y; exact lagrangianEval_def L φ y
  rw [heq]
  exact hL.comp x harg

private theorem hasDerivAt_spacetimeShiftFamily {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    {x : EuclideanSpace ℝ (Fin D)} (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun ε : ℝ ↦ spacetimeShiftFamily φ f ε x)
      (∑ μ : Fin D, f x μ * partialCoord μ φ x) 0 := by
  have harg : HasDerivAt (fun ε : ℝ ↦ x + ε • f x) (f x) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (f x))
  have hφ0 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • f x) := by
    simpa only [zero_smul, add_zero] using hφ.hasFDerivAt
  have hcomp : HasDerivAt (fun ε : ℝ ↦ spacetimeShiftFamily φ f ε x) (fderiv ℝ φ x (f x)) 0 := by
    have heq : (fun ε : ℝ ↦ spacetimeShiftFamily φ f ε x) = φ ∘ fun ε ↦ x + ε • f x := by
      funext ε; exact spacetimeShiftFamily_def φ f ε x
    rw [heq]
    exact hφ0.comp_hasDerivAt (0 : ℝ) harg
  simpa [fderiv_apply_eq_sum_partialCoord, smul_eq_mul] using hcomp

private theorem hasDerivAt_perturbed {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (0, x)) :
    HasDerivAt (fun ε : ℝ ↦ Φ ε x) (variationDeriv Φ x) 0 := by
  have hpair : HasDerivAt (fun ε : ℝ ↦ (ε, x))
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin D))) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).hasFDerivAt.prodMk
      (hasDerivAt_const (0 : ℝ) x).hasFDerivAt).hasDerivAt
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using h
  have hcomp : HasDerivAt (fun ε : ℝ ↦ Φ ε x)
      (fderiv ℝ (Function.uncurry Φ) (0, x) (1, 0)) 0 := by
    simpa [Function.comp_def] using hΦ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpair
  rwa [← variationDeriv_eq_fderiv hΦ] at hcomp

end Helpers

/-! ### Spacetime-Independent Theories and the Energy-Momentum Tensor -/

section SpacetimeIndependent

variable {D : ℕ}

/-- A Lagrangian density `L(x, u, p)` is spacetime-independent if it does not depend explicitly
on the spacetime coordinate `x`. -/
def IsSpacetimeIndependent (L : Lagrangian D) : Prop :=
  ∀ x₁ x₂ u p, L (x₁, u, p) = L (x₂, u, p)

theorem isSpacetimeIndependent_def (L : Lagrangian D) :
    IsSpacetimeIndependent L = ∀ x₁ x₂ u p, L (x₁, u, p) = L (x₂, u, p) := by
  rw [IsSpacetimeIndependent]

@[simp]
theorem isSpacetimeIndependent_iff (L : Lagrangian D) :
    IsSpacetimeIndependent L ↔ ∀ x₁ x₂ u p, L (x₁, u, p) = L (x₂, u, p) := by
  rw [isSpacetimeIndependent_def]

/-- For a spacetime-independent Lagrangian, every explicit coordinate partial derivative
`δL/δx^μ` vanishes identically. -/
theorem lagrangianCoordDeriv_eq_zero_of_isSpacetimeIndependent {L : Lagrangian D}
    (hL : IsSpacetimeIndependent L) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D))
    (u : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    lagrangianCoordDeriv L μ x u p = 0 := by
  rw [lagrangianCoordDeriv_def]
  have hconst : (fun y : EuclideanSpace ℝ (Fin D) ↦ L (y, u, p)) = fun _ ↦ L (x, u, p) := by
    funext y
    exact (isSpacetimeIndependent_iff L).mp hL y x u p
  rw [hconst, (hasFDerivAt_const (L (x, u, p)) x).fderiv]
  rfl

/-- Canonical mixed-index energy-momentum tensor
`T^μ_ν = (δL/δ(∂_μ φ)) ∂_ν φ - L δ^μ_ν`. -/
def energyMomentumTensor (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) : ℝ :=
  lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord ν φ x -
    if μ = ν then lagrangianEval L φ x else 0

theorem energyMomentumTensor_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) :
    energyMomentumTensor L φ x μ ν =
      lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord ν φ x -
        if μ = ν then lagrangianEval L φ x else 0 := by
  rw [energyMomentumTensor]

/-- The `ν`-th column vector field `x ↦ (T^0_ν(x), ..., T^{D-1}_ν(x))` of the canonical
energy-momentum tensor. -/
def energyMomentumCurrent (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ energyMomentumTensor L φ x μ ν)

theorem energyMomentumCurrent_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    energyMomentumCurrent L φ ν x =
      (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ energyMomentumTensor L φ x μ ν) := by
  rw [energyMomentumCurrent]

@[simp]
theorem energyMomentumCurrent_apply (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    energyMomentumCurrent L φ ν x μ = energyMomentumTensor L φ x μ ν := by
  rw [energyMomentumCurrent_def]
  rfl

/-- Contravariant energy-momentum tensor `T^{μν} = η^{νσ} T^μ_σ = η_{νν} T^μ_ν`. -/
def energyMomentumTensorUpper (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) : ℝ :=
  minkowskiSign ν * energyMomentumTensor L φ x μ ν

theorem energyMomentumTensorUpper_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) :
    energyMomentumTensorUpper L φ x μ ν = minkowskiSign ν * energyMomentumTensor L φ x μ ν := by
  rw [energyMomentumTensorUpper]

/-- The `ν`-th contravariant energy-momentum current `x ↦ (T^{0ν}(x), ..., T^{D-1,ν}(x))`. -/
def energyMomentumUpperCurrent (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ energyMomentumTensorUpper L φ x μ ν)

theorem energyMomentumUpperCurrent_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    energyMomentumUpperCurrent L φ ν x =
      (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ energyMomentumTensorUpper L φ x μ ν) := by
  rw [energyMomentumUpperCurrent]

@[simp]
theorem energyMomentumUpperCurrent_apply (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    energyMomentumUpperCurrent L φ ν x μ = energyMomentumTensorUpper L φ x μ ν := by
  rw [energyMomentumUpperCurrent_def]
  rfl

private theorem isConservedCurrentOn_spacetimeTranslation {L : Lagrangian D}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (a : EuclideanSpace ℝ (Fin D))
    (hL_indep : IsSpacetimeIndependent L)
    (hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn L Ω φ) :
    IsConservedCurrentOn Ω
      (noetherNonlocalCurrent L φ (spacetimeShiftFamily φ (fun _ ↦ a))
        (fun y ↦ lagrangianEval L φ y • a)) := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := spacetimeShiftFamily φ (fun _ ↦ a)
  let ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun y ↦ lagrangianEval L φ y • a
  have hΦ : ∀ x ∈ Ω, IsPerturbedFieldAt φ Φ x := fun x hx ↦
    isPerturbedFieldAt_spacetimeShiftFamily (hφ x hx) contDiffAt_const
  have hψ : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x := fun x hx ↦
    (differentiableAt_lagrangianEval ((hL x hx).differentiableAt (by simp))
      (hφ x hx)).smul_const a
  refine isConservedCurrentOn_of_totalDiv hL hΦ hψ hsol ?_
  rw [satisfiesTotalDivOn_iff]
  intro x hx
  rw [satisfiesTotalDivAt_iff]
  have hLdiff : DifferentiableAt ℝ L (x, φ x, spacetimeGrad φ x) :=
    (hL x hx).differentiableAt (by simp)
  have hφ1 : ContDiffAt ℝ 1 φ x := (hφ x hx).of_le (by norm_num)
  have hvar_ev : variationDeriv Φ =ᶠ[𝓝 x] fun y ↦ ∑ ν : Fin D, a ν * partialCoord ν φ y := by
    filter_upwards [hφ1.eventually (by simp)] with y hy
    exact variationDeriv_spacetimeShiftFamily (hy.differentiableAt (by simp))
  have hvar_x : variationDeriv Φ x = ∑ ν : Fin D, a ν * partialCoord ν φ x :=
    hvar_ev.self_of_nhds
  have hpc_var : ∀ μ : Fin D,
      partialCoord μ (variationDeriv Φ) x =
        ∑ ν : Fin D, a ν * partialCoord ν (partialCoord μ φ) x := fun μ ↦ by
    rw [partialCoord_congr_eventuallyEq μ hvar_ev, partialCoord_finset_sum]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [partialCoord_const_mul μ (a ν) (partialCoord ν φ)
            (differentiableAt_partialCoord (hφ x hx) ν),
          partialCoord_comm (hφ x hx) μ ν]
    · intro ν _
      exact (differentiableAt_partialCoord (hφ x hx) ν).const_mul (a ν)
  have hdiv : TauCeti.PDE.divVec ψ x =
      ∑ ν : Fin D, a ν * partialCoord ν (lagrangianEval L φ) x := by
    rw [divVec_eq_sum_partialCoord (hψ x hx)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hcomp : (fun y ↦ ψ y ν) = fun y ↦ a ν * lagrangianEval L φ y := by
      funext y
      simp [ψ, PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hcomp, partialCoord_const_mul ν (a ν) (lagrangianEval L φ)
      (differentiableAt_lagrangianEval hLdiff (hφ x hx))]
  rw [lagrangianVariationDeriv_eq_chain hLdiff (hΦ x hx), hvar_x, hdiv]
  simp_rw [hpc_var, partialCoord_lagrangianEval _ hLdiff (hφ x hx),
    lagrangianCoordDeriv_eq_zero_of_isSpacetimeIndependent hL_indep, zero_add]
  simp only [Finset.mul_sum, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    ring

/-- **Conservation of the Canonical Energy-Momentum Tensor**: along any `C²` Euler-Lagrange
solution `φ` for a spacetime-independent `C²` Lagrangian `L`, every column `T^μ_ν` of the
energy-momentum tensor is a conserved current on `Ω`. -/
theorem energyMomentumCurrent_conserved {L : Lagrangian D}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL_indep : IsSpacetimeIndependent L)
    (hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn L Ω φ) :
    ∀ ν : Fin D, IsConservedCurrentOn Ω (energyMomentumCurrent L φ ν) := by
  intro ν
  let a : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ν (1 : ℝ)
  have hcons := isConservedCurrentOn_spacetimeTranslation a hL_indep hL hφ hsol
  rw [isConservedCurrentOn_iff] at hcons ⊢
  intro x hx
  have hφ1 : ContDiffAt ℝ 1 φ x := (hφ x hx).of_le (by norm_num)
  have heq : energyMomentumCurrent L φ ν =ᶠ[𝓝 x]
      noetherNonlocalCurrent L φ (spacetimeShiftFamily φ (fun _ ↦ a))
        (fun y ↦ lagrangianEval L φ y • a) := by
    filter_upwards [hφ1.eventually (by simp)] with y hy
    ext μ
    rw [energyMomentumCurrent_apply, energyMomentumTensor_def, noetherNonlocalCurrent_apply,
      variationDeriv_spacetimeShiftFamily (hy.differentiableAt (by simp))]
    have hsum : ∑ α : Fin D, a α * partialCoord α φ y = partialCoord ν φ y := by
      rw [Finset.sum_eq_single ν]
      · simp [a]
      · intro α _ hα; simp [a, hα]
      · intro hmem; exact (hmem (Finset.mem_univ ν)).elim
    have ha_mu : (lagrangianEval L φ y • a) μ = if μ = ν then lagrangianEval L φ y else 0 := by
      split_ifs with h
      · subst h; simp [a]
      · simp [a, h]
    rw [hsum, ha_mu]
  rw [divVec_congr_eventuallyEq heq]
  exact hcons x hx

/-- Conservation of the contravariant energy-momentum currents `T^{μν} = η^{νσ} T^μ_σ` along any
`C²` Euler-Lagrange solution of a spacetime-independent `C²` Lagrangian. -/
theorem energyMomentumUpperCurrent_conserved {L : Lagrangian D}
    {Ω : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hL_indep : IsSpacetimeIndependent L)
    (hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hsol : IsEulerLagrangeSolOn L Ω φ) :
    ∀ ν : Fin D, IsConservedCurrentOn Ω (energyMomentumUpperCurrent L φ ν) := by
  intro ν
  let a : EuclideanSpace ℝ (Fin D) := minkowskiSign ν • EuclideanSpace.single ν (1 : ℝ)
  have hcons := isConservedCurrentOn_spacetimeTranslation a hL_indep hL hφ hsol
  rw [isConservedCurrentOn_iff] at hcons ⊢
  intro x hx
  have hφ1 : ContDiffAt ℝ 1 φ x := (hφ x hx).of_le (by norm_num)
  have heq : energyMomentumUpperCurrent L φ ν =ᶠ[𝓝 x]
      noetherNonlocalCurrent L φ (spacetimeShiftFamily φ (fun _ ↦ a))
        (fun y ↦ lagrangianEval L φ y • a) := by
    filter_upwards [hφ1.eventually (by simp)] with y hy
    ext μ
    rw [energyMomentumUpperCurrent_apply, energyMomentumTensorUpper_def, energyMomentumTensor_def,
      noetherNonlocalCurrent_apply,
      variationDeriv_spacetimeShiftFamily (hy.differentiableAt (by simp))]
    have hsum : ∑ α : Fin D, a α * partialCoord α φ y = minkowskiSign ν * partialCoord ν φ y := by
      rw [Finset.sum_eq_single ν]
      · simp [a]
      · intro α _ hα; simp [a, hα]
      · intro hmem; exact (hmem (Finset.mem_univ ν)).elim
    have ha_mu : (lagrangianEval L φ y • a) μ =
        minkowskiSign ν * if μ = ν then lagrangianEval L φ y else 0 := by
      split_ifs with h
      · subst h; simp [a, mul_comm]
      · simp [a, h]
    rw [hsum, ha_mu]
    ring
  rw [divVec_congr_eventuallyEq heq]
  exact hcons x hx

/-- Symmetry of the contravariant energy-momentum tensor `T^{μν} = T^{νμ}` whenever the canonical
momentum is proportional to the contravariant gradient `∂^α φ` (as holds for all Lorentz-invariant
first-order scalar Lagrangians); in particular `T^{μν} = η^{μσ} T^ν_σ`. -/
theorem energyMomentumTensorUpper_symm_of_grad_proportional {L : Lagrangian D}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hprop : ∃ c : ℝ, ∀ α : Fin D,
      lagrangianGradDeriv L α x (φ x) (spacetimeGrad φ x) =
        c * minkowskiSign α * partialCoord α φ x)
    (μ ν : Fin D) :
    energyMomentumTensorUpper L φ x μ ν = energyMomentumTensorUpper L φ x ν μ := by
  rcases hprop with ⟨c, hc⟩
  rw [energyMomentumTensorUpper_def, energyMomentumTensorUpper_def,
    energyMomentumTensor_def, energyMomentumTensor_def, hc μ, hc ν]
  split_ifs with h1 h2
  · subst h1; ring
  · exact (h2 h1.symm).elim
  · exact (h1 (Eq.symm ‹ν = μ›)).elim
  · ring

end SpacetimeIndependent

/-! ### Theories with Proportional Variational Derivatives -/

section ProportionalDerivative

variable {D : ℕ}

/-- Proportional-derivative condition `δL/δ(∂^μ φ) = ρ ∂_μ(δL/δφ)` on a spacetime region `W`. -/
def SatisfiesProportionalDerivCondOn (L : Lagrangian D) (ρ : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin D))) (φ : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ∀ x ∈ W, ∀ μ : Fin D,
    minkowskiSign μ * lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) =
      ρ * partialCoord μ (fun y ↦ lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y)) x

theorem satisfiesProportionalDerivCondOn_def (L : Lagrangian D) (ρ : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin D))) (φ : EuclideanSpace ℝ (Fin D) → ℝ) :
    SatisfiesProportionalDerivCondOn L ρ W φ =
      ∀ x ∈ W, ∀ μ : Fin D,
        minkowskiSign μ * lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) =
          ρ * partialCoord μ (fun y ↦ lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y)) x := by
  rw [SatisfiesProportionalDerivCondOn]

@[simp]
theorem satisfiesProportionalDerivCondOn_iff (L : Lagrangian D) (ρ : ℝ)
    (W : Set (EuclideanSpace ℝ (Fin D))) (φ : EuclideanSpace ℝ (Fin D) → ℝ) :
    SatisfiesProportionalDerivCondOn L ρ W φ ↔
      ∀ x ∈ W, ∀ μ : Fin D,
        minkowskiSign μ * lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) =
          ρ * partialCoord μ (fun y ↦ lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y)) x := by
  rw [satisfiesProportionalDerivCondOn_def]

/-- Mixed-index conserved tensor `K^μ_ν` associated to a Lagrangian satisfying the
proportional-derivative condition with constant `ρ`. -/
def proportionalDerivTensor (L : Lagrangian D) (ρ : ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) : ℝ :=
  lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
      (minkowskiSign ν * lagrangianGradDeriv L ν x (φ x) (spacetimeGrad φ x)) -
    if μ = ν then
      (1 / 2 : ℝ) *
        (ρ * lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) ^ 2 +
          ∑ α : Fin D,
            minkowskiSign α * lagrangianGradDeriv L α x (φ x) (spacetimeGrad φ x) ^ 2)
    else 0

theorem proportionalDerivTensor_def (L : Lagrangian D) (ρ : ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) :
    proportionalDerivTensor L ρ φ x μ ν =
      lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
          (minkowskiSign ν * lagrangianGradDeriv L ν x (φ x) (spacetimeGrad φ x)) -
        if μ = ν then
          (1 / 2 : ℝ) *
            (ρ * lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) ^ 2 +
              ∑ α : Fin D,
                minkowskiSign α * lagrangianGradDeriv L α x (φ x) (spacetimeGrad φ x) ^ 2)
        else 0 := by
  rw [proportionalDerivTensor]

/-- The `ν`-th conserved current vector field `x ↦ (K^0_ν(x), ..., K^{D-1}_ν(x))`. -/
def proportionalDerivCurrent (L : Lagrangian D) (ρ : ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ proportionalDerivTensor L ρ φ x μ ν)

theorem proportionalDerivCurrent_def (L : Lagrangian D) (ρ : ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    proportionalDerivCurrent L ρ φ ν x =
      (EuclideanSpace.equiv (Fin D) ℝ).symm (fun μ ↦ proportionalDerivTensor L ρ φ x μ ν) := by
  rw [proportionalDerivCurrent]

@[simp]
theorem proportionalDerivCurrent_apply (L : Lagrangian D) (ρ : ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    proportionalDerivCurrent L ρ φ ν x μ = proportionalDerivTensor L ρ φ x μ ν := by
  rw [proportionalDerivCurrent_def]
  rfl

/-- Contravariant tensor `K^{μν} = η^{νσ} K^μ_σ = η_{νν} K^μ_ν`. -/
def proportionalDerivTensorUpper (L : Lagrangian D) (ρ : ℝ) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) : ℝ :=
  minkowskiSign ν * proportionalDerivTensor L ρ φ x μ ν

theorem proportionalDerivTensorUpper_def (L : Lagrangian D) (ρ : ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) :
    proportionalDerivTensorUpper L ρ φ x μ ν =
      minkowskiSign ν * proportionalDerivTensor L ρ φ x μ ν := by
  rw [proportionalDerivTensorUpper]

/-- Unconditional symmetry of the contravariant tensor `K^{μν} = K^{νμ}`. -/
theorem proportionalDerivTensorUpper_symm (L : Lagrangian D) (ρ : ℝ)
    (φ : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (μ ν : Fin D) :
    proportionalDerivTensorUpper L ρ φ x μ ν = proportionalDerivTensorUpper L ρ φ x ν μ := by
  rw [proportionalDerivTensorUpper_def, proportionalDerivTensorUpper_def,
    proportionalDerivTensor_def, proportionalDerivTensor_def]
  have hμ := minkowskiSign_mul_self μ
  have hν := minkowskiSign_mul_self ν
  split_ifs with h1 h2
  · subst h1; ring
  · exact (h2 h1.symm).elim
  · exact (h1 (Eq.symm ‹ν = μ›)).elim
  · calc
      minkowskiSign ν *
          (lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
            (minkowskiSign ν * lagrangianGradDeriv L ν x (φ x) (spacetimeGrad φ x)) - 0)
        = (minkowskiSign ν * minkowskiSign ν) *
            (lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
              lagrangianGradDeriv L ν x (φ x) (spacetimeGrad φ x)) := by ring
      _ = (minkowskiSign μ * minkowskiSign μ) *
            (lagrangianGradDeriv L ν x (φ x) (spacetimeGrad φ x) *
              lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x)) := by
            rw [hν, hμ]; ring
      _ = minkowskiSign μ *
          (lagrangianGradDeriv L ν x (φ x) (spacetimeGrad φ x) *
            (minkowskiSign μ * lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x)) - 0) := by
            ring

private theorem isConservedCurrentOn_proportionalDeriv_vec {L : Lagrangian D} {ρ : ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (b : EuclideanSpace ℝ (Fin D))
    (hW : IsOpen W) (hsub : Ω ⊆ W)
    (hL : ∀ x ∈ W, ContDiffAt ℝ 3 L (x, φ x, spacetimeGrad φ x))
    (hφ : ∀ x ∈ W, ContDiffAt ℝ 3 φ x)
    (hcond : SatisfiesProportionalDerivCondOn L ρ W φ)
    (hsol : IsEulerLagrangeSolOn L Ω φ) :
    IsConservedCurrentOn Ω
      (noetherNonlocalCurrent L φ
        (internalShiftFamily φ fun y ↦
          ∑ ν : Fin D, b ν * (minkowskiSign ν *
            lagrangianGradDeriv L ν y (φ y) (spacetimeGrad φ y)))
        (fun y ↦
          ((1 / 2 : ℝ) *
            (ρ * lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y) ^ 2 +
              ∑ α : Fin D,
                minkowskiSign α * lagrangianGradDeriv L α y (φ y) (spacetimeGrad φ y) ^ 2)) •
            b)) := by
  let A : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun y ↦ lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y)
  let B : Fin D → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun μ y ↦ lagrangianGradDeriv L μ y (φ y) (spacetimeGrad φ y)
  let g : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun y ↦ ∑ ν : Fin D, b ν * (minkowskiSign ν * B ν y)
  let S : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * (ρ * A y ^ 2 + ∑ α : Fin D, minkowskiSign α * B α y ^ 2)
  let Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := internalShiftFamily φ g
  let ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := fun y ↦ S y • b
  have hA_cd : ∀ x ∈ W, ContDiffAt ℝ 2 A x := fun x hx ↦ by
    have harg : ContDiffAt ℝ 2 (fun y ↦ (y, φ y, spacetimeGrad φ y)) x :=
      contDiffAt_id.prodMk (((hφ x hx).of_le (by norm_num)).prodMk
        (contDiffAt_spacetimeGrad (n := 2) (hφ x hx)))
    have hfield : ContDiffAt ℝ 2
        (fun w : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) ↦
          lagrangianFieldDeriv L w.1 w.2.1 w.2.2) (x, φ x, spacetimeGrad φ x) :=
      contDiffAt_lagrangianFieldDeriv (n := 2) (hL x hx)
    exact hfield.comp x harg
  have hB_cd : ∀ x ∈ W, ∀ μ : Fin D, ContDiffAt ℝ 2 (B μ) x := fun x hx μ ↦ by
    have hmom : ContDiffAt ℝ 2 (momentumDensity L φ) x :=
      contDiffAt_momentumDensity (n := 2) (hL x hx) (hφ x hx)
    have hproj : ContDiffAt ℝ 2 (fun y ↦ momentumDensity L φ y μ) x :=
      (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hmom
    have heq : B μ = fun y ↦ momentumDensity L φ y μ := by
      funext y; exact (momentumDensity_apply L φ y μ).symm
    rwa [heq]
  have hΦ : ∀ x ∈ Ω, IsPerturbedFieldAt φ Φ x := fun x hx ↦ by
    have hxW : x ∈ W := hsub hx
    have hg_cd : ContDiffAt ℝ 2 g x :=
      ContDiffAt.sum fun ν _ ↦ contDiffAt_const.mul (contDiffAt_const.mul (hB_cd x hxW ν))
    exact isPerturbedFieldAt_internalShiftFamily ((hφ x hxW).of_le (by norm_num)) hg_cd
  have hS_diff : ∀ x ∈ W, DifferentiableAt ℝ S x := fun x hx ↦ by
    have hA1 : DifferentiableAt ℝ A x := (hA_cd x hx).differentiableAt (by simp)
    have hB1 : ∀ α : Fin D, DifferentiableAt ℝ (B α) x := fun α ↦
      (hB_cd x hx α).differentiableAt (by simp)
    refine (((hA1.pow 2).const_mul ρ).add ?_).const_mul (1 / 2 : ℝ)
    exact DifferentiableAt.fun_sum fun α _ ↦ ((hB1 α).pow 2).const_mul (minkowskiSign α)
  have hψ : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x := fun x hx ↦
    (hS_diff x (hsub hx)).smul_const b
  have hL2 : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x) := fun x hx ↦
    (hL x (hsub hx)).of_le (by norm_num)
  refine isConservedCurrentOn_of_totalDiv hL2 hΦ hψ hsol ?_
  rw [satisfiesTotalDivOn_iff]
  intro x hx
  rw [satisfiesTotalDivAt_iff]
  have hxW : x ∈ W := hsub hx
  have hcond' := (satisfiesProportionalDerivCondOn_iff L ρ W φ).mp hcond
  have hA2 : ContDiffAt ℝ 2 A x := hA_cd x hxW
  have hA1 : DifferentiableAt ℝ A x := hA2.differentiableAt (by simp)
  have hB1 : ∀ α : Fin D, DifferentiableAt ℝ (B α) x := fun α ↦
    (hB_cd x hxW α).differentiableAt (by simp)
  have hB_symm : ∀ α ν : Fin D,
      partialCoord α (fun y ↦ minkowskiSign ν * B ν y) x =
        partialCoord ν (fun y ↦ minkowskiSign α * B α y) x := fun α ν ↦ by
    have hevν : (fun y ↦ minkowskiSign ν * B ν y) =ᶠ[𝓝 x]
        fun y ↦ ρ * partialCoord ν A y := by
      filter_upwards [hW.mem_nhds hxW] with y hy
      exact hcond' y hy ν
    have hevα : (fun y ↦ minkowskiSign α * B α y) =ᶠ[𝓝 x]
        fun y ↦ ρ * partialCoord α A y := by
      filter_upwards [hW.mem_nhds hxW] with y hy
      exact hcond' y hy α
    rw [partialCoord_congr_eventuallyEq α hevν, partialCoord_congr_eventuallyEq ν hevα,
      partialCoord_const_mul α ρ (partialCoord ν A) (differentiableAt_partialCoord hA2 ν),
      partialCoord_const_mul ν ρ (partialCoord α A) (differentiableAt_partialCoord hA2 α),
      partialCoord_comm hA2 α ν]
  have hvar_eq : variationDeriv Φ = g := by
    funext y; exact variationDeriv_internalShiftFamily φ g y
  have hpc_g : ∀ α : Fin D,
      partialCoord α g x = ∑ ν : Fin D, b ν * (minkowskiSign α * partialCoord ν (B α) x) :=
    fun α ↦ by
      rw [partialCoord_finset_sum]
      · refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [partialCoord_const_mul α (b ν) (fun y ↦ minkowskiSign ν * B ν y)
          ((hB1 ν).const_mul (minkowskiSign ν)), hB_symm α ν,
          partialCoord_const_mul ν (minkowskiSign α) (B α) (hB1 α)]
      · intro ν _
        exact ((hB1 ν).const_mul (minkowskiSign ν)).const_mul (b ν)
  have hpc_S : ∀ ν : Fin D,
      partialCoord ν S x =
        ρ * (A x * partialCoord ν A x) +
          ∑ α : Fin D, minkowskiSign α * (B α x * partialCoord ν (B α) x) := fun ν ↦ by
    have hsqA : partialCoord ν (fun y ↦ A y ^ 2) x = 2 * A x * partialCoord ν A x := by
      have heq : (fun y ↦ A y ^ 2) = fun y ↦ A y * A y := by funext y; ring
      rw [heq, partialCoord_mul ν hA1 hA1]
      ring
    have hsqB : ∀ α : Fin D,
        partialCoord ν (fun y ↦ B α y ^ 2) x = 2 * B α x * partialCoord ν (B α) x := fun α ↦ by
      have heq : (fun y ↦ B α y ^ 2) = fun y ↦ B α y * B α y := by funext y; ring
      rw [heq, partialCoord_mul ν (hB1 α) (hB1 α)]
      ring
    have hA_sq : DifferentiableAt ℝ (fun y ↦ A y ^ 2) x := hA1.pow 2
    have hB_sq : ∀ α : Fin D, DifferentiableAt ℝ (fun y ↦ B α y ^ 2) x := fun α ↦ (hB1 α).pow 2
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ α : Fin D, minkowskiSign α * B α y ^ 2) x :=
      DifferentiableAt.fun_sum fun α _ ↦ (hB_sq α).const_mul (minkowskiSign α)
    dsimp only [S]
    rw [partialCoord_const_mul ν (1 / 2 : ℝ)
          (fun y ↦ ρ * A y ^ 2 + ∑ α : Fin D, minkowskiSign α * B α y ^ 2)
          ((hA_sq.const_mul ρ).add hsum_diff),
      partialCoord_add ν (hA_sq.const_mul ρ) hsum_diff,
      partialCoord_const_mul ν ρ (fun y ↦ A y ^ 2) hA_sq, hsqA, partialCoord_finset_sum]
    · have hterm : ∀ α : Fin D,
          (1 / 2 : ℝ) * partialCoord ν (fun y ↦ minkowskiSign α * B α y ^ 2) x =
            minkowskiSign α * (B α x * partialCoord ν (B α) x) := fun α ↦ by
        rw [partialCoord_const_mul ν (minkowskiSign α) _ (hB_sq α), hsqB α]
        ring
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun α _ ↦ hterm α
    · intro α _
      exact (hB_sq α).const_mul (minkowskiSign α)
  have hdiv : TauCeti.PDE.divVec ψ x = ∑ ν : Fin D, b ν * partialCoord ν S x := by
    rw [divVec_eq_sum_partialCoord (hψ x hx)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hcomp : (fun y ↦ ψ y ν) = fun y ↦ b ν * S y := by
      funext y
      simp [ψ, PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hcomp, partialCoord_const_mul ν (b ν) S (hS_diff x hxW)]
  rw [lagrangianVariationDeriv_eq_chain ((hL2 x hx).differentiableAt (by simp)) (hΦ x hx),
    hvar_eq, hdiv]
  simp_rw [hpc_g, hpc_S]
  have hcond_x : ∀ ν : Fin D, minkowskiSign ν * B ν x = ρ * partialCoord ν A x :=
    fun ν ↦ hcond' x hxW ν
  change A x * (∑ ν : Fin D, b ν * (minkowskiSign ν * B ν x)) +
      ∑ α : Fin D, B α x * (∑ ν : Fin D, b ν * (minkowskiSign α * partialCoord ν (B α) x)) =
    ∑ ν : Fin D, b ν *
      (ρ * (A x * partialCoord ν A x) +
        ∑ α : Fin D, minkowskiSign α * (B α x * partialCoord ν (B α) x))
  simp_rw [hcond_x]
  simp only [Finset.mul_sum, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    ring

/-- **Conservation of the Proportional-Derivative Current**: if a `C³` Lagrangian `L` and `C³`
Euler-Lagrange solution `φ` satisfy `δL/δ(∂^μ φ) = ρ ∂_μ(δL/δφ)` on an open neighborhood `W` of
`Ω`, then every column `K^μ_ν` of the tensor `proportionalDerivTensor` is a conserved current
on `Ω`. -/
theorem proportionalDerivCurrent_conserved {L : Lagrangian D} {ρ : ℝ}
    {Ω W : Set (EuclideanSpace ℝ (Fin D))} {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hW : IsOpen W) (hsub : Ω ⊆ W)
    (hL : ∀ x ∈ W, ContDiffAt ℝ 3 L (x, φ x, spacetimeGrad φ x))
    (hφ : ∀ x ∈ W, ContDiffAt ℝ 3 φ x)
    (hcond : SatisfiesProportionalDerivCondOn L ρ W φ)
    (hsol : IsEulerLagrangeSolOn L Ω φ) :
    ∀ ν : Fin D, IsConservedCurrentOn Ω (proportionalDerivCurrent L ρ φ ν) := by
  intro ν
  let b : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ν (1 : ℝ)
  have hcons := isConservedCurrentOn_proportionalDeriv_vec b hW hsub hL hφ hcond hsol
  have heq : proportionalDerivCurrent L ρ φ ν =
      noetherNonlocalCurrent L φ
        (internalShiftFamily φ fun y ↦
          ∑ α : Fin D, b α * (minkowskiSign α *
            lagrangianGradDeriv L α y (φ y) (spacetimeGrad φ y)))
        (fun y ↦
          ((1 / 2 : ℝ) *
            (ρ * lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y) ^ 2 +
              ∑ α : Fin D,
                minkowskiSign α * lagrangianGradDeriv L α y (φ y) (spacetimeGrad φ y) ^ 2)) •
            b) := by
    funext y
    ext μ
    rw [proportionalDerivCurrent_apply, proportionalDerivTensor_def, noetherNonlocalCurrent_apply,
      variationDeriv_internalShiftFamily]
    have hsum :
        (∑ α : Fin D, b α * (minkowskiSign α *
          lagrangianGradDeriv L α y (φ y) (spacetimeGrad φ y))) =
        minkowskiSign ν * lagrangianGradDeriv L ν y (φ y) (spacetimeGrad φ y) := by
      rw [Finset.sum_eq_single ν]
      · simp [b]
      · intro α _ hα; simp [b, hα]
      · intro hmem; exact (hmem (Finset.mem_univ ν)).elim
    have hb_mu :
        (((1 / 2 : ℝ) *
          (ρ * lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y) ^ 2 +
            ∑ α : Fin D,
              minkowskiSign α * lagrangianGradDeriv L α y (φ y) (spacetimeGrad φ y) ^ 2)) • b) μ =
        if μ = ν then
          (1 / 2 : ℝ) *
            (ρ * lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y) ^ 2 +
              ∑ α : Fin D,
                minkowskiSign α * lagrangianGradDeriv L α y (φ y) (spacetimeGrad φ y) ^ 2)
        else 0 := by
      split_ifs with h
      · subst h; simp [b]
      · simp [b, h]
    rw [hsum, hb_mu]
  rwa [heq]

end ProportionalDerivative

/-! ### Currents Generated by the Energy-Momentum Tensor -/

section EnergyMomentumGenerated

variable {D : ℕ}

/-- Conserved current candidate for a mixed spacetime-and-field shift
`Φ ε x = φ (x + ε • f x) + Ψ ε x` with explicit coordinate-derivative potential `ϑ`. -/
def mixedShiftCurrent (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ϑ : EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Ψ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
    (∑ α : Fin D,
      (lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord α φ x -
        if μ = α then lagrangianEval L φ x - ϑ x else 0) * f x α) +
      lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * variationDeriv Ψ x

theorem mixedShiftCurrent_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ϑ : EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Ψ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    mixedShiftCurrent L φ ϑ f Ψ x =
      (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
        (∑ α : Fin D,
          (lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord α φ x -
            if μ = α then lagrangianEval L φ x - ϑ x else 0) * f x α) +
          lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * variationDeriv Ψ x := by
  rw [mixedShiftCurrent]

@[simp]
theorem mixedShiftCurrent_apply (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (ϑ : EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Ψ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    mixedShiftCurrent L φ ϑ f Ψ x μ =
      (∑ α : Fin D,
        (lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord α φ x -
          if μ = α then lagrangianEval L φ x - ϑ x else 0) * f x α) +
        lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * variationDeriv Ψ x := by
  rw [mixedShiftCurrent_def]
  rfl

/-- **Mixed-Shift Conserved Current Theorem**: if `δL/δx^μ = ∂_μ ϑ` along `φ` and the
auxiliary variation `ε ↦ φ + Ψ ε` satisfies the energy-momentum divergence matching condition on
`Ω`, then `mixedShiftCurrent L φ ϑ f Ψ` is a conserved current on `Ω` for any Euler-Lagrange
solution `φ`. -/
theorem mixedShiftCurrent_conserved {L : Lagrangian D}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {φ ϑ : EuclideanSpace ℝ (Fin D) → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Ψ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hΨ : ∀ x ∈ Ω, IsPerturbedFieldAt (fun _ ↦ 0) Ψ x)
    (hf : ∀ x ∈ Ω, ContDiffAt ℝ 2 f x)
    (hϑ : ∀ x ∈ Ω, DifferentiableAt ℝ ϑ x)
    (hcoord : ∀ x ∈ Ω, ∀ μ : Fin D,
      lagrangianCoordDeriv L μ x (φ x) (spacetimeGrad φ x) = partialCoord μ ϑ x)
    (hcond : ∀ x ∈ Ω,
      lagrangianVariationDeriv L (fun ε y ↦ φ y + Ψ ε y) x =
        -∑ μ : Fin D, ∑ α : Fin D,
          (lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord α φ x -
            if μ = α then lagrangianEval L φ x - ϑ x else 0) *
            partialCoord μ (fun y ↦ f y α) x)
    (hsol : IsEulerLagrangeSolOn L Ω φ) :
    IsConservedCurrentOn Ω (mixedShiftCurrent L φ ϑ f Ψ) := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun ε y ↦ spacetimeShiftFamily φ f ε y + Ψ ε y
  let ΦΨ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ := fun ε y ↦ φ y + Ψ ε y
  let ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun y ↦ (lagrangianEval L φ y - ϑ y) • f y
  have hΦ : ∀ x ∈ Ω, IsPerturbedFieldAt φ Φ x := fun x hx ↦ by
    have hshift := (isPerturbedFieldAt_iff _ _ _).mp
      (isPerturbedFieldAt_spacetimeShiftFamily (hφ x hx) (hf x hx))
    have hΨx := (isPerturbedFieldAt_iff _ _ _).mp (hΨ x hx)
    rw [isPerturbedFieldAt_iff]
    refine ⟨?_, ?_⟩
    · have heq : Function.uncurry Φ =
          fun z : ℝ × EuclideanSpace ℝ (Fin D) ↦
            Function.uncurry (spacetimeShiftFamily φ f) z + Function.uncurry Ψ z := by
        funext ⟨ε, y⟩; rfl
      rw [heq]
      exact hshift.1.add hΨx.1
    · filter_upwards [hshift.2, hΨx.2] with y hy1 hy2
      simp [Φ, hy1, hy2]
  have hΦΨ : ∀ x ∈ Ω, IsPerturbedFieldAt φ ΦΨ x := fun x hx ↦ by
    have hΨx := (isPerturbedFieldAt_iff _ _ _).mp (hΨ x hx)
    rw [isPerturbedFieldAt_iff]
    refine ⟨?_, ?_⟩
    · have heq : Function.uncurry ΦΨ =
          fun z : ℝ × EuclideanSpace ℝ (Fin D) ↦ φ z.2 + Function.uncurry Ψ z := by
        funext ⟨ε, y⟩; rfl
      rw [heq]
      exact ((hφ x hx).comp (0, x) contDiffAt_snd).add hΨx.1
    · filter_upwards [hΨx.2] with y hy
      simp [ΦΨ, hy]
  have hvar_ΦΨ : variationDeriv ΦΨ = variationDeriv Ψ := by
    funext y
    rw [variationDeriv_def, variationDeriv_def]
    exact deriv_const_add (φ y)
  have hvar_ev : ∀ x ∈ Ω, variationDeriv Φ =ᶠ[𝓝 x]
      fun y ↦ (∑ α : Fin D, f y α * partialCoord α φ y) + variationDeriv Ψ y := fun x hx ↦ by
    have hφ1 : ContDiffAt ℝ 1 φ x := (hφ x hx).of_le (by norm_num)
    have hΨ1 : ContDiffAt ℝ 1 (Function.uncurry Ψ) (0, x) :=
      ((isPerturbedFieldAt_iff _ _ _).mp (hΨ x hx)).1.of_le (by norm_num)
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin D) ↦ ((0 : ℝ), y)) x :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hφ1.eventually (by simp),
      hcont.preimage_mem_nhds (hΨ1.eventually (by simp))] with y hyφ hyΨ
    change ContDiffAt ℝ 1 (Function.uncurry Ψ) (0, y) at hyΨ
    have hd1 := hasDerivAt_spacetimeShiftFamily f (hyφ.differentiableAt (by simp))
    have hd2 := hasDerivAt_perturbed (hyΨ.differentiableAt (by simp))
    rw [variationDeriv_def]
    exact (hd1.add hd2).deriv
  have hψ : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x := fun x hx ↦
    ((differentiableAt_lagrangianEval ((hL x hx).differentiableAt (by simp))
      (hφ x hx)).sub (hϑ x hx)).smul ((hf x hx).differentiableAt (by simp))
  have hcons : IsConservedCurrentOn Ω (noetherNonlocalCurrent L φ Φ ψ) := by
    refine isConservedCurrentOn_of_totalDiv hL hΦ hψ hsol ?_
    rw [satisfiesTotalDivOn_iff]
    intro x hx
    rw [satisfiesTotalDivAt_iff]
    have hLdiff : DifferentiableAt ℝ L (x, φ x, spacetimeGrad φ x) :=
      (hL x hx).differentiableAt (by simp)
    have hΨcd : ContDiffAt ℝ 2 (Function.uncurry Ψ) (0, x) :=
      ((isPerturbedFieldAt_iff _ _ _).mp (hΨ x hx)).1
    have hvarΨ_diff : DifferentiableAt ℝ (variationDeriv Ψ) x :=
      differentiableAt_variationDeriv hΨcd
    have hf_coord : ∀ α : Fin D, DifferentiableAt ℝ (fun y ↦ f y α) x := fun α ↦
      (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt.comp x
        ((hf x hx).differentiableAt (by simp))
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ α : Fin D, f y α * partialCoord α φ y) x :=
      DifferentiableAt.fun_sum fun α _ ↦
        (hf_coord α).mul (differentiableAt_partialCoord (hφ x hx) α)
    have hpc_var : ∀ μ : Fin D,
        partialCoord μ (variationDeriv Φ) x =
          (∑ α : Fin D,
            (partialCoord μ (fun y ↦ f y α) x * partialCoord α φ x +
              f x α * partialCoord α (partialCoord μ φ) x)) +
            partialCoord μ (variationDeriv Ψ) x := fun μ ↦ by
      rw [partialCoord_congr_eventuallyEq μ (hvar_ev x hx),
        partialCoord_add μ hsum_diff hvarΨ_diff, partialCoord_finset_sum]
      · congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [partialCoord_mul μ (hf_coord α) (differentiableAt_partialCoord (hφ x hx) α),
          partialCoord_comm (hφ x hx) μ α]
      · intro α _
        exact (hf_coord α).mul (differentiableAt_partialCoord (hφ x hx) α)
    have hΦΨ_chain : lagrangianVariationDeriv L ΦΨ x =
        lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) * variationDeriv Ψ x +
          ∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
            partialCoord μ (variationDeriv Ψ) x := by
      rw [lagrangianVariationDeriv_eq_chain hLdiff (hΦΨ x hx), hvar_ΦΨ]
    have hdiv : TauCeti.PDE.divVec ψ x =
        (∑ α : Fin D,
          (lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) * partialCoord α φ x +
            ∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
              partialCoord α (partialCoord μ φ) x) * f x α) +
        ∑ α : Fin D, (lagrangianEval L φ x - ϑ x) * partialCoord α (fun y ↦ f y α) x := by
      rw [divVec_eq_sum_partialCoord (hψ x hx), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hcomp : (fun y ↦ ψ y α) = fun y ↦ (lagrangianEval L φ y - ϑ y) * f y α := by
        funext y; simp [ψ, PiLp.smul_apply, smul_eq_mul]
      have hsub_diff : DifferentiableAt ℝ (fun y ↦ lagrangianEval L φ y - ϑ y) x :=
        (differentiableAt_lagrangianEval hLdiff (hφ x hx)).sub (hϑ x hx)
      rw [hcomp, partialCoord_mul α hsub_diff (hf_coord α),
        partialCoord_sub α (differentiableAt_lagrangianEval hLdiff (hφ x hx)) (hϑ x hx),
        partialCoord_lagrangianEval α hLdiff (hφ x hx), hcoord x hx α]
      ring
    have hcond_exp :
        lagrangianVariationDeriv L ΦΨ x =
          -(∑ μ : Fin D, ∑ α : Fin D,
            lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord α φ x *
              partialCoord μ (fun y ↦ f y α) x) +
          ∑ μ : Fin D, (lagrangianEval L φ x - ϑ x) * partialCoord μ (fun y ↦ f y μ) x := by
      rw [hcond x hx]
      have hinner : ∀ μ : Fin D,
          (∑ α : Fin D,
            (lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord α φ x -
              if μ = α then lagrangianEval L φ x - ϑ x else 0) *
              partialCoord μ (fun y ↦ f y α) x) =
          (∑ α : Fin D,
            lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord α φ x *
              partialCoord μ (fun y ↦ f y α) x) -
          (lagrangianEval L φ x - ϑ x) * partialCoord μ (fun y ↦ f y μ) x := fun μ ↦ by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner, Finset.sum_sub_distrib]
      ring
    rw [lagrangianVariationDeriv_eq_chain hLdiff (hΦ x hx), (hvar_ev x hx).self_of_nhds, hdiv]
    simp_rw [hpc_var]
    have hsplit :
        lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) *
            ((∑ α : Fin D, f x α * partialCoord α φ x) + variationDeriv Ψ x) +
          ∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
            ((∑ α : Fin D,
              (partialCoord μ (fun y ↦ f y α) x * partialCoord α φ x +
                f x α * partialCoord α (partialCoord μ φ) x)) +
              partialCoord μ (variationDeriv Ψ) x) =
        (lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) *
            (∑ α : Fin D, f x α * partialCoord α φ x) +
          ∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
            ∑ α : Fin D,
              (partialCoord μ (fun y ↦ f y α) x * partialCoord α φ x +
                f x α * partialCoord α (partialCoord μ φ) x)) +
        lagrangianVariationDeriv L ΦΨ x := by
      rw [hΦΨ_chain]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    rw [hsplit, hcond_exp]
    have hgrad_split :
        (∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
          ∑ α : Fin D,
            (partialCoord μ (fun y ↦ f y α) x * partialCoord α φ x +
              f x α * partialCoord α (partialCoord μ φ) x)) =
        (∑ μ : Fin D, ∑ α : Fin D,
          lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord α φ x *
            partialCoord μ (fun y ↦ f y α) x) +
        ∑ α : Fin D, (∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
          partialCoord α (partialCoord μ φ) x) * f x α := by
      have h1 : ∀ μ : Fin D,
          lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
            ∑ α : Fin D,
              (partialCoord μ (fun y ↦ f y α) x * partialCoord α φ x +
                f x α * partialCoord α (partialCoord μ φ) x) =
          (∑ α : Fin D,
            lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * partialCoord α φ x *
              partialCoord μ (fun y ↦ f y α) x) +
          ∑ α : Fin D,
            lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
              partialCoord α (partialCoord μ φ) x * f x α := fun μ ↦ by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hgrad_split]
    have hfield_sum :
        lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) *
            (∑ α : Fin D, f x α * partialCoord α φ x) +
          ∑ α : Fin D, (∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
            partialCoord α (partialCoord μ φ) x) * f x α =
        ∑ α : Fin D,
          (lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) * partialCoord α φ x +
            ∑ μ : Fin D, lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) *
              partialCoord α (partialCoord μ φ) x) * f x α := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      ring
    linarith
  rw [isConservedCurrentOn_iff] at hcons ⊢
  intro x hx
  have heq : mixedShiftCurrent L φ ϑ f Ψ =ᶠ[𝓝 x] noetherNonlocalCurrent L φ Φ ψ := by
    filter_upwards [hvar_ev x hx] with y hy
    ext μ
    rw [mixedShiftCurrent_apply, noetherNonlocalCurrent_apply, hy]
    have hsum :
        (∑ α : Fin D,
          (lagrangianGradDeriv L μ y (φ y) (spacetimeGrad φ y) * partialCoord α φ y -
            if μ = α then lagrangianEval L φ y - ϑ y else 0) * f y α) =
        lagrangianGradDeriv L μ y (φ y) (spacetimeGrad φ y) *
            (∑ α : Fin D, f y α * partialCoord α φ y) -
          (lagrangianEval L φ y - ϑ y) * f y μ := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      ring
    have hψ_mu : ψ y μ = (lagrangianEval L φ y - ϑ y) * f y μ := by
      simp [ψ, PiLp.smul_apply, smul_eq_mul]
    rw [hsum, hψ_mu]
    ring
  rw [divVec_congr_eventuallyEq heq]
  exact hcons x hx

/-- Conserved current generated by the energy-momentum tensor of a spacetime-independent
Lagrangian together with an auxiliary variation `Ψ`. -/
def energyMomentumGeneratedCurrent (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Ψ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
    (∑ α : Fin D, energyMomentumTensor L φ x μ α * f x α) +
      lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * variationDeriv Ψ x

theorem energyMomentumGeneratedCurrent_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Ψ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    energyMomentumGeneratedCurrent L φ f Ψ x =
      (EuclideanSpace.equiv (Fin D) ℝ).symm fun μ ↦
        (∑ α : Fin D, energyMomentumTensor L φ x μ α * f x α) +
          lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * variationDeriv Ψ x := by
  rw [energyMomentumGeneratedCurrent]

@[simp]
theorem energyMomentumGeneratedCurrent_apply (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Ψ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    energyMomentumGeneratedCurrent L φ f Ψ x μ =
      (∑ α : Fin D, energyMomentumTensor L φ x μ α * f x α) +
        lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * variationDeriv Ψ x := by
  rw [energyMomentumGeneratedCurrent_def]
  rfl

/-- **Currents Generated by the Energy-Momentum Tensor**: for a spacetime-independent Lagrangian
`L`, if the auxiliary variation `ε ↦ φ + Ψ ε` satisfies
`(∂/∂ε) L(x, φ + Ψ ε, ∂(φ + Ψ ε))|_{ε=0} = -∑_{μ,α} T^μ_α ∂_μ f^α` on `Ω`, then
`j^μ = T^μ_α f^α + (δL/δ(∂_μ φ)) (∂Ψ/∂ε|_{ε=0})` is conserved along every Euler-Lagrange
solution `φ` on `Ω`. -/
theorem energyMomentumGeneratedCurrent_conserved {L : Lagrangian D}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Ψ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hL_indep : IsSpacetimeIndependent L)
    (hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hφ : ∀ x ∈ Ω, ContDiffAt ℝ 2 φ x)
    (hΨ : ∀ x ∈ Ω, IsPerturbedFieldAt (fun _ ↦ 0) Ψ x)
    (hf : ∀ x ∈ Ω, ContDiffAt ℝ 2 f x)
    (hcond : ∀ x ∈ Ω,
      lagrangianVariationDeriv L (fun ε y ↦ φ y + Ψ ε y) x =
        -∑ μ : Fin D, ∑ α : Fin D,
          energyMomentumTensor L φ x μ α * partialCoord μ (fun y ↦ f y α) x)
    (hsol : IsEulerLagrangeSolOn L Ω φ) :
    IsConservedCurrentOn Ω (energyMomentumGeneratedCurrent L φ f Ψ) := by
  have heq : energyMomentumGeneratedCurrent L φ f Ψ =
      mixedShiftCurrent L φ (fun _ ↦ 0) f Ψ := by
    funext x
    ext μ
    simp [energyMomentumTensor_def]
  rw [heq]
  refine mixedShiftCurrent_conserved hL hφ hΨ hf (fun _ _ ↦ differentiableAt_const (0 : ℝ))
    (fun x _ μ ↦ ?_) (fun x hx ↦ ?_) hsol
  · rw [lagrangianCoordDeriv_eq_zero_of_isSpacetimeIndependent hL_indep, partialCoord_const]
  · simpa [energyMomentumTensor_def] using hcond x hx

end EnergyMomentumGenerated

/-! ### Theories with Finite Invariances -/

section FiniteInvariance

variable {D : ℕ}

/-- Conserved current for a finite-invariance family satisfying
`(∂/∂ε) L(x, Φ ε, ∂(Φ ε))|_{ε=0} = ξ` in `D ≠ 0` spacetime dimensions:
`j^μ(x) = (δL/δ(∂_μ φ))(x) (∂Φ/∂ε|_{ε=0})(x) - (ξ / D) x^μ`. -/
def finiteInvarianceCurrent (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ξ : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  variationDeriv Φ x • momentumDensity L φ x - (ξ / (D : ℝ)) • x

theorem finiteInvarianceCurrent_def (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ξ : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    finiteInvarianceCurrent L φ Φ ξ x =
      variationDeriv Φ x • momentumDensity L φ x - (ξ / (D : ℝ)) • x := by
  rw [finiteInvarianceCurrent]

@[simp]
theorem finiteInvarianceCurrent_apply (L : Lagrangian D) (φ : EuclideanSpace ℝ (Fin D) → ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (ξ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (μ : Fin D) :
    finiteInvarianceCurrent L φ Φ ξ x μ =
      lagrangianGradDeriv L μ x (φ x) (spacetimeGrad φ x) * variationDeriv Φ x -
        (ξ / (D : ℝ)) * x μ := by
  rw [finiteInvarianceCurrent_def]
  simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- **Conserved Current from Finite Invariance**: if `D ≠ 0` and the perturbed field family `Φ`
has constant Lagrangian variation `ξ` on `Ω`, then `finiteInvarianceCurrent L φ Φ ξ` is a
conserved current on `Ω` along every Euler-Lagrange solution `φ`. -/
theorem finiteInvarianceCurrent_conserved {L : Lagrangian D}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {ξ : ℝ} (hD : D ≠ 0)
    (hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : ∀ x ∈ Ω, IsPerturbedFieldAt φ Φ x)
    (hsol : IsEulerLagrangeSolOn L Ω φ)
    (hinv : ∀ x ∈ Ω, lagrangianVariationDeriv L Φ x = ξ) :
    IsConservedCurrentOn Ω (finiteInvarianceCurrent L φ Φ ξ) := by
  let ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := fun y ↦ (ξ / (D : ℝ)) • y
  have heq : finiteInvarianceCurrent L φ Φ ξ = noetherNonlocalCurrent L φ Φ ψ := by
    funext y
    rw [finiteInvarianceCurrent_def, noetherNonlocalCurrent_def]
  rw [heq]
  have hψ : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x := fun x _ ↦
    differentiableAt_id.const_smul (ξ / (D : ℝ))
  refine isConservedCurrentOn_of_totalDiv hL hΦ hψ hsol ?_
  rw [satisfiesTotalDivOn_iff]
  intro x hx
  rw [satisfiesTotalDivAt_iff, hinv x hx, divVec_eq_sum_partialCoord (hψ x hx)]
  have hterm : ∀ μ : Fin D, partialCoord μ (fun y ↦ ψ y μ) x = ξ / (D : ℝ) := fun μ ↦ by
    have hcomp : (fun y ↦ ψ y μ) = fun y ↦ (ξ / (D : ℝ)) * y μ := by
      funext y; simp [ψ, PiLp.smul_apply, smul_eq_mul]
    have hproj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ y μ) x :=
      (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ).differentiableAt
    rw [hcomp, partialCoord_const_mul μ (ξ / (D : ℝ)) _ hproj, partialCoord_coord_self, mul_one]
  simp_rw [hterm]
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_div_cancel₀ ξ hD').symm

/-- Strict invariance (`ξ = 0`): for any spacetime dimension `D`, if the Lagrangian variation
along `Φ` vanishes on `Ω`, then `(∂Φ/∂ε|_{ε=0}) • (δL/δ(∂φ))` is conserved on `Ω`. -/
theorem strictInvarianceCurrent_conserved {L : Lagrangian D}
    {Ω : Set (EuclideanSpace ℝ (Fin D))}
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : ∀ x ∈ Ω, IsPerturbedFieldAt φ Φ x)
    (hsol : IsEulerLagrangeSolOn L Ω φ)
    (hinv : ∀ x ∈ Ω, lagrangianVariationDeriv L Φ x = 0) :
    IsConservedCurrentOn Ω (fun y ↦ variationDeriv Φ y • momentumDensity L φ y) := by
  let ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := fun _ ↦ 0
  have heq : (fun y ↦ variationDeriv Φ y • momentumDensity L φ y) =
      noetherNonlocalCurrent L φ Φ ψ := by
    funext y
    rw [noetherNonlocalCurrent_def]
    simp [ψ]
  rw [heq]
  have hψ : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x := fun x _ ↦ differentiableAt_const (0 : _)
  refine isConservedCurrentOn_of_totalDiv hL hΦ hψ hsol ?_
  rw [satisfiesTotalDivOn_iff]
  intro x hx
  rw [satisfiesTotalDivAt_iff, hinv x hx, divVec_eq_sum_partialCoord (hψ x hx)]
  simp [ψ]

/-- In `D = 1` spacetime dimension, the finite-invariance conserved current takes the exact form
`j(t) = (∂L/∂φ')(t) (∂Φ/∂ε|_{ε=0})(t) - ξ t`. -/
theorem finiteInvarianceCurrent_conserved_one {L : Lagrangian 1}
    {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {ξ : ℝ}
    (hL : ∀ x ∈ Ω, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x))
    (hΦ : ∀ x ∈ Ω, IsPerturbedFieldAt φ Φ x)
    (hsol : IsEulerLagrangeSolOn L Ω φ)
    (hinv : ∀ x ∈ Ω, lagrangianVariationDeriv L Φ x = ξ) :
    IsConservedCurrentOn Ω (fun y ↦ variationDeriv Φ y • momentumDensity L φ y - ξ • y) := by
  have hcons := finiteInvarianceCurrent_conserved (D := 1) one_ne_zero hL hΦ hsol hinv
  have heq : (fun y ↦ variationDeriv Φ y • momentumDensity L φ y - ξ • y) =
      finiteInvarianceCurrent L φ Φ ξ := by
    funext y
    rw [finiteInvarianceCurrent_def]
    norm_num
  rwa [heq]

end FiniteInvariance

end Papers.arxiv_2208_04442
