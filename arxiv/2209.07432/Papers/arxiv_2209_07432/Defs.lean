module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Covella, Giovanni Fantuzzi,
   "Uncertainty propagation for nonlinear dynamics: A polynomial optimization approach",
   arXiv:2209.07432, https://arxiv.org/abs/2209.07432, DOI:
   https://doi.org/10.23919/ACC55779.2023.10156169. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.Algebra.Order.RealNullstellensatz
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Core Definitions for Polynomial Uncertainty Propagation

This module defines the mathematical objects for nonlinear ODE uncertainty propagation via
Lyapunov-like auxiliary functions and sum-of-squares polynomial relaxations, working in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2209_07432.IsODESolution`, `Papers.arxiv_2209_07432.IsUniqueForwardODE`,
  `Papers.arxiv_2209_07432.odeFlow`: forward ODE trajectories on `EuclideanSpace ℝ (Fin n)`,
  global uniqueness on `[0, ∞)`, and the canonical trajectory map.
- `Papers.arxiv_2209_07432.probMeasuresOn`, `Papers.arxiv_2209_07432.massMeasuresOn`: sets of
  probability measures supported on a subset and finite measures of fixed mass `T` supported on
  `Ω`.
- `Papers.arxiv_2209_07432.lieDerivative`: the differential operator
  `∂ₜ v + ⟨f, ∇ₓ v⟩` on `ℝ × EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2209_07432.InitialMomentsLe`, `Papers.arxiv_2209_07432.InitialMomentsEq`,
  `Papers.arxiv_2209_07432.IsPrimalAdmissible`, `Papers.arxiv_2209_07432.primalMaxExpectation`,
  `Papers.arxiv_2209_07432.IsDualAdmissible`, `Papers.arxiv_2209_07432.dualOptimalValue`
  (and equality-constraint variants): primal maximal-expectation and dual auxiliary-function
  optimization problems.
- `Papers.arxiv_2209_07432.evalStatePoly`, `Papers.arxiv_2209_07432.evalSpaceTimePoly`,
  `Papers.arxiv_2209_07432.evalVecPoly`, `Papers.arxiv_2209_07432.semialgebraicSet`,
  `Papers.arxiv_2209_07432.truncatedQuadraticModule`,
  `Papers.arxiv_2209_07432.omegaGenerators`, `Papers.arxiv_2209_07432.lieDerivativePoly`,
  `Papers.arxiv_2209_07432.evalPolyAtTime`, `Papers.arxiv_2209_07432.IsSOSAdmissible`,
  `Papers.arxiv_2209_07432.sosOptimalValue`: sum-of-squares polynomial definitions and
  degree-`ω` relaxation.

## Source correspondence

- `\label{e:ode}` (`Sections/02-method.tex:5–8`): `IsODESolution`, `IsUniqueForwardODE`,
  `odeFlow`.
- `\label{e:setup:initial-stats}` (`Sections/02-method.tex:14–18`): `InitialMomentsLe`.
- `\label{e:setup:max-expectation}` (`Sections/02-method.tex:25–32`): `probMeasuresOn`,
  `IsPrimalAdmissible`, `primalMaxExpectation`.
- `\label{e:Lie-derivative}` (`Sections/02-method.tex:46–48`): `lieDerivative`.
- `\label{e:weak-duality}` (`Sections/02-method.tex:108–118`): `IsDualAdmissible`,
  `dualOptimalValue`.
- `Sections/04-examples.tex:115`: `InitialMomentsEq`, `IsPrimalEqAdmissible`,
  `primalEqMaxExpectation`, `IsDualEqAdmissible`, `dualEqOptimalValue`.
- `Sections/03-sos.tex:8–68`: `semialgebraicSet`, `truncatedQuadraticModule`, `omegaGenerators`,
  `lieDerivativePoly`, `evalPolyAtTime`, `IsSOSAdmissible`, `sosOptimalValue`.
- `Sections/05-proofs.tex:53`: `massMeasuresOn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2209_07432

section ODETrajectories

variable {n : ℕ}

/-- A trajectory `γ : ℝ → EuclideanSpace ℝ (Fin n)` solves the forward ODE `γ' t = f t (γ t)` on
`[0, ∞)` with initial condition `γ 0 = x₀`. -/
def IsODESolution (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn γ (Ici 0) ∧ γ 0 = x₀ ∧ ∀ t ∈ Ici 0, HasDerivWithinAt γ (f t (γ t)) (Ici 0) t

/-- Definitional unfolding of `IsODESolution`. -/
theorem isODESolution_def (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsODESolution f x₀ γ =
      (ContinuousOn γ (Ici 0) ∧ γ 0 = x₀ ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt γ (f t (γ t)) (Ici 0) t) :=
  rfl

/-- Characterization of `IsODESolution`. -/
@[simp, grind =]
theorem isODESolution_iff {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsODESolution f x₀ γ ↔
      ContinuousOn γ (Ici 0) ∧ γ 0 = x₀ ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt γ (f t (γ t)) (Ici 0) t :=
  Iff.rfl

/-- A forward ODE solution is continuous on `[0, ∞)`. -/
theorem IsODESolution.continuousOn {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsODESolution f x₀ γ) : ContinuousOn γ (Ici 0) :=
  hγ.1

/-- A forward ODE solution satisfies `γ 0 = x₀`. -/
theorem IsODESolution.apply_zero {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsODESolution f x₀ γ) : γ 0 = x₀ :=
  hγ.2.1

/-- A forward ODE solution has derivative `f t (γ t)` within `[0, ∞)` for every `t ≥ 0`. -/
theorem IsODESolution.hasDerivWithinAt
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsODESolution f x₀ γ) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt γ (f t (γ t)) (Ici 0) t :=
  hγ.2.2 t ht

/-- A forward ODE solution has derivative `f t (γ t)` within `[0, T]` for every `t ∈ [0, T]`. -/
theorem IsODESolution.hasDerivWithinAt_Icc
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsODESolution f x₀ γ) (T : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt γ (f t (γ t)) (Icc 0 T) t :=
  (hγ.hasDerivWithinAt ht.1).mono Icc_subset_Ici_self

/-- A vector field `f` has global unique forward ODE solutions on `[0, ∞)` if every initial state
`x₀` admits a forward solution on `[0, ∞)` and all forward solutions from `x₀` agree on
`[0, ∞)`. -/
def IsUniqueForwardODE (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin n),
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ γ ∧
      ∀ η : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ η → EqOn η γ (Ici 0)

/-- Definitional unfolding of `IsUniqueForwardODE`. -/
theorem isUniqueForwardODE_def (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsUniqueForwardODE f =
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ γ ∧
          ∀ η : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ η → EqOn η γ (Ici 0) :=
  rfl

/-- Characterization of `IsUniqueForwardODE`. -/
@[simp, grind =]
theorem isUniqueForwardODE_iff {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsUniqueForwardODE f ↔
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ γ ∧
          ∀ η : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ η → EqOn η γ (Ici 0) :=
  Iff.rfl

/-- Canonical forward flow map `odeFlow f x₀ t` solving the ODE from initial state `x₀` when a
forward solution exists on `[0, ∞)`, defaulting to `x₀` otherwise. -/
noncomputable def odeFlow (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ γ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ x₀)

/-- Definitional unfolding of `odeFlow`. -/
theorem odeFlow_def (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    odeFlow f x₀ t =
      @dite _ (∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ γ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ x₀) :=
  rfl

/-- At `t = 0`, `odeFlow f x₀ 0 = x₀`. -/
@[simp, grind =]
theorem odeFlow_zero (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    odeFlow f x₀ 0 = x₀ := by
  classical
  rw [odeFlow_def]
  by_cases h : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ γ
  · rw [dite_eq_left h]
    exact (Classical.choose_spec h).apply_zero
  · rw [dite_eq_right h]

/-- Whenever `f` admits a forward solution from `x₀`, `odeFlow f x₀` is a forward solution from
`x₀`. -/
theorem isODESolution_odeFlow {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hex : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), IsODESolution f x₀ γ) :
    IsODESolution f x₀ (odeFlow f x₀) := by
  classical
  have hfun : odeFlow f x₀ = Classical.choose hex := funext fun t ↦ by
    rw [odeFlow_def, dite_eq_left hex]
  rw [hfun]
  exact Classical.choose_spec hex

/-- Under `IsUniqueForwardODE f`, any forward solution `γ` from `x₀` agrees with `odeFlow f x₀` on
`[0, ∞)`. -/
theorem eqOn_odeFlow_of_isODESolution
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (huniq : IsUniqueForwardODE f)
    {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsODESolution f x₀ γ) :
    EqOn γ (odeFlow f x₀) (Ici 0) := by
  obtain ⟨γ₀, _, hγ₀_uniq⟩ := huniq x₀
  have hflow : IsODESolution f x₀ (odeFlow f x₀) := isODESolution_odeFlow ⟨γ, hγ⟩
  intro t ht
  exact (hγ₀_uniq γ hγ ht).trans (hγ₀_uniq (odeFlow f x₀) hflow ht).symm

end ODETrajectories

section MeasuresAndOperators

/-- The set of Borel probability measures concentrated on `S`. -/
def probMeasuresOn {α : Type*} [MeasurableSpace α] (S : Set α) : Set (ProbabilityMeasure α) :=
  {μ | (μ : Measure α) Sᶜ = 0}

/-- Definitional unfolding of `probMeasuresOn`. -/
theorem probMeasuresOn_def {α : Type*} [MeasurableSpace α] (S : Set α) :
    probMeasuresOn S = {μ : ProbabilityMeasure α | (μ : Measure α) Sᶜ = 0} :=
  rfl

/-- Membership characterization for `probMeasuresOn`. -/
@[simp, grind =]
theorem mem_probMeasuresOn_iff {α : Type*} [MeasurableSpace α] {S : Set α}
    {μ : ProbabilityMeasure α} :
    μ ∈ probMeasuresOn S ↔ (μ : Measure α) Sᶜ = 0 :=
  Iff.rfl

/-- The set of finite Borel measures with total mass `ENNReal.ofReal T` concentrated on `Ω`. -/
def massMeasuresOn {α : Type*} [MeasurableSpace α] (T : ℝ) (Ω : Set α) : Set (FiniteMeasure α) :=
  {μ | (μ : Measure α) univ = ENNReal.ofReal T ∧ (μ : Measure α) Ωᶜ = 0}

/-- Definitional unfolding of `massMeasuresOn`. -/
theorem massMeasuresOn_def {α : Type*} [MeasurableSpace α] (T : ℝ) (Ω : Set α) :
    massMeasuresOn T Ω =
      {μ : FiniteMeasure α | (μ : Measure α) univ = ENNReal.ofReal T ∧ (μ : Measure α) Ωᶜ = 0} :=
  rfl

/-- Membership characterization for `massMeasuresOn`. -/
@[simp, grind =]
theorem mem_massMeasuresOn_iff {α : Type*} [MeasurableSpace α] {T : ℝ} {Ω : Set α}
    {μ : FiniteMeasure α} :
    μ ∈ massMeasuresOn T Ω ↔ (μ : Measure α) univ = ENNReal.ofReal T ∧ (μ : Measure α) Ωᶜ = 0 :=
  Iff.rfl

variable {n : ℕ}

/-- The Lie derivative operator `ℒv(t, x) := ∂ₜ v(t, x) + ⟨f(t, x), ∇ₓ v(t, x)⟩`. -/
noncomputable def lieDerivative (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun s ↦ v (s, x)) t + ⟪f t x, gradient (fun y ↦ v (t, y)) x⟫_ℝ

/-- Definitional unfolding of `lieDerivative`. -/
theorem lieDerivative_def (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivative f v t x =
      deriv (fun s ↦ v (s, x)) t + ⟪f t x, gradient (fun y ↦ v (t, y)) x⟫_ℝ :=
  rfl

/-- At a differentiability point `(t, x)` of `v`, `lieDerivative f v t x` equals the Fréchet
derivative `fderiv ℝ v (t, x) (1, f t x)`. -/
theorem lieDerivative_eq_fderiv {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hv : DifferentiableAt ℝ v (t, x)) :
    lieDerivative f v t x = fderiv ℝ v (t, x) (1, f t x) := by
  rw [lieDerivative_def]
  have ht : HasDerivAt (fun s ↦ v (s, x)) (fderiv ℝ v (t, x) (1, 0)) t := by
    have h1 := hv.hasFDerivAt.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t))
    simpa [Function.comp_def] using h1.hasDerivAt
  have hx : HasFDerivAt (fun y ↦ v (t, y))
      (fderiv ℝ v (t, x) ∘L ContinuousLinearMap.prod
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    hv.hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  have hgrad : ⟪f t x, gradient (fun y ↦ v (t, y)) x⟫_ℝ = fderiv ℝ v (t, x) (0, f t x) := by
    rw [real_inner_comm, gradient, hx.fderiv, InnerProductSpace.toDual_symm_apply]
    simp
  rw [ht.deriv, hgrad, ← map_add]
  simp

/-- Linearity of `lieDerivative` under addition of `C¹` functions. -/
theorem lieDerivative_add {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v₁ v₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv₁ : ContDiff ℝ 1 v₁) (hv₂ : ContDiff ℝ 1 v₂)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivative f (v₁ + v₂) t x = lieDerivative f v₁ t x + lieDerivative f v₂ t x := by
  have hd₁ : DifferentiableAt ℝ v₁ (t, x) := (hv₁.differentiable one_ne_zero).differentiableAt
  have hd₂ : DifferentiableAt ℝ v₂ (t, x) := (hv₂.differentiable one_ne_zero).differentiableAt
  rw [lieDerivative_eq_fderiv (hd₁.add hd₂), lieDerivative_eq_fderiv hd₁,
    lieDerivative_eq_fderiv hd₂, fderiv_add hd₁ hd₂, add_apply]

/-- Linearity of `lieDerivative` under scalar multiplication of `C¹` functions. -/
theorem lieDerivative_smul {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (a : ℝ) {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivative f (fun p ↦ a * v p) t x = a * lieDerivative f v t x := by
  have hd : DifferentiableAt ℝ v (t, x) := (hv.differentiable one_ne_zero).differentiableAt
  rw [lieDerivative_eq_fderiv (hd.const_mul a), lieDerivative_eq_fderiv hd, fderiv_const_mul hd,
    smul_apply, smul_eq_mul]

/-- The Lie derivative of a constant function vanishes. -/
@[simp]
theorem lieDerivative_const (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivative f (fun _ ↦ c) t x = 0 := by
  rw [lieDerivative_eq_fderiv (differentiableAt_const c)]
  simp

/-- Adding an affine-in-time shift `c₁ + c₂ * (T - t)` subtracts `c₂` from `lieDerivative`. -/
theorem lieDerivative_add_affine_time
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) (c₁ c₂ T t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lieDerivative f (fun p ↦ v p + c₁ + c₂ * (T - p.1)) t x =
      lieDerivative f v t x - c₂ := by
  let w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ c₁ + c₂ * (T - p.1)
  have hw_cd : ContDiff ℝ 1 w :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_fst))
  have hw_deriv : lieDerivative f w t x = -c₂ := by
    have h1 : HasDerivAt (fun s ↦ w (s, x)) (-c₂) t := by
      have hsub := ((hasDerivAt_const (𝕜 := ℝ) t T).sub (hasDerivAt_id t)).const_mul c₂
      simpa [w] using hsub.const_add c₁
    have h2 : gradient (fun y ↦ w (t, y)) x = 0 := by
      have hc : (fun y : EuclideanSpace ℝ (Fin n) ↦ w (t, y)) = fun _ ↦ c₁ + c₂ * (T - t) := rfl
      rw [hc, gradient]
      simp
    rw [lieDerivative_def, h1.deriv, h2, inner_zero_right, add_zero]
  have hsum : (fun p ↦ v p + c₁ + c₂ * (T - p.1)) = v + w := funext fun p ↦ by
    simp [w, add_assoc]
  rw [hsum, lieDerivative_add hv hw_cd, hw_deriv, ← sub_eq_add_neg]

/-- Chain rule along a curve: if `γ` is differentiable within `s` at `t` with derivative
`f t (γ t)` and `v` is `C¹`, then `τ ↦ v (τ, γ τ)` has derivative `lieDerivative f v t (γ t)`
within `s` at `t`. -/
theorem hasDerivWithinAt_comp_lieDerivative
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (f t (γ t)) s t) :
    HasDerivWithinAt (fun τ ↦ v (τ, γ τ)) (lieDerivative f v t (γ t)) s t := by
  have hd : DifferentiableAt ℝ v (t, γ t) := (hv.differentiable one_ne_zero).differentiableAt
  have hpair : HasDerivWithinAt (fun τ ↦ (τ, γ τ)) (1, f t (γ t)) s t :=
    (hasDerivWithinAt_id t s).prodMk hγ
  have hcomp : HasDerivWithinAt (v ∘ fun τ ↦ (τ, γ τ)) (fderiv ℝ v (t, γ t) (1, f t (γ t))) s t :=
    hd.hasFDerivAt.comp_hasDerivWithinAt t hpair
  rwa [← lieDerivative_eq_fderiv hd] at hcomp

/-- If `v` is `C¹` and `lieDerivative f v t (γ t) ≤ 0` along a trajectory `γ` on `[0, T]`, then
`v (T, γ T) ≤ v (0, γ 0)`. -/
theorem comp_end_le_comp_zero_of_lieDerivative_nonpos
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T) (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f t (γ t)) (Icc 0 T) t)
    (hL : ∀ t ∈ Icc 0 T, lieDerivative f v t (γ t) ≤ 0) :
    v (T, γ T) ≤ v (0, γ 0) := by
  have hcont : ContinuousOn (fun τ ↦ v (τ, γ τ)) (Icc 0 T) :=
    hv.continuous.comp_continuousOn (continuousOn_id.prodMk hγ_cont)
  have hanti : AntitoneOn (fun τ ↦ v (τ, γ τ)) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hcont
      (fun τ hτ ↦
        (hasDerivWithinAt_comp_lieDerivative hv (hγ_deriv τ (interior_subset hτ))).mono
          interior_subset)
      (fun τ hτ ↦ hL τ (interior_subset hτ))
  exact hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT

end MeasuresAndOperators

section PrimalAndDualProblems

variable {n m : ℕ}

/-- Initial-distribution componentwise moment inequalities `∫ h j dμ₀ ≤ c j` with explicit
integrability of every coordinate `h · j`. -/
def InitialMomentsLe (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, Integrable (fun x₀ ↦ h x₀ j) (μ₀ : Measure _)) ∧
    ∀ j : Fin m, ∫ x₀, h x₀ j ∂(μ₀ : Measure _) ≤ c j

/-- Definitional unfolding of `InitialMomentsLe`. -/
theorem initialMomentsLe_def (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    InitialMomentsLe μ₀ h c =
      ((∀ j : Fin m, Integrable (fun x₀ ↦ h x₀ j) (μ₀ : Measure _)) ∧
        ∀ j : Fin m, ∫ x₀, h x₀ j ∂(μ₀ : Measure _) ≤ c j) :=
  rfl

/-- Characterization of `InitialMomentsLe`. -/
@[simp, grind =]
theorem initialMomentsLe_iff {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} :
    InitialMomentsLe μ₀ h c ↔
      (∀ j : Fin m, Integrable (fun x₀ ↦ h x₀ j) (μ₀ : Measure _)) ∧
        ∀ j : Fin m, ∫ x₀, h x₀ j ∂(μ₀ : Measure _) ≤ c j :=
  Iff.rfl

/-- Initial-distribution componentwise moment equalities `∫ h j dμ₀ = c j` with explicit
integrability of every coordinate `h · j`. -/
def InitialMomentsEq (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, Integrable (fun x₀ ↦ h x₀ j) (μ₀ : Measure _)) ∧
    ∀ j : Fin m, ∫ x₀, h x₀ j ∂(μ₀ : Measure _) = c j

/-- Definitional unfolding of `InitialMomentsEq`. -/
theorem initialMomentsEq_def (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    InitialMomentsEq μ₀ h c =
      ((∀ j : Fin m, Integrable (fun x₀ ↦ h x₀ j) (μ₀ : Measure _)) ∧
        ∀ j : Fin m, ∫ x₀, h x₀ j ∂(μ₀ : Measure _) = c j) :=
  rfl

/-- Characterization of `InitialMomentsEq`. -/
@[simp, grind =]
theorem initialMomentsEq_iff {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} :
    InitialMomentsEq μ₀ h c ↔
      (∀ j : Fin m, Integrable (fun x₀ ↦ h x₀ j) (μ₀ : Measure _)) ∧
        ∀ j : Fin m, ∫ x₀, h x₀ j ∂(μ₀ : Measure _) = c j :=
  Iff.rfl

/-- Every distribution satisfying `InitialMomentsEq` also satisfies `InitialMomentsLe`. -/
theorem InitialMomentsEq.to_le {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ}
    (heq : InitialMomentsEq μ₀ h c) : InitialMomentsLe μ₀ h c :=
  ⟨heq.1, fun j ↦ (heq.2 j).le⟩

/-- Admissibility of an initial probability measure `μ₀` for the primal inequality-constrained
maximal-expectation problem. -/
def IsPrimalAdmissible (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ)
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  μ₀ ∈ probMeasuresOn X₀ ∧ InitialMomentsLe μ₀ h c ∧
    Integrable (fun x₀ ↦ g (odeFlow f x₀ T)) (μ₀ : Measure _)

/-- Definitional unfolding of `IsPrimalAdmissible`. -/
theorem isPrimalAdmissible_def (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ)
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    IsPrimalAdmissible f X₀ T g h c μ₀ =
      (μ₀ ∈ probMeasuresOn X₀ ∧ InitialMomentsLe μ₀ h c ∧
        Integrable (fun x₀ ↦ g (odeFlow f x₀ T)) (μ₀ : Measure _)) :=
  rfl

/-- Characterization of `IsPrimalAdmissible`. -/
@[simp, grind =]
theorem isPrimalAdmissible_iff {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    IsPrimalAdmissible f X₀ T g h c μ₀ ↔
      μ₀ ∈ probMeasuresOn X₀ ∧ InitialMomentsLe μ₀ h c ∧
        Integrable (fun x₀ ↦ g (odeFlow f x₀ T)) (μ₀ : Measure _) :=
  Iff.rfl

/-- Admissibility of `μ₀` for the primal equality-constrained maximal-expectation problem. -/
def IsPrimalEqAdmissible (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ)
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  μ₀ ∈ probMeasuresOn X₀ ∧ InitialMomentsEq μ₀ h c ∧
    Integrable (fun x₀ ↦ g (odeFlow f x₀ T)) (μ₀ : Measure _)

/-- Definitional unfolding of `IsPrimalEqAdmissible`. -/
theorem isPrimalEqAdmissible_def (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ)
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    IsPrimalEqAdmissible f X₀ T g h c μ₀ =
      (μ₀ ∈ probMeasuresOn X₀ ∧ InitialMomentsEq μ₀ h c ∧
        Integrable (fun x₀ ↦ g (odeFlow f x₀ T)) (μ₀ : Measure _)) :=
  rfl

/-- Characterization of `IsPrimalEqAdmissible`. -/
@[simp, grind =]
theorem isPrimalEqAdmissible_iff {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    IsPrimalEqAdmissible f X₀ T g h c μ₀ ↔
      μ₀ ∈ probMeasuresOn X₀ ∧ InitialMomentsEq μ₀ h c ∧
        Integrable (fun x₀ ↦ g (odeFlow f x₀ T)) (μ₀ : Measure _) :=
  Iff.rfl

/-- Primal maximal time-`T` expectation `p⋆` in `EReal` over probability distributions `μ₀`
supported on `X₀` satisfying `∫ h dμ₀ ≤ c`. -/
noncomputable def primalMaxExpectation
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) : EReal :=
  sSup {val : EReal | ∃ μ₀, IsPrimalAdmissible f X₀ T g h c μ₀ ∧
    val = ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal)}

/-- Definitional unfolding of `primalMaxExpectation`. -/
theorem primalMaxExpectation_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    primalMaxExpectation f X₀ T g h c =
      sSup {val : EReal | ∃ μ₀, IsPrimalAdmissible f X₀ T g h c μ₀ ∧
        val = ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal)} :=
  rfl

/-- Upper-bound characterization for `primalMaxExpectation`. -/
theorem primalMaxExpectation_le_iff
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} {b : EReal} :
    primalMaxExpectation f X₀ T g h c ≤ b ↔
      ∀ μ₀, IsPrimalAdmissible f X₀ T g h c μ₀ →
        ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal) ≤ b := by
  rw [primalMaxExpectation_def, sSup_le_iff]
  exact ⟨fun H μ₀ hμ₀ ↦ H _ ⟨μ₀, hμ₀, rfl⟩, fun H _ ⟨μ₀, hμ₀, hval⟩ ↦ hval ▸ H μ₀ hμ₀⟩

/-- Lower-bound witness rule for `primalMaxExpectation`. -/
theorem le_primalMaxExpectation_of_admissible
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsPrimalAdmissible f X₀ T g h c μ₀) :
    ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal) ≤
      primalMaxExpectation f X₀ T g h c :=
  le_sSup ⟨μ₀, hμ₀, rfl⟩

/-- Equality-constrained primal maximal time-`T` expectation in `EReal`. -/
noncomputable def primalEqMaxExpectation
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) : EReal :=
  sSup {val : EReal | ∃ μ₀, IsPrimalEqAdmissible f X₀ T g h c μ₀ ∧
    val = ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal)}

/-- Definitional unfolding of `primalEqMaxExpectation`. -/
theorem primalEqMaxExpectation_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    primalEqMaxExpectation f X₀ T g h c =
      sSup {val : EReal | ∃ μ₀, IsPrimalEqAdmissible f X₀ T g h c μ₀ ∧
        val = ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal)} :=
  rfl

/-- Upper-bound characterization for `primalEqMaxExpectation`. -/
theorem primalEqMaxExpectation_le_iff
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} {b : EReal} :
    primalEqMaxExpectation f X₀ T g h c ≤ b ↔
      ∀ μ₀, IsPrimalEqAdmissible f X₀ T g h c μ₀ →
        ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal) ≤ b := by
  rw [primalEqMaxExpectation_def, sSup_le_iff]
  exact ⟨fun H μ₀ hμ₀ ↦ H _ ⟨μ₀, hμ₀, rfl⟩, fun H _ ⟨μ₀, hμ₀, hval⟩ ↦ hval ▸ H μ₀ hμ₀⟩

/-- Feasibility conditions for a dual triple `(α, β, v)` with `β ≥ 0` and `v ∈ C¹`:
`ℒv ≤ 0` on `[0, T] × X`, `g ≤ v(T, ·)` on `X`, and `v(0, ·) ≤ α + ⟨β, h⟩` on `X₀`. -/
def IsDualAdmissible (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (α : ℝ) (β : Fin m → ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ j : Fin m, 0 ≤ β j) ∧ ContDiff ℝ 1 v ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ X, lieDerivative f v t x ≤ 0) ∧
    (∀ x ∈ X, g x ≤ v (T, x)) ∧
    (∀ x ∈ X₀, v (0, x) ≤ α + ∑ j : Fin m, β j * h x j)

/-- Definitional unfolding of `IsDualAdmissible`. -/
theorem isDualAdmissible_def (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (α : ℝ) (β : Fin m → ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDualAdmissible f X₀ X T g h α β v =
      ((∀ j : Fin m, 0 ≤ β j) ∧ ContDiff ℝ 1 v ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ X, lieDerivative f v t x ≤ 0) ∧
        (∀ x ∈ X, g x ≤ v (T, x)) ∧
        (∀ x ∈ X₀, v (0, x) ≤ α + ∑ j : Fin m, β j * h x j)) :=
  rfl

/-- Characterization of `IsDualAdmissible`. -/
@[simp, grind =]
theorem isDualAdmissible_iff {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {α : ℝ} {β : Fin m → ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsDualAdmissible f X₀ X T g h α β v ↔
      (∀ j : Fin m, 0 ≤ β j) ∧ ContDiff ℝ 1 v ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ X, lieDerivative f v t x ≤ 0) ∧
        (∀ x ∈ X, g x ≤ v (T, x)) ∧
        (∀ x ∈ X₀, v (0, x) ≤ α + ∑ j : Fin m, β j * h x j) :=
  Iff.rfl

/-- Equality-constraint dual feasibility omitting sign constraints on `β`. -/
def IsDualEqAdmissible (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (α : ℝ) (β : Fin m → ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 v ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ X, lieDerivative f v t x ≤ 0) ∧
    (∀ x ∈ X, g x ≤ v (T, x)) ∧
    (∀ x ∈ X₀, v (0, x) ≤ α + ∑ j : Fin m, β j * h x j)

/-- Definitional unfolding of `IsDualEqAdmissible`. -/
theorem isDualEqAdmissible_def (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (α : ℝ) (β : Fin m → ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDualEqAdmissible f X₀ X T g h α β v =
      (ContDiff ℝ 1 v ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ X, lieDerivative f v t x ≤ 0) ∧
        (∀ x ∈ X, g x ≤ v (T, x)) ∧
        (∀ x ∈ X₀, v (0, x) ≤ α + ∑ j : Fin m, β j * h x j)) :=
  rfl

/-- Characterization of `IsDualEqAdmissible`. -/
@[simp, grind =]
theorem isDualEqAdmissible_iff {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {α : ℝ} {β : Fin m → ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsDualEqAdmissible f X₀ X T g h α β v ↔
      ContDiff ℝ 1 v ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ X, lieDerivative f v t x ≤ 0) ∧
        (∀ x ∈ X, g x ≤ v (T, x)) ∧
        (∀ x ∈ X₀, v (0, x) ≤ α + ∑ j : Fin m, β j * h x j) :=
  Iff.rfl

/-- Dual optimal upper bound `d⋆` in `EReal`. -/
noncomputable def dualOptimalValue (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) : EReal :=
  sInf {val : EReal | ∃ (α : ℝ) (β : Fin m → ℝ) (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
    IsDualAdmissible f X₀ X T g h α β v ∧
      val = ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal)}

/-- Definitional unfolding of `dualOptimalValue`. -/
theorem dualOptimalValue_def (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    dualOptimalValue f X₀ X T g h c =
      sInf {val : EReal | ∃ (α : ℝ) (β : Fin m → ℝ) (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
        IsDualAdmissible f X₀ X T g h α β v ∧
          val = ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal)} :=
  rfl

/-- Lower-bound characterization for `dualOptimalValue`. -/
theorem le_dualOptimalValue_iff
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} {a : EReal} :
    a ≤ dualOptimalValue f X₀ X T g h c ↔
      ∀ α β v, IsDualAdmissible f X₀ X T g h α β v →
        a ≤ ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal) := by
  rw [dualOptimalValue_def, le_sInf_iff]
  exact ⟨fun H α β v hdv ↦ H _ ⟨α, β, v, hdv, rfl⟩,
    fun H _ ⟨α, β, v, hdv, hval⟩ ↦ hval ▸ H α β v hdv⟩

/-- Upper-bound witness rule for `dualOptimalValue`. -/
theorem dualOptimalValue_le_of_admissible
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} {α : ℝ} {β : Fin m → ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hdv : IsDualAdmissible f X₀ X T g h α β v) :
    dualOptimalValue f X₀ X T g h c ≤ ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal) :=
  sInf_le ⟨α, β, v, hdv, rfl⟩

/-- Equality-constraint dual optimal upper bound in `EReal`. -/
noncomputable def dualEqOptimalValue
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) : EReal :=
  sInf {val : EReal | ∃ (α : ℝ) (β : Fin m → ℝ) (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
    IsDualEqAdmissible f X₀ X T g h α β v ∧
      val = ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal)}

/-- Definitional unfolding of `dualEqOptimalValue`. -/
theorem dualEqOptimalValue_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ X : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    dualEqOptimalValue f X₀ X T g h c =
      sInf {val : EReal | ∃ (α : ℝ) (β : Fin m → ℝ) (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
        IsDualEqAdmissible f X₀ X T g h α β v ∧
          val = ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal)} :=
  rfl

/-- Lower-bound characterization for `dualEqOptimalValue`. -/
theorem le_dualEqOptimalValue_iff
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {c : Fin m → ℝ} {a : EReal} :
    a ≤ dualEqOptimalValue f X₀ X T g h c ↔
      ∀ α β v, IsDualEqAdmissible f X₀ X T g h α β v →
        a ≤ ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal) := by
  rw [dualEqOptimalValue_def, le_sInf_iff]
  exact ⟨fun H α β v hdv ↦ H _ ⟨α, β, v, hdv, rfl⟩,
    fun H _ ⟨α, β, v, hdv, hval⟩ ↦ hval ▸ H α β v hdv⟩

end PrimalAndDualProblems

section PolynomialAndSOS

variable {n : ℕ}

/-- Evaluation of a spatial polynomial `p ∈ ℝ[x]` at `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def evalStatePoly (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval x.ofLp p

/-- Definitional unfolding of `evalStatePoly`. -/
theorem evalStatePoly_def (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalStatePoly p x = MvPolynomial.eval x.ofLp p :=
  rfl

/-- Evaluation of a space-time polynomial `p ∈ ℝ[t, x]` at `(t, x)`. -/
noncomputable def evalSpaceTimePoly (p : MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (Fin.cons t x.ofLp) p

/-- Definitional unfolding of `evalSpaceTimePoly`. -/
theorem evalSpaceTimePoly_def (p : MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalSpaceTimePoly p t x = MvPolynomial.eval (Fin.cons t x.ofLp) p :=
  rfl

/-- Evaluation of a polynomial vector field `F : Fin k → ℝ[t, x]` at `(t, x)`. -/
noncomputable def evalVecPoly {k : ℕ} (F : Fin k → MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ evalSpaceTimePoly (F i) t x

/-- Definitional unfolding of `evalVecPoly`. -/
theorem evalVecPoly_def {k : ℕ} (F : Fin k → MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalVecPoly F t x = WithLp.toLp 2 fun i ↦ evalSpaceTimePoly (F i) t x :=
  rfl

/-- Coordinatewise evaluation of `evalVecPoly`. -/
@[simp, grind =]
theorem evalVecPoly_apply {k : ℕ} (F : Fin k → MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    (evalVecPoly F t x).ofLp i = evalSpaceTimePoly (F i) t x :=
  rfl

/-- Basic closed semialgebraic subset of `EuclideanSpace ℝ (Fin n)` cut out by polynomials
`φ : Fin p → ℝ[x]`. -/
def semialgebraicSet {p : ℕ} (φ : Fin p → MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin p, 0 ≤ evalStatePoly (φ i) x}

/-- Definitional unfolding of `semialgebraicSet`. -/
theorem semialgebraicSet_def {p : ℕ} (φ : Fin p → MvPolynomial (Fin n) ℝ) :
    semialgebraicSet φ = {x | ∀ i : Fin p, 0 ≤ evalStatePoly (φ i) x} :=
  rfl

/-- Membership characterization of `semialgebraicSet`. -/
@[simp, grind =]
theorem mem_semialgebraicSet_iff {p : ℕ} {φ : Fin p → MvPolynomial (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ semialgebraicSet φ ↔ ∀ i : Fin p, 0 ≤ evalStatePoly (φ i) x :=
  Iff.rfl

/-- Identification of `semialgebraicSet φ` with the preimage of `MvPolynomial.basicClosedSet`. -/
theorem semialgebraicSet_eq_preimage_basicClosedSet {p : ℕ} (φ : Fin p → MvPolynomial (Fin n) ℝ) :
    semialgebraicSet φ =
      WithLp.ofLp ⁻¹' MvPolynomial.basicClosedSet (Set.range φ) := by
  ext x
  simp [semialgebraicSet_def, evalStatePoly_def]

/-- Degree-`ω` truncated quadratic module `Q_ω(G) := Q(G) ∩ ℝ_ω[σ]`. -/
def truncatedQuadraticModule {σ : Type*} (G : Set (MvPolynomial σ ℝ)) (ω : ℕ) :
    Set (MvPolynomial σ ℝ) :=
  {q | q ∈ AddSubmonoid.quadraticModuleClosure G ∧ q.totalDegree ≤ ω}

/-- Definitional unfolding of `truncatedQuadraticModule`. -/
theorem truncatedQuadraticModule_def {σ : Type*} (G : Set (MvPolynomial σ ℝ)) (ω : ℕ) :
    truncatedQuadraticModule G ω =
      {q | q ∈ AddSubmonoid.quadraticModuleClosure G ∧ q.totalDegree ≤ ω} :=
  rfl

/-- Membership characterization of `truncatedQuadraticModule`. -/
@[simp, grind =]
theorem mem_truncatedQuadraticModule_iff {σ : Type*} {G : Set (MvPolynomial σ ℝ)} {ω : ℕ}
    {q : MvPolynomial σ ℝ} :
    q ∈ truncatedQuadraticModule G ω ↔
      q ∈ AddSubmonoid.quadraticModuleClosure G ∧ q.totalDegree ≤ ω :=
  Iff.rfl

/-- Polynomial generator set for `Ω = [0, T] × X`: `{t(T - t)} ∪ {ψ₁(x), …, ψ_q(x)}`. -/
noncomputable def omegaGenerators {q : ℕ} (T : ℝ) (ψ : Fin q → MvPolynomial (Fin n) ℝ) :
    Set (MvPolynomial (Fin (n + 1)) ℝ) :=
  insert (MvPolynomial.X 0 * (MvPolynomial.C T - MvPolynomial.X 0))
    (Set.range fun j ↦ MvPolynomial.rename Fin.succ (ψ j))

/-- Definitional unfolding of `omegaGenerators`. -/
theorem omegaGenerators_def {q : ℕ} (T : ℝ) (ψ : Fin q → MvPolynomial (Fin n) ℝ) :
    omegaGenerators T ψ =
      insert (MvPolynomial.X 0 * (MvPolynomial.C T - MvPolynomial.X 0))
        (Set.range fun j ↦ MvPolynomial.rename Fin.succ (ψ j)) :=
  rfl

/-- Polynomial Lie derivative `∂_t v + ∑ i, f_i ∂_{x_i} v` in `ℝ[t, x]`. -/
noncomputable def lieDerivativePoly (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (v : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.pderiv 0 v + ∑ i : Fin n, fPoly i * MvPolynomial.pderiv i.succ v

/-- Definitional unfolding of `lieDerivativePoly`. -/
theorem lieDerivativePoly_def (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (v : MvPolynomial (Fin (n + 1)) ℝ) :
    lieDerivativePoly fPoly v =
      MvPolynomial.pderiv 0 v + ∑ i : Fin n, fPoly i * MvPolynomial.pderiv i.succ v :=
  rfl

/-- Substitution `t ↦ t₀` turning a space-time polynomial `v ∈ ℝ[t, x]` into `v(t₀, ·) ∈ ℝ[x]`. -/
noncomputable def evalPolyAtTime (t₀ : ℝ) (v : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.C t₀) MvPolynomial.X) v

/-- Definitional unfolding of `evalPolyAtTime`. -/
theorem evalPolyAtTime_def (t₀ : ℝ) (v : MvPolynomial (Fin (n + 1)) ℝ) :
    evalPolyAtTime t₀ v = MvPolynomial.aeval (Fin.cons (MvPolynomial.C t₀) MvPolynomial.X) v :=
  rfl

/-- Pointwise evaluation of `evalPolyAtTime t₀ v` at `x` equals `evalSpaceTimePoly v t₀ x`. -/
@[simp, grind =]
theorem evalStatePoly_evalPolyAtTime (t₀ : ℝ) (v : MvPolynomial (Fin (n + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalStatePoly (evalPolyAtTime t₀ v) x = evalSpaceTimePoly v t₀ x := by
  rw [evalStatePoly_def, evalPolyAtTime_def, evalSpaceTimePoly_def]
  induction v using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    rw [hp]
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i
      simp

/-- Smoothness of `evalStatePoly p` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_evalStatePoly (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (evalStatePoly p) := by
  have hfun : evalStatePoly p = fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x.ofLp p :=
    funext (evalStatePoly_def p)
  rw [hfun]
  clear hfun
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

/-- Smoothness of `fun p ↦ evalSpaceTimePoly q p.1 p.2` on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_evalSpaceTimePoly (q : MvPolynomial (Fin (n + 1)) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly q p.1 p.2) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly q p.1 p.2) =
      fun p ↦ MvPolynomial.eval (Fin.cons p.1 p.2.ofLp) q :=
    funext fun p ↦ evalSpaceTimePoly_def q p.1 p.2
  rw [hfun]
  clear hfun
  induction q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | mul_X a j ha =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine ha.mul ?_
    refine Fin.cases ?_ ?_ j
    · simpa using (contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.1)
    · intro i
      have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2.ofLp i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
      simpa using hcoord

private lemma hasDerivAt_evalSpaceTimePoly (v : MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ evalSpaceTimePoly v s x)
      (MvPolynomial.eval (Fin.cons t x.ofLp) (MvPolynomial.pderiv 0 v)) t := by
  induction v using MvPolynomial.induction_on with
  | C a => simp [evalSpaceTimePoly_def, hasDerivAt_const]
  | add a b ha hb =>
    have hfun : (fun s ↦ evalSpaceTimePoly (a + b) s x) =
        (fun s ↦ evalSpaceTimePoly a s x) + fun s ↦ evalSpaceTimePoly b s x :=
      funext fun s ↦ by simp [evalSpaceTimePoly_def]
    rw [hfun]
    refine (ha.add hb).congr_deriv ?_
    simp
  | mul_X a j ha =>
    refine Fin.cases ?_ ?_ j
    · have hfun : (fun s ↦ evalSpaceTimePoly (a * MvPolynomial.X 0) s x) =
          (fun s ↦ evalSpaceTimePoly a s x) * id :=
        funext fun s ↦ by simp [evalSpaceTimePoly_def]
      rw [hfun]
      refine (ha.mul (hasDerivAt_id t)).congr_deriv ?_
      simp [evalSpaceTimePoly_def, Derivation.leibniz, MvPolynomial.pderiv_X, add_comm, mul_comm]
    · intro i
      have hfun : (fun s ↦ evalSpaceTimePoly (a * MvPolynomial.X i.succ) s x) =
          fun s ↦ evalSpaceTimePoly a s x * x.ofLp i :=
        funext fun s ↦ by simp [evalSpaceTimePoly_def]
      rw [hfun]
      refine (ha.mul_const (x.ofLp i)).congr_deriv ?_
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Fin.succ_ne_zero, mul_comm]

private lemma hasFDerivAt_evalSpaceTimePoly (v : MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly v t y)
      (∑ i : Fin n,
        MvPolynomial.eval (Fin.cons t x.ofLp) (MvPolynomial.pderiv i.succ v) •
          EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  induction v using MvPolynomial.induction_on with
  | C a => simp [evalSpaceTimePoly_def, hasFDerivAt_const]
  | add a b ha hb =>
    convert ha.add hb using 1
    · ext y; simp [evalSpaceTimePoly_def]
    · ext w; simp [map_add, Finset.sum_add_distrib, add_smul, sum_apply, smul_apply]
  | mul_X a j ha =>
    refine Fin.cases ?_ ?_ j
    · have hfun : (fun y ↦ evalSpaceTimePoly (a * MvPolynomial.X 0) t y) =
          fun y ↦ t * evalSpaceTimePoly a t y :=
        funext fun y ↦ by simp [evalSpaceTimePoly_def, mul_comm]
      rw [hfun]
      convert ha.const_mul t using 1
      ext w
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Fin.succ_ne_zero, sum_apply, smul_apply,
        Finset.mul_sum, mul_left_comm, mul_comm]
    · intro k
      have hfun : (fun y ↦ evalSpaceTimePoly (a * MvPolynomial.X k.succ) t y) =
          fun y ↦ evalSpaceTimePoly a t y * y.ofLp k :=
        funext fun y ↦ by simp [evalSpaceTimePoly_def]
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp k)
          (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
      rw [hfun]
      convert ha.mul hproj using 1
      ext w
      simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, EuclideanSpace.coe_proj,
        Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        MvPolynomial.eval_X, Fin.cons_succ]
      simp_rw [apply_ite (MvPolynomial.eval (Fin.cons t x.ofLp)), map_one, map_zero, add_mul,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      have hif : (∑ i : Fin n,
          if k.succ = i.succ then MvPolynomial.eval (Fin.cons t x.ofLp) a * w.ofLp i else 0) =
          evalSpaceTimePoly a t x * w.ofLp k := by
        have hcongr : (∑ i : Fin n,
            if k.succ = i.succ then MvPolynomial.eval (Fin.cons t x.ofLp) a * w.ofLp i else 0) =
            ∑ i : Fin n,
              if i = k then MvPolynomial.eval (Fin.cons t x.ofLp) a * w.ofLp i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hik : i = k
          · subst hik; simp
          · simp [hik, Fin.succ_inj, Ne.symm hik]
        rw [hcongr, Finset.sum_ite_eq']
        simp [evalSpaceTimePoly_def]
      rw [hif, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Agreement of the polynomial Lie derivative `lieDerivativePoly` with `lieDerivative`. -/
theorem evalSpaceTimePoly_lieDerivativePoly (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (v : MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalSpaceTimePoly (lieDerivativePoly fPoly v) t x =
      lieDerivative (evalVecPoly fPoly) (fun p ↦ evalSpaceTimePoly v p.1 p.2) t x := by
  have hdt := hasDerivAt_evalSpaceTimePoly v t x
  have hdx := hasFDerivAt_evalSpaceTimePoly v t x
  have hv_cd : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly v p.1 p.2) :=
    (contDiff_evalSpaceTimePoly v).of_le (by simp)
  have hd : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly v p.1 p.2) (t, x) :=
    (hv_cd.differentiable one_ne_zero).differentiableAt
  rw [lieDerivative_eq_fderiv hd, lieDerivativePoly_def, evalSpaceTimePoly_def, map_add, map_sum]
  have h1 : fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly v p.1 p.2)
      (t, x) (1, 0) = MvPolynomial.eval (Fin.cons t x.ofLp) (MvPolynomial.pderiv 0 v) := by
    have hcomp := hd.hasFDerivAt.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t))
    simpa [Function.comp_def] using (hcomp.hasDerivAt.unique hdt)
  have h2 : fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly v p.1 p.2)
      (t, x) (0, evalVecPoly fPoly t x) =
      ∑ i : Fin n, evalSpaceTimePoly (fPoly i) t x *
        MvPolynomial.eval (Fin.cons t x.ofLp) (MvPolynomial.pderiv i.succ v) := by
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly v t y)
        (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly v p.1 p.2) (t, x) ∘L
          ContinuousLinearMap.prod (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
      hd.hasFDerivAt.comp x
        ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (evalVecPoly fPoly t x))
      (hcomp.unique hdx)
    simpa [sum_apply, mul_comm] using heq
  have hsplit : (1, evalVecPoly fPoly t x) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (0, evalVecPoly fPoly t x) := by
    simp
  rw [hsplit, map_add, h1, h2]
  simp [evalSpaceTimePoly_def, map_mul]

/-- Degree-`ω` sum-of-squares admissibility of `(α, β, v)` for polynomial data
`(fPoly, gPoly, hPoly, φ, ψ)`. -/
def IsSOSAdmissible {m p q : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (gPoly : MvPolynomial (Fin n) ℝ) (hPoly : Fin m → MvPolynomial (Fin n) ℝ)
    (φ : Fin p → MvPolynomial (Fin n) ℝ) (ψ : Fin q → MvPolynomial (Fin n) ℝ)
    (T : ℝ) (ω : ℕ) (α : ℝ) (β : Fin m → ℝ) (v : MvPolynomial (Fin (n + 1)) ℝ) : Prop :=
  v.totalDegree ≤ ω ∧ (∀ j : Fin m, 0 ≤ β j) ∧
    -lieDerivativePoly fPoly v ∈ truncatedQuadraticModule (omegaGenerators T ψ) ω ∧
    evalPolyAtTime T v - gPoly ∈ truncatedQuadraticModule (Set.range ψ) ω ∧
    MvPolynomial.C α + ∑ j : Fin m, MvPolynomial.C (β j) * hPoly j - evalPolyAtTime 0 v ∈
      truncatedQuadraticModule (Set.range φ) ω

/-- Definitional unfolding of `IsSOSAdmissible`. -/
theorem isSOSAdmissible_def {m p q : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (gPoly : MvPolynomial (Fin n) ℝ) (hPoly : Fin m → MvPolynomial (Fin n) ℝ)
    (φ : Fin p → MvPolynomial (Fin n) ℝ) (ψ : Fin q → MvPolynomial (Fin n) ℝ)
    (T : ℝ) (ω : ℕ) (α : ℝ) (β : Fin m → ℝ) (v : MvPolynomial (Fin (n + 1)) ℝ) :
    IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω α β v =
      (v.totalDegree ≤ ω ∧ (∀ j : Fin m, 0 ≤ β j) ∧
        -lieDerivativePoly fPoly v ∈ truncatedQuadraticModule (omegaGenerators T ψ) ω ∧
        evalPolyAtTime T v - gPoly ∈ truncatedQuadraticModule (Set.range ψ) ω ∧
        MvPolynomial.C α + ∑ j : Fin m, MvPolynomial.C (β j) * hPoly j - evalPolyAtTime 0 v ∈
          truncatedQuadraticModule (Set.range φ) ω) :=
  rfl

/-- Characterization of `IsSOSAdmissible`. -/
@[simp, grind =]
theorem isSOSAdmissible_iff {m p q : ℕ} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
    {gPoly : MvPolynomial (Fin n) ℝ} {hPoly : Fin m → MvPolynomial (Fin n) ℝ}
    {φ : Fin p → MvPolynomial (Fin n) ℝ} {ψ : Fin q → MvPolynomial (Fin n) ℝ}
    {T : ℝ} {ω : ℕ} {α : ℝ} {β : Fin m → ℝ} {v : MvPolynomial (Fin (n + 1)) ℝ} :
    IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω α β v ↔
      v.totalDegree ≤ ω ∧ (∀ j : Fin m, 0 ≤ β j) ∧
        -lieDerivativePoly fPoly v ∈ truncatedQuadraticModule (omegaGenerators T ψ) ω ∧
        evalPolyAtTime T v - gPoly ∈ truncatedQuadraticModule (Set.range ψ) ω ∧
        MvPolynomial.C α + ∑ j : Fin m, MvPolynomial.C (β j) * hPoly j - evalPolyAtTime 0 v ∈
          truncatedQuadraticModule (Set.range φ) ω :=
  Iff.rfl

/-- Degree-`ω` SOS optimal upper bound `d_ω⋆` in `EReal`. -/
noncomputable def sosOptimalValue {m p q : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (gPoly : MvPolynomial (Fin n) ℝ)
    (hPoly : Fin m → MvPolynomial (Fin n) ℝ) (φ : Fin p → MvPolynomial (Fin n) ℝ)
    (ψ : Fin q → MvPolynomial (Fin n) ℝ) (c : Fin m → ℝ) (T : ℝ) (ω : ℕ) : EReal :=
  sInf {val : EReal | ∃ (α : ℝ) (β : Fin m → ℝ) (v : MvPolynomial (Fin (n + 1)) ℝ),
    IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω α β v ∧
      val = ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal)}

/-- Definitional unfolding of `sosOptimalValue`. -/
theorem sosOptimalValue_def {m p q : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (gPoly : MvPolynomial (Fin n) ℝ)
    (hPoly : Fin m → MvPolynomial (Fin n) ℝ) (φ : Fin p → MvPolynomial (Fin n) ℝ)
    (ψ : Fin q → MvPolynomial (Fin n) ℝ) (c : Fin m → ℝ) (T : ℝ) (ω : ℕ) :
    sosOptimalValue fPoly gPoly hPoly φ ψ c T ω =
      sInf {val : EReal | ∃ (α : ℝ) (β : Fin m → ℝ) (v : MvPolynomial (Fin (n + 1)) ℝ),
        IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω α β v ∧
          val = ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal)} :=
  rfl

/-- Lower-bound characterization for `sosOptimalValue`. -/
theorem le_sosOptimalValue_iff {m p q : ℕ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {gPoly : MvPolynomial (Fin n) ℝ}
    {hPoly : Fin m → MvPolynomial (Fin n) ℝ} {φ : Fin p → MvPolynomial (Fin n) ℝ}
    {ψ : Fin q → MvPolynomial (Fin n) ℝ} {c : Fin m → ℝ} {T : ℝ} {ω : ℕ} {a : EReal} :
    a ≤ sosOptimalValue fPoly gPoly hPoly φ ψ c T ω ↔
      ∀ α β v, IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω α β v →
        a ≤ ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal) := by
  rw [sosOptimalValue_def, le_sInf_iff]
  exact ⟨fun H α β v hsos ↦ H _ ⟨α, β, v, hsos, rfl⟩,
    fun H _ ⟨α, β, v, hsos, hval⟩ ↦ hval ▸ H α β v hsos⟩

/-- Upper-bound witness rule for `sosOptimalValue`. -/
theorem sosOptimalValue_le_of_admissible {m p q : ℕ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {gPoly : MvPolynomial (Fin n) ℝ}
    {hPoly : Fin m → MvPolynomial (Fin n) ℝ} {φ : Fin p → MvPolynomial (Fin n) ℝ}
    {ψ : Fin q → MvPolynomial (Fin n) ℝ} {c : Fin m → ℝ} {T : ℝ} {ω : ℕ}
    {α : ℝ} {β : Fin m → ℝ} {v : MvPolynomial (Fin (n + 1)) ℝ}
    (hsos : IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω α β v) :
    sosOptimalValue fPoly gPoly hPoly φ ψ c T ω ≤ ((α + ∑ j : Fin m, β j * c j : ℝ) : EReal) :=
  sInf_le ⟨α, β, v, hsos, rfl⟩

end PolynomialAndSOS

end Papers.arxiv_2209_07432
