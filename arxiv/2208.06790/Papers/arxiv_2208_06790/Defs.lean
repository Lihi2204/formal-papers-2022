module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalchin Efendiev, Wing Tat Leung, Wenyuan
   Li, Zecheng Zhang, "Hybrid explicit-implicit learning for multiscale problems with time
   dependent source", arXiv:2208.06790 (v1), https://arxiv.org/abs/2208.06790, DOI:
   https://doi.org/10.1016/j.cnsns.2022.107081. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.StrengthenedCauchySchwarz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Problem Setting, Time Discretizations, and Partially Explicit Splitting

This module formalizes Section 2 (excluding Section 2.1.1, which is in `MultiscaleSpaces.lean`) and
the energy/CFL quantities of Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, and Zecheng Zhang,
*Hybrid explicit-implicit learning for multiscale problems with time dependent source*
(`arXiv:2208.06790v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06790.IsWeakParabolicSolution`,
  `Papers.arxiv_2208_06790.IsStrictlyPositiveOn`,
  `Papers.arxiv_2208_06790.weightedDirichletEnergy`,
  `Papers.arxiv_2208_06790.hasFDerivAt_weightedDirichletEnergy`,
  `Papers.arxiv_2208_06790.heat_weak_form_ibp_1d`:
  continuous weak parabolic formulation
  and Example 1 (`paper17.tex` lines 195–203) proving the Fréchet variational derivative of the
  permeability-weighted Dirichlet energy and homogeneous-Neumann integration by parts.
* `Papers.arxiv_2208_06790.IsSemidiscreteFEM`,
  `Papers.arxiv_2208_06790.IsBackwardEulerStep`,
  `Papers.arxiv_2208_06790.IsForwardEulerStep`,
  `Papers.arxiv_2208_06790.existsUnique_implicit_subspace_eq`,
  `Papers.arxiv_2208_06790.backwardEulerStep`,
  `Papers.arxiv_2208_06790.forwardEulerStep`:
  semidiscrete Galerkin, Backward Euler, and Forward Euler
  (line 219) discretizations with unique solvability on finite-dimensional `V_H`.
* `Papers.arxiv_2208_06790.splitProj₁`, `Papers.arxiv_2208_06790.splitProj₂`,
  `Papers.arxiv_2208_06790.IsPartiallyExplicitStep`,
  `Papers.arxiv_2208_06790.implicitStep₁`, `Papers.arxiv_2208_06790.explicitStep₂`,
  `Papers.arxiv_2208_06790.peTrajectory`:
  direct-sum projections on `V₁ ⊔ V₂` (`V₁ ⊓ V₂ = ⊥`), coupled partially explicit equations,
  unique step operators, and full multi-step trajectory initialized
  via Backward Euler at `n = 1`.
* `Papers.arxiv_2208_06790.energyBilin`, `Papers.arxiv_2208_06790.energySeminorm`,
  `Papers.arxiv_2208_06790.explicitEnergySup`:
  bilinear form `a(u, v) = ⟪f u, v⟫_ℝ`, energy seminorm `‖u‖_a`, and explicit-subspace Rayleigh
  quotient supremum in CFL condition `\label{conditionDeltat}`.

## Source correspondence

* `paper17.tex` (`arXiv:2208.06790v1`):
  * Section 2, Equations `\label{eq2_1}`, Example 1 (lines 195–203), Equations `\label{refsol}`,
    (2.6), `\label{pe2}`.
  * Section 3, energy seminorm `‖u‖_a` (line 408) and CFL ratio
    `\label{conditionDeltat}` (line 419).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream statement notes).
-/

public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2208_06790

/-! ### 1. Continuous Weak Formulation and Example 1 (Heat Equation Variational Derivative) -/

section ContinuousWeakForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak formulation `(u_t(t), v) + (f(u(t)), v) = (g(t), v)` for all `v ∈ V` (`\label{weakfor0}`,
`paper17.tex` line 186). -/
def IsWeakParabolicSolution (V : Submodule ℝ H) (f : H → H) (g : ℝ → H) (u u_t : ℝ → H)
    (t : ℝ) : Prop :=
  u t ∈ V ∧ ∀ v ∈ V, ⟪u_t t, v⟫_ℝ + ⟪f (u t), v⟫_ℝ = ⟪g t, v⟫_ℝ

@[simp, grind =]
theorem isWeakParabolicSolution_iff (V : Submodule ℝ H) (f : H → H) (g : ℝ → H) (u u_t : ℝ → H)
    (t : ℝ) :
    IsWeakParabolicSolution V f g u u_t t ↔
      u t ∈ V ∧ ∀ v ∈ V, ⟪u_t t, v⟫_ℝ + ⟪f (u t), v⟫_ℝ = ⟪g t, v⟫_ℝ := Iff.rfl

/-- Strict positivity `(f(v), v) > 0` for nonzero `v ∈ V` (`\label{assumptionf}`, `paper17.tex`
line 193). -/
def IsStrictlyPositiveOn (V : Submodule ℝ H) (f : H → H) : Prop :=
  ∀ v ∈ V, v ≠ 0 → 0 < ⟪f v, v⟫_ℝ

@[simp, grind =]
theorem isStrictlyPositiveOn_iff (V : Submodule ℝ H) (f : H → H) :
    IsStrictlyPositiveOn V f ↔ ∀ v ∈ V, v ≠ 0 → 0 < ⟪f v, v⟫_ℝ := Iff.rfl

end ContinuousWeakForm

section HeatExample

/-- Permeability-weighted Dirichlet energy `F(u) = (1 / 2) * a(u, u)` induced by a symmetric
continuous bilinear gradient form `a(u, v) = ∫_Ω κ ∇u · ∇v` (`paper17.tex` Example 1,
lines 195–199). -/
noncomputable def weightedDirichletEnergy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (u : V) : ℝ :=
  (1 / 2 : ℝ) * a u u

theorem weightedDirichletEnergy_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) :
    weightedDirichletEnergy a = fun u ↦ (1 / 2 : ℝ) * a u u := by
  rfl

@[simp, grind =]
theorem weightedDirichletEnergy_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    weightedDirichletEnergy a u = (1 / 2 : ℝ) * a u u := by
  rfl

/-- **Example 1 (Variational Derivative of Heat Energy, `paper17.tex` lines 195–199).**
For any symmetric continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ` (representing
`(u, v) ↦ ∫_Ω κ ∇u · ∇v` on `V = H¹(Ω)`), the Fréchet derivative of
`F(u) = (1 / 2) * a(u, u)` at `u` equals `a u ∈ V*`, i.e., `(δF / δu)(u)(v) = a(u, v)`. -/
theorem hasFDerivAt_weightedDirichletEnergy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ u v : V, a u v = a v u) (u : V) :
    HasFDerivAt (weightedDirichletEnergy a) (a u) u := by
  have hbilin := a.hasFDerivAt_of_bilinear (hasFDerivAt_id u) (hasFDerivAt_id u)
  have hsum : (1 / 2 : ℝ) •
      (a.precompR V u (ContinuousLinearMap.id ℝ V) +
        a.precompL V (ContinuousLinearMap.id ℝ V) u) = a u := by
    ext v
    change (1 / 2 : ℝ) * (a u v + a v u) = a u v
    rw [hsym v u]
    ring
  rw [weightedDirichletEnergy_def, ← hsum]
  exact hbilin.const_smul (1 / 2 : ℝ)

/-- **Example 1 (Homogeneous-Neumann Divergence Identity, `paper17.tex` lines 198–202).**
On an interval `[a, b]` with homogeneous Neumann boundary flux `flux a = flux b = 0` (where
`flux = κ u'`, compare `∇u · n = 0` on `∂Ω` in `paper17.tex` line 560), the bilinear form
`∫_a^b flux(x) v'(x) dx` equals `-∫_a^b flux'(x) v(x) dx`, identifying `f(u) = -(κ u')'` in weak
form `(u_t, v) - ((κ u')', v) = (g, v)`. -/
theorem heat_weak_form_ibp_1d {a b : ℝ} {flux flux' v v' : ℝ → ℝ}
    (hflux : ∀ x ∈ Set.uIcc a b, HasDerivAt flux (flux' x) x)
    (hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x)
    (hint1 : IntervalIntegrable flux' MeasureTheory.volume a b)
    (hint2 : IntervalIntegrable v' MeasureTheory.volume a b)
    (hbc_a : flux a = 0) (hbc_b : flux b = 0) :
    ∫ x in a..b, flux x * v' x = -∫ x in a..b, flux' x * v x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hflux hv hint1 hint2
  rw [hibp, hbc_a, hbc_b, zero_mul, zero_mul, sub_self, zero_sub]

end HeatExample

/-! ### 2. Semidiscrete FEM, Backward Euler, and Forward Euler Schemes -/

section StandardSchemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Semidiscrete finite-element weak equation `(u_{H, t}, v) + (f(u_H), v) = (g(t), v)` for all
`v ∈ V_H` (`\label{refsol}`, `paper17.tex` line 208). -/
def IsSemidiscreteFEM (V_H : Submodule ℝ H) (f : H → H) (g : ℝ → H) (u_H u_Ht : ℝ → H)
    (t : ℝ) : Prop :=
  IsWeakParabolicSolution V_H f g u_H u_Ht t

@[simp, grind =]
theorem isSemidiscreteFEM_iff (V_H : Submodule ℝ H) (f : H → H) (g : ℝ → H) (u_H u_Ht : ℝ → H)
    (t : ℝ) :
    IsSemidiscreteFEM V_H f g u_H u_Ht t ↔
      u_H t ∈ V_H ∧ ∀ v ∈ V_H, ⟪u_Ht t, v⟫_ℝ + ⟪f (u_H t), v⟫_ℝ = ⟪g t, v⟫_ℝ := Iff.rfl

/-- Backward Euler (implicit) step equation
`((u^{n+1}_H - u^n_H) / Δt, v) + (f(u^{n+1}_H), v) = (g(t^{n+1}), v)` for all `v ∈ V_H`
(`\label{refsol1}`, `paper17.tex` line 213). -/
def IsBackwardEulerStep (V_H : Submodule ℝ H) (f : H → H) (Δt : ℝ) (u_curr g_next u_next : H) :
    Prop :=
  u_next ∈ V_H ∧
    ∀ v ∈ V_H, ⟪Δt⁻¹ • (u_next - u_curr), v⟫_ℝ + ⟪f u_next, v⟫_ℝ = ⟪g_next, v⟫_ℝ

@[simp, grind =]
theorem isBackwardEulerStep_iff (V_H : Submodule ℝ H) (f : H → H) (Δt : ℝ)
    (u_curr g_next u_next : H) :
    IsBackwardEulerStep V_H f Δt u_curr g_next u_next ↔
      u_next ∈ V_H ∧
        ∀ v ∈ V_H, ⟪Δt⁻¹ • (u_next - u_curr), v⟫_ℝ + ⟪f u_next, v⟫_ℝ = ⟪g_next, v⟫_ℝ := Iff.rfl

/-- Forward Euler (explicit) step equation
`((u^{n+1}_H - u^n_H) / Δt, v) + (f(u^n_H), v) = (g(t^n), v)` for all `v ∈ V_H` (`paper17.tex`
line 219). -/
def IsForwardEulerStep (V_H : Submodule ℝ H) (f : H → H) (Δt : ℝ) (u_curr g_curr u_next : H) :
    Prop :=
  u_next ∈ V_H ∧
    ∀ v ∈ V_H, ⟪Δt⁻¹ • (u_next - u_curr), v⟫_ℝ + ⟪f u_curr, v⟫_ℝ = ⟪g_curr, v⟫_ℝ

@[simp, grind =]
theorem isForwardEulerStep_iff (V_H : Submodule ℝ H) (f : H → H) (Δt : ℝ)
    (u_curr g_curr u_next : H) :
    IsForwardEulerStep V_H f Δt u_curr g_curr u_next ↔
      u_next ∈ V_H ∧
        ∀ v ∈ V_H, ⟪Δt⁻¹ • (u_next - u_curr), v⟫_ℝ + ⟪f u_curr, v⟫_ℝ = ⟪g_curr, v⟫_ℝ := Iff.rfl

private noncomputable def implicitSubspaceBilin (V_H : Submodule ℝ H) [FiniteDimensional ℝ V_H]
    (f : H →ₗ[ℝ] H) (Δt : ℝ) : V_H →L[ℝ] V_H →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ Δt⁻¹ * ⟪(u : H), (v : H)⟫_ℝ + ⟪f (u : H), (v : H)⟫_ℝ
          map_add' := fun _ _ ↦ by simp [inner_add_right]; ring
          map_smul' := fun _ _ ↦ by simp [inner_smul_right]; ring }
      map_add' := fun _ _ ↦ by ext v; simp [inner_add_left, map_add]; ring
      map_smul' := fun _ _ ↦ by ext v; simp [inner_smul_left, map_smul]; ring }

private lemma isCoercive_implicitSubspaceBilin (V_H : Submodule ℝ H) [FiniteDimensional ℝ V_H]
    {f : H →ₗ[ℝ] H} (hf : ∀ v ∈ V_H, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    IsCoercive (implicitSubspaceBilin V_H f Δt) := by
  refine ⟨Δt⁻¹, inv_pos.mpr hΔt, fun v ↦ ?_⟩
  change Δt⁻¹ * ‖v‖ * ‖v‖ ≤ Δt⁻¹ * ⟪(v : H), (v : H)⟫_ℝ + ⟪f (v : H), (v : H)⟫_ℝ
  have hinner : ⟪(v : H), (v : H)⟫_ℝ = ‖v‖ * ‖v‖ := real_inner_self_eq_norm_mul_norm (v : H)
  have hfv : 0 ≤ ⟪f (v : H), (v : H)⟫_ℝ := hf (v : H) v.2
  rw [hinner]
  linarith

/-- Unique solvability of a linear implicit equation `(Δt⁻¹ u + f u, v) = (rhs, v)` on any
finite-dimensional subspace `W ≤ H` when `0 < Δt` and `f` is nonnegative on `W`. -/
theorem existsUnique_implicit_subspace_eq (W : Submodule ℝ H) [FiniteDimensional ℝ W]
    {f : H →ₗ[ℝ] H} (hf : ∀ v ∈ W, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt) (rhs : H) :
    ∃! u : H, u ∈ W ∧ ∀ v ∈ W, Δt⁻¹ * ⟪u, v⟫_ℝ + ⟪f u, v⟫_ℝ = ⟪rhs, v⟫_ℝ := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let ℓ : StrongDual ℝ W := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ⟪rhs, (v : H)⟫_ℝ
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
  obtain ⟨uW, huW, huniq⟩ := (isCoercive_implicitSubspaceBilin W hf hΔt).existsUnique_forall_eq ℓ
  refine ⟨(uW : H), ⟨uW.2, fun v hv ↦ huW ⟨v, hv⟩⟩, ?_⟩
  rintro y ⟨hyW, hy⟩
  exact congrArg Subtype.val (huniq ⟨y, hyW⟩ fun v ↦ hy (v : H) v.2)

/-- Canonical Backward Euler step solution `u^{n+1}_H ∈ V_H` solving `\label{refsol1}` for linear
nonnegative `f` and `0 < Δt`. -/
noncomputable def backwardEulerStep (V_H : Submodule ℝ H) [FiniteDimensional ℝ V_H]
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V_H, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u_curr g_next : H) : H :=
  (existsUnique_implicit_subspace_eq V_H hf hΔt (Δt⁻¹ • u_curr + g_next)).choose

/-- Membership `backwardEulerStep ... ∈ V_H`. -/
theorem backwardEulerStep_mem (V_H : Submodule ℝ H) [FiniteDimensional ℝ V_H]
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V_H, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u_curr g_next : H) :
    backwardEulerStep V_H f hf hΔt u_curr g_next ∈ V_H :=
  (existsUnique_implicit_subspace_eq V_H hf hΔt (Δt⁻¹ • u_curr + g_next)).choose_spec.1.1

/-- Variational specification of `backwardEulerStep`: satisfies `IsBackwardEulerStep`. -/
theorem isBackwardEulerStep_backwardEulerStep (V_H : Submodule ℝ H) [FiniteDimensional ℝ V_H]
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V_H, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u_curr g_next : H) :
    IsBackwardEulerStep V_H f Δt u_curr g_next
      (backwardEulerStep V_H f hf hΔt u_curr g_next) := by
  have hspec :=
    (existsUnique_implicit_subspace_eq V_H hf hΔt (Δt⁻¹ • u_curr + g_next)).choose_spec.1
  refine ⟨hspec.1, fun v hv ↦ ?_⟩
  have hv_eq : Δt⁻¹ * ⟪backwardEulerStep V_H f hf hΔt u_curr g_next, v⟫_ℝ +
      ⟪f (backwardEulerStep V_H f hf hΔt u_curr g_next), v⟫_ℝ =
      ⟪Δt⁻¹ • u_curr + g_next, v⟫_ℝ := hspec.2 v hv
  rw [inner_add_left, real_inner_smul_left] at hv_eq
  rw [real_inner_smul_left, inner_sub_left]
  linarith

/-- Uniqueness of the Backward Euler step solution in `V_H`. -/
theorem eq_backwardEulerStep_of_isBackwardEulerStep (V_H : Submodule ℝ H) [FiniteDimensional ℝ V_H]
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V_H, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    {u_curr g_next u_next : H} (hu : IsBackwardEulerStep V_H f Δt u_curr g_next u_next) :
    u_next = backwardEulerStep V_H f hf hΔt u_curr g_next := by
  refine (existsUnique_implicit_subspace_eq V_H hf hΔt (Δt⁻¹ • u_curr + g_next)).choose_spec.2
    u_next ⟨hu.1, fun v hv ↦ ?_⟩
  have hv_eq := hu.2 v hv
  rw [real_inner_smul_left, inner_sub_left] at hv_eq
  rw [inner_add_left, real_inner_smul_left]
  linarith

/-- Canonical Forward Euler step solution `u^{n+1}_H ∈ V_H` solving line 219 via orthogonal
projection onto `V_H`. -/
noncomputable def forwardEulerStep (V_H : Submodule ℝ H) [FiniteDimensional ℝ V_H]
    (f : H → H) (Δt : ℝ) (u_curr g_curr : H) : H :=
  let _ : CompleteSpace V_H := FiniteDimensional.completeSpace ℝ V_H
  V_H.starProjection (u_curr + Δt • (g_curr - f u_curr))

/-- Variational specification of `forwardEulerStep` when `Δt ≠ 0`. -/
theorem isForwardEulerStep_forwardEulerStep (V_H : Submodule ℝ H) [FiniteDimensional ℝ V_H]
    (f : H → H) {Δt : ℝ} (hΔt : Δt ≠ 0) (u_curr g_curr : H) :
    IsForwardEulerStep V_H f Δt u_curr g_curr (forwardEulerStep V_H f Δt u_curr g_curr) := by
  have : CompleteSpace V_H := FiniteDimensional.completeSpace ℝ V_H
  let w := u_curr + Δt • (g_curr - f u_curr)
  have hmem : (V_H.starProjection w : H) ∈ V_H := V_H.starProjection_apply_mem w
  refine ⟨hmem, fun v hv ↦ ?_⟩
  have horth : ⟪w - V_H.starProjection w, v⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hv (V_H.sub_starProjection_mem_orthogonal w)
  have hproj : ⟪(V_H.starProjection w : H), v⟫_ℝ = ⟪w, v⟫_ℝ := by
    rw [inner_sub_left] at horth; linarith
  change ⟪Δt⁻¹ • ((V_H.starProjection w : H) - u_curr), v⟫_ℝ + ⟪f u_curr, v⟫_ℝ = ⟪g_curr, v⟫_ℝ
  rw [real_inner_smul_left, inner_sub_left, hproj]
  simp only [w, inner_add_left, real_inner_smul_left, inner_sub_left]
  field_simp [hΔt]
  ring

end StandardSchemes

/-! ### 3. Direct-Sum Splitting and Partially Explicit Scheme (`\label{pe1}`–`\label{pe2}`) -/

section PartiallyExplicit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma existsUnique_split_of_inf_eq_bot {V₁ V₂ : Submodule ℝ H} (hdisj : V₁ ⊓ V₂ = ⊥)
    (u : ↥(V₁ ⊔ V₂)) :
    ∃! p : H × H, p.1 ∈ V₁ ∧ p.2 ∈ V₂ ∧ p.1 + p.2 = (u : H) := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp u.2
  refine ⟨(u₁, u₂), ⟨hu₁, hu₂, hsum⟩, ?_⟩
  rintro ⟨w₁, w₂⟩ ⟨hw₁, hw₂, hwsum⟩
  have hdiff : w₁ - u₁ = u₂ - w₂ := by
    have heq : w₁ + w₂ = u₂ + u₁ := (hwsum.trans hsum.symm).trans (add_comm u₁ u₂)
    exact sub_eq_sub_iff_add_eq_add.mpr heq
  have hmem : w₁ - u₁ ∈ V₁ ⊓ V₂ :=
    ⟨V₁.sub_mem hw₁ hu₁, hdiff ▸ V₂.sub_mem hu₂ hw₂⟩
  rw [hdisj, Submodule.mem_bot, sub_eq_zero] at hmem
  have hmem₂ : w₂ = u₂ := by
    rw [hmem, sub_self] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  exact Prod.ext hmem hmem₂

/-- First direct-sum projection `V₁ ⊔ V₂ →ₗ[ℝ] H` landing in `V₁` when `V₁ ⊓ V₂ = ⊥`. -/
noncomputable def splitProj₁ {V₁ V₂ : Submodule ℝ H} (hdisj : V₁ ⊓ V₂ = ⊥) :
    ↥(V₁ ⊔ V₂) →ₗ[ℝ] H where
  toFun u := (existsUnique_split_of_inf_eq_bot hdisj u).choose.1
  map_add' u v := by
    let pu := (existsUnique_split_of_inf_eq_bot hdisj u).choose
    let pv := (existsUnique_split_of_inf_eq_bot hdisj v).choose
    have hu : pu.1 ∈ V₁ ∧ pu.2 ∈ V₂ ∧ pu.1 + pu.2 = (u : H) :=
      (existsUnique_split_of_inf_eq_bot hdisj u).choose_spec.1
    have hv : pv.1 ∈ V₁ ∧ pv.2 ∈ V₂ ∧ pv.1 + pv.2 = (v : H) :=
      (existsUnique_split_of_inf_eq_bot hdisj v).choose_spec.1
    have hsum : (pu.1 + pv.1) + (pu.2 + pv.2) = ((u + v : ↥(V₁ ⊔ V₂)) : H) := by
      calc
        (pu.1 + pv.1) + (pu.2 + pv.2) = (pu.1 + pu.2) + (pv.1 + pv.2) := by abel
        _ = (u : H) + (v : H) := by rw [hu.2.2, hv.2.2]
        _ = ((u + v : ↥(V₁ ⊔ V₂)) : H) := rfl
    have huv := (existsUnique_split_of_inf_eq_bot hdisj (u + v)).choose_spec.2
      (pu.1 + pv.1, pu.2 + pv.2) ⟨V₁.add_mem hu.1 hv.1, V₂.add_mem hu.2.1 hv.2.1, hsum⟩
    exact (congrArg Prod.fst huv).symm
  map_smul' c u := by
    let pu := (existsUnique_split_of_inf_eq_bot hdisj u).choose
    have hu : pu.1 ∈ V₁ ∧ pu.2 ∈ V₂ ∧ pu.1 + pu.2 = (u : H) :=
      (existsUnique_split_of_inf_eq_bot hdisj u).choose_spec.1
    have hsum : c • pu.1 + c • pu.2 = ((c • u : ↥(V₁ ⊔ V₂)) : H) := by
      rw [← smul_add, hu.2.2]
      rfl
    have hcu := (existsUnique_split_of_inf_eq_bot hdisj (c • u)).choose_spec.2
      (c • pu.1, c • pu.2) ⟨V₁.smul_mem c hu.1, V₂.smul_mem c hu.2.1, hsum⟩
    exact (congrArg Prod.fst hcu).symm

/-- Second direct-sum projection `V₁ ⊔ V₂ →ₗ[ℝ] H` landing in `V₂` when `V₁ ⊓ V₂ = ⊥`. -/
noncomputable def splitProj₂ {V₁ V₂ : Submodule ℝ H} (hdisj : V₁ ⊓ V₂ = ⊥) :
    ↥(V₁ ⊔ V₂) →ₗ[ℝ] H where
  toFun u := (existsUnique_split_of_inf_eq_bot hdisj u).choose.2
  map_add' u v := by
    let pu := (existsUnique_split_of_inf_eq_bot hdisj u).choose
    let pv := (existsUnique_split_of_inf_eq_bot hdisj v).choose
    have hu : pu.1 ∈ V₁ ∧ pu.2 ∈ V₂ ∧ pu.1 + pu.2 = (u : H) :=
      (existsUnique_split_of_inf_eq_bot hdisj u).choose_spec.1
    have hv : pv.1 ∈ V₁ ∧ pv.2 ∈ V₂ ∧ pv.1 + pv.2 = (v : H) :=
      (existsUnique_split_of_inf_eq_bot hdisj v).choose_spec.1
    have hsum : (pu.1 + pv.1) + (pu.2 + pv.2) = ((u + v : ↥(V₁ ⊔ V₂)) : H) := by
      calc
        (pu.1 + pv.1) + (pu.2 + pv.2) = (pu.1 + pu.2) + (pv.1 + pv.2) := by abel
        _ = (u : H) + (v : H) := by rw [hu.2.2, hv.2.2]
        _ = ((u + v : ↥(V₁ ⊔ V₂)) : H) := rfl
    have huv := (existsUnique_split_of_inf_eq_bot hdisj (u + v)).choose_spec.2
      (pu.1 + pv.1, pu.2 + pv.2) ⟨V₁.add_mem hu.1 hv.1, V₂.add_mem hu.2.1 hv.2.1, hsum⟩
    exact (congrArg Prod.snd huv).symm
  map_smul' c u := by
    let pu := (existsUnique_split_of_inf_eq_bot hdisj u).choose
    have hu : pu.1 ∈ V₁ ∧ pu.2 ∈ V₂ ∧ pu.1 + pu.2 = (u : H) :=
      (existsUnique_split_of_inf_eq_bot hdisj u).choose_spec.1
    have hsum : c • pu.1 + c • pu.2 = ((c • u : ↥(V₁ ⊔ V₂)) : H) := by
      rw [← smul_add, hu.2.2]
      rfl
    have hcu := (existsUnique_split_of_inf_eq_bot hdisj (c • u)).choose_spec.2
      (c • pu.1, c • pu.2) ⟨V₁.smul_mem c hu.1, V₂.smul_mem c hu.2.1, hsum⟩
    exact (congrArg Prod.snd hcu).symm

/-- `splitProj₁ hdisj u` belongs to `V₁`. -/
theorem splitProj₁_mem {V₁ V₂ : Submodule ℝ H} (hdisj : V₁ ⊓ V₂ = ⊥) (u : ↥(V₁ ⊔ V₂)) :
    splitProj₁ hdisj u ∈ V₁ :=
  (existsUnique_split_of_inf_eq_bot hdisj u).choose_spec.1.1

/-- `splitProj₂ hdisj u` belongs to `V₂`. -/
theorem splitProj₂_mem {V₁ V₂ : Submodule ℝ H} (hdisj : V₁ ⊓ V₂ = ⊥) (u : ↥(V₁ ⊔ V₂)) :
    splitProj₂ hdisj u ∈ V₂ :=
  (existsUnique_split_of_inf_eq_bot hdisj u).choose_spec.1.2.1

/-- Direct-sum reconstruction `splitProj₁ hdisj u + splitProj₂ hdisj u = u`. -/
@[simp, grind =]
theorem splitProj₁_add_splitProj₂ {V₁ V₂ : Submodule ℝ H} (hdisj : V₁ ⊓ V₂ = ⊥)
    (u : ↥(V₁ ⊔ V₂)) :
    splitProj₁ hdisj u + splitProj₂ hdisj u = (u : H) :=
  (existsUnique_split_of_inf_eq_bot hdisj u).choose_spec.1.2.2

/-- Uniqueness of direct-sum components `u = u₁ + u₂` with `u₁ ∈ V₁`, `u₂ ∈ V₂` when `V₁ ⊓ V₂ = ⊥`.
-/
theorem eq_splitProj_of_add_eq {V₁ V₂ : Submodule ℝ H} (hdisj : V₁ ⊓ V₂ = ⊥)
    {u : ↥(V₁ ⊔ V₂)} {u₁ u₂ : H} (hu₁ : u₁ ∈ V₁) (hu₂ : u₂ ∈ V₂) (hsum : u₁ + u₂ = (u : H)) :
    u₁ = splitProj₁ hdisj u ∧ u₂ = splitProj₂ hdisj u := by
  have heq := (existsUnique_split_of_inf_eq_bot hdisj u).choose_spec.2 (u₁, u₂) ⟨hu₁, hu₂, hsum⟩
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Partially explicit coupled step equations (`\label{pe1}` and `\label{pe2}`, `paper17.tex`
lines 236–239 and 748–750). -/
def IsPartiallyExplicitStep (V₁ V₂ : Submodule ℝ H) (f : H → H) (Δt : ℝ)
    (u₁_curr u₁_prev u₂_curr u₂_prev g_curr u₁_next u₂_next : H) : Prop :=
  u₁_next ∈ V₁ ∧ u₂_next ∈ V₂ ∧
    (∀ v₁ ∈ V₁,
      ⟪Δt⁻¹ • (u₁_next - u₁_curr) + Δt⁻¹ • (u₂_curr - u₂_prev), v₁⟫_ℝ +
        ⟪f (u₁_next + u₂_curr), v₁⟫_ℝ = ⟪g_curr, v₁⟫_ℝ) ∧
    (∀ v₂ ∈ V₂,
      ⟪Δt⁻¹ • (u₁_curr - u₁_prev) + Δt⁻¹ • (u₂_next - u₂_curr), v₂⟫_ℝ +
        ⟪f (u₁_next + u₂_curr), v₂⟫_ℝ = ⟪g_curr, v₂⟫_ℝ)

@[simp, grind =]
theorem isPartiallyExplicitStep_iff (V₁ V₂ : Submodule ℝ H) (f : H → H) (Δt : ℝ)
    (u₁_curr u₁_prev u₂_curr u₂_prev g_curr u₁_next u₂_next : H) :
    IsPartiallyExplicitStep V₁ V₂ f Δt u₁_curr u₁_prev u₂_curr u₂_prev g_curr u₁_next u₂_next ↔
      u₁_next ∈ V₁ ∧ u₂_next ∈ V₂ ∧
        (∀ v₁ ∈ V₁,
          ⟪Δt⁻¹ • (u₁_next - u₁_curr) + Δt⁻¹ • (u₂_curr - u₂_prev), v₁⟫_ℝ +
            ⟪f (u₁_next + u₂_curr), v₁⟫_ℝ = ⟪g_curr, v₁⟫_ℝ) ∧
        (∀ v₂ ∈ V₂,
          ⟪Δt⁻¹ • (u₁_curr - u₁_prev) + Δt⁻¹ • (u₂_next - u₂_curr), v₂⟫_ℝ +
            ⟪f (u₁_next + u₂_curr), v₂⟫_ℝ = ⟪g_curr, v₂⟫_ℝ) := Iff.rfl

/-- Canonical implicit `V₁`-component update `u^{n+1}_{H, 1} ∈ V₁` solving `\label{pe1}` for linear
`f` nonnegative on `V₁` and `0 < Δt`. -/
noncomputable def implicitStep₁ (V₁ : Submodule ℝ H) [FiniteDimensional ℝ V₁]
    (f : H →ₗ[ℝ] H) (hf₁ : ∀ v₁ ∈ V₁, 0 ≤ ⟪f v₁, v₁⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_curr u₂_curr u₂_prev g_curr : H) : H :=
  (existsUnique_implicit_subspace_eq V₁ hf₁ hΔt
    (g_curr + Δt⁻¹ • u₁_curr - Δt⁻¹ • (u₂_curr - u₂_prev) - f u₂_curr)).choose

/-- Membership `implicitStep₁ ... ∈ V₁`. -/
theorem implicitStep₁_mem (V₁ : Submodule ℝ H) [FiniteDimensional ℝ V₁]
    (f : H →ₗ[ℝ] H) (hf₁ : ∀ v₁ ∈ V₁, 0 ≤ ⟪f v₁, v₁⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_curr u₂_curr u₂_prev g_curr : H) :
    implicitStep₁ V₁ f hf₁ hΔt u₁_curr u₂_curr u₂_prev g_curr ∈ V₁ :=
  (existsUnique_implicit_subspace_eq V₁ hf₁ hΔt
    (g_curr + Δt⁻¹ • u₁_curr - Δt⁻¹ • (u₂_curr - u₂_prev) - f u₂_curr)).choose_spec.1.1

/-- Variational equation `\label{pe1}` satisfied by `implicitStep₁`. -/
theorem implicitStep₁_spec (V₁ : Submodule ℝ H) [FiniteDimensional ℝ V₁]
    (f : H →ₗ[ℝ] H) (hf₁ : ∀ v₁ ∈ V₁, 0 ≤ ⟪f v₁, v₁⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_curr u₂_curr u₂_prev g_curr : H) {v₁ : H} (hv₁ : v₁ ∈ V₁) :
    ⟪Δt⁻¹ • (implicitStep₁ V₁ f hf₁ hΔt u₁_curr u₂_curr u₂_prev g_curr - u₁_curr) +
        Δt⁻¹ • (u₂_curr - u₂_prev), v₁⟫_ℝ +
      ⟪f (implicitStep₁ V₁ f hf₁ hΔt u₁_curr u₂_curr u₂_prev g_curr + u₂_curr), v₁⟫_ℝ =
      ⟪g_curr, v₁⟫_ℝ := by
  have hspec : Δt⁻¹ * ⟪implicitStep₁ V₁ f hf₁ hΔt u₁_curr u₂_curr u₂_prev g_curr, v₁⟫_ℝ +
      ⟪f (implicitStep₁ V₁ f hf₁ hΔt u₁_curr u₂_curr u₂_prev g_curr), v₁⟫_ℝ =
      ⟪g_curr + Δt⁻¹ • u₁_curr - Δt⁻¹ • (u₂_curr - u₂_prev) - f u₂_curr, v₁⟫_ℝ :=
    (existsUnique_implicit_subspace_eq V₁ hf₁ hΔt
      (g_curr + Δt⁻¹ • u₁_curr - Δt⁻¹ • (u₂_curr - u₂_prev) - f u₂_curr)).choose_spec.1.2 v₁ hv₁
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, map_add] at hspec ⊢
  linarith

/-- Canonical explicit `V₂`-component update `u^{n+1}_{H, 2} ∈ V₂` solving `\label{pe2}` for any
given (computed or neural-network predicted) `u₁_next` and general operator `f : H → H`. -/
noncomputable def explicitStep₂ (V₂ : Submodule ℝ H) [FiniteDimensional ℝ V₂]
    (f : H → H) (Δt : ℝ) (u₁_next u₁_curr u₁_prev u₂_curr g_curr : H) : H :=
  let _ : CompleteSpace V₂ := FiniteDimensional.completeSpace ℝ V₂
  V₂.starProjection
    (V₂.starProjection u₂_curr + Δt • (g_curr - f (u₁_next + u₂_curr)) - (u₁_curr - u₁_prev))

/-- Membership `explicitStep₂ ... ∈ V₂`. -/
theorem explicitStep₂_mem (V₂ : Submodule ℝ H) [FiniteDimensional ℝ V₂]
    (f : H → H) (Δt : ℝ) (u₁_next u₁_curr u₁_prev u₂_curr g_curr : H) :
    explicitStep₂ V₂ f Δt u₁_next u₁_curr u₁_prev u₂_curr g_curr ∈ V₂ := by
  have : CompleteSpace V₂ := FiniteDimensional.completeSpace ℝ V₂
  exact V₂.starProjection_apply_mem _

/-- Variational equation `\label{pe2}` satisfied by `explicitStep₂` when `Δt ≠ 0`. -/
theorem explicitStep₂_spec (V₂ : Submodule ℝ H) [FiniteDimensional ℝ V₂]
    (f : H → H) {Δt : ℝ} (hΔt : Δt ≠ 0) (u₁_next u₁_curr u₁_prev u₂_curr g_curr : H)
    {v₂ : H} (hv₂ : v₂ ∈ V₂) :
    ⟪Δt⁻¹ • (u₁_curr - u₁_prev) +
        Δt⁻¹ • (explicitStep₂ V₂ f Δt u₁_next u₁_curr u₁_prev u₂_curr g_curr - u₂_curr), v₂⟫_ℝ +
      ⟪f (u₁_next + u₂_curr), v₂⟫_ℝ = ⟪g_curr, v₂⟫_ℝ := by
  have : CompleteSpace V₂ := FiniteDimensional.completeSpace ℝ V₂
  let w := (V₂.starProjection u₂_curr : H) + Δt • (g_curr - f (u₁_next + u₂_curr)) -
    (u₁_curr - u₁_prev)
  have horth_w : ⟪w - V₂.starProjection w, v₂⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hv₂ (V₂.sub_starProjection_mem_orthogonal w)
  have horth_u : ⟪u₂_curr - V₂.starProjection u₂_curr, v₂⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hv₂ (V₂.sub_starProjection_mem_orthogonal u₂_curr)
  have hw_eq : ⟪(V₂.starProjection w : H), v₂⟫_ℝ = ⟪w, v₂⟫_ℝ := by
    rw [inner_sub_left] at horth_w; linarith
  have hu_eq : ⟪(V₂.starProjection u₂_curr : H), v₂⟫_ℝ = ⟪u₂_curr, v₂⟫_ℝ := by
    rw [inner_sub_left] at horth_u; linarith
  change ⟪Δt⁻¹ • (u₁_curr - u₁_prev) + Δt⁻¹ • ((V₂.starProjection w : H) - u₂_curr), v₂⟫_ℝ +
    ⟪f (u₁_next + u₂_curr), v₂⟫_ℝ = ⟪g_curr, v₂⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left,
    hw_eq]
  simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left, hu_eq]
  field_simp [hΔt]
  ring

/-- Together, `(implicitStep₁, explicitStep₂)` satisfies `IsPartiallyExplicitStep` (`\label{pe1}`
and `\label{pe2}`). -/
theorem isPartiallyExplicitStep_implicit_explicit (V₁ V₂ : Submodule ℝ H)
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (f : H →ₗ[ℝ] H) (hf₁ : ∀ v₁ ∈ V₁, 0 ≤ ⟪f v₁, v₁⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_curr u₁_prev u₂_curr u₂_prev g_curr : H) :
    let u₁_next := implicitStep₁ V₁ f hf₁ hΔt u₁_curr u₂_curr u₂_prev g_curr
    let u₂_next := explicitStep₂ V₂ f Δt u₁_next u₁_curr u₁_prev u₂_curr g_curr
    IsPartiallyExplicitStep V₁ V₂ f Δt u₁_curr u₁_prev u₂_curr u₂_prev g_curr u₁_next u₂_next := by
  intro u₁_next u₂_next
  exact ⟨implicitStep₁_mem V₁ f hf₁ hΔt u₁_curr u₂_curr u₂_prev g_curr,
    explicitStep₂_mem V₂ f Δt u₁_next u₁_curr u₁_prev u₂_curr g_curr,
    fun _ hv₁ ↦ implicitStep₁_spec V₁ f hf₁ hΔt u₁_curr u₂_curr u₂_prev g_curr hv₁,
    fun _ hv₂ ↦ explicitStep₂_spec V₂ f hΔt.ne' u₁_next u₁_curr u₁_prev u₂_curr g_curr hv₂⟩

/-- Full discrete trajectory `(u_1^n, u_2^n)` (`n ∈ ℕ`) of the partially explicit scheme
(`paper17.tex` lines 337 and 684–756):
* `n = 0`: given initial split `(u₁_init, u₂_init)`;
* `n = 1`: Backward Euler step `u¹ ∈ V₁ ⊔ V₂` at `t¹` (`g 1`) split via `(splitProj₁, splitProj₂)`;
* `m + 2`: partially explicit step (`\label{pe1}`–`\label{pe2}`) with source `g (m + 1)`. -/
noncomputable def peTrajectory {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g : ℕ → H) : ℕ → H × H
  | 0 => (u₁_init, u₂_init)
  | 1 =>
      let _ : FiniteDimensional ℝ ↥(V₁ ⊔ V₂) := Submodule.finiteDimensional_sup V₁ V₂
      let u₁_total : ↥(V₁ ⊔ V₂) :=
        ⟨backwardEulerStep (V₁ ⊔ V₂) f hf hΔt (u₁_init + u₂_init) (g 1),
          backwardEulerStep_mem (V₁ ⊔ V₂) f hf hΔt (u₁_init + u₂_init) (g 1)⟩
      (splitProj₁ hdisj u₁_total, splitProj₂ hdisj u₁_total)
  | m + 2 =>
      let prev := peTrajectory hdisj f hf hΔt u₁_init u₂_init g m
      let curr := peTrajectory hdisj f hf hΔt u₁_init u₂_init g (m + 1)
      let hf₁ : ∀ v₁ ∈ V₁, 0 ≤ ⟪f v₁, v₁⟫_ℝ := fun v₁ hv₁ ↦ hf v₁ (Submodule.mem_sup_left hv₁)
      let next₁ := implicitStep₁ V₁ f hf₁ hΔt curr.1 curr.2 prev.2 (g (m + 1))
      let next₂ := explicitStep₂ V₂ f Δt next₁ curr.1 prev.1 curr.2 (g (m + 1))
      (next₁, next₂)

@[simp, grind =]
theorem peTrajectory_zero {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g : ℕ → H) :
    peTrajectory hdisj f hf hΔt u₁_init u₂_init g 0 = (u₁_init, u₂_init) := by
  rfl

@[simp, grind =]
theorem peTrajectory_succ_succ {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g : ℕ → H) (m : ℕ) :
    peTrajectory hdisj f hf hΔt u₁_init u₂_init g (m + 2) =
      let prev := peTrajectory hdisj f hf hΔt u₁_init u₂_init g m
      let curr := peTrajectory hdisj f hf hΔt u₁_init u₂_init g (m + 1)
      let hf₁ : ∀ v₁ ∈ V₁, 0 ≤ ⟪f v₁, v₁⟫_ℝ := fun v₁ hv₁ ↦ hf v₁ (Submodule.mem_sup_left hv₁)
      let next₁ := implicitStep₁ V₁ f hf₁ hΔt curr.1 curr.2 prev.2 (g (m + 1))
      let next₂ := explicitStep₂ V₂ f Δt next₁ curr.1 prev.1 curr.2 (g (m + 1))
      (next₁, next₂) := by
  rfl

/-- At `n = 1`, `peTrajectory` lies in `V₁ × V₂` and sums to the Backward Euler step solution at
`t¹`. -/
theorem peTrajectory_one_spec {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g : ℕ → H) :
    let p := peTrajectory hdisj f hf hΔt u₁_init u₂_init g 1
    p.1 ∈ V₁ ∧ p.2 ∈ V₂ ∧
      IsBackwardEulerStep (V₁ ⊔ V₂) f Δt (u₁_init + u₂_init) (g 1) (p.1 + p.2) := by
  have : FiniteDimensional ℝ ↥(V₁ ⊔ V₂) := Submodule.finiteDimensional_sup V₁ V₂
  let u₁_total : ↥(V₁ ⊔ V₂) :=
    ⟨backwardEulerStep (V₁ ⊔ V₂) f hf hΔt (u₁_init + u₂_init) (g 1),
      backwardEulerStep_mem (V₁ ⊔ V₂) f hf hΔt (u₁_init + u₂_init) (g 1)⟩
  refine ⟨splitProj₁_mem hdisj u₁_total, splitProj₂_mem hdisj u₁_total, ?_⟩
  change IsBackwardEulerStep (V₁ ⊔ V₂) f Δt (u₁_init + u₂_init) (g 1)
    (splitProj₁ hdisj u₁_total + splitProj₂ hdisj u₁_total)
  rw [splitProj₁_add_splitProj₂ hdisj u₁_total]
  exact isBackwardEulerStep_backwardEulerStep (V₁ ⊔ V₂) f hf hΔt (u₁_init + u₂_init) (g 1)

/-- For every step `m + 1 ≥ 1` producing `m + 2`, `peTrajectory` satisfies
`IsPartiallyExplicitStep` (`\label{pe1}` and `\label{pe2}`) with source `g (m + 1)`. -/
theorem peTrajectory_succ_succ_spec {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g : ℕ → H) (m : ℕ) :
    let prev := peTrajectory hdisj f hf hΔt u₁_init u₂_init g m
    let curr := peTrajectory hdisj f hf hΔt u₁_init u₂_init g (m + 1)
    let next := peTrajectory hdisj f hf hΔt u₁_init u₂_init g (m + 2)
    IsPartiallyExplicitStep V₁ V₂ f Δt curr.1 prev.1 curr.2 prev.2 (g (m + 1)) next.1 next.2 :=
  isPartiallyExplicitStep_implicit_explicit V₁ V₂ f
    (fun v₁ hv₁ ↦ hf v₁ (Submodule.mem_sup_left hv₁)) hΔt _ _ _ _ (g (m + 1))

/-- Component `u_1^n ∈ V₁` for every `n ≥ 1`. -/
theorem peTrajectory_fst_mem {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g : ℕ → H) {n : ℕ} (hn : 1 ≤ n) :
    (peTrajectory hdisj f hf hΔt u₁_init u₂_init g n).1 ∈ V₁ := by
  match n with
  | 0 => omega
  | 1 => exact (peTrajectory_one_spec hdisj f hf hΔt u₁_init u₂_init g).1
  | m + 2 => exact (peTrajectory_succ_succ_spec hdisj f hf hΔt u₁_init u₂_init g m).1

/-- Component `u_2^n ∈ V₂` for every `n ≥ 1`. -/
theorem peTrajectory_snd_mem {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g : ℕ → H) {n : ℕ} (hn : 1 ≤ n) :
    (peTrajectory hdisj f hf hΔt u₁_init u₂_init g n).2 ∈ V₂ := by
  match n with
  | 0 => omega
  | 1 => exact (peTrajectory_one_spec hdisj f hf hΔt u₁_init u₂_init g).2.1
  | m + 2 => exact (peTrajectory_succ_succ_spec hdisj f hf hΔt u₁_init u₂_init g m).2.1

end PartiallyExplicit

/-! ### 4. Energy Form, Energy Seminorm, and Explicit-Subspace Rayleigh Supremum -/

section EnergyAndCFL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bilinear energy form `a(u, v) := ⟪f u, v⟫_ℝ` associated to a linear operator `f : H →ₗ[ℝ] H`
(`paper17.tex` lines 408 and 675). -/
def energyBilin (f : H →ₗ[ℝ] H) : LinearMap.BilinForm ℝ H :=
  { toFun := fun u ↦
      { toFun := fun v ↦ ⟪f u, v⟫_ℝ
        map_add' := fun _ _ ↦ inner_add_right _ _ _
        map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
    map_add' := fun _ _ ↦ by ext v; simp [map_add, inner_add_left]
    map_smul' := fun _ _ ↦ by ext v; simp [map_smul, inner_smul_left] }

@[simp, grind =]
theorem energyBilin_apply (f : H →ₗ[ℝ] H) (u v : H) :
    energyBilin f u v = ⟪f u, v⟫_ℝ := by
  rfl

/-- Energy seminorm/norm `‖u‖_a := √(a(u, u)) = √⟪f u, u⟫_ℝ` (`paper17.tex` lines 408 and 675). -/
noncomputable def energySeminorm (f : H →ₗ[ℝ] H) (u : H) : ℝ :=
  Real.sqrt (energyBilin f u u)

theorem energySeminorm_def (f : H →ₗ[ℝ] H) :
    energySeminorm f = fun u ↦ Real.sqrt ⟪f u, u⟫_ℝ := by
  rfl

@[simp, grind =]
theorem energySeminorm_apply (f : H →ₗ[ℝ] H) (u : H) :
    energySeminorm f u = Real.sqrt ⟪f u, u⟫_ℝ := by
  rfl

theorem energySeminorm_zero (f : H →ₗ[ℝ] H) :
    energySeminorm f 0 = 0 := by
  simp [energySeminorm_apply]

theorem sq_energySeminorm {f : H →ₗ[ℝ] H} {u : H} (hu : 0 ≤ ⟪f u, u⟫_ℝ) :
    energySeminorm f u ^ 2 = ⟪f u, u⟫_ℝ := by
  rw [energySeminorm_apply, Real.sq_sqrt hu]

/-- Explicit-subspace Rayleigh quotient supremum `sup_{0 ≠ v₂ ∈ V₂} ‖v₂‖_a² / ‖v₂‖²` appearing in
the CFL condition `\label{conditionDeltat}` and `\label{conditionDeltatAppendix}` (`paper17.tex`
lines 419 and 679). -/
noncomputable def explicitEnergySup (f : H →ₗ[ℝ] H) (V₂ : Submodule ℝ H) : ℝ :=
  sSup {r : ℝ | ∃ v₂ ∈ V₂, v₂ ≠ 0 ∧ energySeminorm f v₂ ^ 2 / ‖v₂‖ ^ 2 = r}

theorem explicitEnergySup_def (f : H →ₗ[ℝ] H) (V₂ : Submodule ℝ H) :
    explicitEnergySup f V₂ =
      sSup {r : ℝ | ∃ v₂ ∈ V₂, v₂ ≠ 0 ∧ energySeminorm f v₂ ^ 2 / ‖v₂‖ ^ 2 = r} := by
  rfl

end EnergyAndCFL

end Papers.arxiv_2208_06790

end
