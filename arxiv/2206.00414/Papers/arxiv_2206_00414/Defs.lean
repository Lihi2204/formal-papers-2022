module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dimensional and Dimensionless Incompressible Toner–Tu Equations

This module formalizes the physical and non-dimensionalized incompressible Toner–Tu (ITT)
equations on periodic Euclidean boxes `[0, L]^d` and `[0, 1]^d`, the flocking and viscous
characteristic velocity scales, the exact rescaling equivalence between dimensional and
dimensionless classical periodic solutions, spacetime smoothness constructors, and Leibniz time
differentiation of homogeneous periodic Sobolev energies `H_n(t)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_00414.DimensionalITT`,
  `Papers.arxiv_2206_00414.DimensionalITT.flockingVelocityScale`,
  `Papers.arxiv_2206_00414.DimensionalITT.viscousVelocityScale`.
* `Papers.arxiv_2206_00414.DimensionlessITT`,
  `Papers.arxiv_2206_00414.DimensionlessITT.activityParam`,
  `Papers.arxiv_2206_00414.DimensionalITT.toDimensionlessITT`.
* `Papers.arxiv_2206_00414.timeDerivVec`,
  `Papers.arxiv_2206_00414.IsDimensionalITTSolutionOn`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.of_contDiffOn`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.of_contDiff`.
* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.hasDerivAt_unitSobolevEnergy`,
  `Papers.arxiv_2206_00414.laplacian_const_smul`.
* `Papers.arxiv_2206_00414.rescaleVelocity`,
  `Papers.arxiv_2206_00414.rescalePressure`,
  `Papers.arxiv_2206_00414.isPeriodicITTSolutionOn_iff_dimensional`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{sec:dimless}`, `\label{ee2b}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Dimensional and Dimensionless Incompressible Toner–Tu Equations -/

/-- Physical coefficients `(L, \alpha, \nu, \beta, \lambda)` of the dimensional incompressible
Toner–Tu equations on the periodic box `[0, L]^d`. -/
@[ext]
structure DimensionalITT where
  /-- Spatial period `L > 0` of the periodic Euclidean box `[0, L]^d`. -/
  L : ℝ
  /-- Linear activity pumping rate `\alpha > 0`. -/
  α : ℝ
  /-- Kinematic viscosity `\nu > 0`. -/
  ν : ℝ
  /-- Cubic saturation coefficient `\beta > 0`. -/
  β : ℝ
  /-- Dimensionless self-advection coefficient `\lambda`. -/
  lam : ℝ
  /-- Positivity of the box side length `L`. -/
  L_pos : 0 < L
  /-- Positivity of the linear activity rate `\alpha`. -/
  α_pos : 0 < α
  /-- Positivity of the kinematic viscosity `\nu`. -/
  ν_pos : 0 < ν
  /-- Positivity of the cubic damping coefficient `\beta`. -/
  β_pos : 0 < β

/-- Characteristic flocking velocity scale `U_0 = \sqrt{\alpha / \beta}`. -/
def DimensionalITT.flockingVelocityScale (D : DimensionalITT) : ℝ :=
  Real.sqrt (D.α / D.β)

theorem DimensionalITT.flockingVelocityScale_def (D : DimensionalITT) :
    D.flockingVelocityScale = Real.sqrt (D.α / D.β) := by rfl

/-- Positivity of the characteristic flocking velocity scale `U_0 = \sqrt{\alpha / \beta}`. -/
theorem DimensionalITT.flockingVelocityScale_pos (D : DimensionalITT) :
    0 < D.flockingVelocityScale := Real.sqrt_pos.mpr (div_pos D.α_pos D.β_pos)

/-- Characteristic viscous velocity scale `U_0 = \nu / L`. -/
def DimensionalITT.viscousVelocityScale (D : DimensionalITT) : ℝ := D.ν / D.L

theorem DimensionalITT.viscousVelocityScale_def (D : DimensionalITT) :
    D.viscousVelocityScale = D.ν / D.L := by rfl

/-- Positivity of the characteristic viscous velocity scale `U_0 = \nu / L`. -/
theorem DimensionalITT.viscousVelocityScale_pos (D : DimensionalITT) :
    0 < D.viscousVelocityScale := div_pos D.ν_pos D.L_pos

/-- Dimensionless coefficients `(\alpha_0, \mathrm{Re}_\nu, \mathrm{Re}_\beta)` of the
incompressible Toner–Tu equations on the unit periodic box `[0, 1]^d`. -/
@[ext]
structure DimensionlessITT where
  /-- Dimensionless linear activity frequency `\alpha_0 > 0`. -/
  α₀ : ℝ
  /-- Viscous Reynolds number `\mathrm{Re}_\nu > 0`. -/
  Re_ν : ℝ
  /-- Cubic-friction Reynolds number `\mathrm{Re}_\beta > 0`. -/
  Re_β : ℝ
  /-- Positivity of the dimensionless activity frequency `\alpha_0`. -/
  α₀_pos : 0 < α₀
  /-- Positivity of the viscous Reynolds number `\mathrm{Re}_\nu`. -/
  Re_ν_pos : 0 < Re_ν
  /-- Positivity of the cubic Reynolds number `\mathrm{Re}_\beta`. -/
  Re_β_pos : 0 < Re_β

/-- Dimensionless activity parameter `\mathcal{A}_0 := \alpha_0 / \mathrm{Re}_\beta` governing
kinetic-energy equilibration. -/
def DimensionlessITT.activityParam (P : DimensionlessITT) : ℝ := P.α₀ / P.Re_β

theorem DimensionlessITT.activityParam_def (P : DimensionlessITT) :
    P.activityParam = P.α₀ / P.Re_β := by rfl

/-- Strict positivity of the dimensionless activity parameter `\mathcal{A}_0`. -/
theorem DimensionlessITT.activityParam_pos (P : DimensionlessITT) : 0 < P.activityParam :=
  div_pos P.α₀_pos P.Re_β_pos

/-- Nonnegativity of the dimensionless activity parameter `\mathcal{A}_0`. -/
theorem DimensionlessITT.activityParam_nonneg (P : DimensionlessITT) : 0 ≤ P.activityParam :=
  P.activityParam_pos.le

@[simp, grind =]
theorem DimensionlessITT.reBeta_mul_activityParam (P : DimensionlessITT) :
    P.Re_β * P.activityParam = P.α₀ :=
  mul_div_cancel₀ P.α₀ P.Re_β_pos.ne'

@[simp, grind =]
theorem DimensionlessITT.activityParam_mul_reBeta (P : DimensionlessITT) :
    P.activityParam * P.Re_β = P.α₀ := by
  rw [mul_comm, P.reBeta_mul_activityParam]

/-- Non-dimensionalization map assigning dimensionless Toner–Tu coefficients to `D`, a positive
reference velocity scale `U_0 > 0`, and nonzero advection coupling `\lambda \ne 0`. -/
def DimensionalITT.toDimensionlessITT (D : DimensionalITT) (U₀ : ℝ) (hU₀ : 0 < U₀)
    (hlam : D.lam ≠ 0) : DimensionlessITT where
  α₀ := D.L * D.α / U₀
  Re_ν := U₀ * D.L / D.ν
  Re_β := D.β * U₀ * D.L / D.lam ^ 2
  α₀_pos := div_pos (mul_pos D.L_pos D.α_pos) hU₀
  Re_ν_pos := div_pos (mul_pos hU₀ D.L_pos) D.ν_pos
  Re_β_pos := div_pos (mul_pos (mul_pos D.β_pos hU₀) D.L_pos) (sq_pos_of_ne_zero hlam)

@[simp, grind =]
theorem DimensionalITT.toDimensionlessITT_α₀ (D : DimensionalITT) (U₀ : ℝ) (hU₀ : 0 < U₀)
    (hlam : D.lam ≠ 0) : (D.toDimensionlessITT U₀ hU₀ hlam).α₀ = D.L * D.α / U₀ := by rfl

@[simp, grind =]
theorem DimensionalITT.toDimensionlessITT_Re_ν (D : DimensionalITT) (U₀ : ℝ) (hU₀ : 0 < U₀)
    (hlam : D.lam ≠ 0) : (D.toDimensionlessITT U₀ hU₀ hlam).Re_ν = U₀ * D.L / D.ν := by rfl

@[simp, grind =]
theorem DimensionalITT.toDimensionlessITT_Re_β (D : DimensionalITT) (U₀ : ℝ) (hU₀ : 0 < U₀)
    (hlam : D.lam ≠ 0) :
    (D.toDimensionlessITT U₀ hU₀ hlam).Re_β = D.β * U₀ * D.L / D.lam ^ 2 := by rfl

/-- Selecting the viscous velocity scale `U_0 = \nu / L` normalizes `\mathrm{Re}_\nu = 1`. -/
theorem DimensionalITT.toDimensionlessITT_viscousVelocityScale_reNu (D : DimensionalITT)
    (hlam : D.lam ≠ 0) :
    (D.toDimensionlessITT D.viscousVelocityScale D.viscousVelocityScale_pos hlam).Re_ν = 1 := by
  rw [toDimensionlessITT_Re_ν, viscousVelocityScale_def]
  have hL := D.L_pos.ne'
  have hν := D.ν_pos.ne'
  field_simp

/-- Selecting the flocking velocity scale `U_0 = \sqrt{\alpha / \beta}` normalizes
`\mathcal{A}_0 = \lambda^2`. -/
@[simp]
theorem DimensionalITT.toDimensionlessITT_flockingVelocityScale_activityParam
    (D : DimensionalITT) (hlam : D.lam ≠ 0) :
    (D.toDimensionlessITT D.flockingVelocityScale
      D.flockingVelocityScale_pos hlam).activityParam = D.lam ^ 2 := by
  rw [DimensionlessITT.activityParam_def, toDimensionlessITT_α₀, toDimensionlessITT_Re_β]
  have hsq : D.flockingVelocityScale ^ 2 = D.α / D.β :=
    Real.sq_sqrt (div_nonneg D.α_pos.le D.β_pos.le)
  have hU := D.flockingVelocityScale_pos.ne'
  have hL := D.L_pos.ne'
  have hα := D.α_pos.ne'
  have hβ := D.β_pos.ne'
  have hU2 : D.flockingVelocityScale ^ 2 * D.β = D.α := by rw [hsq, div_mul_cancel₀ _ hβ]
  field_simp
  simp only [hU2]

/-! ### 2. Classical Periodic Solutions, Rescaling Equivalence, and Energy Differentiation -/

/-- Pointwise partial time derivative `\partial_t u(t, x)` of a time-dependent vector field. -/
def timeDerivVec {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  deriv (fun τ ↦ u τ x) t

theorem timeDerivVec_def {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    timeDerivVec u = fun t x ↦ deriv (fun τ ↦ u τ x) t := by rfl

@[simp, grind =]
theorem timeDerivVec_apply {d : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeDerivVec u t x = deriv (fun τ ↦ u τ x) t := by rfl

/-- Classical spatially `L`-periodic smooth solution `(u, p)` of the dimensional incompressible
Toner–Tu system on a time domain `U \subseteq \mathbb{R}`. -/
structure IsDimensionalITTSolutionOn (d : ℕ) (D : DimensionalITT) (U : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Spatial `L`-periodicity of the velocity field at each `t \in U`. -/
  u_periodic : ∀ t ∈ U, IsSpatiallyPeriodic D.L (u t)
  /-- Spatial `L`-periodicity of the scalar pressure field at each `t \in U`. -/
  p_periodic : ∀ t ∈ U, IsSpatiallyPeriodic D.L (p t)
  /-- Spatial `C^\infty` smoothness of the velocity field at each `t \in U`. -/
  u_spatial_smooth : ∀ t ∈ U, ContDiff ℝ ∞ (u t)
  /-- Spatial `C^\infty` smoothness of the pressure field at each `t \in U`. -/
  p_spatial_smooth : ∀ t ∈ U, ContDiff ℝ ∞ (p t)
  /-- Joint continuity and time differentiability of all spatial multi-index derivatives. -/
  u_time_diff : ∀ (n : ℕ) (α : Fin n → Fin d),
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ multiPartialDeriv α (timeDerivVec u q.1) q.2)
      (U ×ˢ Set.univ) ∧
    ∀ t ∈ U, ∀ x, HasDerivAt (fun τ ↦ multiPartialDeriv α (u τ) x)
      (multiPartialDeriv α (timeDerivVec u t) x) t
  /-- Pointwise incompressibility `\mathrm{div}\, u = 0` on `U \times \mathbb{R}^d`. -/
  div_free : ∀ t ∈ U, ∀ x, TauCeti.PDE.pointwiseDiv (u t) x = 0
  /-- Pointwise dimensional incompressible Toner–Tu momentum balance on `U \times \mathbb{R}^d`. -/
  pde : ∀ t ∈ U, ∀ x,
    timeDerivVec u t x + D.lam • TauCeti.PDE.directionalConvection (u t) (u t) x + ∇ (p t) x =
      D.α • u t x + D.ν • Δ (u t) x - D.β • (‖u t x‖ ^ 2 • u t x)

/-- Classical spatially `1`-periodic smooth solution `(u, p)` of the dimensionless incompressible
Toner–Tu system on a time domain `U \subseteq \mathbb{R}`. -/
structure IsPeriodicITTSolutionOn (d : ℕ) (P : DimensionlessITT) (U : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Spatial `1`-periodicity of the velocity field at each `t \in U`. -/
  u_periodic : ∀ t ∈ U, IsSpatiallyPeriodic 1 (u t)
  /-- Spatial `1`-periodicity of the scalar pressure field at each `t \in U`. -/
  p_periodic : ∀ t ∈ U, IsSpatiallyPeriodic 1 (p t)
  /-- Spatial `C^\infty` smoothness of the velocity field at each `t \in U`. -/
  u_spatial_smooth : ∀ t ∈ U, ContDiff ℝ ∞ (u t)
  /-- Spatial `C^\infty` smoothness of the pressure field at each `t \in U`. -/
  p_spatial_smooth : ∀ t ∈ U, ContDiff ℝ ∞ (p t)
  /-- Joint continuity and time differentiability of all spatial multi-index derivatives. -/
  u_time_diff : ∀ (n : ℕ) (α : Fin n → Fin d),
    ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ multiPartialDeriv α (timeDerivVec u q.1) q.2)
      (U ×ˢ Set.univ) ∧
    ∀ t ∈ U, ∀ x, HasDerivAt (fun τ ↦ multiPartialDeriv α (u τ) x)
      (multiPartialDeriv α (timeDerivVec u t) x) t
  /-- Pointwise incompressibility `\mathrm{div}\, u = 0` on `U \times \mathbb{R}^d`. -/
  div_free : ∀ t ∈ U, ∀ x, TauCeti.PDE.pointwiseDiv (u t) x = 0
  /-- Pointwise dimensionless incompressible Toner–Tu momentum balance on
  `U \times \mathbb{R}^d`. -/
  pde : ∀ t ∈ U, ∀ x,
    timeDerivVec u t x + TauCeti.PDE.directionalConvection (u t) (u t) x + ∇ (p t) x =
      P.α₀ • u t x + P.Re_ν⁻¹ • Δ (u t) x - P.Re_β • (‖u t x‖ ^ 2 • u t x)

/-- Restriction of a smooth periodic dimensionless ITT solution to a smaller time subset
`U₁ \subseteq U₂`. -/
theorem IsPeriodicITTSolutionOn.mono {d : ℕ} {P : DimensionlessITT} {U₁ U₂ : Set ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U₂ u p) (hsub : U₁ ⊆ U₂) :
    IsPeriodicITTSolutionOn d P U₁ u p where
  u_periodic t ht := hsol.u_periodic t (hsub ht)
  p_periodic t ht := hsol.p_periodic t (hsub ht)
  u_spatial_smooth t ht := hsol.u_spatial_smooth t (hsub ht)
  p_spatial_smooth t ht := hsol.p_spatial_smooth t (hsub ht)
  u_time_diff n α := ⟨(hsol.u_time_diff n α).1.mono (prod_mono_left hsub),
    fun t ht x ↦ (hsol.u_time_diff n α).2 t (hsub ht) x⟩
  div_free t ht x := hsol.div_free t (hsub ht) x
  pde t ht x := hsol.pde t (hsub ht) x

/-- Multi-index spatial partial derivatives commute with constant scalar multiplication. -/
theorem multiPartialDeriv_const_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) :
    ∀ {n : ℕ} (α : Fin n → Fin d) (f : EuclideanSpace ℝ (Fin d) → E)
      (x : EuclideanSpace ℝ (Fin d)),
      multiPartialDeriv α (fun y ↦ c • f y) x = c • multiPartialDeriv α f x
  | 0, _, _, _ => rfl
  | _ + 1, α, f, x => by
    have hfun : multiPartialDeriv (Fin.tail α) (fun y ↦ c • f y) =
        fun y ↦ c • multiPartialDeriv (Fin.tail α) f y :=
      funext fun y ↦ multiPartialDeriv_const_smul c (Fin.tail α) f y
    rw [multiPartialDeriv_succ, hfun, coordPartial_const_smul, multiPartialDeriv_succ]

/-- Spatial dilation `y \mapsto f(L y)` scales `n`-th multi-index partial derivatives by `L^n`. -/
theorem multiPartialDeriv_comp_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℝ) :
    ∀ {n : ℕ} (α : Fin n → Fin d) (f : EuclideanSpace ℝ (Fin d) → E)
      (x : EuclideanSpace ℝ (Fin d)),
      multiPartialDeriv α (fun y ↦ f (L • y)) x = (L ^ n) • multiPartialDeriv α f (L • x)
  | 0, _, _, _ => by simp
  | n + 1, α, f, x => by
    have hfun : multiPartialDeriv (Fin.tail α) (fun y ↦ f (L • y)) =
        fun y ↦ (L ^ n) • multiPartialDeriv (Fin.tail α) f (L • y) :=
      funext fun y ↦ multiPartialDeriv_comp_smul L (Fin.tail α) f y
    rw [multiPartialDeriv_succ, hfun, coordPartial_const_smul, coordPartial_comp_smul,
      smul_smul, pow_succ', multiPartialDeriv_succ, mul_comm L (L ^ n)]

private lemma coordPartial_prod_joint_contDiffOn {d : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ Set.univ)) (j : Fin d) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ coordPartial j (fun y ↦ g (q.1, y)) q.2)
      (U ×ˢ Set.univ) := by
  have hΩ : IsOpen (U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := hU.prod isOpen_univ
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ g (U ×ˢ Set.univ)) (U ×ˢ Set.univ) :=
    hg.fderivWithin hΩ.uniqueDiffOn (m := ∞) (by simp)
  let ev : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))
  refine (ev.contDiff.comp_contDiffOn hfd).congr fun q hq ↦ ?_
  have hd : DifferentiableAt ℝ g q :=
    (hg.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun y ↦ g (q.1, y))
      ((fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) q.2 :=
    hd.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  change coordPartial j (fun y ↦ g (q.1, y)) q.2 = (ev ∘ fderivWithin ℝ g (U ×ˢ Set.univ)) q
  rw [Function.comp_apply, fderivWithin_of_isOpen hΩ hq, coordPartial_apply, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rfl

private lemma multiPartialDeriv_prod_joint_contDiffOn {d : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (U ×ˢ Set.univ)) :
    ∀ {n : ℕ} (α : Fin n → Fin d),
      ContDiffOn ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ multiPartialDeriv α (u q.1) q.2)
        (U ×ˢ Set.univ)
  | 0, _ => hu
  | _ + 1, α => coordPartial_prod_joint_contDiffOn hU
      (multiPartialDeriv_prod_joint_contDiffOn hU hu (Fin.tail α)) (α 0)

private lemma hasDerivAt_multiPartialDeriv_of_contDiffOn {d : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (U ×ˢ Set.univ)) :
    ∀ {n : ℕ} (α : Fin n → Fin d) {t : ℝ}, t ∈ U → ∀ x,
      HasDerivAt (fun τ ↦ multiPartialDeriv α (u τ) x)
        (multiPartialDeriv α (timeDerivVec u t) x) t
  | 0, _, t, ht, x => by
    have hΩ : IsOpen (U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := hU.prod isOpen_univ
    have hd : DifferentiableAt ℝ (Function.uncurry u) (t, x) :=
      (hu.contDiffAt (hΩ.mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt (by simp)
    have hcomp : HasDerivAt (Function.uncurry u ∘ fun τ : ℝ ↦ (τ, x))
        (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t :=
      hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have hfun : (Function.uncurry u ∘ fun τ : ℝ ↦ (τ, x)) = fun τ ↦ u τ x := rfl
    rw [hfun] at hcomp
    simpa [multiPartialDeriv_zero, timeDerivVec_apply, hcomp.deriv] using hcomp
  | _ + 1, α, t, ht, x => by
    have hΩ : IsOpen (U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := hU.prod isOpen_univ
    let g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun q ↦ multiPartialDeriv (Fin.tail α) (u q.1) q.2
    have hg_cd : ContDiffOn ℝ ∞ g (U ×ˢ Set.univ) :=
      multiPartialDeriv_prod_joint_contDiffOn hU hu (Fin.tail α)
    have hg_at : ContDiffAt ℝ ∞ g (t, x) := hg_cd.contDiffAt (hΩ.mem_nhds ⟨ht, mem_univ x⟩)
    have hg_at2 : ContDiffAt ℝ 2 g (t, x) := hg_at.of_le (by norm_num)
    have hsymm : fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, EuclideanSpace.single (α 0) 1) =
        fderiv ℝ (fderiv ℝ g) (t, x) (0, EuclideanSpace.single (α 0) 1) (1, 0) :=
      (hg_at2.isSymmSndFDerivAt (by simp)).eq _ _
    have hcd1 := hg_cd.fderivWithin hΩ.uniqueDiffOn (m := ∞) (by simp)
    have hfd_eq : fderivWithin ℝ g (U ×ˢ Set.univ) =ᶠ[𝓝 (t, x)] fderiv ℝ g := by
      filter_upwards [hΩ.mem_nhds ⟨ht, mem_univ x⟩] with q hq using fderivWithin_of_isOpen hΩ hq
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) (t, x) :=
      ((hcd1.contDiffAt (hΩ.mem_nhds ⟨ht, mem_univ x⟩)).congr_of_eventuallyEq
        hfd_eq.symm).differentiableAt (by simp)
    have hdt_eq : ∀ y, fderiv ℝ g (t, y) (1, 0) =
        multiPartialDeriv (Fin.tail α) (timeDerivVec u t) y := fun y ↦ by
      have hy_at : DifferentiableAt ℝ g (t, y) :=
        (hg_cd.contDiffAt (hΩ.mem_nhds ⟨ht, mem_univ y⟩)).differentiableAt (by simp)
      have h1 := hy_at.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
      have hfun : (g ∘ fun τ : ℝ ↦ (τ, y)) =
          fun τ ↦ multiPartialDeriv (Fin.tail α) (u τ) y := rfl
      rw [hfun] at h1
      exact h1.unique (hasDerivAt_multiPartialDeriv_of_contDiffOn hU hu (Fin.tail α) ht y)
    let e_sp : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single (α 0) 1)
    let ev_sp : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) e_sp
    have hder_e := (ev_sp.hasFDerivAt.comp (t, x) hfd_diff.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have hder_lhs : HasDerivAt (fun τ ↦ multiPartialDeriv α (u τ) x)
        (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) e_sp) t := by
      refine hder_e.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds ht] with τ hτ
      have hτ_at : DifferentiableAt ℝ g (τ, x) :=
        (hg_cd.contDiffAt (hΩ.mem_nhds ⟨hτ, mem_univ x⟩)).differentiableAt (by simp)
      rw [multiPartialDeriv_succ, coordPartial_apply]
      exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
        T (EuclideanSpace.single (α 0) 1))
        (hτ_at.hasFDerivAt.comp x (hasFDerivAt_prodMk_right τ x)).fderiv
    have hrhs_eq : fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) e_sp =
        multiPartialDeriv α (timeDerivVec u t) x := by
      rw [hsymm]
      let ev_t : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
          EuclideanSpace ℝ (Fin d) :=
        ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
      have h2 := (ev_t.hasFDerivAt.comp (t, x) hfd_diff.hasFDerivAt).comp x
        (hasFDerivAt_prodMk_right t x)
      have hfun : ((⇑ev_t ∘ fderiv ℝ g) ∘ Prod.mk t) =
          multiPartialDeriv (Fin.tail α) (timeDerivVec u t) := funext hdt_eq
      rw [multiPartialDeriv_succ, coordPartial_apply, ← hfun, h2.fderiv]
      rfl
    rwa [hrhs_eq] at hder_lhs

/-- Constructor building `IsPeriodicITTSolutionOn` from joint `C^\infty` spacetime regularity on an
open time set `U`. -/
theorem IsPeriodicITTSolutionOn.of_contDiffOn {d : ℕ} {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiffOn ℝ ∞ (Function.uncurry u) (U ×ˢ Set.univ))
    (hu_per : ∀ t ∈ U, IsSpatiallyPeriodic 1 (u t))
    (hp_per : ∀ t ∈ U, IsSpatiallyPeriodic 1 (p t))
    (hp_sp : ∀ t ∈ U, ContDiff ℝ ∞ (p t))
    (hdiv : ∀ t ∈ U, ∀ x, TauCeti.PDE.pointwiseDiv (u t) x = 0)
    (hpde : ∀ t ∈ U, ∀ x,
      timeDerivVec u t x + TauCeti.PDE.directionalConvection (u t) (u t) x + ∇ (p t) x =
        P.α₀ • u t x + P.Re_ν⁻¹ • Δ (u t) x - P.Re_β • (‖u t x‖ ^ 2 • u t x)) :
    IsPeriodicITTSolutionOn d P U u p where
  u_periodic := hu_per
  p_periodic := hp_per
  u_spatial_smooth t ht := hu_cd.comp_contDiff (contDiff_const.prodMk contDiff_id)
    fun x ↦ ⟨ht, mem_univ x⟩
  p_spatial_smooth := hp_sp
  u_time_diff n α := by
    have hΩ : IsOpen (U ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := hU.prod isOpen_univ
    let ev_t : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
        EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
    have hdt_cd : ContDiffOn ℝ ∞ (Function.uncurry (timeDerivVec u)) (U ×ˢ Set.univ) := by
      refine (ev_t.contDiff.comp_contDiffOn
        (hu_cd.fderivWithin hΩ.uniqueDiffOn (m := ∞) (by simp))).congr
        fun q hq ↦ ?_
      have hd : DifferentiableAt ℝ (Function.uncurry u) q :=
        (hu_cd.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
      have hcomp : HasDerivAt (Function.uncurry u ∘ fun τ : ℝ ↦ (τ, q.2))
          (fderiv ℝ (Function.uncurry u) q (1, 0)) q.1 :=
        hd.hasFDerivAt.comp_hasDerivAt q.1
          ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
      change Function.uncurry (timeDerivVec u) q =
        (ev_t ∘ fderivWithin ℝ (Function.uncurry u) (U ×ˢ Set.univ)) q
      rw [Function.uncurry_apply_pair, Function.comp_apply, fderivWithin_of_isOpen hΩ hq,
        timeDerivVec_apply]
      change deriv (Function.uncurry u ∘ fun τ ↦ (τ, q.2)) q.1 =
        (fderiv ℝ (Function.uncurry u) q) (1, 0)
      rw [hcomp.deriv]
    exact ⟨(multiPartialDeriv_prod_joint_contDiffOn hU (u := timeDerivVec u)
      hdt_cd α).continuousOn,
      fun t ht x ↦ hasDerivAt_multiPartialDeriv_of_contDiffOn hU hu_cd α ht x⟩
  div_free := hdiv
  pde := hpde

/-- Constructor building `IsPeriodicITTSolutionOn` from global `C^\infty` spacetime regularity on
an open time set `U`. -/
theorem IsPeriodicITTSolutionOn.of_contDiff {d : ℕ} {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ ∞ (Function.uncurry u))
    (hp_cd : ContDiff ℝ ∞ (Function.uncurry p))
    (hu_per : ∀ t ∈ U, IsSpatiallyPeriodic 1 (u t))
    (hp_per : ∀ t ∈ U, IsSpatiallyPeriodic 1 (p t))
    (hdiv : ∀ t ∈ U, ∀ x, TauCeti.PDE.pointwiseDiv (u t) x = 0)
    (hpde : ∀ t ∈ U, ∀ x,
      timeDerivVec u t x + TauCeti.PDE.directionalConvection (u t) (u t) x + ∇ (p t) x =
        P.α₀ • u t x + P.Re_ν⁻¹ • Δ (u t) x - P.Re_β • (‖u t x‖ ^ 2 • u t x)) :
    IsPeriodicITTSolutionOn d P U u p :=
  IsPeriodicITTSolutionOn.of_contDiffOn hU hu_cd.contDiffOn hu_per hp_per
    (fun _ _ ↦ hp_cd.comp (contDiff_const.prodMk contDiff_id)) hdiv hpde

/-- Leibniz time-derivative identity for the homogeneous unit-box Sobolev energy
`unitSobolevEnergy n (u t)` along a smooth periodic dimensionless ITT solution on open `U`. -/
theorem IsPeriodicITTSolutionOn.hasDerivAt_unitSobolevEnergy {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) (n : ℕ) :
    HasDerivAt (fun τ ↦ unitSobolevEnergy n (u τ))
      (2 * ∑ α : Fin n → Fin d,
        ∫ x in unitPeriodicBox d,
          ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ) t := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU t ht
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  have hball_sub : Metric.closedBall t ε ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Metric.closedBall t ε ×ˢ unitPeriodicBox d
  have hK_comp : IsCompact K :=
    (ProperSpace.isCompact_closedBall t ε).prod (isCompact_unitPeriodicBox d)
  have hterm : ∀ α : Fin n → Fin d,
      HasDerivAt (fun τ ↦ ∫ x in unitPeriodicBox d, ‖multiPartialDeriv α (u τ) x‖ ^ 2)
        (2 * ∫ x in unitPeriodicBox d,
          ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ) t := by
    intro α
    obtain ⟨hdt_cont, hdt_has⟩ := hsol.u_time_diff n α
    obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn
      (hdt_cont.mono (prod_mono hball_sub (subset_univ _)))
    let M₁' : ℝ := max M₁ 0
    have hdt_bd : ∀ τ ∈ Metric.closedBall t ε, ∀ x ∈ unitPeriodicBox d,
        ‖multiPartialDeriv α (timeDerivVec u τ) x‖ ≤ M₁' := fun τ hτ x hx ↦
      (hM₁ (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _)
    obtain ⟨M₀, hM₀⟩ := (isCompact_unitPeriodicBox d).exists_bound_of_continuousOn
      ((hsol.u_spatial_smooth t ht).boxMultiPartialDeriv (m := ∞) α).continuous.continuousOn
    let M₀' : ℝ := max M₀ 0
    have hu_bd : ∀ τ ∈ Metric.closedBall t ε, ∀ x ∈ unitPeriodicBox d,
        ‖multiPartialDeriv α (u τ) x‖ ≤ M₀' + M₁' * ε := by
      intro τ hτ x hx
      have hdiff_sub := (convex_closedBall t ε).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hdt_has s (hball_sub hs) x).hasDerivWithinAt)
        (fun s hs ↦ hdt_bd s hs x hx) (Metric.mem_closedBall_self hε_pos.le) hτ
      have hdist : ‖τ - t‖ ≤ ε := by simpa [Real.norm_eq_abs, dist_eq_norm] using hτ
      have htri : ‖multiPartialDeriv α (u τ) x‖ ≤
          ‖multiPartialDeriv α (u τ) x - multiPartialDeriv α (u t) x‖ +
            ‖multiPartialDeriv α (u t) x‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (multiPartialDeriv α (u τ) x - multiPartialDeriv α (u t) x)
            (multiPartialDeriv α (u t) x)
      calc ‖multiPartialDeriv α (u τ) x‖
          ≤ M₁' * ‖τ - t‖ + M₀' :=
            htri.trans (add_le_add hdiff_sub ((hM₀ x hx).trans (le_max_left _ _)))
        _ ≤ M₀' + M₁' * ε := by linarith [mul_le_mul_of_nonneg_left hdist (le_max_right M₁ 0)]
    let B : ℝ := 2 * (M₀' + M₁' * ε) * M₁'
    let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ x ↦ ‖multiPartialDeriv α (u τ) x‖ ^ 2
    let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun τ x ↦ 2 * ⟪multiPartialDeriv α (u τ) x, multiPartialDeriv α (timeDerivVec u τ) x⟫_ℝ
    have hF_cont : ∀ τ ∈ Metric.ball t ε, Continuous (F τ) := fun τ hτ ↦
      ((hsol.u_spatial_smooth τ (hball_sub (Metric.ball_subset_closedBall hτ))).boxMultiPartialDeriv
        (m := ∞) α).continuous.norm.pow 2
    have hF'_cont : Continuous (F' t) := continuous_const.mul
      (((hsol.u_spatial_smooth t ht).boxMultiPartialDeriv (m := ∞) α).continuous.inner
        (hdt_cont.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht, mem_univ x⟩))
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (unitPeriodicBox d)) (s := Metric.ball t ε) (x₀ := t)
      (F := F) (F' := F') (bound := fun _ ↦ B) (Metric.ball_mem_nhds t hε_pos)
      (by filter_upwards [Metric.ball_mem_nhds t hε_pos] with τ hτ
          exact (hF_cont τ hτ).aestronglyMeasurable)
      ((hF_cont t (Metric.mem_ball_self hε_pos)).continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox d))
      hF'_cont.aestronglyMeasurable
      (by
        rw [ae_restrict_iff' (measurableSet_unitPeriodicBox d)]
        refine Eventually.of_forall fun x hx τ hτ ↦ ?_
        have hτc := Metric.ball_subset_closedBall hτ
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
        calc 2 * |⟪multiPartialDeriv α (u τ) x, multiPartialDeriv α (timeDerivVec u τ) x⟫_ℝ|
            ≤ 2 * (‖multiPartialDeriv α (u τ) x‖ *
                ‖multiPartialDeriv α (timeDerivVec u τ) x‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
          _ ≤ B := by
              have h1 := hu_bd τ hτc x hx
              have h2 := hdt_bd τ hτc x hx
              have hn1 : 0 ≤ ‖multiPartialDeriv α (u τ) x‖ := norm_nonneg _
              have hn2 : 0 ≤ ‖multiPartialDeriv α (timeDerivVec u τ) x‖ := norm_nonneg _
              dsimp only [B]
              nlinarith)
      (integrableOn_const (by rw [volume_unitPeriodicBox_eq d]; exact ENNReal.one_ne_top))
      (by
        rw [ae_restrict_iff' (measurableSet_unitPeriodicBox d)]
        refine Eventually.of_forall fun x _ τ hτ ↦ ?_
        exact (hdt_has τ (hball_sub (Metric.ball_subset_closedBall hτ)) x).norm_sq)
    simpa only [F, F', integral_const_mul] using hdom.2
  have hsum_deriv : HasDerivAt
      (fun τ ↦ ∑ α : Fin n → Fin d,
        ∫ x in unitPeriodicBox d, ‖multiPartialDeriv α (u τ) x‖ ^ 2)
      (∑ α : Fin n → Fin d,
        2 * ∫ x in unitPeriodicBox d,
          ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ) t := by
    have hs := HasDerivAt.sum (u := Finset.univ) fun α _ ↦ hterm α
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [Finset.sum_apply])
  have hev : (fun τ ↦ unitSobolevEnergy n (u τ)) =ᶠ[𝓝 t]
      fun τ ↦ ∑ α : Fin n → Fin d,
        ∫ x in unitPeriodicBox d, ‖multiPartialDeriv α (u τ) x‖ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds t hε_pos] with τ hτ
    rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
    simp_rw [iteratedGradHSNormSq_def]
    refine integral_finsetSum Finset.univ fun α _ ↦ ?_
    have hτ_mem : τ ∈ U := hball_sub (Metric.ball_subset_closedBall hτ)
    exact ((hsol.u_spatial_smooth τ hτ_mem).boxMultiPartialDeriv
      (m := ∞) α).continuous.norm.pow 2 |>.continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox d)
  rw [← Finset.mul_sum] at hsum_deriv
  exact hsum_deriv.congr_of_eventuallyEq hev

/-- Dimensionless velocity rescaling `u'(t', x') = \lambda U_0^{-1} u((L / U_0) t', L x')`. -/
def rescaleVelocity {d : ℕ} (L U₀ lam : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (lam / U₀) • u ((L / U₀) * t') (L • x')

theorem rescaleVelocity_def {d : ℕ} (L U₀ lam : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    rescaleVelocity L U₀ lam u = fun t' x' ↦ (lam / U₀) • u ((L / U₀) * t') (L • x') := by rfl

@[simp, grind =]
theorem rescaleVelocity_apply {d : ℕ} (L U₀ lam : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    rescaleVelocity L U₀ lam u t' x' = (lam / U₀) • u ((L / U₀) * t') (L • x') := by rfl

/-- Dimensionless pressure rescaling `p'(t', x') = \lambda U_0^{-2} p((L / U_0) t', L x')`. -/
def rescalePressure {d : ℕ} (L U₀ lam : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam / U₀ ^ 2) * p ((L / U₀) * t') (L • x')

theorem rescalePressure_def {d : ℕ} (L U₀ lam : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    rescalePressure L U₀ lam p = fun t' x' ↦ (lam / U₀ ^ 2) * p ((L / U₀) * t') (L • x') := by
  rfl

@[simp, grind =]
theorem rescalePressure_apply {d : ℕ} (L U₀ lam : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    rescalePressure L U₀ lam p t' x' = (lam / U₀ ^ 2) * p ((L / U₀) * t') (L • x') := by rfl

/-- Chain rule for `deriv (fun \tau \mapsto g (c * \tau))` valid without differentiability
hypotheses when `c \ne 0`. -/
theorem deriv_comp_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (g : ℝ → E) (t : ℝ) :
    deriv (fun τ ↦ g (c * τ)) t = c • deriv g (c * t) := by
  by_cases hg : DifferentiableAt ℝ g (c * t)
  · exact deriv_comp_mul_left c g t
  · have hnot : ¬ DifferentiableAt ℝ (fun τ ↦ g (c * τ)) t := fun hd ↦ by
      have hd' : DifferentiableAt ℝ (fun τ ↦ g (c * τ)) (c⁻¹ * (c * t)) := by
        rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      have hcomp := hd'.comp (c * t) (differentiableAt_id.const_mul c⁻¹)
      have heq : ((fun τ ↦ g (c * τ)) ∘ fun y : ℝ ↦ c⁻¹ * y) = g := funext fun y ↦ by
        simp only [Function.comp_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      rw [heq] at hcomp
      exact hg hcomp
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hg, smul_zero]

/-- Constant scalar multiplication commutes unconditionally with `deriv` over `\mathbb{R}`. -/
theorem deriv_const_smul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : ℝ → E) (t : ℝ) : deriv (fun τ ↦ c • g τ) t = c • deriv g t := by
  by_cases hg : DifferentiableAt ℝ g t
  · exact deriv_const_smul c hg
  · by_cases hc : c = 0
    · subst hc
      simp
    · have hnot : ¬ DifferentiableAt ℝ (fun τ ↦ c • g τ) t := fun hd ↦ by
        have hcomp := hd.const_smul c⁻¹
        have heq : (c⁻¹ • fun τ ↦ c • g τ) = g := funext fun τ ↦ inv_smul_smul₀ hc (g τ)
        rw [heq] at hcomp
        exact hg hcomp
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hg,
        smul_zero]

/-- Constant scalar multiplication commutes unconditionally with `fderiv` over `\mathbb{R}`. -/
theorem fderiv_const_smul_uncond {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (f : F → E) (x : F) :
    fderiv ℝ (fun y ↦ c • f y) x = c • fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact fderiv_const_smul hf c
  · by_cases hc : c = 0
    · subst hc
      simp
    · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ c • f y) x := fun hd ↦ by
        have hcomp := hd.const_smul c⁻¹
        have heq : (c⁻¹ • fun y ↦ c • f y) = f := funext fun y ↦ inv_smul_smul₀ hc (f y)
        rw [heq] at hcomp
        exact hf hcomp
      rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

/-- Fréchet derivative scaling law `D(y \mapsto c \cdot f(L y))(x) = (c L) Df(L x)`. -/
theorem fderiv_smul_comp_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c L : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ c • f (L • y)) x = (c * L) • fderiv ℝ f (L • x) := by
  by_cases hL : L = 0
  · subst hL
    have hc1 : (fun y : EuclideanSpace ℝ (Fin d) ↦ c • f ((0 : ℝ) • y)) =
        fun _ ↦ c • f 0 := funext fun _ ↦ by simp
    rw [hc1, fderiv_fun_const]
    ext v
    simp
  · let sL : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 L hL)
    have hfun : (fun y ↦ c • f (L • y)) = fun y ↦ c • (f ∘ sL) y := rfl
    rw [hfun, fderiv_const_smul_uncond c (f ∘ sL) x, sL.comp_right_fderiv]
    ext v
    change c • (fderiv ℝ f (L • x) (L • v)) = ((c * L) • fderiv ℝ f (L • x)) v
    rw [map_smul, smul_smul]
    rfl

/-- Gradient scaling law `\nabla(y \mapsto c p(L y))(x) = (c L) \nabla p(L x)`. -/
theorem gradient_smul_comp_smul {d : ℕ} (c L : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ c * p (L • y)) x = (c * L) • ∇ p (L • x) := by
  have hfun : (fun y ↦ c * p (L • y)) = fun y ↦ c • p (L • y) := funext fun _ ↦ smul_eq_mul _ _
  simp only [gradient, hfun, fderiv_smul_comp_smul, map_smul]

/-- Vector Laplacian scaling law `\Delta(y \mapsto c \cdot f(L y))(x) = (c L^2) \Delta f(L x)`. -/
theorem laplacian_smul_comp_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c L : ℝ) (f : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ c • f (L • y)) x = (c * L ^ 2) • Δ f (L • x) := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
  have hf1 : fderiv ℝ (fun y ↦ c • f (L • y)) =
      fun y ↦ (c * L) • fderiv ℝ f (L • y) := funext (fderiv_smul_comp_smul c L f)
  rw [hf1, fderiv_smul_comp_smul (c * L) L (fderiv ℝ f) x, map_smul]
  congr 1
  ring

/-- Constant scalar multiplication commutes with the vector Laplacian `\Delta`. -/
theorem laplacian_const_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ c • f y) x = c • Δ f x := by
  simpa only [one_smul, one_pow, mul_one] using laplacian_smul_comp_smul c 1 f x

/-- Exact equivalence between dimensional periodic ITT solutions `(u, p)` on `periodicBox d D.L`
over `U` and dimensionless periodic ITT solutions on `unitPeriodicBox d` over `(U₀ / D.L) * U`. -/
theorem isPeriodicITTSolutionOn_iff_dimensional {d : ℕ} (D : DimensionalITT)
    (U₀ : ℝ) (hU₀ : 0 < U₀) (hlam : D.lam ≠ 0) {U : Set ℝ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPeriodicITTSolutionOn d (D.toDimensionlessITT U₀ hU₀ hlam)
        ((fun t ↦ (U₀ / D.L) * t) '' U)
        (rescaleVelocity D.L U₀ D.lam u)
        (rescalePressure D.L U₀ D.lam p) ↔
      IsDimensionalITTSolutionOn d D U u p := by
  have hL0 := D.L_pos.ne'
  have hU0 := hU₀.ne'
  have hdiv_c := div_ne_zero hlam hU0
  have hLU0 := div_ne_zero hL0 hU0
  let sL : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 D.L hL0)
  let sLinv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 D.L⁻¹ (inv_ne_zero hL0))
  have hdiv_rescaled : ∀ t' x',
      TauCeti.PDE.pointwiseDiv (rescaleVelocity D.L U₀ D.lam u t') x' =
        (D.lam / U₀ * D.L) * TauCeti.PDE.pointwiseDiv (u ((D.L / U₀) * t')) (D.L • x') := by
    intro t' x'
    rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, rescaleVelocity_def,
      fderiv_smul_comp_smul]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((D.lam / U₀ * D.L) • (fderiv ℝ (u (D.L / U₀ * t')) (D.L • x') :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = _
    rw [map_smul, smul_eq_mul]
  have hdt_u : ∀ t' x',
      timeDerivVec (rescaleVelocity D.L U₀ D.lam u) t' x' =
        (D.L * D.lam / U₀ ^ 2) • timeDerivVec u ((D.L / U₀) * t') (D.L • x') := by
    intro t' x'
    let g : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ u τ (D.L • x')
    rw [timeDerivVec_apply]
    have hfun : (fun τ' ↦ rescaleVelocity D.L U₀ D.lam u τ' x') =
        fun τ' ↦ (D.lam / U₀) • g ((D.L / U₀) * τ') := rfl
    rw [hfun, deriv_const_smul_uncond (D.lam / U₀) (fun τ' ↦ g ((D.L / U₀) * τ')) t',
      deriv_comp_const_mul (D.L / U₀) hLU0 g t', smul_smul, timeDerivVec_apply]
    congr 1
    field_simp
  have hpde_pt : ∀ t' x',
      (timeDerivVec (rescaleVelocity D.L U₀ D.lam u) t' x' +
          TauCeti.PDE.directionalConvection (rescaleVelocity D.L U₀ D.lam u t')
            (rescaleVelocity D.L U₀ D.lam u t') x' +
          ∇ (rescalePressure D.L U₀ D.lam p t') x' =
        (D.toDimensionlessITT U₀ hU₀ hlam).α₀ • rescaleVelocity D.L U₀ D.lam u t' x' +
          (D.toDimensionlessITT U₀ hU₀ hlam).Re_ν⁻¹ •
            Δ (rescaleVelocity D.L U₀ D.lam u t') x' -
          (D.toDimensionlessITT U₀ hU₀ hlam).Re_β •
            (‖rescaleVelocity D.L U₀ D.lam u t' x'‖ ^ 2 •
              rescaleVelocity D.L U₀ D.lam u t' x')) ↔
      (timeDerivVec u ((D.L / U₀) * t') (D.L • x') +
          D.lam • TauCeti.PDE.directionalConvection (u ((D.L / U₀) * t'))
            (u ((D.L / U₀) * t')) (D.L • x') +
          ∇ (p ((D.L / U₀) * t')) (D.L • x') =
        D.α • u ((D.L / U₀) * t') (D.L • x') +
          D.ν • Δ (u ((D.L / U₀) * t')) (D.L • x') -
          D.β • (‖u ((D.L / U₀) * t') (D.L • x')‖ ^ 2 • u ((D.L / U₀) * t') (D.L • x'))) := by
    intro t' x'
    let κ : ℝ := D.L * D.lam / U₀ ^ 2
    have hκ : κ ≠ 0 := div_ne_zero (mul_ne_zero hL0 hlam) (pow_ne_zero 2 hU0)
    have hconv : TauCeti.PDE.directionalConvection (rescaleVelocity D.L U₀ D.lam u t')
        (rescaleVelocity D.L U₀ D.lam u t') x' =
        κ • (D.lam • TauCeti.PDE.directionalConvection (u ((D.L / U₀) * t'))
          (u ((D.L / U₀) * t')) (D.L • x')) := by
      rw [TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply,
        rescaleVelocity_def, fderiv_smul_comp_smul]
      dsimp only
      rw [smul_apply, map_smul, smul_smul, smul_smul]
      congr 1
      simp only [κ]
      field_simp
    have hgrad : ∇ (rescalePressure D.L U₀ D.lam p t') x' =
        κ • ∇ (p ((D.L / U₀) * t')) (D.L • x') := by
      rw [rescalePressure_def, gradient_smul_comp_smul]
      congr 1
      simp only [κ]
      field_simp
    have hlin : (D.toDimensionlessITT U₀ hU₀ hlam).α₀ • rescaleVelocity D.L U₀ D.lam u t' x' =
        κ • (D.α • u ((D.L / U₀) * t') (D.L • x')) := by
      rw [D.toDimensionlessITT_α₀, rescaleVelocity_apply, smul_smul, smul_smul]
      congr 1
      simp only [κ]
      field_simp
    have hvisc : (D.toDimensionlessITT U₀ hU₀ hlam).Re_ν⁻¹ •
        Δ (rescaleVelocity D.L U₀ D.lam u t') x' =
        κ • (D.ν • Δ (u ((D.L / U₀) * t')) (D.L • x')) := by
      rw [D.toDimensionlessITT_Re_ν, rescaleVelocity_def, laplacian_smul_comp_smul, smul_smul,
        smul_smul]
      have hν0 := D.ν_pos.ne'
      congr 1
      simp only [κ]
      field_simp
    have hcub : (D.toDimensionlessITT U₀ hU₀ hlam).Re_β •
        (‖rescaleVelocity D.L U₀ D.lam u t' x'‖ ^ 2 •
          rescaleVelocity D.L U₀ D.lam u t' x') =
        κ • (D.β • (‖u ((D.L / U₀) * t') (D.L • x')‖ ^ 2 •
          u ((D.L / U₀) * t') (D.L • x'))) := by
      rw [D.toDimensionlessITT_Re_β, rescaleVelocity_apply, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      simp only [smul_smul]
      congr 1
      simp only [κ]
      field_simp
    rw [hdt_u, hconv, hgrad, hlin, hvisc, hcub, ← smul_add, ← smul_add, ← smul_add, ← smul_sub,
      smul_right_inj hκ]
  have hdt_multi : ∀ (n : ℕ) (α : Fin n → Fin d) (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)),
      multiPartialDeriv α (timeDerivVec (rescaleVelocity D.L U₀ D.lam u) t') x' =
        (D.L ^ (n + 1) * D.lam / U₀ ^ 2) •
          multiPartialDeriv α (timeDerivVec u ((D.L / U₀) * t')) (D.L • x') := by
    intro n α t' x'
    have hfun : timeDerivVec (rescaleVelocity D.L U₀ D.lam u) t' =
        fun y ↦ (D.L * D.lam / U₀ ^ 2) • timeDerivVec u ((D.L / U₀) * t') (D.L • y) :=
      funext fun y ↦ hdt_u t' y
    rw [hfun, multiPartialDeriv_const_smul, multiPartialDeriv_comp_smul, smul_smul]
    congr 1
    rw [pow_succ']
    ring
  constructor
  · intro h
    refine
      { u_periodic := fun t ht x j ↦ ?_
        p_periodic := fun t ht x j ↦ ?_
        u_spatial_smooth := fun t ht ↦ ?_
        p_spatial_smooth := fun t ht ↦ ?_
        u_time_diff := fun n α ↦ ?_
        div_free := fun t ht x ↦ ?_
        pde := fun t ht x ↦ ?_ }
    · have h1 := (((h.u_periodic ((U₀ / D.L) * t) ⟨t, ht, rfl⟩).comp_inv_smul hL0).const_smul
        (U₀ / D.lam)) x j
      dsimp only at h1
      rwa [rescaleVelocity_apply, rescaleVelocity_apply, smul_smul, smul_smul,
        show D.L / U₀ * (U₀ / D.L * t) = t by field_simp, smul_smul, smul_smul,
        mul_inv_cancel₀ hL0, one_smul, one_smul,
        show U₀ / D.lam * (D.lam / U₀) = 1 by field_simp, one_smul, one_smul] at h1
    · have h1 := (((h.p_periodic ((U₀ / D.L) * t) ⟨t, ht, rfl⟩).comp_inv_smul hL0).const_smul
        (U₀ ^ 2 / D.lam)) x j
      dsimp only at h1
      rwa [rescalePressure_apply, rescalePressure_apply, smul_eq_mul, smul_eq_mul,
        show D.L / U₀ * (U₀ / D.L * t) = t by field_simp, smul_smul, smul_smul,
        mul_inv_cancel₀ hL0, one_smul, one_smul, ← mul_assoc, ← mul_assoc,
        show U₀ ^ 2 / D.lam * (D.lam / U₀ ^ 2) = 1 by field_simp, one_mul, one_mul] at h1
    · have hs := h.u_spatial_smooth ((U₀ / D.L) * t) ⟨t, ht, rfl⟩
      have hfun : u t = fun x ↦ (U₀ / D.lam) •
          rescaleVelocity D.L U₀ D.lam u ((U₀ / D.L) * t) (sLinv x) := funext fun x ↦ by
        change u t x =
          (U₀ / D.lam) • rescaleVelocity D.L U₀ D.lam u ((U₀ / D.L) * t) (D.L⁻¹ • x)
        rw [rescaleVelocity_apply, smul_smul, smul_smul,
          show D.L / U₀ * (U₀ / D.L * t) = t by field_simp, mul_inv_cancel₀ hL0, one_smul,
          show U₀ / D.lam * (D.lam / U₀) = 1 by field_simp, one_smul]
      rw [hfun]
      exact (hs.comp sLinv.contDiff).const_smul (U₀ / D.lam)
    · have hs := h.p_spatial_smooth ((U₀ / D.L) * t) ⟨t, ht, rfl⟩
      have hfun : p t = fun x ↦ (U₀ ^ 2 / D.lam) *
          rescalePressure D.L U₀ D.lam p ((U₀ / D.L) * t) (sLinv x) := funext fun x ↦ by
        change p t x =
          (U₀ ^ 2 / D.lam) * rescalePressure D.L U₀ D.lam p ((U₀ / D.L) * t) (D.L⁻¹ • x)
        rw [rescalePressure_apply, smul_smul,
          show D.L / U₀ * (U₀ / D.L * t) = t by field_simp, mul_inv_cancel₀ hL0, one_smul,
          ← mul_assoc, show U₀ ^ 2 / D.lam * (D.lam / U₀ ^ 2) = 1 by field_simp, one_mul]
      rw [hfun]
      exact contDiff_const.mul (hs.comp sLinv.contDiff)
    · obtain ⟨hcont', hhas'⟩ := h.u_time_diff n α
      have hdt_inv : ∀ τ x, multiPartialDeriv α (timeDerivVec u τ) x =
          (U₀ ^ 2 / (D.L ^ (n + 1) * D.lam)) •
            multiPartialDeriv α
              (timeDerivVec (rescaleVelocity D.L U₀ D.lam u) ((U₀ / D.L) * τ)) (sLinv x) := by
        intro τ x
        have h1 := hdt_multi n α ((U₀ / D.L) * τ) (D.L⁻¹ • x)
        rw [show D.L / U₀ * (U₀ / D.L * τ) = τ by field_simp, smul_smul,
          mul_inv_cancel₀ hL0, one_smul] at h1
        change _ = (U₀ ^ 2 / (D.L ^ (n + 1) * D.lam)) •
          multiPartialDeriv α
            (timeDerivVec (rescaleVelocity D.L U₀ D.lam u) ((U₀ / D.L) * τ)) (D.L⁻¹ • x)
        rw [h1, smul_smul,
          show U₀ ^ 2 / (D.L ^ (n + 1) * D.lam) * (D.L ^ (n + 1) * D.lam / U₀ ^ 2) = 1 by
            field_simp, one_smul]
      refine ⟨?_, ?_⟩
      · have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            multiPartialDeriv α (timeDerivVec u q.1) q.2) =
            fun q ↦ (U₀ ^ 2 / (D.L ^ (n + 1) * D.lam)) •
              multiPartialDeriv α
                (timeDerivVec (rescaleVelocity D.L U₀ D.lam u) ((U₀ / D.L) * q.1))
                (sLinv q.2) := funext fun q ↦ hdt_inv q.1 q.2
        rw [hfun]
        have hmap : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            ((U₀ / D.L) * q.1, sLinv q.2)) (U ×ˢ Set.univ) :=
          ((continuous_const.mul continuous_fst).prodMk
            (sLinv.continuous.comp continuous_snd)).continuousOn
        exact (continuous_const_smul _).comp_continuousOn
          (hcont'.comp hmap fun ⟨τ, _⟩ ⟨hτ, _⟩ ↦ ⟨⟨τ, hτ, rfl⟩, mem_univ _⟩)
      · intro t ht x
        let g : ℝ → ℝ := fun τ ↦ (U₀ / D.L) * τ
        have hu_inv : ∀ τ, multiPartialDeriv α (u τ) x =
            (U₀ / (D.L ^ n * D.lam)) •
              multiPartialDeriv α
                (rescaleVelocity D.L U₀ D.lam u (g τ)) (D.L⁻¹ • x) := fun τ ↦ by
          have hfun : u τ = fun y ↦ (U₀ / D.lam) •
              rescaleVelocity D.L U₀ D.lam u (g τ) (D.L⁻¹ • y) := funext fun y ↦ by
            simp only [g, rescaleVelocity_apply, smul_smul,
              show D.L / U₀ * (U₀ / D.L * τ) = τ by field_simp, mul_inv_cancel₀ hL0, one_smul,
              show U₀ / D.lam * (D.lam / U₀) = 1 by field_simp, one_smul]
          rw [hfun, multiPartialDeriv_const_smul, multiPartialDeriv_comp_smul, smul_smul]
          congr 1
          rw [inv_pow]
          field_simp
        simp_rw [hu_inv]
        rw [hdt_inv t x]
        have hlin : HasDerivAt g (U₀ / D.L) t := by
          simpa only [g, mul_one] using (hasDerivAt_id' t).const_mul (U₀ / D.L)
        have hd1 := (hhas' (g t) ⟨t, ht, rfl⟩ (D.L⁻¹ • x)).scomp t hlin
        have hd2 := hd1.const_smul (U₀ / (D.L ^ n * D.lam))
        exact hd2.congr_deriv (by
          rw [smul_smul]
          congr 1
          rw [pow_succ]
          field_simp
          ring)
    · have h0 := h.div_free ((U₀ / D.L) * t) ⟨t, ht, rfl⟩ (D.L⁻¹ • x)
      rw [hdiv_rescaled, show D.L / U₀ * (U₀ / D.L * t) = t by field_simp, smul_smul,
        mul_inv_cancel₀ hL0, one_smul, mul_eq_zero] at h0
      exact h0.resolve_left (mul_ne_zero hdiv_c hL0)
    · have h0 := (hpde_pt ((U₀ / D.L) * t) (D.L⁻¹ • x)).mp
        (h.pde ((U₀ / D.L) * t) ⟨t, ht, rfl⟩ (D.L⁻¹ • x))
      rwa [show D.L / U₀ * (U₀ / D.L * t) = t by field_simp, smul_smul,
        mul_inv_cancel₀ hL0, one_smul] at h0
  · intro h
    refine
      { u_periodic := ?_
        p_periodic := ?_
        u_spatial_smooth := ?_
        p_spatial_smooth := ?_
        u_time_diff := fun n α ↦ ?_
        div_free := ?_
        pde := ?_ }
    · rintro _ ⟨t, ht, rfl⟩ x' j
      have h1 := (((h.u_periodic t ht).comp_smul).const_smul (D.lam / U₀)) x' j
      dsimp only at h1
      rwa [rescaleVelocity_apply, rescaleVelocity_apply,
        show D.L / U₀ * (U₀ / D.L * t) = t by field_simp]
    · rintro _ ⟨t, ht, rfl⟩ x' j
      have h1 := (((h.p_periodic t ht).comp_smul).const_smul (D.lam / U₀ ^ 2)) x' j
      dsimp only [smul_eq_mul] at h1
      rwa [rescalePressure_apply, rescalePressure_apply,
        show D.L / U₀ * (U₀ / D.L * t) = t by field_simp]
    · rintro _ ⟨t, ht, rfl⟩
      have hfun : rescaleVelocity D.L U₀ D.lam u ((U₀ / D.L) * t) =
          fun x' ↦ (D.lam / U₀) • u t (sL x') := funext fun x' ↦ by
        rw [rescaleVelocity_apply, show D.L / U₀ * (U₀ / D.L * t) = t by field_simp]
        rfl
      rw [hfun]
      exact ((h.u_spatial_smooth t ht).comp sL.contDiff).const_smul (D.lam / U₀)
    · rintro _ ⟨t, ht, rfl⟩
      have hfun : rescalePressure D.L U₀ D.lam p ((U₀ / D.L) * t) =
          fun x' ↦ (D.lam / U₀ ^ 2) * p t (sL x') := funext fun x' ↦ by
        rw [rescalePressure_apply, show D.L / U₀ * (U₀ / D.L * t) = t by field_simp]
        rfl
      rw [hfun]
      exact contDiff_const.mul ((h.p_spatial_smooth t ht).comp sL.contDiff)
    · obtain ⟨hcont, hhas⟩ := h.u_time_diff n α
      refine ⟨?_, ?_⟩
      · have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            multiPartialDeriv α (timeDerivVec (rescaleVelocity D.L U₀ D.lam u) q.1) q.2) =
            fun q ↦ (D.L ^ (n + 1) * D.lam / U₀ ^ 2) •
              multiPartialDeriv α (timeDerivVec u ((D.L / U₀) * q.1)) (sL q.2) :=
          funext fun q ↦ hdt_multi n α q.1 q.2
        rw [hfun]
        have hmap : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            ((D.L / U₀) * q.1, sL q.2)) (((fun t ↦ (U₀ / D.L) * t) '' U) ×ˢ Set.univ) :=
          ((continuous_const.mul continuous_fst).prodMk
            (sL.continuous.comp continuous_snd)).continuousOn
        refine (continuous_const_smul _).comp_continuousOn (hcont.comp hmap ?_)
        rintro ⟨_, x'⟩ ⟨⟨t, ht, rfl⟩, _⟩
        dsimp only
        exact ⟨by rwa [show D.L / U₀ * (U₀ / D.L * t) = t by field_simp], mem_univ _⟩
      · rintro _ ⟨t, ht, rfl⟩ x'
        let g : ℝ → ℝ := fun τ' ↦ (D.L / U₀) * τ'
        have hu_fwd : ∀ τ', multiPartialDeriv α (rescaleVelocity D.L U₀ D.lam u τ') x' =
            (D.L ^ n * D.lam / U₀) •
              multiPartialDeriv α (u (g τ')) (D.L • x') := fun τ' ↦ by
          rw [rescaleVelocity_def, multiPartialDeriv_const_smul, multiPartialDeriv_comp_smul,
            smul_smul]
          congr 1
          ring
        simp_rw [hu_fwd]
        rw [hdt_multi n α ((U₀ / D.L) * t) x']
        have ht_eq : g ((U₀ / D.L) * t) = t := by simp only [g]; field_simp
        have hlin : HasDerivAt g (D.L / U₀) ((U₀ / D.L) * t) := by
          simpa only [g, mul_one] using (hasDerivAt_id' ((U₀ / D.L) * t)).const_mul (D.L / U₀)
        have hd1 := (hhas (g ((U₀ / D.L) * t)) (by rwa [ht_eq]) (D.L • x')).scomp _ hlin
        have hd2 := hd1.const_smul (D.L ^ n * D.lam / U₀)
        exact hd2.congr_deriv (by
          dsimp only [g]
          rw [show D.L / U₀ * (U₀ / D.L * t) = t by field_simp, smul_smul]
          congr 1
          rw [pow_succ]
          ring)
    · rintro _ ⟨t, ht, rfl⟩ x'
      rw [hdiv_rescaled, show D.L / U₀ * (U₀ / D.L * t) = t by field_simp, h.div_free t ht _,
        mul_zero]
    · rintro _ ⟨t, ht, rfl⟩ x'
      refine (hpde_pt ((U₀ / D.L) * t) x').mpr ?_
      rw [show D.L / U₀ * (U₀ / D.L * t) = t by field_simp]
      exact h.pde t ht (D.L • x')

end Papers.arxiv_2206_00414

end
