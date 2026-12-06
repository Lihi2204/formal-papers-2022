module

/- Source paper attribution (adapted work):
   Authors: Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
   Title: "Bond-based peridynamics, a survey prospecting nonlocal theories of fluid-dynamics"
   Source: arXiv:2207.06194v2, https://arxiv.org/abs/2207.06194
   Copyright (c) 2022 Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
     https://creativecommons.org/licenses/by/4.0/
     https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: provided without warranties (CC BY 4.0, Section 5).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: nothing herein implies endorsement by the original authors or licensor.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import PaperLib.Analysis.StokesOseenExterior.TranslatingSphere.DragLaw
public import Papers.arxiv_2207_06194.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuum Solid-Fluid Balance Laws and Fading-Memory Peridynamics

This module formalizes the continuum comparison between Lagrangian elastic solids and Eulerian
incompressible fluids together with fading-memory bond-based peridynamics and its infinite-memory
solid and zero-memory fluid limits on `EuclideanSpace ℝ (Fin n)`. It reuses canonical
`Continuum.deformationGrad`, `EuclideanSpace.divergence`, and `TauCeti.PDE.cauchyStress`.

## Main declarations

* Classical Lagrangian solid kinematics and balance laws (reusing `Continuum.deformationGrad`):
  `Papers.arxiv_2207_06194.hasFDerivAt_motion_deformationGrad`,
  `Papers.arxiv_2207_06194.deformationGrad_motion_eq_add_fderiv`,
  `Papers.arxiv_2207_06194.deformationJacobian`, `Papers.arxiv_2207_06194.referentialDensity`,
  `Papers.arxiv_2207_06194.referentialDensity_mul_jacobian`,
  `Papers.arxiv_2207_06194.piola_angular_momentum_iff_cauchy_symm`.
* Classical Eulerian incompressible fluid kinematics, balance laws, and stretching tensor (reusing
  `EuclideanSpace.divergence` and `TauCeti.PDE.cauchyStress`):
  `Papers.arxiv_2207_06194.materialDeriv`,
  `Papers.arxiv_2207_06194.hasDerivAt_comp_trajectory_eq_materialDeriv`,
  `Papers.arxiv_2207_06194.deriv_deriv_trajectory_eq_materialDeriv`,
  `Papers.arxiv_2207_06194.tensorDivergence`, `Papers.arxiv_2207_06194.convectiveFluxDiv`,
  `Papers.arxiv_2207_06194.tensorDivergence_rankOneSymm`,
  `Papers.arxiv_2207_06194.convectiveFluxDiv_eq`,
  `Papers.arxiv_2207_06194.conservative_momentum_iff_materialDeriv`,
  `Papers.arxiv_2207_06194.stretchingTensor`,
  `Papers.arxiv_2207_06194.adjoint_stretchingTensor`,
  `Papers.arxiv_2207_06194.trace_stretchingTensor`,
  `Papers.arxiv_2207_06194.trace_stretchingTensor_eq_zero_iff`,
  `Papers.arxiv_2207_06194.inner_stretchingTensor_self`,
  `Papers.arxiv_2207_06194.cauchyStress_eq_stretchingTensor`,
  `Papers.arxiv_2207_06194.adjoint_cauchyStress_eq_self`.
* Fading-memory bond-based peridynamics and asymptotic solid/fluid limits:
  `Papers.arxiv_2207_06194.extendedDisplacement`, `Papers.arxiv_2207_06194.extendedMotion`,
  `Papers.arxiv_2207_06194.memoryHorizon`, `Papers.arxiv_2207_06194.memoryRelDisp`,
  `Papers.arxiv_2207_06194.memoryForceOp`, `Papers.arxiv_2207_06194.fluidPeridynamicOp`,
  `Papers.arxiv_2207_06194.eulerianVelOfMotion`,
  `Papers.arxiv_2207_06194.invFun_extendedMotion_of_neg`,
  `Papers.arxiv_2207_06194.memoryRelDisp_of_lt`,
  `Papers.arxiv_2207_06194.memoryForceOp_eq_peridynamicForceOp_of_lt`,
  `Papers.arxiv_2207_06194.tendsto_memoryForceOp_atTop`,
  `Papers.arxiv_2207_06194.tendsto_smul_inv_memoryRelDisp_zero`,
  `Papers.arxiv_2207_06194.isLittleO_memoryRelDisp_sub`,
  `Papers.arxiv_2207_06194.tendsto_rateRescaled_memoryForceOp_zero`,
  `Papers.arxiv_2207_06194.tendsto_smul_inv_memoryForceOp_linear_zero`.
* Three-dimensional planar Couette shear benchmark:
  `Papers.arxiv_2207_06194.couetteShearDisp`, `Papers.arxiv_2207_06194.couetteShearVel`,
  `Papers.arxiv_2207_06194.deformationGrad_couetteShearDisp_apply`,
  `Papers.arxiv_2207_06194.deformationJacobian_couetteShearDisp`,
  `Papers.arxiv_2207_06194.divergence_couetteShearVel`,
  `Papers.arxiv_2207_06194.conservative_momentum_couetteShearVel`,
  `Papers.arxiv_2207_06194.stretchingTensor_couetteShearVel_ne_zero`,
  `Papers.arxiv_2207_06194.eulerianVelOfMotion_couetteShearDisp`,
  `Papers.arxiv_2207_06194.couetteShear_intendedDomain_witness`.

## Source correspondence

* `sec: perifluid` (`Kin_lag`, `BalanceLag`, `constit_elast`) — `Continuum.deformationGrad`,
  `hasFDerivAt_motion_deformationGrad`, `deformationGrad_motion_eq_add_fderiv`,
  `deformationJacobian`, `referentialDensity`, `referentialDensity_mul_jacobian`,
  `piola_angular_momentum_iff_cauchy_symm`.
* `sec: perifluid` (`derivataMateriale`, `BalanceEul`, `cost-flu`) — `EuclideanSpace.divergence`,
  `materialDeriv`, `hasDerivAt_comp_trajectory_eq_materialDeriv`,
  `deriv_deriv_trajectory_eq_materialDeriv`, `tensorDivergence`, `convectiveFluxDiv`,
  `tensorDivergence_rankOneSymm`, `convectiveFluxDiv_eq`, `conservative_momentum_iff_materialDeriv`,
  `stretchingTensor`, `adjoint_stretchingTensor`, `trace_stretchingTensor`,
  `trace_stretchingTensor_eq_zero_iff`, `inner_stretchingTensor_self`,
  `TauCeti.PDE.cauchyStress`, `cauchyStress_eq_stretchingTensor`, `adjoint_cauchyStress_eq_self`,
  `conservative_momentum_couetteShearVel`.
* `sec: perifluid` (`memoryperi`, `Solidmemoryperi`, `perifluid`) — `extendedDisplacement`,
  `extendedMotion`, `memoryHorizon`, `memoryRelDisp`, `memoryForceOp`, `fluidPeridynamicOp`,
  `eulerianVelOfMotion`, `memoryForceOp_eq_peridynamicForceOp_of_lt`, `tendsto_memoryForceOp_atTop`,
  `tendsto_smul_inv_memoryRelDisp_zero`, `isLittleO_memoryRelDisp_sub`,
  `tendsto_rateRescaled_memoryForceOp_zero`, `tendsto_smul_inv_memoryForceOp_linear_zero`,
  `couetteShearDisp`, `couetteShearVel`, `divergence_couetteShearVel`,
  `couetteShear_intendedDomain_witness`.

## Formalization notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2207_06194

section EuclideanHelpers

private lemma sum_smul_single_eq {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) = w := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
private lemma norm_euclidean_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [← EuclideanSpace.basisFun_apply]; exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
private lemma abs_apply_le_norm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |w i| ≤ ‖w‖ := by
  have h : w i = ⟪EuclideanSpace.single i (1 : ℝ), w⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
  rw [h]; exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_euclidean_single_one, one_mul])
private lemma norm_le_sum_abs {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ≤ ∑ i : Fin n, |w i| := by
  conv_lhs => rw [← sum_smul_single_eq w]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_euclidean_single_one, mul_one]
private lemma tendsto_finset_sum_vec {α ι E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset ι) {g : ι → α → E} {w : ι → E} (h : ∀ i ∈ s, Tendsto (g i) l (𝓝 (w i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) l (𝓝 (∑ i ∈ s, w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
private lemma tendsto_euclidean_iff {α : Type*} {l : Filter α} {n : ℕ}
    {g : α → EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n)} :
    Tendsto g l (𝓝 w) ↔ ∀ i : Fin n, Tendsto (fun a ↦ g a i) l (𝓝 (w i)) := by
  refine ⟨fun hg i ↦ ?_, fun hi ↦ ?_⟩
  · let p_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (p_i.continuous.tendsto w).comp hg
  · simpa only [sum_smul_single_eq] using tendsto_finset_sum_vec Finset.univ fun i _ ↦
      (hi i).smul_const (EuclideanSpace.single i (1 : ℝ))
private lemma inter_ball_ae_eq_inter_closedBall {n : ℕ} [NeZero n]
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    (Ω₀ ∩ Metric.ball c δ : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      (Ω₀ ∩ Metric.closedBall c δ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume c δ)] with z hz
  have hne : dist z c ≠ δ := fun h ↦ hz (Metric.mem_sphere.mpr h)
  simp only [Set.mem_inter_iff, Metric.mem_ball, Metric.mem_closedBall]
  exact and_congr_right fun _ ↦ ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne⟩

end EuclideanHelpers

/-! ### 1. Classical Lagrangian Solid Kinematics and Referential Balance Laws -/

section LagrangianSolid

variable {n : ℕ}

/-- If $y \mapsto u(y, t)$ is differentiable at $x$, then $y \mapsto \chi(y, t)$ has Fréchet
derivative `Continuum.deformationGrad (fun y ↦ motion u y t) x` at $x$. -/
theorem hasFDerivAt_motion_deformationGrad
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    HasFDerivAt (fun y ↦ motion u y t)
      (Continuum.deformationGrad (fun y ↦ motion u y t) x) x := by
  rw [Continuum.deformationGrad_def,
    show (fun y ↦ motion u y t) = fun y ↦ y + u y t from funext fun y ↦ motion_def u y t]
  exact ((hasFDerivAt_id x).add hu.hasFDerivAt).differentiableAt.hasFDerivAt
/-- Kinematic identity $\mathbf{F}(x, t) = \mathbf{I} + \nabla_x u(x, t)$
(`Continuum.deformationGrad`) for a spatially differentiable displacement field. -/
theorem deformationGrad_motion_eq_add_fderiv
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) :
    Continuum.deformationGrad (fun y ↦ motion u y t) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + fderiv ℝ (fun y ↦ u y t) x := by
  rw [Continuum.deformationGrad_def,
    show (fun y ↦ motion u y t) = fun y ↦ y + u y t from funext fun y ↦ motion_def u y t]
  exact ((hasFDerivAt_id x).add hu.hasFDerivAt).fderiv
/-- Jacobian determinant $J(x, t) = \det \mathbf{F}(x, t)$ of `Continuum.deformationGrad`. -/
noncomputable def deformationJacobian (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  LinearMap.det (Continuum.deformationGrad (fun y ↦ motion u y t) x).toLinearMap
theorem deformationJacobian_def (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deformationJacobian u x t =
      LinearMap.det (Continuum.deformationGrad (fun y ↦ motion u y t) x).toLinearMap := by rfl

end LagrangianSolid

/-- Deformed spatial mass density $\rho = \rho_R / J$. -/
noncomputable def referentialDensity (ρ_R J : ℝ) : ℝ := ρ_R / J
theorem referentialDensity_def (ρ_R J : ℝ) : referentialDensity ρ_R J = ρ_R / J := by rfl
@[simp, grind =] theorem referentialDensity_one (ρ_R : ℝ) : referentialDensity ρ_R 1 = ρ_R := by
  simp [referentialDensity]
/-- Referential mass conservation identity $\rho J = \rho_R$ for $J \neq 0$. -/
theorem referentialDensity_mul_jacobian {ρ_R J : ℝ} (hJ : J ≠ 0) :
    referentialDensity ρ_R J * J = ρ_R := div_mul_cancel₀ ρ_R hJ
/-- Under an isochoric deformation (`deformationJacobian u x t = 1`), spatial density equals
$\rho_R$. -/
theorem referentialDensity_of_deformationJacobian_eq_one {n : ℕ} (ρ_R : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hJ : deformationJacobian u x t = 1) :
    referentialDensity ρ_R (deformationJacobian u x t) = ρ_R := by rw [hJ, referentialDensity_one]
/-- Equivalence between referential Piola–Kirchhoff angular momentum balance
$\mathbf{T}_R \mathbf{F}^\top = \mathbf{F} \mathbf{T}_R^\top$ and symmetry
$\mathbf{T}^\top = \mathbf{T}$ of $\mathbf{T} = J^{-1} \mathbf{T}_R \mathbf{F}^\top$
when $J = \det \mathbf{F} \neq 0$. -/
theorem piola_angular_momentum_iff_cauchy_symm {n : ℕ}
    (T_R F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hJ : LinearMap.det F ≠ 0) :
    T_R ∘ₗ LinearMap.adjoint F = F ∘ₗ LinearMap.adjoint T_R ↔
      LinearMap.adjoint ((LinearMap.det F)⁻¹ • (T_R ∘ₗ LinearMap.adjoint F)) =
        (LinearMap.det F)⁻¹ • (T_R ∘ₗ LinearMap.adjoint F) := by
  have hadj : LinearMap.adjoint ((LinearMap.det F)⁻¹ • (T_R ∘ₗ LinearMap.adjoint F)) =
      (LinearMap.det F)⁻¹ • (F ∘ₗ LinearMap.adjoint T_R) := by
    rw [map_smulₛₗ LinearMap.adjoint, starRingEnd_apply, star_trivial, LinearMap.adjoint_comp,
      LinearMap.adjoint_adjoint]
  rw [hadj, smul_right_inj (inv_ne_zero hJ), eq_comm]

/-! ### 2. Classical Eulerian Incompressible Fluid Kinematics and Balance Laws -/

section EulerianFluid

variable {n : ℕ}

/-- Eulerian material derivative $\partial_t v(z, t) + [\nabla_z v(z, t)]\,v(z, t)$. -/
noncomputable def materialDeriv (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  deriv (fun τ ↦ v z τ) t + fderiv ℝ (fun w ↦ v w t) z (v z t)
theorem materialDeriv_def (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    materialDeriv v z t = deriv (fun τ ↦ v z τ) t + fderiv ℝ (fun w ↦ v w t) z (v z t) := by rfl

/-- Lagrangian-to-Eulerian chain rule: along $\chi$ satisfying $\dot{\chi}(t) = v(\chi(t), t)$ for
jointly differentiable $v$, the derivative of $\tau \mapsto v(\chi(\tau), \tau)$ at $t$ equals
`materialDeriv v (χ t) t`. -/
theorem hasDerivAt_comp_trajectory_eq_materialDeriv
    {v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {χ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hχ : HasDerivAt χ (v (χ t) t) t)
    (hv : DifferentiableAt ℝ (Function.uncurry v) (χ t, t)) :
    HasDerivAt (fun τ ↦ v (χ τ) τ) (materialDeriv v (χ t) t) t := by
  let L := fderiv ℝ (Function.uncurry v) (χ t, t)
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun τ ↦ (χ t, τ)
  let γ₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ := fun w ↦ (w, t)
  let γ₃ : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun τ ↦ (χ τ, τ)
  have hL : HasFDerivAt (Function.uncurry v) L (χ t, t) := hv.hasFDerivAt
  have ht_part : HasDerivAt (fun τ ↦ v (χ t) τ) (L (0, 1)) t := by
    have hemb : HasDerivAt γ₁ (0, 1) t := (hasDerivAt_const t (χ t)).prodMk (hasDerivAt_id t)
    exact (show HasFDerivAt (Function.uncurry v) L (γ₁ t) from hL).comp_hasDerivAt t hemb
  have hz_part : HasFDerivAt (fun w ↦ v w t)
      (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (χ t) :=
    (show HasFDerivAt (Function.uncurry v) L (γ₂ (χ t)) from hL).comp (χ t)
      ((hasFDerivAt_id (χ t)).prodMk (hasFDerivAt_const t (χ t)))
  have hcurve : HasDerivAt γ₃ (v (χ t) t, 1) t := hχ.prodMk (hasDerivAt_id t)
  have htot : HasDerivAt (fun τ ↦ v (χ τ) τ) (L (v (χ t) t, 1)) t :=
    (show HasFDerivAt (Function.uncurry v) L (γ₃ t) from hL).comp_hasDerivAt t hcurve
  refine htot.congr_deriv ?_
  rw [materialDeriv_def, ht_part.deriv, hz_part.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ← map_add]
  congr 1; ext <;> simp

/-- Second-derivative particle acceleration identity: if $\dot{\chi}(\tau) = v(\chi(\tau), \tau)$
near $t$ and $v$ is jointly differentiable at $(\chi(t), t)$, then $\ddot{\chi}(t) = Dv/Dt$. -/
theorem deriv_deriv_trajectory_eq_materialDeriv
    {v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {χ : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t)
    (hχ : ∀ τ ∈ s, HasDerivAt χ (v (χ τ) τ) τ)
    (hv : DifferentiableAt ℝ (Function.uncurry v) (χ t, t)) :
    deriv (deriv χ) t = materialDeriv v (χ t) t := by
  have hcomp := hasDerivAt_comp_trajectory_eq_materialDeriv (hχ t (mem_of_mem_nhds hs)) hv
  refine (hcomp.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hs] with τ hτ using (hχ τ hτ).deriv

/-- Spatial divergence $(\nabla_{\mathbf{z}} \cdot \mathbf{T})(\mathbf{z}) =
\sum_j \partial_{z_j} (\mathbf{T}(\mathbf{z})\,\mathbf{e}_j)$ of a second-order tensor field on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def tensorDivergence
    (T : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin n, fderiv ℝ (fun w ↦ T w (EuclideanSpace.single j 1)) z (EuclideanSpace.single j 1)
theorem tensorDivergence_def
    (T : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    tensorDivergence T z = ∑ j : Fin n,
      fderiv ℝ (fun w ↦ T w (EuclideanSpace.single j 1)) z (EuclideanSpace.single j 1) := by rfl
@[simp] theorem tensorDivergence_const
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    tensorDivergence (fun _ ↦ C) z = 0 := by simp [tensorDivergence]
/-- Additivity of `tensorDivergence` for differentiable tensor fields. -/
theorem tensorDivergence_add
    {T₁ T₂ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)}
    (hT₁ : DifferentiableAt ℝ T₁ z) (hT₂ : DifferentiableAt ℝ T₂ z) :
    tensorDivergence (T₁ + T₂) z = tensorDivergence T₁ z + tensorDivergence T₂ z := by
  simp only [tensorDivergence_def, Pi.add_apply, add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun w ↦ T₁ w (EuclideanSpace.single j 1) + T₂ w (EuclideanSpace.single j 1)) =
    (fun w ↦ T₁ w (EuclideanSpace.single j 1)) + (fun w ↦ T₂ w (EuclideanSpace.single j 1))
    from rfl, fderiv_add (hT₁.clm_apply (differentiableAt_const _))
    (hT₂.clm_apply (differentiableAt_const _)), add_apply]
/-- Scalar homogeneity of `tensorDivergence` for a differentiable tensor field. -/
theorem tensorDivergence_smul (c : ℝ)
    {T : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hT : DifferentiableAt ℝ T z) :
    tensorDivergence (c • T) z = c • tensorDivergence T z := by
  simp only [tensorDivergence_def, Pi.smul_apply, smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun w ↦ c • T w (EuclideanSpace.single j 1)) =
    c • (fun w ↦ T w (EuclideanSpace.single j 1)) from rfl,
    fderiv_const_smul (hT.clm_apply (differentiableAt_const _)), smul_apply]
/-- Subtraction of `tensorDivergence` for differentiable tensor fields. -/
theorem tensorDivergence_sub
    {T₁ T₂ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)}
    (hT₁ : DifferentiableAt ℝ T₁ z) (hT₂ : DifferentiableAt ℝ T₂ z) :
    tensorDivergence (T₁ - T₂) z = tensorDivergence T₁ z - tensorDivergence T₂ z := by
  rw [show T₁ - T₂ = T₁ + (-1 : ℝ) • T₂ from by ext; simp [sub_eq_add_neg],
    tensorDivergence_add hT₁ (hT₂.const_smul (-1)), tensorDivergence_smul (-1) hT₂,
    neg_one_smul, sub_eq_add_neg]
/-- Differentiability of $w \mapsto v(w) \otimes v(w)$ (`rankOneSymm (v w)`) at $z$. -/
theorem differentiableAt_rankOneSymm_comp
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (fun w ↦ rankOneSymm (v w)) z := by
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearIsometry
  rw [show (fun w ↦ rankOneSymm (v w)) = fun w ↦ ContinuousLinearMap.smulRightL ℝ _ _
    (D.toContinuousLinearMap (v w)) (v w) from funext fun w ↦ rankOneSymm_def (v w)]
  exact (((ContinuousLinearMap.smulRightL ℝ _ _).differentiableAt.comp z
    (D.toContinuousLinearMap.differentiableAt.comp z hv))).clm_apply hv
/-- Convective momentum-flux divergence $\sum_{j=1}^n \partial_{z_j}(v_j(z) v(z))$. -/
noncomputable def convectiveFluxDiv (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin n, fderiv ℝ (fun w ↦ (v w j) • v w) z (EuclideanSpace.single j 1)
theorem convectiveFluxDiv_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    convectiveFluxDiv v z =
      ∑ j : Fin n, fderiv ℝ (fun w ↦ (v w j) • v w) z (EuclideanSpace.single j 1) := by rfl
/-- Divergence of $w \mapsto v(w) \otimes v(w)$ (`rankOneSymm (v w)`) equals `convectiveFluxDiv`. -/
theorem tensorDivergence_rankOneSymm (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    tensorDivergence (fun w ↦ rankOneSymm (v w)) z = convectiveFluxDiv v z := by
  simp_rw [tensorDivergence_def, convectiveFluxDiv_def, rankOneSymm_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
/-- Product identity $\nabla_z \cdot (v \otimes v) = (\nabla_z \cdot v)\,v + [\nabla_z v]\,v$. -/
theorem convectiveFluxDiv_eq {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hv : DifferentiableAt ℝ v z) :
    convectiveFluxDiv v z = EuclideanSpace.divergence v z • v z + fderiv ℝ v z (v z) := by
  rw [convectiveFluxDiv_def]
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun w ↦ (v w j) • v w) z (EuclideanSpace.single j 1) =
        (fderiv ℝ v z (EuclideanSpace.single j 1) j) • v z +
          v z j • fderiv ℝ v z (EuclideanSpace.single j 1) := fun j ↦ by
    let p_j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hprod : HasFDerivAt (fun w ↦ (v w j) • v w)
        ((v z j) • fderiv ℝ v z + (p_j.comp (fderiv ℝ v z)).smulRight (v z)) z :=
      (p_j.hasFDerivAt.comp z hv.hasFDerivAt).smul hv.hasFDerivAt
    rw [hprod.fderiv]
    simp only [p_j, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, add_comm]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, EuclideanSpace.divergence_eq_sum_inner_fderiv]
  simp_rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
  congr 1; simp_rw [← ContinuousLinearMap.map_smul]; rw [← map_sum, sum_smul_single_eq]
/-- Under incompressibility $\nabla_z \cdot v(\cdot, t) = 0$, conservative Eulerian linear momentum
balance $\rho \partial_t v = \nabla_z \cdot (\mathbf{T} - \rho v \otimes v) + b_0$ holds at
$(z, t)$ if and only if $\rho \frac{D v}{D t} = \nabla_z \cdot \mathbf{T} + b_0$. -/
theorem conservative_momentum_iff_materialDeriv (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (b₀ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hT : DifferentiableAt ℝ (fun w ↦ T w t) z)
    (hv : DifferentiableAt ℝ (fun w ↦ v w t) z)
    (hdiv : EuclideanSpace.divergence (fun w ↦ v w t) z = 0) :
    ρ • deriv (fun τ ↦ v z τ) t =
        tensorDivergence (fun w ↦ T w t - ρ • rankOneSymm (v w t)) z + b₀ z t ↔
      ρ • materialDeriv v z t = tensorDivergence (fun w ↦ T w t) z + b₀ z t := by
  have hrank : DifferentiableAt ℝ (fun w ↦ rankOneSymm (v w t)) z :=
    differentiableAt_rankOneSymm_comp hv
  have hsub : tensorDivergence (fun w ↦ T w t - ρ • rankOneSymm (v w t)) z =
      tensorDivergence (fun w ↦ T w t) z - ρ • fderiv ℝ (fun w ↦ v w t) z (v z t) := by
    rw [show (fun w ↦ T w t - ρ • rankOneSymm (v w t)) =
      (fun w ↦ T w t) - ρ • (fun w ↦ rankOneSymm (v w t)) from rfl,
      tensorDivergence_sub hT (hrank.const_smul ρ), tensorDivergence_smul ρ hrank,
      tensorDivergence_rankOneSymm, convectiveFluxDiv_eq hv, hdiv, zero_smul, zero_add]
  rw [hsub, materialDeriv_def, smul_add]
  refine ⟨fun h ↦ by rw [h]; abel, fun h ↦ ?_⟩
  have h' := congr_arg (fun y ↦ y - ρ • fderiv ℝ (fun w ↦ v w t) z (v z t)) h
  exact (by abel : _ = _).trans (h'.trans (by abel))
/-- Eulerian stretching tensor $\mathbf{D}(z) = \frac{1}{2}(\nabla_z v(z) + \nabla_z v(z)^\top)$. -/
noncomputable def stretchingTensor (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • ((fderiv ℝ v z).toLinearMap + LinearMap.adjoint (fderiv ℝ v z).toLinearMap)
theorem stretchingTensor_def (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    stretchingTensor v z = (1 / 2 : ℝ) •
      ((fderiv ℝ v z).toLinearMap + LinearMap.adjoint (fderiv ℝ v z).toLinearMap) := by rfl
/-- Self-adjointness $\mathbf{D}(z)^\top = \mathbf{D}(z)$ of `stretchingTensor`. -/
@[simp, grind =] theorem adjoint_stretchingTensor
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    LinearMap.adjoint (stretchingTensor v z) = stretchingTensor v z := by
  rw [stretchingTensor_def, map_smulₛₗ LinearMap.adjoint, starRingEnd_apply, star_trivial,
    map_add, LinearMap.adjoint_adjoint, add_comm]
/-- Quadratic fiber stretching-rate identity
$\langle \mathbf{D}(z) e, e \rangle = \langle [\nabla_z v(z)] e, e \rangle$. -/
theorem inner_stretchingTensor_self (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z e : EuclideanSpace ℝ (Fin n)) :
    ⟪stretchingTensor v z e, e⟫_ℝ = ⟪fderiv ℝ v z e, e⟫_ℝ := by
  rw [stretchingTensor_def, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left,
    inner_add_left, LinearMap.adjoint_inner_left]
  dsimp only [ContinuousLinearMap.coe_coe]; rw [real_inner_comm e ((fderiv ℝ v z) e)]; ring
/-- Trace identity $\mathrm{tr}\,\mathbf{D}(z) = (\nabla_z \cdot v)(z)$. -/
theorem trace_stretchingTensor (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (stretchingTensor v z) =
      EuclideanSpace.divergence v z := by
  rw [LinearMap.trace_eq_sum_inner (stretchingTensor v z) (EuclideanSpace.basisFun (Fin n) ℝ),
    EuclideanSpace.divergence_eq_sum_inner_fderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, real_inner_comm, inner_stretchingTensor_self]
/-- `stretchingTensor v z` is trace-free if and only if `EuclideanSpace.divergence v z = 0`. -/
theorem trace_stretchingTensor_eq_zero_iff (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (stretchingTensor v z) = 0 ↔
      EuclideanSpace.divergence v z = 0 := by rw [trace_stretchingTensor]
/-- Relation between canonical `TauCeti.PDE.cauchyStress` and `stretchingTensor`:
$\mathbf{T}(z) = -p(z)\,\mathbf{I} + 2\mu\,\mathbf{D}(z)$. -/
theorem cauchyStress_eq_stretchingTensor (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.cauchyStress μ v p z =
      -(p z • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) +
        (2 * μ) • LinearMap.toContinuousLinearMap (stretchingTensor v z) := by
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_right ℝ fun y ↦ ?_
  simp only [TauCeti.PDE.cauchyStress_apply, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', stretchingTensor_def,
    LinearMap.smul_apply, LinearMap.add_apply, inner_add_left, inner_neg_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
    ContinuousLinearMap.coe_coe]
  ring
/-- Self-adjointness $\mathbf{T}(z)^\top = \mathbf{T}(z)$ of `TauCeti.PDE.cauchyStress`. -/
theorem adjoint_cauchyStress_eq_self (μ : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    LinearMap.adjoint (TauCeti.PDE.cauchyStress μ v p z).toLinearMap =
      (TauCeti.PDE.cauchyStress μ v p z).toLinearMap := by
  refine LinearMap.ext fun w ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  exact (TauCeti.PDE.inner_cauchyStress_eq μ v p z w y).symm

end EulerianFluid

/-! ### 3. Fading-Memory Bond-Based Peridynamics and Solid/Fluid Limits -/

section FadingMemoryKinematics

variable {n : ℕ}

/-- Time-extended displacement $\tilde{u}(x, t)$, equal to $u(x, t)$ for $t \ge 0$ and $0$ for
$t < 0$. -/
noncomputable def extendedDisplacement
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if 0 ≤ t then u x t else 0
theorem extendedDisplacement_def (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    extendedDisplacement u x t = if 0 ≤ t then u x t else 0 := by rfl
/-- For $t \ge 0$, `extendedDisplacement u x t` agrees with $u(x, t)$. -/
theorem extendedDisplacement_of_nonneg (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    extendedDisplacement u x t = u x t := by simp [extendedDisplacement, ht]
/-- For $t < 0$, `extendedDisplacement u x t` vanishes. -/
theorem extendedDisplacement_of_neg (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t < 0) :
    extendedDisplacement u x t = 0 := by simp [extendedDisplacement, not_le_of_gt ht]

/-- Time-extended motion $\chi(x, t) = x + \tilde{u}(x, t)$, equal to `motion u x t` for $t \ge 0$
and $x$ for $t < 0$. -/
noncomputable def extendedMotion (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x + extendedDisplacement u x t
theorem extendedMotion_def (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    extendedMotion u x t = x + extendedDisplacement u x t := by rfl
/-- For $t \ge 0$, `extendedMotion u x t` agrees with `motion u x t`. -/
theorem extendedMotion_of_nonneg (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) : extendedMotion u x t = motion u x t := by
  rw [extendedMotion_def, extendedDisplacement_of_nonneg u x ht, ← motion_def]
/-- For $t < 0$, `extendedMotion u x t` fixes the reference position $x$. -/
theorem extendedMotion_of_neg (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t < 0) : extendedMotion u x t = x := by
  rw [extendedMotion_def, extendedDisplacement_of_neg u x ht, add_zero]

/-- For $t > 0$, `deriv (extendedMotion u x) t` equals `deriv (u x) t`. -/
theorem deriv_extendedMotion_of_pos (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    deriv (extendedMotion u x) t = deriv (u x) t := by
  have heq : extendedMotion u x =ᶠ[𝓝 t] fun τ ↦ x + u x τ := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    rw [extendedMotion_def, extendedDisplacement_of_nonneg u x (le_of_lt hτ)]
  rw [heq.deriv_eq, deriv_const_add]

/-- Geometrical memory horizon $B_\delta(x, \tau) = \{z : \|\chi(x, \tau) - z\| < \delta\}$. -/
noncomputable def memoryHorizon (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball (extendedMotion u x τ) δ
theorem memoryHorizon_def (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    memoryHorizon u δ x τ = Metric.ball (extendedMotion u x τ) δ := by rfl
theorem mem_memoryHorizon_iff (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (x z : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    z ∈ memoryHorizon u δ x τ ↔ ‖extendedMotion u x τ - z‖ < δ := by
  rw [memoryHorizon_def, Metric.mem_ball, dist_eq_norm, norm_sub_rev]

/-- At any negative remembered time $\tau < 0$, `memoryHorizon u δ x τ` reduces to $B_\delta(x)$. -/
theorem memoryHorizon_of_neg (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : τ < 0) :
    memoryHorizon u δ x τ = Metric.ball x δ := by
  rw [memoryHorizon_def, extendedMotion_of_neg u x hτ]

/-- Fading-memory relative displacement $\eta_s(x, z, t)$ between $z$ and $x$ from time $t - s$. -/
noncomputable def memoryRelDisp (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x z : EuclideanSpace ℝ (Fin n)) (t s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let p := Function.invFun (fun x' ↦ extendedMotion u x' (t - s)) z
  (extendedMotion u p t - extendedMotion u p (t - s)) -
    (extendedMotion u x t - extendedMotion u x (t - s))
theorem memoryRelDisp_def (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x z : EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    memoryRelDisp u x z t s =
      (extendedMotion u (Function.invFun (fun x' ↦ extendedMotion u x' (t - s)) z) t -
        extendedMotion u (Function.invFun (fun x' ↦ extendedMotion u x' (t - s)) z) (t - s)) -
      (extendedMotion u x t - extendedMotion u x (t - s)) := by rfl

/-- Fading-memory peridynamic internal force operator with memory parameter $s$. -/
noncomputable def memoryForceOp
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t s : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ z in Ω₀ ∩ memoryHorizon u δ x (t - s),
    f (z - extendedMotion u x (t - s)) (memoryRelDisp u x z t s)
theorem memoryForceOp_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (t s : ℝ) : memoryForceOp f Ω₀ δ u x t s = ∫ z in Ω₀ ∩ memoryHorizon u δ x (t - s),
      f (z - extendedMotion u x (t - s)) (memoryRelDisp u x z t s) := by rfl

/-- Zero-memory fluid peridynamic internal force operator at time $t$. -/
noncomputable def fluidPeridynamicOp
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (δs : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ z in Ω₀ ∩ memoryHorizon u δ x t,
    f (z - extendedMotion u x t) (δs • (v z t - deriv (extendedMotion u x) t))
theorem fluidPeridynamicOp_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (δs : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : fluidPeridynamicOp f Ω₀ δ u v δs x t =
      ∫ z in Ω₀ ∩ memoryHorizon u δ x t,
        f (z - extendedMotion u x t) (δs • (v z t - deriv (extendedMotion u x) t)) := by rfl

/-- Eulerian velocity field $v(z, \tau) = \partial_\tau \chi(\chi^{-1}(z, \tau), \tau)$. -/
noncomputable def eulerianVelOfMotion (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  deriv (extendedMotion u (Function.invFun (fun x' ↦ extendedMotion u x' τ) z)) τ
theorem eulerianVelOfMotion_def (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    eulerianVelOfMotion u z τ =
      deriv (extendedMotion u (Function.invFun (fun x' ↦ extendedMotion u x' τ) z)) τ := by rfl

/-- When `x' ↦ extendedMotion u x' τ` is injective, `eulerianVelOfMotion u (χ(x, τ)) τ` equals
$\partial_\tau \chi(x, \tau)$. -/
theorem eulerianVelOfMotion_extendedMotion
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {τ : ℝ}
    (hinj : Function.Injective (fun x' ↦ extendedMotion u x' τ)) (x : EuclideanSpace ℝ (Fin n)) :
    eulerianVelOfMotion u (extendedMotion u x τ) τ = deriv (extendedMotion u x) τ := by
  rw [eulerianVelOfMotion_def, Function.leftInverse_invFun hinj x]

/-- For $\tau < 0$, the inverse map of `x' ↦ extendedMotion u x' τ` is `id`. -/
theorem invFun_extendedMotion_of_neg (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : τ < 0) : Function.invFun (fun x' ↦ extendedMotion u x' τ) = id := by
  rw [show (fun x' ↦ extendedMotion u x' τ) = id from funext fun x' ↦ extendedMotion_of_neg u x' hτ]
  exact funext fun z ↦ Function.leftInverse_invFun Function.injective_id z

/-- Whenever $0 \le t < s$, `memoryRelDisp u x z t s` reduces to $u(z, t) - u(x, t)$. -/
theorem memoryRelDisp_of_lt (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x z : EuclideanSpace ℝ (Fin n)) {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) :
    memoryRelDisp u x z t s = u z t - u x t := by
  have hneg : t - s < 0 := sub_neg.mpr hts
  rw [memoryRelDisp_def, invFun_extendedMotion_of_neg u hneg, id_eq,
    extendedMotion_of_neg u z hneg, extendedMotion_of_neg u x hneg, extendedMotion_def u z t,
    extendedMotion_def u x t, extendedDisplacement_of_nonneg u z ht,
    extendedDisplacement_of_nonneg u x ht, add_sub_cancel_left, add_sub_cancel_left]

end FadingMemoryKinematics

/-- Finite-threshold solid recovery: for $s > t \ge 0$, `memoryForceOp = peridynamicForceOp`. -/
theorem memoryForceOp_eq_peridynamicForceOp_of_lt {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) :
    memoryForceOp f Ω₀ δ u x t s = peridynamicForceOp f Ω₀ δ (fun y ↦ u y t) x := by
  have hneg : t - s < 0 := sub_neg.mpr hts
  rw [memoryForceOp_def, peridynamicForceOp_def, memoryHorizon_of_neg u δ x hneg,
    extendedMotion_of_neg u x hneg]
  simp_rw [memoryRelDisp_of_lt u x _ ht hts]
  exact setIntegral_congr_set (inter_ball_ae_eq_inter_closedBall Ω₀ x δ)

/-- Infinite-memory solid limit: as $s \to \infty$, `memoryForceOp` tends to `peridynamicForceOp`.
-/
theorem tendsto_memoryForceOp_atTop {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s ↦ memoryForceOp f Ω₀ δ u x t s) atTop
      (𝓝 (peridynamicForceOp f Ω₀ δ (fun y ↦ u y t) x)) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop t] with s hts
    exact (memoryForceOp_eq_peridynamicForceOp_of_lt f Ω₀ δ u x ht hts).symm

section ZeroMemoryHelpers

private lemma tendsto_const_sub_nhdsGT_zero (t : ℝ) :
    Tendsto (fun s : ℝ ↦ t - s) (𝓝[>] 0) (𝓝 t) := by
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa [sub_zero] using (tendsto_const_nhds (x := t)).sub hid
private lemma hasDerivAt_extendedMotion_of_pos {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (p : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) (hp : DifferentiableAt ℝ (u p) τ) :
    HasDerivAt (extendedMotion u p) (deriv (u p) τ) τ := by
  refine (hp.hasDerivAt.const_add p).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hτ] with r hr
  rw [extendedMotion_def, extendedDisplacement_of_nonneg u p (le_of_lt hr)]
private lemma exists_coord_mvt_extendedMotion {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ p, ∀ τ > 0, DifferentiableAt ℝ (u p) τ)
    (p : EuclideanSpace ℝ (Fin n)) (t s : ℝ) (hts : 0 < t - s) (hs : 0 < s) (i : Fin n) :
    ∃ c ∈ Set.Ioo (t - s) t,
      s⁻¹ * (extendedMotion u p t i - extendedMotion u p (t - s) i) = deriv (u p) c i := by
  let p_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hder : ∀ r ∈ Set.Icc (t - s) t,
      HasDerivAt (fun τ ↦ extendedMotion u p τ i) (deriv (u p) r i) r := fun r hr ↦
    p_i.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_extendedMotion_of_pos p
      (lt_of_lt_of_le hts hr.1) (hdiff p r (lt_of_lt_of_le hts hr.1)))
  rcases exists_hasDerivAt_eq_slope (fun τ ↦ extendedMotion u p τ i) (fun τ ↦ deriv (u p) τ i)
      (sub_lt_self t hs) (fun r hr ↦ (hder r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ hder r ⟨hr.1.le, hr.2.le⟩) with ⟨c, hc, hslope⟩
  rw [sub_sub_cancel, div_eq_inv_mul] at hslope; exact ⟨c, hc, hslope.symm⟩
private lemma tendsto_slope_extendedMotion_inv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < t)
    (hdiff : ∀ p, ∀ τ > 0, DifferentiableAt ℝ (u p) τ)
    {p : ℝ → EuclideanSpace ℝ (Fin n)} {p₀ : EuclideanSpace ℝ (Fin n)}
    (hp : Tendsto (fun s ↦ p (t - s)) (𝓝[>] 0) (𝓝 p₀))
    (hcont : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u q.1) q.2) (p₀, t)) :
    Tendsto (fun s ↦ s⁻¹ • (extendedMotion u (p (t - s)) t - extendedMotion u (p (t - s)) (t - s)))
      (𝓝[>] 0) (𝓝 (deriv (u p₀) t)) := by
  rw [tendsto_euclidean_iff]; intro i; rw [Metric.tendsto_nhds]; intro ε hε
  let p_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcont_i : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u q.1) q.2 i)
      (p₀, t) := (p_i.continuous.tendsto _).comp hcont
  rcases Metric.continuousAt_iff.mp hcont_i ε hε with ⟨r, hr, hball⟩
  filter_upwards [hp.eventually (Metric.ball_mem_nhds p₀ hr),
    Ioo_mem_nhdsGT (lt_min (half_pos ht) hr)] with s hps hs
  have hs_lt_half : s < t / 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
  have hs_lt_r : s < r := lt_of_lt_of_le hs.2 (min_le_right _ _)
  rcases exists_coord_mvt_extendedMotion hdiff (p (t - s)) t s (by linarith) hs.1 i with
    ⟨c, hc, hceq⟩
  rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hceq]
  have hc_dist : dist c t < r := by
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hc.1, hc.2]
  have hprod_dist : dist (p (t - s), c) (p₀, t) < r := by
    rw [Prod.dist_eq]; exact max_lt hps hc_dist
  exact hball hprod_dist

private lemma tendsto_slope_extendedMotion_fixed {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) (hx : DifferentiableAt ℝ (u x) t) :
    Tendsto (fun s ↦ s⁻¹ • (extendedMotion u x t - extendedMotion u x (t - s)))
      (𝓝[>] 0) (𝓝 (deriv (u x) t)) := by
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hid.neg, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using neg_ne_zero.mpr (ne_of_gt hs)
  exact ((hasDerivAt_extendedMotion_of_pos x ht hx).tendsto_slope_zero.comp hneg).congr'
    (Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_def]; rw [inv_neg, neg_smul, ← smul_neg, neg_sub, ← sub_eq_add_neg])

private lemma tendsto_indicator_ball_off_sphere {n : ℕ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n)}
    {c₀ : EuclideanSpace ℝ (Fin n)} (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀))
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∉ Metric.sphere c₀ δ)
    (hg : dist z c₀ < δ → Tendsto (fun s ↦ g s z) (𝓝[>] 0) (𝓝 (g₀ z))) :
    Tendsto (fun s ↦ (Ω₀ ∩ Metric.ball (c s) δ).indicator (g s) z) (𝓝[>] 0)
      (𝓝 ((Ω₀ ∩ Metric.ball c₀ δ).indicator g₀ z)) := by
  by_cases hzΩ : z ∈ Ω₀
  · rcases lt_or_gt_of_ne (fun h ↦ hz (Metric.mem_sphere.mpr h)) with hlt | hgt
    · have hm₀ : z ∈ Ω₀ ∩ Metric.ball c₀ δ := ⟨hzΩ, Metric.mem_ball.mpr hlt⟩
      rw [indicator_of_mem hm₀]; refine (hg hlt).congr' ?_
      filter_upwards [hc.eventually (Metric.ball_mem_nhds c₀ (sub_pos.mpr hlt))] with s hs
      have htri : dist z (c s) ≤ dist z c₀ + dist (c s) c₀ := by
        simpa [dist_comm c₀ (c s)] using dist_triangle z c₀ (c s)
      have hms : z ∈ Ω₀ ∩ Metric.ball (c s) δ :=
        ⟨hzΩ, Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hs])⟩
      rw [indicator_of_mem hms]
    · have hm₀ : z ∉ Ω₀ ∩ Metric.ball c₀ δ := fun h ↦ not_lt_of_gt hgt (Metric.mem_ball.mp h.2)
      rw [indicator_of_notMem hm₀]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc.eventually (Metric.ball_mem_nhds c₀ (sub_pos.mpr hgt))] with s hs
      have hnot : z ∉ Ω₀ ∩ Metric.ball (c s) δ := fun hm ↦ by
        linarith [Metric.mem_ball.mp hs, Metric.mem_ball.mp hm.2, dist_triangle z (c s) c₀]
      rw [indicator_of_notMem hnot]
  · have hm₀ : z ∉ Ω₀ ∩ Metric.ball c₀ δ := fun h ↦ hzΩ h.1
    rw [indicator_of_notMem hm₀]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.univ_mem] with s _
    have hms : z ∉ Ω₀ ∩ Metric.ball (c s) δ := fun h ↦ hzΩ h.1
    rw [indicator_of_notMem hms]

private lemma exists_uniform_bound_rateRescaled {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous (Function.uncurry f)) (δ δs : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t)
    (hdiff : ∀ p, ∀ τ > 0, DifferentiableAt ℝ (u p) τ)
    (hcont_deriv : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u q.1) q.2))
    (hinv_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Function.invFun (fun x' ↦ extendedMotion u x' q.2) q.1) (Set.univ ×ˢ Set.Ioo 0 (t + 1))) :
    ∃ B ≥ 0, ∀ s ∈ Set.Ioo 0 (t / 2), dist (extendedMotion u x (t - s)) (extendedMotion u x t) < 1 →
      ∀ z ∈ Metric.ball (extendedMotion u x (t - s)) δ,
        z ∈ Metric.closedBall (extendedMotion u x t) (|δ| + 1) ∧
          ‖f (z - extendedMotion u x (t - s)) ((δs / s) • memoryRelDisp u x z t s)‖ ≤ B := by
  let c₀ := extendedMotion u x t
  let Kz : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall c₀ (|δ| + 1)
  let Kτ : Set ℝ := Set.Icc (t / 2) t
  let Φ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ Function.invFun (fun x' ↦ extendedMotion u x' q.2) q.1
  have hKzKτ_sub : Kz ×ˢ Kτ ⊆ Set.univ ×ˢ Set.Ioo 0 (t + 1) :=
    Set.prod_mono (Set.subset_univ _) fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hKτ_compact : IsCompact Kτ := isCompact_Icc
  have hKp_compact : IsCompact (Φ '' (Kz ×ˢ Kτ) ∪ {x}) :=
    (((isCompact_closedBall c₀ (|δ| + 1)).prod hKτ_compact).image_of_continuousOn
      (hinv_cont.mono hKzKτ_sub)).union isCompact_singleton
  rcases (hKp_compact.prod hKτ_compact).bddAbove_image hcont_deriv.norm.continuousOn with ⟨M, hM⟩
  let R_η : ℝ := |δs| * (2 * (n : ℝ) * max M 0)
  rcases ((isCompact_closedBall 0 (|δ| + 2)).prod (isCompact_closedBall 0 R_η)).bddAbove_image
      hf.norm.continuousOn with ⟨Bf, hBf⟩
  refine ⟨max Bf 0, le_max_right Bf 0, fun s hs hdist_cs z hz ↦ ?_⟩
  have hdist_z_cs : dist z (extendedMotion u x (t - s)) < δ := Metric.mem_ball.mp hz
  have hz_Kz : z ∈ Kz := Metric.mem_closedBall.mpr
    (by linarith [dist_triangle z (extendedMotion u x (t - s)) c₀, le_abs_self δ])
  refine ⟨hz_Kz, ?_⟩
  have hts_Kτ : t - s ∈ Kτ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hp_mem : Φ (z, t - s) ∈ Φ '' (Kz ×ˢ Kτ) ∪ {x} := Or.inl ⟨(z, t - s), ⟨hz_Kz, hts_Kτ⟩, rfl⟩
  have hcoord_le : ∀ i : Fin n, |(s⁻¹ • memoryRelDisp u x z t s) i| ≤ 2 * max M 0 := fun i ↦ by
    rcases exists_coord_mvt_extendedMotion hdiff (Φ (z, t - s)) t s (by linarith [hs.2]) hs.1 i with
      ⟨c₁, hc₁, hq₁⟩
    rcases exists_coord_mvt_extendedMotion hdiff x t s (by linarith [hs.2]) hs.1 i with
      ⟨c₂, hc₂, hq₂⟩
    have hi₁ : |deriv (u (Φ (z, t - s))) c₁ i| ≤ max M 0 := (abs_apply_le_norm _ i).trans
      ((hM ⟨(Φ (z, t - s), c₁), ⟨hp_mem, by linarith [hc₁.1, hts_Kτ.1], hc₁.2.le⟩, rfl⟩).trans
        (le_max_left M 0))
    have hi₂ : |deriv (u x) c₂ i| ≤ max M 0 := (abs_apply_le_norm _ i).trans
      ((hM ⟨(x, c₂), ⟨Or.inr rfl, by linarith [hc₂.1, hts_Kτ.1], hc₂.2.le⟩, rfl⟩).trans
        (le_max_left M 0))
    rw [memoryRelDisp_def, smul_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.sub_apply, smul_eq_mul, smul_eq_mul, hq₁, hq₂]
    linarith [abs_sub (deriv (u (Φ (z, t - s))) c₁ i) (deriv (u x) c₂ i)]
  have hrate_bound : ‖s⁻¹ • memoryRelDisp u x z t s‖ ≤ 2 * (n : ℝ) * max M 0 :=
    (norm_le_sum_abs _).trans <| (Finset.sum_le_sum fun i _ ↦ hcoord_le i).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hξ_mem : z - extendedMotion u x (t - s) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (|δ| + 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]; linarith [le_abs_self δ]
  have hη_mem : (δs / s) • memoryRelDisp u x z t s ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_η := by
    rw [Metric.mem_closedBall, dist_zero_right, div_eq_mul_inv, mul_smul, norm_smul,
      Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hrate_bound (abs_nonneg δs)
  exact (hBf ⟨(z - extendedMotion u x (t - s), (δs / s) • memoryRelDisp u x z t s),
    ⟨hξ_mem, hη_mem⟩, rfl⟩).trans (le_max_left Bf 0)

end ZeroMemoryHelpers

/-- Pointwise first-order zero-memory expansion: as $s \to 0^+$, $s^{-1} \eta_s(x, z, t)$ converges
to $v(z, t) - \partial_t \chi(x, t)$. -/
theorem tendsto_smul_inv_memoryRelDisp_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} (x z : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) (hdiff : ∀ p, ∀ τ > 0, DifferentiableAt ℝ (u p) τ)
    (hcont_deriv : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u q.1) q.2)
      (Function.invFun (fun x' ↦ extendedMotion u x' t) z, t))
    (hinv_cont : ContinuousAt (fun τ ↦ Function.invFun (fun x' ↦ extendedMotion u x' τ) z) t) :
    Tendsto (fun s ↦ s⁻¹ • memoryRelDisp u x z t s) (𝓝[>] 0)
      (𝓝 (eulerianVelOfMotion u z t - deriv (extendedMotion u x) t)) := by
  let p₀ := Function.invFun (fun x' ↦ extendedMotion u x' t) z
  have hp := hinv_cont.tendsto.comp (tendsto_const_sub_nhdsGT_zero t)
  have h1 := tendsto_slope_extendedMotion_inv (p := fun τ ↦
    Function.invFun (fun x' ↦ extendedMotion u x' τ) z) ht hdiff hp hcont_deriv
  have h2 := tendsto_slope_extendedMotion_fixed x ht (hdiff x t ht)
  rw [eulerianVelOfMotion_def, deriv_extendedMotion_of_pos u p₀ ht,
    deriv_extendedMotion_of_pos u x ht]
  refine (h1.sub h2).congr' ?_
  filter_upwards [Filter.univ_mem] with s _
  rw [memoryRelDisp_def]; exact (smul_sub _ _ _).symm

/-- Asymptotic Taylor remainder form: $\eta_s(x, z, t) - s\,(v(z, t) - \partial_t \chi(x, t)) =
o(s)$ as $s \to 0^+$. -/
theorem isLittleO_memoryRelDisp_sub {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} (x z : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) (hdiff : ∀ p, ∀ τ > 0, DifferentiableAt ℝ (u p) τ)
    (hcont_deriv : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u q.1) q.2)
      (Function.invFun (fun x' ↦ extendedMotion u x' t) z, t))
    (hinv_cont : ContinuousAt (fun τ ↦ Function.invFun (fun x' ↦ extendedMotion u x' τ) z) t) :
    (fun s ↦ memoryRelDisp u x z t s -
        s • (eulerianVelOfMotion u z t - deriv (extendedMotion u x) t)) =o[𝓝[>] 0] (fun s ↦ s) := by
  let w := eulerianVelOfMotion u z t - deriv (extendedMotion u x) t
  have hlim : Tendsto (fun s ↦ s⁻¹ • memoryRelDisp u x z t s - w) (𝓝[>] 0) (𝓝 0) := by
    simpa only [w, sub_self] using (tendsto_smul_inv_memoryRelDisp_zero x z ht hdiff
      hcont_deriv hinv_cont).sub (tendsto_const_nhds (x := w))
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hc), self_mem_nhdsWithin] with s hs hs_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hfac : memoryRelDisp u x z t s - s • w = s • (s⁻¹ • memoryRelDisp u x z t s - w) := by
    conv_rhs => rw [smul_sub s, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  change ‖memoryRelDisp u x z t s - s • w‖ ≤ c * ‖s‖; rw [hfac, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa [Metric.mem_ball, dist_zero_right] using hs.le)
    (norm_nonneg s)

section ZeroMemoryIntegralLimits

variable {n : ℕ} [NeZero n] {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}

/-- Zero-memory rate-rescaled integral limit: under $C^1$-in-time regularity and continuous spatial
inverse motion, the rate-rescaled fading-memory force integral converges to `fluidPeridynamicOp`. -/
theorem tendsto_rateRescaled_memoryForceOp_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (δ δs : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (hf : Continuous (Function.uncurry f)) (hΩ : MeasurableSet Ω₀) (ht : 0 < t)
    (hu_cont : ∀ τ > 0, Continuous (fun p ↦ u p τ))
    (hdiff : ∀ p, ∀ τ > 0, DifferentiableAt ℝ (u p) τ)
    (hcont_deriv : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u q.1) q.2))
    (hinv_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Function.invFun (fun x' ↦ extendedMotion u x' q.2) q.1) (Set.univ ×ˢ Set.Ioo 0 (t + 1))) :
    Tendsto (fun s ↦ ∫ z in Ω₀ ∩ memoryHorizon u δ x (t - s),
        f (z - extendedMotion u x (t - s)) ((δs / s) • memoryRelDisp u x z t s))
      (𝓝[>] 0) (𝓝 (fluidPeridynamicOp f Ω₀ δ u (eulerianVelOfMotion u) δs x t)) := by
  let c₀ := extendedMotion u x t
  let Kz : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall c₀ (|δ| + 1)
  let Φ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ Function.invFun (fun x' ↦ extendedMotion u x' q.2) q.1
  rcases exists_uniform_bound_rateRescaled hf δ δs x ht hdiff hcont_deriv hinv_cont with
    ⟨B, hB_nonneg, hB_est⟩
  have hc_lim : Tendsto (fun s ↦ extendedMotion u x (t - s)) (𝓝[>] 0) (𝓝 c₀) :=
    ((hasDerivAt_extendedMotion_of_pos x ht (hdiff x t ht)).continuousAt.tendsto).comp
      (tendsto_const_sub_nhdsGT_zero t)
  let F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s z ↦
    (Ω₀ ∩ Metric.ball (extendedMotion u x (t - s)) δ).indicator
      (fun w ↦ f (w - extendedMotion u x (t - s)) ((δs / s) • memoryRelDisp u x w t s)) z
  let f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := (Ω₀ ∩ Metric.ball c₀ δ).indicator
    (fun w ↦ f (w - c₀) (δs • (eulerianVelOfMotion u w t - deriv (extendedMotion u x) t)))
  have hF_meas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F s) volume := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with s hs
    have hts_pos : 0 < t - s := by linarith [hs.2]
    have hinv_z : Continuous (fun w ↦ Φ (w, t - s)) :=
      hinv_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨trivial, hts_pos, by linarith [hs.1]⟩
    have hext_cont : ∀ {τ : ℝ}, 0 < τ → Continuous (fun p ↦ extendedMotion u p τ) := fun {τ} hτ ↦ by
      rw [show (fun p ↦ extendedMotion u p τ) = fun p ↦ p + u p τ from
        funext fun p ↦ by rw [extendedMotion_def, extendedDisplacement_of_nonneg u p hτ.le]]
      exact continuous_id.add (hu_cont τ hτ)
    have hrel_cont : Continuous (fun w ↦ memoryRelDisp u x w t s) := by
      rw [show (fun w ↦ memoryRelDisp u x w t s) = fun w ↦
        (extendedMotion u (Φ (w, t - s)) t - extendedMotion u (Φ (w, t - s)) (t - s)) -
          (extendedMotion u x t - extendedMotion u x (t - s)) from
        funext fun w ↦ memoryRelDisp_def u x w t s]
      exact (((hext_cont ht).comp hinv_z).sub ((hext_cont hts_pos).comp hinv_z)).sub
        continuous_const
    have hg_cont : Continuous (fun w ↦
        f (w - extendedMotion u x (t - s)) ((δs / s) • memoryRelDisp u x w t s)) := by
      change Continuous (Function.uncurry f ∘ fun w ↦
        (w - extendedMotion u x (t - s), (δs / s) • memoryRelDisp u x w t s))
      exact hf.comp ((continuous_id.sub continuous_const).prodMk (hrel_cont.const_smul (δs / s)))
    exact hg_cont.aestronglyMeasurable.indicator (hΩ.inter Metric.isOpen_ball.measurableSet)
  have h_bound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂volume, ‖F s z‖ ≤ Kz.indicator (fun _ ↦ B) z := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht),
      hc_lim.eventually (Metric.ball_mem_nhds c₀ zero_lt_one)] with s hs hcs
    refine Eventually.of_forall fun z ↦ ?_; dsimp only [F]
    by_cases hz : z ∈ Ω₀ ∩ Metric.ball (extendedMotion u x (t - s)) δ
    · rcases hB_est s hs (Metric.mem_ball.mp hcs) z hz.2 with ⟨hz_Kz, hfnorm⟩
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz_Kz]; exact hfnorm
    · rw [Set.indicator_of_notMem hz, norm_zero]
      by_cases hz_Kz : z ∈ Kz
      · rw [Set.indicator_of_mem hz_Kz]; exact hB_nonneg
      · rw [Set.indicator_of_notMem hz_Kz]
  have h_lim : ∀ᵐ z ∂volume, Tendsto (fun s ↦ F s z) (𝓝[>] 0) (𝓝 (f₀ z)) := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume c₀ δ)] with z hz
    refine tendsto_indicator_ball_off_sphere hc_lim hz fun _ ↦ ?_
    have hinv_at : ContinuousAt (fun τ ↦ Φ (z, τ)) t :=
      (hinv_cont.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht, lt_add_one t⟩))
        |>.comp (continuous_const.prodMk continuous_id).continuousAt
    have hη_lim : Tendsto (fun s ↦ (δs / s) • memoryRelDisp u x z t s) (𝓝[>] 0)
        (𝓝 (δs • (eulerianVelOfMotion u z t - deriv (extendedMotion u x) t))) := by
      refine ((tendsto_smul_inv_memoryRelDisp_zero x z ht hdiff hcont_deriv.continuousAt
        hinv_at).const_smul δs).congr' ?_
      filter_upwards [Filter.univ_mem] with s _ using by rw [div_eq_mul_inv, mul_smul]
    exact hf.continuousAt.tendsto.comp ((tendsto_const_nhds.sub hc_lim).prodMk_nhds hη_lim)
  have hdct := tendsto_integral_filter_of_dominated_convergence (Kz.indicator fun _ ↦ B) hF_meas
    h_bound ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall) h_lim
  rw [integral_indicator (hΩ.inter Metric.isOpen_ball.measurableSet), ← memoryHorizon_def,
    ← fluidPeridynamicOp_def] at hdct
  exact hdct.congr' (Eventually.of_forall fun s ↦ by
    dsimp only [F]; rw [integral_indicator (hΩ.inter Metric.isOpen_ball.measurableSet),
      memoryHorizon_def])

/-- Zero-memory $s^{-1}$-rescaled `memoryForceOp` limit for any continuous linear bond operator
family $\mathbf{C}(\xi)$. -/
theorem tendsto_smul_inv_memoryForceOp_linear_zero
    {C : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (hC : Continuous C) (hΩ : MeasurableSet Ω₀) (ht : 0 < t)
    (hu_cont : ∀ τ > 0, Continuous (fun p ↦ u p τ))
    (hdiff : ∀ p, ∀ τ > 0, DifferentiableAt ℝ (u p) τ)
    (hcont_deriv : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (u q.1) q.2))
    (hinv_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Function.invFun (fun x' ↦ extendedMotion u x' q.2) q.1) (Set.univ ×ˢ Set.Ioo 0 (t + 1))) :
    Tendsto (fun s ↦ s⁻¹ • memoryForceOp (fun ξ η ↦ C ξ η) Ω₀ δ u x t s) (𝓝[>] 0)
      (𝓝 (fluidPeridynamicOp (fun ξ η ↦ C ξ η) Ω₀ δ u (eulerianVelOfMotion u) 1 x t)) := by
  have hf_cont : Continuous (Function.uncurry fun ξ η ↦ C ξ η) :=
    (hC.comp continuous_fst).clm_apply continuous_snd
  refine (tendsto_rateRescaled_memoryForceOp_zero δ 1 x hf_cont hΩ ht hu_cont hdiff
      hcont_deriv hinv_cont).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  rw [memoryForceOp_def, ← integral_smul]
  exact setIntegral_congr_fun (hΩ.inter Metric.isOpen_ball.measurableSet) fun z _ ↦ by
    rw [one_div, ContinuousLinearMap.map_smul]

end ZeroMemoryIntegralLimits

/-! ### 4. Planar 3D Couette Shear Flow Benchmark -/

/-- Planar 3D Couette shear displacement field $u_\gamma(x, t) = (\gamma t x_2, 0, 0)$. -/
noncomputable def couetteShearDisp (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (γ * t * x 1)
theorem couetteShearDisp_def (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    couetteShearDisp γ x t = EuclideanSpace.single 0 (γ * t * x 1) := by rfl

/-- Steady 3D Eulerian Couette shear velocity field $v_\gamma(z) = (\gamma z_2, 0, 0)$. -/
noncomputable def couetteShearVel (γ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (γ * z 1)
theorem couetteShearVel_def (γ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    couetteShearVel γ z = EuclideanSpace.single 0 (γ * z 1) := by rfl

section CouetteHelpers

private noncomputable def couetteShearCLM (c : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (c • EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
private lemma couetteShearCLM_apply (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    couetteShearCLM c y = EuclideanSpace.single 0 (c * y 1) := by ext i; simp [couetteShearCLM]
private lemma differentiableAt_couetteShearVel (γ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (couetteShearVel γ) z := by
  rw [show couetteShearVel γ = ⇑(couetteShearCLM γ) from
    funext fun y ↦ (couetteShearCLM_apply γ y).symm]; exact (couetteShearCLM γ).differentiableAt
private lemma fderiv_couetteShearVel (γ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (couetteShearVel γ) z = couetteShearCLM γ := by
  rw [show couetteShearVel γ = ⇑(couetteShearCLM γ) from
    funext fun y ↦ (couetteShearCLM_apply γ y).symm]; exact (couetteShearCLM γ).fderiv
private lemma differentiableAt_couetteShearDisp (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ couetteShearDisp γ y t) x := by
  rw [show (fun y ↦ couetteShearDisp γ y t) = ⇑(couetteShearCLM (γ * t)) from
    funext fun y ↦ (couetteShearCLM_apply (γ * t) y).symm]
  exact (couetteShearCLM (γ * t)).differentiableAt
private lemma fderiv_couetteShearDisp (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    fderiv ℝ (fun y ↦ couetteShearDisp γ y t) x = couetteShearCLM (γ * t) := by
  rw [show (fun y ↦ couetteShearDisp γ y t) = ⇑(couetteShearCLM (γ * t)) from
    funext fun y ↦ (couetteShearCLM_apply (γ * t) y).symm]; exact (couetteShearCLM (γ * t)).fderiv
private lemma hasDerivAt_couetteShearDisp (γ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    HasDerivAt (couetteShearDisp γ p) (couetteShearVel γ p) τ := by
  have hvec := ((hasDerivAt_id τ).mul_const (γ * p 1)).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  refine (hvec.congr_of_eventuallyEq ?_).congr_deriv (by ext i; simp [couetteShearVel_def])
  exact Eventually.of_forall fun r ↦ by
    ext i; by_cases hi : i = 0 <;> simp [couetteShearDisp_def, hi]; ring

end CouetteHelpers

/-- Explicit deformation gradient $\mathbf{F}(x, t) = \mathbf{I} + \gamma t\,e_1 \otimes e_2$ of
planar 3D Couette shear flow applied to $w$. -/
theorem deformationGrad_couetteShearDisp_apply (γ : ℝ) (x w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Continuum.deformationGrad (fun y ↦ motion (couetteShearDisp γ) y t) x w =
      w + EuclideanSpace.single 0 (γ * t * w 1) := by
  rw [deformationGrad_motion_eq_add_fderiv (differentiableAt_couetteShearDisp γ x t),
    fderiv_couetteShearDisp, add_apply, ContinuousLinearMap.id_apply, couetteShearCLM_apply]

/-- Planar 3D Couette shear flow is volume-preserving (`deformationJacobian = 1`) everywhere. -/
theorem deformationJacobian_couetteShearDisp (γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deformationJacobian (couetteShearDisp γ) x t = 1 := by
  rw [deformationJacobian_def,
    deformationGrad_motion_eq_add_fderiv (differentiableAt_couetteShearDisp γ x t),
    fderiv_couetteShearDisp,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, couetteShearCLM_apply]

/-- Planar 3D Couette velocity `couetteShearVel γ` is divergence-free everywhere. -/
theorem divergence_couetteShearVel (γ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.divergence (couetteShearVel γ) z = 0 := by
  rw [EuclideanSpace.divergence_eq_sum_inner_fderiv, fderiv_couetteShearVel, Fin.sum_univ_three]
  simp [couetteShearCLM_apply, EuclideanSpace.inner_single_left]

/-- For planar 3D Couette shear flow, both `convectiveFluxDiv` and `materialDeriv` vanish. -/
theorem convectiveFluxDiv_and_materialDeriv_couetteShearVel (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    convectiveFluxDiv (couetteShearVel γ) z = 0 ∧
      materialDeriv (fun w _ ↦ couetteShearVel γ w) z t = 0 := by
  have hfderiv_self : fderiv ℝ (couetteShearVel γ) z (couetteShearVel γ z) = 0 := by
    rw [fderiv_couetteShearVel, couetteShearCLM_apply, couetteShearVel_def]; ext i; simp
  exact ⟨by rw [convectiveFluxDiv_eq (differentiableAt_couetteShearVel γ z),
      divergence_couetteShearVel, zero_smul, zero_add, hfderiv_self],
    by rw [materialDeriv_def, deriv_const, zero_add, hfderiv_self]⟩

/-- On planar 3D Couette shear flow with uniform pressure $p_0$ and viscosity $\mu$,
`TauCeti.PDE.cauchyStress μ (couetteShearVel γ) (fun _ ↦ p₀)` instantiates
`conservative_momentum_iff_materialDeriv` for any body force $b_0$ and satisfies homogeneous
conservative Eulerian momentum balance at $(z, t)$. -/
theorem conservative_momentum_couetteShearVel (ρ p₀ μ γ : ℝ)
    (b₀ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let v := fun w (_ : ℝ) ↦ couetteShearVel γ w
    let T := fun w (_ : ℝ) ↦ TauCeti.PDE.cauchyStress μ (couetteShearVel γ) (fun _ ↦ p₀) w
    (ρ • deriv (fun τ ↦ v z τ) t =
        tensorDivergence (fun w ↦ T w t - ρ • rankOneSymm (v w t)) z + b₀ z t ↔
      ρ • materialDeriv v z t = tensorDivergence (fun w ↦ T w t) z + b₀ z t) ∧
    ρ • deriv (fun τ ↦ v z τ) t =
      tensorDivergence (fun w ↦ T w t - ρ • rankOneSymm (v w t)) z := by
  intro v T
  let C₀ := -(p₀ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) +
    μ • (couetteShearCLM γ + (couetteShearCLM γ).adjoint)
  have hTc : (fun w ↦ T w t) = fun _ ↦ C₀ := funext fun w ↦ by
    dsimp only [T, C₀]; rw [TauCeti.PDE.cauchyStress_def, fderiv_couetteShearVel]
  have hT : DifferentiableAt ℝ (fun w ↦ T w t) z := by rw [hTc]; exact differentiableAt_const C₀
  have hv := differentiableAt_couetteShearVel γ z
  have hdiv := divergence_couetteShearVel γ z
  refine ⟨conservative_momentum_iff_materialDeriv ρ v T b₀ z t hT hv hdiv, ?_⟩
  simpa only [Pi.zero_apply, add_zero] using
    (conservative_momentum_iff_materialDeriv ρ v T 0 z t hT hv hdiv).mpr (by
      rw [(convectiveFluxDiv_and_materialDeriv_couetteShearVel γ z t).2, smul_zero, hTc,
        tensorDivergence_const, Pi.zero_apply, Pi.zero_apply, add_zero])

/-- For $\gamma \neq 0$, `stretchingTensor (couetteShearVel γ) z` is nonzero at every point $z$. -/
theorem stretchingTensor_couetteShearVel_ne_zero {γ : ℝ} (hγ : γ ≠ 0)
    (z : EuclideanSpace ℝ (Fin 3)) : stretchingTensor (couetteShearVel γ) z ≠ 0 := by
  intro h0
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hinner := inner_stretchingTensor_self (couetteShearVel γ) z e
  rw [h0, LinearMap.zero_apply, inner_zero_left, fderiv_couetteShearVel,
    couetteShearCLM_apply] at hinner
  have heval : ⟪EuclideanSpace.single (0 : Fin 3) (γ * e 1), e⟫_ℝ = γ := by
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]; simp [e]
  exact hγ (hinner.trans heval).symm

/-- Global bijectivity and inverse formula for `extendedMotion (couetteShearDisp γ) · τ` ($\tau \ge
0$). -/
theorem bijective_and_invFun_extendedMotion_couetteShearDisp (γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Function.Bijective (fun x ↦ extendedMotion (couetteShearDisp γ) x τ) ∧
      ∀ z : EuclideanSpace ℝ (Fin 3),
        Function.invFun (fun x ↦ extendedMotion (couetteShearDisp γ) x τ) z =
          z - EuclideanSpace.single 0 (γ * τ * z 1) := by
  let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ z - EuclideanSpace.single 0 (γ * τ * z 1)
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ extendedMotion (couetteShearDisp γ) x τ
  have hleft : Function.LeftInverse ψ φ := fun x ↦ by
    ext i; dsimp only [ψ, φ]
    rw [extendedMotion_def, extendedDisplacement_of_nonneg _ _ hτ, couetteShearDisp_def]
    fin_cases i <;> simp
  have hright : Function.RightInverse ψ φ := fun z ↦ by
    ext i; dsimp only [ψ, φ]
    rw [extendedMotion_def, extendedDisplacement_of_nonneg _ _ hτ, couetteShearDisp_def]
    fin_cases i <;> simp
  have hbij : Function.Bijective φ := ⟨hleft.injective, hright.surjective⟩
  exact ⟨hbij, fun z ↦ hbij.1 ((Function.invFun_eq (f := φ) ⟨ψ z, hright z⟩).trans (hright z).symm)⟩

/-- For $t > 0$, `eulerianVelOfMotion (couetteShearDisp γ) z t` equals `couetteShearVel γ z`. -/
theorem eulerianVelOfMotion_couetteShearDisp (γ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : 0 < t) : eulerianVelOfMotion (couetteShearDisp γ) z t = couetteShearVel γ z := by
  rw [eulerianVelOfMotion_def, (bijective_and_invFun_extendedMotion_couetteShearDisp γ ht.le).2 z,
    deriv_extendedMotion_of_pos _ _ ht, (hasDerivAt_couetteShearDisp γ _ t).deriv,
    couetteShearVel_def, couetteShearVel_def]
  congr 1; simp

/-- Joint three-dimensional continuum and fading-memory benchmark on planar Couette shear flow
($\gamma \neq 0$, $t > 0$): non-triviality of `stretchingTensor`, volume preservation
(`deformationJacobian = 1`, `referentialDensity ρ_R J = ρ_R`), incompressibility
(`EuclideanSpace.divergence = 0`, trace-free `stretchingTensor`), explicit inverse motion and
Eulerian velocity match, and simultaneous $s \to \infty$ solid and $s \to 0^+$ fluid limits for
`quarticBondKernel (fun _ ↦ 1)` and `rankOneSymm`. -/
theorem couetteShear_intendedDomain_witness {γ : ℝ} (ρ_R δ δs : ℝ)
    (x z : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (hγ : γ ≠ 0) (ht : 0 < t) :
    stretchingTensor (couetteShearVel γ) z ≠ 0 ∧
      (∀ p τ, deformationJacobian (couetteShearDisp γ) p τ = 1 ∧
        referentialDensity ρ_R (deformationJacobian (couetteShearDisp γ) p τ) = ρ_R) ∧
      (∀ w, EuclideanSpace.divergence (couetteShearVel γ) w = 0 ∧
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (stretchingTensor (couetteShearVel γ) w) = 0) ∧
      (Function.Bijective (fun p ↦ extendedMotion (couetteShearDisp γ) p t) ∧
        Function.invFun (fun p ↦ extendedMotion (couetteShearDisp γ) p t) z =
          z - EuclideanSpace.single 0 (γ * t * z 1) ∧
        eulerianVelOfMotion (couetteShearDisp γ) z t = couetteShearVel γ z) ∧
      Tendsto (fun s ↦ memoryForceOp (quarticBondKernel (fun _ ↦ 1)) Set.univ δ
        (couetteShearDisp γ) x t s) atTop
        (𝓝 (peridynamicForceOp (quarticBondKernel (fun _ ↦ 1)) Set.univ δ
          (fun y ↦ couetteShearDisp γ y t) x)) ∧
      Tendsto (fun s ↦ ∫ w in Set.univ ∩ memoryHorizon (couetteShearDisp γ) δ x (t - s),
        quarticBondKernel (fun _ ↦ 1) (w - extendedMotion (couetteShearDisp γ) x (t - s))
          ((δs / s) • memoryRelDisp (couetteShearDisp γ) x w t s)) (𝓝[>] 0)
        (𝓝 (fluidPeridynamicOp (quarticBondKernel (fun _ ↦ 1)) Set.univ δ
          (couetteShearDisp γ) (fun w _ ↦ couetteShearVel γ w) δs x t)) ∧
      Tendsto (fun s ↦ s⁻¹ • memoryForceOp (fun ξ η ↦ rankOneSymm ξ η) Set.univ δ
        (couetteShearDisp γ) x t s) (𝓝[>] 0)
        (𝓝 (fluidPeridynamicOp (fun ξ η ↦ rankOneSymm ξ η) Set.univ δ
          (couetteShearDisp γ) (fun w _ ↦ couetteShearVel γ w) 1 x t)) := by
  have hu_cont : ∀ τ > 0, Continuous (fun p ↦ couetteShearDisp γ p τ) := fun τ _ ↦ by
    rw [show (fun p ↦ couetteShearDisp γ p τ) = ⇑(couetteShearCLM (γ * τ)) from
      funext fun p ↦ (couetteShearCLM_apply (γ * τ) p).symm]
    exact (couetteShearCLM (γ * τ)).continuous
  have hdiff : ∀ p, ∀ τ > 0, DifferentiableAt ℝ (couetteShearDisp γ p) τ :=
    fun p τ _ ↦ (hasDerivAt_couetteShearDisp γ p τ).differentiableAt
  have hcont_deriv : Continuous
      (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (couetteShearDisp γ q.1) q.2) := by
    rw [show (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (couetteShearDisp γ q.1) q.2) =
      fun q ↦ couetteShearCLM γ q.1 from funext fun q ↦ by
        rw [(hasDerivAt_couetteShearDisp γ q.1 q.2).deriv, couetteShearVel_def,
          couetteShearCLM_apply]]
    exact (couetteShearCLM γ).continuous.comp continuous_fst
  have hinv_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      Function.invFun (fun x' ↦ extendedMotion (couetteShearDisp γ) x' q.2) q.1)
      (Set.univ ×ˢ Set.Ioo 0 (t + 1)) := by
    refine (continuous_fst.sub (continuous_snd.smul
      ((couetteShearCLM γ).continuous.comp continuous_fst))).continuousOn.congr fun q hq ↦ ?_
    change Function.invFun (fun x' ↦ extendedMotion (couetteShearDisp γ) x' q.2) q.1 =
      q.1 - q.2 • couetteShearCLM γ q.1
    rw [(bijective_and_invFun_extendedMotion_couetteShearDisp γ hq.2.1.le).2 q.1,
      couetteShearCLM_apply]
    ext i; by_cases hi : i = 0 <;> simp [hi]; ring
  have hquartic_cont : Continuous
      (Function.uncurry (quarticBondKernel (fun _ ↦ (1 : ℝ)) (n := 3))) := by
    rw [show Function.uncurry (quarticBondKernel (fun _ ↦ (1 : ℝ)) (n := 3)) =
      fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (1 * (‖q.1 + q.2‖ ^ 2 - ‖q.1‖ ^ 2)) • (q.1 + q.2) from
      funext fun q ↦ quarticBondKernel_def (fun _ ↦ 1) q.1 q.2]
    exact (continuous_const.mul (((continuous_fst.add continuous_snd).norm.pow 2).sub
      (continuous_fst.norm.pow 2))).smul (continuous_fst.add continuous_snd)
  have hrankOne_cont : Continuous (rankOneSymm (n := 3)) := by
    rw [show rankOneSymm (n := 3) = fun ξ ↦ ContinuousLinearMap.smulRightL ℝ _ _
      (InnerProductSpace.toDual ℝ _ ξ) ξ from funext fun ξ ↦ rankOneSymm_def ξ]
    exact ((ContinuousLinearMap.smulRightL ℝ _ _).continuous.comp
      (InnerProductSpace.toDual ℝ _).continuous).clm_apply continuous_id
  have hvel_eq (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (s₀ : ℝ) : fluidPeridynamicOp f Set.univ δ (couetteShearDisp γ)
        (eulerianVelOfMotion (couetteShearDisp γ)) s₀ x t =
      fluidPeridynamicOp f Set.univ δ (couetteShearDisp γ)
        (fun w _ ↦ couetteShearVel γ w) s₀ x t := by
    rw [fluidPeridynamicOp_def, fluidPeridynamicOp_def]
    exact setIntegral_congr_fun (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
      fun w _ ↦ by rw [eulerianVelOfMotion_couetteShearDisp γ w ht]
  have hbij := bijective_and_invFun_extendedMotion_couetteShearDisp γ ht.le
  refine ⟨stretchingTensor_couetteShearVel_ne_zero hγ z, fun p τ ↦
    ⟨deformationJacobian_couetteShearDisp γ p τ,
      referentialDensity_of_deformationJacobian_eq_one ρ_R
        (deformationJacobian_couetteShearDisp γ p τ)⟩,
    fun w ↦ ⟨divergence_couetteShearVel γ w,
      (trace_stretchingTensor_eq_zero_iff (couetteShearVel γ) w).mpr
        (divergence_couetteShearVel γ w)⟩,
    ⟨hbij.1, hbij.2 z, eulerianVelOfMotion_couetteShearDisp γ z ht⟩,
    tendsto_memoryForceOp_atTop _ Set.univ δ (couetteShearDisp γ) x ht.le, ?_, ?_⟩
  · rw [← hvel_eq]; exact tendsto_rateRescaled_memoryForceOp_zero δ δs x hquartic_cont
      MeasurableSet.univ ht hu_cont hdiff hcont_deriv hinv_cont
  · rw [← hvel_eq]; exact tendsto_smul_inv_memoryForceOp_linear_zero δ x hrankOne_cont
      MeasurableSet.univ ht hu_cont hdiff hcont_deriv hinv_cont

end Papers.arxiv_2207_06194

end
