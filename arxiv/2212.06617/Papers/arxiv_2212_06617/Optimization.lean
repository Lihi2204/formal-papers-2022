module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Kaszás, Tiemo Pedergnana, George
   Haller, "The Objective Deformation Component of a Velocity Field", arXiv:2212.06617 (v1),
   https://arxiv.org/abs/2212.06617, DOI: https://doi.org/10.1016/j.euromechflu.2022.12.007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2212_06617.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# $L^2$-Optimal Rigid-Body Decomposition, Hessian, and Idempotence

This module formalizes the variational derivation and algebraic properties of the closest
rigid-body velocity field $\mathbf{v}_{RB}$ and the deformation velocity $\mathbf{v}_d =
\mathbf{v} - \mathbf{v}_{RB}$ with respect to the mass-normalized $L^2$ norm.

## Main declarations

- `dotProductLin`: Continuous linear functional $\mathbf{h} \mapsto \mathbf{u} \cdot \mathbf{h}$
  on $\mathbb{R}^3$.
- `massL2Sq_sub_rigidBodyVel`, `massL2Sq_sub_rigidBodyVel_ge`,
  `massL2Sq_sub_rigidBodyVel_eq_iff`: Orthogonal translational--rotational decomposition of the
  $L^2$ objective and optimality of choosing the center of mass $\bar{\mathbf{x}}$ with velocity
  $\bar{\mathbf{v}}$.
- `L1Tilde`, `L1Tilde_eq_quadratic`, `gradL1Tilde`, `hasFDerivAt_L1Tilde`,
  `gradL1Tilde_eq_zero_iff`, `hasFDerivAt_gradL1Tilde`, `L1Tilde_sub_optimalAngularVel`: Reduced
  rotational functional $\widetilde{L}_1(\boldsymbol{\omega})$, its Fréchet gradient, its
  Hessian $\frac{2}{M}\boldsymbol{\Theta}$, and its exact quadratic expansion around
  $\boldsymbol{\omega} = \boldsymbol{\Theta}^{-1}\mathbf{L}$.
- `massL2Sq_deformationVel_le`, `massL2Sq_deformationVel_eq_iff`,
  `massL2Sq_deformationVel_eq_iff_params`, `integral_massL2Sq_deformationVel_le`,
  `massAvg_optimalRigidBodyVel_dot_deformationVel`, `massL2Sq_eq_add_deformationVel`: Global
  existence and uniqueness of the $L^2$-optimal rigid-body motion at each instant and averaged
  over $[t_0, t_1]$, together with Pythagorean kinetic energy orthogonality.
- `angularMomentum_rigidBodyVel`, `optimalAngularVel_rigidBodyVel`,
  `optimalRigidBodyVel_rigidBodyVel`, `deformationVel_rigidBodyVel`, `meanVel_deformationVel`,
  `angularMomentum_deformationVel`, `deformationVel_deformationVel`: Linearity in $\mathbf{v}$,
  exact recovery on rigid-body flows, vanishing mean and angular momentum of $\mathbf{v}_d$, and
  idempotence ($\boldsymbol{\omega}^{(2)} = \mathbf{0}$).
- `hasDerivAt_centerOfMass_of_flow`: Conservation of total mass and differentiation of the
  center of mass along a Lagrangian flow map $\dot{\boldsymbol{\varphi}} =
  \mathbf{v}(\boldsymbol{\varphi}, t)$, proving $\dot{\bar{\mathbf{x}}} = \bar{\mathbf{v}}$
  (`lines 417–424`).
- `massMeasure_one`, `massMeasure_const_density`, `massAvg_smul_measure`,
  `centerOfMass_smul_measure`, `meanVel_smul_measure`, `massL2Sq_smul_measure`,
  `inertiaTensor_smul_measure`, `angularMomentum_smul_measure`,
  `optimalAngularVel_smul_measure`, `optimalRigidBodyVel_smul_measure`,
  `deformationVel_smul_measure`: Invariance of the $L^2$ objective and optimal rigid-body
  decomposition under positive constant-density rescaling of the mass measure (equivalence of
  mass-based and volume-based minimization for incompressible flows).
- `exists_nondegenerate_rigidBody_decomposition`: Unconditional non-degenerate 3D witness on
  $[-1, 1]^3$ simultaneously satisfying every integrability, positive-definiteness, and
  non-vanishing hypothesis of the rigid-body decomposition.

## Source correspondence

- Sections 2, 3.1, and 3.2.1 (`eq:functional general def`–`eq:optimal solution-1`) and Appendices
  A, B, and F (`subsec:Appendix-A`, `subsec:Appendix-B`, `subsec:Appendix-F`) in
  `main.tex` (`arXiv:2212.06617v1`).

## Formalization Notes

- None in the derivations formalized here.
-/

public section

namespace Papers.arxiv_2212_06617

open MeasureTheory Filter Asymptotics
open scoped Matrix Topology

/-- Continuous linear functional $\mathbf{h} \mapsto \mathbf{u} \cdot \mathbf{h}$ on
$\mathbb{R}^3$. -/
@[expose] noncomputable def dotProductLin (u : Vec3) : Vec3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ u ⬝ᵥ h
      map_add' := fun h₁ h₂ ↦ dotProduct_add u h₁ h₂
      map_smul' := fun c h ↦ by simp [dotProduct_smul] }

/-- Unfolding lemma for `dotProductLin`. -/
lemma dotProductLin_def (u : Vec3) :
    dotProductLin u =
      LinearMap.toContinuousLinearMap
        { toFun := fun h ↦ u ⬝ᵥ h
          map_add' := fun h₁ h₂ ↦ dotProduct_add u h₁ h₂
          map_smul' := fun c h ↦ by simp [dotProduct_smul] } := rfl

@[simp]
lemma dotProductLin_apply (u h : Vec3) : dotProductLin u h = u ⬝ᵥ h := rfl

/-! ### Private algebraic and integrability helpers -/

private lemma dotProduct_cross_left (a b c : Vec3) :
    a ⬝ᵥ (b ⨯₃ c) = b ⬝ᵥ (c ⨯₃ a) := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

private lemma dotProduct_cross_right (a b c : Vec3) :
    (a ⨯₃ b) ⬝ᵥ c = a ⬝ᵥ (b ⨯₃ c) := by
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

private lemma isFiniteMeasure_of_pos {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) :
    IsFiniteMeasure μ := ⟨by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  simp [Measure.real, htop] at hM⟩

private lemma integrable_mul_of_sq {μ : Measure Vec3} {f g : Vec3 → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine (hf2.add hg2).mono' (hf.mul hg) (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

private lemma integrable_apply_sq {μ : Measure Vec3} {f : Vec3 → Vec3}
    (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ⬝ᵥ f x) μ) (i : Fin 3) :
    Integrable (fun x ↦ f x i ^ 2) μ := by
  have hfi := (continuous_apply i).comp_aestronglyMeasurable hf.1
  refine hf2.mono' (hfi.mul hfi |>.congr (Eventually.of_forall fun x ↦ (sq _).symm))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [dotProduct, Fin.sum_univ_three]
  fin_cases i
  · change f x 0 ^ 2 ≤ _; nlinarith [sq_nonneg (f x 1), sq_nonneg (f x 2)]
  · change f x 1 ^ 2 ≤ _; nlinarith [sq_nonneg (f x 0), sq_nonneg (f x 2)]
  · change f x 2 ^ 2 ≤ _; nlinarith [sq_nonneg (f x 0), sq_nonneg (f x 1)]

private lemma integrable_sub_const_sq {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    {f : Vec3 → Vec3} (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ⬝ᵥ f x) μ)
    (c : Vec3) (i : Fin 3) :
    Integrable (fun x ↦ (f x - c) i ^ 2) μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  have hfi := (continuous_apply i).comp_aestronglyMeasurable (hf.sub (integrable_const c)).1
  refine (((integrable_apply_sq hf hf2 i).const_mul 2).add (integrable_const (2 * c i ^ 2))).mono'
    (hfi.mul hfi |>.congr (Eventually.of_forall fun x ↦ (sq _).symm))
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.sub_apply]
  nlinarith [sq_nonneg (f x i + c i)]

private lemma integrable_dot_const {μ : Measure Vec3} (c : Vec3) {f : Vec3 → Vec3}
    (hf : Integrable f μ) :
    Integrable (fun x ↦ c ⬝ᵥ f x) μ := by
  have hfi := integrable_pi_iff.mp hf
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((hfi 0).const_mul _).add ((hfi 1).const_mul _)).add ((hfi 2).const_mul _)

private lemma integrable_cross_left {μ : Measure Vec3} (ω : Vec3) {f : Vec3 → Vec3}
    (hf : Integrable f μ) :
    Integrable (fun x ↦ ω ⨯₃ f x) μ := by
  have hfi := integrable_pi_iff.mp hf
  rw [integrable_pi_iff]
  intro i
  fin_cases i <;> simp only [cross_apply]
  · exact ((hfi 2).const_mul _).sub ((hfi 1).const_mul _)
  · exact ((hfi 0).const_mul _).sub ((hfi 2).const_mul _)
  · exact ((hfi 1).const_mul _).sub ((hfi 0).const_mul _)

private lemma integrable_cross_sub {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ) :
    Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  have hx_i : ∀ i : Fin 3, AEStronglyMeasurable (fun x ↦ (x - centerOfMass μ) i) μ := fun i ↦
    (continuous_apply i).comp_aestronglyMeasurable (hx.sub (integrable_const _)).1
  have hv_i : ∀ i : Fin 3, AEStronglyMeasurable (fun x ↦ (v x - meanVel μ v) i) μ := fun i ↦
    (continuous_apply i).comp_aestronglyMeasurable (hv.sub (integrable_const _)).1
  have hx_sq := integrable_sub_const_sq hM hx hx2 (centerOfMass μ)
  have hv_sq := integrable_sub_const_sq hM hv hv2 (meanVel μ v)
  rw [integrable_pi_iff]
  intro i
  fin_cases i <;> simp only [cross_apply]
  · exact (integrable_mul_of_sq (hx_i 1) (hv_i 2) (hx_sq 1) (hv_sq 2)).sub
      (integrable_mul_of_sq (hx_i 2) (hv_i 1) (hx_sq 2) (hv_sq 1))
  · exact (integrable_mul_of_sq (hx_i 2) (hv_i 0) (hx_sq 2) (hv_sq 0)).sub
      (integrable_mul_of_sq (hx_i 0) (hv_i 2) (hx_sq 0) (hv_sq 2))
  · exact (integrable_mul_of_sq (hx_i 0) (hv_i 1) (hx_sq 0) (hv_sq 1)).sub
      (integrable_mul_of_sq (hx_i 1) (hv_i 0) (hx_sq 1) (hv_sq 0))

private lemma integrable_dot_sub_fluct {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ) :
    Integrable (fun x ↦ (v x - meanVel μ v) ⬝ᵥ (v x - meanVel μ v)) μ := by
  have hv_sq := integrable_sub_const_sq hM hv hv2 (meanVel μ v)
  simp only [dotProduct, Fin.sum_univ_three, ← sq]
  exact ((hv_sq 0).add (hv_sq 1)).add (hv_sq 2)

private lemma integrable_dot_cross_fluct {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    (ω : Vec3) :
    Integrable
      (fun x ↦ (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ))) μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  have hx_sq := integrable_sub_const_sq hM hx hx2 (centerOfMass μ)
  have hx_i : ∀ i : Fin 3, AEStronglyMeasurable (fun x ↦ (x - centerOfMass μ) i) μ := fun i ↦
    (continuous_apply i).comp_aestronglyMeasurable
      (hx.sub (integrable_const (centerOfMass μ))).1
  have hprod : ∀ i j : Fin 3,
      Integrable (fun x ↦ (x - centerOfMass μ) i * (x - centerOfMass μ) j) μ := fun i j ↦
    integrable_mul_of_sq (hx_i i) (hx_i j) (hx_sq i) (hx_sq j)
  have hexp : ∀ x : Vec3,
      (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ)) =
        (ω 1 ^ 2 + ω 2 ^ 2) * (x - centerOfMass μ) 0 ^ 2 +
        (ω 0 ^ 2 + ω 2 ^ 2) * (x - centerOfMass μ) 1 ^ 2 +
        (ω 0 ^ 2 + ω 1 ^ 2) * (x - centerOfMass μ) 2 ^ 2 -
        2 * ω 0 * ω 1 * ((x - centerOfMass μ) 0 * (x - centerOfMass μ) 1) -
        2 * ω 0 * ω 2 * ((x - centerOfMass μ) 0 * (x - centerOfMass μ) 2) -
        2 * ω 1 * ω 2 * ((x - centerOfMass μ) 1 * (x - centerOfMass μ) 2) := by
    intro x
    simp [dotProduct, Fin.sum_univ_three, cross_apply]
    ring
  simp_rw [hexp]
  exact ((((((hx_sq 0).const_mul _).add ((hx_sq 1).const_mul _)).add
    ((hx_sq 2).const_mul _)).sub ((hprod 0 1).const_mul _)).sub
    ((hprod 0 2).const_mul _)).sub ((hprod 1 2).const_mul _)

private lemma integrable_dot_fluct_cross {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (ω : Vec3) :
    Integrable (fun x ↦ (v x - meanVel μ v) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ))) μ := by
  simp_rw [dotProduct_cross_left _ ω]
  exact integrable_dot_const ω (integrable_cross_sub hM hx hx2 hv hv2)

private lemma integrable_dot_rot_fluct {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (ω : Vec3) :
    Integrable
      (fun x ↦ ((v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ
        ((v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ))) μ := by
  have hexp : ∀ x : Vec3,
      ((v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ
        ((v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ)) =
      (v x - meanVel μ v) ⬝ᵥ (v x - meanVel μ v) -
        2 * ((v x - meanVel μ v) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ))) +
        (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ)) := by
    intro x
    simp [dotProduct, Fin.sum_univ_three]
    ring
  simp_rw [hexp]
  exact ((integrable_dot_sub_fluct hM hv hv2).sub
    ((integrable_dot_fluct_cross hM hx hx2 hv hv2 ω).const_mul 2)).add
    (integrable_dot_cross_fluct hM hx hx2 ω)

private lemma integrable_dot_optimalRigidBodyVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    (v : Vec3 → Vec3) :
    Integrable (fun x ↦ optimalRigidBodyVel μ v x ⬝ᵥ optimalRigidBodyVel μ v x) μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  have hexp : ∀ x : Vec3,
      optimalRigidBodyVel μ v x ⬝ᵥ optimalRigidBodyVel μ v x =
        meanVel μ v ⬝ᵥ meanVel μ v +
          2 * (meanVel μ v ⬝ᵥ (optimalAngularVel μ v ⨯₃ (x - centerOfMass μ))) +
          (optimalAngularVel μ v ⨯₃ (x - centerOfMass μ)) ⬝ᵥ
            (optimalAngularVel μ v ⨯₃ (x - centerOfMass μ)) := by
    intro x
    simp [optimalRigidBodyVel_apply, dotProduct, Fin.sum_univ_three]
    ring
  simp_rw [hexp]
  have hc := integrable_cross_left (optimalAngularVel μ v)
    (hx.sub (integrable_const (centerOfMass μ)))
  exact ((integrable_const _).add ((integrable_dot_const (meanVel μ v) hc).const_mul 2)).add
    (integrable_dot_cross_fluct hM hx hx2 (optimalAngularVel μ v))

private lemma integrable_inertiaIntegrand {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    (i j : Fin 3) :
    Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  have hx_sq := integrable_sub_const_sq hM hx hx2 (centerOfMass μ)
  have hx_i : ∀ k : Fin 3, AEStronglyMeasurable (fun x ↦ (x - centerOfMass μ) k) μ := fun k ↦
    (continuous_apply k).comp_aestronglyMeasurable
      (hx.sub (integrable_const (centerOfMass μ))).1
  simp only [inertiaIntegrand_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three, ← sq]
  exact (((hx_sq 0).add (hx_sq 1)).add (hx_sq 2) |>.mul_const _).sub
    (integrable_mul_of_sq (hx_i i) (hx_i j) (hx_sq i) (hx_sq j))

private lemma massAvg_apply {μ : Measure Vec3} {f : Vec3 → Vec3} (hf : Integrable f μ)
    (i : Fin 3) :
    massAvg μ f i = massAvg μ (fun x ↦ f x i) := by
  rw [massAvg_def, Pi.smul_apply, smul_eq_mul, eval_integral (integrable_pi_iff.mp hf),
    massAvg_def, smul_eq_mul]

private lemma massAvg_dot_left {μ : Measure Vec3} (c : Vec3) {f : Vec3 → Vec3}
    (hf : Integrable f μ) :
    massAvg μ (fun x ↦ c ⬝ᵥ f x) = c ⬝ᵥ massAvg μ f := by
  have hfi := integrable_pi_iff.mp hf
  simp only [dotProduct, Fin.sum_univ_three, massAvg_apply hf]
  rw [massAvg_add (f := fun x ↦ c 0 * f x 0 + c 1 * f x 1) (g := fun x ↦ c 2 * f x 2)
      (((hfi 0).const_mul _).add ((hfi 1).const_mul _)) ((hfi 2).const_mul _),
    massAvg_add (f := fun x ↦ c 0 * f x 0) (g := fun x ↦ c 1 * f x 1)
      ((hfi 0).const_mul _) ((hfi 1).const_mul _)]
  simp only [← smul_eq_mul, massAvg_smul (E := ℝ)]

private lemma massAvg_cross_left {μ : Measure Vec3} (ω : Vec3) {f : Vec3 → Vec3}
    (hf : Integrable f μ) :
    massAvg μ (fun x ↦ ω ⨯₃ f x) = ω ⨯₃ massAvg μ f := by
  have hfi := integrable_pi_iff.mp hf
  ext i
  rw [massAvg_apply (integrable_cross_left ω hf) i]
  fin_cases i
  · change massAvg μ (fun x ↦ ω 1 * f x 2 - ω 2 * f x 1) =
      ω 1 * massAvg μ f 2 - ω 2 * massAvg μ f 1
    rw [massAvg_apply hf 2, massAvg_apply hf 1,
      massAvg_sub (f := fun x ↦ ω 1 * f x 2) (g := fun x ↦ ω 2 * f x 1)
        ((hfi 2).const_mul _) ((hfi 1).const_mul _)]
    simp only [← smul_eq_mul, massAvg_smul (E := ℝ)]
  · change massAvg μ (fun x ↦ ω 2 * f x 0 - ω 0 * f x 2) =
      ω 2 * massAvg μ f 0 - ω 0 * massAvg μ f 2
    rw [massAvg_apply hf 0, massAvg_apply hf 2,
      massAvg_sub (f := fun x ↦ ω 2 * f x 0) (g := fun x ↦ ω 0 * f x 2)
        ((hfi 0).const_mul _) ((hfi 2).const_mul _)]
    simp only [← smul_eq_mul, massAvg_smul (E := ℝ)]
  · change massAvg μ (fun x ↦ ω 0 * f x 1 - ω 1 * f x 0) =
      ω 0 * massAvg μ f 1 - ω 1 * massAvg μ f 0
    rw [massAvg_apply hf 1, massAvg_apply hf 0,
      massAvg_sub (f := fun x ↦ ω 0 * f x 1) (g := fun x ↦ ω 1 * f x 0)
        ((hfi 1).const_mul _) ((hfi 0).const_mul _)]
    simp only [← smul_eq_mul, massAvg_smul (E := ℝ)]

private lemma massAvg_rigidBodyVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (xA uA ω : Vec3) :
    massAvg μ (rigidBodyVel xA uA ω) = rigidBodyVel xA uA ω (centerOfMass μ) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  have hsplit : rigidBodyVel xA uA ω =
      fun x ↦ rigidBodyVel xA uA ω (centerOfMass μ) + ω ⨯₃ (x - centerOfMass μ) := by
    ext x i
    have hsub : x - xA = (centerOfMass μ - xA) + (x - centerOfMass μ) := by abel
    simp only [rigidBodyVel_def, Pi.add_apply]
    rw [hsub, map_add, Pi.add_apply, add_assoc]
  rw [hsplit,
    massAvg_add
      (f := fun _ ↦ rigidBodyVel xA uA ω (centerOfMass μ))
      (g := fun x ↦ ω ⨯₃ (x - centerOfMass μ))
      (integrable_const _) (integrable_cross_left ω (hx.sub (integrable_const _))),
    massAvg_const hM,
    massAvg_cross_left ω (f := fun x ↦ x - centerOfMass μ) (hx.sub (integrable_const _)),
    massAvg_sub_centerOfMass hM hx, map_zero, add_zero]
  simp

private lemma rigidBodyVel_eq_params_iff (xA uA ω xB uB ω' : Vec3) :
    rigidBodyVel xA uA ω = rigidBodyVel xB uB ω' ↔
      ω = ω' ∧ rigidBodyVel xA uA ω xB = uB := by
  constructor
  · intro hrb
    have hc : rigidBodyVel xA uA ω xB = uB := by
      simpa [rigidBodyVel_self] using congr_fun hrb xB
    have hω : ω = ω' := by
      have h1 := congr_fun hrb (xB + Pi.single 0 1)
      have h2 := congr_fun hrb (xB + Pi.single 1 1)
      simp only [rigidBodyVel_def, add_sub_cancel_left] at h1 h2
      have hk1 : ω ⨯₃ Pi.single 0 1 = ω' ⨯₃ Pi.single 0 1 := by
        have hsub : xB + Pi.single 0 1 - xA = (xB - xA) + Pi.single 0 1 := by abel
        rw [hsub, map_add, ← add_assoc, show uA + ω ⨯₃ (xB - xA) = uB from hc] at h1
        exact add_left_cancel h1
      have hk2 : ω ⨯₃ Pi.single 1 1 = ω' ⨯₃ Pi.single 1 1 := by
        have hsub : xB + Pi.single 1 1 - xA = (xB - xA) + Pi.single 1 1 := by abel
        rw [hsub, map_add, ← add_assoc, show uA + ω ⨯₃ (xB - xA) = uB from hc] at h2
        exact add_left_cancel h2
      have c1 := congr_fun hk1 1
      have c2 := congr_fun hk1 2
      have c0 := congr_fun hk2 2
      simp [cross_apply] at c0 c1 c2
      ext i
      fin_cases i <;> simp <;> linarith
    exact ⟨hω, hc⟩
  · rintro ⟨rfl, hc⟩
    rw [rigidBodyVel_eq_iff]
    simpa [rigidBodyVel_def] using hc.symm

/-! ### 1. Translational and rotational orthogonal $L^2$ decomposition -/

/-- Orthogonal translational--rotational decomposition of the $L^2$ distance to any rigid-body
velocity field (`eq:functional general def`, `eq:functionalSpecific`). -/
theorem massL2Sq_sub_rigidBodyVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (xA uA ω : Vec3) :
    massL2Sq μ (fun x ↦ v x - rigidBodyVel xA uA ω x) =
      (meanVel μ v - rigidBodyVel xA uA ω (centerOfMass μ)) ⬝ᵥ
        (meanVel μ v - rigidBodyVel xA uA ω (centerOfMass μ)) +
      massL2Sq μ (fun x ↦ (v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ)) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  set c : Vec3 := meanVel μ v - rigidBodyVel xA uA ω (centerOfMass μ)
  set g : Vec3 → Vec3 := fun x ↦ (v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ)
  have hdiff : ∀ x : Vec3, v x - rigidBodyVel xA uA ω x = c + g x := by
    intro x
    have hsub : x - xA = (centerOfMass μ - xA) + (x - centerOfMass μ) := by abel
    simp only [c, g, rigidBodyVel_def]
    rw [hsub, map_add]
    abel
  have hg_int : Integrable g μ :=
    (hv.sub (integrable_const _)).sub (integrable_cross_left ω (hx.sub (integrable_const _)))
  have hg_avg : massAvg μ g = 0 := by
    rw [show g = fun x ↦ (v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ) from rfl,
      massAvg_sub
        (f := fun x ↦ v x - meanVel μ v)
        (g := fun x ↦ ω ⨯₃ (x - centerOfMass μ))
        (hv.sub (integrable_const _)) (integrable_cross_left ω (hx.sub (integrable_const _))),
      massAvg_sub_meanVel hM hv,
      massAvg_cross_left ω (f := fun x ↦ x - centerOfMass μ) (hx.sub (integrable_const _)),
      massAvg_sub_centerOfMass hM hx, map_zero, sub_zero]
  have hquad : ∀ x : Vec3,
      (v x - rigidBodyVel xA uA ω x) ⬝ᵥ (v x - rigidBodyVel xA uA ω x) =
        c ⬝ᵥ c + 2 * (c ⬝ᵥ g x) + g x ⬝ᵥ g x := by
    intro x
    rw [hdiff x]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [massL2Sq_def]
  simp_rw [hquad]
  rw [massAvg_add
      (f := fun x ↦ c ⬝ᵥ c + 2 * (c ⬝ᵥ g x))
      (g := fun x ↦ g x ⬝ᵥ g x)
      ((integrable_const _).add ((integrable_dot_const c hg_int).const_mul 2))
      (integrable_dot_rot_fluct hM hx hx2 hv hv2 ω),
    massAvg_add
      (f := fun _ ↦ c ⬝ᵥ c)
      (g := fun x ↦ 2 * (c ⬝ᵥ g x))
      (integrable_const _) ((integrable_dot_const c hg_int).const_mul 2),
    massAvg_const hM,
    show (fun x ↦ 2 * (c ⬝ᵥ g x)) = (fun x ↦ (2 : ℝ) • (c ⬝ᵥ g x)) from rfl,
    massAvg_smul (E := ℝ) (2 : ℝ) (fun x ↦ c ⬝ᵥ g x), massAvg_dot_left c hg_int,
    hg_avg, dotProduct_zero, smul_zero, add_zero, massL2Sq_def]

/-- For fixed angular velocity `ω`, choosing the center of mass $\bar{\mathbf{x}}$ with
velocity $\bar{\mathbf{v}}$ minimizes the $L^2$ objective over all reference points and
reference velocities (`eq:explicit vrb`). -/
theorem massL2Sq_sub_rigidBodyVel_ge {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (xA uA ω : Vec3) :
    massL2Sq μ (fun x ↦ v x - rigidBodyVel (centerOfMass μ) (meanVel μ v) ω x) ≤
      massL2Sq μ (fun x ↦ v x - rigidBodyVel xA uA ω x) := by
  rw [massL2Sq_sub_rigidBodyVel hM hx hx2 hv hv2 xA uA ω,
    massL2Sq_sub_rigidBodyVel hM hx hx2 hv hv2 (centerOfMass μ) (meanVel μ v) ω,
    rigidBodyVel_self, sub_self, dotProduct_zero, zero_add]
  refine le_add_of_nonneg_left ?_
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith

/-- Characterization of translational optimality for fixed angular velocity `ω`: equality holds
if and only if `(xA, uA, ω)` generates the same rigid-body velocity field as
`(centerOfMass μ, meanVel μ v, ω)`. -/
theorem massL2Sq_sub_rigidBodyVel_eq_iff {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (xA uA ω : Vec3) :
    massL2Sq μ (fun x ↦ v x - rigidBodyVel (centerOfMass μ) (meanVel μ v) ω x) =
      massL2Sq μ (fun x ↦ v x - rigidBodyVel xA uA ω x) ↔
      rigidBodyVel xA uA ω = rigidBodyVel (centerOfMass μ) (meanVel μ v) ω := by
  rw [massL2Sq_sub_rigidBodyVel hM hx hx2 hv hv2 xA uA ω,
    massL2Sq_sub_rigidBodyVel hM hx hx2 hv hv2 (centerOfMass μ) (meanVel μ v) ω,
    rigidBodyVel_self, sub_self, dotProduct_zero, zero_add, eq_comm, add_eq_right,
    dotProduct_self_eq_zero, sub_eq_zero, eq_comm, rigidBodyVel_eq_iff, rigidBodyVel_def, eq_comm]

/-! ### 2. Reduced rotational functional $\widetilde{L}_1$, gradient, and Hessian -/

/-- Reduced rotational objective functional
$\widetilde{L}_1(\boldsymbol{\omega}) = \frac{1}{M}\int \left|(\mathbf{v}(\mathbf{x}) -
\bar{\mathbf{v}}) - \boldsymbol{\omega} \times (\mathbf{x} - \bar{\mathbf{x}})\right|^2\,d\mu$. -/
@[expose] noncomputable def L1Tilde (μ : Measure Vec3) (v : Vec3 → Vec3) (ω : Vec3) : ℝ :=
  massL2Sq μ (fun x ↦ (v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ))

/-- Unfolding lemma for `L1Tilde`. -/
lemma L1Tilde_def (μ : Measure Vec3) (v : Vec3 → Vec3) :
    L1Tilde μ v =
      fun ω ↦ massL2Sq μ (fun x ↦ (v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ)) := rfl

@[simp]
lemma L1Tilde_apply (μ : Measure Vec3) (v : Vec3 → Vec3) (ω : Vec3) :
    L1Tilde μ v ω =
      massL2Sq μ (fun x ↦ (v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ)) := rfl

/-- Exact quadratic expansion of $\widetilde{L}_1(\boldsymbol{\omega})$ in terms of the fluid
angular momentum $\mathbf{L}$ and moment of inertia tensor $\boldsymbol{\Theta}$. -/
theorem L1Tilde_eq_quadratic {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (ω : Vec3) :
    L1Tilde μ v ω =
      massL2Sq μ (fun x ↦ v x - meanVel μ v) -
        (2 / μ.real Set.univ) * (ω ⬝ᵥ angularMomentum μ v) +
        (μ.real Set.univ)⁻¹ * (ω ⬝ᵥ (inertiaTensor μ *ᵥ ω)) := by
  have hexp : ∀ x : Vec3,
      ((v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ
        ((v x - meanVel μ v) - ω ⨯₃ (x - centerOfMass μ)) =
      (v x - meanVel μ v) ⬝ᵥ (v x - meanVel μ v) -
        2 * (ω ⬝ᵥ ((x - centerOfMass μ) ⨯₃ (v x - meanVel μ v))) +
        (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ)) := by
    intro x
    rw [← dotProduct_cross_left]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have h2 : Integrable (fun x ↦ 2 * (ω ⬝ᵥ ((x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)))) μ :=
    (integrable_dot_const ω (integrable_cross_sub hM hx hx2 hv hv2)).const_mul 2
  rw [L1Tilde_apply, massL2Sq_def]
  simp_rw [hexp]
  rw [massAvg_add
      (f := fun x ↦ (v x - meanVel μ v) ⬝ᵥ (v x - meanVel μ v) -
        2 * (ω ⬝ᵥ ((x - centerOfMass μ) ⨯₃ (v x - meanVel μ v))))
      (g := fun x ↦ (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ)))
      ((integrable_dot_sub_fluct hM hv hv2).sub h2)
      (integrable_dot_cross_fluct hM hx hx2 ω),
    massAvg_sub (f := fun x ↦ (v x - meanVel μ v) ⬝ᵥ (v x - meanVel μ v))
      (g := fun x ↦ 2 * (ω ⬝ᵥ ((x - centerOfMass μ) ⨯₃ (v x - meanVel μ v))))
      (integrable_dot_sub_fluct hM hv hv2) h2,
    show (fun x ↦ 2 * (ω ⬝ᵥ ((x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)))) =
      (fun x ↦ (2 : ℝ) • (ω ⬝ᵥ ((x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)))) from rfl,
    massAvg_smul (E := ℝ) (2 : ℝ)
      (fun x ↦ ω ⬝ᵥ ((x - centerOfMass μ) ⨯₃ (v x - meanVel μ v))),
    massAvg_dot_left ω (integrable_cross_sub hM hx hx2 hv hv2), massL2Sq_def]
  have hL : massAvg μ (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) =
      (μ.real Set.univ)⁻¹ • angularMomentum μ v := by
    rw [angularMomentum_def, inv_smul_smul₀ hM.ne']
  have hTheta : massAvg μ (fun x ↦ (ω ⨯₃ (x - centerOfMass μ)) ⬝ᵥ (ω ⨯₃ (x - centerOfMass μ))) =
      (μ.real Set.univ)⁻¹ * (ω ⬝ᵥ (inertiaTensor μ *ᵥ ω)) := by
    rw [massAvg_def, smul_eq_mul,
      dotProduct_inertiaTensor_mulVec hM (integrable_inertiaIntegrand hM hx hx2) ω]
  rw [hL, hTheta, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Gradient $\nabla_{\boldsymbol{\omega}} \widetilde{L}_1(\boldsymbol{\omega}) =
\frac{2}{M}(\boldsymbol{\Theta}\boldsymbol{\omega} - \mathbf{L})$ of the reduced rotational
functional (`eq:derivative1`). -/
@[expose] noncomputable def gradL1Tilde (μ : Measure Vec3) (v : Vec3 → Vec3) (ω : Vec3) : Vec3 :=
  (2 / μ.real Set.univ) • (inertiaTensor μ *ᵥ ω - angularMomentum μ v)

/-- Unfolding lemma for `gradL1Tilde`. -/
lemma gradL1Tilde_def (μ : Measure Vec3) (v : Vec3 → Vec3) :
    gradL1Tilde μ v =
      fun ω ↦ (2 / μ.real Set.univ) • (inertiaTensor μ *ᵥ ω - angularMomentum μ v) := rfl

@[simp]
lemma gradL1Tilde_apply (μ : Measure Vec3) (v : Vec3 → Vec3) (ω : Vec3) :
    gradL1Tilde μ v ω =
      (2 / μ.real Set.univ) • (inertiaTensor μ *ᵥ ω - angularMomentum μ v) := rfl

/-- Appendix A (`eq:derivative1`): Fréchet derivative of $\widetilde{L}_1$ at $\boldsymbol{\omega}$
is $\mathbf{h} \mapsto \nabla_{\boldsymbol{\omega}} \widetilde{L}_1(\boldsymbol{\omega}) \cdot
\mathbf{h}$. -/
theorem hasFDerivAt_L1Tilde {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (ω : Vec3) :
    HasFDerivAt (L1Tilde μ v) (dotProductLin (gradL1Tilde μ v ω)) ω := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : Vec3,
      L1Tilde μ v (ω + h) - L1Tilde μ v ω - dotProductLin (gradL1Tilde μ v ω) h =
        (μ.real Set.univ)⁻¹ * (h ⬝ᵥ (inertiaTensor μ *ᵥ h)) := by
    intro h
    rw [L1Tilde_eq_quadratic hM hx hx2 hv hv2 (ω + h),
      L1Tilde_eq_quadratic hM hx hx2 hv hv2 ω, dotProductLin_apply, gradL1Tilde_apply,
      smul_dotProduct, smul_eq_mul, add_dotProduct, sub_dotProduct, Matrix.mulVec_add,
      add_dotProduct, dotProduct_add, dotProduct_add]
    have hsymm : ω ⬝ᵥ (inertiaTensor μ *ᵥ h) = h ⬝ᵥ (inertiaTensor μ *ᵥ ω) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (inertiaTensor_isSymm μ).eq,
        dotProduct_comm]
    have hL : angularMomentum μ v ⬝ᵥ h = h ⬝ᵥ angularMomentum μ v := dotProduct_comm _ _
    have hT : (inertiaTensor μ *ᵥ ω) ⬝ᵥ h = h ⬝ᵥ (inertiaTensor μ *ᵥ ω) := dotProduct_comm _ _
    rw [hsymm, hL, hT, div_eq_mul_inv]
    ring
  simp_rw [hrem]
  let B : Vec3 →L[ℝ] Vec3 := (inertiaTensor μ).mulVecLin.toContinuousLinearMap
  have hbound : ∀ h : Vec3,
      ‖(μ.real Set.univ)⁻¹ * (h ⬝ᵥ (inertiaTensor μ *ᵥ h))‖ ≤
        ((μ.real Set.univ)⁻¹ * (3 * ‖B‖)) * ‖h‖ ^ 2 := by
    intro h
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hM), mul_assoc]
    gcongr
    have hc : ∀ i : Fin 3, |h i * (inertiaTensor μ *ᵥ h) i| ≤ ‖h‖ * ‖B h‖ := fun i ↦ by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm h i)
        (by simpa [B] using norm_le_pi_norm (B h) i) (abs_nonneg _) (norm_nonneg _)
    calc
      |h ⬝ᵥ (inertiaTensor μ *ᵥ h)|
        ≤ |h 0 * (inertiaTensor μ *ᵥ h) 0 + h 1 * (inertiaTensor μ *ᵥ h) 1| +
            |h 2 * (inertiaTensor μ *ᵥ h) 2| := by
          simp only [dotProduct, Fin.sum_univ_three]
          exact abs_add_le _ _
      _ ≤ |h 0 * (inertiaTensor μ *ᵥ h) 0| + |h 1 * (inertiaTensor μ *ᵥ h) 1| +
            |h 2 * (inertiaTensor μ *ᵥ h) 2| := by gcongr; exact abs_add_le _ _
      _ ≤ 3 * (‖h‖ * ‖B h‖) := by linarith [hc 0, hc 1, hc 2]
      _ ≤ 3 * (‖h‖ * (‖B‖ * ‖h‖)) := by gcongr; exact B.le_opNorm h
      _ = 3 * ‖B‖ * ‖h‖ ^ 2 := by ring
  have hisO : (fun h : Vec3 ↦ (μ.real Set.univ)⁻¹ * (h ⬝ᵥ (inertiaTensor μ *ᵥ h))) =O[𝓝 0]
      (fun h : Vec3 ↦ ‖h‖ ^ 2) :=
    IsBigO.of_bound ((μ.real Set.univ)⁻¹ * (3 * ‖B‖))
      (Eventually.of_forall fun h ↦ by
        simpa [Real.norm_of_nonneg (sq_nonneg ‖h‖)] using hbound h)
  have hisLittle : (fun h : Vec3 ↦ ‖h‖ ^ 2) =o[𝓝 0] (fun h : Vec3 ↦ ‖h‖) :=
    (isLittleO_pow_id (by norm_num : 1 < 2)).comp_tendsto tendsto_norm_zero
  exact hisO.trans_isLittleO hisLittle.of_norm_right

/-- Stationarity equivalence (`eq:omega equation`): $\nabla_{\boldsymbol{\omega}}\widetilde{L}_1
(\boldsymbol{\omega}) = \mathbf{0} \iff \boldsymbol{\Theta}\boldsymbol{\omega} = \mathbf{L}$. -/
theorem gradL1Tilde_eq_zero_iff {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (v : Vec3 → Vec3) (ω : Vec3) :
    gradL1Tilde μ v ω = 0 ↔ inertiaTensor μ *ᵥ ω = angularMomentum μ v := by
  have hne : (2 / μ.real Set.univ) ≠ 0 := div_ne_zero two_ne_zero hM.ne'
  rw [gradL1Tilde_apply, smul_eq_zero, or_iff_right hne, sub_eq_zero]

/-- Appendix B (`subsec:Appendix-B`): Second Fréchet derivative (Hessian) of $\widetilde{L}_1$ at
$\boldsymbol{\omega}$ is $\frac{2}{M}\boldsymbol{\Theta}$. -/
theorem hasFDerivAt_gradL1Tilde (μ : Measure Vec3) (v : Vec3 → Vec3) (ω : Vec3) :
    HasFDerivAt (gradL1Tilde μ v)
      ((2 / μ.real Set.univ) • (inertiaTensor μ).mulVecLin.toContinuousLinearMap) ω := by
  let A : Vec3 →L[ℝ] Vec3 :=
    (2 / μ.real Set.univ) • (inertiaTensor μ).mulVecLin.toContinuousLinearMap
  have hfun : gradL1Tilde μ v = fun ξ ↦ A ξ - (2 / μ.real Set.univ) • angularMomentum μ v := by
    ext ξ i
    simp [A, gradL1Tilde_apply, mul_sub]
  rw [hfun]
  exact A.hasFDerivAt.sub_const _

/-- Exact quadratic excess of $\widetilde{L}_1(\boldsymbol{\omega})$ around the stationary point
$\boldsymbol{\omega}^* = \boldsymbol{\Theta}^{-1}\mathbf{L}$. -/
theorem L1Tilde_sub_optimalAngularVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hInv : IsUnit (inertiaTensor μ)) (ω : Vec3) :
    L1Tilde μ v ω - L1Tilde μ v (optimalAngularVel μ v) =
      (μ.real Set.univ)⁻¹ *
        ((ω - optimalAngularVel μ v) ⬝ᵥ
          (inertiaTensor μ *ᵥ (ω - optimalAngularVel μ v))) := by
  set ω₀ := optimalAngularVel μ v
  set δ := ω - ω₀
  have hsymm : ω₀ ⬝ᵥ (inertiaTensor μ *ᵥ δ) = δ ⬝ᵥ (inertiaTensor μ *ᵥ ω₀) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (inertiaTensor_isSymm μ).eq,
      dotProduct_comm]
  have hsymm' : δ ⬝ᵥ (inertiaTensor μ *ᵥ ω₀) = (inertiaTensor μ *ᵥ ω₀) ⬝ᵥ δ := dotProduct_comm _ _
  rw [(add_sub_cancel ω₀ ω).symm, L1Tilde_eq_quadratic hM hx hx2 hv hv2 (ω₀ + δ),
    L1Tilde_eq_quadratic hM hx hx2 hv hv2 ω₀, add_dotProduct, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add, hsymm,
    inertiaTensor_mulVec_optimalAngularVel hInv v, dotProduct_comm ω₀ (angularMomentum μ v),
    dotProduct_comm δ (angularMomentum μ v)]
  ring

/-! ### 3. Global existence, uniqueness, and kinetic energy orthogonality -/

/-- Global $L^2$ optimality (`eq:optimal solution`): when $\boldsymbol{\Theta}$ is positive
definite, `optimalRigidBodyVel μ v` minimizes `massL2Sq μ (fun x ↦ v x - rigidBodyVel xA uA ω x)`
over all rigid-body parameter triples `(xA, uA, ω)`. -/
theorem massL2Sq_deformationVel_le {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hPos : (inertiaTensor μ).PosDef) (xA uA ω : Vec3) :
    massL2Sq μ (deformationVel μ v) ≤
      massL2Sq μ (fun x ↦ v x - rigidBodyVel xA uA ω x) := by
  have hdef : massL2Sq μ (deformationVel μ v) = L1Tilde μ v (optimalAngularVel μ v) := by
    rw [L1Tilde_apply]
    congr 1
    ext x i
    simp [deformationVel_apply, sub_sub]
  rw [hdef, massL2Sq_sub_rigidBodyVel hM hx hx2 hv hv2 xA uA ω, ← L1Tilde_apply,
    ← sub_add_cancel (L1Tilde μ v ω) (L1Tilde μ v (optimalAngularVel μ v)),
    L1Tilde_sub_optimalAngularVel hM hx hx2 hv hv2 hPos.isUnit ω]
  have hc : 0 ≤ (meanVel μ v - rigidBodyVel xA uA ω (centerOfMass μ)) ⬝ᵥ
      (meanVel μ v - rigidBodyVel xA uA ω (centerOfMass μ)) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith
  have hq : 0 ≤ (μ.real Set.univ)⁻¹ *
      ((ω - optimalAngularVel μ v) ⬝ᵥ (inertiaTensor μ *ᵥ (ω - optimalAngularVel μ v))) :=
    mul_nonneg (inv_nonneg.mpr hM.le)
      (by simpa using hPos.posSemidef.dotProduct_mulVec_nonneg (ω - optimalAngularVel μ v))
  linarith

/-- Global uniqueness of the closest rigid-body velocity field (`eq:optimal solution`). -/
theorem massL2Sq_deformationVel_eq_iff {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hPos : (inertiaTensor μ).PosDef) (xA uA ω : Vec3) :
    massL2Sq μ (deformationVel μ v) =
      massL2Sq μ (fun x ↦ v x - rigidBodyVel xA uA ω x) ↔
      rigidBodyVel xA uA ω = optimalRigidBodyVel μ v := by
  have hdef : massL2Sq μ (deformationVel μ v) = L1Tilde μ v (optimalAngularVel μ v) := by
    rw [L1Tilde_apply]
    congr 1
    ext x i
    simp [deformationVel_apply, sub_sub]
  rw [hdef, massL2Sq_sub_rigidBodyVel hM hx hx2 hv hv2 xA uA ω, ← L1Tilde_apply,
    ← sub_add_cancel (L1Tilde μ v ω) (L1Tilde μ v (optimalAngularVel μ v)),
    L1Tilde_sub_optimalAngularVel hM hx hx2 hv hv2 hPos.isUnit ω,
    optimalRigidBodyVel_def, rigidBodyVel_eq_params_iff]
  set c := meanVel μ v - rigidBodyVel xA uA ω (centerOfMass μ)
  set δ := ω - optimalAngularVel μ v
  have hc_nonneg : 0 ≤ c ⬝ᵥ c := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith
  have hq_nonneg : 0 ≤ (μ.real Set.univ)⁻¹ * (δ ⬝ᵥ (inertiaTensor μ *ᵥ δ)) :=
    mul_nonneg (inv_nonneg.mpr hM.le)
      (by simpa using hPos.posSemidef.dotProduct_mulVec_nonneg δ)
  constructor
  · intro heq
    have hc0 : c ⬝ᵥ c = 0 := by linarith
    have hq0 : (μ.real Set.univ)⁻¹ * (δ ⬝ᵥ (inertiaTensor μ *ᵥ δ)) = 0 := by linarith
    have hδ_quad0 : δ ⬝ᵥ (inertiaTensor μ *ᵥ δ) = 0 :=
      (mul_eq_zero.mp hq0).resolve_left (inv_ne_zero hM.ne')
    have hδ0 : δ = 0 := by
      by_contra hne
      have hpos := hPos.dotProduct_mulVec_pos hne
      rw [star_trivial] at hpos
      linarith
    exact ⟨sub_eq_zero.mp hδ0, (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hc0)).symm⟩
  · rintro ⟨hω, hc⟩
    have hc0 : c = 0 := sub_eq_zero.mpr hc.symm
    have hδ0 : δ = 0 := sub_eq_zero.mpr hω
    simp [hc0, hδ0]

/-- Parameter-level uniqueness equivalence for the $L^2$ minimization problem. -/
theorem massL2Sq_deformationVel_eq_iff_params {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hPos : (inertiaTensor μ).PosDef) (xA uA ω : Vec3) :
    massL2Sq μ (deformationVel μ v) =
      massL2Sq μ (fun x ↦ v x - rigidBodyVel xA uA ω x) ↔
      ω = optimalAngularVel μ v ∧
        rigidBodyVel xA uA ω (centerOfMass μ) = meanVel μ v :=
  (massL2Sq_deformationVel_eq_iff hM hx hx2 hv hv2 hPos xA uA ω).trans
    (rigidBodyVel_eq_params_iff xA uA ω (centerOfMass μ) (meanVel μ v) (optimalAngularVel μ v))

/-- Time-averaged $L^2$ optimality over any finite interval $[t_0, t_1]$ (`lines 325–330`,
`441–448`). -/
theorem integral_massL2Sq_deformationVel_le {μ : ℝ → Measure Vec3}
    {v : ℝ → Vec3 → Vec3} {xA uA ω : ℝ → Vec3} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ∀ t ∈ Set.Icc t₀ t₁, 0 < (μ t).real Set.univ)
    (hx : ∀ t ∈ Set.Icc t₀ t₁, Integrable (fun x : Vec3 ↦ x) (μ t))
    (hx2 : ∀ t ∈ Set.Icc t₀ t₁, Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) (μ t))
    (hv : ∀ t ∈ Set.Icc t₀ t₁, Integrable (v t) (μ t))
    (hv2 : ∀ t ∈ Set.Icc t₀ t₁, Integrable (fun x ↦ v t x ⬝ᵥ v t x) (μ t))
    (hPos : ∀ t ∈ Set.Icc t₀ t₁, (inertiaTensor (μ t)).PosDef)
    (hf : IntervalIntegrable (fun t ↦ massL2Sq (μ t) (deformationVel (μ t) (v t))) volume t₀ t₁)
    (hg : IntervalIntegrable
      (fun t ↦ massL2Sq (μ t) (fun x ↦ v t x - rigidBodyVel (xA t) (uA t) (ω t) x))
      volume t₀ t₁) :
    ∫ t in t₀..t₁, massL2Sq (μ t) (deformationVel (μ t) (v t)) ≤
      ∫ t in t₀..t₁,
        massL2Sq (μ t) (fun x ↦ v t x - rigidBodyVel (xA t) (uA t) (ω t) x) :=
  intervalIntegral.integral_mono_on ht hf hg fun t ht' ↦
    massL2Sq_deformationVel_le (hM t ht') (hx t ht') (hx2 t ht') (hv t ht') (hv2 t ht')
      (hPos t ht') (xA t) (uA t) (ω t)

/-! ### 4. Linearity, rigid-body recovery, and idempotence (Section 3.2.1 & Appendix F) -/

/-- Mean velocity is additive in the velocity field. -/
theorem meanVel_add {μ : Measure Vec3} {v w : Vec3 → Vec3}
    (hv : Integrable v μ) (hw : Integrable w μ) :
    meanVel μ (fun x ↦ v x + w x) = meanVel μ v + meanVel μ w :=
  massAvg_add hv hw

/-- Mean velocity commutes with scalar multiplication. -/
theorem meanVel_smul (μ : Measure Vec3) (c : ℝ) (v : Vec3 → Vec3) :
    meanVel μ (fun x ↦ c • v x) = c • meanVel μ v :=
  massAvg_smul c v

/-- Angular momentum $\mathbf{L}$ is additive in the velocity field. -/
theorem angularMomentum_add {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v w : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hw : Integrable w μ) (hw2 : Integrable (fun x ↦ w x ⬝ᵥ w x) μ) :
    angularMomentum μ (fun x ↦ v x + w x) = angularMomentum μ v + angularMomentum μ w := by
  have hsplit : (fun x ↦ (x - centerOfMass μ) ⨯₃ ((v x + w x) - meanVel μ (fun y ↦ v y + w y))) =
      fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) +
        (x - centerOfMass μ) ⨯₃ (w x - meanVel μ w) := by
    ext x i
    rw [meanVel_add hv hw]
    have hsub : (v x + w x) - (meanVel μ v + meanVel μ w) =
        (v x - meanVel μ v) + (w x - meanVel μ w) := by abel
    simp only [Pi.add_apply]
    rw [hsub, map_add, Pi.add_apply]
  rw [angularMomentum_def, hsplit,
    massAvg_add (integrable_cross_sub hM hx hx2 hv hv2) (integrable_cross_sub hM hx hx2 hw hw2),
    smul_add, angularMomentum_def, angularMomentum_def]

/-- Angular momentum $\mathbf{L}$ commutes with scalar multiplication. -/
theorem angularMomentum_smul (μ : Measure Vec3) (c : ℝ) (v : Vec3 → Vec3) :
    angularMomentum μ (fun x ↦ c • v x) = c • angularMomentum μ v := by
  have hsplit : (fun x ↦ (x - centerOfMass μ) ⨯₃ (c • v x - meanVel μ (fun y ↦ c • v y))) =
      fun x ↦ c • ((x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) := by
    ext x i
    rw [meanVel_smul, ← smul_sub, map_smul]
  rw [angularMomentum_def, hsplit, massAvg_smul, smul_comm, angularMomentum_def]

/-- Optimal angular velocity $\boldsymbol{\omega}$ is additive in the velocity field. -/
theorem optimalAngularVel_add {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v w : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hw : Integrable w μ) (hw2 : Integrable (fun x ↦ w x ⬝ᵥ w x) μ) :
    optimalAngularVel μ (fun x ↦ v x + w x) = optimalAngularVel μ v + optimalAngularVel μ w := by
  rw [optimalAngularVel_def, angularMomentum_add hM hx hx2 hv hv2 hw hw2, Matrix.mulVec_add,
    optimalAngularVel_def, optimalAngularVel_def]

/-- Optimal angular velocity $\boldsymbol{\omega}$ commutes with scalar multiplication. -/
theorem optimalAngularVel_smul (μ : Measure Vec3) (c : ℝ) (v : Vec3 → Vec3) :
    optimalAngularVel μ (fun x ↦ c • v x) = c • optimalAngularVel μ v := by
  rw [optimalAngularVel_def, angularMomentum_smul, Matrix.mulVec_smul, optimalAngularVel_def]

/-- Closest rigid-body velocity field $\mathbf{v}_{RB}$ is additive in $\mathbf{v}$. -/
theorem optimalRigidBodyVel_add {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v w : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hw : Integrable w μ) (hw2 : Integrable (fun x ↦ w x ⬝ᵥ w x) μ) (x : Vec3) :
    optimalRigidBodyVel μ (fun y ↦ v y + w y) x =
      optimalRigidBodyVel μ v x + optimalRigidBodyVel μ w x := by
  simp only [optimalRigidBodyVel_apply, meanVel_add hv hw,
    optimalAngularVel_add hM hx hx2 hv hv2 hw hw2, map_add, LinearMap.add_apply]
  abel

/-- Closest rigid-body velocity field $\mathbf{v}_{RB}$ commutes with scalar multiplication. -/
theorem optimalRigidBodyVel_smul (μ : Measure Vec3) (c : ℝ) (v : Vec3 → Vec3) (x : Vec3) :
    optimalRigidBodyVel μ (fun y ↦ c • v y) x = c • optimalRigidBodyVel μ v x := by
  simp only [optimalRigidBodyVel_apply, meanVel_smul, optimalAngularVel_smul, map_smul,
    LinearMap.smul_apply, smul_add]

/-- Deformation velocity $\mathbf{v}_d$ is additive in $\mathbf{v}$. -/
theorem deformationVel_add {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v w : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hw : Integrable w μ) (hw2 : Integrable (fun x ↦ w x ⬝ᵥ w x) μ) (x : Vec3) :
    deformationVel μ (fun y ↦ v y + w y) x = deformationVel μ v x + deformationVel μ w x := by
  simp only [deformationVel_def, optimalRigidBodyVel_add hM hx hx2 hv hv2 hw hw2]
  abel

/-- Deformation velocity $\mathbf{v}_d$ commutes with scalar multiplication. -/
theorem deformationVel_smul (μ : Measure Vec3) (c : ℝ) (v : Vec3 → Vec3) (x : Vec3) :
    deformationVel μ (fun y ↦ c • v y) x = c • deformationVel μ v x := by
  simp only [deformationVel_def, optimalRigidBodyVel_smul, smul_sub]

/-- Angular momentum of a rigid-body velocity field equals $\boldsymbol{\Theta}\mathbf{p}$. -/
theorem angularMomentum_rigidBodyVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    (xA uA p : Vec3) :
    angularMomentum μ (rigidBodyVel xA uA p) = inertiaTensor μ *ᵥ p := by
  have hmean : meanVel μ (rigidBodyVel xA uA p) = rigidBodyVel xA uA p (centerOfMass μ) :=
    massAvg_rigidBodyVel hM hx xA uA p
  have hfluct : ∀ x : Vec3,
      rigidBodyVel xA uA p x - meanVel μ (rigidBodyVel xA uA p) = p ⨯₃ (x - centerOfMass μ) := by
    intro x
    have hsub : x - xA = (centerOfMass μ - xA) + (x - centerOfMass μ) := by abel
    rw [hmean]
    simp only [rigidBodyVel_def]
    rw [hsub, map_add]
    abel
  have hInt := integrable_inertiaIntegrand hM hx hx2
  have hi : Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) *ᵥ p) μ := by
    rw [integrable_pi_iff]
    intro k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (((hInt k 0).mul_const _).add ((hInt k 1).mul_const _)).add ((hInt k 2).mul_const _)
  ext i
  rw [angularMomentum_eq_integral hM]
  simp_rw [hfluct, ← inertiaIntegrand_mulVec]
  rw [eval_integral (integrable_pi_iff.mp hi) i]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, inertiaTensor_apply_eq_integral hM,
    ← integral_mul_const]
  rw [integral_add
      (f := fun x ↦ inertiaIntegrand x (centerOfMass μ) i 0 * p 0 +
        inertiaIntegrand x (centerOfMass μ) i 1 * p 1)
      (g := fun x ↦ inertiaIntegrand x (centerOfMass μ) i 2 * p 2)
      (((hInt i 0).mul_const (p 0)).add ((hInt i 1).mul_const (p 1)))
      ((hInt i 2).mul_const (p 2)),
    integral_add
      (f := fun x ↦ inertiaIntegrand x (centerOfMass μ) i 0 * p 0)
      (g := fun x ↦ inertiaIntegrand x (centerOfMass μ) i 1 * p 1)
      ((hInt i 0).mul_const (p 0)) ((hInt i 1).mul_const (p 1))]

/-- Appendix F (`eq:rigidbody omega`): on a rigid-body velocity field with angular velocity
$\mathbf{p}$, `optimalAngularVel` recovers $\mathbf{p}$. -/
theorem optimalAngularVel_rigidBodyVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    (hInv : IsUnit (inertiaTensor μ)) (xA uA p : Vec3) :
    optimalAngularVel μ (rigidBodyVel xA uA p) = p :=
  (eq_optimalAngularVel_of_inertiaTensor_mulVec_eq hInv
    (angularMomentum_rigidBodyVel hM hx hx2 xA uA p).symm).symm

/-- Closest rigid-body velocity field of a rigid-body velocity field is itself. -/
theorem optimalRigidBodyVel_rigidBodyVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    (hInv : IsUnit (inertiaTensor μ)) (xA uA p : Vec3) :
    optimalRigidBodyVel μ (rigidBodyVel xA uA p) = rigidBodyVel xA uA p := by
  rw [optimalRigidBodyVel_def, optimalAngularVel_rigidBodyVel hM hx hx2 hInv xA uA p,
    meanVel_def, massAvg_rigidBodyVel hM hx xA uA p, eq_comm, rigidBodyVel_eq_iff, rigidBodyVel_def]

/-- Deformation velocity of a rigid-body velocity field vanishes identically. -/
theorem deformationVel_rigidBodyVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    (hInv : IsUnit (inertiaTensor μ)) (xA uA p : Vec3) :
    deformationVel μ (rigidBodyVel xA uA p) = 0 := by
  ext x i
  rw [deformationVel_def, optimalRigidBodyVel_rigidBodyVel hM hx hx2 hInv xA uA p, sub_self]
  rfl

/-- The deformation velocity $\mathbf{v}_d$ has zero mass-weighted mean velocity. -/
theorem meanVel_deformationVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) {v : Vec3 → Vec3} (hv : Integrable v μ) :
    meanVel μ (deformationVel μ v) = 0 := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  have hrb : Integrable (optimalRigidBodyVel μ v) μ :=
    (integrable_const _).add (integrable_cross_left _ (hx.sub (integrable_const _)))
  rw [show deformationVel μ v = fun x ↦ v x - optimalRigidBodyVel μ v x from rfl,
    meanVel_def, massAvg_sub hv hrb, ← meanVel_def, optimalRigidBodyVel_def,
    massAvg_rigidBodyVel hM hx, rigidBodyVel_self, sub_self]

/-- The deformation velocity $\mathbf{v}_d$ carries zero angular momentum about
$\bar{\mathbf{x}}$. -/
theorem angularMomentum_deformationVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    angularMomentum μ (deformationVel μ v) = 0 := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  have hrb : Integrable (optimalRigidBodyVel μ v) μ :=
    (integrable_const _).add (integrable_cross_left _ (hx.sub (integrable_const _)))
  have hrb2 := integrable_dot_optimalRigidBodyVel hM hx hx2 v
  have hneg : Integrable (fun x ↦ (-1 : ℝ) • optimalRigidBodyVel μ v x) μ :=
    Integrable.smul (-1 : ℝ) hrb
  have hneg2 : Integrable
      (fun x ↦ ((-1 : ℝ) • optimalRigidBodyVel μ v x) ⬝ᵥ
        ((-1 : ℝ) • optimalRigidBodyVel μ v x)) μ := by
    simp only [neg_smul, one_smul, neg_dotProduct, dotProduct_neg, neg_neg]
    exact hrb2
  have hdef_eq : deformationVel μ v =
      fun x ↦ v x + (-1 : ℝ) • optimalRigidBodyVel μ v x := by
    ext x i
    simp only [deformationVel_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul,
      sub_eq_add_neg]
    rfl
  rw [hdef_eq, angularMomentum_add hM hx hx2 hv hv2 hneg hneg2, angularMomentum_smul,
    optimalRigidBodyVel_def, angularMomentum_rigidBodyVel hM hx hx2,
    inertiaTensor_mulVec_optimalAngularVel hInv v]
  module

/-- Section 3.2.1 & Appendix F ($\boldsymbol{\omega}^{(2)} = \mathbf{0}$): re-applying the
optimization to $\mathbf{v}_d$ yields zero secondary rigid-body angular velocity. -/
theorem optimalAngularVel_deformationVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    optimalAngularVel μ (deformationVel μ v) = 0 := by
  rw [optimalAngularVel_def, angularMomentum_deformationVel hM hx hx2 hv hv2 hInv,
    Matrix.mulVec_zero]

/-- Re-applying the optimal rigid-body projection to $\mathbf{v}_d$ yields zero. -/
theorem optimalRigidBodyVel_deformationVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    optimalRigidBodyVel μ (deformationVel μ v) = 0 := by
  ext x i
  simp [optimalRigidBodyVel_apply, meanVel_deformationVel hM hx hv,
    optimalAngularVel_deformationVel hM hx hx2 hv hv2 hInv]

/-- Idempotence of the deformation velocity operator:
$(\mathbf{v}_d)_d = \mathbf{v}_d$. -/
theorem deformationVel_deformationVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    deformationVel μ (deformationVel μ v) = deformationVel μ v := by
  ext x i
  rw [deformationVel_def, optimalRigidBodyVel_deformationVel hM hx hx2 hv hv2 hInv, Pi.zero_apply,
    sub_zero]

/-- $L^2$-orthogonality of $\mathbf{v}_{RB}$ and $\mathbf{v}_d$. -/
theorem massAvg_optimalRigidBodyVel_dot_deformationVel {μ : Measure Vec3}
    (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ) {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ) (hInv : IsUnit (inertiaTensor μ)) :
    massAvg μ (fun x ↦ optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x) = 0 := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_pos hM
  have hvd : Integrable (deformationVel μ v) μ :=
    hv.sub ((integrable_const _).add (integrable_cross_left _ (hx.sub (integrable_const _))))
  have hvd2 : Integrable (fun x ↦ deformationVel μ v x ⬝ᵥ deformationVel μ v x) μ := by
    simpa [deformationVel_apply] using
      integrable_dot_rot_fluct hM hx hx2 hv hv2 (optimalAngularVel μ v)
  have hc : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ deformationVel μ v x) μ := by
    have hc' := integrable_cross_sub hM hx hx2 hvd hvd2
    rw [meanVel_deformationVel hM hx hv] at hc'
    simpa only [sub_zero] using hc'
  have hexp : ∀ x : Vec3,
      optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x =
        meanVel μ v ⬝ᵥ deformationVel μ v x +
          optimalAngularVel μ v ⬝ᵥ ((x - centerOfMass μ) ⨯₃ deformationVel μ v x) := by
    intro x
    rw [optimalRigidBodyVel_apply, add_dotProduct, dotProduct_cross_right]
  have hcross0 : massAvg μ (fun x ↦ (x - centerOfMass μ) ⨯₃ deformationVel μ v x) = 0 := by
    have hL := angularMomentum_deformationVel hM hx hx2 hv hv2 hInv
    rw [angularMomentum_def, meanVel_deformationVel hM hx hv, smul_eq_zero,
      or_iff_right hM.ne'] at hL
    simpa using hL
  simp_rw [hexp]
  rw [massAvg_add
      (f := fun x ↦ meanVel μ v ⬝ᵥ deformationVel μ v x)
      (g := fun x ↦ optimalAngularVel μ v ⬝ᵥ ((x - centerOfMass μ) ⨯₃ deformationVel μ v x))
      (integrable_dot_const _ hvd) (integrable_dot_const _ hc),
    massAvg_dot_left _ hvd, massAvg_dot_left _ hc, ← meanVel_def,
    meanVel_deformationVel hM hx hv, hcross0, dotProduct_zero, dotProduct_zero, add_zero]

/-- Pythagorean kinetic energy decomposition
$\|\mathbf{v}\|_{L^2}^2 = \|\mathbf{v}_{RB}\|_{L^2}^2 + \|\mathbf{v}_d\|_{L^2}^2$. -/
theorem massL2Sq_eq_add_deformationVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) (hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hv2 : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    massL2Sq μ v =
      massL2Sq μ (optimalRigidBodyVel μ v) + massL2Sq μ (deformationVel μ v) := by
  have hexp : ∀ x : Vec3,
      v x ⬝ᵥ v x =
        (optimalRigidBodyVel μ v x ⬝ᵥ optimalRigidBodyVel μ v x +
          2 * (optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x)) +
          deformationVel μ v x ⬝ᵥ deformationVel μ v x := by
    intro x
    rw [← optimalRigidBodyVel_add_deformationVel μ v x]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hrb2 := integrable_dot_optimalRigidBodyVel hM hx hx2 v
  have hvd2 : Integrable (fun x ↦ deformationVel μ v x ⬝ᵥ deformationVel μ v x) μ := by
    simpa [deformationVel_apply] using
      integrable_dot_rot_fluct hM hx hx2 hv hv2 (optimalAngularVel μ v)
  have hcross : Integrable
      (fun x ↦ 2 * (optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x)) μ := by
    have hsub : ∀ x : Vec3,
        2 * (optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x) =
          v x ⬝ᵥ v x - optimalRigidBodyVel μ v x ⬝ᵥ optimalRigidBodyVel μ v x -
            deformationVel μ v x ⬝ᵥ deformationVel μ v x := fun x ↦ by
      rw [hexp x]
      ring
    simp_rw [hsub]
    exact (hv2.sub hrb2).sub hvd2
  rw [massL2Sq_def]
  simp_rw [hexp]
  rw [massAvg_add
      (f := fun x ↦ optimalRigidBodyVel μ v x ⬝ᵥ optimalRigidBodyVel μ v x +
        2 * (optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x))
      (g := fun x ↦ deformationVel μ v x ⬝ᵥ deformationVel μ v x)
      (hrb2.add hcross) hvd2,
    massAvg_add
      (f := fun x ↦ optimalRigidBodyVel μ v x ⬝ᵥ optimalRigidBodyVel μ v x)
      (g := fun x ↦ 2 * (optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x))
      hrb2 hcross,
    show (fun x ↦ 2 * (optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x)) =
      (fun x ↦ (2 : ℝ) • (optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x)) from rfl,
    massAvg_smul (E := ℝ) (2 : ℝ) (fun x ↦ optimalRigidBodyVel μ v x ⬝ᵥ deformationVel μ v x),
    massAvg_optimalRigidBodyVel_dot_deformationVel hM hx hx2 hv hv2 hInv, smul_zero, add_zero,
    massL2Sq_def, massL2Sq_def]

/-! ### 5. Mass conservation and center-of-mass velocity (`lines 417–424`) -/

/-- Under Lagrangian mass conservation $\mu(\tau) = \boldsymbol{\varphi}(\tau)_\# \mu_0$ along a
flow map $\boldsymbol{\varphi}$ solving $\partial_\tau \boldsymbol{\varphi}(\tau, \mathbf{x}_0) =
\mathbf{v}(\boldsymbol{\varphi}(\tau, \mathbf{x}_0), \tau)$ with an integrable local velocity
bound, total mass is conserved and the center of mass moves with velocity
$\dot{\bar{\mathbf{x}}}(t) = \bar{\mathbf{v}}(t)$ (`lines 417–424`). -/
theorem hasDerivAt_centerOfMass_of_flow {μ₀ : Measure Vec3} (hM : 0 < μ₀.real Set.univ)
    {φ : ℝ → Vec3 → Vec3} {v : ℝ → Vec3 → Vec3} {t : ℝ} {s : Set ℝ} {bound : Vec3 → ℝ}
    (hs : s ∈ 𝓝 t)
    (hφ_meas : ∀ τ, AEMeasurable (φ τ) μ₀)
    (hφ_int : Integrable (φ t) μ₀)
    (hv_meas : AEStronglyMeasurable (v t) (μ₀.map (φ t)))
    (h_bound : ∀ᵐ x₀ ∂μ₀, ∀ τ ∈ s, ‖v τ (φ τ x₀)‖ ≤ bound x₀)
    (hbound_int : Integrable bound μ₀)
    (h_flow : ∀ᵐ x₀ ∂μ₀, ∀ τ ∈ s, HasDerivAt (fun r ↦ φ r x₀) (v τ (φ τ x₀)) τ) :
    (∀ τ, (μ₀.map (φ τ)).real Set.univ = μ₀.real Set.univ) ∧
      (∀ τ, 0 < (μ₀.map (φ τ)).real Set.univ) ∧
      HasDerivAt (fun τ ↦ centerOfMass (μ₀.map (φ τ))) (meanVel (μ₀.map (φ t)) (v t)) t := by
  have hMass : ∀ τ, (μ₀.map (φ τ)).real Set.univ = μ₀.real Set.univ := fun τ ↦ by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hφ_meas τ) MeasurableSet.univ, Set.preimage_univ]
  have hM_map : ∀ τ, 0 < (μ₀.map (φ τ)).real Set.univ := fun τ ↦ by
    rw [hMass τ]
    exact hM
  refine ⟨hMass, hM_map, ?_⟩
  have hDiff_int : HasDerivAt (fun τ ↦ ∫ x₀, φ τ x₀ ∂μ₀) (∫ x₀, v t (φ t x₀) ∂μ₀) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall fun τ ↦ (hφ_meas τ).aestronglyMeasurable)
      hφ_int (hv_meas.comp_aemeasurable (hφ_meas t)) h_bound hbound_int h_flow).2
  have hCenter : (fun τ ↦ centerOfMass (μ₀.map (φ τ))) =
      fun τ ↦ (μ₀.real Set.univ)⁻¹ • ∫ x₀, φ τ x₀ ∂μ₀ := by
    ext τ
    rw [centerOfMass_def, massAvg_def, hMass τ,
      integral_map (hφ_meas τ) measurable_id.aestronglyMeasurable]
    rfl
  have hVel : meanVel (μ₀.map (φ t)) (v t) =
      (μ₀.real Set.univ)⁻¹ • ∫ x₀, v t (φ t x₀) ∂μ₀ := by
    rw [meanVel_def, massAvg_def, hMass t, integral_map (hφ_meas t) hv_meas]
  rw [hCenter, hVel]
  exact hDiff_int.const_smul (μ₀.real Set.univ)⁻¹

/-! ### 6. Incompressible flows: constant-density invariance (`main.tex:271–272`) -/

private lemma measureReal_smul_ofReal (μ : Measure Vec3) {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) :
    (ENNReal.ofReal ρ₀ • μ).real Set.univ = ρ₀ * μ.real Set.univ := by
  rw [Measure.real, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hρ]

private lemma matrix_inv_smul {ρ₀ : ℝ} (hρ : ρ₀ ≠ 0) (A : Mat3) :
    (ρ₀ • A)⁻¹ = ρ₀⁻¹ • A⁻¹ := by
  by_cases hdet : A.det = 0
  · have hdet' : (ρ₀ • A).det = 0 := by
      rw [Matrix.det_smul, hdet, mul_zero]
    rw [Matrix.inv_def, Matrix.inv_def, hdet, hdet', Ring.inverse_zero, zero_smul, zero_smul,
      smul_zero]
  · have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ, one_smul,
      Matrix.mul_nonsing_inv A hunit]

/-- Unit-density mass measure on a domain `U` coincides with the Lebesgue volume measure restricted
to `U`. -/
theorem massMeasure_one (U : Set Vec3) :
    massMeasure U (fun _ ↦ 1) = volume.restrict U := by
  rw [massMeasure_def, ENNReal.ofReal_one]
  exact withDensity_one

/-- For a constant density $\rho_0$, the mass measure on `U` is a scalar multiple of the
unit-density volume measure. -/
theorem massMeasure_const_density (U : Set Vec3) (ρ₀ : ℝ) :
    massMeasure U (fun _ ↦ ρ₀) = ENNReal.ofReal ρ₀ • massMeasure U (fun _ ↦ 1) := by
  rw [massMeasure_def, massMeasure_one, withDensity_const]

/-- Mass-weighted spatial average is invariant under positive constant scaling of the measure. -/
theorem massAvg_smul_measure {μ : Measure Vec3} {ρ₀ : ℝ} (hρ : 0 < ρ₀) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec3 → E) :
    massAvg (ENNReal.ofReal ρ₀ • μ) f = massAvg μ f := by
  rw [massAvg_def, massAvg_def, measureReal_smul_ofReal μ hρ.le, integral_smul_measure,
    ENNReal.toReal_ofReal hρ.le, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hρ.ne',
    mul_one]

/-- Center of mass is invariant under positive constant scaling of the measure. -/
theorem centerOfMass_smul_measure {μ : Measure Vec3} {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    centerOfMass (ENNReal.ofReal ρ₀ • μ) = centerOfMass μ :=
  massAvg_smul_measure hρ id

/-- Mass-weighted mean velocity is invariant under positive constant scaling of the measure. -/
theorem meanVel_smul_measure {μ : Measure Vec3} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (v : Vec3 → Vec3) :
    meanVel (ENNReal.ofReal ρ₀ • μ) v = meanVel μ v :=
  massAvg_smul_measure hρ v

/-- Mass-normalized $L^2$ norm squared is invariant under positive constant scaling of the
measure. -/
theorem massL2Sq_smul_measure {μ : Measure Vec3} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (f : Vec3 → Vec3) :
    massL2Sq (ENNReal.ofReal ρ₀ • μ) f = massL2Sq μ f :=
  massAvg_smul_measure hρ (fun x ↦ f x ⬝ᵥ f x)

/-- Moment of inertia tensor scales linearly under positive constant scaling of the measure. -/
theorem inertiaTensor_smul_measure {μ : Measure Vec3} {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    inertiaTensor (ENNReal.ofReal ρ₀ • μ) = ρ₀ • inertiaTensor μ := by
  ext i j
  rw [inertiaTensor_apply, Matrix.smul_apply, inertiaTensor_apply,
    measureReal_smul_ofReal μ hρ.le, centerOfMass_smul_measure hρ, massAvg_smul_measure hρ,
    smul_eq_mul, mul_assoc]

/-- Angular momentum scales linearly under positive constant scaling of the measure. -/
theorem angularMomentum_smul_measure {μ : Measure Vec3} {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (v : Vec3 → Vec3) :
    angularMomentum (ENNReal.ofReal ρ₀ • μ) v = ρ₀ • angularMomentum μ v := by
  rw [angularMomentum_def, angularMomentum_def, measureReal_smul_ofReal μ hρ.le,
    centerOfMass_smul_measure hρ, meanVel_smul_measure hρ, massAvg_smul_measure hρ, mul_smul]

/-- Optimal rigid-body angular velocity is invariant under positive constant scaling of the
measure. -/
theorem optimalAngularVel_smul_measure {μ : Measure Vec3} {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (v : Vec3 → Vec3) :
    optimalAngularVel (ENNReal.ofReal ρ₀ • μ) v = optimalAngularVel μ v := by
  rw [optimalAngularVel_def, optimalAngularVel_def, inertiaTensor_smul_measure hρ,
    angularMomentum_smul_measure hρ, matrix_inv_smul hρ.ne', Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

/-- Closest rigid-body velocity field is invariant under positive constant scaling of the
measure. -/
theorem optimalRigidBodyVel_smul_measure {μ : Measure Vec3} {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (v : Vec3 → Vec3) :
    optimalRigidBodyVel (ENNReal.ofReal ρ₀ • μ) v = optimalRigidBodyVel μ v := by
  rw [optimalRigidBodyVel_def, optimalRigidBodyVel_def, centerOfMass_smul_measure hρ,
    meanVel_smul_measure hρ, optimalAngularVel_smul_measure hρ]

/-- Deformation velocity is invariant under positive constant scaling of the measure. -/
theorem deformationVel_smul_measure {μ : Measure Vec3} {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (v : Vec3 → Vec3) :
    deformationVel (ENNReal.ofReal ρ₀ • μ) v = deformationVel μ v := by
  ext x i
  rw [deformationVel_def, deformationVel_def, optimalRigidBodyVel_smul_measure hρ]

/-- For an incompressible fluid of positive constant density $\rho_0$ on `U`, the mass-normalized
$L^2$ objective coincides with the unit-density volume objective. -/
theorem massL2Sq_massMeasure_const_density (U : Set Vec3) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (f : Vec3 → Vec3) :
    massL2Sq (massMeasure U (fun _ ↦ ρ₀)) f = massL2Sq (massMeasure U (fun _ ↦ 1)) f := by
  rw [massMeasure_const_density U ρ₀, massL2Sq_smul_measure hρ]

/-- For an incompressible fluid of positive constant density $\rho_0$ on `U`, the deformation
velocity coincides with the unit-density volume-based deformation velocity. -/
theorem deformationVel_massMeasure_const_density (U : Set Vec3) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (v : Vec3 → Vec3) :
    deformationVel (massMeasure U (fun _ ↦ ρ₀)) v =
      deformationVel (massMeasure U (fun _ ↦ 1)) v := by
  rw [massMeasure_const_density U ρ₀, deformationVel_smul_measure hρ]

/-! ### 7. Joint non-degenerate 3D witness -/

/-- Unconditional non-degenerate 3D witness on $[-1, 1]^3$ with Lebesgue mass measure and a
smooth incompressible velocity field combining solid-body rotation with pure strain,
simultaneously satisfying every integrability, positive-definiteness, invertibility, and
non-vanishing hypothesis of the rigid-body decomposition. -/
theorem exists_nondegenerate_rigidBody_decomposition :
    ∃ (μ : Measure Vec3) (v : Vec3 → Vec3),
      0 < μ.real Set.univ ∧
      (inertiaTensor μ).PosDef ∧
      IsUnit (inertiaTensor μ) ∧
      Integrable id μ ∧
      Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ ∧
      Integrable v μ ∧
      Integrable (fun x : Vec3 ↦ v x ⬝ᵥ v x) μ ∧
      (∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ) ∧
      Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ ∧
      optimalAngularVel μ v ≠ 0 ∧
      deformationVel μ v ≠ 0 := by
  let U : Set Vec3 := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1
  let U₀ : Set Vec3 := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioo (-1 : ℝ) 1
  let μ : Measure Vec3 := volume.restrict U
  let v : Vec3 → Vec3 := fun x ↦ ![x 0 - x 1, x 0 + x 1, -2 * x 2]
  have hU_compact : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hU₀_open : IsOpen U₀ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU₀_sub : U₀ ⊆ U := fun x hx i hi ↦ Set.Ioo_subset_Icc_self (hx i hi)
  have hvolU : volume U = ENNReal.ofReal 8 := by
    rw [show U = Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1 from rfl,
      MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hM : 0 < μ.real Set.univ := by
    rw [Measure.real, Measure.restrict_apply_univ, hvolU, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hcont_v : Continuous v := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_apply 0).sub (continuous_apply 1)
    · exact (continuous_apply 0).add (continuous_apply 1)
    · exact continuous_const.mul (continuous_apply 2)
  have hx : Integrable id μ := continuous_id.continuousOn.integrableOn_compact hU_compact
  have hx2 : Integrable (fun x : Vec3 ↦ x ⬝ᵥ x) μ := by
    have hcont : Continuous (fun x : Vec3 ↦ x ⬝ᵥ x) := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((continuous_apply 0).mul (continuous_apply 0)).add
        ((continuous_apply 1).mul (continuous_apply 1))).add
        ((continuous_apply 2).mul (continuous_apply 2))
    exact hcont.continuousOn.integrableOn_compact hU_compact
  have hv : Integrable v μ := hcont_v.continuousOn.integrableOn_compact hU_compact
  have hv2 : Integrable (fun x : Vec3 ↦ v x ⬝ᵥ v x) μ := by
    have hcont : Continuous (fun x : Vec3 ↦ v x ⬝ᵥ v x) := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact ((((continuous_apply 0).comp hcont_v).mul ((continuous_apply 0).comp hcont_v)).add
        (((continuous_apply 1).comp hcont_v).mul ((continuous_apply 1).comp hcont_v))).add
        (((continuous_apply 2).comp hcont_v).mul ((continuous_apply 2).comp hcont_v))
    exact hcont.continuousOn.integrableOn_compact hU_compact
  have hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ :=
    integrable_inertiaIntegrand hM hx hx2
  have hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ :=
    integrable_cross_sub hM hx hx2 hv hv2
  have hPosDef : (inertiaTensor μ).PosDef := by
    refine inertiaTensor_posDef hM hInt fun ω hω ↦ ?_
    let S : Set Vec3 := {x | ω ⨯₃ (x - centerOfMass μ) ≠ 0}
    have hcont_c : Continuous (fun x : Vec3 ↦ ω ⨯₃ (x - centerOfMass μ)) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i <;> simp only [cross_apply, Pi.sub_apply]
      · exact (continuous_const.mul ((continuous_apply 2).sub continuous_const)).sub
          (continuous_const.mul ((continuous_apply 1).sub continuous_const))
      · exact (continuous_const.mul ((continuous_apply 0).sub continuous_const)).sub
          (continuous_const.mul ((continuous_apply 2).sub continuous_const))
      · exact (continuous_const.mul ((continuous_apply 1).sub continuous_const)).sub
          (continuous_const.mul ((continuous_apply 0).sub continuous_const))
    have hS_open : IsOpen S := isOpen_ne.preimage hcont_c
    have hne : (S ∩ U₀).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hall : ∀ x ∈ U₀, ω ⨯₃ (x - centerOfMass μ) = 0 := by
        intro x hxU
        by_contra hne0
        have hxSU : x ∈ S ∩ U₀ := ⟨hne0, hxU⟩
        rw [hempty] at hxSU
        exact hxSU
      have h0U : (0 : Vec3) ∈ U₀ := fun _ _ ↦ by norm_num
      have h1U : (![(1 / 2 : ℝ), 0, 0] : Vec3) ∈ U₀ := fun i _ ↦ by
        fin_cases i <;> norm_num
      have h2U : (![(0 : ℝ), 1 / 2, 0] : Vec3) ∈ U₀ := fun i _ ↦ by
        fin_cases i <;> norm_num
      have h0 := hall 0 h0U
      have h1 := hall ![1 / 2, 0, 0] h1U
      have h2 := hall ![0, 1 / 2, 0] h2U
      have hdiff1 : ω ⨯₃ (![(1 / 2 : ℝ), 0, 0] - 0) = 0 := by
        have hsub : (![(1 / 2 : ℝ), 0, 0] : Vec3) - 0 =
            (![(1 / 2 : ℝ), 0, 0] - centerOfMass μ) - (0 - centerOfMass μ) := by abel
        rw [hsub, map_sub, h1, h0, sub_self]
      have hdiff2 : ω ⨯₃ (![(0 : ℝ), 1 / 2, 0] - 0) = 0 := by
        have hsub : (![(0 : ℝ), 1 / 2, 0] : Vec3) - 0 =
            (![(0 : ℝ), 1 / 2, 0] - centerOfMass μ) - (0 - centerOfMass μ) := by abel
        rw [hsub, map_sub, h2, h0, sub_self]
      have hω0 : ω 0 = 0 := by
        have := congr_fun hdiff2 2
        simp [cross_apply] at this
        linarith
      have hω1 : ω 1 = 0 := by
        have := congr_fun hdiff1 2
        simp [cross_apply] at this
        linarith
      have hω2 : ω 2 = 0 := by
        have := congr_fun hdiff1 1
        simp [cross_apply] at this
        linarith
      apply hω
      ext i
      fin_cases i <;> assumption
    have hpos : volume (S ∩ U₀) ≠ 0 := (hS_open.inter hU₀_open).measure_ne_zero volume hne
    intro hzero
    apply hpos
    have hle : volume (S ∩ U₀) ≤ μ S := by
      rw [show μ S = volume (S ∩ U) from Measure.restrict_apply' hU_meas]
      exact measure_mono (Set.inter_subset_inter_right S hU₀_sub)
    rw [hzero, nonpos_iff_eq_zero] at hle
    exact hle
  have hInv : IsUnit (inertiaTensor μ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hPosDef.det_pos.ne'.isUnit
  have hU_neg : Neg.neg ⁻¹' U = U := by
    ext x
    simp only [U, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Pi.neg_apply]
    constructor <;> intro hx i <;> constructor <;> linarith [(hx i).1, (hx i).2]
  have hμ_neg : μ.map Neg.neg = μ := by
    calc
      μ.map Neg.neg = (volume.restrict (Neg.neg ⁻¹' U)).map Neg.neg := by rw [hU_neg]
      _ = (volume.map Neg.neg).restrict U := (Measure.restrict_map measurable_neg hU_meas).symm
      _ = volume.restrict U := by rw [Measure.map_neg_eq_self]
  have hOdd : ∀ f : Vec3 → Vec3, Integrable f μ → (∀ x, f (-x) = -f x) → ∫ x, f x ∂μ = 0 := by
    intro f hf hodd
    have h1 : ∫ x, f x ∂μ = ∫ x, f (-x) ∂μ := by
      conv_lhs => rw [← hμ_neg]
      exact integral_map measurable_neg.aemeasurable (by rw [hμ_neg]; exact hf.1)
    have h2 : ∫ x, f (-x) ∂μ = -∫ x, f x ∂μ := by
      simp_rw [hodd]
      exact integral_neg f
    have h3 : ∫ x, f x ∂μ = -∫ x, f x ∂μ := h1.trans h2
    ext i
    have hi := congr_fun h3 i
    simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hcm : centerOfMass μ = 0 := by
    rw [centerOfMass_def, massAvg_def, hOdd id hx (fun _ ↦ rfl), smul_zero]
  have hmv : meanVel μ v = 0 := by
    have hv_odd : ∀ x : Vec3, v (-x) = -v x := fun x ↦ by
      ext i
      fin_cases i <;> simp [v] <;> ring
    rw [meanVel_def, massAvg_def, hOdd v hv hv_odd, smul_zero]
  have hω_ne : optimalAngularVel μ v ≠ 0 := by
    intro hω0
    have hL0 : angularMomentum μ v = 0 := by
      rw [← inertiaTensor_mulVec_optimalAngularVel hInv v, hω0, Matrix.mulVec_zero]
    have hL_eq : angularMomentum μ v = ∫ x, x ⨯₃ v x ∂μ := by
      rw [angularMomentum_eq_integral hM, hcm, hmv]
      simp only [sub_zero]
    have hL2 : ∫ x, (x 0 ^ 2 + x 1 ^ 2) ∂μ = 0 := by
      have hcomp := congr_fun (hL_eq.symm.trans hL0) 2
      have hCrossInt' : Integrable (fun x : Vec3 ↦ x ⨯₃ v x) μ := by
        simpa [hcm, hmv] using hCrossInt
      have heval := eval_integral (integrable_pi_iff.mp hCrossInt') (i := (2 : Fin 3))
      rw [heval] at hcomp
      have hpt : (fun x : Vec3 ↦ (x ⨯₃ v x) 2) = fun x : Vec3 ↦ x 0 ^ 2 + x 1 ^ 2 := by
        ext x
        simp [cross_apply, v]
        ring
      rw [hpt] at hcomp
      exact hcomp
    have hcont_g : Continuous (fun x : Vec3 ↦ x 0 ^ 2 + x 1 ^ 2) :=
      ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
    have hint_g : Integrable (fun x : Vec3 ↦ x 0 ^ 2 + x 1 ^ 2) μ :=
      hcont_g.continuousOn.integrableOn_compact hU_compact
    have hpos_g : 0 < ∫ x, (x 0 ^ 2 + x 1 ^ 2) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ by positivity) hint_g]
      let T : Set Vec3 := {x | x 0 ^ 2 + x 1 ^ 2 ≠ 0}
      have hT_open : IsOpen T := isOpen_ne.preimage hcont_g
      have hT_ne : (T ∩ U₀).Nonempty := by
        refine ⟨![1 / 2, 0, 0], ?_, fun i _ ↦ by fin_cases i <;> norm_num⟩
        simp [T]
      have hT_pos : volume (T ∩ U₀) ≠ 0 :=
        (hT_open.inter hU₀_open).measure_ne_zero volume hT_ne
      refine pos_iff_ne_zero.mpr fun hzero ↦ hT_pos ?_
      have hle : volume (T ∩ U₀) ≤ μ (Function.support fun x : Vec3 ↦ x 0 ^ 2 + x 1 ^ 2) := by
        rw [show μ (Function.support fun x : Vec3 ↦ x 0 ^ 2 + x 1 ^ 2) =
            volume (T ∩ U) from Measure.restrict_apply' hU_meas]
        exact measure_mono (Set.inter_subset_inter_right T hU₀_sub)
      rw [hzero, nonpos_iff_eq_zero] at hle
      exact hle
    linarith
  have hvd_ne : deformationVel μ v ≠ 0 := by
    intro hvd0
    have hrb : ∀ x : Vec3, v x = optimalRigidBodyVel μ v x := fun x ↦ by
      have hx0 := congr_fun hvd0 x
      rw [deformationVel_def, Pi.zero_apply, sub_eq_zero] at hx0
      exact hx0
    have hkill : (v ![1, 0, 0] - v 0) ⬝ᵥ (![(1 : ℝ), 0, 0] - 0) = 0 := by
      rw [hrb ![1, 0, 0], hrb 0]
      simp [optimalRigidBodyVel_apply, hcm, hmv, dotProduct, Fin.sum_univ_three, cross_apply]
    have hval : (v ![1, 0, 0] - v 0) ⬝ᵥ (![(1 : ℝ), 0, 0] - 0) = 1 := by
      simp [v, dotProduct, Fin.sum_univ_three]
    linarith
  exact ⟨μ, v, hM, hPosDef, hInv, hx, hx2, hv, hv2, hInt, hCrossInt, hω_ne, hvd_ne⟩

end Papers.arxiv_2212_06617
