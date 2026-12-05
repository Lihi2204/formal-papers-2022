module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lingyue Shen, Ping Lin, Zhiliang Xu, Shixin Xu, "Thermodynamically Consistent Diffuse Interface
Model for Cell Adhesion and Aggregation", arXiv:2205.07190, https://arxiv.org/abs/2205.07190v1.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Vector and Tensor Calculus on Smooth Bounded Domains

This module builds the coordinate-free and tensor-field integration-by-parts identities on
smooth bounded domains $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) needed for the continuous and
time-discrete energy dissipation laws of the multi-vesicle diffuse-interface model:

1. **Outward normal, normal derivative, tangential projection, and surface gradient**:
   given a global smooth defining function $\rho$ for `Ω` (positive on `Ω`, zero on `frontier Ω`,
   unit gradient on `frontier Ω`), the outward unit normal is $\mathbf{n} = -\nabla \rho$.
   We define `outwardNormal`, `normalDeriv` ($\partial_{\mathbf{n}} \phi$), `tangentialPart`
   ($\mathbf{v}_\tau$), `surfaceGradient` ($\nabla_\Gamma \phi$), and `materialDerivBoundary`
   ($\dot{\phi}$), and restate Gauss–Green and Green's first and second identities in outward-normal
   sign convention.
2. **Velocity gradient, symmetric strain, matrix divergence, and Frobenius contraction**:
   `gradMat` ($\nabla \mathbf{v}$), `symmGradMat` ($\mathbf{D}(\mathbf{v})$), `matDiv`
   ($\nabla \cdot \mathbf{T}$), `matMulVec` ($\mathbf{T}\mathbf{v}$), `matContract`
   ($\mathbf{A} : \mathbf{B}$), and the matrix-divergence integration-by-parts theorem
   `integral_inner_matDiv_eq`.
3. **Diffuse surface projection and fluid identities**:
   `surfaceProj` ($\mathcal{P}(\nabla \phi)$), `surfaceDelta` ($\delta_\varepsilon(\phi)$),
   global smoothness of $\delta_\varepsilon(\phi)\mathcal{P}(\nabla \phi)$ without gradient
   nonvanishing assumptions, vanishing of the convective and pressure work integrals for
   incompressible no-penetration flows, weighted divergence-gradient integration by parts,
   and differentiation under the integral sign over bounded domains.

## Main declarations

* `Papers.arxiv_2205_07190.outwardNormal`, `Papers.arxiv_2205_07190.normalDeriv`,
  `Papers.arxiv_2205_07190.tangentialPart`, `Papers.arxiv_2205_07190.surfaceGradient`,
  `Papers.arxiv_2205_07190.materialDerivBoundary`.
* `Papers.arxiv_2205_07190.gaussGreen_outwardNormal`,
  `Papers.arxiv_2205_07190.greenFirstIdentity_outwardNormal`,
  `Papers.arxiv_2205_07190.greenSecondIdentity_outwardNormal`.
* `Papers.arxiv_2205_07190.gradMat`, `Papers.arxiv_2205_07190.symmGradMat`,
  `Papers.arxiv_2205_07190.matDiv`, `Papers.arxiv_2205_07190.matMulVec`,
  `Papers.arxiv_2205_07190.matContract`, `Papers.arxiv_2205_07190.integral_inner_matDiv_eq`.
* `Papers.arxiv_2205_07190.surfaceProj`, `Papers.arxiv_2205_07190.surfaceDelta`,
  `Papers.arxiv_2205_07190.surfaceDelta_smul_surfaceProj_eq`,
  `Papers.arxiv_2205_07190.isSymm_surfaceProj`.
* `Papers.arxiv_2205_07190.integral_convection_inner_self_eq_zero`,
  `Papers.arxiv_2205_07190.integral_inner_gradient_pressure_eq_zero`,
  `Papers.arxiv_2205_07190.integral_div_scalar_smul_gradient`,
  `Papers.arxiv_2205_07190.hasDerivAt_setIntegral_of_contDiff`.

## Source correspondence

Supports `main.tex` (`arXiv:2205.07190`), Section 2
(Theorem `\label{thm:edp}`, lines 515–613) and Section 3 (Lemmas `\label{lma:1}`,
`\label{lma:2}` and Theorem `\label{energyTh_dis}`, lines 621–745).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2205_07190

/-! ### Boundary Geometry and Outward-Normal Green Identities -/

section BoundaryGeometry

variable {d : ℕ}

/-- Outward unit normal vector $\mathbf{n} = -\nabla \rho$ associated with an inward-positive
defining function $\rho$. -/
def outwardNormal (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -gradient ρ x

/-- Unfolding lemma for `outwardNormal`. -/
theorem outwardNormal_def (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    outwardNormal ρ x = -gradient ρ x := rfl

/-- Outward normal derivative $\partial_{\mathbf{n}} \phi = \langle \nabla \phi, \mathbf{n} \rangle$
of a scalar field $\phi$. -/
def normalDeriv (ρ φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradient φ x, outwardNormal ρ x⟫_ℝ

/-- Unfolding lemma for `normalDeriv`. -/
theorem normalDeriv_def (ρ φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normalDeriv ρ φ x = ⟪gradient φ x, outwardNormal ρ x⟫_ℝ := rfl

/-- Tangential projection $\mathbf{v}_\tau = \mathbf{v} - \langle \mathbf{v}, \mathbf{n} \rangle
\mathbf{n}$ of a vector field $\mathbf{v}$. -/
def tangentialPart (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  v x - ⟪v x, outwardNormal ρ x⟫_ℝ • outwardNormal ρ x

/-- Unfolding lemma for `tangentialPart`. -/
theorem tangentialPart_def (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    tangentialPart ρ v x = v x - ⟪v x, outwardNormal ρ x⟫_ℝ • outwardNormal ρ x := rfl

/-- Surface gradient $\nabla_\Gamma \phi = \nabla \phi - (\partial_{\mathbf{n}} \phi) \mathbf{n}$
of a scalar field $\phi$. -/
def surfaceGradient (ρ φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient φ x - normalDeriv ρ φ x • outwardNormal ρ x

/-- Unfolding lemma for `surfaceGradient`. -/
theorem surfaceGradient_def (ρ φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    surfaceGradient ρ φ x = gradient φ x - normalDeriv ρ φ x • outwardNormal ρ x := rfl

/-- Boundary material derivative $\dot{\phi} = \phi_t + \mathbf{u} \cdot \nabla_\Gamma \phi$. -/
def materialDerivBoundary (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ_t φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ_t x + ⟪u x, surfaceGradient ρ φ x⟫_ℝ

/-- Unfolding lemma for `materialDerivBoundary`. -/
theorem materialDerivBoundary_def (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ_t φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    materialDerivBoundary ρ u φ_t φ x = φ_t x + ⟪u x, surfaceGradient ρ φ x⟫_ℝ := rfl

/-- If $\mathbf{v}(x) \cdot \mathbf{n}(x) = 0$, then $\mathbf{v}_\tau(x) = \mathbf{v}(x)$. -/
theorem tangentialPart_eq_self_of_inner_zero {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ⟪v x, outwardNormal ρ x⟫_ℝ = 0) :
    tangentialPart ρ v x = v x := by
  rw [tangentialPart_def, hv, zero_smul, sub_zero]

/-- If $\mathbf{v}(x) \cdot \mathbf{n}(x) = 0$, then
$\langle \mathbf{w}(x), \mathbf{v}(x) \rangle = \langle \mathbf{w}_\tau(x), \mathbf{v}(x) \rangle$.
-/
theorem inner_tangentialPart_eq_inner_of_normal_zero {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {w v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ⟪v x, outwardNormal ρ x⟫_ℝ = 0) :
    ⟪tangentialPart ρ w x, v x⟫_ℝ = ⟪w x, v x⟫_ℝ := by
  rw [tangentialPart_def, inner_sub_left, real_inner_smul_left,
    real_inner_comm (v x) (outwardNormal ρ x), hv, mul_zero, sub_zero]

/-- If $\mathbf{v}(x) \cdot \mathbf{n}(x) = 0$, then
$\langle \mathbf{v}(x), \nabla_\Gamma \phi(x) \rangle
= \langle \mathbf{v}(x), \nabla \phi(x) \rangle$. -/
theorem inner_surfaceGradient_eq_inner_of_normal_zero {ρ φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ⟪v x, outwardNormal ρ x⟫_ℝ = 0) :
    ⟪v x, surfaceGradient ρ φ x⟫_ℝ = ⟪v x, gradient φ x⟫_ℝ := by
  rw [surfaceGradient_def, inner_sub_right, real_inner_smul_right, hv, mul_zero, sub_zero]

/-- When $\|\mathbf{n}(x)\| = 1$, the tangential projection $\mathbf{v}_\tau(x)$ is orthogonal
to $\mathbf{n}(x)$. -/
theorem inner_tangentialPart_normal_eq_zero {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hn : ‖outwardNormal ρ x‖ = 1) :
    ⟪tangentialPart ρ v x, outwardNormal ρ x⟫_ℝ = 0 := by
  rw [tangentialPart_def, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]

/-- When $\|\mathbf{n}(x)\| = 1$, the surface gradient $\nabla_\Gamma \phi(x)$ is orthogonal
to $\mathbf{n}(x)$. -/
theorem inner_surfaceGradient_normal_eq_zero {ρ φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hn : ‖outwardNormal ρ x‖ = 1) :
    ⟪surfaceGradient ρ φ x, outwardNormal ρ x⟫_ℝ = 0 := by
  rw [surfaceGradient_def, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, normalDeriv_def, sub_self]

/-- Equivalence between the coordinate-free tangential generalized Navier slip condition and
testing against all tangent vectors $\mathbf{v} \perp \mathbf{n}(x)$. -/
theorem slipBC_iff_forall_orthogonal {N : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {l_s : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hn : ‖outwardNormal ρ x‖ = 1) :
    (-l_s⁻¹ • tangentialPart ρ u x =
      tangentialPart ρ w x - ∑ i : Fin N, L i x • surfaceGradient ρ (φ i) x) ↔
    (∀ v : EuclideanSpace ℝ (Fin d), ⟪v, outwardNormal ρ x⟫_ℝ = 0 →
      -l_s⁻¹ * ⟪u x, v⟫_ℝ =
        ⟪w x, v⟫_ℝ - ∑ i : Fin N, L i x * ⟪gradient (φ i) x, v⟫_ℝ) := by
  constructor
  · intro hslip v hv
    have hdot := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, v⟫_ℝ) hslip
    rw [real_inner_smul_left,
      show ⟪tangentialPart ρ u x, v⟫_ℝ = ⟪u x, v⟫_ℝ from
        inner_tangentialPart_eq_inner_of_normal_zero (v := fun _ ↦ v) hv,
      inner_sub_left,
      show ⟪tangentialPart ρ w x, v⟫_ℝ = ⟪w x, v⟫_ℝ from
        inner_tangentialPart_eq_inner_of_normal_zero (v := fun _ ↦ v) hv,
      sum_inner] at hdot
    refine hdot.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm,
      show ⟪v, surfaceGradient ρ (φ i) x⟫_ℝ = ⟪v, gradient (φ i) x⟫_ℝ from
        inner_surfaceGradient_eq_inner_of_normal_zero (v := fun _ ↦ v) hv,
      real_inner_comm]
  · intro hforall
    let z : EuclideanSpace ℝ (Fin d) :=
      (-l_s⁻¹ • tangentialPart ρ u x) -
        (tangentialPart ρ w x - ∑ i : Fin N, L i x • surfaceGradient ρ (φ i) x)
    have hz_orth : ⟪z, outwardNormal ρ x⟫_ℝ = 0 := by
      simp only [z, inner_sub_left, real_inner_smul_left, sum_inner,
        inner_tangentialPart_normal_eq_zero hn,
        inner_surfaceGradient_normal_eq_zero hn, mul_zero, Finset.sum_const_zero, sub_zero]
    have hzv := hforall z hz_orth
    have hz_self : ⟪z, z⟫_ℝ = 0 := by
      have h1 : ⟪z, z⟫_ℝ =
          -l_s⁻¹ * ⟪u x, z⟫_ℝ -
            (⟪w x, z⟫_ℝ - ∑ i : Fin N, L i x * ⟪gradient (φ i) x, z⟫_ℝ) := by
        calc ⟪z, z⟫_ℝ
            = ⟪(-l_s⁻¹ • tangentialPart ρ u x) -
                (tangentialPart ρ w x - ∑ i : Fin N, L i x • surfaceGradient ρ (φ i) x), z⟫_ℝ :=
              rfl
          _ = -l_s⁻¹ * ⟪tangentialPart ρ u x, z⟫_ℝ -
                (⟪tangentialPart ρ w x, z⟫_ℝ -
                  ∑ i : Fin N, L i x * ⟪surfaceGradient ρ (φ i) x, z⟫_ℝ) := by
              simp only [inner_sub_left, real_inner_smul_left, sum_inner]
          _ = -l_s⁻¹ * ⟪u x, z⟫_ℝ -
                (⟪w x, z⟫_ℝ - ∑ i : Fin N, L i x * ⟪gradient (φ i) x, z⟫_ℝ) := by
              rw [show ⟪tangentialPart ρ u x, z⟫_ℝ = ⟪u x, z⟫_ℝ from
                    inner_tangentialPart_eq_inner_of_normal_zero (v := fun _ ↦ z) hz_orth,
                show ⟪tangentialPart ρ w x, z⟫_ℝ = ⟪w x, z⟫_ℝ from
                    inner_tangentialPart_eq_inner_of_normal_zero (v := fun _ ↦ z) hz_orth]
              congr 2
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm,
                show ⟪z, surfaceGradient ρ (φ i) x⟫_ℝ = ⟪z, gradient (φ i) x⟫_ℝ from
                  inner_surfaceGradient_eq_inner_of_normal_zero (v := fun _ ↦ z) hz_orth,
                real_inner_comm]
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz_self)

/-- Slip boundary work identity: under no-penetration $\mathbf{u} \cdot \mathbf{n} = 0$ and the
generalized Navier boundary condition,
$\langle \mathbf{w}, \mathbf{u} \rangle = -l_s^{-1} \|\mathbf{u}_\tau\|^2
+ \sum_i L_i \langle \mathbf{u}, \nabla_\Gamma \phi_i \rangle$. -/
theorem inner_slipBC_self {N : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {l_s : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ⟪u x, outwardNormal ρ x⟫_ℝ = 0)
    (hslip : -l_s⁻¹ • tangentialPart ρ u x =
      tangentialPart ρ w x - ∑ i : Fin N, L i x • surfaceGradient ρ (φ i) x) :
    ⟪w x, u x⟫_ℝ =
      -l_s⁻¹ * ‖tangentialPart ρ u x‖ ^ 2 +
        ∑ i : Fin N, L i x * ⟪u x, surfaceGradient ρ (φ i) x⟫_ℝ := by
  have hw_eq : tangentialPart ρ w x =
      -l_s⁻¹ • tangentialPart ρ u x + ∑ i : Fin N, L i x • surfaceGradient ρ (φ i) x :=
    (eq_add_of_sub_eq hslip.symm)
  calc ⟪w x, u x⟫_ℝ
      = ⟪tangentialPart ρ w x, u x⟫_ℝ :=
        (inner_tangentialPart_eq_inner_of_normal_zero hu).symm
    _ = ⟪-l_s⁻¹ • tangentialPart ρ u x +
          ∑ i : Fin N, L i x • surfaceGradient ρ (φ i) x, u x⟫_ℝ := by
        rw [hw_eq]
    _ = -l_s⁻¹ * ‖tangentialPart ρ u x‖ ^ 2 +
          ∑ i : Fin N, L i x * ⟪u x, surfaceGradient ρ (φ i) x⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left, sum_inner,
          tangentialPart_eq_self_of_inner_zero hu, real_inner_self_eq_norm_sq]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left, real_inner_comm (surfaceGradient ρ (φ i) x) (u x)]

/-- Normal derivative of a sum of differentiable scalar functions. -/
theorem normalDeriv_add {ρ φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    normalDeriv ρ (fun y ↦ φ y + ψ y) x = normalDeriv ρ φ x + normalDeriv ρ ψ x := by
  rw [normalDeriv_def, normalDeriv_def, normalDeriv_def]
  have h1 : HasGradientAt (fun y ↦ φ y + ψ y) (gradient φ x + gradient ψ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.mp hφ.hasGradientAt).fun_add
      (hasGradientAt_iff_hasFDerivAt.mp hψ.hasGradientAt)
  rw [h1.gradient, inner_add_left]

/-- Normal derivative of a scalar multiple of a differentiable scalar function. -/
theorem normalDeriv_const_mul {ρ φ : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    normalDeriv ρ (fun y ↦ c * φ y) x = c * normalDeriv ρ φ x := by
  rw [normalDeriv_def, normalDeriv_def]
  have h1 : HasGradientAt (fun y ↦ c * φ y) (c • gradient φ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.mp hφ.hasGradientAt).const_mul c
  rw [h1.gradient, real_inner_smul_left]

/-- Gauss–Green divergence theorem with outward unit normal $\mathbf{n} = -\nabla \rho$. -/
theorem gaussGreen_outwardNormal (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    ∫ x in Ω, TauCeti.PDE.divVec F x =
      ∫ x, ⟪F x, outwardNormal ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  rw [TauCeti.PDE.gaussGreen_smoothDomain hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [outwardNormal_def, inner_neg_right]

/-- Green's first identity with outward unit normal $\mathbf{n} = -\nabla \rho$:
$\int_\Omega (\Delta u) v = -\int_\Omega \langle \nabla u, \nabla v \rangle
+ \int_{\partial \Omega} v\,\partial_{\mathbf{n}} u\,ds$. -/
theorem greenFirstIdentity_outwardNormal (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in Ω, Laplacian.laplacian u x * v x =
      -(∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) +
        ∫ x, v x * normalDeriv ρ u x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  rw [TauCeti.PDE.greenFirstIdentity hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu hv,
    sub_eq_add_neg, ← integral_neg (f := fun x ↦ v x * ⟪gradient u x, gradient ρ x⟫_ℝ)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [normalDeriv_def, outwardNormal_def, inner_neg_right, mul_neg]

/-- Green's second identity with outward unit normal $\mathbf{n} = -\nabla \rho$:
$\int_\Omega (v\,\Delta u - u\,\Delta v)
= \int_{\partial \Omega} (v\,\partial_{\mathbf{n}} u - u\,\partial_{\mathbf{n}} v)\,ds$. -/
theorem greenSecondIdentity_outwardNormal (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x in Ω, (Laplacian.laplacian u x * v x - Laplacian.laplacian v x * u x) =
      ∫ x, (v x * normalDeriv ρ u x - u x * normalDeriv ρ v x)
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have h1 := greenFirstIdentity_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu
    (hv.of_le (by norm_num))
  have h2 := greenFirstIdentity_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hv
    (hu.of_le (by norm_num))
  have hint1 : IntegrableOn (fun x ↦ Laplacian.laplacian u x * v x) Ω :=
    ((hu.continuous_laplacian.mul hv.continuous).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ Laplacian.laplacian v x * u x) Ω :=
    ((hv.continuous_laplacian.mul hu.continuous).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    TauCeti.PDE.isFiniteMeasure_surfaceMeasure hd hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hgrad_cont : ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 1 w →
      Continuous (gradient w) := fun hw ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hw.continuous_fderiv (by simp))
  have hout_cont : Continuous (outwardNormal ρ) := (hgrad_cont (hρ_cd.of_le (by simp))).neg
  have hsurf_int : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f →
      Integrable f (TauCeti.PDE.surfaceMeasure Ω) := fun {f} hf ↦ by
    obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    exact hC x hx
  have hs1 : Integrable (fun x ↦ v x * normalDeriv ρ u x) (TauCeti.PDE.surfaceMeasure Ω) :=
    hsurf_int (hv.continuous.mul ((hgrad_cont (hu.of_le (by norm_num))).inner hout_cont))
  have hs2 : Integrable (fun x ↦ u x * normalDeriv ρ v x) (TauCeti.PDE.surfaceMeasure Ω) :=
    hsurf_int (hu.continuous.mul ((hgrad_cont (hv.of_le (by norm_num))).inner hout_cont))
  have hsymm : (∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) =
      ∫ x in Ω, ⟪gradient v x, gradient u x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
  rw [integral_sub hint1 hint2, integral_sub hs1 hs2, h1, h2, hsymm]
  ring

/-- Integration by parts for $\nabla \cdot (a \nabla \lambda)$ tested against a $C^1$ scalar
function $\psi$:
$\int_\Omega \nabla \cdot (a \nabla \lambda)\,\psi
= -\int_\Omega a \langle \nabla \lambda, \nabla \psi \rangle
+ \int_{\partial \Omega} \psi\, a\, \partial_{\mathbf{n}} \lambda\,ds$. -/
theorem integral_div_scalar_smul_gradient (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {a lam ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : ContDiff ℝ 1 a) (hlam : ContDiff ℝ 2 lam) (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ a y • gradient lam y) x * ψ x =
      -(∫ x in Ω, a x * ⟪gradient lam x, gradient ψ x⟫_ℝ) +
        ∫ x, ψ x * a x * normalDeriv ρ lam x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have hgrad_lam : ContDiff ℝ 1 (gradient lam) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hlam.fderiv_right (m := 1) (by norm_num))
  have hG : ContDiff ℝ 1 (fun y ↦ a y • gradient lam y) := ha.smul hgrad_lam
  have hF : ContDiff ℝ 1 (fun y ↦ ψ y • (a y • gradient lam y)) := hψ.smul hG
  have hgg := gaussGreen_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF
  have hdiv : ∀ x, TauCeti.PDE.divVec (fun y ↦ ψ y • (a y • gradient lam y)) x =
      a x * ⟪gradient lam x, gradient ψ x⟫_ℝ +
        TauCeti.PDE.divVec (fun y ↦ a y • gradient lam y) x * ψ x := fun x ↦ by
    rw [TauCeti.PDE.divVec_smul_fun (hψ.differentiable (by simp) x) (hG.differentiable (by simp) x),
      real_inner_smul_right, real_inner_comm (gradient ψ x), mul_comm (ψ x)]
  have hgrad_ψ_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hψ.continuous_fderiv (by simp))
  have hint1 : IntegrableOn (fun x ↦ a x * ⟪gradient lam x, gradient ψ x⟫_ℝ) Ω :=
    ((ha.continuous.mul (hgrad_lam.continuous.inner hgrad_ψ_cont)).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hint2 : IntegrableOn
      (fun x ↦ TauCeti.PDE.divVec (fun y ↦ a y • gradient lam y) x * ψ x) Ω :=
    (((TauCeti.PDE.continuous_divVec hG).mul hψ.continuous).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  simp_rw [hdiv] at hgg
  rw [integral_add hint1 hint2] at hgg
  have hsurf : (∫ x, ⟪ψ x • (a x • gradient lam x), outwardNormal ρ x⟫_ℝ
      ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x, ψ x * a x * normalDeriv ρ lam x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_left, real_inner_smul_left, normalDeriv_def, mul_assoc]
  rw [hsurf] at hgg
  linarith

end BoundaryGeometry

/-! ### Tensor Calculus, Symmetric Strain, and Matrix Divergence Integration by Parts -/

section TensorCalculus

variable {d : ℕ}

/-- Jacobian matrix $(\nabla \mathbf{v}(x))_{ij} = \partial_j v_i(x)$ of a vector field
$\mathbf{v} : \mathbb{R}^d \to \mathbb{R}^d$. -/
def gradMat (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1)

/-- Unfolding lemma for `gradMat`. -/
theorem gradMat_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    gradMat v x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1) :=
  rfl

@[simp, grind =]
theorem gradMat_apply (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    gradMat v x i j = fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1) := rfl

/-- Symmetric strain-rate tensor $\mathbf{D}(\mathbf{v}) = \frac{1}{2}(\nabla \mathbf{v} +
(\nabla \mathbf{v})^{\mathsf{T}})$. -/
def symmGradMat (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (gradMat v x + (gradMat v x)ᵀ)

/-- Unfolding lemma for `symmGradMat`. -/
theorem symmGradMat_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    symmGradMat v x = (1 / 2 : ℝ) • (gradMat v x + (gradMat v x)ᵀ) := rfl

@[simp, grind =]
theorem symmGradMat_apply (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    symmGradMat v x i j = (1 / 2 : ℝ) * (gradMat v x i j + gradMat v x j i) := rfl

/-- The symmetric strain-rate tensor is symmetric. -/
theorem isSymm_symmGradMat (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (symmGradMat v x).IsSymm := by
  ext i j
  simp [add_comm]

/-- Row-wise divergence $(\nabla \cdot \mathbf{T}(x))_i = \sum_j \partial_j T_{ij}(x)$ of a
matrix field $\mathbf{T} : \mathbb{R}^d \to M_d(\mathbb{R})$. -/
def matDiv (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1)

/-- Unfolding lemma for `matDiv`. -/
theorem matDiv_def (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matDiv T x =
      WithLp.toLp 2 fun i ↦
        ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1) := rfl

@[simp, grind =]
theorem matDiv_apply (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matDiv T x i = ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1) := rfl

/-- Matrix-vector product $\mathbf{A} \mathbf{v}$ on `EuclideanSpace ℝ (Fin d)`. -/
def matMulVec (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A *ᵥ v.ofLp)

/-- Unfolding lemma for `matMulVec`. -/
theorem matMulVec_def (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    matMulVec A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl

@[simp, grind =]
theorem matMulVec_apply (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matMulVec A v i = ∑ j : Fin d, A i j * v j := rfl

/-- Frobenius double contraction $\mathbf{A} : \mathbf{B} = \sum_{i,j} A_{ij} B_{ij}$. -/
def matContract (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

/-- Unfolding lemma for `matContract`. -/
theorem matContract_def (A B : Matrix (Fin d) (Fin d) ℝ) :
    matContract A B = ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := rfl

/-- Symmetry of the Frobenius double contraction. -/
theorem matContract_comm (A B : Matrix (Fin d) (Fin d) ℝ) :
    matContract A B = matContract B A := by
  simp only [matContract_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Nonnegativity of the self-contraction $\mathbf{A} : \mathbf{A} \ge 0$. -/
theorem matContract_self_nonneg (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ matContract A A := by
  rw [matContract_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-- Left scalar linearity of `matContract`. -/
@[simp, grind =]
theorem matContract_smul_left (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    matContract (c • A) B = c * matContract A B := by
  simp only [matContract_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Contraction of a symmetric matrix $\mathbf{A}$ with $\nabla \mathbf{v}$ equals its contraction
with the symmetric part $\mathbf{D}(\mathbf{v})$. -/
theorem matContract_gradMat_eq_symmGradMat {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    matContract A (gradMat v x) = matContract A (symmGradMat v x) := by
  simp only [matContract_def, symmGradMat_apply]
  have hswap : (∑ i : Fin d, ∑ j : Fin d, A i j * gradMat v x j i) =
      ∑ i : Fin d, ∑ j : Fin d, A i j * gradMat v x i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hA.eq
    rw [hij]
  have hsplit : (∑ i : Fin d, ∑ j : Fin d,
      A i j * ((1 / 2 : ℝ) * (gradMat v x i j + gradMat v x j i))) =
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, A i j * gradMat v x i j) +
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, A i j * gradMat v x j i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hswap]
  ring

/-- Viscous contraction identity: $(2\eta \mathbf{D}(\mathbf{v})) : \nabla \mathbf{v}
= 2\eta (\mathbf{D}(\mathbf{v}) : \mathbf{D}(\mathbf{v}))$. -/
theorem matContract_viscous_gradMat (η : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    matContract ((2 * η) • symmGradMat v x) (gradMat v x) =
      2 * η * matContract (symmGradMat v x) (symmGradMat v x) := by
  rw [matContract_smul_left, matContract_gradMat_eq_symmGradMat (isSymm_symmGradMat v x)]

/-- Smoothness of the symmetric strain-rate tensor for a $C^2$ velocity field. -/
theorem contDiff_symmGradMat_entry {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ 2 v) (i j : Fin d) :
    ContDiff ℝ 1 (fun x ↦ symmGradMat v x i j) := by
  have hcomp : ∀ k l : Fin d,
      ContDiff ℝ 1 (fun x ↦ fderiv ℝ (fun y ↦ v y k) x (EuclideanSpace.single l 1)) := fun k l ↦ by
    have hvk : ContDiff ℝ 2 (fun y ↦ v y k) :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hv
    exact (hvk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact contDiff_const.mul ((hcomp i j).add (hcomp j i))

/-- Smoothness of the entries of the viscous stress tensor $2\eta(x) \mathbf{D}(\mathbf{v})(x)$
for $C^1$ viscosity $\eta$ and $C^2$ velocity field $\mathbf{v}$. -/
theorem contDiff_viscousStress_entry {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hη : ContDiff ℝ 1 η) (hv : ContDiff ℝ 2 v) (i j : Fin d) :
    ContDiff ℝ 1 (fun x ↦ ((2 * η x) • symmGradMat v x) i j) :=
  (contDiff_const.mul hη).mul (contDiff_symmGradMat_entry hv i j)

/-- Integration by parts for matrix divergence:
$\int_\Omega \langle \nabla \cdot \mathbf{T}, \mathbf{v} \rangle
= -\int_\Omega \mathbf{T} : \nabla \mathbf{v}
+ \int_{\partial \Omega} \langle \mathbf{T}\mathbf{n}, \mathbf{v} \rangle\,ds$. -/
theorem integral_inner_matDiv_eq (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ T x i j)) (hv : ContDiff ℝ 1 v) :
    ∫ x in Ω, ⟪matDiv T x, v x⟫_ℝ =
      -(∫ x in Ω, matContract (T x) (gradMat v x)) +
        ∫ x, ⟪matMulVec (T x) (outwardNormal ρ x), v x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 fun j ↦ ∑ i : Fin d, T x i j * v x i
  have hv_comp : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ v x i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hv
  have hF_cd : ContDiff ℝ 1 F := by
    have hcoord : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
        fun j : Fin d ↦ ∑ i : Fin d, T x i j * v x i) :=
      contDiff_pi.mpr fun j ↦ ContDiff.sum fun i _ ↦ (hT i j).mul (hv_comp i)
    exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.symm.contDiff.comp hcoord
  have hgg := gaussGreen_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
  have hdiv_eq : ∀ x, TauCeti.PDE.divVec F x =
      ⟪matDiv T x, v x⟫_ℝ + matContract (T x) (gradMat v x) := fun x ↦ by
    rw [TauCeti.PDE.divVec_eq_sum_single (hF_cd.differentiable (by simp) x)]
    have hterm : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) =
          ∑ i : Fin d,
            (fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1) * v x i +
              T x i j * fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1)) := fun j ↦ by
      have hsum_fd : HasFDerivAt (fun y ↦ ∑ i : Fin d, T y i j * v y i)
          (∑ i : Fin d,
            (v x i • fderiv ℝ (fun y ↦ T y i j) x +
              T x i j • fderiv ℝ (fun y ↦ v y i) x)) x := by
        refine HasFDerivAt.fun_sum fun i _ ↦ ?_
        have h1 := ((hT i j).differentiable (by simp) x).hasFDerivAt
        have h2 := ((hv_comp i).differentiable (by simp) x).hasFDerivAt
        simpa only [add_comm] using h1.fun_mul h2
      have hFj : (fun y ↦ F y j) = fun y ↦ ∑ i : Fin d, T y i j * v y i := rfl
      rw [hFj, hsum_fd.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j i ↦ T x i j * _)]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [star_trivial, matDiv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcont_matDiv : Continuous (fun x ↦ ⟪matDiv T x, v x⟫_ℝ) := by
    have hinner : (fun x ↦ ⟪matDiv T x, v x⟫_ℝ) =
        fun x ↦ ∑ i : Fin d, v x i *
          ∑ j : Fin d, fderiv ℝ (fun y ↦ T y i j) x (EuclideanSpace.single j 1) := by
      ext x
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [star_trivial, matDiv_apply]
    rw [hinner]
    exact continuous_finsetSum _ fun i _ ↦ (hv_comp i).continuous.mul
      (continuous_finsetSum _ fun j _ ↦
        ((hT i j).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcont_contract : Continuous (fun x ↦ matContract (T x) (gradMat v x)) := by
    simp_rw [matContract_def, gradMat_apply]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hT i j).continuous.mul (((hv_comp i).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hint1 : IntegrableOn (fun x ↦ ⟪matDiv T x, v x⟫_ℝ) Ω :=
    (hcont_matDiv.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ matContract (T x) (gradMat v x)) Ω :=
    (hcont_contract.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  simp_rw [hdiv_eq] at hgg
  rw [integral_add hint1 hint2] at hgg
  have hsurf_eq : (∫ x, ⟪F x, outwardNormal ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x, ⟪matMulVec (T x) (outwardNormal ρ x), v x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, F, matMulVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsurf_eq] at hgg
  linarith

end TensorCalculus

/-! ### Diffuse Surface Projection and Incompressible Flow Work Identities -/

section SurfaceAndFluid

variable {d : ℕ}

/-- Tangent-plane projection tensor $\mathcal{P}(\mathbf{w}) = I - \frac{\mathbf{w} \otimes
\mathbf{w}}{\|\mathbf{w}\|^2}$ (defaulting to $I$ at $\mathbf{w} = 0$). -/
def surfaceProj (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 - if w = 0 then 0 else (‖w‖ ^ 2)⁻¹ • Matrix.of fun i j ↦ w i * w j

/-- Unfolding lemma for `surfaceProj`. -/
theorem surfaceProj_def (w : EuclideanSpace ℝ (Fin d)) :
    surfaceProj w = 1 - if w = 0 then 0 else (‖w‖ ^ 2)⁻¹ • Matrix.of fun i j ↦ w i * w j := rfl

/-- The surface projection tensor is symmetric everywhere. -/
theorem isSymm_surfaceProj (w : EuclideanSpace ℝ (Fin d)) : (surfaceProj w).IsSymm := by
  ext i j
  rw [surfaceProj_def]
  by_cases hw : w = 0
  · simp [hw, Matrix.one_apply, eq_comm]
  · simp [hw, Matrix.one_apply, eq_comm, mul_comm]

/-- Diffuse surface delta function $\delta_\varepsilon(\phi)(x) = \frac{1}{2}\varepsilon^2
\|\nabla \phi(x)\|^2$. -/
def surfaceDelta (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ε ^ 2 * ‖gradient φ x‖ ^ 2

/-- Unfolding lemma for `surfaceDelta`. -/
theorem surfaceDelta_def (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    surfaceDelta ε φ x = (1 / 2 : ℝ) * ε ^ 2 * ‖gradient φ x‖ ^ 2 := rfl

/-- Nonsingular identity for the product $\delta_\varepsilon(\phi) \mathcal{P}(\nabla \phi)$:
the factor $\|\nabla \phi\|^2$ cancels the denominator at every point, including critical points
where $\nabla \phi(x) = 0$. -/
theorem surfaceDelta_smul_surfaceProj_eq (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    surfaceDelta ε φ x • surfaceProj (gradient φ x) =
      ((1 / 2 : ℝ) * ε ^ 2) •
        (‖gradient φ x‖ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) -
          Matrix.of fun i j ↦ gradient φ x i * gradient φ x j) := by
  ext i j
  rw [surfaceDelta_def, surfaceProj_def]
  by_cases hg : gradient φ x = 0
  · simp [hg]
  · have hnorm_sq : ‖gradient φ x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    simp only [hg, ↓reduceIte, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    field_simp [hnorm_sq]

/-- Smoothness of the entries of $\lambda \delta_\varepsilon(\phi) \mathcal{P}(\nabla \phi)$
for $C^1$ multiplier $\lambda$ and $C^2$ phase field $\phi$. -/
theorem contDiff_surfaceTensionTensor_entry (ε : ℝ)
    {lam φ : EuclideanSpace ℝ (Fin d) → ℝ} (hlam : ContDiff ℝ 1 lam) (hφ : ContDiff ℝ 2 φ)
    (i j : Fin d) :
    ContDiff ℝ 1 (fun x ↦ (lam x • (surfaceDelta ε φ x • surfaceProj (gradient φ x))) i j) := by
  have hgrad : ContDiff ℝ 1 (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hφ.fderiv_right (m := 1) (by norm_num))
  have hgrad_comp : ∀ k : Fin d, ContDiff ℝ 1 (fun x ↦ gradient φ x k) := fun k ↦
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hgrad
  have hnorm_sq : ContDiff ℝ 1 (fun x ↦ ‖gradient φ x‖ ^ 2) := by
    have heq : (fun x ↦ ‖gradient φ x‖ ^ 2) = fun x ↦ ⟪gradient φ x, gradient φ x⟫_ℝ := by
      ext x; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact hgrad.inner ℝ hgrad
  have heq : (fun x ↦ (lam x • (surfaceDelta ε φ x • surfaceProj (gradient φ x))) i j) =
      fun x ↦ lam x * (((1 / 2 : ℝ) * ε ^ 2) *
        (‖gradient φ x‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j -
          gradient φ x i * gradient φ x j)) := by
    ext x
    rw [Matrix.smul_apply, smul_eq_mul, surfaceDelta_smul_surfaceProj_eq]
    simp
  rw [heq]
  exact hlam.mul (contDiff_const.mul
    ((hnorm_sq.mul contDiff_const).sub ((hgrad_comp i).mul (hgrad_comp j))))

/-- For an incompressible $C^1$ velocity field $\mathbf{u}$ satisfying $\mathbf{u} \cdot
\mathbf{n} = 0$ on $\partial \Omega$, the convective work integral vanishes:
$\int_\Omega \langle (\mathbf{u} \cdot \nabla) \mathbf{u}, \mathbf{u} \rangle = 0$. -/
theorem integral_convection_inner_self_eq_zero (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u)
    (hdiv : ∀ x ∈ Ω, TauCeti.PDE.divVec u x = 0)
    (hbd : ∀ x ∈ frontier Ω, ⟪u x, outwardNormal ρ x⟫_ℝ = 0) :
    ∫ x in Ω, ⟪TauCeti.PDE.directionalConvection u u x, u x⟫_ℝ = 0 := by
  let e : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖u x‖ ^ 2
  have he_eq : e = fun x ↦ (1 / 2 : ℝ) * ⟪u x, u x⟫_ℝ := by
    ext x; simp [e]
  have he_cd : ContDiff ℝ 1 e := by
    rw [he_eq]; exact contDiff_const.mul (hu.inner ℝ hu)
  have hF_cd : ContDiff ℝ 1 (fun x ↦ e x • u x) := he_cd.smul hu
  have hgg := gaussGreen_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
  have hgrad_e : ∀ x, ⟪gradient e x, u x⟫_ℝ =
      ⟪TauCeti.PDE.directionalConvection u u x, u x⟫_ℝ := fun x ↦ by
    have hfd_inner : HasFDerivAt (fun y ↦ ⟪u y, u y⟫_ℝ)
        (InnerProductSpace.toDual ℝ _ (u x) ∘L fderiv ℝ u x +
          InnerProductSpace.toDual ℝ _ (u x) ∘L fderiv ℝ u x) x := by
      have hu_at := (hu.differentiable (by simp) x).hasFDerivAt
      have h := hu_at.inner ℝ hu_at
      refine h.congr_fderiv ?_
      ext v
      simp [real_inner_comm]
    have hfd_e : HasFDerivAt e
        ((1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ _ (u x) ∘L fderiv ℝ u x +
          InnerProductSpace.toDual ℝ _ (u x) ∘L fderiv ℝ u x)) x := by
      rw [he_eq]
      exact hfd_inner.const_mul (1 / 2 : ℝ)
    have h1 : ⟪gradient e x, u x⟫_ℝ = fderiv ℝ e x (u x) := by
      have hge := (hasGradientAt_iff_hasFDerivAt.mp
        (he_cd.differentiable (by simp) x).hasGradientAt).fderiv
      rw [hge, InnerProductSpace.toDual_apply_apply]
    rw [h1, hfd_e.fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      TauCeti.PDE.directionalConvection_apply, real_inner_comm (u x)]
    ring
  have hvol : ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ e y • u y) x =
      ∫ x in Ω, ⟪TauCeti.PDE.directionalConvection u u x, u x⟫_ℝ := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    rw [TauCeti.PDE.divVec_smul_fun (he_cd.differentiable (by simp) x)
      (hu.differentiable (by simp) x), hdiv x hx, mul_zero, add_zero, hgrad_e x]
  have hsurf : ∫ x, ⟪e x • u x, outwardNormal ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    change ⟪e x • u x, outwardNormal ρ x⟫_ℝ = 0
    rw [real_inner_smul_left, hbd x hx, mul_zero]
  rw [hvol, hsurf] at hgg
  exact hgg

/-- For an incompressible $C^1$ velocity field $\mathbf{u}$ satisfying $\mathbf{u} \cdot
\mathbf{n} = 0$ on $\partial \Omega$ and any $C^1$ scalar pressure $P$,
$\int_\Omega \langle \nabla P, \mathbf{u} \rangle = 0$. -/
theorem integral_inner_gradient_pressure_eq_zero (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {P : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hP : ContDiff ℝ 1 P) (hu : ContDiff ℝ 1 u)
    (hdiv : ∀ x ∈ Ω, TauCeti.PDE.divVec u x = 0)
    (hbd : ∀ x ∈ frontier Ω, ⟪u x, outwardNormal ρ x⟫_ℝ = 0) :
    ∫ x in Ω, ⟪gradient P x, u x⟫_ℝ = 0 := by
  have hF_cd : ContDiff ℝ 1 (fun y ↦ P y • u y) := hP.smul hu
  have hgg := gaussGreen_outwardNormal hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm hF_cd
  have hvol : ∫ x in Ω, TauCeti.PDE.divVec (fun y ↦ P y • u y) x =
      ∫ x in Ω, ⟪gradient P x, u x⟫_ℝ := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    rw [TauCeti.PDE.divVec_smul_fun (hP.differentiable (by simp) x)
      (hu.differentiable (by simp) x), hdiv x hx, mul_zero, add_zero]
  have hsurf : ∫ x, ⟪P x • u x, outwardNormal ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    change ⟪P x • u x, outwardNormal ρ x⟫_ℝ = 0
    rw [real_inner_smul_left, hbd x hx, mul_zero]
  rw [hvol, hsurf] at hgg
  exact hgg

end SurfaceAndFluid

/-! ### Differentiation Under the Integral Sign on Smooth Bounded Domains -/

section ParametricIntegral

variable {d : ℕ}

/-- Differentiation under the integral sign over a bounded measurable domain $\Omega \subset
\mathbb{R}^d$ for a jointly $C^1$ integrand $F : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$:
$\frac{d}{dt} \int_\Omega F(t, x)\,dx = \int_\Omega \partial_t F(t, x)\,dx$. -/
theorem hasDerivAt_setIntegral_of_contDiff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in Ω, F t x)
      (∫ x in Ω, deriv (fun s ↦ F s x) t₀) t₀ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  have hμ_fin : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ_bdd.measure_lt_top⟩
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Metric.closedBall t₀ 1 ×ˢ closure Ω
  have hK_cpt : IsCompact K := (isCompact_closedBall t₀ 1).prod hΩ_bdd.isCompact_closure
  let dF : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ fderiv ℝ (Function.uncurry F) p (1, 0)
  have hdF_cont : Continuous dF :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn hdF_cont.continuousOn
  have hderiv_eq : ∀ t x, HasDerivAt (fun s ↦ F s x) (dF (t, x)) t := fun t x ↦ by
    have hcomp : HasFDerivAt (fun s : ℝ ↦ (s, x))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d))) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    have h1 := ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp t hcomp).hasDerivAt
    have hfun : (Function.uncurry F ∘ fun s : ℝ ↦ (s, x)) = fun s ↦ F s x := rfl
    rw [hfun] at h1
    simpa [dF] using h1
  have hbound : ∀ t ∈ Metric.ball t₀ 1, ∀ x ∈ Ω, ‖dF (t, x)‖ ≤ max C 0 := fun t ht x hx ↦
    (hC (t, x) ⟨Metric.ball_subset_closedBall ht, subset_closure hx⟩).trans (le_max_left C 0)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := fun t x ↦ dF (t, x)) (bound := fun _ ↦ max C 0) (x₀ := t₀)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t ↦
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (((hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure)
    ((hdF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx t ht
      exact hbound t ht x hx)
    (integrable_const (max C 0))
    (Eventually.of_forall fun x t _ ↦ hderiv_eq t x)
  have hfun_eq : (fun x ↦ dF (t₀, x)) = fun x ↦ deriv (fun s ↦ F s x) t₀ :=
    funext fun x ↦ (hderiv_eq t₀ x).deriv.symm
  simpa only [hfun_eq] using hres.2

/-- Smoothness of the spatial gradient of a jointly $C^2$ time-dependent scalar field. -/
theorem contDiff_gradient_space_of_contDiff_uncurry
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (φ p.1) p.2) := by
  let incl : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let dualInv : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  let compRight : ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d)) ℝ |>.flip incl
  have hgrad_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (φ p.1) p.2) =
      fun p ↦ dualInv (compRight (fderiv ℝ (Function.uncurry φ) p)) := by
    funext ⟨t, x⟩
    have hfd : HasFDerivAt (φ t) ((fderiv ℝ (Function.uncurry φ) (t, x)).comp incl) x := by
      have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y)) incl x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      exact (hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp x hinj
    have h1 : fderiv ℝ (φ t) x = compRight (fderiv ℝ (Function.uncurry φ) (t, x)) := hfd.fderiv
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (φ t) x) = _
    rw [h1]
    rfl
  rw [hgrad_eq]
  exact dualInv.contDiff.comp (compRight.contDiff.comp (hφ.fderiv_right (m := 1) (by norm_num)))

/-- Commutation of time derivative and spatial gradient for a jointly $C^2$ scalar field
$\phi(t, x)$: $\partial_t (\nabla \phi(t, x)) = \nabla (\partial_t \phi(t, \cdot))(x)$. -/
theorem hasDerivAt_gradient_space_of_contDiff_uncurry
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ gradient (φ t) x)
      (gradient (fun y ↦ deriv (fun s ↦ φ s y) t₀) x) t₀ := by
  let g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ gradient (φ p.1) p.2
  have hg_cd : ContDiff ℝ 1 g := contDiff_gradient_space_of_contDiff_uncurry hφ
  have hdt : HasDerivAt (fun t ↦ gradient (φ t) x) (deriv (fun t ↦ gradient (φ t) x) t₀) t₀ :=
    ((hg_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t₀).hasDerivAt
  have heq : deriv (fun t ↦ gradient (φ t) x) t₀ =
      gradient (fun y ↦ deriv (fun s ↦ φ s y) t₀) x := by
    apply ext_inner_right ℝ
    intro v
    have h1 : ⟪deriv (fun t ↦ gradient (φ t) x) t₀, v⟫_ℝ =
        deriv (fun t ↦ ⟪gradient (φ t) x, v⟫_ℝ) t₀ := by
      have hlin : HasDerivAt (fun t ↦ ⟪v, gradient (φ t) x⟫_ℝ)
          ⟪v, deriv (fun t ↦ gradient (φ t) x) t₀⟫_ℝ t₀ :=
        (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t₀ hdt
      have hcomm : (fun t ↦ ⟪v, gradient (φ t) x⟫_ℝ) = fun t ↦ ⟪gradient (φ t) x, v⟫_ℝ :=
        funext fun t ↦ real_inner_comm _ _
      rw [hcomm, real_inner_comm (deriv (fun t ↦ gradient (φ t) x) t₀) v] at hlin
      exact hlin.deriv.symm
    have hφ_t_eq : (fun y ↦ deriv (fun s ↦ φ s y) t₀) =
        fun y ↦ fderiv ℝ (Function.uncurry φ) (t₀, y) (1, 0) := by
      ext y
      have hcomp : HasFDerivAt (fun s : ℝ ↦ (s, y))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d))) t₀ :=
        (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const y t₀)
      have hd1 := ((hφ.differentiable (by simp) (t₀, y)).hasFDerivAt.comp t₀ hcomp).hasDerivAt
      have hfun : (Function.uncurry φ ∘ fun s : ℝ ↦ (s, y)) = fun s ↦ φ s y := rfl
      rw [hfun] at hd1
      simpa using hd1.deriv
    have hφ_t_cd : ContDiff ℝ 1 (fun y ↦ deriv (fun s ↦ φ s y) t₀) := by
      rw [hφ_t_eq]
      exact ((hφ.fderiv_right (m := 1) (by norm_num)).comp
        (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    have h2 : ⟪gradient (fun y ↦ deriv (fun s ↦ φ s y) t₀) x, v⟫_ℝ =
        fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t₀, x) (0, v) (1, 0) := by
      have hg2 := (hasGradientAt_iff_hasFDerivAt.mp
        (hφ_t_cd.differentiable (by simp) x).hasGradientAt).fderiv
      have hinner : ⟪gradient (fun y ↦ deriv (fun s ↦ φ s y) t₀) x, v⟫_ℝ =
          fderiv ℝ (fun y ↦ deriv (fun s ↦ φ s y) t₀) x v := by
        rw [hg2, InnerProductSpace.toDual_apply_apply]
      rw [hinner, hφ_t_eq]
      have hfd2 := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) (t₀, x)
      have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t₀, y))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
        (hasFDerivAt_const t₀ x).prodMk (hasFDerivAt_id x)
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
        |>.hasFDerivAt.comp x (hfd2.hasFDerivAt.comp x hinj)
      have hfun : ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) ∘
          fderiv ℝ (Function.uncurry φ) ∘ fun y ↦ (t₀, y)) =
          fun y ↦ fderiv ℝ (Function.uncurry φ) (t₀, y) (1, 0) := rfl
      rw [hfun] at hcomp
      rw [hcomp.fderiv]
      simp
    have h3 : deriv (fun t ↦ ⟪gradient (φ t) x, v⟫_ℝ) t₀ =
        fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t₀, x) (1, 0) (0, v) := by
      have hfun : (fun t ↦ ⟪gradient (φ t) x, v⟫_ℝ) =
          fun t ↦ fderiv ℝ (Function.uncurry φ) (t, x) (0, v) := by
        ext t
        have hφt : ContDiff ℝ 1 (φ t) :=
          (hφ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
        have hg3 := (hasGradientAt_iff_hasFDerivAt.mp
          (hφt.differentiable (by simp) x).hasGradientAt).fderiv
        have hhin : ⟪gradient (φ t) x, v⟫_ℝ = fderiv ℝ (φ t) x v := by
          rw [hg3, InnerProductSpace.toDual_apply_apply]
        rw [hhin]
        have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
          (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
        have hcomp := (hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp x hinj
        have hφeq : (Function.uncurry φ ∘ fun y ↦ (t, y)) = φ t := rfl
        rw [hφeq] at hcomp
        rw [hcomp.fderiv]
        simp
      rw [hfun]
      have hfd2 := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) (t₀, x)
      have hinj : HasFDerivAt (fun s : ℝ ↦ (s, x))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d))) t₀ :=
        (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const x t₀)
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), v)).hasFDerivAt.comp t₀
        (hfd2.hasFDerivAt.comp t₀ hinj)).hasDerivAt
      have hfun2 : ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), v)) ∘
          fderiv ℝ (Function.uncurry φ) ∘ fun s ↦ (s, x)) =
          fun s ↦ fderiv ℝ (Function.uncurry φ) (s, x) (0, v) := rfl
      rw [hfun2] at hcomp
      simpa using hcomp.deriv
    have hsymm :
        fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t₀, x) (1, 0) (0, v) =
          fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t₀, x) (0, v) (1, 0) :=
      second_derivative_symmetric
        (fun p ↦ (hφ.differentiable (by simp) p).hasFDerivAt)
        ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) (t₀, x)).hasFDerivAt
        (1, 0) (0, v)
    rw [h1, h2, h3, hsymm]
  rwa [heq] at hdt

/-- Spatial gradient regularity of order $k$ for a jointly $C^{k+1}$ scalar field. -/
theorem contDiff_gradient_space_of_contDiff_uncurry_nat {k : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (k + 1 : ℕ) (Function.uncurry φ)) :
    ContDiff ℝ (k : ℕ) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (φ p.1) p.2) := by
  let incl : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let dualInv : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  let compRight : ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d)) ℝ |>.flip incl
  have hgrad_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (φ p.1) p.2) =
      fun p ↦ dualInv (compRight (fderiv ℝ (Function.uncurry φ) p)) := by
    funext ⟨t, x⟩
    have hfd : HasFDerivAt (φ t) ((fderiv ℝ (Function.uncurry φ) (t, x)).comp incl) x := by
      have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y)) incl x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      exact (hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp x hinj
    have h1 : fderiv ℝ (φ t) x = compRight (fderiv ℝ (Function.uncurry φ) (t, x)) := hfd.fderiv
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (φ t) x) = _
    rw [h1]
    rfl
  rw [hgrad_eq]
  exact dualInv.contDiff.comp
    (compRight.contDiff.comp (hφ.fderiv_right (m := k) (by norm_cast)))

/-- Spatial $C^k$ regularity of the time derivative $x \mapsto \partial_t \phi(t_0, x)$ for a
jointly $C^{k+1}$ scalar field $\phi$. -/
theorem contDiff_timeDeriv_of_contDiff_uncurry {k : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (k + 1 : ℕ) (Function.uncurry φ)) (t₀ : ℝ) :
    ContDiff ℝ (k : ℕ) (fun y ↦ deriv (fun s ↦ φ s y) t₀) := by
  have hφ_t_eq : (fun y ↦ deriv (fun s ↦ φ s y) t₀) =
      fun y ↦ fderiv ℝ (Function.uncurry φ) (t₀, y) (1, 0) := by
    ext y
    have hcomp : HasFDerivAt (fun s : ℝ ↦ (s, y))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d))) t₀ :=
      (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const y t₀)
    have hd1 := ((hφ.differentiable (by simp) (t₀, y)).hasFDerivAt.comp t₀ hcomp).hasDerivAt
    have hfun : (Function.uncurry φ ∘ fun s : ℝ ↦ (s, y)) = fun s ↦ φ s y := rfl
    rw [hfun] at hd1
    simpa using hd1.deriv
  rw [hφ_t_eq]
  exact ((hφ.fderiv_right (m := k) (by norm_cast)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

private theorem hasDerivAt_fderiv_apply_space_of_contDiff_uncurry
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (t₀ : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ fderiv ℝ (φ t) x v)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ φ s y) t₀) x v) t₀ := by
  have hg := hasDerivAt_gradient_space_of_contDiff_uncurry hφ t₀ x
  have hlin := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t₀ hg
  have hlhs : ((innerSL ℝ v) ∘ fun t ↦ gradient (φ t) x) =
      fun t ↦ fderiv ℝ (φ t) x v := by
    ext t
    have hφt : ContDiff ℝ 1 (φ t) :=
      (hφ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp
      (hφt.differentiable (by simp) x).hasGradientAt).fderiv
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) hfd
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hval
    exact hval.symm
  have hrhs : (innerSL ℝ v) (gradient (fun y ↦ deriv (fun s ↦ φ s y) t₀) x) =
      fderiv ℝ (fun y ↦ deriv (fun s ↦ φ s y) t₀) x v := by
    have hdt_cd : ContDiff ℝ 1 (fun y ↦ deriv (fun s ↦ φ s y) t₀) :=
      contDiff_timeDeriv_of_contDiff_uncurry (k := 1) (by simpa using hφ) t₀
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp
      (hdt_cd.differentiable (by simp) x).hasGradientAt).fderiv
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) hfd
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hval
    exact hval.symm
  rw [hlhs, hrhs] at hlin
  exact hlin

private theorem contDiff_uncurry_fderiv_apply
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {k : ℕ}
    (hφ : ContDiff ℝ (k + 1 : ℕ) (Function.uncurry φ)) (v : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (k : ℕ) (Function.uncurry fun t x ↦ fderiv ℝ (φ t) x v) := by
  have heq : (Function.uncurry fun t x ↦ fderiv ℝ (φ t) x v) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (Function.uncurry φ) p (0, v) := by
    ext ⟨t, x⟩
    have hinj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp := (hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp x hinj
    have hfun : (Function.uncurry φ ∘ fun y ↦ (t, y)) = φ t := rfl
    rw [hfun] at hcomp
    simp [hcomp.fderiv]
  rw [heq]
  exact (hφ.fderiv_right (m := k) (by norm_cast)).clm_apply contDiff_const

/-- Joint $C^1$ regularity of the spatial Laplacian $(t, x) \mapsto \Delta_x \phi(t, x)$ for a
jointly $C^3$ scalar field $\phi$. -/
theorem contDiff_laplacian_space_of_contDiff_uncurry
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 3 (Function.uncurry φ)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Laplacian.laplacian (φ p.1) p.2) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hlap_eq :
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Laplacian.laplacian (φ p.1) p.2) =
      fun p ↦ ∑ i : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ (φ p.1) y (b i)) p.2 (b i) := by
    ext ⟨t, x⟩
    have hφt : ContDiff ℝ 2 (φ t) :=
      (hφ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hφt.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x)
  rw [hlap_eq]
  refine ContDiff.sum fun i _ ↦ ?_
  have hd1 : ContDiff ℝ (2 : ℕ) (Function.uncurry fun t x ↦ fderiv ℝ (φ t) x (b i)) :=
    contDiff_uncurry_fderiv_apply (k := 2) (by simpa using hφ) (b i)
  exact contDiff_uncurry_fderiv_apply (k := 1) (by simpa using hd1) (b i)

/-- Commutation of time derivative and spatial Laplacian for a jointly $C^3$ scalar field
$\phi(t, x)$: $\partial_t (\Delta \phi(t, x)) = \Delta (\partial_t \phi(t, \cdot))(x)$. -/
theorem hasDerivAt_laplacian_space_of_contDiff_uncurry
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 3 (Function.uncurry φ))
    (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t ↦ Laplacian.laplacian (φ t) x)
      (Laplacian.laplacian (fun y ↦ deriv (fun s ↦ φ s y) t₀) x) t₀ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hφ2 : ContDiff ℝ 2 (Function.uncurry φ) := hφ.of_le (by norm_num)
  have hterm : ∀ i : Fin d,
      HasDerivAt (fun t ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ t) y (b i)) x (b i))
        (fderiv ℝ (fun y ↦ deriv (fun s ↦ fderiv ℝ (φ s) y (b i)) t₀) x (b i)) t₀ := fun i ↦ by
    have hd1 : ContDiff ℝ (2 : ℕ) (Function.uncurry fun t y ↦ fderiv ℝ (φ t) y (b i)) :=
      contDiff_uncurry_fderiv_apply (k := 2) (by simpa using hφ) (b i)
    exact hasDerivAt_fderiv_apply_space_of_contDiff_uncurry (by simpa using hd1) t₀ x (b i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  have h_lhs : (fun t ↦ ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (φ t) y (b i)) x (b i)) =
      fun t ↦ Laplacian.laplacian (φ t) x := by
    ext t
    have hφt : ContDiff ℝ 2 (φ t) :=
      (hφ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hφt.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x)).symm
  have h_rhs :
      (∑ i : Fin d, fderiv ℝ (fun y ↦ deriv (fun s ↦ fderiv ℝ (φ s) y (b i)) t₀) x (b i)) =
      Laplacian.laplacian (fun y ↦ deriv (fun s ↦ φ s y) t₀) x := by
    have hdt_eq : ∀ i : Fin d,
        (fun y ↦ deriv (fun s ↦ fderiv ℝ (φ s) y (b i)) t₀) =
          fun y ↦ fderiv ℝ (fun z ↦ deriv (fun s ↦ φ s z) t₀) y (b i) := fun i ↦
      funext fun y ↦ (hasDerivAt_fderiv_apply_space_of_contDiff_uncurry hφ2 t₀ y (b i)).deriv
    simp_rw [hdt_eq]
    have hφt_cd : ContDiff ℝ 2 (fun y ↦ deriv (fun s ↦ φ s y) t₀) :=
      contDiff_timeDeriv_of_contDiff_uncurry (k := 2) (by simpa using hφ) t₀
    exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hφt_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x)).symm
  rw [h_lhs, h_rhs] at hsum
  exact hsum

end ParametricIntegral

end Papers.arxiv_2205_07190
