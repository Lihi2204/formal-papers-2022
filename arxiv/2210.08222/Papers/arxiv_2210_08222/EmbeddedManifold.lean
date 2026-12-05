/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2210_08222.CoordCalculus
public import TauCeti.Analysis.InnerProductSpace.ShapeOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Shape Operator and Rotating Blade for Embedded Manifolds

This module formalizes Section 2 of Zatloukal and Vedl (`arXiv:2210.08222`): the ambient
covariant derivative, rotating blade, shape operator, and curvature of a smooth
$d$-dimensional manifold embedded in $\mathbb{R}^N$ via a smooth coordinate map
$f : \mathbb{R}^d \to \mathbb{R}^N$.

Given an orthogonal projector field $P(x) \in \mathbb{R}^{N \times N}$ ($P^T = P$, $P^2 = P$)
onto the tangent space at $x$, the normal projector is $P_\perp = I - P$, the rotating blade
is the reflection $R = 2P - I$ ($R^T = R$, $R^2 = I$), and the shape operator is
$$S_\mu = P \partial_\mu P + P_\perp \partial_\mu P_\perp = \tfrac{1}{2} R \partial_\mu R.$$
The ambient covariant derivative $\mathcal{D}_\mu v = P \partial_\mu (P v) + P_\perp
\partial_\mu (P_\perp v)$ equals $\partial_\mu v + S_\mu v$, the shape operator is
skew-symmetric and interchanges tangent and normal vectors ($R S_\mu = -S_\mu R$), and it
satisfies the integrability equation
$$\partial_\mu S_\nu - \partial_\nu S_\mu = -2 [S_\mu, S_\nu].$$
Consequently, the curvature operator $\Omega_{\mu\nu} = [\mathcal{D}_\mu, \mathcal{D}_\nu]$
acts algebraically as
$$\Omega_{\mu\nu} = -[S_\mu, S_\nu] = \tfrac{1}{4}[\partial_\mu R, \partial_\nu R] =
  [\partial_\mu P, \partial_\nu P].$$
We also verify the classical Weingarten / second fundamental form identity
$f_\nu \cdot S_\mu(n) = -f_\nu \cdot (\partial_\mu n) = (\partial_\mu f_\nu) \cdot n$
for a normal vector field $n$, and the Gauss/intrinsic curvature pairing
$R_{\rho\sigma\mu\nu} = f_\rho \cdot (\Omega_{\mu\nu} f_\sigma)$, together with the
induced metric $g_{\mu\nu} = f_\mu \cdot f_\nu$.

## Main declarations

* `Papers.arxiv_2210_08222.Embedded.inducedMetric`: the induced metric
  $g_{\mu\nu} = f_\mu \cdot f_\nu$.
* `Papers.arxiv_2210_08222.Embedded.normalProj`,
  `Papers.arxiv_2210_08222.Embedded.rotatingBlade`: $P_\perp = I - P$ and $R = 2P - I$.
* `Papers.arxiv_2210_08222.Embedded.shapeOp`: the embedded shape operator
  $S_\mu = \tfrac{1}{2} R \partial_\mu R$.
* `Papers.arxiv_2210_08222.Embedded.covDeriv`: the ambient covariant derivative
  $\mathcal{D}_\mu v = \partial_\mu v + S_\mu v$.
* `Papers.arxiv_2210_08222.Embedded.curvature`: the curvature matrix
  $\Omega_{\mu\nu} = \partial_\mu S_\nu - \partial_\nu S_\mu + [S_\mu, S_\nu]$.
* `Papers.arxiv_2210_08222.Embedded.intrinsicCurvature`:
  $R_{\rho\sigma\mu\nu} = f_\rho \cdot (\Omega_{\mu\nu} f_\sigma)$.
* `Papers.arxiv_2210_08222.Embedded.shapeOp_eq_proj_formula`: Eq. (5)
  ($S_\mu = P \partial_\mu P + P_\perp \partial_\mu P_\perp = \tfrac{1}{2} R \partial_\mu R$).
* `Papers.arxiv_2210_08222.Embedded.covDeriv_eq_proj`: Eq. (4) ($\mathcal{D}_\mu v =
  P\partial_\mu(Pv) + P_\perp\partial_\mu(P_\perp v) = \partial_\mu v + S_\mu v$).
* `Papers.arxiv_2210_08222.Embedded.shapeOp_skewSymmetric`,
  `Papers.arxiv_2210_08222.Embedded.rotatingBlade_mul_shapeOp`: $S_\mu^T = -S_\mu$ and
  $R S_\mu = -S_\mu R$ (interchanging tangent and normal spaces).
* `Papers.arxiv_2210_08222.Embedded.weingarten_identity`: footnote 2
  ($f_\nu \cdot S_\mu n = -f_\nu \cdot \partial_\mu n = (\partial_\mu f_\nu) \cdot n$).
* `Papers.arxiv_2210_08222.Embedded.shapeOp_integrability`: Eq. (6)
  ($\partial_\mu S_\nu - \partial_\nu S_\mu = -2[S_\mu, S_\nu]$).
* `Papers.arxiv_2210_08222.Embedded.curvature_eq_neg_comm_shapeOp`,
  `Papers.arxiv_2210_08222.Embedded.curvature_eq_comm_rotatingBlade`,
  `Papers.arxiv_2210_08222.Embedded.curvature_eq_comm_proj`,
  `Papers.arxiv_2210_08222.Embedded.covDeriv_comm_eq_curvature_mulVec`: Eq. (7).
* `Papers.arxiv_2210_08222.Embedded.jacobian`,
  `Papers.arxiv_2210_08222.Embedded.metricMatrix`,
  `Papers.arxiv_2210_08222.Embedded.immersionProj`: Jacobian $J = (\partial_\mu f)$, Gram
  matrix $g = J^T J$, and canonical orthogonal tangent projector $P = J (J^T J)^{-1} J^T$.
* `Papers.arxiv_2210_08222.Embedded.eN_symm_immersionProj_eq_starProjection`,
  `Papers.arxiv_2210_08222.Embedded.shapeOp_immersionProj_mulVec_tangentVec`,
  `Papers.arxiv_2210_08222.Embedded.shapeOp_immersionProj_mulVec_normal`,
  `Papers.arxiv_2210_08222.Embedded.gauss_equation_immersionProj`: exact identification with
  `TauCeti.secondFundamentalForm`, `TauCeti.shapeOperator`, and the Gauss equation
  $R_{\rho\sigma\mu\nu} = \langle B(e_\mu, e_\rho), B(e_\nu, e_\sigma) \rangle -
  \langle B(e_\nu, e_\rho), B(e_\mu, e_\sigma) \rangle$.
* `Papers.arxiv_2210_08222.Embedded.hemisphereChart`: curved non-flat embedded surface witness
  on $S^2 \subset \mathbb{R}^3$ with unit metric at the pole, nonzero shape operator, and
  intrinsic curvature $R_{0101}(0) = 1$.

## Source correspondence

* `ShapeOp.tex` (Section 2,
  Eqs. `\label{eq:EmbeddedCovariantDerivative}`, footnote 2).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.Elementwise ContDiff RealInnerProductSpace

namespace Papers.arxiv_2210_08222.Embedded

variable {d N : ℕ}

/-! ### Definitions for embedded manifolds -/

/-- The coordinate tangent vector field `f_μ = ∂_μ f` of an embedding
`f : (Fin d → ℝ) → (Fin N → ℝ)`. -/
noncomputable def tangentVec (f : (Fin d → ℝ) → (Fin N → ℝ)) (μ : Fin d) (x : Fin d → ℝ) :
    Fin N → ℝ :=
  partialDeriv μ f x

/-- The induced Riemannian metric `g_{μν} = f_μ · f_ν` of an embedding `f`. -/
noncomputable def inducedMetric (f : (Fin d → ℝ) → (Fin N → ℝ)) (μ ν : Fin d) (x : Fin d → ℝ) :
    ℝ :=
  tangentVec f μ x ⬝ᵥ tangentVec f ν x

/-- The normal projector `P_⊥ = I - P` complementary to a tangent projector `P`. -/
def normalProj (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - P x

/-- The rotating blade (reflection matrix) `R = 2P - I` associated with a projector field `P`. -/
def rotatingBlade (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • P x - 1

/-- The shape operator `S_μ = (1/2) R ∂_μ R` of an embedded manifold (Eq. 5). -/
noncomputable def shapeOp (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (μ : Fin d)
    (x : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (rotatingBlade P x * partialDeriv μ (rotatingBlade P) x)

/-- The ambient covariant derivative `𝒟_μ v = ∂_μ v + S_μ v` acting on `ℝ^N`-valued fields
(Eq. 4). -/
noncomputable def covDeriv (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (μ : Fin d)
    (v : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) : Fin N → ℝ :=
  partialDeriv μ v x + shapeOp P μ x *ᵥ v x

/-- The curvature operator matrix `Ω_{μν} = ∂_μ S_ν - ∂_ν S_μ + [S_μ, S_ν]` of `𝒟_μ`. -/
noncomputable def curvature (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (μ ν : Fin d)
    (x : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  partialDeriv μ (shapeOp P ν) x - partialDeriv ν (shapeOp P μ) x +
    matComm (shapeOp P μ x) (shapeOp P ν x)

/-- The intrinsic (Riemann) curvature tensor components
`R_{ρσμν} = f_ρ · (Ω_{μν} f_σ)` extracted from the tangent part of `Ω_{μν}`. -/
noncomputable def intrinsicCurvature (f : (Fin d → ℝ) → (Fin N → ℝ))
    (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (ρ σ μ ν : Fin d) (x : Fin d → ℝ) : ℝ :=
  tangentVec f ρ x ⬝ᵥ (curvature P μ ν x *ᵥ tangentVec f σ x)

theorem tangentVec_def (f : (Fin d → ℝ) → (Fin N → ℝ)) (μ : Fin d) (x : Fin d → ℝ) :
    tangentVec f μ x = partialDeriv μ f x := rfl

theorem inducedMetric_def (f : (Fin d → ℝ) → (Fin N → ℝ)) (μ ν : Fin d) (x : Fin d → ℝ) :
    inducedMetric f μ ν x = tangentVec f μ x ⬝ᵥ tangentVec f ν x := rfl

theorem normalProj_def (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (x : Fin d → ℝ) :
    normalProj P x = 1 - P x := rfl

theorem rotatingBlade_def (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (x : Fin d → ℝ) :
    rotatingBlade P x = (2 : ℝ) • P x - 1 := rfl

theorem shapeOp_def (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (μ : Fin d) (x : Fin d → ℝ) :
    shapeOp P μ x = (1 / 2 : ℝ) • (rotatingBlade P x * partialDeriv μ (rotatingBlade P) x) := rfl

theorem covDeriv_def (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (μ : Fin d)
    (v : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) :
    covDeriv P μ v x = partialDeriv μ v x + shapeOp P μ x *ᵥ v x := rfl

theorem curvature_def (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (μ ν : Fin d) (x : Fin d → ℝ) :
    curvature P μ ν x = partialDeriv μ (shapeOp P ν) x - partialDeriv ν (shapeOp P μ) x +
      matComm (shapeOp P μ x) (shapeOp P ν x) := rfl

theorem intrinsicCurvature_def (f : (Fin d → ℝ) → (Fin N → ℝ))
    (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (ρ σ μ ν : Fin d) (x : Fin d → ℝ) :
    intrinsicCurvature f P ρ σ μ ν x =
      tangentVec f ρ x ⬝ᵥ (curvature P μ ν x *ᵥ tangentVec f σ x) := rfl

/-- The induced metric is symmetric: `g_{μν} = g_{νμ}`. -/
theorem inducedMetric_symm (f : (Fin d → ℝ) → (Fin N → ℝ)) (μ ν : Fin d) (x : Fin d → ℝ) :
    inducedMetric f μ ν x = inducedMetric f ν μ x :=
  dotProduct_comm _ _

/-! ### Algebraic properties of projectors and rotating blade -/

section Algebraic

variable {P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ} {x : Fin d → ℝ}

@[simp]
theorem proj_add_normalProj (P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ) (x : Fin d → ℝ) :
    P x + normalProj P x = 1 := by
  simp [normalProj]

theorem proj_mul_normalProj (hIdem : P x * P x = P x) :
    P x * normalProj P x = 0 := by
  simp [normalProj, mul_sub, hIdem]

theorem normalProj_mul_proj (hIdem : P x * P x = P x) :
    normalProj P x * P x = 0 := by
  simp [normalProj, sub_mul, hIdem]

theorem normalProj_idempotent (hIdem : P x * P x = P x) :
    normalProj P x * normalProj P x = normalProj P x := by
  simp only [normalProj, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hIdem]
  abel

theorem normalProj_transpose (hSymm : (P x)ᵀ = P x) :
    (normalProj P x)ᵀ = normalProj P x := by
  simp [normalProj, Matrix.transpose_sub, hSymm]

/-- The rotating blade is symmetric: `R^T = R`. -/
theorem rotatingBlade_transpose (hSymm : (P x)ᵀ = P x) :
    (rotatingBlade P x)ᵀ = rotatingBlade P x := by
  simp [rotatingBlade, Matrix.transpose_sub, Matrix.transpose_smul, hSymm]

/-- The rotating blade is an involution: `R^2 = I`. -/
theorem rotatingBlade_sq (hIdem : P x * P x = P x) :
    rotatingBlade P x * rotatingBlade P x = 1 := by
  simp only [rotatingBlade, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hIdem, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem rotatingBlade_mul_proj (hIdem : P x * P x = P x) :
    rotatingBlade P x * P x = P x := by
  simp only [rotatingBlade, sub_mul, Matrix.smul_mul, Matrix.one_mul, hIdem]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem rotatingBlade_mul_normalProj (hIdem : P x * P x = P x) :
    rotatingBlade P x * normalProj P x = -normalProj P x := by
  simp only [rotatingBlade, normalProj, sub_mul, mul_sub, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, hIdem]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem differentiableAt_rotatingBlade (hP : DifferentiableAt ℝ P x) :
    DifferentiableAt ℝ (rotatingBlade P) x :=
  (hP.const_smul (2 : ℝ)).sub (differentiableAt_const 1)

theorem contDiffAt_rotatingBlade {k : ℕ∞ω} (hP : ContDiffAt ℝ k P x) :
    ContDiffAt ℝ k (rotatingBlade P) x :=
  (hP.const_smul (2 : ℝ)).sub contDiffAt_const

theorem differentiableAt_normalProj (hP : DifferentiableAt ℝ P x) :
    DifferentiableAt ℝ (normalProj P) x :=
  (differentiableAt_const 1).sub hP

theorem partialDeriv_rotatingBlade (hP : DifferentiableAt ℝ P x) (μ : Fin d) :
    partialDeriv μ (rotatingBlade P) x = (2 : ℝ) • partialDeriv μ P x := by
  have h1 : DifferentiableAt ℝ (fun y ↦ (2 : ℝ) • P y) x := hP.const_smul (2 : ℝ)
  change partialDeriv μ (fun y ↦ (2 : ℝ) • P y - 1) x = _
  rw [partialDeriv_sub h1 (differentiableAt_const 1),
    partialDeriv_const_smul (2 : ℝ) hP, partialDeriv_const, sub_zero]

theorem partialDeriv_normalProj (hP : DifferentiableAt ℝ P x) (μ : Fin d) :
    partialDeriv μ (normalProj P) x = -partialDeriv μ P x := by
  change partialDeriv μ (fun y ↦ 1 - P y) x = _
  rw [partialDeriv_sub (differentiableAt_const 1) hP, partialDeriv_const, zero_sub]

end Algebraic

/-! ### Shape operator, covariant derivative, and curvature identities -/

section Identities

variable {P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℝ} {x : Fin d → ℝ}

/-- Differentiating `R^2 = I` yields `∂_μ R * R + R * ∂_μ R = 0`. -/
theorem partialDeriv_rotatingBlade_anticomm (hP : DifferentiableAt ℝ P x)
    (hIdem : ∀ᶠ y in nhds x, P y * P y = P y) (μ : Fin d) :
    partialDeriv μ (rotatingBlade P) x * rotatingBlade P x +
      rotatingBlade P x * partialDeriv μ (rotatingBlade P) x = 0 := by
  have hR := differentiableAt_rotatingBlade hP
  have hsq : ∀ᶠ y in nhds x, rotatingBlade P y * rotatingBlade P y = 1 :=
    hIdem.mono fun y hy ↦ rotatingBlade_sq hy
  have h1 : partialDeriv μ (fun y ↦ rotatingBlade P y * rotatingBlade P y) x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hsq μ, partialDeriv_const]
  rw [partialDeriv_matrix_mul hR hR μ] at h1
  exact h1

/-- Eq. (5): the shape operator satisfies
`S_μ = P ∂_μ P + P_⊥ ∂_μ P_⊥ = (1/2) R ∂_μ R`. -/
theorem shapeOp_eq_proj_formula (hP : DifferentiableAt ℝ P x) (μ : Fin d) :
    shapeOp P μ x =
      P x * partialDeriv μ P x + normalProj P x * partialDeriv μ (normalProj P) x := by
  rw [shapeOp, partialDeriv_rotatingBlade hP μ, partialDeriv_normalProj hP μ,
    rotatingBlade, normalProj]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Eq. (4): for any differentiable vector field `v`,
`P ∂_μ(P v) + P_⊥ ∂_μ(P_⊥ v) = ∂_μ v + S_μ v = 𝒟_μ v`. -/
theorem covDeriv_eq_proj (hP : DifferentiableAt ℝ P x)
    (hIdem : P x * P x = P x) {v : (Fin d → ℝ) → (Fin N → ℝ)}
    (hv : DifferentiableAt ℝ v x) (μ : Fin d) :
    P x *ᵥ partialDeriv μ (fun y ↦ P y *ᵥ v y) x +
      normalProj P x *ᵥ partialDeriv μ (fun y ↦ normalProj P y *ᵥ v y) x =
      covDeriv P μ v x := by
  rw [partialDeriv_mulVec hP hv μ, partialDeriv_mulVec (differentiableAt_normalProj hP) hv μ,
    Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hIdem, normalProj_idempotent hIdem, covDeriv, shapeOp_eq_proj_formula hP μ,
    Matrix.add_mulVec]
  have hsum : P x *ᵥ partialDeriv μ v x + normalProj P x *ᵥ partialDeriv μ v x =
      partialDeriv μ v x := by
    rw [← Matrix.add_mulVec, proj_add_normalProj, Matrix.one_mulVec]
  have hcomb :
      (P x * partialDeriv μ P x) *ᵥ v x + P x *ᵥ partialDeriv μ v x +
      ((normalProj P x * partialDeriv μ (normalProj P) x) *ᵥ v x +
        normalProj P x *ᵥ partialDeriv μ v x) =
      (P x *ᵥ partialDeriv μ v x + normalProj P x *ᵥ partialDeriv μ v x) +
      ((P x * partialDeriv μ P x) *ᵥ v x +
        (normalProj P x * partialDeriv μ (normalProj P) x) *ᵥ v x) := by abel
  rw [hcomb, hsum]

/-- For a tangent vector field `v` (`P v = v` near `x`), the ambient covariant derivative
reduces to `𝒟_μ v = P ∂_μ v`. -/
theorem covDeriv_of_tangent (hP : DifferentiableAt ℝ P x)
    (hIdem : P x * P x = P x) {v : (Fin d → ℝ) → (Fin N → ℝ)}
    (hv : DifferentiableAt ℝ v x) (htan : ∀ᶠ y in nhds x, P y *ᵥ v y = v y) (μ : Fin d) :
    covDeriv P μ v x = P x *ᵥ partialDeriv μ v x := by
  rw [← covDeriv_eq_proj hP hIdem hv μ]
  have h1 : partialDeriv μ (fun y ↦ P y *ᵥ v y) x = partialDeriv μ v x :=
    partialDeriv_congr_of_eventuallyEq htan μ
  have h2 : ∀ᶠ y in nhds x, normalProj P y *ᵥ v y = 0 :=
    htan.mono fun y hy ↦ by
      simp [normalProj, Matrix.sub_mulVec, Matrix.one_mulVec, hy]
  have h3 : partialDeriv μ (fun y ↦ normalProj P y *ᵥ v y) x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq h2 μ, partialDeriv_const]
  rw [h1, h3, Matrix.mulVec_zero, add_zero]

/-- The shape operator anticommutes with the rotating blade: `R S_μ = -S_μ R`. -/
theorem rotatingBlade_mul_shapeOp (hP : DifferentiableAt ℝ P x)
    (hIdem : ∀ᶠ y in nhds x, P y * P y = P y) (μ : Fin d) :
    rotatingBlade P x * shapeOp P μ x = -shapeOp P μ x * rotatingBlade P x := by
  have hIdemx : P x * P x = P x := hIdem.self_of_nhds
  have hRsq : rotatingBlade P x * rotatingBlade P x = 1 := rotatingBlade_sq hIdemx
  have hanti := partialDeriv_rotatingBlade_anticomm hP hIdem μ
  have hanti' : partialDeriv μ (rotatingBlade P) x * rotatingBlade P x =
      -(rotatingBlade P x * partialDeriv μ (rotatingBlade P) x) :=
    eq_neg_of_add_eq_zero_left hanti
  simp only [shapeOp, Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, ← Matrix.mul_assoc, hRsq,
    Matrix.one_mul]
  rw [Matrix.mul_assoc, hanti', Matrix.mul_neg, ← Matrix.mul_assoc, hRsq, Matrix.one_mul,
    smul_neg, neg_neg]

/-- The shape operator maps normal vectors to tangent vectors:
`P * S_μ * P_⊥ = S_μ * P_⊥` (equivalently `P_⊥ * S_μ * P_⊥ = 0` and `P * S_μ * P = 0`). -/
theorem shapeOp_maps_normal_to_tangent (hP : DifferentiableAt ℝ P x)
    (hIdem : ∀ᶠ y in nhds x, P y * P y = P y) (μ : Fin d) {n : Fin N → ℝ}
    (hn : normalProj P x *ᵥ n = n) :
    P x *ᵥ (shapeOp P μ x *ᵥ n) = shapeOp P μ x *ᵥ n := by
  have hIdemx : P x * P x = P x := hIdem.self_of_nhds
  have hRn : rotatingBlade P x *ᵥ n = -n := by
    rw [← hn, Matrix.mulVec_mulVec, rotatingBlade_mul_normalProj hIdemx,
      Matrix.neg_mulVec, hn]
  have hRSn : rotatingBlade P x *ᵥ (shapeOp P μ x *ᵥ n) = shapeOp P μ x *ᵥ n := by
    rw [Matrix.mulVec_mulVec, rotatingBlade_mul_shapeOp hP hIdem μ,
      Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hRn,
      Matrix.mulVec_neg, neg_neg]
  have hPeq : P x = (1 / 2 : ℝ) • (rotatingBlade P x + 1) := by
    ext i j
    simp only [rotatingBlade, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]
    ring
  rw [hPeq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hRSn]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The shape operator maps tangent vectors to normal vectors. -/
theorem shapeOp_maps_tangent_to_normal (hP : DifferentiableAt ℝ P x)
    (hIdem : ∀ᶠ y in nhds x, P y * P y = P y) (μ : Fin d) {v : Fin N → ℝ}
    (hv : P x *ᵥ v = v) :
    normalProj P x *ᵥ (shapeOp P μ x *ᵥ v) = shapeOp P μ x *ᵥ v := by
  have hIdemx : P x * P x = P x := hIdem.self_of_nhds
  have hRv : rotatingBlade P x *ᵥ v = v := by
    rw [← hv, Matrix.mulVec_mulVec, rotatingBlade_mul_proj hIdemx, hv]
  have hRSv : rotatingBlade P x *ᵥ (shapeOp P μ x *ᵥ v) = -(shapeOp P μ x *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, rotatingBlade_mul_shapeOp hP hIdem μ,
      Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hRv]
  have hPneq : normalProj P x = (1 / 2 : ℝ) • (1 - rotatingBlade P x) := by
    ext i j
    simp only [normalProj, rotatingBlade, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]
    ring
  rw [hPneq, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hRSv]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- The shape operator is skew-symmetric: `S_μ^T = -S_μ`. -/
theorem shapeOp_skewSymmetric (hP : DifferentiableAt ℝ P x)
    (hSymm : ∀ᶠ y in nhds x, (P y)ᵀ = P y)
    (hIdem : ∀ᶠ y in nhds x, P y * P y = P y) (μ : Fin d) :
    (shapeOp P μ x)ᵀ = -shapeOp P μ x := by
  have hR := differentiableAt_rotatingBlade hP
  have hRsymm : ∀ᶠ y in nhds x, (rotatingBlade P y)ᵀ = rotatingBlade P y :=
    hSymm.mono fun y hy ↦ rotatingBlade_transpose hy
  have hdRsymm : (partialDeriv μ (rotatingBlade P) x)ᵀ = partialDeriv μ (rotatingBlade P) x := by
    rw [← partialDeriv_transpose hR μ, partialDeriv_congr_of_eventuallyEq hRsymm μ]
  have hanti := partialDeriv_rotatingBlade_anticomm hP hIdem μ
  have hanti' : partialDeriv μ (rotatingBlade P) x * rotatingBlade P x =
      -(rotatingBlade P x * partialDeriv μ (rotatingBlade P) x) :=
    eq_neg_of_add_eq_zero_left hanti
  simp only [shapeOp, Matrix.transpose_smul, Matrix.transpose_mul, hdRsymm,
    hRsymm.self_of_nhds, hanti', smul_neg]

/-- Footnote 2 (Weingarten / second fundamental form identity): for a smooth normal vector
field `n` (`P n = 0` near `x`) and a tangent vector field `f_ν = ∂_ν f` (`P f_ν = f_ν`),
`f_ν · S_μ(n) = -f_ν · (∂_μ n) = (∂_μ f_ν) · n`. -/
theorem weingarten_identity {f : (Fin d → ℝ) → (Fin N → ℝ)}
    {n : (Fin d → ℝ) → (Fin N → ℝ)} {ν : Fin d}
    (hP : DifferentiableAt ℝ P x)
    (hSymm : (P x)ᵀ = P x)
    (hIdem : P x * P x = P x)
    (hfν : DifferentiableAt ℝ (tangentVec f ν) x)
    (hn : DifferentiableAt ℝ n x)
    (htan : P x *ᵥ tangentVec f ν x = tangentVec f ν x)
    (hnorm : ∀ᶠ y in nhds x, P y *ᵥ n y = 0)
    (horth : ∀ᶠ y in nhds x, tangentVec f ν y ⬝ᵥ n y = 0) (μ : Fin d) :
    tangentVec f ν x ⬝ᵥ (shapeOp P μ x *ᵥ n x) =
      -(tangentVec f ν x ⬝ᵥ partialDeriv μ n x) ∧
    -(tangentVec f ν x ⬝ᵥ partialDeriv μ n x) =
      partialDeriv μ (tangentVec f ν) x ⬝ᵥ n x := by
  have hdotP : ∀ u w : Fin N → ℝ, (P x *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (P x *ᵥ w) := fun u w ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm]
  have hdPn : partialDeriv μ P x *ᵥ n x + P x *ᵥ partialDeriv μ n x = 0 := by
    have h1 : partialDeriv μ (fun y ↦ P y *ᵥ n y) x = 0 := by
      rw [partialDeriv_congr_of_eventuallyEq hnorm μ, partialDeriv_const]
    rw [partialDeriv_mulVec hP hn μ] at h1
    exact h1
  have hS_n : P x *ᵥ (shapeOp P μ x *ᵥ n x) = P x *ᵥ (partialDeriv μ P x *ᵥ n x) := by
    rw [shapeOp_eq_proj_formula hP μ, Matrix.add_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hIdem, ← Matrix.mul_assoc, proj_mul_normalProj hIdem,
      Matrix.zero_mul, Matrix.zero_mulVec, add_zero, ← Matrix.mulVec_mulVec]
  have hfirst : tangentVec f ν x ⬝ᵥ (shapeOp P μ x *ᵥ n x) =
      -(tangentVec f ν x ⬝ᵥ partialDeriv μ n x) := by
    calc tangentVec f ν x ⬝ᵥ (shapeOp P μ x *ᵥ n x)
        = (P x *ᵥ tangentVec f ν x) ⬝ᵥ (shapeOp P μ x *ᵥ n x) := by rw [htan]
      _ = tangentVec f ν x ⬝ᵥ (P x *ᵥ (shapeOp P μ x *ᵥ n x)) := hdotP _ _
      _ = tangentVec f ν x ⬝ᵥ (P x *ᵥ (partialDeriv μ P x *ᵥ n x)) := by rw [hS_n]
      _ = (P x *ᵥ tangentVec f ν x) ⬝ᵥ (partialDeriv μ P x *ᵥ n x) := (hdotP _ _).symm
      _ = tangentVec f ν x ⬝ᵥ (partialDeriv μ P x *ᵥ n x) := by rw [htan]
      _ = tangentVec f ν x ⬝ᵥ (-(P x *ᵥ partialDeriv μ n x)) := by
          rw [eq_neg_of_add_eq_zero_left hdPn]
      _ = -(tangentVec f ν x ⬝ᵥ (P x *ᵥ partialDeriv μ n x)) := dotProduct_neg _ _
      _ = -((P x *ᵥ tangentVec f ν x) ⬝ᵥ partialDeriv μ n x) := by rw [← hdotP]
      _ = -(tangentVec f ν x ⬝ᵥ partialDeriv μ n x) := by rw [htan]
  have hsecond : -(tangentVec f ν x ⬝ᵥ partialDeriv μ n x) =
      partialDeriv μ (tangentVec f ν) x ⬝ᵥ n x := by
    have h1 : partialDeriv μ (fun y ↦ tangentVec f ν y ⬝ᵥ n y) x = 0 := by
      rw [partialDeriv_congr_of_eventuallyEq horth μ, partialDeriv_const]
    rw [partialDeriv_dotProduct hfν hn μ] at h1
    linarith
  exact ⟨hfirst, hsecond⟩

/-- Eq. (6): integrability equation for the shape
operator, `∂_μ S_ν - ∂_ν S_μ = -2 [S_μ, S_ν]`. -/
theorem shapeOp_integrability (hP : ContDiffAt ℝ 2 P x)
    (hIdem : ∀ᶠ y in nhds x, P y * P y = P y) (μ ν : Fin d) :
    partialDeriv μ (shapeOp P ν) x - partialDeriv ν (shapeOp P μ) x =
      (-2 : ℝ) • matComm (shapeOp P μ x) (shapeOp P ν x) := by
  have hR : ContDiffAt ℝ 2 (rotatingBlade P) x := contDiffAt_rotatingBlade hP
  have hRdiff : DifferentiableAt ℝ (rotatingBlade P) x := hR.differentiableAt (by simp)
  have hdRμ : DifferentiableAt ℝ (partialDeriv μ (rotatingBlade P)) x :=
    differentiableAt_partialDeriv hR μ
  have hdRν : DifferentiableAt ℝ (partialDeriv ν (rotatingBlade P)) x :=
    differentiableAt_partialDeriv hR ν
  have hμSν : partialDeriv μ (shapeOp P ν) x =
      (1 / 2 : ℝ) • (partialDeriv μ (rotatingBlade P) x * partialDeriv ν (rotatingBlade P) x +
        rotatingBlade P x * partialDeriv μ (partialDeriv ν (rotatingBlade P)) x) := by
    change partialDeriv μ (fun y ↦ (1 / 2 : ℝ) •
      (rotatingBlade P y * partialDeriv ν (rotatingBlade P) y)) x = _
    rw [partialDeriv_const_smul (1 / 2 : ℝ) (differentiableAt_matrix_mul hRdiff hdRν) μ,
      partialDeriv_matrix_mul hRdiff hdRν μ]
  have hνSμ : partialDeriv ν (shapeOp P μ) x =
      (1 / 2 : ℝ) • (partialDeriv ν (rotatingBlade P) x * partialDeriv μ (rotatingBlade P) x +
        rotatingBlade P x * partialDeriv ν (partialDeriv μ (rotatingBlade P)) x) := by
    change partialDeriv ν (fun y ↦ (1 / 2 : ℝ) •
      (rotatingBlade P y * partialDeriv μ (rotatingBlade P) y)) x = _
    rw [partialDeriv_const_smul (1 / 2 : ℝ) (differentiableAt_matrix_mul hRdiff hdRμ) ν,
      partialDeriv_matrix_mul hRdiff hdRμ ν]
  rw [hμSν, hνSμ, partialDeriv_comm hR μ ν]
  have hIdemx : P x * P x = P x := hIdem.self_of_nhds
  have hRsq : rotatingBlade P x * rotatingBlade P x = 1 := rotatingBlade_sq hIdemx
  have hantiμ : rotatingBlade P x * partialDeriv μ (rotatingBlade P) x =
      -(partialDeriv μ (rotatingBlade P) x * rotatingBlade P x) :=
    eq_neg_of_add_eq_zero_right (partialDeriv_rotatingBlade_anticomm
      (hP.differentiableAt (by simp)) hIdem μ)
  have hantiν : rotatingBlade P x * partialDeriv ν (rotatingBlade P) x =
      -(partialDeriv ν (rotatingBlade P) x * rotatingBlade P x) :=
    eq_neg_of_add_eq_zero_right (partialDeriv_rotatingBlade_anticomm
      (hP.differentiableAt (by simp)) hIdem ν)
  have hSμSν : shapeOp P μ x * shapeOp P ν x =
      (-1 / 4 : ℝ) • (partialDeriv μ (rotatingBlade P) x * partialDeriv ν (rotatingBlade P) x) := by
    simp only [shapeOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : rotatingBlade P x * partialDeriv μ (rotatingBlade P) x *
        (rotatingBlade P x * partialDeriv ν (rotatingBlade P) x) =
        -(partialDeriv μ (rotatingBlade P) x * partialDeriv ν (rotatingBlade P) x) := by
      rw [hantiμ, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotatingBlade P x),
        hRsq, Matrix.one_mul]
    rw [hmul, smul_neg]
    norm_num
  have hSνSμ : shapeOp P ν x * shapeOp P μ x =
      (-1 / 4 : ℝ) • (partialDeriv ν (rotatingBlade P) x * partialDeriv μ (rotatingBlade P) x) := by
    simp only [shapeOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : rotatingBlade P x * partialDeriv ν (rotatingBlade P) x *
        (rotatingBlade P x * partialDeriv μ (rotatingBlade P) x) =
        -(partialDeriv ν (rotatingBlade P) x * partialDeriv μ (rotatingBlade P) x) := by
      rw [hantiν, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotatingBlade P x),
        hRsq, Matrix.one_mul]
    rw [hmul, smul_neg]
    norm_num
  rw [matComm_def, hSμSν, hSνSμ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Eq. (7a): the curvature simplifies algebraically
to `Ω_{μν} = -[S_μ, S_ν]`. -/
theorem curvature_eq_neg_comm_shapeOp (hP : ContDiffAt ℝ 2 P x)
    (hIdem : ∀ᶠ y in nhds x, P y * P y = P y) (μ ν : Fin d) :
    curvature P μ ν x = -matComm (shapeOp P μ x) (shapeOp P ν x) := by
  rw [curvature, shapeOp_integrability hP hIdem μ ν]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Eq. (7b): the curvature in terms of first
derivatives of the rotating blade, `Ω_{μν} = (1/4) [∂_μ R, ∂_ν R]`. -/
theorem curvature_eq_comm_rotatingBlade (hP : ContDiffAt ℝ 2 P x)
    (hIdem : ∀ᶠ y in nhds x, P y * P y = P y) (μ ν : Fin d) :
    curvature P μ ν x =
      (1 / 4 : ℝ) • matComm (partialDeriv μ (rotatingBlade P) x)
        (partialDeriv ν (rotatingBlade P) x) := by
  rw [curvature_eq_neg_comm_shapeOp hP hIdem μ ν]
  have hIdemx : P x * P x = P x := hIdem.self_of_nhds
  have hRsq : rotatingBlade P x * rotatingBlade P x = 1 := rotatingBlade_sq hIdemx
  have hPdiff : DifferentiableAt ℝ P x := hP.differentiableAt (by simp)
  have hantiμ : rotatingBlade P x * partialDeriv μ (rotatingBlade P) x =
      -(partialDeriv μ (rotatingBlade P) x * rotatingBlade P x) :=
    eq_neg_of_add_eq_zero_right (partialDeriv_rotatingBlade_anticomm hPdiff hIdem μ)
  have hantiν : rotatingBlade P x * partialDeriv ν (rotatingBlade P) x =
      -(partialDeriv ν (rotatingBlade P) x * rotatingBlade P x) :=
    eq_neg_of_add_eq_zero_right (partialDeriv_rotatingBlade_anticomm hPdiff hIdem ν)
  have hmul : ∀ α β : Fin d,
      rotatingBlade P x * partialDeriv α (rotatingBlade P) x =
        -(partialDeriv α (rotatingBlade P) x * rotatingBlade P x) →
      shapeOp P α x * shapeOp P β x =
        (-1 / 4 : ℝ) •
          (partialDeriv α (rotatingBlade P) x * partialDeriv β (rotatingBlade P) x) := by
    intro α β hanti
    simp only [shapeOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotatingBlade P x),
      hRsq, Matrix.one_mul, smul_neg]
    norm_num
  rw [matComm_def, matComm_def, hmul μ ν hantiμ, hmul ν μ hantiν]
  ext i j
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Curvature in terms of the projector field: `Ω_{μν} = [∂_μ P, ∂_ν P]`. -/
theorem curvature_eq_comm_proj (hP : ContDiffAt ℝ 2 P x)
    (hIdem : ∀ᶠ y in nhds x, P y * P y = P y) (μ ν : Fin d) :
    curvature P μ ν x = matComm (partialDeriv μ P x) (partialDeriv ν P x) := by
  have hPdiff : DifferentiableAt ℝ P x := hP.differentiableAt (by simp)
  rw [curvature_eq_comm_rotatingBlade hP hIdem μ ν,
    partialDeriv_rotatingBlade hPdiff μ, partialDeriv_rotatingBlade hPdiff ν,
    matComm_smul_left, matComm_smul_right, smul_smul, smul_smul]
  norm_num

/-- Operator commutator identity: `[𝒟_μ, 𝒟_ν] v = Ω_{μν} v` for any `C^2` vector field `v`. -/
theorem covDeriv_comm_eq_curvature_mulVec (hP : ContDiffAt ℝ 2 P x)
    {v : (Fin d → ℝ) → (Fin N → ℝ)} (hv : ContDiffAt ℝ 2 v x) (μ ν : Fin d) :
    covDeriv P μ (covDeriv P ν v) x - covDeriv P ν (covDeriv P μ v) x =
      curvature P μ ν x *ᵥ v x := by
  have hR : ContDiffAt ℝ 2 (rotatingBlade P) x := contDiffAt_rotatingBlade hP
  have hRdiff : DifferentiableAt ℝ (rotatingBlade P) x := hR.differentiableAt (by simp)
  have hSdiff : ∀ α : Fin d, DifferentiableAt ℝ (shapeOp P α) x := fun α ↦
    (differentiableAt_matrix_mul hRdiff (differentiableAt_partialDeriv hR α)).const_smul (1 / 2 : ℝ)
  have hvdiff : DifferentiableAt ℝ v x := hv.differentiableAt (by simp)
  have hd_v : ∀ α : Fin d, DifferentiableAt ℝ (partialDeriv α v) x := fun α ↦
    differentiableAt_partialDeriv hv α
  have hμν : covDeriv P μ (covDeriv P ν v) x =
      partialDeriv μ (partialDeriv ν v) x +
        partialDeriv μ (shapeOp P ν) x *ᵥ v x +
        shapeOp P ν x *ᵥ partialDeriv μ v x +
        shapeOp P μ x *ᵥ partialDeriv ν v x +
        (shapeOp P μ x * shapeOp P ν x) *ᵥ v x := by
    change partialDeriv μ (fun y ↦ partialDeriv ν v y + shapeOp P ν y *ᵥ v y) x +
      shapeOp P μ x *ᵥ (partialDeriv ν v x + shapeOp P ν x *ᵥ v x) = _
    rw [partialDeriv_add (hd_v ν) (differentiableAt_mulVec (hSdiff ν) hvdiff) μ,
      partialDeriv_mulVec (hSdiff ν) hvdiff μ,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel
  have hνμ : covDeriv P ν (covDeriv P μ v) x =
      partialDeriv ν (partialDeriv μ v) x +
        partialDeriv ν (shapeOp P μ) x *ᵥ v x +
        shapeOp P μ x *ᵥ partialDeriv ν v x +
        shapeOp P ν x *ᵥ partialDeriv μ v x +
        (shapeOp P ν x * shapeOp P μ x) *ᵥ v x := by
    change partialDeriv ν (fun y ↦ partialDeriv μ v y + shapeOp P μ y *ᵥ v y) x +
      shapeOp P ν x *ᵥ (partialDeriv μ v x + shapeOp P μ x *ᵥ v x) = _
    rw [partialDeriv_add (hd_v μ) (differentiableAt_mulVec (hSdiff μ) hvdiff) ν,
      partialDeriv_mulVec (hSdiff μ) hvdiff ν,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel
  rw [hμν, hνμ, partialDeriv_comm hv μ ν, curvature, matComm_def,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec]
  abel

end Identities

/-! ### Canonical immersion projector and `TauCeti` Gauss equation bridge -/

section ImmersionProjector

/-- The Jacobian matrix `J i μ = (∂_μ f)(x)_i` of an embedding
`f : (Fin d → ℝ) → (Fin N → ℝ)`. -/
noncomputable def jacobian (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i μ ↦ tangentVec f μ x i

theorem jacobian_def (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) :
    jacobian f x = Matrix.of fun i μ ↦ tangentVec f μ x i := rfl

/-- The induced metric matrix `g = J^T J` whose `(μ, ν)` entry is `f_μ · f_ν`. -/
noncomputable def metricMatrix (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (jacobian f x)ᵀ * jacobian f x

theorem metricMatrix_def (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) :
    metricMatrix f x = (jacobian f x)ᵀ * jacobian f x := rfl

/-- The canonical orthogonal projector `P = J (J^T J)⁻¹ J^T` onto the tangent space of `f`. -/
noncomputable def immersionProj (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  jacobian f x * (metricMatrix f x)⁻¹ * (jacobian f x)ᵀ

theorem immersionProj_def (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) :
    immersionProj f x = jacobian f x * (metricMatrix f x)⁻¹ * (jacobian f x)ᵀ := rfl

/-- Entry `(μ, ν)` of `metricMatrix f x` equals `inducedMetric f μ ν x`. -/
theorem metricMatrix_apply (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) (μ ν : Fin d) :
    metricMatrix f x μ ν = inducedMetric f μ ν x := by
  simp only [metricMatrix_def, jacobian_def, inducedMetric_def, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, dotProduct]

/-- Symmetry of the induced metric matrix: `g^T = g`. -/
theorem metricMatrix_transpose (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) :
    (metricMatrix f x)ᵀ = metricMatrix f x := by
  rw [metricMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of the canonical tangent projector: `P^T = P`. -/
theorem immersionProj_transpose (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) :
    (immersionProj f x)ᵀ = immersionProj f x := by
  rw [immersionProj_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, metricMatrix_transpose, Matrix.mul_assoc]

/-- Action of the Jacobian on a coordinate tangent vector: `J *ᵥ v = Df(x)(v)`. -/
theorem jacobian_mulVec (f : (Fin d → ℝ) → (Fin N → ℝ)) (x v : Fin d → ℝ) :
    jacobian f x *ᵥ v = fderiv ℝ f x v := by
  have hv : v = ∑ μ : Fin d, v μ • Pi.single μ (1 : ℝ) := by
    ext ν
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp_rw [map_smul]
  ext i
  simp only [jacobian_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, tangentVec_def, partialDeriv_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Column `μ` of `jacobian f x` is `tangentVec f μ x`. -/
theorem jacobian_mulVec_single (f : (Fin d → ℝ) → (Fin N → ℝ)) (x : Fin d → ℝ) (μ : Fin d) :
    jacobian f x *ᵥ Pi.single μ 1 = tangentVec f μ x := by
  rw [jacobian_mulVec, tangentVec_def, partialDeriv_def]

/-- Nondegeneracy of the induced metric matrix `g = J^T J` is equivalent to injectivity of
`fderiv ℝ f x` (the immersion condition). -/
theorem isUnit_metricMatrix_iff_injective_fderiv {f : (Fin d → ℝ) → (Fin N → ℝ)}
    {x : Fin d → ℝ} :
    IsUnit (metricMatrix f x) ↔ Function.Injective (fderiv ℝ f x) := by
  have hker : ∀ v : Fin d → ℝ, metricMatrix f x *ᵥ v = 0 ↔ jacobian f x *ᵥ v = 0 := by
    intro v
    constructor
    · intro hv
      have hdot : v ⬝ᵥ (metricMatrix f x *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      have hsq : (jacobian f x *ᵥ v) ⬝ᵥ (jacobian f x *ᵥ v) = 0 := by
        simpa only [metricMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose] using hdot
      have hsum : ∑ i : Fin N, (jacobian f x *ᵥ v) i ^ 2 = 0 := by
        simpa only [dotProduct, sq] using hsq
      have hcomp : ∀ i ∈ (Finset.univ : Finset (Fin N)), (jacobian f x *ᵥ v) i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ((jacobian f x *ᵥ v) i)).mp hsum
      ext i
      exact sq_eq_zero_iff.mp (hcomp i (Finset.mem_univ i))
    · intro hv
      rw [metricMatrix_def, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hinj : Function.Injective (metricMatrix f x).mulVec ↔ Function.Injective (fderiv ℝ f x) := by
    constructor
    · intro hM u w huw
      have hdiff : fderiv ℝ f x (u - w) = 0 := by rw [map_sub, huw, sub_self]
      rw [← jacobian_mulVec, ← hker] at hdiff
      have h0 : (metricMatrix f x).mulVec (u - w) = (metricMatrix f x).mulVec 0 := by
        simpa only [Matrix.mulVec_zero] using hdiff
      exact sub_eq_zero.mp (hM h0)
    · intro hf u w huw
      have hdiff : (metricMatrix f x).mulVec (u - w) = 0 := by
        rw [Matrix.mulVec_sub, huw, sub_self]
      rw [hker, jacobian_mulVec] at hdiff
      have h0 : fderiv ℝ f x (u - w) = fderiv ℝ f x 0 := by simpa only [map_zero] using hdiff
      exact sub_eq_zero.mp (hf h0)
  exact Matrix.mulVec_injective_iff_isUnit.symm.trans hinj

/-- Idempotence `P^2 = P` of the canonical immersion projector when `Df(x)` is injective. -/
theorem immersionProj_idempotent {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hInj : Function.Injective (fderiv ℝ f x)) :
    immersionProj f x * immersionProj f x = immersionProj f x := by
  have hUnit : IsUnit (metricMatrix f x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_metricMatrix_iff_injective_fderiv.mpr hInj)
  rw [immersionProj_def]
  calc (jacobian f x * (metricMatrix f x)⁻¹ * (jacobian f x)ᵀ) *
        (jacobian f x * (metricMatrix f x)⁻¹ * (jacobian f x)ᵀ)
      = jacobian f x * ((metricMatrix f x)⁻¹ * metricMatrix f x) *
          (metricMatrix f x)⁻¹ * (jacobian f x)ᵀ := by
          rw [metricMatrix_def]; simp only [Matrix.mul_assoc]
    _ = jacobian f x * (metricMatrix f x)⁻¹ * (jacobian f x)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hUnit, Matrix.mul_one]

/-- The canonical immersion projector fixes every tangent vector `f_μ = ∂_μ f`. -/
theorem immersionProj_mulVec_tangentVec {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hInj : Function.Injective (fderiv ℝ f x)) (μ : Fin d) :
    immersionProj f x *ᵥ tangentVec f μ x = tangentVec f μ x := by
  have hUnit : IsUnit (metricMatrix f x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_metricMatrix_iff_injective_fderiv.mpr hInj)
  have hJ : immersionProj f x * jacobian f x = jacobian f x := by
    rw [immersionProj_def]
    simp only [Matrix.mul_assoc]
    rw [← metricMatrix_def, Matrix.nonsing_inv_mul _ hUnit, Matrix.mul_one]
  rw [← jacobian_mulVec_single, Matrix.mulVec_mulVec, hJ]

/-- For an immersion, `immersionProj f x *ᵥ w = 0` iff `w` is orthogonal to every tangent
vector `f_μ`. -/
theorem immersionProj_mulVec_eq_zero_iff {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hInj : Function.Injective (fderiv ℝ f x)) (w : Fin N → ℝ) :
    immersionProj f x *ᵥ w = 0 ↔ ∀ μ : Fin d, tangentVec f μ x ⬝ᵥ w = 0 := by
  constructor
  · intro hw μ
    calc tangentVec f μ x ⬝ᵥ w
        = (immersionProj f x *ᵥ tangentVec f μ x) ⬝ᵥ w := by
            rw [immersionProj_mulVec_tangentVec hInj μ]
      _ = tangentVec f μ x ⬝ᵥ (immersionProj f x *ᵥ w) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, immersionProj_transpose]
      _ = 0 := by rw [hw, dotProduct_zero]
  · intro horth
    have hJw : (jacobian f x)ᵀ *ᵥ w = 0 := by
      ext μ
      simpa only [Matrix.mulVec, Matrix.transpose_apply, jacobian_def, Matrix.of_apply,
        dotProduct, Pi.zero_apply] using horth μ
    rw [immersionProj_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJw,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- `C^m` regularity of the Jacobian matrix for a `C^k` map with `m + 1 ≤ k`. -/
theorem contDiffAt_jacobian {k m : ℕ∞ω} {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ k f x) (hkm : m + 1 ≤ k) :
    ContDiffAt ℝ m (jacobian f) x := by
  rw [contDiffAt_matrix_iff]
  intro i μ
  exact (contDiffAt_pi.mp (contDiffAt_partialDeriv hf hkm μ)) i

/-- `C^m` regularity of the induced metric matrix `g = J^T J` for `m + 1 ≤ k`. -/
theorem contDiffAt_metricMatrix {k m : ℕ∞ω} {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ k f x) (hkm : m + 1 ≤ k) :
    ContDiffAt ℝ m (metricMatrix f) x :=
  contDiffAt_matrix_mul (contDiffAt_transpose (contDiffAt_jacobian hf hkm))
    (contDiffAt_jacobian hf hkm)

/-- `C^m` regularity of the canonical immersion projector `P = J (J^T J)⁻¹ J^T` at an
immersion point (`m + 1 ≤ k`). -/
theorem contDiffAt_immersionProj {k m : ℕ∞ω} {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ k f x) (hkm : m + 1 ≤ k) (hInj : Function.Injective (fderiv ℝ f x)) :
    ContDiffAt ℝ m (immersionProj f) x :=
  contDiffAt_matrix_mul
    (contDiffAt_matrix_mul (contDiffAt_jacobian hf hkm)
      (contDiffAt_matrix_inv (contDiffAt_metricMatrix hf hkm)
        (isUnit_metricMatrix_iff_injective_fderiv.mpr hInj)))
    (contDiffAt_transpose (contDiffAt_jacobian hf hkm))

/-- Injectivity of `Df` persists on a neighborhood of an immersion point. -/
theorem eventually_injective_fderiv {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hInj : Function.Injective (fderiv ℝ f x)) :
    ∀ᶠ y in nhds x, Function.Injective (fderiv ℝ f y) := by
  have hdet_c : ContinuousAt (fun y ↦ (metricMatrix f y).det) x :=
    (contDiffAt_matrix_det (contDiffAt_metricMatrix hf (m := 0) (by norm_num))).continuousAt
  have hdet_ne : (metricMatrix f x).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_metricMatrix_iff_injective_fderiv.mpr hInj)).ne_zero
  exact (hdet_c.eventually_ne hdet_ne).mono fun y hy ↦
    isUnit_metricMatrix_iff_injective_fderiv.mp ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hy))

/-- Idempotence of `immersionProj f` persists on a neighborhood of an immersion point. -/
theorem eventually_immersionProj_idempotent {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hInj : Function.Injective (fderiv ℝ f x)) :
    ∀ᶠ y in nhds x, immersionProj f y * immersionProj f y = immersionProj f y :=
  (eventually_injective_fderiv hf hInj).mono fun _ hy ↦ immersionProj_idempotent hy

section TauCetiBridge

private noncomputable def wrapFDeriv (d N : ℕ) :
    ((Fin d → ℝ) →L[ℝ] (Fin N → ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦
        (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
          (T.comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)
      map_add' := fun T₁ T₂ ↦ by
        ext v i
        simp
      map_smul' := fun r T ↦ by
        ext v i
        simp }

private theorem fderiv_euclidean_comp {f : (Fin d → ℝ) → (Fin N → ℝ)}
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.equiv (Fin N) ℝ).symm (f (EuclideanSpace.equiv (Fin d) ℝ u))) v =
      wrapFDeriv d N (fderiv ℝ f (EuclideanSpace.equiv (Fin d) ℝ v)) := by
  let ed := EuclideanSpace.equiv (Fin d) ℝ
  let eN := EuclideanSpace.equiv (Fin N) ℝ
  change fderiv ℝ (eN.symm ∘ (f ∘ ed)) v = _
  rw [eN.symm.comp_fderiv, ed.comp_right_fderiv]
  rfl

private theorem fderiv_fderiv_euclidean_apply {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ fun u : EuclideanSpace ℝ (Fin d) ↦
        (EuclideanSpace.equiv (Fin N) ℝ).symm (f (EuclideanSpace.equiv (Fin d) ℝ u)))
      ((EuclideanSpace.equiv (Fin d) ℝ).symm x) v w =
      (EuclideanSpace.equiv (Fin N) ℝ).symm
        (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.equiv (Fin d) ℝ v)
          (EuclideanSpace.equiv (Fin d) ℝ w)) := by
  let ed := EuclideanSpace.equiv (Fin d) ℝ
  let eN := EuclideanSpace.equiv (Fin N) ℝ
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hed : HasFDerivAt ed (ed : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) (ed.symm x) :=
    ed.hasFDerivAt
  have hcomp : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin d) ↦ wrapFDeriv d N (fderiv ℝ f (ed u)))
      ((wrapFDeriv d N).comp ((fderiv ℝ (fderiv ℝ f) x).comp
        (ed : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)))) (ed.symm x) := by
    have hD' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (ed (ed.symm x)) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hD
    exact (wrapFDeriv d N).hasFDerivAt.comp (ed.symm x) (hD'.comp (ed.symm x) hed)
  have hfun : (fderiv ℝ fun u : EuclideanSpace ℝ (Fin d) ↦ eN.symm (f (ed u))) =
      fun u ↦ wrapFDeriv d N (fderiv ℝ f (ed u)) := funext fderiv_euclidean_comp
  rw [hfun, hcomp.fderiv]
  rfl

/-- Under the coordinate equivalence `eN = EuclideanSpace.equiv (Fin N) ℝ`, the canonical
immersion projector `immersionProj f x` corresponds to orthogonal projection onto the tangent
space `range (Df_E)` in `EuclideanSpace ℝ (Fin N)`. -/
theorem eN_symm_immersionProj_eq_starProjection {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hInj : Function.Injective (fderiv ℝ f x)) (w : Fin N → ℝ) :
    let ed := EuclideanSpace.equiv (Fin d) ℝ
    let eN := EuclideanSpace.equiv (Fin N) ℝ
    let fE := fun v : EuclideanSpace ℝ (Fin d) ↦ eN.symm (f (ed v))
    eN.symm (immersionProj f x *ᵥ w) =
      (fderiv ℝ fE (ed.symm x)).range.starProjection (eN.symm w) := by
  intro ed eN fE
  have hDfE : fderiv ℝ fE (ed.symm x) = wrapFDeriv d N (fderiv ℝ f x) := by
    change fderiv ℝ (fun u ↦ eN.symm (f (ed u))) (ed.symm x) =
      wrapFDeriv d N (fderiv ℝ f x)
    rw [fderiv_euclidean_comp (ed.symm x), ed.apply_symm_apply]
  have hmem : eN.symm (immersionProj f x *ᵥ w) ∈ (fderiv ℝ fE (ed.symm x)).range := by
    let u : Fin d → ℝ := (metricMatrix f x)⁻¹ *ᵥ ((jacobian f x)ᵀ *ᵥ w)
    refine ⟨ed.symm u, ?_⟩
    rw [hDfE]
    change eN.symm (fderiv ℝ f x (ed (ed.symm u))) = eN.symm (immersionProj f x *ᵥ w)
    rw [ed.apply_symm_apply, ← jacobian_mulVec]
    simp only [u, immersionProj_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_).symm
  rintro z ⟨u, rfl⟩
  rw [hDfE]
  change ⟪eN.symm w - eN.symm (immersionProj f x *ᵥ w),
    eN.symm (fderiv ℝ f x (ed u))⟫ = 0
  rw [← map_sub, EuclideanSpace.inner_eq_star_dotProduct, ← jacobian_mulVec]
  have hfix : immersionProj f x *ᵥ (jacobian f x *ᵥ ed u) = jacobian f x *ᵥ ed u := by
    have hUnit : IsUnit (metricMatrix f x).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_metricMatrix_iff_injective_fderiv.mpr hInj)
    have hJ : immersionProj f x * jacobian f x = jacobian f x := by
      rw [immersionProj_def]
      simp only [Matrix.mul_assoc]
      rw [← metricMatrix_def, Matrix.nonsing_inv_mul _ hUnit, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, hJ]
  simp only [star_trivial]
  change (jacobian f x *ᵥ ed u) ⬝ᵥ (w - immersionProj f x *ᵥ w) = 0
  rw [dotProduct_sub]
  calc (jacobian f x *ᵥ ed u) ⬝ᵥ w - (jacobian f x *ᵥ ed u) ⬝ᵥ (immersionProj f x *ᵥ w)
      = (jacobian f x *ᵥ ed u) ⬝ᵥ w -
          (immersionProj f x *ᵥ (jacobian f x *ᵥ ed u)) ⬝ᵥ w := by
        congr 1
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, immersionProj_transpose,
          dotProduct_comm]
    _ = 0 := by rw [hfix, sub_self]

/-- On coordinate tangent vectors `f_ν = ∂_ν f`, the matrix shape operator of `immersionProj f`
recovers minus the `TauCeti.secondFundamentalForm`: `S_μ f_ν = -B(e_μ, e_ν)`. -/
theorem shapeOp_immersionProj_mulVec_tangentVec {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hInj : Function.Injective (fderiv ℝ f x)) (μ ν : Fin d) :
    let ed := EuclideanSpace.equiv (Fin d) ℝ
    let eN := EuclideanSpace.equiv (Fin N) ℝ
    let fE := fun v : EuclideanSpace ℝ (Fin d) ↦ eN.symm (f (ed v))
    shapeOp (immersionProj f) μ x *ᵥ tangentVec f ν x =
      -eN (TauCeti.secondFundamentalForm ℝ fE (ed.symm x)
        (ed.symm (Pi.single μ 1)) (ed.symm (Pi.single ν 1))) := by
  intro ed eN fE
  have hP2 : ContDiffAt ℝ 1 (immersionProj f) x :=
    contDiffAt_immersionProj hf (m := 1) (by norm_num) hInj
  have hPdiff : DifferentiableAt ℝ (immersionProj f) x := hP2.differentiableAt (by simp)
  have hIdemx : immersionProj f x * immersionProj f x = immersionProj f x :=
    immersionProj_idempotent hInj
  have hfν_diff : DifferentiableAt ℝ (tangentVec f ν) x :=
    differentiableAt_partialDeriv hf ν
  have hInj_ev : ∀ᶠ y in nhds x, Function.Injective (fderiv ℝ f y) :=
    eventually_injective_fderiv (hf.of_le (by norm_num)) hInj
  have htan_ev : ∀ᶠ y in nhds x,
      immersionProj f y *ᵥ tangentVec f ν y = tangentVec f ν y :=
    hInj_ev.mono fun y hy ↦ immersionProj_mulVec_tangentVec hy ν
  have hcov1 := covDeriv_of_tangent hPdiff hIdemx hfν_diff htan_ev μ
  have hS : shapeOp (immersionProj f) μ x *ᵥ tangentVec f ν x =
      -(normalProj (immersionProj f) x *ᵥ partialDeriv μ (tangentVec f ν) x) := by
    rw [covDeriv_def] at hcov1
    rw [normalProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, neg_sub]
    exact eq_sub_of_add_eq' hcov1
  have hnorm_proj : eN.symm
      (normalProj (immersionProj f) x *ᵥ partialDeriv μ (tangentVec f ν) x) =
      (fderiv ℝ fE (ed.symm x)).rangeᗮ.starProjection
        (eN.symm (partialDeriv μ (tangentVec f ν) x)) := by
    have hsum := (fderiv ℝ fE (ed.symm x)).range.starProjection_add_starProjection_orthogonal
      (eN.symm (partialDeriv μ (tangentVec f ν) x))
    have hP_proj := eN_symm_immersionProj_eq_starProjection (f := f) (x := x) hInj
      (partialDeriv μ (tangentVec f ν) x)
    rw [normalProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
    have hsum' : (fderiv ℝ fE (ed.symm x)).rangeᗮ.starProjection
          (eN.symm (partialDeriv μ (tangentVec f ν) x)) =
        eN.symm (partialDeriv μ (tangentVec f ν) x) -
          (fderiv ℝ fE (ed.symm x)).range.starProjection
            (eN.symm (partialDeriv μ (tangentVec f ν) x)) :=
      eq_sub_of_add_eq' hsum
    rw [hsum', hP_proj]
  have hB : TauCeti.secondFundamentalForm ℝ fE (ed.symm x)
      (ed.symm (Pi.single μ 1)) (ed.symm (Pi.single ν 1)) =
      (fderiv ℝ fE (ed.symm x)).rangeᗮ.starProjection
        (eN.symm (partialDeriv μ (tangentVec f ν) x)) := by
    rw [TauCeti.secondFundamentalForm_apply, fderiv_fderiv_euclidean_apply hf]
    rw [ed.apply_symm_apply, ed.apply_symm_apply]
    have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hpd : partialDeriv μ (tangentVec f ν) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single μ 1) (Pi.single ν 1) := by
      have hL : tangentVec f ν = fun y ↦
          (ContinuousLinearMap.apply ℝ (Fin N → ℝ) (Pi.single ν 1)) (fderiv ℝ f y) := rfl
      rw [hL, partialDeriv_comp_clm _ hD μ]
      rfl
    rw [hpd]
  have hnorm_rhs : normalProj (immersionProj f) x *ᵥ partialDeriv μ (tangentVec f ν) x =
      eN (TauCeti.secondFundamentalForm ℝ fE (ed.symm x)
        (ed.symm (Pi.single μ 1)) (ed.symm (Pi.single ν 1))) := by
    have h1 := congrArg eN hnorm_proj
    rw [eN.apply_symm_apply, ← hB] at h1
    exact h1
  rw [hS, hnorm_rhs]

/-- On any normal vector `n` (`P n = 0`), the matrix shape operator of `immersionProj f` acts as
the differential of the immersion composed with `TauCeti.shapeOperator`:
`S_μ n = Df_E(S_n e_μ)`. -/
theorem shapeOp_immersionProj_mulVec_normal {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hInj : Function.Injective (fderiv ℝ f x)) (μ : Fin d)
    {n : Fin N → ℝ} (hn : immersionProj f x *ᵥ n = 0) :
    let ed := EuclideanSpace.equiv (Fin d) ℝ
    let eN := EuclideanSpace.equiv (Fin N) ℝ
    let fE := fun v : EuclideanSpace ℝ (Fin d) ↦ eN.symm (f (ed v))
    shapeOp (immersionProj f) μ x *ᵥ n =
      eN (fderiv ℝ fE (ed.symm x)
        (TauCeti.shapeOperator fE (ed.symm x) (eN.symm n) (ed.symm (Pi.single μ 1)))) := by
  intro ed eN fE
  have hP2 : ContDiffAt ℝ 1 (immersionProj f) x :=
    contDiffAt_immersionProj hf (m := 1) (by norm_num) hInj
  have hPdiff : DifferentiableAt ℝ (immersionProj f) x := hP2.differentiableAt (by simp)
  have hIdem_ev : ∀ᶠ y in nhds x, immersionProj f y * immersionProj f y = immersionProj f y :=
    eventually_immersionProj_idempotent (hf.of_le (by norm_num)) hInj
  have hSymm_ev : ∀ᶠ y in nhds x, (immersionProj f y)ᵀ = immersionProj f y :=
    Filter.Eventually.of_forall (immersionProj_transpose f)
  have hSskew : (shapeOp (immersionProj f) μ x)ᵀ = -shapeOp (immersionProj f) μ x :=
    shapeOp_skewSymmetric hPdiff hSymm_ev hIdem_ev μ
  have hnorm_n : normalProj (immersionProj f) x *ᵥ n = n := by
    rw [normalProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, hn, sub_zero]
  have hSn_tan : immersionProj f x *ᵥ (shapeOp (immersionProj f) μ x *ᵥ n) =
      shapeOp (immersionProj f) μ x *ᵥ n :=
    shapeOp_maps_normal_to_tangent hPdiff hIdem_ev μ hnorm_n
  -- Both `eN.symm (S_μ n)` and `Df_E (shapeOperator ...)` lie in the tangent space `range Df_E`
  have hDfE : fderiv ℝ fE (ed.symm x) = wrapFDeriv d N (fderiv ℝ f x) := by
    change fderiv ℝ (fun u ↦ eN.symm (f (ed u))) (ed.symm x) =
      wrapFDeriv d N (fderiv ℝ f x)
    rw [fderiv_euclidean_comp (ed.symm x), ed.apply_symm_apply]
  have hInjE : Function.Injective (fderiv ℝ fE (ed.symm x)) := by
    intro u w huw
    rw [hDfE] at huw
    exact ed.injective (hInj (eN.symm.injective huw))
  have hmem_Sn :
      eN.symm (shapeOp (immersionProj f) μ x *ᵥ n) ∈ (fderiv ℝ fE (ed.symm x)).range := by
    have hP_proj := eN_symm_immersionProj_eq_starProjection (f := f) (x := x) hInj
      (shapeOp (immersionProj f) μ x *ᵥ n)
    rw [hSn_tan] at hP_proj
    rw [hP_proj]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨u, hu⟩ := hmem_Sn
  have hu' : fderiv ℝ fE (ed.symm x) u =
      eN.symm (shapeOp (immersionProj f) μ x *ᵥ n) := hu
  have hu_eq : u = TauCeti.shapeOperator fE (ed.symm x) (eN.symm n) (ed.symm (Pi.single μ 1)) := by
    refine TauCeti.eq_of_forall_inner_comp (L := (fderiv ℝ fE (ed.symm x)).toLinearMap) hInjE ?_
    intro w
    change ⟪fderiv ℝ fE (ed.symm x) u, fderiv ℝ fE (ed.symm x) w⟫ =
      ⟪fderiv ℝ fE (ed.symm x)
          (TauCeti.shapeOperator fE (ed.symm x) (eN.symm n) (ed.symm (Pi.single μ 1))),
        fderiv ℝ fE (ed.symm x) w⟫
    rw [TauCeti.inner_fderiv_shapeOperator_apply hInjE, hu']
    have hw_exp : ed w = ∑ ν : Fin d, (ed w ν) • Pi.single ν (1 : ℝ) := by
      ext ν
      simp [Finset.sum_apply, Pi.single_apply]
    have hwE : w = ∑ ν : Fin d, (ed w ν) • ed.symm (Pi.single ν (1 : ℝ)) := by
      apply ed.injective
      simp_rw [map_sum, map_smul, ed.apply_symm_apply]
      exact hw_exp
    conv_lhs => rw [hwE]
    conv_rhs => rw [hwE]
    simp_rw [map_sum, map_smul, inner_sum, real_inner_smul_right]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    congr 1
    have hDfν : fderiv ℝ fE (ed.symm x) (ed.symm (Pi.single ν 1)) =
        eN.symm (tangentVec f ν x) := by
      rw [hDfE]
      change eN.symm (fderiv ℝ f x (ed (ed.symm (Pi.single ν 1)))) = _
      rw [ed.apply_symm_apply, tangentVec_def, partialDeriv_def]
    rw [hDfν, EuclideanSpace.inner_eq_star_dotProduct]
    have hSν := shapeOp_immersionProj_mulVec_tangentVec hf hInj μ ν
    change (tangentVec f ν x) ⬝ᵥ (shapeOp (immersionProj f) μ x *ᵥ n) =
      ⟪eN.symm n, TauCeti.secondFundamentalForm ℝ fE (ed.symm x)
        (ed.symm (Pi.single μ 1)) (ed.symm (Pi.single ν 1))⟫
    have hdot : tangentVec f ν x ⬝ᵥ (shapeOp (immersionProj f) μ x *ᵥ n) =
        -(shapeOp (immersionProj f) μ x *ᵥ tangentVec f ν x) ⬝ᵥ n := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSskew, Matrix.neg_mulVec,
        neg_dotProduct]
    rw [hdot, hSν]
    simp only [neg_neg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change eN (TauCeti.secondFundamentalForm ℝ fE (ed.symm x)
      (ed.symm (Pi.single μ 1)) (ed.symm (Pi.single ν 1))) ⬝ᵥ n =
      eN (TauCeti.secondFundamentalForm ℝ fE (ed.symm x)
      (ed.symm (Pi.single μ 1)) (ed.symm (Pi.single ν 1))) ⬝ᵥ n
    rfl
  rw [← hu_eq]
  have := congrArg eN hu
  rw [eN.apply_symm_apply] at this
  exact this.symm

/-- **Gauss equation** for the canonical immersion projector `P = J (J^T J)⁻¹ J^T`:
`R_{ρσμν} = ⟨B(e_μ, e_ρ), B(e_ν, e_σ)⟩ - ⟨B(e_ν, e_ρ), B(e_μ, e_σ)⟩`,
where `B = TauCeti.secondFundamentalForm ℝ f_E (ed⁻¹ x)`. -/
theorem gauss_equation_immersionProj {f : (Fin d → ℝ) → (Fin N → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hInj : Function.Injective (fderiv ℝ f x))
    (ρ σ μ ν : Fin d) :
    let ed := EuclideanSpace.equiv (Fin d) ℝ
    let eN := EuclideanSpace.equiv (Fin N) ℝ
    let fE := fun v : EuclideanSpace ℝ (Fin d) ↦ eN.symm (f (ed v))
    let B := TauCeti.secondFundamentalForm ℝ fE (ed.symm x)
    intrinsicCurvature f (immersionProj f) ρ σ μ ν x =
      ⟪B (ed.symm (Pi.single μ 1)) (ed.symm (Pi.single ρ 1)),
        B (ed.symm (Pi.single ν 1)) (ed.symm (Pi.single σ 1))⟫ -
      ⟪B (ed.symm (Pi.single ν 1)) (ed.symm (Pi.single ρ 1)),
        B (ed.symm (Pi.single μ 1)) (ed.symm (Pi.single σ 1))⟫ := by
  intro ed eN fE B
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hP2 : ContDiffAt ℝ 2 (immersionProj f) x :=
    contDiffAt_immersionProj hf (m := 2) (by norm_num) hInj
  have hPdiff : DifferentiableAt ℝ (immersionProj f) x := hP2.differentiableAt (by simp)
  have hIdem_ev : ∀ᶠ y in nhds x, immersionProj f y * immersionProj f y = immersionProj f y :=
    eventually_immersionProj_idempotent (hf.of_le (by norm_num)) hInj
  have hSymm_ev : ∀ᶠ y in nhds x, (immersionProj f y)ᵀ = immersionProj f y :=
    Filter.Eventually.of_forall (immersionProj_transpose f)
  have hSskew : ∀ α : Fin d, (shapeOp (immersionProj f) α x)ᵀ = -shapeOp (immersionProj f) α x :=
    shapeOp_skewSymmetric hPdiff hSymm_ev hIdem_ev
  rw [intrinsicCurvature_def, curvature_eq_neg_comm_shapeOp hP2 hIdem_ev μ ν, matComm_def,
    Matrix.neg_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_neg, dotProduct_sub]
  have hpair : ∀ α β : Fin d,
      tangentVec f ρ x ⬝ᵥ (shapeOp (immersionProj f) α x *ᵥ
        (shapeOp (immersionProj f) β x *ᵥ tangentVec f σ x)) =
      -⟪B (ed.symm (Pi.single α 1)) (ed.symm (Pi.single ρ 1)),
        B (ed.symm (Pi.single β 1)) (ed.symm (Pi.single σ 1))⟫ := by
    intro α β
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSskew α, Matrix.neg_mulVec,
      neg_dotProduct, shapeOp_immersionProj_mulVec_tangentVec hf2 hInj α ρ,
      shapeOp_immersionProj_mulVec_tangentVec hf2 hInj β σ, neg_dotProduct, dotProduct_neg, neg_neg]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change eN (B (ed.symm (Pi.single α 1)) (ed.symm (Pi.single ρ 1))) ⬝ᵥ
        eN (B (ed.symm (Pi.single β 1)) (ed.symm (Pi.single σ 1))) =
      (B (ed.symm (Pi.single β 1)) (ed.symm (Pi.single σ 1))).ofLp ⬝ᵥ
        (B (ed.symm (Pi.single α 1)) (ed.symm (Pi.single ρ 1))).ofLp
    exact dotProduct_comm _ _
  rw [hpair μ ν, hpair ν μ]
  ring

end TauCetiBridge

end ImmersionProjector

/-! ### Curved non-flat embedded surface witness: upper hemisphere of `S²` -/

section HemisphereWitness

/-- Local graph chart `(y_0, y_1) ↦ (y_0, y_1, √(1 - y_0^2 - y_1^2))` of the unit 2-sphere
in `ℝ³`. -/
noncomputable def hemisphereChart (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![y 0, y 1, Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)]

theorem hemisphereChart_def (y : Fin 2 → ℝ) :
    hemisphereChart y = ![y 0, y 1, Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)] := rfl

private theorem hemisphereChart_contDiffAt_zero :
    ContDiffAt ℝ 3 hemisphereChart 0 := by
  have hp0 : ContDiffAt ℝ 3 (fun y : Fin 2 → ℝ ↦ y 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 3 (fun y : Fin 2 → ℝ ↦ y 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt
  have hg : ContDiffAt ℝ 3 (fun y : Fin 2 → ℝ ↦ 1 - y 0 ^ 2 - y 1 ^ 2) 0 :=
    ((contDiffAt_const.sub (hp0.pow 2)).sub (hp1.pow 2))
  have hsqrt : ContDiffAt ℝ 3 (fun y : Fin 2 → ℝ ↦ Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)) 0 :=
    hg.sqrt (by norm_num)
  refine contDiffAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hp0
  · exact hp1
  · exact hsqrt

private theorem hemisphereChart_contDiffAt_near_zero :
    ∀ᶠ y : Fin 2 → ℝ in nhds 0,
      1 - y 0 ^ 2 - y 1 ^ 2 ≠ 0 ∧ ContDiffAt ℝ 2 hemisphereChart y := by
  have hc : Continuous (fun y : Fin 2 → ℝ ↦ 1 - y 0 ^ 2 - y 1 ^ 2) :=
    (continuous_const.sub ((continuous_apply 0).pow 2)).sub ((continuous_apply 1).pow 2)
  filter_upwards [(hc.continuousAt (x := (0 : Fin 2 → ℝ))).eventually_ne (y := (0 : ℝ))
    (by norm_num)] with y hy
  refine ⟨hy, ?_⟩
  have hp0 : ContDiffAt ℝ 2 (fun z : Fin 2 → ℝ ↦ z 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 2 (fun z : Fin 2 → ℝ ↦ z 1) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt
  have hsqrt : ContDiffAt ℝ 2 (fun z : Fin 2 → ℝ ↦ Real.sqrt (1 - z 0 ^ 2 - z 1 ^ 2)) y :=
    ((contDiffAt_const.sub (hp0.pow 2)).sub (hp1.pow 2)).sqrt hy
  refine contDiffAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hp0
  · exact hp1
  · exact hsqrt

private theorem hemisphereChart_tangentVec_near_zero {y : Fin 2 → ℝ}
    (hy_ne : 1 - y 0 ^ 2 - y 1 ^ 2 ≠ 0) (hy_cd : ContDiffAt ℝ 2 hemisphereChart y) (ν : Fin 2) :
    tangentVec hemisphereChart ν y =
      ![if ν = 0 then 1 else 0, if ν = 1 then 1 else 0,
        -(y ν / Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2))] := by
  have hdiff : DifferentiableAt ℝ hemisphereChart y := hy_cd.differentiableAt (by simp)
  have hp0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
  have hg_eq : (fun z : Fin 2 → ℝ ↦ 1 - z 0 ^ 2 - z 1 ^ 2) =
      fun z ↦ 1 - z 0 * z 0 - z 1 * z 1 := by
    funext z; simp [sq]
  have h0_diff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0 * z 0) y := hp0.fun_mul hp0
  have h1_diff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1 * z 1) y := hp1.fun_mul hp1
  have h10_diff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ 1 - z 0 * z 0) y :=
    (differentiableAt_const (1 : ℝ)).fun_sub h0_diff
  have hg_diff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ 1 - z 0 ^ 2 - z 1 ^ 2) y := by
    rw [hg_eq]
    exact h10_diff.fun_sub h1_diff
  have hdg : partialDeriv ν (fun z : Fin 2 → ℝ ↦ 1 - z 0 ^ 2 - z 1 ^ 2) y = -(2 * y ν) := by
    rw [hg_eq, partialDeriv_sub h10_diff h1_diff ν,
      partialDeriv_sub (differentiableAt_const (1 : ℝ)) h0_diff ν, partialDeriv_const]
    have hd0 : partialDeriv ν (fun z : Fin 2 → ℝ ↦ z 0 * z 0) y =
        if (0 : Fin 2) = ν then 2 * y 0 else 0 := by
      change partialDeriv ν (fun z : Fin 2 → ℝ ↦ z 0 • z 0) y = _
      rw [partialDeriv_smul hp0 hp0 ν, partialDeriv_coord, smul_eq_mul, smul_eq_mul]
      split_ifs <;> ring
    have hd1 : partialDeriv ν (fun z : Fin 2 → ℝ ↦ z 1 * z 1) y =
        if (1 : Fin 2) = ν then 2 * y 1 else 0 := by
      change partialDeriv ν (fun z : Fin 2 → ℝ ↦ z 1 • z 1) y = _
      rw [partialDeriv_smul hp1 hp1 ν, partialDeriv_coord, smul_eq_mul, smul_eq_mul]
      split_ifs <;> ring
    rw [hd0, hd1]
    fin_cases ν <;> simp
  ext i
  rw [tangentVec_def]
  have hi : partialDeriv ν hemisphereChart y i =
      partialDeriv ν (fun z ↦ hemisphereChart z i) y :=
    (partialDeriv_comp_clm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) hdiff ν).symm
  rw [hi]
  fin_cases i
  · change partialDeriv ν (fun z : Fin 2 → ℝ ↦ z 0) y = _
    rw [partialDeriv_coord]; fin_cases ν <;> simp
  · change partialDeriv ν (fun z : Fin 2 → ℝ ↦ z 1) y = _
    rw [partialDeriv_coord]; fin_cases ν <;> simp
  · change partialDeriv ν (fun z : Fin 2 → ℝ ↦ Real.sqrt (1 - z 0 ^ 2 - z 1 ^ 2)) y = _
    rw [partialDeriv_comp_real (Real.hasDerivAt_sqrt hy_ne) hg_diff ν, hdg, smul_eq_mul]
    simp [div_eq_mul_inv]
    ring

private theorem hemisphereChart_tangentVec_zero (μ : Fin 2) :
    tangentVec hemisphereChart μ 0 = if μ = 0 then ![1, 0, 0] else ![0, 1, 0] := by
  have h := hemisphereChart_tangentVec_near_zero (y := (0 : Fin 2 → ℝ)) (by norm_num)
    (hemisphereChart_contDiffAt_zero.of_le (by norm_num)) μ
  rw [h]
  fin_cases μ <;> simp

private theorem hemisphereChart_secondDeriv_zero (μ ν : Fin 2) :
    partialDeriv μ (tangentVec hemisphereChart ν) 0 =
      ![0, 0, if μ = ν then -1 else 0] := by
  have hdiff : DifferentiableAt ℝ (tangentVec hemisphereChart ν) 0 :=
    differentiableAt_partialDeriv (hemisphereChart_contDiffAt_zero.of_le (by norm_num)) ν
  have htan_ev : ∀ᶠ y : Fin 2 → ℝ in nhds 0, tangentVec hemisphereChart ν y =
      ![if ν = 0 then 1 else 0, if ν = 1 then 1 else 0,
        -(y ν / Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2))] :=
    hemisphereChart_contDiffAt_near_zero.mono fun _ hy ↦
      hemisphereChart_tangentVec_near_zero hy.1 hy.2 ν
  have hp0 : ContDiffAt ℝ 1 (fun z : Fin 2 → ℝ ↦ z 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 1 (fun z : Fin 2 → ℝ ↦ z 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt
  have hinv_diff :
      DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ (Real.sqrt (1 - z 0 ^ 2 - z 1 ^ 2))⁻¹) 0 := by
    have hsqrt : ContDiffAt ℝ 1 (fun z : Fin 2 → ℝ ↦ Real.sqrt (1 - z 0 ^ 2 - z 1 ^ 2)) 0 :=
      ((contDiffAt_const.sub (hp0.pow 2)).sub (hp1.pow 2)).sqrt (by norm_num)
    exact (hsqrt.inv (by norm_num)).differentiableAt (by simp)
  have hc_diff : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ -(z ν)) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) ν).differentiableAt.neg
  ext i
  have hi : partialDeriv μ (tangentVec hemisphereChart ν) 0 i =
      partialDeriv μ (fun y ↦ tangentVec hemisphereChart ν y i) 0 :=
    (partialDeriv_comp_clm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) hdiff μ).symm
  rw [hi, partialDeriv_congr_of_eventuallyEq (htan_ev.mono fun y hy ↦ congrFun hy i) μ]
  fin_cases i
  · change partialDeriv μ (fun _ : Fin 2 → ℝ ↦ if ν = 0 then (1 : ℝ) else 0) 0 = _
    rw [partialDeriv_const]; simp
  · change partialDeriv μ (fun _ : Fin 2 → ℝ ↦ if ν = 1 then (1 : ℝ) else 0) 0 = _
    rw [partialDeriv_const]; simp
  · change partialDeriv μ (fun z : Fin 2 → ℝ ↦ -(z ν / Real.sqrt (1 - z 0 ^ 2 - z 1 ^ 2))) 0 = _
    have hmul_eq : (fun z : Fin 2 → ℝ ↦ -(z ν / Real.sqrt (1 - z 0 ^ 2 - z 1 ^ 2))) =
        fun z ↦ -(z ν) • (Real.sqrt (1 - z 0 ^ 2 - z 1 ^ 2))⁻¹ := by
      funext z; simp [div_eq_mul_inv]
    rw [hmul_eq, partialDeriv_smul hc_diff hinv_diff μ, partialDeriv_neg, partialDeriv_coord]
    fin_cases μ <;> fin_cases ν <;> simp

/-- Concrete curved non-flat embedded surface witness on the unit 2-sphere `S² ⊂ ℝ³`:
at the north pole `0`, `metricMatrix = I`, `shapeOp ≠ 0`, `curvature ≠ 0`, and the intrinsic
Gaussian curvature satisfies `R_{0101}(0) = 1`. -/
theorem hemisphere_curved_witness :
    metricMatrix hemisphereChart 0 = 1 ∧
    shapeOp (immersionProj hemisphereChart) 0 0 ≠ 0 ∧
    curvature (immersionProj hemisphereChart) 0 1 0 ≠ 0 ∧
    intrinsicCurvature hemisphereChart (immersionProj hemisphereChart) 0 1 0 1 0 = 1 := by
  have hmet : metricMatrix hemisphereChart 0 = 1 := by
    ext μ ν
    rw [metricMatrix_apply, inducedMetric_def, hemisphereChart_tangentVec_zero μ,
      hemisphereChart_tangentVec_zero ν]
    fin_cases μ <;> fin_cases ν <;> simp [dotProduct, Fin.sum_univ_three]
  have hInj : Function.Injective (fderiv ℝ hemisphereChart 0) :=
    isUnit_metricMatrix_iff_injective_fderiv.mp (hmet ▸ isUnit_one)
  have hf3 : ContDiffAt ℝ 3 hemisphereChart 0 := hemisphereChart_contDiffAt_zero
  have hf2 : ContDiffAt ℝ 2 hemisphereChart 0 := hf3.of_le (by norm_num)
  have hProj : immersionProj hemisphereChart 0 =
      Matrix.of (fun i j : Fin 3 ↦ if i = j ∧ i.val < 2 then (1 : ℝ) else 0) := by
    ext i j
    rw [immersionProj_def, hmet, inv_one, Matrix.mul_one]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, jacobian_def, Matrix.of_apply,
      hemisphereChart_tangentVec_zero, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  have hProj_mul : ∀ w : Fin 3 → ℝ,
      normalProj (immersionProj hemisphereChart) 0 *ᵥ w = ![0, 0, w 2] := by
    intro w
    ext i
    rw [normalProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hProj]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three]
    fin_cases i <;> simp
  have hB : ∀ μ ν : Fin 2,
      (EuclideanSpace.equiv (Fin 3) ℝ) (TauCeti.secondFundamentalForm ℝ
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
          (hemisphereChart (EuclideanSpace.equiv (Fin 2) ℝ v)))
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm 0)
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single μ 1))
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single ν 1))) =
      ![0, 0, if μ = ν then -1 else 0] := by
    intro μ ν
    have hS := shapeOp_immersionProj_mulVec_tangentVec hf2 hInj μ ν
    have hS' : shapeOp (immersionProj hemisphereChart) μ 0 *ᵥ tangentVec hemisphereChart ν 0 =
        -(normalProj (immersionProj hemisphereChart) 0 *ᵥ
          partialDeriv μ (tangentVec hemisphereChart ν) 0) := by
      have hPdiff : DifferentiableAt ℝ (immersionProj hemisphereChart) 0 :=
        (contDiffAt_immersionProj (d := 2) (N := 3) hf2 (m := 1)
          (by norm_num) hInj).differentiableAt (by simp)
      have hcov := covDeriv_of_tangent hPdiff (immersionProj_idempotent hInj)
        (differentiableAt_partialDeriv hf2 ν)
        ((eventually_injective_fderiv (hf2.of_le (by norm_num)) hInj).mono fun y hy ↦
          immersionProj_mulVec_tangentVec hy ν) μ
      rw [covDeriv_def] at hcov
      rw [normalProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, neg_sub]
      exact eq_sub_of_add_eq' hcov
    have hBeq := neg_inj.mp (hS.symm.trans hS')
    rw [hBeq, hProj_mul, hemisphereChart_secondDeriv_zero μ ν]
    simp
  have hgauss := gauss_equation_immersionProj hf3 hInj 0 1 0 1
  have hR0101 :
      intrinsicCurvature hemisphereChart (immersionProj hemisphereChart) 0 1 0 1 0 = 1 := by
    rw [hgauss]
    have h00 := hB 0 0
    have h11 := hB 1 1
    have h10 := hB 1 0
    have h01 := hB 0 1
    have hinner : ∀ u v : EuclideanSpace ℝ (Fin 3),
        ⟪u, v⟫ = (EuclideanSpace.equiv (Fin 3) ℝ u) ⬝ᵥ (EuclideanSpace.equiv (Fin 3) ℝ v) := by
      intro u v
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [hinner, hinner, h00, h11, h10, h01]
    simp [dotProduct, Fin.sum_univ_three]
  have hCurv_ne : curvature (immersionProj hemisphereChart) 0 1 0 ≠ 0 := by
    intro h0
    have hR0 :
        intrinsicCurvature hemisphereChart (immersionProj hemisphereChart) 0 1 0 1 0 = 0 := by
      rw [intrinsicCurvature_def, h0, Matrix.zero_mulVec, dotProduct_zero]
    linarith
  have hS0_ne : shapeOp (immersionProj hemisphereChart) 0 0 ≠ 0 := by
    intro h0
    have hS0 := shapeOp_immersionProj_mulVec_tangentVec hf2 hInj 0 0
    have hdot : (shapeOp (immersionProj hemisphereChart) 0 0 *ᵥ tangentVec hemisphereChart 0 0) 2 =
        1 := by
      rw [hS0, Pi.neg_apply]
      have hval : (EuclideanSpace.equiv (Fin 3) ℝ
          (TauCeti.secondFundamentalForm ℝ
            (fun v : EuclideanSpace ℝ (Fin 2) ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
              (hemisphereChart (EuclideanSpace.equiv (Fin 2) ℝ v)))
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm 0)
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single 0 1))
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single 0 1)))) 2 = -1 := by
        simpa using congrFun (hB 0 0) 2
      change -((EuclideanSpace.equiv (Fin 3) ℝ _) 2) = 1
      rw [hval]
      norm_num
    rw [h0, Matrix.zero_mulVec, Pi.zero_apply] at hdot
    norm_num at hdot
  exact ⟨hmet, hS0_ne, hCurv_ne, hR0101⟩

end HemisphereWitness

end Papers.arxiv_2210_08222.Embedded
