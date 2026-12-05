module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient

/-!
# Pointwise Carleman Estimate for Divergence-Form Elliptic Operators

Formalizes Section 3, Theorem 3.1 (`\label{thmCarpointwise}`, `\eqref{CarEst}`–
`\eqref{divU}`) of `arXiv:2206.09824`:

* `EllipticMatrixField`, `ellipticMatrixField_id`: symmetric uniformly elliptic $C^2$ matrix
  fields on $\overline{\Omega}$.
* `ellipticDivOp`, `ellipticDivOp_id`: the divergence-form operator
  $\mathrm{div}(A(\mathbf{x})\nabla u(\mathbf{x}))$ and its specialization to the Laplacian
  when $A = I_d$.
* Steps 1–2 conjugation and quadratic flux estimates (`step1_conjugation_bound`,
  `step2_estimate_I1`, `pointwise_carleman_flux_bound`) for the pointwise Carleman estimate.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`), Section 3
(`\label{sec_Car}`, `\eqref{ellipic_matrix}`, and Steps 1–2 of the proof of Theorem 3.1
`\label{thmCarpointwise}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Uniformly Elliptic Matrix Fields and Divergence-Form Operators -/

section EllipticOperator

variable {d : ℕ}

/-- Uniformly elliptic, symmetric $C^2$ matrix field
$A \colon \overline{\Omega} \to \mathcal{L}(\mathbb{R}^d, \mathbb{R}^d)$ on $\overline{\Omega}$
with ellipticity constant $\Lambda > 0$. -/
def EllipticMatrixField (Ω : Set (EuclideanSpace ℝ (Fin d))) (Λ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Prop :=
  0 < Λ ∧ (∀ x ∈ closure Ω, ContDiffAt ℝ 2 A x) ∧
    (∀ x ∈ closure Ω, ∀ ξ η, ⟪A x ξ, η⟫_ℝ = ⟪ξ, A x η⟫_ℝ) ∧
    (∀ x ∈ closure Ω, ∀ ξ, Λ⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ ∧ ⟪A x ξ, ξ⟫_ℝ ≤ Λ * ‖ξ‖ ^ 2)

/-- Definitional unfolding of `EllipticMatrixField`. -/
theorem ellipticMatrixField_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (Λ : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EllipticMatrixField Ω Λ A =
      (0 < Λ ∧ (∀ x ∈ closure Ω, ContDiffAt ℝ 2 A x) ∧
        (∀ x ∈ closure Ω, ∀ ξ η, ⟪A x ξ, η⟫_ℝ = ⟪ξ, A x η⟫_ℝ) ∧
        (∀ x ∈ closure Ω, ∀ ξ, Λ⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ ∧ ⟪A x ξ, ξ⟫_ℝ ≤ Λ * ‖ξ‖ ^ 2)) := by
  rw [EllipticMatrixField]

/-- Equivalence characterization of `EllipticMatrixField`. -/
@[simp, grind =]
theorem ellipticMatrixField_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {Λ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} :
    EllipticMatrixField Ω Λ A ↔
      0 < Λ ∧ (∀ x ∈ closure Ω, ContDiffAt ℝ 2 A x) ∧
        (∀ x ∈ closure Ω, ∀ ξ η, ⟪A x ξ, η⟫_ℝ = ⟪ξ, A x η⟫_ℝ) ∧
        (∀ x ∈ closure Ω, ∀ ξ, Λ⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ ∧ ⟪A x ξ, ξ⟫_ℝ ≤ Λ * ‖ξ‖ ^ 2) := by
  rw [ellipticMatrixField_def]

/-- The constant identity operator is a uniformly elliptic matrix field with $\Lambda = 1$. -/
theorem ellipticMatrixField_id (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    EllipticMatrixField Ω 1 (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
  rw [ellipticMatrixField_iff]
  refine ⟨zero_lt_one, fun _ _ ↦ contDiff_const.contDiffAt, fun _ _ _ _ ↦ rfl, fun _ _ ξ ↦ ?_⟩
  rw [inv_one, one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact ⟨le_rfl, le_rfl⟩

/-- Second-order divergence-form elliptic operator
$\mathrm{div}(A(\mathbf{x})\nabla u(\mathbf{x}))$. -/
def ellipticDivOp
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.PDE.divVec (fun y ↦ A y (gradient u y)) x

/-- Definitional unfolding of `ellipticDivOp`. -/
theorem ellipticDivOp_def
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDivOp A u x = TauCeti.PDE.divVec (fun y ↦ A y (gradient u y)) x := by
  rw [ellipticDivOp]

/-- Evaluation of `ellipticDivOp`. -/
@[simp]
theorem ellipticDivOp_apply
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDivOp A u x = TauCeti.PDE.divVec (fun y ↦ A y (gradient u y)) x := by
  rw [ellipticDivOp_def]

/-- When $A = I_d$, `ellipticDivOp` reduces to the Euclidean Laplacian on $C^2$ functions. -/
theorem ellipticDivOp_id {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    ellipticDivOp (fun _ ↦ ContinuousLinearMap.id ℝ _) u x = Laplacian.laplacian u x := by
  rw [ellipticDivOp_apply]
  exact TauCeti.PDE.divVec_gradient_eq_laplacian hu

end EllipticOperator

/-! ### Calculus and Coordinate Helpers for Theorem 3.1 -/

section CarlemanHelpers

variable {d : ℕ}

/-- Neighborhood congruence for `TauCeti.PDE.divVec`. -/
theorem divVec_congr_nhds {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (h : F =ᶠ[𝓝 x] G) :
    divVec F x = divVec G x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ), h.fderiv_eq]

/-- Product rule for `gradient` on `EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y * g y) x = g x • gradient f x + f x • gradient g x := by
  have hfg : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  have hgrad : HasGradientAt (fun y ↦ f y * g y)
      (g x • gradient f x + f x • gradient g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfg using 1
    ext v
    simp only [map_add, map_smul, InnerProductSpace.toDual_apply_apply, add_apply,
      smul_apply, smul_eq_mul,
      (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv,
      (hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).fderiv]
    ring
  exact hgrad.gradient

/-- Smoothness of `carlemanHalfWeight` away from `x₀`. -/
theorem contDiffAt_carlemanHalfWeight (lam β : ℝ) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ x₀) :
    ContDiffAt ℝ ∞ (carlemanHalfWeight lam β x₀) x :=
  ((contDiffAt_carlemanRadius_rpow hx (-β)).const_smul lam).exp

/-- Gradient formula for `carlemanHalfWeight` away from `x₀`. -/
theorem gradient_carlemanHalfWeight (lam β : ℝ) {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ x₀) :
    gradient (carlemanHalfWeight lam β x₀) x =
      (-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
        carlemanHalfWeight lam β x₀ x) • (x - x₀) := by
  have h := gradient_carlemanNegHalfWeight (-lam) β hx
  have heq : carlemanNegHalfWeight (-lam) β x₀ = carlemanHalfWeight lam β x₀ := by
    ext y
    simp only [carlemanNegHalfWeight_def, carlemanHalfWeight_def]
    congr 1; ring
  rw [heq] at h
  simpa [neg_mul] using h

/-- Divergence of `A ∇(e^{-λ r^{-β}})` away from `x₀`. -/
theorem divVec_elliptic_carlemanNegHalfWeight (lam β : ℝ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : ContDiffAt ℝ 2 A x) :
    ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x =
      lam * β * carlemanNegHalfWeight lam β x₀ x *
        ((-(β + 2) * (carlemanRadius x₀ x) ^ (-β - 4) +
            lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 4)) *
          ⟪x - x₀, A x (x - x₀)⟫_ℝ +
          (carlemanRadius x₀ x) ^ (-β - 2) * divVec (fun y ↦ A y (y - x₀)) x) := by
  have hrp : ContDiffAt ℝ ∞ (fun y ↦ (carlemanRadius x₀ y) ^ (-β - 2)) x :=
    contDiffAt_carlemanRadius_rpow hx (-β - 2)
  have hw : ContDiffAt ℝ ∞ (carlemanNegHalfWeight lam β x₀) x :=
    contDiffAt_carlemanNegHalfWeight lam β hx
  have hf_cd : ContDiffAt ℝ ∞
      (fun y ↦ lam * β * (carlemanRadius x₀ y) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ y) x :=
    (contDiffAt_const.mul hrp).mul hw
  have hV_cd : ContDiffAt ℝ 2 (fun y ↦ A y (y - x₀)) x :=
    hA.clm_apply (contDiffAt_id.sub contDiffAt_const)
  have hev : (fun y ↦ A y (gradient (carlemanNegHalfWeight lam β x₀) y)) =ᶠ[𝓝 x]
      fun y ↦ (lam * β * (carlemanRadius x₀ y) ^ (-β - 2) *
        carlemanNegHalfWeight lam β x₀ y) • A y (y - x₀) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [gradient_carlemanNegHalfWeight lam β hy, map_smul]
  rw [ellipticDivOp_apply, divVec_congr_nhds hev]
  rw [divVec_smul_fun (hf_cd.differentiableAt (by simp)) (hV_cd.differentiableAt (by decide))]
  have hgrad_f :
      gradient (fun y ↦ lam * β * (carlemanRadius x₀ y) ^ (-β - 2) *
        carlemanNegHalfWeight lam β x₀ y) x =
      (lam * β * carlemanNegHalfWeight lam β x₀ x *
        (-(β + 2) * (carlemanRadius x₀ x) ^ (-β - 4) +
          lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 4))) • (x - x₀) := by
    have h1 : (fun y ↦ lam * β * (carlemanRadius x₀ y) ^ (-β - 2) *
        carlemanNegHalfWeight lam β x₀ y) =
        fun y ↦ (lam * β) * ((carlemanRadius x₀ y) ^ (-β - 2) *
          carlemanNegHalfWeight lam β x₀ y) := by
      ext y; ring
    rw [h1]
    have hmul := gradient_mul (hrp.differentiableAt (by simp)) (hw.differentiableAt (by simp))
    have hconst : gradient (fun y ↦ (lam * β) *
        ((carlemanRadius x₀ y) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ y)) x =
        (lam * β) • gradient (fun y ↦ (carlemanRadius x₀ y) ^ (-β - 2) *
          carlemanNegHalfWeight lam β x₀ y) x := by
      change gradient ((lam * β) • fun y ↦ (carlemanRadius x₀ y) ^ (-β - 2) *
        carlemanNegHalfWeight lam β x₀ y) x = _
      exact TauCeti.gradient_const_smul (lam * β)
    rw [hconst, hmul, gradient_carlemanRadius_rpow hx (-β - 2),
      gradient_carlemanNegHalfWeight lam β hx, smul_smul, smul_smul, ← add_smul, smul_smul]
    congr 1
    have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hx
    have hrpow : (carlemanRadius x₀ x) ^ (-β - 2) * (carlemanRadius x₀ x) ^ (-β - 2) =
        (carlemanRadius x₀ x) ^ (-2 * β - 4) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    calc lam * β *
          (carlemanNegHalfWeight lam β x₀ x * ((-β - 2) * carlemanRadius x₀ x ^ (-β - 2 - 2)) +
            carlemanRadius x₀ x ^ (-β - 2) *
              (lam * β * carlemanRadius x₀ x ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x))
        = lam * β * carlemanNegHalfWeight lam β x₀ x *
            (-(β + 2) * carlemanRadius x₀ x ^ (-β - 4) +
              lam * β * (carlemanRadius x₀ x ^ (-β - 2) * carlemanRadius x₀ x ^ (-β - 2))) := by
          have : (-β - 2 - 2 : ℝ) = -β - 4 := by ring
          rw [this]; ring
      _ = lam * β * carlemanNegHalfWeight lam β x₀ x *
            (-(β + 2) * carlemanRadius x₀ x ^ (-β - 4) +
              lam * β * carlemanRadius x₀ x ^ (-2 * β - 4)) := by
          rw [hrpow]
  rw [hgrad_f, real_inner_smul_left]
  ring

/-! #### Step 1: Exponential Conjugation Lower Bound -/

/-- Step 1 exponential conjugation bound for `ellipticDivOp A`. -/
theorem step1_conjugation_bound
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure Ω) (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A)
    {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    let v := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
    (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
        |ellipticDivOp A u x| ^ 2 / (2 * lam * β) ≥
      2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x +
      2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
        ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x := by
  intro v
  have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  have hA_cd : ContDiffAt ℝ 2 A x := (ellipticMatrixField_iff.mp hA).2.1 x hx
  have hA_symm : ∀ ξ η, ⟪A x ξ, η⟫_ℝ = ⟪ξ, A x η⟫_ℝ := (ellipticMatrixField_iff.mp hA).2.2.1 x hx
  have hw_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (carlemanNegHalfWeight lam β x₀) y :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hxne) fun y hy ↦
      contDiffAt_carlemanNegHalfWeight lam β hy
  have hu_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
  have hv_cd : ContDiffAt ℝ 2 v x :=
    ((contDiffAt_carlemanHalfWeight lam β hxne).of_le (by simp)).mul hu
  have hv_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 v y :=
    (Filter.Eventually.and (isOpen_ne.mem_nhds hxne) hu_nhds).mono fun y ⟨hy, huy⟩ ↦
      ((contDiffAt_carlemanHalfWeight lam β hy).of_le (by simp)).mul huy
  have hu_eq : u = fun y ↦ carlemanNegHalfWeight lam β x₀ y * v y := by
    ext y
    dsimp only [v]
    rw [← mul_assoc, mul_comm (carlemanNegHalfWeight lam β x₀ y),
      carlemanHalfWeight_mul_negHalfWeight, one_mul]
  have hev_grad : (fun y ↦ A y (gradient u y)) =ᶠ[𝓝 x]
      fun y ↦ v y • A y (gradient (carlemanNegHalfWeight lam β x₀) y) +
        carlemanNegHalfWeight lam β x₀ y • A y (gradient v y) := by
    filter_upwards [hw_nhds, hv_nhds] with y hwy hvy
    rw [hu_eq, gradient_mul (hwy.differentiableAt (by simp)) (hvy.differentiableAt (by decide)),
      map_add, map_smul, map_smul]
  have hsym_ip : ⟪gradient v x, A x (x - x₀)⟫_ℝ = ⟪x - x₀, A x (gradient v x)⟫_ℝ :=
    (real_inner_comm _ _).trans (hA_symm (x - x₀) (gradient v x))
  have hdiv_u : ellipticDivOp A u x =
      2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x *
        ⟪x - x₀, A x (gradient v x)⟫_ℝ +
      carlemanNegHalfWeight lam β x₀ x * ellipticDivOp A v x +
      v x * ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x := by
    rw [ellipticDivOp_apply, divVec_congr_nhds hev_grad]
    have hF1 : DifferentiableAt ℝ
        (fun y ↦ v y • A y (gradient (carlemanNegHalfWeight lam β x₀) y)) x :=
      (hv_cd.differentiableAt (by decide)).smul
        ((hA_cd.differentiableAt (by decide)).clm_apply
          (((contDiffAt_carlemanNegHalfWeight lam β hxne).gradient_right
            (by norm_num)).differentiableAt one_ne_zero))
    have hF2 : DifferentiableAt ℝ
        (fun y ↦ carlemanNegHalfWeight lam β x₀ y • A y (gradient v y)) x :=
      ((contDiffAt_carlemanNegHalfWeight lam β hxne).differentiableAt (by simp)).smul
        ((hA_cd.differentiableAt (by decide)).clm_apply
          ((hv_cd.gradient_right (by norm_num)).differentiableAt one_ne_zero))
    rw [divVec_add hF1 hF2,
      divVec_smul_fun (hv_cd.differentiableAt (by decide))
        ((hA_cd.differentiableAt (by decide)).clm_apply
          (((contDiffAt_carlemanNegHalfWeight lam β hxne).gradient_right
            (by norm_num)).differentiableAt one_ne_zero)),
      divVec_smul_fun ((contDiffAt_carlemanNegHalfWeight lam β hxne).differentiableAt (by simp))
        ((hA_cd.differentiableAt (by decide)).clm_apply
          ((hv_cd.gradient_right (by norm_num)).differentiableAt one_ne_zero)),
      gradient_carlemanNegHalfWeight lam β hxne, map_smul, real_inner_smul_right,
      real_inner_smul_left, hsym_ip]
    dsimp [ellipticDivOp]
    ring
  set a := 2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x *
    ⟪x - x₀, A x (gradient v x)⟫_ℝ
  set b := carlemanNegHalfWeight lam β x₀ x * ellipticDivOp A v x
  set c := v x * ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x
  have hsq : 2 * a * (b + c) ≤ |ellipticDivOp A u x| ^ 2 := by
    rw [hdiv_u, sq_abs]
    nlinarith [sq_nonneg (a - (b + c))]
  have hfac_pos : 0 < (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x / (2 * lam * β) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hr_pos _) (carlemanWeight_pos _ _ _ _)) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsq hfac_pos.le
  have hr_cancel : (carlemanRadius x₀ x) ^ (β + 2) * (carlemanRadius x₀ x) ^ (-β - 2) = 1 := by
    rw [← Real.rpow_add hr_pos]
    have : β + 2 + (-β - 2) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hw_sq : carlemanWeight lam β x₀ x *
      (carlemanNegHalfWeight lam β x₀ x * carlemanNegHalfWeight lam β x₀ x) = 1 := by
    rw [← mul_assoc, carlemanWeight_mul_negHalfWeight, carlemanHalfWeight_mul_negHalfWeight]
  have hid :
      (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x / (2 * lam * β) *
        (2 * a * (b + c)) =
      2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x +
      2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
        ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x := by
    dsimp only [a, b, c]
    have h1 :
        (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x / (2 * lam * β) *
          (2 * (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x *
            ⟪x - x₀, A x (gradient v x)⟫_ℝ) *
            (carlemanNegHalfWeight lam β x₀ x * ellipticDivOp A v x)) =
        2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x := by
      have hne : (2 * lam * β : ℝ) ≠ 0 := by positivity
      calc (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x / (2 * lam * β) *
            (2 * (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
              carlemanNegHalfWeight lam β x₀ x * ⟪x - x₀, A x (gradient v x)⟫_ℝ) *
              (carlemanNegHalfWeight lam β x₀ x * ellipticDivOp A v x))
          = ((2 * lam * β) / (2 * lam * β)) *
              ((carlemanRadius x₀ x) ^ (β + 2) * (carlemanRadius x₀ x) ^ (-β - 2)) *
              (carlemanWeight lam β x₀ x *
                (carlemanNegHalfWeight lam β x₀ x * carlemanNegHalfWeight lam β x₀ x)) *
              (2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x) := by ring
        _ = 2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x := by
          rw [div_self hne, hr_cancel, hw_sq]; ring
    have h2 :
        (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x / (2 * lam * β) *
          (2 * (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x *
            ⟪x - x₀, A x (gradient v x)⟫_ℝ) *
            (v x * ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x)) =
        2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
          ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x := by
      have hne : (2 * lam * β : ℝ) ≠ 0 := by positivity
      calc (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x / (2 * lam * β) *
            (2 * (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) *
              carlemanNegHalfWeight lam β x₀ x * ⟪x - x₀, A x (gradient v x)⟫_ℝ) *
              (v x * ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x))
          = ((2 * lam * β) / (2 * lam * β)) *
              ((carlemanRadius x₀ x) ^ (β + 2) * (carlemanRadius x₀ x) ^ (-β - 2)) *
              (carlemanWeight lam β x₀ x * carlemanNegHalfWeight lam β x₀ x) *
              (2 * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
                ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x) := by ring
        _ = 2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
              ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x := by
          rw [div_self hne, hr_cancel, carlemanWeight_mul_negHalfWeight]; ring
    have hdist :
        2 * (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x *
          ⟪x - x₀, A x (gradient v x)⟫_ℝ) *
          (carlemanNegHalfWeight lam β x₀ x * ellipticDivOp A v x +
            v x * ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x) =
        2 * (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x *
          ⟪x - x₀, A x (gradient v x)⟫_ℝ) *
          (carlemanNegHalfWeight lam β x₀ x * ellipticDivOp A v x) +
        2 * (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanNegHalfWeight lam β x₀ x *
          ⟪x - x₀, A x (gradient v x)⟫_ℝ) *
          (v x * ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x) := by ring
    rw [hdist, mul_add, h1, h2]
  have hmul' :
      (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x / (2 * lam * β) *
        (2 * a * (b + c)) ≤
      (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
        |ellipticDivOp A u x| ^ 2 / (2 * lam * β) := by
    simpa [mul_div_right_comm] using hmul
  linarith

/-! #### Step 2: Divergence Identity and Gradient Bound for $I_1$ -/

private lemma euclidean_coord_expansion (ξ : EuclideanSpace ℝ (Fin d)) :
    ξ = ∑ j : Fin d, ξ j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private lemma clm_apply_coord
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    M ξ i = ∑ j : Fin d, M (EuclideanSpace.single j 1) i * ξ j := by
  conv_lhs => rw [euclidean_coord_expansion ξ]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma inner_eq_sum_coords (ξ η : EuclideanSpace ℝ (Fin d)) :
    ⟪ξ, η⟫_ℝ = ∑ i : Fin d, ξ i * η i := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm]

private lemma gradient_coord_eq_fderiv {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hw : DifferentiableAt ℝ w x) (i : Fin d) :
    gradient w x i = fderiv ℝ w x (EuclideanSpace.single i 1) := by
  have h1 : ⟪gradient w x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = gradient w x i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← h1]
  have h2 := (hasGradientAt_iff_hasFDerivAt.mp hw.hasGradientAt).fderiv
  rw [h2, InnerProductSpace.toDual_apply_apply]

private lemma fderiv_gradient_coord_eq_hessian {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hw : ContDiffAt ℝ 2 w x) (i k : Fin d) :
    fderiv ℝ (fun y ↦ gradient w y k) x (EuclideanSpace.single i 1) =
      hessianMatrix w x i k := by
  have hw_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y :=
    (hw.eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt (by decide)
  have hev : (fun y ↦ gradient w y k) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ w y (EuclideanSpace.single k 1) :=
    hw_nhds.mono fun y hy ↦ gradient_coord_eq_fderiv hy k
  rw [hev.fderiv_eq, hessianMatrix_apply]
  have hfd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) ∘ (fderiv ℝ w))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp (fderiv ℝ (fderiv ℝ w) x))
      x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp x hfd.hasFDerivAt
  have hfun : (fun y ↦ fderiv ℝ w y (EuclideanSpace.single k 1)) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) ∘ (fderiv ℝ w) := rfl
  rw [hfun, hcomp.fderiv]
  simp

private lemma differentiableAt_coord_sub (x₀ x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y j - x₀ j) x :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.sub
    (differentiableAt_const (x₀ j))

private lemma fderiv_coord_sub (x₀ x : EuclideanSpace ℝ (Fin d)) (j i : Fin d) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y j - x₀ j) x (EuclideanSpace.single i 1) =
      if j = i then (1 : ℝ) else 0 := by
  have hsub_j : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j - x₀ j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.sub_const (x₀ j)
  rw [hsub_j.fderiv]
  simp

private lemma step2_pieceA
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_cd : ContDiff ℝ 2 A) (x₀ x : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_x : ContDiffAt ℝ 2 v x) :
    let a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun i j y ↦ A y (EuclideanSpace.single j 1) i
    ⟪gradient (fun y ↦ 2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) x, A x (gradient v x)⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
            gradient v x k * gradient v x l) +
         2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
            gradient v x k * gradient v x l +
         2 * (x j - x₀ j) * a j k x * a i l x * hessianMatrix v x i k * gradient v x l) := by
  intro a
  have ha_cd : ∀ i j, ContDiff ℝ 2 (a i j) := fun i j ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      (hA_cd.clm_apply contDiff_const)
  have ha_diff : ∀ i j, DifferentiableAt ℝ (a i j) x := fun i j ↦
    (ha_cd i j).differentiable (by decide) x
  have hgrad_diff : DifferentiableAt ℝ (gradient v) x :=
    (hv_x.gradient_right (by norm_num)).differentiableAt one_ne_zero
  have hAgrad_diff : DifferentiableAt ℝ (fun y ↦ A y (gradient v y)) x :=
    (hA_cd.differentiable (by decide) x).clm_apply hgrad_diff
  have hsub_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x :=
    differentiableAt_id.sub (differentiableAt_const x₀)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ 2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ
  have hf_diff : DifferentiableAt ℝ f x := (hsub_diff.inner ℝ hAgrad_diff).const_mul 2
  have hf_coord : ∀ y, f y = ∑ j : Fin d, ∑ k : Fin d,
      2 * ((y j - x₀ j) * (a j k y * gradient v y k)) := by
    intro y
    dsimp [f]
    rw [inner_eq_sum_coords, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [clm_apply_coord (A y) (gradient v y) j]
    simp only [Finset.mul_sum, PiLp.sub_apply, a]
  have hg_diff : ∀ k : Fin d, DifferentiableAt ℝ (fun y ↦ gradient v y k) x := fun k ↦
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.comp x hgrad_diff
  have hf_deriv : ∀ i : Fin d, fderiv ℝ f x (EuclideanSpace.single i 1) =
      ∑ j : Fin d, ∑ k : Fin d,
        2 * (((if j = i then (1 : ℝ) else 0) * (a j k x * gradient v x k)) +
          (x j - x₀ j) * (fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * gradient v x k +
            a j k x * hessianMatrix v x i k)) := by
    intro i
    rw [funext hf_coord]
    have hterm1 : ∀ j ∈ Finset.univ, DifferentiableAt ℝ
        (fun y ↦ ∑ k : Fin d, 2 * ((y j - x₀ j) * (a j k y * gradient v y k))) x := fun j _ ↦
      DifferentiableAt.fun_sum fun (k : Fin d) _ ↦
        ((differentiableAt_coord_sub x₀ x j).mul ((ha_diff j k).mul (hg_diff k))).const_mul 2
    rw [fderiv_fun_sum hterm1, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm2 : ∀ k ∈ Finset.univ, DifferentiableAt ℝ
        (fun y ↦ 2 * ((y j - x₀ j) * (a j k y * gradient v y k))) x := fun k _ ↦
      ((differentiableAt_coord_sub x₀ x j).mul ((ha_diff j k).mul (hg_diff k))).const_mul 2
    rw [fderiv_fun_sum hterm2, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let hfd_prod :=
      ((differentiableAt_coord_sub x₀ x j).hasFDerivAt.mul
        ((ha_diff j k).hasFDerivAt.mul (hg_diff k).hasFDerivAt)).const_mul (2 : ℝ)
    have hf_eq : (fun (y : EuclideanSpace ℝ (Fin d)) ↦
        2 * ((y j - x₀ j) * (a j k y * gradient v y k))) =
        fun y ↦ 2 * ((fun z : EuclideanSpace ℝ (Fin d) ↦ z j - x₀ j) *
          ((a j k) * (fun z : EuclideanSpace ℝ (Fin d) ↦ gradient v z k))) y := rfl
    rw [hf_eq, hfd_prod.fderiv]
    simp only [smul_apply, add_apply, Pi.mul_apply, smul_eq_mul,
      fderiv_gradient_coord_eq_hessian hv_x i k, fderiv_coord_sub x₀ x j i]
    ring
  rw [inner_eq_sum_coords]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradient_coord_eq_fderiv hf_diff i, hf_deriv i, clm_apply_coord (A x) (gradient v x) i,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma step2_pieceB
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_cd : ContDiff ℝ 2 A) (x₀ x : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_x : ContDiffAt ℝ 2 v x) :
    let a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun i j y ↦ A y (EuclideanSpace.single j 1) i
    divVec (fun y ↦ ⟪A y (gradient v y), gradient v y⟫_ℝ • (A y (y - x₀))) x =
      ∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
            gradient v x i * gradient v x l +
         (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
            gradient v x i * gradient v x l +
         (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
            gradient v x i * gradient v x l +
         (x j - x₀ j) * a k j x * a i l x *
            (hessianMatrix v x k i * gradient v x l + gradient v x i * hessianMatrix v x k l)) := by
  intro a
  have ha_cd : ∀ i j, ContDiff ℝ 2 (a i j) := fun i j ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      (hA_cd.clm_apply contDiff_const)
  have ha_diff : ∀ i j, DifferentiableAt ℝ (a i j) x := fun i j ↦
    (ha_cd i j).differentiable (by decide) x
  have hgrad_diff : DifferentiableAt ℝ (gradient v) x :=
    (hv_x.gradient_right (by norm_num)).differentiableAt one_ne_zero
  have hAgrad_diff : DifferentiableAt ℝ (fun y ↦ A y (gradient v y)) x :=
    (hA_cd.differentiable (by decide) x).clm_apply hgrad_diff
  have hsub_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x :=
    differentiableAt_id.sub (differentiableAt_const x₀)
  have hAsub_diff : DifferentiableAt ℝ (fun y ↦ A y (y - x₀)) x :=
    (hA_cd.differentiable (by decide) x).clm_apply hsub_diff
  have hV₂_diff : DifferentiableAt ℝ
      (fun y ↦ ⟪A y (gradient v y), gradient v y⟫_ℝ • (A y (y - x₀))) x :=
    (hAgrad_diff.inner ℝ hgrad_diff).smul hAsub_diff
  have hg_diff : ∀ p : Fin d, DifferentiableAt ℝ (fun y ↦ gradient v y p) x := fun p ↦
    (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.comp x hgrad_diff
  have hV₂_coord : ∀ k (y : EuclideanSpace ℝ (Fin d)),
      (⟪A y (gradient v y), gradient v y⟫_ℝ • (A y (y - x₀))) k =
        ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          (y j - x₀ j) * (a k j y * (a i l y * (gradient v y i * gradient v y l))) := by
    intro k y
    rw [PiLp.smul_apply, smul_eq_mul, inner_eq_sum_coords, clm_apply_coord (A y) (y - x₀) k,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [clm_apply_coord (A y) (gradient v y) i, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply, a]; ring
  rw [divVec_eq_sum_single hV₂_diff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [funext (hV₂_coord k)]
  have hd1 : ∀ i ∈ Finset.univ, DifferentiableAt ℝ
      (fun y ↦ ∑ l : Fin d, ∑ j : Fin d,
        (y j - x₀ j) * (a k j y * (a i l y * (gradient v y i * gradient v y l)))) x := fun i _ ↦
    DifferentiableAt.fun_sum fun (l : Fin d) _ ↦ DifferentiableAt.fun_sum fun (j : Fin d) _ ↦
      (differentiableAt_coord_sub x₀ x j).mul
        ((ha_diff k j).mul ((ha_diff i l).mul ((hg_diff i).mul (hg_diff l))))
  rw [fderiv_fun_sum hd1, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd2 : ∀ l ∈ Finset.univ, DifferentiableAt ℝ
      (fun y ↦ ∑ j : Fin d,
        (y j - x₀ j) * (a k j y * (a i l y * (gradient v y i * gradient v y l)))) x := fun l _ ↦
    DifferentiableAt.fun_sum fun (j : Fin d) _ ↦
      (differentiableAt_coord_sub x₀ x j).mul
        ((ha_diff k j).mul ((ha_diff i l).mul ((hg_diff i).mul (hg_diff l))))
  rw [fderiv_fun_sum hd2, sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hd3 : ∀ j ∈ Finset.univ, DifferentiableAt ℝ
      (fun y ↦ (y j - x₀ j) * (a k j y * (a i l y * (gradient v y i * gradient v y l)))) x :=
    fun j _ ↦
      (differentiableAt_coord_sub x₀ x j).mul
        ((ha_diff k j).mul ((ha_diff i l).mul ((hg_diff i).mul (hg_diff l))))
  rw [fderiv_fun_sum hd3, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let hfd_prod :=
    (differentiableAt_coord_sub x₀ x j).hasFDerivAt.mul
      ((ha_diff k j).hasFDerivAt.mul
        ((ha_diff i l).hasFDerivAt.mul
          ((hg_diff i).hasFDerivAt.mul (hg_diff l).hasFDerivAt)))
  have hf_eq :
      (fun y ↦ (y j - x₀ j) * (a k j y * (a i l y * (gradient v y i * gradient v y l)))) =
        (fun y ↦ y j - x₀ j) * ((a k j) * ((a i l) *
          ((fun y ↦ gradient v y i) * (fun y ↦ gradient v y l)))) := rfl
  rw [hf_eq, hfd_prod.fderiv]
  simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
    fderiv_gradient_coord_eq_hessian hv_x k i,
    fderiv_gradient_coord_eq_hessian hv_x k l,
    fderiv_coord_sub x₀ x j k]
  ring

private lemma step2_hessian_cancel
    (a : Fin d → Fin d → ℝ) (y g : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (ha_symm : ∀ i j, a i j = a j i) (hH_symm : H.IsSymm) :
    (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
      y j * a k j * a i l * (H k i * g l + g i * H k l)) =
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      2 * y j * a j k * a i l * H i k * g l := by
  have hsplit :
      (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        y j * a k j * a i l * (H k i * g l + g i * H k l)) =
      (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        y j * a k j * a i l * H k i * g l) +
      (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        y j * a k j * a i l * g i * H k l) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 :
      (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        y j * a k j * a i l * H k i * g l) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        y j * a j k * a i l * H i k * g l := by
    calc (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
            y j * a k j * a i l * H k i * g l)
        = ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            y j * a k j * a i l * H k i * g l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            y j * a j k * a i l * H i k * g l := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [ha_symm k j, hH_symm.apply k i]
  have h2 :
      (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        y j * a k j * a i l * g i * H k l) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        y j * a j k * a i l * H i k * g l := by
    have hswap :
        (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          y j * a k j * a i l * g i * H k l) =
        ∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          y j * a k j * a i l * H k i * g l := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ha_symm l i]
      ring
    rw [hswap, h1]
  rw [hsplit, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma step2_estimate_I1_global
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_cd : ContDiff ℝ 2 A)
    (hA_symm_cl : ∀ x ∈ closure Ω, ∀ ξ η, ⟪A x ξ, η⟫_ℝ = ⟪ξ, A x η⟫_ℝ) :
    ∃ C₁ > 0, ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ x ∈ closure Ω, ContDiffAt ℝ 2 v x) →
      ∀ x ∈ closure Ω,
        2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x ≥
          divVec (fun y ↦
            (2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) • (A y (gradient v y)) -
            ⟪A y (gradient v y), gradient v y⟫_ℝ • (A y (y - x₀))) x -
          C₁ * ‖gradient v x‖ ^ 2 := by
  let a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i j y ↦ A y (EuclideanSpace.single j 1) i
  have ha_cd : ∀ i j, ContDiff ℝ 2 (a i j) := fun i j ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      (hA_cd.clm_apply contDiff_const)
  have ha_symm : ∀ x ∈ closure Ω, ∀ i j, a i j x = a j i x := by
    intro x hx i j
    have hs := hA_symm_cl x hx
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    simpa [a, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using hs
  let coeffBoundFn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      (|a i l x * a k j x| +
       |x j - x₀ j| * |fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x| +
       |x j - x₀ j| * |a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1)| +
       2 * |a i l x * a i k x| +
       2 * |x j - x₀ j| * |a i l x * fderiv ℝ (a j k) x (EuclideanSpace.single i 1)|)
  have hcoeff_cont : Continuous coeffBoundFn := by
    have hcont_a : ∀ p q, Continuous (a p q) := fun p q ↦ (ha_cd p q).continuous
    have hcont_da : ∀ p q r, Continuous (fun y ↦ fderiv ℝ (a p q) y (EuclideanSpace.single r 1)) :=
      fun p q r ↦ ((ha_cd p q).continuous_fderiv (by decide)).clm_apply continuous_const
    have hcont_x : ∀ q, Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ y q - x₀ q) := fun q ↦
      ((EuclideanSpace.proj q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).sub continuous_const
    fun_prop
  obtain ⟨M₀, hM₀⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hcoeff_cont.continuousOn
  refine ⟨max M₀ 1, by positivity, fun {v} hv x hx ↦ ?_⟩
  have hv_x : ContDiffAt ℝ 2 v x := hv x hx
  have hgrad_diff : DifferentiableAt ℝ (gradient v) x :=
    (hv_x.gradient_right (by norm_num)).differentiableAt one_ne_zero
  have hA_diff : DifferentiableAt ℝ A x := hA_cd.differentiable (by decide) x
  have hAgrad_diff : DifferentiableAt ℝ (fun y ↦ A y (gradient v y)) x :=
    hA_diff.clm_apply hgrad_diff
  have hsub_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀) x :=
    differentiableAt_id.sub (differentiableAt_const x₀)
  have hAsub_diff : DifferentiableAt ℝ (fun y ↦ A y (y - x₀)) x :=
    hA_diff.clm_apply hsub_diff
  let V₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) • (A y (gradient v y))
  let V₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ⟪A y (gradient v y), gradient v y⟫_ℝ • (A y (y - x₀))
  have hV₁_diff : DifferentiableAt ℝ V₁ x :=
    ((hsub_diff.inner ℝ hAgrad_diff).const_mul 2).smul hAgrad_diff
  have hV₂_diff : DifferentiableAt ℝ V₂ x :=
    (hAgrad_diff.inner ℝ hgrad_diff).smul hAsub_diff
  have hdiv_sub :
      divVec (fun y ↦ V₁ y - V₂ y) x = divVec V₁ x - divVec V₂ x := by
    have heq : (fun y ↦ V₁ y - V₂ y) =
        fun y ↦ V₁ y + ((fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ)) • V₂) y := by
      ext y; simp [sub_eq_add_neg]
    have hsmul : divVec ((fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ)) • V₂) x =
        ⟪gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ)) x, V₂ x⟫_ℝ +
          (-1 : ℝ) * divVec V₂ x :=
      divVec_smul_fun (differentiableAt_const (-1 : ℝ)) hV₂_diff
    rw [heq, divVec_add hV₁_diff ((differentiableAt_const (-1 : ℝ)).smul hV₂_diff), hsmul]
    simp [sub_eq_add_neg]
  have hdiv_V₁ :
      divVec V₁ x =
        ⟪gradient (fun y ↦ 2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) x, A x (gradient v x)⟫_ℝ +
        2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x := by
    simpa [V₁, ellipticDivOp_apply] using
      divVec_smul_fun ((hsub_diff.inner ℝ hAgrad_diff).const_mul 2) hAgrad_diff
  have hPieceA := step2_pieceA hA_cd x₀ x hv_x
  have hPieceB := step2_pieceB hA_cd x₀ x hv_x
  have hHessCancel := step2_hessian_cancel
    (fun i j ↦ a i j x) (fun j ↦ x j - x₀ j) (fun p ↦ gradient v x p)
    (hessianMatrix v x) (ha_symm x hx) (hessianMatrix_isSymm hv_x)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ 2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ
  have hDiff_eq :
      divVec V₂ x - ⟪gradient f x, A x (gradient v x)⟫_ℝ =
        (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
              gradient v x i * gradient v x l +
           (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
              gradient v x i * gradient v x l +
           (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
              gradient v x i * gradient v x l)) -
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
              gradient v x k * gradient v x l) +
           2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
              gradient v x k * gradient v x l)) := by
    change divVec V₂ x - ⟪gradient (fun y ↦ 2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) x,
      A x (gradient v x)⟫_ℝ = _
    rw [hPieceB, hPieceA]
    have hB_split :
        (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
              gradient v x i * gradient v x l +
           (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
              gradient v x i * gradient v x l +
           (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
              gradient v x i * gradient v x l +
           (x j - x₀ j) * a k j x * a i l x *
              (hessianMatrix v x k i * gradient v x l + gradient v x i * hessianMatrix v x k l))) =
        (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
              gradient v x i * gradient v x l +
           (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
              gradient v x i * gradient v x l +
           (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
              gradient v x i * gradient v x l)) +
        (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          (x j - x₀ j) * a k j x * a i l x *
            (hessianMatrix v x k i * gradient v x l + gradient v x i * hessianMatrix v x k l)) := by
      simp only [Finset.sum_add_distrib]
    have hA_split :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
              gradient v x k * gradient v x l) +
           2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
              gradient v x k * gradient v x l +
           2 * (x j - x₀ j) * a j k x * a i l x * hessianMatrix v x i k * gradient v x l)) =
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
              gradient v x k * gradient v x l) +
           2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
              gradient v x k * gradient v x l)) +
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          2 * (x j - x₀ j) * a j k x * a i l x * hessianMatrix v x i k * gradient v x l) := by
      simp only [Finset.sum_add_distrib]
    rw [hB_split, hA_split, hHessCancel]
    ring
  have hcoord_le : ∀ p : Fin d, |gradient v x p| ≤ ‖gradient v x‖ := fun p ↦ by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (gradient v x) p)
  have hprod_le : ∀ p q : Fin d, |gradient v x p * gradient v x q| ≤ ‖gradient v x‖ ^ 2 :=
    fun p q ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul (hcoord_le p) (hcoord_le q) (abs_nonneg _) (norm_nonneg _)
  have hbound_diff :
      |divVec V₂ x - ⟪gradient f x, A x (gradient v x)⟫_ℝ| ≤
        coeffBoundFn x * ‖gradient v x‖ ^ 2 := by
    rw [hDiff_eq]
    have hB_le :
        |∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
              gradient v x i * gradient v x l +
           (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
              gradient v x i * gradient v x l +
           (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
              gradient v x i * gradient v x l)| ≤
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (|a i l x * a k j x| +
           |x j - x₀ j| * |fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x| +
           |x j - x₀ j| * |a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1)|)) *
          ‖gradient v x‖ ^ 2 := by
      have hreord :
          (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
            ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
                gradient v x i * gradient v x l +
             (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
                gradient v x i * gradient v x l +
             (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
                gradient v x i * gradient v x l)) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
                gradient v x i * gradient v x l +
             (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
                gradient v x i * gradient v x l +
             (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
                gradient v x i * gradient v x l) := by
        calc (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
              ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
                  gradient v x i * gradient v x l +
               (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
                  gradient v x i * gradient v x l +
               (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
                  gradient v x i * gradient v x l))
            = ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
              ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
                  gradient v x i * gradient v x l +
               (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
                  gradient v x i * gradient v x l +
               (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
                  gradient v x i * gradient v x l) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [Finset.sum_comm]
          _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
              ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
                  gradient v x i * gradient v x l +
               (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
                  gradient v x i * gradient v x l +
               (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
                  gradient v x i * gradient v x l) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_comm]
      rw [hreord, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      have h1 : |(if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
          gradient v x i * gradient v x l| ≤ |a i l x * a k j x| * ‖gradient v x‖ ^ 2 := by
        split_ifs with hjk
        · subst hjk
          calc |1 * a j j x * a i l x * gradient v x i * gradient v x l|
              = |a i l x * a j j x| * |gradient v x i * gradient v x l| := by
                rw [← abs_mul]; congr 1; ring
            _ ≤ |a i l x * a j j x| * ‖gradient v x‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (hprod_le i l) (abs_nonneg _)
        · simp only [zero_mul, abs_zero]; positivity
      have h2 : |(x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
          gradient v x i * gradient v x l| ≤
          |x j - x₀ j| * |fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x| *
            ‖gradient v x‖ ^ 2 := by
        calc |(x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
              gradient v x i * gradient v x l|
            = |x j - x₀ j| * |fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x| *
                |gradient v x i * gradient v x l| := by
              rw [← abs_mul, ← abs_mul]; congr 1; ring
          _ ≤ |x j - x₀ j| * |fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x| *
                ‖gradient v x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (hprod_le i l) (by positivity)
      have h3 : |(x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
          gradient v x i * gradient v x l| ≤
          |x j - x₀ j| * |a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1)| *
            ‖gradient v x‖ ^ 2 := by
        calc |(x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
              gradient v x i * gradient v x l|
            = |x j - x₀ j| * |a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1)| *
                |gradient v x i * gradient v x l| := by
              rw [← abs_mul, ← abs_mul]; congr 1; ring
          _ ≤ |x j - x₀ j| * |a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1)| *
                ‖gradient v x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (hprod_le i l) (by positivity)
      calc |(if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
              gradient v x i * gradient v x l +
            (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
              gradient v x i * gradient v x l +
            (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
              gradient v x i * gradient v x l|
          ≤ |(if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
              gradient v x i * gradient v x l| +
            |(x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
              gradient v x i * gradient v x l| +
            |(x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
              gradient v x i * gradient v x l| := by
            exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ _ := by linarith
    have hA_le :
        |∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
              gradient v x k * gradient v x l) +
           2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
              gradient v x k * gradient v x l)| ≤
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (2 * |a i l x * a i k x| +
           2 * |x j - x₀ j| * |a i l x * fderiv ℝ (a j k) x (EuclideanSpace.single i 1)|)) *
          ‖gradient v x‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      have h1 : |2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
          gradient v x k * gradient v x l)| ≤ 2 * |a i l x * a i k x| * ‖gradient v x‖ ^ 2 := by
        split_ifs with hji
        · subst hji
          calc |2 * (1 * a j k x * a j l x * gradient v x k * gradient v x l)|
              = 2 * |a j l x * a j k x| * |gradient v x k * gradient v x l| := by
                have h2pos : |(2 : ℝ)| = 2 := abs_of_pos two_pos
                rw [← h2pos, ← abs_mul, ← abs_mul]; congr 1; ring
            _ ≤ 2 * |a j l x * a j k x| * ‖gradient v x‖ ^ 2 :=
                mul_le_mul_of_nonneg_left (hprod_le k l) (by positivity)
        · simp only [mul_zero, zero_mul, abs_zero]; positivity
      have h2 : |2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
          gradient v x k * gradient v x l| ≤
          2 * |x j - x₀ j| * |a i l x * fderiv ℝ (a j k) x (EuclideanSpace.single i 1)| *
            ‖gradient v x‖ ^ 2 := by
        calc |2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
              gradient v x k * gradient v x l|
            = 2 * |x j - x₀ j| * |a i l x * fderiv ℝ (a j k) x (EuclideanSpace.single i 1)| *
                |gradient v x k * gradient v x l| := by
              have h2pos : |(2 : ℝ)| = 2 := abs_of_pos two_pos
              rw [← h2pos, ← abs_mul, ← abs_mul, ← abs_mul]; congr 1; ring
          _ ≤ 2 * |x j - x₀ j| * |a i l x * fderiv ℝ (a j k) x (EuclideanSpace.single i 1)| *
                ‖gradient v x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (hprod_le k l) (by positivity)
      calc |2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
              gradient v x k * gradient v x l) +
            2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
              gradient v x k * gradient v x l|
          ≤ |2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
              gradient v x k * gradient v x l)| +
            |2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
              gradient v x k * gradient v x l| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hcoeff_eq :
        coeffBoundFn x =
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (|a i l x * a k j x| +
             |x j - x₀ j| * |fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x| +
             |x j - x₀ j| * |a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1)|)) +
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (2 * |a i l x * a i k x| +
             2 * |x j - x₀ j| * |a i l x * fderiv ℝ (a j k) x (EuclideanSpace.single i 1)|)) := by
      dsimp [coeffBoundFn]
      simp only [Finset.sum_add_distrib, add_assoc]
    calc |∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
            ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
                gradient v x i * gradient v x l +
             (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
                gradient v x i * gradient v x l +
             (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
                gradient v x i * gradient v x l) -
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
                gradient v x k * gradient v x l) +
             2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
                gradient v x k * gradient v x l)|
        ≤ |∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d,
            ((if j = k then (1 : ℝ) else 0) * a k j x * a i l x *
                gradient v x i * gradient v x l +
             (x j - x₀ j) * fderiv ℝ (a k j) x (EuclideanSpace.single k 1) * a i l x *
                gradient v x i * gradient v x l +
             (x j - x₀ j) * a k j x * fderiv ℝ (a i l) x (EuclideanSpace.single k 1) *
                gradient v x i * gradient v x l)| +
          |∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (2 * ((if j = i then (1 : ℝ) else 0) * a j k x * a i l x *
                gradient v x k * gradient v x l) +
             2 * (x j - x₀ j) * fderiv ℝ (a j k) x (EuclideanSpace.single i 1) * a i l x *
                gradient v x k * gradient v x l)| := abs_sub _ _
      _ ≤ coeffBoundFn x * ‖gradient v x‖ ^ 2 := by rw [hcoeff_eq]; linarith
  have hM₀_le : coeffBoundFn x ≤ max M₀ 1 := by
    have h1 : coeffBoundFn x ≤ ‖coeffBoundFn x‖ := Real.le_norm_self _
    exact h1.trans ((hM₀ x hx).trans (le_max_left _ _))
  have hdiff_lower :
      -max M₀ 1 * ‖gradient v x‖ ^ 2 ≤ divVec V₂ x - ⟪gradient f x, A x (gradient v x)⟫_ℝ := by
    have habs := neg_abs_le (divVec V₂ x - ⟪gradient f x, A x (gradient v x)⟫_ℝ)
    have hmul := mul_le_mul_of_nonneg_right hM₀_le (sq_nonneg ‖gradient v x‖)
    linarith
  have hid_main :
      2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x =
        divVec (fun y ↦ V₁ y - V₂ y) x +
          (divVec V₂ x - ⟪gradient f x, A x (gradient v x)⟫_ℝ) := by
    rw [hdiv_sub, hdiv_V₁]
    dsimp [f]
    ring
  linarith

/-- Step 2 pointwise divergence bound for the gradient cross term $I_1$. -/
theorem step2_estimate_I1
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {Λ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A) :
    ∃ C₁ > 0, ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ x ∈ closure Ω, ContDiffAt ℝ 2 v x) →
      ∀ x ∈ closure Ω,
        2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x ≥
          divVec (fun y ↦
            (2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) • (A y (gradient v y)) -
            ⟪A y (gradient v y), gradient v y⟫_ℝ • (A y (y - x₀))) x -
          C₁ * ‖gradient v x‖ ^ 2 := by
  obtain ⟨A_ext, hA_cd, hA_nhds⟩ :=
    exists_global_contDiff_of_contDiffAt_closure hΩ_bdd (ellipticMatrixField_iff.mp hA).2.1
  have hA_symm_cl : ∀ x ∈ closure Ω, ∀ ξ η, ⟪A_ext x ξ, η⟫_ℝ = ⟪ξ, A_ext x η⟫_ℝ := by
    intro x hx ξ η
    rw [(hA_nhds x hx).eq_of_nhds]
    exact (ellipticMatrixField_iff.mp hA).2.2.1 x hx ξ η
  obtain ⟨C₁, hC₁, hmain⟩ := step2_estimate_I1_global hΩ_bdd x₀ hA_cd hA_symm_cl
  refine ⟨C₁, hC₁, fun {v} hv x hx ↦ ?_⟩
  have h := hmain hv x hx
  have hAx : A_ext x = A x := (hA_nhds x hx).eq_of_nhds
  have hdiv_op : ellipticDivOp A_ext v x = ellipticDivOp A v x := by
    rw [ellipticDivOp_apply, ellipticDivOp_apply]
    exact divVec_congr_nhds ((hA_nhds x hx).mono fun y hy ↦ by dsimp only; rw [hy])
  have hdiv_V :
      divVec (fun y ↦
        (2 * ⟪y - x₀, A_ext y (gradient v y)⟫_ℝ) • (A_ext y (gradient v y)) -
        ⟪A_ext y (gradient v y), gradient v y⟫_ℝ • (A_ext y (y - x₀))) x =
      divVec (fun y ↦
        (2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) • (A y (gradient v y)) -
        ⟪A y (gradient v y), gradient v y⟫_ℝ • (A y (y - x₀))) x :=
    divVec_congr_nhds ((hA_nhds x hx).mono fun y hy ↦ by simp [hy])
  rwa [hAx, hdiv_op, hdiv_V] at h

theorem pointwise_carleman_flux_bound
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ} (hΛ : 0 < Λ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {MA : ℝ} (hMA_x : ‖A x‖ ≤ MA)
    {C₉ C_P m₀ lam β : ℝ} (hC₉ : 0 < C₉) (hC_P : 0 < C_P) (hm₀_pos : 0 < m₀)
    (hlam_pos : 0 < lam) (hβ2 : 2 ≤ β)
    (hrβ_le_half_lam : (carlemanRadius x₀ x) ^ β ≤ lam / 2)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : DifferentiableAt ℝ u x)
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hP_le : ‖P x‖ ≤ C_P * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2)) :
    let R := domainRMax Ω x₀
    let v := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
    let V₁ := fun y ↦ (2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) • (A y (gradient v y))
    let V₂ := fun y ↦ ⟪A y (gradient v y), gradient v y⟫_ℝ • (A y (y - x₀))
    let V₃ := fun y ↦ (lam * β * (v y) ^ 2) • P y
    let U₁ := fun y ↦ (carlemanWeight lam β x₀ y * u y) • A y (gradient u y)
    let U_raw := fun y ↦ (m₀⁻¹ * lam * β) • ((-4 * Λ * C₉) • U₁ y + (V₁ y - V₂ y) + V₃ y)
    let C₂ := m₀⁻¹ * (4 * Λ * C₉ * MA * max (1 / 2 : ℝ) ((1 / 4 : ℝ) * R ^ 2) +
      6 * R * MA ^ 2 + C_P)
    ‖U_raw x‖ ≤ C₂ * carlemanWeight lam β x₀ x *
      (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
        lam * β * ‖gradient u x‖ ^ 2) := by
  intro R v V₁ V₂ V₃ U₁ U_raw C₂
  have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  have hr_le_R : carlemanRadius x₀ x ≤ R := le_domainRMax hΩ_bdd x₀ hx
  have hR_pos : 0 < R := hr_pos.trans_le hr_le_R
  have hβ_pos : 0 < β := by linarith
  have hW_pos : 0 < carlemanWeight lam β x₀ x := carlemanWeight_pos lam β x₀ x
  have hU₁_norm :
      (lam * β) * (4 * Λ * C₉ * ‖U₁ x‖) ≤
        4 * Λ * C₉ * MA * max (1 / 2 : ℝ) ((1 / 4 : ℝ) * R ^ 2) *
          carlemanWeight lam β x₀ x *
          (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            lam * β * ‖gradient u x‖ ^ 2) := by
    have hU₁_le : ‖U₁ x‖ ≤ carlemanWeight lam β x₀ x * MA * (|u x| * ‖gradient u x‖) := by
      dsimp only [U₁]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hW_pos]
      calc carlemanWeight lam β x₀ x * |u x| * ‖A x (gradient u x)‖
          ≤ carlemanWeight lam β x₀ x * |u x| * (‖A x‖ * ‖gradient u x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
        _ ≤ carlemanWeight lam β x₀ x * |u x| * (MA * ‖gradient u x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hMA_x (norm_nonneg _)) (by positivity)
        _ = _ := by ring
    have hamgm_u :
        |u x| * ‖gradient u x‖ ≤
          (1 / 2 : ℝ) * lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            ((1 / 4 : ℝ) * R ^ 2) * ‖gradient u x‖ ^ 2 := by
      set A₁ := lam * β * (carlemanRadius x₀ x) ^ (-β - 1) * |u x|
      set B₁ := (carlemanRadius x₀ x) ^ (β + 1) * ‖gradient u x‖ / (lam * β)
      have hAB : A₁ * B₁ = |u x| * ‖gradient u x‖ := by
        dsimp only [A₁, B₁]
        have hr_cancel :
            (carlemanRadius x₀ x) ^ (-β - 1) * (carlemanRadius x₀ x) ^ (β + 1) = 1 := by
          rw [← Real.rpow_add hr_pos, show (-β - 1) + (β + 1) = (0 : ℝ) by ring,
            Real.rpow_zero]
        have hlb_ne : lam * β ≠ 0 := by positivity
        calc lam * β * (carlemanRadius x₀ x) ^ (-β - 1) * |u x| *
              ((carlemanRadius x₀ x) ^ (β + 1) * ‖gradient u x‖ / (lam * β))
            = ((lam * β) / (lam * β)) *
                ((carlemanRadius x₀ x) ^ (-β - 1) * (carlemanRadius x₀ x) ^ (β + 1)) *
                (|u x| * ‖gradient u x‖) := by ring
          _ = |u x| * ‖gradient u x‖ := by rw [div_self hlb_ne, hr_cancel]; ring
      have hsq : A₁ * B₁ ≤ (1 / 2 : ℝ) * A₁ ^ 2 + (1 / 2 : ℝ) * B₁ ^ 2 := by
        nlinarith [sq_nonneg (A₁ - B₁)]
      have hA₁_sq :
          (1 / 2 : ℝ) * A₁ ^ 2 =
            (1 / 2 : ℝ) * lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
        dsimp only [A₁]
        have hr_pow :
            ((carlemanRadius x₀ x) ^ (-β - 1)) ^ 2 = (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
          rw [← Real.rpow_natCast ((carlemanRadius x₀ x) ^ (-β - 1)) 2,
            ← Real.rpow_mul hr_pos.le]
          congr 1; norm_num; ring
        rw [mul_pow, mul_pow, mul_pow, hr_pow]; ring
      have hB₁_sq : (1 / 2 : ℝ) * B₁ ^ 2 ≤ ((1 / 4 : ℝ) * R ^ 2) * ‖gradient u x‖ ^ 2 := by
        dsimp only [B₁]
        have hr_pow :
            ((carlemanRadius x₀ x) ^ (β + 1)) ^ 2 =
              (carlemanRadius x₀ x) ^ (2 * β) * (carlemanRadius x₀ x) ^ 2 := by
          rw [← Real.rpow_natCast ((carlemanRadius x₀ x) ^ (β + 1)) 2,
            ← Real.rpow_natCast (carlemanRadius x₀ x) 2,
            ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
          congr 1; norm_num; ring
        have hr2β :
            (carlemanRadius x₀ x) ^ (2 * β) = ((carlemanRadius x₀ x) ^ β) ^ 2 := by
          rw [← Real.rpow_natCast ((carlemanRadius x₀ x) ^ β) 2, ← Real.rpow_mul hr_pos.le]
          congr 1; norm_num; ring
        have h1 : ((carlemanRadius x₀ x) ^ β) ^ 2 ≤ (lam / 2) ^ 2 :=
          pow_le_pow_left₀ (Real.rpow_pos_of_pos hr_pos β).le hrβ_le_half_lam 2
        have h2 : (carlemanRadius x₀ x) ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ hr_pos.le hr_le_R 2
        have h3 : 4 ≤ β ^ 2 := by nlinarith
        have hlb_ne : lam * β ≠ 0 := by positivity
        have hdiv_eq :
            (1 / 2 : ℝ) * (((carlemanRadius x₀ x) ^ (β + 1) * ‖gradient u x‖ / (lam * β)) ^ 2) =
            (((carlemanRadius x₀ x) ^ (2 * β) * (carlemanRadius x₀ x) ^ 2) /
              (2 * lam ^ 2 * β ^ 2)) * ‖gradient u x‖ ^ 2 := by
          rw [div_pow, mul_pow, hr_pow]; field_simp [hlb_ne]
        have hfrac_le :
            ((carlemanRadius x₀ x) ^ (2 * β) * (carlemanRadius x₀ x) ^ 2) /
              (2 * lam ^ 2 * β ^ 2) ≤ (1 / 4 : ℝ) * R ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          calc (carlemanRadius x₀ x) ^ (2 * β) * (carlemanRadius x₀ x) ^ 2
              ≤ (lam / 2) ^ 2 * R ^ 2 := by
                rw [hr2β]
                exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
            _ = (1 / 4 : ℝ) * (R ^ 2 * lam ^ 2) := by ring
            _ ≤ (1 / 2 : ℝ) * (β ^ 2 * (R ^ 2 * lam ^ 2)) := by
                have hmul : 4 * (R ^ 2 * lam ^ 2) ≤ β ^ 2 * (R ^ 2 * lam ^ 2) :=
                  mul_le_mul_of_nonneg_right h3 (by positivity)
                have hnn : 0 ≤ R ^ 2 * lam ^ 2 := by positivity
                linarith
            _ = ((1 / 4 : ℝ) * R ^ 2) * (2 * lam ^ 2 * β ^ 2) := by ring
        rw [hdiv_eq]
        exact mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg _)
      linarith
    set M_u1 := max (1 / 2 : ℝ) ((1 / 4 : ℝ) * R ^ 2)
    have hM_u1_pos : 0 < M_u1 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr_neg22_pos : 0 < (carlemanRadius x₀ x) ^ (-2 * β - 2) :=
      Real.rpow_pos_of_pos hr_pos (-2 * β - 2)
    have hamgm_u' :
        |u x| * ‖gradient u x‖ ≤
          M_u1 * (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            ‖gradient u x‖ ^ 2) := by
      have hm1 : (1 / 2 : ℝ) ≤ M_u1 := le_max_left _ _
      have hm2 : (1 / 4 : ℝ) * R ^ 2 ≤ M_u1 := le_max_right _ _
      have hterm1 :
          (1 / 2 : ℝ) * lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 ≤
          M_u1 * (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) := by
        have hnn : 0 ≤ lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
          positivity
        calc (1 / 2 : ℝ) * lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2
            = (1 / 2 : ℝ) *
                (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) := by ring
          _ ≤ M_u1 * (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) :=
              mul_le_mul_of_nonneg_right hm1 hnn
      have hterm2 : ((1 / 4 : ℝ) * R ^ 2) * ‖gradient u x‖ ^ 2 ≤ M_u1 * ‖gradient u x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
      calc |u x| * ‖gradient u x‖
          ≤ (1 / 2 : ℝ) * lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              ((1 / 4 : ℝ) * R ^ 2) * ‖gradient u x‖ ^ 2 := hamgm_u
        _ ≤ M_u1 * (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) +
              M_u1 * ‖gradient u x‖ ^ 2 := add_le_add hterm1 hterm2
        _ = M_u1 * (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              ‖gradient u x‖ ^ 2) := by ring
    have hMA_nn0 : 0 ≤ MA := (norm_nonneg (A x)).trans hMA_x
    have hWMA_nn : 0 ≤ carlemanWeight lam β x₀ x * MA := mul_nonneg hW_pos.le hMA_nn0
    calc (lam * β) * (4 * Λ * C₉ * ‖U₁ x‖)
        ≤ (lam * β) * (4 * Λ * C₉ * (carlemanWeight lam β x₀ x * MA *
            (|u x| * ‖gradient u x‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hU₁_le (by positivity)) (by positivity)
      _ ≤ (lam * β) * (4 * Λ * C₉ * (carlemanWeight lam β x₀ x * MA *
            (M_u1 * (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              ‖gradient u x‖ ^ 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hamgm_u' hWMA_nn) (by positivity)) (by positivity)
      _ = 4 * Λ * C₉ * MA * M_u1 * carlemanWeight lam β x₀ x *
            (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              lam * β * ‖gradient u x‖ ^ 2) := by ring
  have hr_neg22_pos : 0 < (carlemanRadius x₀ x) ^ (-2 * β - 2) :=
    Real.rpow_pos_of_pos hr_pos (-2 * β - 2)
  have hgrad_v_sq :
      ‖gradient v x‖ ^ 2 ≤
        2 * carlemanWeight lam β x₀ x *
          (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            ‖gradient u x‖ ^ 2) := by
    have hv_grad :
        gradient v x =
          carlemanHalfWeight lam β x₀ x •
            ((-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x) • (x - x₀) + gradient u x) := by
      dsimp only [v]
      rw [gradient_mul ((contDiffAt_carlemanHalfWeight lam β hxne).differentiableAt (by simp)) hu,
        gradient_carlemanHalfWeight lam β hxne, smul_add, smul_smul, smul_smul]
      congr 1; ring
    rw [hv_grad, norm_smul, Real.norm_eq_abs,
      abs_of_pos (carlemanHalfWeight_pos lam β x₀ x), mul_pow, carlemanHalfWeight_sq]
    set vec1 := (-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x) • (x - x₀)
    set vec2 := gradient u x
    have htri : ‖vec1 + vec2‖ ^ 2 ≤ 2 * ‖vec1‖ ^ 2 + 2 * ‖vec2‖ ^ 2 := by
      have hsq1 : ‖vec1 + vec2‖ ^ 2 ≤ (‖vec1‖ + ‖vec2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le vec1 vec2) 2
      nlinarith [sq_nonneg (‖vec1‖ - ‖vec2‖)]
    have hvec1_sq :
        ‖vec1‖ ^ 2 = lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      dsimp only [vec1]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos hlam_pos, abs_of_pos hβ_pos,
        abs_of_pos (Real.rpow_pos_of_pos hr_pos _), mul_pow, mul_pow, mul_pow, sq_abs]
      have hr_norm : ‖x - x₀‖ ^ 2 = (carlemanRadius x₀ x) ^ 2 := rfl
      have hr_pow : ((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * (carlemanRadius x₀ x) ^ 2 =
          (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
        rw [← Real.rpow_natCast ((carlemanRadius x₀ x) ^ (-β - 2)) 2,
          ← Real.rpow_natCast (carlemanRadius x₀ x) 2,
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; norm_num; ring
      rw [hr_norm]
      calc (lam * β) ^ 2 * ((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * u x ^ 2 *
              (carlemanRadius x₀ x) ^ 2
          = lam ^ 2 * β ^ 2 *
              (((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * (carlemanRadius x₀ x) ^ 2) * u x ^ 2 := by
            ring
        _ = lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * u x ^ 2 := by
            rw [hr_pow]
    calc carlemanWeight lam β x₀ x * ‖vec1 + vec2‖ ^ 2
        ≤ carlemanWeight lam β x₀ x * (2 * ‖vec1‖ ^ 2 + 2 * ‖vec2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htri hW_pos.le
      _ = _ := by rw [hvec1_sq]; ring
  have hMA_nonneg : 0 ≤ MA := (norm_nonneg (A x)).trans hMA_x
  have hV12_norm :
      (lam * β) * ‖V₁ x - V₂ x‖ ≤
        6 * R * MA ^ 2 * carlemanWeight lam β x₀ x *
          (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            lam * β * ‖gradient u x‖ ^ 2) := by
    have hV₁_le : ‖V₁ x‖ ≤ 2 * R * MA ^ 2 * ‖gradient v x‖ ^ 2 := by
      dsimp only [V₁]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      have h1 : |⟪x - x₀, A x (gradient v x)⟫_ℝ| ≤ R * MA * ‖gradient v x‖ := by
        calc |⟪x - x₀, A x (gradient v x)⟫_ℝ|
            ≤ ‖x - x₀‖ * ‖A x (gradient v x)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖x - x₀‖ * (‖A x‖ * ‖gradient v x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = carlemanRadius x₀ x * (‖A x‖ * ‖gradient v x‖) := rfl
          _ ≤ R * (MA * ‖gradient v x‖) :=
              mul_le_mul hr_le_R (mul_le_mul_of_nonneg_right hMA_x (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR_pos.le
          _ = R * MA * ‖gradient v x‖ := by ring
      have h2 : ‖A x (gradient v x)‖ ≤ MA * ‖gradient v x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hMA_x (norm_nonneg _))
      calc 2 * |⟪x - x₀, A x (gradient v x)⟫_ℝ| * ‖A x (gradient v x)‖
          ≤ 2 * (R * MA * ‖gradient v x‖) * (MA * ‖gradient v x‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 two_pos.le) h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hV₂_le : ‖V₂ x‖ ≤ R * MA ^ 2 * ‖gradient v x‖ ^ 2 := by
      dsimp only [V₂]
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |⟪A x (gradient v x), gradient v x⟫_ℝ| ≤ MA * ‖gradient v x‖ ^ 2 :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans (by
          have : ‖A x‖ * ‖gradient v x‖ * ‖gradient v x‖ ≤
              MA * ‖gradient v x‖ * ‖gradient v x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hMA_x (norm_nonneg _)) (norm_nonneg _)
          nlinarith))
      have h2 : ‖A x (x - x₀)‖ ≤ MA * R := by
        calc ‖A x (x - x₀)‖ ≤ ‖A x‖ * ‖x - x₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A x‖ * carlemanRadius x₀ x := rfl
          _ ≤ MA * R := mul_le_mul hMA_x hr_le_R hr_pos.le hMA_nonneg
      calc |⟪A x (gradient v x), gradient v x⟫_ℝ| * ‖A x (x - x₀)‖
          ≤ (MA * ‖gradient v x‖ ^ 2) * (MA * R) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hsub_le : ‖V₁ x - V₂ x‖ ≤ 3 * R * MA ^ 2 * ‖gradient v x‖ ^ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    calc (lam * β) * ‖V₁ x - V₂ x‖
        ≤ (lam * β) * (3 * R * MA ^ 2 * ‖gradient v x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ ≤ (lam * β) * (3 * R * MA ^ 2 * (2 * carlemanWeight lam β x₀ x *
            (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              ‖gradient u x‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgrad_v_sq (by positivity)) (by positivity)
      _ = _ := by ring
  have hV₃_norm :
      (lam * β) * ‖V₃ x‖ ≤
        C_P * carlemanWeight lam β x₀ x *
          (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            lam * β * ‖gradient u x‖ ^ 2) := by
    have hv_sq : (v x) ^ 2 = carlemanWeight lam β x₀ x * |u x| ^ 2 := by
      dsimp only [v]; rw [mul_pow, carlemanHalfWeight_sq, sq_abs]
    have hV₃_le : ‖V₃ x‖ ≤ C_P * carlemanWeight lam β x₀ x *
        lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      dsimp only [V₃]
      have hsc_nn : 0 ≤ lam * β * (carlemanWeight lam β x₀ x * |u x| ^ 2) :=
        mul_nonneg (by positivity) (mul_nonneg hW_pos.le (sq_nonneg _))
      rw [norm_smul, Real.norm_eq_abs, hv_sq, abs_of_nonneg hsc_nn]
      calc lam * β * (carlemanWeight lam β x₀ x * |u x| ^ 2) * ‖P x‖
          ≤ lam * β * (carlemanWeight lam β x₀ x * |u x| ^ 2) *
              (C_P * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2)) :=
            mul_le_mul_of_nonneg_left hP_le (by positivity)
        _ = _ := by ring
    calc (lam * β) * ‖V₃ x‖
        ≤ (lam * β) * (C_P * carlemanWeight lam β x₀ x *
            lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) :=
          mul_le_mul_of_nonneg_left hV₃_le (by positivity)
      _ = C_P * carlemanWeight lam β x₀ x *
            (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) := by ring
      _ ≤ _ := by
          have : 0 ≤ C_P * carlemanWeight lam β x₀ x * (lam * β * ‖gradient u x‖ ^ 2) := by
            positivity
          linarith
  dsimp only [U_raw]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htri :
      ‖(-4 * Λ * C₉) • U₁ x + (V₁ x - V₂ x) + V₃ x‖ ≤
        4 * Λ * C₉ * ‖U₁ x‖ + ‖V₁ x - V₂ x‖ + ‖V₃ x‖ := by
    have h1 := norm_add_le ((-4 * Λ * C₉) • U₁ x + (V₁ x - V₂ x)) (V₃ x)
    have h2 := norm_add_le ((-4 * Λ * C₉) • U₁ x) (V₁ x - V₂ x)
    have h3 : ‖(-4 * Λ * C₉) • U₁ x‖ = 4 * Λ * C₉ * ‖U₁ x‖ := by
      rw [norm_smul, Real.norm_eq_abs, show -4 * Λ * C₉ = -(4 * Λ * C₉) by ring,
        abs_neg, abs_of_pos (by positivity)]
    linarith
  have hsum_raw :
      (lam * β) * ‖(-4 * Λ * C₉) • U₁ x + (V₁ x - V₂ x) + V₃ x‖ ≤
        (4 * Λ * C₉ * MA * max (1 / 2 : ℝ) ((1 / 4 : ℝ) * R ^ 2) +
          6 * R * MA ^ 2 + C_P) * carlemanWeight lam β x₀ x *
          (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            lam * β * ‖gradient u x‖ ^ 2) := by
    calc (lam * β) * ‖(-4 * Λ * C₉) • U₁ x + (V₁ x - V₂ x) + V₃ x‖
        ≤ (lam * β) * (4 * Λ * C₉ * ‖U₁ x‖ + ‖V₁ x - V₂ x‖ + ‖V₃ x‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (lam * β) * (4 * Λ * C₉ * ‖U₁ x‖) + (lam * β) * ‖V₁ x - V₂ x‖ +
            (lam * β) * ‖V₃ x‖ := by ring
      _ ≤ _ := by linarith
  calc (m₀⁻¹ * lam * β) * ‖(-4 * Λ * C₉) • U₁ x + (V₁ x - V₂ x) + V₃ x‖
      = m₀⁻¹ * ((lam * β) * ‖(-4 * Λ * C₉) • U₁ x + (V₁ x - V₂ x) + V₃ x‖) := by ring
    _ ≤ m₀⁻¹ * ((4 * Λ * C₉ * MA * max (1 / 2 : ℝ) ((1 / 4 : ℝ) * R ^ 2) +
          6 * R * MA ^ 2 + C_P) * carlemanWeight lam β x₀ x *
          (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            lam * β * ‖gradient u x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_raw (by positivity)
    _ = _ := by dsimp only [C₂]; ring

end CarlemanHelpers

end Papers.arxiv_2206_09824
