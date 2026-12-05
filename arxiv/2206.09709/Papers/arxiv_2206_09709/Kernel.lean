module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2206_09709.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Reproducing Kernel Hilbert Spaces, Mirrored Kernels, and Boundedness

Reproducing kernel Hilbert space (RKHS) feature maps, mirrored kernels in dual coordinates,
bounded kernel assumptions, and Hilbert–Schmidt / operator-norm Jacobian estimates, following
Lukang Sun and Peter Richtárik (`arXiv:2206.09709v1`).

## Main declarations

* RKHS & mirrored kernel maps: `kerFeature`, `scalarKernel`, `mirroredKerFeature`,
  `mirroredKernel`, `evalProd`, `evalMirrored`.
* Bounded kernel assumption & regularity: `IsKernelBounded`, `IsKernelBounded.norm_kerFeature_le`,
  `IsKernelBounded.norm_evalMirrored_le`, `IsKernelBounded.contDiff_mirroredKerFeature`,
  `IsKernelBounded.sum_norm_deriv_mirroredKerFeature_sq_le`,
  `IsKernelBounded.contDiff_evalMirrored`,
  `IsKernelBounded.jacobianMatrix_evalMirrored_apply`,
  `IsKernelBounded.hilbertSchmidtNorm_jacobianMatrix_evalMirrored_le`,
  `IsKernelBounded.opNorm_fderiv_evalMirrored_le`.

## Source correspondence

* `\label{sec:prelimi}` (`arxiv.tex`): `kerFeature`,
  `scalarKernel`, `mirroredKerFeature`, `mirroredKernel`, `evalProd`, `evalMirrored`.
* `\label{Al-ker-bound}` (`arxiv.tex`): `IsKernelBounded`.
* `\label{lem:diff}`, `\label{eq:norm2-H}` (`arxiv.tex`):
  `IsKernelBounded.norm_evalMirrored_le`,
  `IsKernelBounded.sum_norm_deriv_mirroredKerFeature_sq_le`,
  `IsKernelBounded.hilbertSchmidtNorm_jacobianMatrix_evalMirrored_le`,
  `IsKernelBounded.opNorm_fderiv_evalMirrored_le`.

## Implementation notes

* `\label{lem:diff}` explicitly states `\label{Al-ker-bound}` while leaving the standing mirror-map
  assumption `\label{asp:mirrormap}` tacit in its hypothesis list (its bound `(B₂ * d / K) * ‖h‖`
  involves the strong convexity constant `K` of `Ψ` via `‖∇²Ψ*(x)‖_op ≤ K⁻¹`). Both
  `IsKernelBounded` and `IsMirrorMap` are included explicitly on
  `IsKernelBounded.hilbertSchmidtNorm_jacobianMatrix_evalMirrored_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open Set InnerProductSpace
open scoped Matrix Gradient BigOperators

section Kernel

variable {d : ℕ}

section ExplicitKernelDefs

variable (H₀ : Type*) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [CompleteSpace H₀] [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

/-- The feature map `θ ↦ k(θ, ·) ∈ H₀` of a real scalar-valued RKHS `H₀` on `ℝ^d`. -/
def kerFeature (θ : EuclideanSpace ℝ (Fin d)) : H₀ := RKHS.kerFun H₀ θ 1

theorem kerFeature_def (θ : EuclideanSpace ℝ (Fin d)) :
    kerFeature H₀ θ = RKHS.kerFun H₀ θ 1 := by rfl

/-- The scalar reproducing kernel `k(θ, θ') = k(θ', ·)(θ) = ⟪k(θ', ·), k(θ, ·)⟫_{H₀}`. -/
def scalarKernel (θ θ' : EuclideanSpace ℝ (Fin d)) : ℝ := kerFeature H₀ θ' θ

theorem scalarKernel_def (θ θ' : EuclideanSpace ℝ (Fin d)) :
    scalarKernel H₀ θ θ' = kerFeature H₀ θ' θ := by rfl

/-- The mirrored feature map `x ↦ k(∇Ψ*(x), ·) ∈ H₀`. -/
def mirroredKerFeature (ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : H₀ :=
  kerFeature H₀ (gradient ΨStar x)

theorem mirroredKerFeature_def (ΨStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mirroredKerFeature H₀ ΨStar x = kerFeature H₀ (gradient ΨStar x) := by rfl

/-- The mirrored scalar kernel `k_Ψ(x, y) = k(∇Ψ*(x), ∇Ψ*(y))`. -/
def mirroredKernel (ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scalarKernel H₀ (gradient ΨStar x) (gradient ΨStar y)

theorem mirroredKernel_def (ΨStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    mirroredKernel H₀ ΨStar x y = scalarKernel H₀ (gradient ΨStar x) (gradient ΨStar y) := by rfl

/-- Boundedness of the kernel and its first partial derivatives on `interior Ω`:
`k(θ, θ) ≤ B₁²` and `⟪∂_{θ_i} k(θ, ·), ∂_{θ_j} k(θ, ·)⟫ ≤ B₂²` for all `θ ∈ interior Ω` and
`i, j : Fin d`. -/
def IsKernelBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) (B₁ B₂ : ℝ) : Prop :=
  0 < B₁ ∧ 0 < B₂ ∧ ContDiffOn ℝ 1 (kerFeature H₀) (interior Ω) ∧
  (∀ θ ∈ interior Ω, scalarKernel H₀ θ θ ≤ B₁ ^ 2) ∧
  (∀ θ ∈ interior Ω, ∀ i j : Fin d,
    ⟪fderiv ℝ (kerFeature H₀) θ (EuclideanSpace.basisFun (Fin d) ℝ i),
      fderiv ℝ (kerFeature H₀) θ (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ ≤ B₂ ^ 2)

theorem isKernelBounded_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (B₁ B₂ : ℝ) :
    IsKernelBounded H₀ Ω B₁ B₂ =
      (0 < B₁ ∧ 0 < B₂ ∧ ContDiffOn ℝ 1 (kerFeature H₀) (interior Ω) ∧
      (∀ θ ∈ interior Ω, scalarKernel H₀ θ θ ≤ B₁ ^ 2) ∧
      (∀ θ ∈ interior Ω, ∀ i j : Fin d,
        ⟪fderiv ℝ (kerFeature H₀) θ (EuclideanSpace.basisFun (Fin d) ℝ i),
          fderiv ℝ (kerFeature H₀) θ (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ ≤ B₂ ^ 2)) := by rfl

@[simp, grind =]
theorem isKernelBounded_iff (Ω : Set (EuclideanSpace ℝ (Fin d))) (B₁ B₂ : ℝ) :
    IsKernelBounded H₀ Ω B₁ B₂ ↔
      0 < B₁ ∧ 0 < B₂ ∧ ContDiffOn ℝ 1 (kerFeature H₀) (interior Ω) ∧
      (∀ θ ∈ interior Ω, scalarKernel H₀ θ θ ≤ B₁ ^ 2) ∧
      (∀ θ ∈ interior Ω, ∀ i j : Fin d,
        ⟪fderiv ℝ (kerFeature H₀) θ (EuclideanSpace.basisFun (Fin d) ℝ i),
          fderiv ℝ (kerFeature H₀) θ (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ ≤ B₂ ^ 2) := by rfl

end ExplicitKernelDefs

section EvalDefs

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

/-- Point evaluation of an element `h ∈ H₀^d` at `θ ∈ ℝ^d`, returning a vector in `ℝ^d`. -/
def evalProd (h : PiLp 2 (fun _ : Fin d ↦ H₀)) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ h i θ)

theorem evalProd_def (h : PiLp 2 (fun _ : Fin d ↦ H₀)) (θ : EuclideanSpace ℝ (Fin d)) :
    evalProd h θ = WithLp.toLp 2 (fun i ↦ h i θ) := by rfl

@[simp, grind =]
theorem evalProd_apply (h : PiLp 2 (fun _ : Fin d ↦ H₀)) (θ : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : evalProd h θ i = h i θ := by rfl

/-- Point evaluation in dual coordinates `x ↦ evalProd h (∇Ψ*(x))`. -/
def evalMirrored (ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) (h : PiLp 2 (fun _ : Fin d ↦ H₀))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := evalProd h (gradient ΨStar x)

theorem evalMirrored_def (ΨStar : EuclideanSpace ℝ (Fin d) → ℝ) (h : PiLp 2 (fun _ : Fin d ↦ H₀))
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMirrored ΨStar h x = evalProd h (gradient ΨStar x) := by rfl

end EvalDefs

section BasicKernelAPI

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

@[simp, grind =]
theorem inner_kerFeature (f : H₀) (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪f, kerFeature H₀ θ⟫_ℝ = f θ := by simp [kerFeature]

@[simp, grind =]
theorem kerFeature_inner (θ : EuclideanSpace ℝ (Fin d)) (f : H₀) :
    ⟪kerFeature H₀ θ, f⟫_ℝ = f θ := by simp [kerFeature]

/-- The scalar kernel is the inner product of the feature vectors. -/
theorem scalarKernel_eq_inner (θ θ' : EuclideanSpace ℝ (Fin d)) :
    scalarKernel H₀ θ θ' = ⟪kerFeature H₀ θ, kerFeature H₀ θ'⟫_ℝ := by
  rw [scalarKernel, real_inner_comm, inner_kerFeature]

/-- Symmetry of the scalar kernel. -/
theorem scalarKernel_symm (θ θ' : EuclideanSpace ℝ (Fin d)) :
    scalarKernel H₀ θ θ' = scalarKernel H₀ θ' θ := by
  rw [scalarKernel_eq_inner, real_inner_comm, ← scalarKernel_eq_inner]

/-- The diagonal value of the scalar kernel equals `‖kerFeature H₀ θ‖²`. -/
theorem scalarKernel_self (θ : EuclideanSpace ℝ (Fin d)) :
    scalarKernel H₀ θ θ = ‖kerFeature H₀ θ‖ ^ 2 := by
  rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq]

/-- The mirrored scalar kernel is the inner product of mirrored feature vectors. -/
theorem mirroredKernel_eq_inner (ΨStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    mirroredKernel H₀ ΨStar x y =
      ⟪mirroredKerFeature H₀ ΨStar x, mirroredKerFeature H₀ ΨStar y⟫_ℝ :=
  scalarKernel_eq_inner (H₀ := H₀) (gradient ΨStar x) (gradient ΨStar y)

@[simp, grind =]
theorem evalMirrored_apply (ΨStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : PiLp 2 (fun _ : Fin d ↦ H₀)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    evalMirrored ΨStar h x i = ⟪h i, mirroredKerFeature H₀ ΨStar x⟫_ℝ := by
  simp [evalMirrored, evalProd, mirroredKerFeature]

end BasicKernelAPI

namespace IsKernelBounded

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] {Ω : Set (EuclideanSpace ℝ (Fin d))} {B₁ B₂ : ℝ}

/-- Strict positivity `0 < B₁`. -/
theorem pos_B₁ (hk : IsKernelBounded H₀ Ω B₁ B₂) : 0 < B₁ := hk.1

/-- Strict positivity `0 < B₂`. -/
theorem pos_B₂ (hk : IsKernelBounded H₀ Ω B₁ B₂) : 0 < B₂ := hk.2.1

/-- `C¹` regularity of `kerFeature H₀` on `interior Ω`. -/
theorem contDiffOn_kerFeature (hk : IsKernelBounded H₀ Ω B₁ B₂) :
    ContDiffOn ℝ 1 (kerFeature H₀) (interior Ω) := hk.2.2.1

/-- Norm bound on the kernel feature vector: `‖kerFeature H₀ θ‖ ≤ B₁` for `θ ∈ interior Ω`. -/
theorem norm_kerFeature_le (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Ω) : ‖kerFeature H₀ θ‖ ≤ B₁ := by
  have hsq : ‖kerFeature H₀ θ‖ ^ 2 ≤ B₁ ^ 2 := by
    rw [← scalarKernel_self (H₀ := H₀)]; exact hk.2.2.2.1 θ hθ
  nlinarith [norm_nonneg (kerFeature H₀ θ), hk.1]

/-- Pointwise evaluation bound in dual coordinates: `‖evalMirrored ΨStar h x‖ ≤ B₁ * ‖h‖`. -/
theorem norm_evalMirrored_le (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (h : PiLp 2 (fun _ : Fin d ↦ H₀)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖evalMirrored ΨStar h x‖ ≤ B₁ * ‖h‖ := by
  have hker := hk.norm_kerFeature_le (hΨ.gradient_psiStar_mem_interior x)
  have hsq : ‖evalMirrored ΨStar h x‖ ^ 2 ≤ (B₁ * ‖h‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [evalMirrored_apply, Real.norm_eq_abs, sq_abs]
    have hle : |⟪h i, mirroredKerFeature H₀ ΨStar x⟫_ℝ| ≤ B₁ * ‖h i‖ := by
      calc |⟪h i, mirroredKerFeature H₀ ΨStar x⟫_ℝ|
          ≤ ‖h i‖ * ‖mirroredKerFeature H₀ ΨStar x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖h i‖ * B₁ := mul_le_mul_of_nonneg_left hker (norm_nonneg _)
        _ = B₁ * ‖h i‖ := mul_comm _ _
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  nlinarith [norm_nonneg (evalMirrored ΨStar h x), mul_nonneg hk.1.le (norm_nonneg h)]

/-- `mirroredKerFeature H₀ ΨStar` is `C¹` everywhere on `ℝ^d`. -/
theorem contDiff_mirroredKerFeature (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K) :
    ContDiff ℝ 1 (mirroredKerFeature H₀ ΨStar) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (hk.2.2.1.contDiffAt (isOpen_interior.mem_nhds (hΨ.gradient_psiStar_mem_interior x))).comp x
      ((hΨ.contDiffAt_psiStar x).gradient_right (by norm_num))

/-- Sum of squared norms of the partial derivatives of the mirrored feature map:
`∑ i, ‖∂_{x_i} k_Ψ(x, ·)‖_{H₀}² ≤ (B₂ * d / K)²`. -/
theorem sum_norm_deriv_mirroredKerFeature_sq_le (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ‖fderiv ℝ (mirroredKerFeature H₀ ΨStar) x
      (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 ≤ (B₂ * d / K) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let θ := gradient ΨStar x
  have hθ : θ ∈ interior Ω := hΨ.gradient_psiStar_mem_interior x
  let H : Matrix (Fin d) (Fin d) ℝ := jacobianMatrix (gradient ΨStar) x
  have hkf_diff : DifferentiableAt ℝ (kerFeature H₀) θ :=
    (hk.2.2.1.contDiffAt (isOpen_interior.mem_nhds hθ)).differentiableAt one_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (gradient ΨStar) x :=
    ((hΨ.contDiffAt_psiStar x).gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hchain : ∀ i : Fin d, fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (e i) =
      ∑ j : Fin d, H j i • fderiv ℝ (kerFeature H₀) θ (e j) := fun i ↦ by
    have hfd : fderiv ℝ (mirroredKerFeature H₀ ΨStar) x =
        (fderiv ℝ (kerFeature H₀) θ).comp (fderiv ℝ (gradient ΨStar) x) :=
      (hkf_diff.hasFDerivAt.comp x hgrad_diff.hasFDerivAt).fderiv
    have hvec : fderiv ℝ (gradient ΨStar) x (e i) = ∑ j : Fin d, H j i • e j := by
      ext k; simp [H, jacobianMatrix_apply, e, EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [hfd, ContinuousLinearMap.comp_apply, hvec, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  let A : Matrix (Fin d) (Fin d) ℝ := H * Hᵀ
  have hA_diag : ∀ j : Fin d, A j j = ∑ i : Fin d, (H j i) ^ 2 := fun j ↦ by
    simp [A, Matrix.mul_apply, sq]
  have hA_off : ∀ j j' : Fin d, |A j j'| ≤ (A j j + A j' j') / 2 := fun j j' ↦ by
    have h1 : A j j' = ∑ i : Fin d, H j i * H j' i := by simp [A, Matrix.mul_apply]
    rw [h1, hA_diag j, hA_diag j', abs_le]; constructor
    · have := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        (by nlinarith [sq_nonneg (H j i + H j' i)] :
          (-(H j i) ^ 2 - (H j' i) ^ 2) / 2 ≤ H j i * H j' i)
      simp_rw [sub_div, neg_div, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_div] at this; linarith
    · have := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        (by nlinarith [sq_nonneg (H j i - H j' i)] :
          H j i * H j' i ≤ ((H j i) ^ 2 + (H j' i) ^ 2) / 2)
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div] at this; linarith
  have hker_abs : ∀ j j' : Fin d,
      |⟪fderiv ℝ (kerFeature H₀) θ (e j), fderiv ℝ (kerFeature H₀) θ (e j')⟫_ℝ| ≤ B₂ ^ 2 := by
    intro j j'
    have h1 := hk.2.2.2.2 θ hθ j j; have h2 := hk.2.2.2.2 θ hθ j' j'
    rw [real_inner_self_eq_norm_sq] at h1 h2
    have hle1 : ‖fderiv ℝ (kerFeature H₀) θ (e j)‖ ≤ B₂ := by
      nlinarith [norm_nonneg (fderiv ℝ (kerFeature H₀) θ (e j)), hk.2.1]
    have hle2 : ‖fderiv ℝ (kerFeature H₀) θ (e j')‖ ≤ B₂ := by
      nlinarith [norm_nonneg (fderiv ℝ (kerFeature H₀) θ (e j')), hk.2.1]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hle1 hle2 (norm_nonneg _) hk.2.1.le).trans_eq (sq B₂).symm)
  have hexpand : ∑ i : Fin d, ‖fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (e i)‖ ^ 2 =
      ∑ j : Fin d, ∑ j' : Fin d, A j j' *
        ⟪fderiv ℝ (kerFeature H₀) θ (e j), fderiv ℝ (kerFeature H₀) θ (e j')⟫_ℝ := by
    have hterm : ∀ i : Fin d, ‖fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (e i)‖ ^ 2 =
        ∑ j : Fin d, ∑ j' : Fin d, (H j i * H j' i) *
          ⟪fderiv ℝ (kerFeature H₀) θ (e j), fderiv ℝ (kerFeature H₀) θ (e j')⟫_ℝ := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, hchain i, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum]
      exact Finset.sum_congr rfl fun j' _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j' _ ↦ by rw [← Finset.sum_mul]; rfl
  have htr_bound : A.trace ≤ (d : ℝ) * (K⁻¹) ^ 2 := by
    have htr_eq : A.trace = hilbertSchmidtNorm H ^ 2 := by
      rw [hilbertSchmidtNorm_sq_eq_sum]
      simp [A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    have hsq := pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg H)
      (hilbertSchmidtNorm_le_sqrt_card_mul_opNorm H) 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), toEuclideanCLM_jacobianMatrix] at hsq
    exact htr_eq ▸ hsq.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hΨ.opNorm_hessianStar_le x) 2) (Nat.cast_nonneg d))
  calc ∑ i : Fin d, ‖fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (e i)‖ ^ 2
      = ∑ j : Fin d, ∑ j' : Fin d, A j j' *
          ⟪fderiv ℝ (kerFeature H₀) θ (e j), fderiv ℝ (kerFeature H₀) θ (e j')⟫_ℝ := hexpand
    _ ≤ ∑ j : Fin d, ∑ j' : Fin d, B₂ ^ 2 * ((A j j + A j' j') / 2) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ ?_
        have hprod := le_abs_self (A j j' *
          ⟪fderiv ℝ (kerFeature H₀) θ (e j), fderiv ℝ (kerFeature H₀) θ (e j')⟫_ℝ)
        rw [abs_mul] at hprod
        have h1 : 0 ≤ A j j := by rw [hA_diag]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h2 : 0 ≤ A j' j' := by rw [hA_diag]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith [mul_le_mul (hA_off j j') (hker_abs j j') (abs_nonneg _) (by linarith)]
    _ = B₂ ^ 2 * (d : ℝ) * A.trace := by
        have hsum_add : ∑ j : Fin d, ∑ j' : Fin d, (A j j + A j' j') / 2 = (d : ℝ) * A.trace := by
          have h1 : ∑ j : Fin d, ∑ j' : Fin d, (A j j + A j' j') / 2 =
              (∑ j : Fin d, ∑ _j' : Fin d, A j j / 2) +
                (∑ _j : Fin d, ∑ j' : Fin d, A j' j' / 2) := by
            simp_rw [add_div, Finset.sum_add_distrib]
          have h2 : ∑ j : Fin d, ∑ _j' : Fin d, A j j / 2 = (d : ℝ) * A.trace / 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              Matrix.trace, Matrix.diag_apply]
            simp_rw [mul_div_assoc', ← Finset.sum_div, ← Finset.mul_sum]
          have h3 : ∑ _j : Fin d, ∑ j' : Fin d, A j' j' / 2 = (d : ℝ) * A.trace / 2 := by
            simp [Matrix.trace, Matrix.diag_apply, ← Finset.sum_div]; ring
          rw [h1, h2, h3]; ring
        simp_rw [← Finset.mul_sum]; rw [hsum_add]; ring
    _ ≤ B₂ ^ 2 * (d : ℝ) * ((d : ℝ) * (K⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left htr_bound (by positivity)
    _ = (B₂ * d / K) ^ 2 := by have hK : K ≠ 0 := hΨ.pos_K.ne'; field_simp [hK]

/-- For every `h ∈ H₀^d`, the dual evaluation map `evalMirrored ΨStar h` is `C¹` on `ℝ^d`. -/
theorem contDiff_evalMirrored (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (h : PiLp 2 (fun _ : Fin d ↦ H₀)) :
    ContDiff ℝ 1 (evalMirrored ΨStar h) := by
  rw [contDiff_piLp]; intro i
  have hfun : (fun x ↦ evalMirrored ΨStar h x i) =
      fun x ↦ innerSL ℝ (h i) (mirroredKerFeature H₀ ΨStar x) := by ext x; simp
  exact hfun ▸ (innerSL ℝ (h i)).contDiff.comp (hk.contDiff_mirroredKerFeature hΨ)

/-- Entrywise formula for the Jacobian of `evalMirrored ΨStar h` in terms of the partial
derivatives of `mirroredKerFeature H₀ ΨStar`. -/
theorem jacobianMatrix_evalMirrored_apply (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (h : PiLp 2 (fun _ : Fin d ↦ H₀)) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacobianMatrix (evalMirrored ΨStar h) x i j =
      ⟪h i, fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ := by
  have hmk_diff : DifferentiableAt ℝ (mirroredKerFeature H₀ ΨStar) x :=
    (hk.contDiff_mirroredKerFeature hΨ).differentiable one_ne_zero x
  have hcoord_has : HasFDerivAt (fun y ↦ evalMirrored ΨStar h y i)
      ((innerSL ℝ (h i)).comp (fderiv ℝ (mirroredKerFeature H₀ ΨStar) x)) x := by
    have hfun : (fun y ↦ evalMirrored ΨStar h y i) =
        fun y ↦ innerSL ℝ (h i) (mirroredKerFeature H₀ ΨStar y) := by ext y; simp
    rw [hfun]; exact (innerSL ℝ (h i)).hasFDerivAt.comp x hmk_diff.hasFDerivAt
  have hev_diff : DifferentiableAt ℝ (evalMirrored ΨStar h) x :=
    (hk.contDiff_evalMirrored hΨ h).differentiable one_ne_zero x
  have hproj : HasFDerivAt (fun y ↦ (evalMirrored ΨStar h y).ofLp i)
      ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).comp (fderiv ℝ (evalMirrored ΨStar h) x)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (evalMirrored ΨStar h x) i).comp x hev_diff.hasFDerivAt
  have heq := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
    L (EuclideanSpace.basisFun (Fin d) ℝ j)) (hproj.unique hcoord_has)
  simpa [jacobianMatrix_apply] using heq

/-- Hilbert–Schmidt Jacobian bound for dual RKHS evaluation: for every
`h ∈ H₀^d` and `x ∈ ℝ^d`, `‖J(evalMirrored ΨStar h)(x)‖_HS ≤ (B₂ * d / K) * ‖h‖`. -/
theorem hilbertSchmidtNorm_jacobianMatrix_evalMirrored_le (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (h : PiLp 2 (fun _ : Fin d ↦ H₀)) (x : EuclideanSpace ℝ (Fin d)) :
    hilbertSchmidtNorm (jacobianMatrix (evalMirrored ΨStar h) x) ≤ (B₂ * d / K) * ‖h‖ := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hB2dK : 0 ≤ B₂ * d / K := by have := hk.pos_B₂.le; have := hΨ.pos_K.le; positivity
  have hsq : hilbertSchmidtNorm (jacobianMatrix (evalMirrored ΨStar h) x) ^ 2 ≤
      ((B₂ * d / K) * ‖h‖) ^ 2 := by
    rw [hilbertSchmidtNorm_sq_eq_sum, mul_pow, PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin d, ∑ j : Fin d, (jacobianMatrix (evalMirrored ΨStar h) x i j) ^ 2
        = ∑ i : Fin d, ∑ j : Fin d,
            ⟪h i, fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (e j)⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hk.jacobianMatrix_evalMirrored_apply hΨ h x i j]
      _ ≤ ∑ i : Fin d, ∑ j : Fin d,
            ‖h i‖ ^ 2 * ‖fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (e j)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
              (abs_real_inner_le_norm (h i) (fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (e j))) 2
      _ = (∑ i : Fin d, ‖h i‖ ^ 2) *
            (∑ j : Fin d, ‖fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (e j)‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∑ i : Fin d, ‖h i‖ ^ 2) * (B₂ * d / K) ^ 2 :=
          mul_le_mul_of_nonneg_left (hk.sum_norm_deriv_mirroredKerFeature_sq_le hΨ x)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (B₂ * d / K) ^ 2 * ∑ i : Fin d, ‖h i‖ ^ 2 := mul_comm _ _
  nlinarith [hilbertSchmidtNorm_nonneg (jacobianMatrix (evalMirrored ΨStar h) x),
    mul_nonneg hB2dK (norm_nonneg h)]

/-- Operator norm bound on the Fréchet derivative of `evalMirrored ΨStar h`:
`‖fderiv ℝ (evalMirrored ΨStar h) x‖ ≤ (B₂ * d / K) * ‖h‖`. -/
theorem opNorm_fderiv_evalMirrored_le (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (h : PiLp 2 (fun _ : Fin d ↦ H₀)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (evalMirrored ΨStar h) x‖ ≤ (B₂ * d / K) * ‖h‖ := by
  rw [← toEuclideanCLM_jacobianMatrix (evalMirrored ΨStar h) x]
  exact (opNorm_toEuclideanCLM_le_hilbertSchmidtNorm _).trans
    (hk.hilbertSchmidtNorm_jacobianMatrix_evalMirrored_le hΨ h x)

end IsKernelBounded

end Kernel

end Papers.arxiv_2206_09709

end
