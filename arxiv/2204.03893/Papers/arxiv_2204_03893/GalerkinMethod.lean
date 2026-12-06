module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, "On the fast assemblage of
   finite element matrices with application to nonlinear heat transfer problems",
   arXiv:2204.03893, https://arxiv.org/abs/2204.03893, DOI:
   https://doi.org/10.1016/j.amc.2022.127516. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Galerkin Spatial Semi-Discretization of Parabolic Diffusion–Reaction PDEs

Formalization in Lean 4 under standard Lean axioms of the classical finite element spatial
semi-discretization of scalar parabolic diffusion–reaction initial-boundary value problems from
Yannis Voet, *On the fast assemblage of finite element matrices with application to nonlinear heat
transfer problems* (`arXiv:2204.03893v2`, *Applied Mathematics and Computation* 436C (2023) 127516,
DOI `10.1016/j.amc.2022.127516`, Section 2).

## Main declarations

- **Euclidean differential operators and pointwise Green identity**:
  - `gradient_eucl_apply`, `inner_gradient_gradient`, `gradient_eucl_add`, `gradient_eucl_smul`,
    `gradient_eucl_finset_sum`, `contDiff_one_gradient`, `continuous_gradient`.
  - `fderivDivergence_smul`, `neg_fderivDivergence_smul_gradient_mul` (on Mathlib's `gradient` and
    `MeasureTheory.fderivDivergence`).
- **Diffusion–reaction bilinear form, weak equation, and general-dimension Green's theorem**:
  - `diffusionReactionForm`, `diffusionReactionForm_comm`,
    `diffusionReactionForm_add_left`, `diffusionReactionForm_smul_left`,
    `diffusionReactionForm_add_right`, `diffusionReactionForm_smul_right`,
    `diffusionReactionForm_sum_left`, `diffusionReactionForm_sum_right`,
    `diffusionReactionForm_self_nonneg`.
  - `weakParabolicEq`, `weakParabolicEq_iff`, `weakParabolicEq_zero`, `weakParabolicEq_smul`,
    `weakParabolicEq_add`, `weakParabolicEq_finset_sum`.
  - `strong_to_weak_of_isGaussGreenBoundaryDomain`,
    `weakParabolicEq_of_strong_of_isGaussGreenBoundaryDomain`, `weakParabolicEq_ball3_of_strong`.
  - `vec2D`, `rect2D`, `integral_rect2D_fderivDivergence`, `strong_to_weak_rect2D`,
    `rect2DBoundaryMeasure`, `rect2DOutwardNormal`, `rect2DGaussGreenBundle`,
    `isGaussGreenBoundaryDomain_rect2D`, `weakParabolicEq_rect2D_of_strong`,
    `integral_rect2D_fderivDivergence_id_unitSquare`.
- **Galerkin basis expansion, global FEM matrices, positive semidefiniteness, and equivalences**:
  - `galerkinFun`, `galerkinFun_apply`, `galerkinFun_zero`, `galerkinFun_add`,
    `galerkinFun_smul`, `galerkinFun_single`, `galerkinFun_mem_span`, `hasDerivAt_galerkinFun`,
    `gradient_galerkinFun`.
  - `globalMassMatrix`, `globalConductivityMatrix`, `globalReactionMatrix`,
    `globalStiffnessMatrix`, `globalLoadVec`.
  - `globalReactionMatrix_eq_globalMassMatrix`, `globalStiffnessMatrix_eq_add`,
    `globalMassMatrix_isSymm`, `globalConductivityMatrix_isSymm`,
    `globalReactionMatrix_isSymm`, `globalStiffnessMatrix_isSymm`,
    `globalMassMatrix_posSemidef`, `globalConductivityMatrix_posSemidef`,
    `globalStiffnessMatrix_posSemidef`.
  - `forall_mem_span_weakParabolicEq_iff`, `weakParabolicEq_galerkinFun_iff_indices`,
    `indices_format_iff_mulVec_eq`, `galerkin_variational_iff_mulVec_eq`,
    `posSemidef_globalStiffnessMatrix_rect2D_linearBasis`.

## Source correspondence

Coverage of `arXiv:2204.03893v2`, Section 2 (*Applied Mathematics and Computation* 436C (2023)
127516):
- Strong-form diffusion–reaction PDE and boundary conditions (Eqs. (1)–(4)) and strong-to-weak
  variational derivation via Green's identity and the divergence theorem in arbitrary dimension `d`
  on any bounded open Gauss–Green domain (Eq. (5)), with explicit 3D ball and 2D rectangular
  instantiations:
  `fderivDivergence_smul`, `neg_fderivDivergence_smul_gradient_mul`, `diffusionReactionForm`,
  `weakParabolicEq`, `strong_to_weak_of_isGaussGreenBoundaryDomain`,
  `weakParabolicEq_of_strong_of_isGaussGreenBoundaryDomain`, `weakParabolicEq_ball3_of_strong`,
  `isGaussGreenBoundaryDomain_rect2D`, `strong_to_weak_rect2D`, `weakParabolicEq_rect2D_of_strong`.
- Galerkin finite-dimensional subspace variational problem (Eq. (6)) for a.e.-differentiable
  piecewise-polynomial bases:
  `galerkinFun`, `galerkinFun_mem_span`, `hasDerivAt_galerkinFun`, `gradient_galerkinFun`,
  `forall_mem_span_weakParabolicEq_iff`.
- Componentwise nodal index equations (Eq. (7)):
  `weakParabolicEq_galerkinFun_iff_indices`.
- Global mass, conductivity, reaction, and stiffness matrices, right-hand side load vector, and
  matrix semi-discrete ODE $M \dot{\mathbf{u}}(t) + K \mathbf{u}(t) = \mathbf{f}(t)$ (Eq. (8)):
  `globalMassMatrix`, `globalConductivityMatrix`, `globalReactionMatrix`, `globalStiffnessMatrix`,
  `globalLoadVec`, `globalReactionMatrix_eq_globalMassMatrix`, `globalStiffnessMatrix_eq_add`,
  `indices_format_iff_mulVec_eq`, `galerkin_variational_iff_mulVec_eq`.

## Formalization notes

The Section 2 strong-to-weak derivation is proved in arbitrary dimension `d` on any bounded open
domain `Ω ⊆ ℝᵈ` carrying a Gauss–Green boundary bundle `IsGaussGreenBoundaryDomain Ω D`, and
instantiated on 3D Euclidean balls (`weakParabolicEq_ball3_of_strong`) as well as 2D axis-aligned
rectangles (`isGaussGreenBoundaryDomain_rect2D`, `weakParabolicEq_rect2D_of_strong`).
-/

public section

namespace Papers.arxiv_2204_03893

open MeasureTheory
open scoped Matrix

/-! ### 1. Euclidean Gradient, Divergence, and Differential Green Identity -/

section DifferentialOperators

/-- Coordinate evaluation of Mathlib's `gradient` on `EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_eucl_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    gradient u x r = fderiv ℝ u x (EuclideanSpace.single r 1) := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := u) (x := x) (y := EuclideanSpace.single r 1)
  rw [PiLp.inner_apply] at h; simpa [Pi.single_apply] using h

/-- Coordinate expansion of the Euclidean inner product of two gradients `∇u(x) · ∇w(x)`. -/
theorem inner_gradient_gradient {d : ℕ} (u w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient w x) =
      ∑ r : Fin d, gradient u x r * gradient w x r := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]

/-- Additivity of `gradient` at a point `x` where both `u` and `v` are differentiable. -/
theorem gradient_eucl_add {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    gradient (fun y ↦ u y + v y) x = gradient u x + gradient v x := by
  ext r; simp [gradient_eucl_apply, (hu.hasFDerivAt.fun_add hv.hasFDerivAt).fderiv]

/-- Scalar homogeneity of `gradient` under multiplication by a real constant `c`. -/
theorem gradient_eucl_smul {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ c * u y) x = c • gradient u x := by
  ext r
  simp [gradient_eucl_apply, show (fun y ↦ c * u y) = c • u from rfl, fderiv_const_smul_field]

/-- Linearity of `gradient` over a finite sum of scalar functions differentiable at `x`. -/
theorem gradient_eucl_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    gradient (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, gradient (f i) x := by
  ext r
  have hsum : HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt
  simp [gradient_eucl_apply, hsum.fderiv]

/-- If `u : EuclideanSpace ℝ (Fin d) → ℝ` is `C²`, its Euclidean gradient `gradient u` is `C¹`. -/
theorem contDiff_one_gradient {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (gradient u) := by
  have hcoord : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ fun r : Fin d ↦
      fderiv ℝ u x (EuclideanSpace.single r 1)) :=
    contDiff_pi.mpr fun r ↦
      (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hgr : gradient u = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
      fun x r ↦ fderiv ℝ u x (EuclideanSpace.single r 1) := by
    ext x r; exact gradient_eucl_apply u x r
  rw [hgr]; exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp hcoord

/-- Continuity of `gradient u` when `u` is `C¹`. -/
theorem continuous_gradient {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) : Continuous (gradient u) := by
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ fun r : Fin d ↦
      fderiv ℝ u x (EuclideanSpace.single r 1)) :=
    continuous_pi fun r ↦ ((hu.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      contDiff_const).continuous
  have hgr : gradient u = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
      fun x r ↦ fderiv ℝ u x (EuclideanSpace.single r 1) := by
    ext x r; exact gradient_eucl_apply u x r
  rw [hgr]; exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hcoord

/-- Product rule `∇ · (v w) = ∇v · w + v (∇ · w)` for `MeasureTheory.fderivDivergence` of a scalar
multiple of a vector field. -/
theorem fderivDivergence_smul {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x)
    (hw : ∀ r : Fin d, DifferentiableAt ℝ (fun y ↦ w y r) x) :
    fderivDivergence (fun y ↦ v y • w y) x =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient v x) (w x) + v x * fderivDivergence w x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmul := hv.hasFDerivAt.fun_mul (hw r).hasFDerivAt
  rw [show (fun y ↦ (v y • w y) r) = fun y ↦ v y * w y r from rfl, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    gradient_eucl_apply]
  ring

/-- Pointwise differential Green identity
`- (∇ · (c ∇u))(x) v(x) = c(x) (∇u(x) · ∇v(x)) - (∇ · (v c ∇u))(x)`. -/
theorem neg_fderivDivergence_smul_gradient_mul {d : ℕ}
    {c u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x)
    (hc : ∀ r : Fin d, DifferentiableAt ℝ (fun y ↦ c y * gradient u y r) x) :
    -fderivDivergence (fun y ↦ c y • gradient u y) x * v x =
      c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient v x) -
        fderivDivergence (fun y ↦ v y • (c y • gradient u y)) x := by
  rw [fderivDivergence_smul hv fun r ↦ by simpa using hc r, real_inner_smul_right, real_inner_comm]
  ring

end DifferentialOperators

/-! ### 2. Symmetric Diffusion–Reaction Form and Weak Variational Equation -/

section WeakFormulation

/-- Symmetric diffusion–reaction bilinear integral form
`a(u, v) = ∫_Ω c(x) (∇u(x) · ∇v(x)) dx + ∫_Ω a(x) u(x) v(x) dx` over `Ω ⊆ ℝ^d`. -/
noncomputable def diffusionReactionForm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient v x)) +
    (∫ x in Ω, a x * u x * v x)
theorem diffusionReactionForm_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a : EuclideanSpace ℝ (Fin d) → ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffusionReactionForm Ω c a u v =
      (∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient v x)) +
        (∫ x in Ω, a x * u x * v x) := by rfl
/-- Symmetry `a(u, v) = a(v, u)` of `diffusionReactionForm`. -/
theorem diffusionReactionForm_comm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffusionReactionForm Ω c a u v = diffusionReactionForm Ω c a v u := by
  rw [diffusionReactionForm_def, diffusionReactionForm_def]
  exact congrArg₂ (· + ·) (by congr 1; ext x; rw [real_inner_comm]) (by congr 1; ext x; ring)
/-- Left zero-preservation `a(0, v) = 0` of `diffusionReactionForm`. -/
@[simp] theorem diffusionReactionForm_zero_left {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a v : EuclideanSpace ℝ (Fin d) → ℝ) : diffusionReactionForm Ω c a 0 v = 0 := by
  have hz : (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0 := rfl
  simp [diffusionReactionForm_def, hz, gradient_fun_const]
/-- Right zero-preservation `a(u, 0) = 0` of `diffusionReactionForm`. -/
@[simp] theorem diffusionReactionForm_zero_right {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a u : EuclideanSpace ℝ (Fin d) → ℝ) : diffusionReactionForm Ω c a u 0 = 0 := by
  rw [diffusionReactionForm_comm, diffusionReactionForm_zero_left]
/-- Left scalar homogeneity `a(r u, v) = r a(u, v)` of `diffusionReactionForm`. -/
theorem diffusionReactionForm_smul_left {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffusionReactionForm Ω c a (fun x ↦ r * u x) v = r * diffusionReactionForm Ω c a u v := by
  rw [diffusionReactionForm_def, diffusionReactionForm_def, mul_add]; congr 1
  · rw [← integral_const_mul]; congr 1; ext x; rw [gradient_eucl_smul, real_inner_smul_left]; ring
  · rw [← integral_const_mul]; congr 1; ext x; ring
/-- Right scalar homogeneity `a(u, r v) = r a(u, v)` of `diffusionReactionForm`. -/
theorem diffusionReactionForm_smul_right {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffusionReactionForm Ω c a u (fun x ↦ r * v x) = r * diffusionReactionForm Ω c a u v := by
  rw [diffusionReactionForm_comm, diffusionReactionForm_smul_left, diffusionReactionForm_comm]

/-- Left additivity `a(u₁ + u₂, v) = a(u₁, v) + a(u₂, v)` of `diffusionReactionForm` under
almost-everywhere differentiability on `Ω`. -/
theorem diffusionReactionForm_add_left {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {c a u₁ u₂ v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ u₂ x)
    (hc₁ : IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u₁ x) (gradient v x)) Ω)
    (hc₂ : IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u₂ x) (gradient v x)) Ω)
    (ha₁ : IntegrableOn (fun x ↦ a x * u₁ x * v x) Ω)
    (ha₂ : IntegrableOn (fun x ↦ a x * u₂ x * v x) Ω) :
    diffusionReactionForm Ω c a (fun x ↦ u₁ x + u₂ x) v =
      diffusionReactionForm Ω c a u₁ v + diffusionReactionForm Ω c a u₂ v := by
  rw [diffusionReactionForm_def, diffusionReactionForm_def, diffusionReactionForm_def]
  have hd : ∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (fun y ↦ u₁ y + u₂ y) x) (gradient v x) =
      (∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u₁ x) (gradient v x)) +
        (∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u₂ x) (gradient v x)) := by
    have heq : (∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (gradient (fun y ↦ u₁ y + u₂ y) x) (gradient v x)) =
        ∫ x in Ω, (c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u₁ x) (gradient v x) +
          c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u₂ x) (gradient v x)) :=
      integral_congr_ae ((hu₁.and hu₂).mono fun x ⟨h₁, h₂⟩ ↦ by
        dsimp only; rw [gradient_eucl_add h₁ h₂, inner_add_left, mul_add])
    rw [heq]; exact integral_add hc₁ hc₂
  have hr : ∫ x in Ω, a x * (u₁ x + u₂ x) * v x =
      (∫ x in Ω, a x * u₁ x * v x) + (∫ x in Ω, a x * u₂ x * v x) := by
    rw [show (fun x ↦ a x * (u₁ x + u₂ x) * v x) = fun x ↦ a x * u₁ x * v x + a x * u₂ x * v x
      from funext fun x ↦ by ring]
    exact integral_add ha₁ ha₂
  rw [hd, hr]; ring

/-- Right additivity `a(u, v₁ + v₂) = a(u, v₁) + a(u, v₂)` of `diffusionReactionForm` under
almost-everywhere differentiability on `Ω`. -/
theorem diffusionReactionForm_add_right {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {c a u v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv₁ : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v₁ x)
    (hv₂ : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v₂ x)
    (hc₁ : IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient v₁ x)) Ω)
    (hc₂ : IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient v₂ x)) Ω)
    (ha₁ : IntegrableOn (fun x ↦ a x * u x * v₁ x) Ω)
    (ha₂ : IntegrableOn (fun x ↦ a x * u x * v₂ x) Ω) :
    diffusionReactionForm Ω c a u (fun x ↦ v₁ x + v₂ x) =
      diffusionReactionForm Ω c a u v₁ + diffusionReactionForm Ω c a u v₂ := by
  rw [diffusionReactionForm_comm Ω c a u, diffusionReactionForm_comm Ω c a u v₁,
    diffusionReactionForm_comm Ω c a u v₂]
  exact diffusionReactionForm_add_left hv₁ hv₂
    (hc₁.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_comm]))
    (hc₂.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_comm]))
    (ha₁.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring))
    (ha₂.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring))

/-- Finite-sum linearity in the left argument of `diffusionReactionForm` under almost-everywhere
differentiability on `Ω`. -/
theorem diffusionReactionForm_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {c a : EuclideanSpace ℝ (Fin d) → ℝ} {u : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (u i) x)
    (hc : ∀ i ∈ s, IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (u i) x) (gradient v x)) Ω)
    (ha : ∀ i ∈ s, IntegrableOn (fun x ↦ a x * u i x * v x) Ω) :
    diffusionReactionForm Ω c a (fun x ↦ ∑ i ∈ s, u i x) v =
      ∑ i ∈ s, diffusionReactionForm Ω c a (u i) v := by
  rw [diffusionReactionForm_def]
  have hd : ∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (fun y ↦ ∑ i ∈ s, u i y) x) (gradient v x) =
      ∑ i ∈ s, ∫ x in Ω, c x *
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (u i) x) (gradient v x) := by
    have heq : (∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (gradient (fun y ↦ ∑ i ∈ s, u i y) x) (gradient v x)) =
        ∫ x in Ω, ∑ i ∈ s, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (gradient (u i) x) (gradient v x) :=
      integral_congr_ae (((ae_ball_iff s.countable_toSet).mpr hu).mono fun x hx ↦ by
        dsimp only; rw [gradient_eucl_finset_sum s hx, sum_inner, Finset.mul_sum])
    rw [heq]; exact integral_finsetSum s hc
  have hr : ∫ x in Ω, a x * (∑ i ∈ s, u i x) * v x = ∑ i ∈ s, ∫ x in Ω, a x * u i x * v x := by
    rw [show (fun x ↦ a x * (∑ i ∈ s, u i x) * v x) = fun x ↦ ∑ i ∈ s, a x * u i x * v x from
      funext fun x ↦ by simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]]
    exact integral_finsetSum s ha
  rw [hd, hr, ← Finset.sum_add_distrib]; rfl

/-- Finite-sum linearity in the right argument of `diffusionReactionForm` under almost-everywhere
differentiability on `Ω`. -/
theorem diffusionReactionForm_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {c a u : EuclideanSpace ℝ (Fin d) → ℝ} {v : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (v i) x)
    (hc : ∀ i ∈ s, IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient (v i) x)) Ω)
    (ha : ∀ i ∈ s, IntegrableOn (fun x ↦ a x * u x * v i x) Ω) :
    diffusionReactionForm Ω c a u (fun x ↦ ∑ i ∈ s, v i x) =
      ∑ i ∈ s, diffusionReactionForm Ω c a u (v i) := by
  rw [diffusionReactionForm_comm Ω c a u, diffusionReactionForm_sum_left s hv
    (fun i hi ↦ (hc i hi).congr (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [real_inner_comm]))
    (fun i hi ↦ (ha i hi).congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring))]
  exact Finset.sum_congr rfl fun i _ ↦ diffusionReactionForm_comm Ω c a (v i) u

/-- Nonnegativity `0 ≤ a(u, u)` of `diffusionReactionForm` when `c ≥ 0` and `a ≥ 0` on a measurable
domain `Ω`. -/
theorem diffusionReactionForm_self_nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {c a : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ∀ x ∈ Ω, 0 ≤ c x) (ha : ∀ x ∈ Ω, 0 ≤ a x) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ diffusionReactionForm Ω c a u u := by
  rw [diffusionReactionForm_def]
  exact add_nonneg (setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hc x hx) real_inner_self_nonneg)
    (setIntegral_nonneg hΩ fun x hx ↦ by have hax := ha x hx; nlinarith [sq_nonneg (u x)])

/-- Weak spatial variational equation tested against `v`:
`∫_Ω m(x) du(x) v(x) dx + a(u, v) = ∫_Ω f(x) v(x) dx + ∫ g_N(x) v(x) dσ(x)`. -/
def weakParabolicEq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (m c a f gN : EuclideanSpace ℝ (Fin d) → ℝ) (du u v : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∫ x in Ω, m x * du x * v x) + diffusionReactionForm Ω c a u v =
    (∫ x in Ω, f x * v x) + (∫ x, gN x * v x ∂σ)
theorem weakParabolicEq_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (m c a f gN : EuclideanSpace ℝ (Fin d) → ℝ) (du u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakParabolicEq Ω σ m c a f gN du u v =
      ((∫ x in Ω, m x * du x * v x) + diffusionReactionForm Ω c a u v =
        (∫ x in Ω, f x * v x) + (∫ x, gN x * v x ∂σ)) := by rfl
@[simp, grind =] theorem weakParabolicEq_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (m c a f gN : EuclideanSpace ℝ (Fin d) → ℝ) (du u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakParabolicEq Ω σ m c a f gN du u v ↔
      (∫ x in Ω, m x * du x * v x) + diffusionReactionForm Ω c a u v =
        (∫ x in Ω, f x * v x) + (∫ x, gN x * v x ∂σ) := by rfl
/-- `weakParabolicEq` holds trivially for the zero test function `v = 0`. -/
theorem weakParabolicEq_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (m c a f gN du u : EuclideanSpace ℝ (Fin d) → ℝ) :
    weakParabolicEq Ω σ m c a f gN du u 0 := by simp

/-- Closure of `weakParabolicEq` under scalar multiplication of the test function `v`. -/
theorem weakParabolicEq_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    {m c a f gN du u v : EuclideanSpace ℝ (Fin d) → ℝ} (r : ℝ)
    (hv : weakParabolicEq Ω σ m c a f gN du u v) :
    weakParabolicEq Ω σ m c a f gN du u (fun x ↦ r * v x) := by
  rw [weakParabolicEq_iff] at hv ⊢
  rw [show (∫ x in Ω, m x * du x * (r * v x)) = r * ∫ x in Ω, m x * du x * v x from by
      rw [← integral_const_mul]; congr 1; ext x; ring,
    show (∫ x in Ω, f x * (r * v x)) = r * ∫ x in Ω, f x * v x from by
      rw [← integral_const_mul]; congr 1; ext x; ring,
    show (∫ x, gN x * (r * v x) ∂σ) = r * ∫ x, gN x * v x ∂σ from by
      rw [← integral_const_mul]; congr 1; ext x; ring,
    diffusionReactionForm_smul_right]
  linear_combination r * hv

/-- Closure of `weakParabolicEq` under addition of a.e.-differentiable test functions `v₁` and
`v₂`. -/
theorem weakParabolicEq_add {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    {m c a f gN du u v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv₁_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v₁ x)
    (hv₂_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v₂ x)
    (hm₁ : IntegrableOn (fun x ↦ m x * du x * v₁ x) Ω)
    (hm₂ : IntegrableOn (fun x ↦ m x * du x * v₂ x) Ω)
    (hc₁ : IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient v₁ x)) Ω)
    (hc₂ : IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient v₂ x)) Ω)
    (ha₁ : IntegrableOn (fun x ↦ a x * u x * v₁ x) Ω)
    (ha₂ : IntegrableOn (fun x ↦ a x * u x * v₂ x) Ω)
    (hf₁ : IntegrableOn (fun x ↦ f x * v₁ x) Ω) (hf₂ : IntegrableOn (fun x ↦ f x * v₂ x) Ω)
    (hg₁ : Integrable (fun x ↦ gN x * v₁ x) σ) (hg₂ : Integrable (fun x ↦ gN x * v₂ x) σ)
    (heq₁ : weakParabolicEq Ω σ m c a f gN du u v₁)
    (heq₂ : weakParabolicEq Ω σ m c a f gN du u v₂) :
    weakParabolicEq Ω σ m c a f gN du u (fun x ↦ v₁ x + v₂ x) := by
  have hint_add {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
      {w : EuclideanSpace ℝ (Fin d) → ℝ}
      (h₁ : Integrable (fun x ↦ w x * v₁ x) μ) (h₂ : Integrable (fun x ↦ w x * v₂ x) μ) :
      (∫ x, w x * (v₁ x + v₂ x) ∂μ) = (∫ x, w x * v₁ x ∂μ) + (∫ x, w x * v₂ x ∂μ) := by
    rw [show (fun x ↦ w x * (v₁ x + v₂ x)) = fun x ↦ w x * v₁ x + w x * v₂ x from
      funext fun x ↦ mul_add _ _ _]
    exact integral_add h₁ h₂
  rw [weakParabolicEq_iff] at heq₁ heq₂ ⊢
  rw [hint_add hm₁ hm₂, hint_add hf₁ hf₂, hint_add hg₁ hg₂,
    diffusionReactionForm_add_right hv₁_diff hv₂_diff hc₁ hc₂ ha₁ ha₂]
  linarith

/-- Closure of `weakParabolicEq` under finite sums of a.e.-differentiable test functions. -/
theorem weakParabolicEq_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    {m c a f gN du u : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_diff : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (v i) x)
    (hm : ∀ i ∈ s, IntegrableOn (fun x ↦ m x * du x * v i x) Ω)
    (hc : ∀ i ∈ s, IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient (v i) x)) Ω)
    (ha : ∀ i ∈ s, IntegrableOn (fun x ↦ a x * u x * v i x) Ω)
    (hf : ∀ i ∈ s, IntegrableOn (fun x ↦ f x * v i x) Ω)
    (hg : ∀ i ∈ s, Integrable (fun x ↦ gN x * v i x) σ)
    (heq : ∀ i ∈ s, weakParabolicEq Ω σ m c a f gN du u (v i)) :
    weakParabolicEq Ω σ m c a f gN du u (fun x ↦ ∑ i ∈ s, v i x) := by
  have hint_sum {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
      {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ i ∈ s, Integrable (fun x ↦ w x * v i x) μ) :
      (∫ x, w x * (∑ i ∈ s, v i x) ∂μ) = ∑ i ∈ s, ∫ x, w x * v i x ∂μ := by
    rw [show (fun x ↦ w x * (∑ i ∈ s, v i x)) = fun x ↦ ∑ i ∈ s, w x * v i x from
      funext fun x ↦ Finset.mul_sum _ _ _]
    exact integral_finsetSum s hw
  rw [weakParabolicEq_iff, hint_sum hm, hint_sum hf, hint_sum hg,
    diffusionReactionForm_sum_right s hv_diff hc ha, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ (weakParabolicEq_iff _ _ _ _ _ _ _ _ _ _).mp (heq i hi)

end WeakFormulation

/-! ### 3. 2D Rectangular Divergence Theorem and Strong-to-Weak Variational Derivation -/

section Rect2DGreen

/-- Planar Euclidean point `(x₁, x₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2D (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, x₂]

/-- Definitional unfolding of `vec2D`. -/
theorem vec2D_def (x₁ x₂ : ℝ) : vec2D x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := by rfl

@[simp, grind =] theorem vec2D_zero (x₁ x₂ : ℝ) : vec2D x₁ x₂ 0 = x₁ := by rfl

@[simp, grind =] theorem vec2D_one (x₁ x₂ : ℝ) : vec2D x₁ x₂ 1 = x₂ := by rfl

/-- Open axis-aligned rectangle `(a₁, b₁) × (a₂, b₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rect2D (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo a₂ b₂}

/-- Definitional unfolding of `rect2D`. -/
theorem rect2D_def (a₁ b₁ a₂ b₂ : ℝ) :
    rect2D a₁ b₁ a₂ b₂ = {x | x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo a₂ b₂} := by rfl

@[simp, grind =] theorem mem_rect2D_iff {a₁ b₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rect2D a₁ b₁ a₂ b₂ ↔ x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo a₂ b₂ := by rfl

/-- `rect2D a₁ b₁ a₂ b₂` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_rect2D (a₁ b₁ a₂ b₂ : ℝ) : IsOpen (rect2D a₁ b₁ a₂ b₂) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

/-- `rect2D a₁ b₁ a₂ b₂` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_rect2D (a₁ b₁ a₂ b₂ : ℝ) : MeasurableSet (rect2D a₁ b₁ a₂ b₂) :=
  (isOpen_rect2D a₁ b₁ a₂ b₂).measurableSet

private noncomputable def prodEquivEucl2D : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

private lemma prodEquivEucl2D_apply (p : ℝ × ℝ) : prodEquivEucl2D p = vec2D p.1 p.2 := by
  ext i; fin_cases i <;> rfl

private lemma measurePreserving_prodEquivEucl2D :
    MeasurePreserving prodEquivEucl2D volume volume := by
  have hfn : (prodEquivEucl2D : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      (@WithLp.toLp 2 (Fin 2 → ℝ)) ∘ MeasurableEquiv.finTwoArrow.symm := by
    ext p i; fin_cases i <;> rfl
  rw [hfn]
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma contDiff_coord2D {n : WithTop ℕ∞}
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hW : ContDiff ℝ n W) (r : Fin 2) :
    ContDiff ℝ n (fun y ↦ W y r) :=
  (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hW

private lemma integrableOn_rect2D_of_continuous {a₁ b₁ a₂ b₂ : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    IntegrableOn g (rect2D a₁ b₁ a₂ b₂) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := prodEquivEucl2D '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image prodEquivEucl2D.continuous
  refine (hg.continuousOn.integrableOn_compact hK).mono_set fun x hx ↦
    ⟨(x 0, x 1), ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩, ?_⟩
  rw [prodEquivEucl2D_apply]; ext i; fin_cases i <;> rfl

private lemma continuous_vec2D_right (c : ℝ) : Continuous (vec2D c) := by
  simpa only [Function.comp_def, id_eq, prodEquivEucl2D_apply] using
    prodEquivEucl2D.continuous.comp (continuous_const.prodMk continuous_id)

private lemma continuous_vec2D_left (c : ℝ) : Continuous (fun x₁ ↦ vec2D x₁ c) := by
  simpa only [Function.comp_def, id_eq, prodEquivEucl2D_apply] using
    prodEquivEucl2D.continuous.comp (continuous_id.prodMk continuous_const)

/-- Two-dimensional divergence theorem on `rect2D a₁ b₁ a₂ b₂` (`a₁ ≤ b₁`, `a₂ ≤ b₂`) for a `C¹`
vector field `F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_rect2D_fderivDivergence {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiff ℝ 1 F) :
    (∫ x in rect2D a₁ b₁ a₂ b₂, fderivDivergence F x) =
      (∫ x₂ in Set.Ioo a₂ b₂, (F (vec2D b₁ x₂) 0 - F (vec2D a₁ x₂) 0)) +
        (∫ x₁ in Set.Ioo a₁ b₁, (F (vec2D x₁ b₂) 1 - F (vec2D x₁ a₂) 1)) := by
  have hF0 := contDiff_coord2D hF 0
  have hF1 := contDiff_coord2D hF 1
  let f : ℝ × ℝ → ℝ := fun p ↦ F (prodEquivEucl2D p) 0
  let g : ℝ × ℝ → ℝ := fun p ↦ F (prodEquivEucl2D p) 1
  have hf : ContDiff ℝ 1 f := hF0.comp prodEquivEucl2D.contDiff
  have hg : ContDiff ℝ 1 g := hF1.comp prodEquivEucl2D.contDiff
  let f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    (fderiv ℝ (fun y ↦ F y 0) (prodEquivEucl2D p)).comp prodEquivEucl2D.toContinuousLinearMap
  let g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    (fderiv ℝ (fun y ↦ F y 1) (prodEquivEucl2D p)).comp prodEquivEucl2D.toContinuousLinearMap
  have hpre : prodEquivEucl2D ⁻¹' rect2D a₁ b₁ a₂ b₂ = Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ := by
    ext p; simp [prodEquivEucl2D_apply, Set.mem_prod]
  have hdiv_eq (p : ℝ × ℝ) :
      fderivDivergence F (prodEquivEucl2D p) = f' p (1, 0) + g' p (0, 1) := by
    rw [fderivDivergence_apply, Fin.sum_univ_two]
    have he0 : prodEquivEucl2D (1, 0) = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp [prodEquivEucl2D_apply]
    have he1 : prodEquivEucl2D (0, 1) = EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [prodEquivEucl2D_apply]
    simp [f', g', he0, he1]
  have hc0 : Continuous fun p : ℝ × ℝ ↦ f' p (1, 0) :=
    (((hf.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      (contDiff_const (c := ((1, 0) : ℝ × ℝ)))).continuous).congr fun p ↦ congrArg
        (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0))
        (((hF0.differentiable one_ne_zero _).hasFDerivAt).comp p prodEquivEucl2D.hasFDerivAt).fderiv
  have hc1 : Continuous fun p : ℝ × ℝ ↦ g' p (0, 1) :=
    (((hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      (contDiff_const (c := ((0, 1) : ℝ × ℝ)))).continuous).congr fun p ↦ congrArg
        (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1))
        (((hF1.differentiable one_ne_zero _).hasFDerivAt).comp p prodEquivEucl2D.hasFDerivAt).fderiv
  have hdiv_cont : Continuous fun p : ℝ × ℝ ↦ f' p (1, 0) + g' p (0, 1) := hc0.add hc1
  have h_pull : (∫ x in rect2D a₁ b₁ a₂ b₂, fderivDivergence F x) =
      ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, (f' p (1, 0) + g' p (0, 1)) := by
    rw [← (measurePreserving_prodEquivEucl2D.setIntegral_preimage_emb
      prodEquivEucl2D.toHomeomorph.measurableEmbedding (fderivDivergence F) (rect2D a₁ b₁ a₂ b₂)),
      hpre]
    congr 1; ext p; exact hdiv_eq p
  have h_ic : ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, (f' p (1, 0) + g' p (0, 1)) =
      ∫ p in Set.Icc (a₁, a₂) (b₁, b₂), (f' p (1, 0) + g' p (0, 1)) := by
    have h_icc : IntegrableOn (fun p ↦ f' p (1, 0) + g' p (0, 1))
        (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
      hdiv_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h_ioo := h_icc.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    rw [Set.Icc_prod_eq]
    change ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, (f' p (1, 0) + g' p (0, 1)) =
      ∫ p in Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, (f' p (1, 0) + g' p (0, 1))
    erw [setIntegral_prod _ h_ioo, setIntegral_prod _ h_icc]
    rw [setIntegral_congr_set Ioo_ae_eq_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ setIntegral_congr_set Ioo_ae_eq_Icc
  have h_div := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g f' g'
    (a₁, a₂) (b₁, b₂) ⟨ha₁, ha₂⟩ hf.continuous.continuousOn hg.continuous.continuousOn
    (fun p _ ↦ ((hF0.differentiable one_ne_zero _).hasFDerivAt).comp p prodEquivEucl2D.hasFDerivAt)
    (fun p _ ↦ ((hF1.differentiable one_ne_zero _).hasFDerivAt).comp p prodEquivEucl2D.hasFDerivAt)
    (hdiv_cont.continuousOn.integrableOn_compact isCompact_Icc)
  have hint_edge {α β : ℝ} (hαβ : α ≤ β) {q₁ q₂ : ℝ → ℝ} (hq₁ : Continuous q₁)
      (hq₂ : Continuous q₂) :
      (∫ t in α..β, q₁ t) - (∫ t in α..β, q₂ t) = ∫ t in Set.Ioo α β, (q₁ t - q₂ t) := by
    have hi (q : ℝ → ℝ) (hq : Continuous q) : IntegrableOn q (Set.Ioo α β) :=
      (hq.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [intervalIntegral.integral_of_le hαβ, intervalIntegral.integral_of_le hαβ,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      ← integral_sub (hi q₁ hq₁) (hi q₂ hq₂)]
  have h_edge₁ := hint_edge ha₁ (q₁ := fun x ↦ g (x, b₂)) (q₂ := fun x ↦ g (x, a₂))
    (hg.continuous.comp (continuous_id.prodMk continuous_const))
    (hg.continuous.comp (continuous_id.prodMk continuous_const))
  have h_edge₂ := hint_edge ha₂ (q₁ := fun y ↦ f (b₁, y)) (q₂ := fun y ↦ f (a₁, y))
    (hf.continuous.comp (continuous_const.prodMk continuous_id))
    (hf.continuous.comp (continuous_const.prodMk continuous_id))
  dsimp only at h_div; simp only [f, g, prodEquivEucl2D_apply] at h_edge₁ h_edge₂ h_div
  rw [h_pull, h_ic, h_div]; linarith

/-- General-dimension strong-to-weak variational identity on any bounded open domain `Ω ⊆ ℝᵈ`
carrying a `GaussGreenBundle` satisfying `IsGaussGreenBoundaryDomain Ω D`. -/
theorem strong_to_weak_of_isGaussGreenBoundaryDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hD : IsGaussGreenBoundaryDomain Ω D)
    {m c a f du u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Continuous m) (hdu : Continuous du) (hc : ContDiff ℝ 1 c)
    (hu : ContDiff ℝ 2 u) (ha : Continuous a) (hf : Continuous f) (hv : ContDiff ℝ 1 v)
    (hpde : ∀ x ∈ Ω,
      m x * du x - fderivDivergence (fun y ↦ c y • gradient u y) x + a x * u x = f x) :
    (∫ x in Ω, m x * du x * v x) + diffusionReactionForm Ω c a u v =
      (∫ x in Ω, f x * v x) +
        ∫ x in frontier Ω,
          c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (D.outwardNormal x) * v x
          ∂D.boundaryMeasure := by
  let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ v y • (c y • gradient u y)
  have hcgrad : ContDiff ℝ 1 (fun y ↦ c y • gradient u y) := hc.smul (contDiff_one_gradient hu)
  have hW : ContDiff ℝ 1 W := hv.smul hcgrad
  rw [isGaussGreenBoundaryDomain_iff] at hD
  obtain ⟨_, _, _, _, _, _, _, hGG⟩ := hD
  obtain ⟨hint_W, _, hdiv_eq⟩ := hGG W hW
  have hoc {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) : IntegrableOn g Ω :=
    (hg.continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hint_m : IntegrableOn (fun x ↦ m x * du x * v x) Ω := hoc ((hm.mul hdu).mul hv.continuous)
  have hint_c : IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient v x)) Ω :=
    hoc (hc.continuous.mul ((contDiff_one_gradient hu).continuous.inner (continuous_gradient hv)))
  have hint_a : IntegrableOn (fun x ↦ a x * u x * v x) Ω :=
    hoc ((ha.mul hu.continuous).mul hv.continuous)
  have hint_f : IntegrableOn (fun x ↦ f x * v x) Ω := hoc (hf.mul hv.continuous)
  have hpt : ∀ x ∈ Ω, m x * du x * v x + (c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient u x) (gradient v x) + a x * u x * v x) = f x * v x + fderivDivergence W x :=
    fun x hx ↦ by
      have hv_d := hv.differentiable one_ne_zero x
      have hc_d (r : Fin d) : DifferentiableAt ℝ (fun y ↦ c y * gradient u y r) x :=
        (hc.differentiable one_ne_zero x).fun_mul
          (((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt).comp x
            ((contDiff_one_gradient hu).differentiable one_ne_zero x))
      have hgreen := neg_fderivDivergence_smul_gradient_mul hv_d hc_d
      have hp := hpde x hx
      dsimp only [W]; linear_combination v x * hp - hgreen
  have h_lhs : (∫ x in Ω, m x * du x * v x) + diffusionReactionForm Ω c a u v =
      ∫ x in Ω, (m x * du x * v x + (c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (gradient u x) (gradient v x) + a x * u x * v x)) := by
    rw [diffusionReactionForm_def, ← integral_add hint_c hint_a]
    exact (integral_add hint_m (hint_c.add hint_a)).symm
  rw [h_lhs, setIntegral_congr_fun hΩ_open.measurableSet hpt, integral_add hint_f hint_W, hdiv_eq]
  congr 1
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_
  dsimp only [W]; rw [real_inner_smul_left, real_inner_smul_left]; ring

/-- General-dimension strong-implies-weak theorem in `weakParabolicEq` form on any bounded open
domain `Ω ⊆ ℝᵈ` with `IsGaussGreenBoundaryDomain Ω D` and a mixed Dirichlet–Neumann partition
`(Γ_D, Γ_N)` of `frontier Ω` up to a `D.boundaryMeasure`-null set. -/
theorem weakParabolicEq_of_strong_of_isGaussGreenBoundaryDomain {d : ℕ}
    {Ω Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hD : IsGaussGreenBoundaryDomain Ω D)
    (hΓ_N : MeasurableSet Γ_N) (hdisj : Disjoint Γ_D Γ_N)
    (hnull : D.boundaryMeasure (frontier Ω \ (Γ_D ∪ Γ_N)) = 0)
    {m c a f gN du u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : Continuous m) (hdu : Continuous du) (hc : ContDiff ℝ 1 c)
    (hu : ContDiff ℝ 2 u) (ha : Continuous a) (hf : Continuous f)
    (_hgN : Continuous gN) (hv : ContDiff ℝ 1 v)
    (hpde : ∀ x ∈ Ω,
      m x * du x - fderivDivergence (fun y ↦ c y • gradient u y) x + a x * u x = f x)
    (hbc_N : ∀ x ∈ frontier Ω, x ∈ Γ_N →
      c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (D.outwardNormal x) = gN x)
    (hv_D : ∀ x ∈ frontier Ω, x ∈ Γ_D → v x = 0) :
    weakParabolicEq Ω (D.boundaryMeasure.restrict Γ_N) m c a f gN du u v := by
  rw [weakParabolicEq_iff, strong_to_weak_of_isGaussGreenBoundaryDomain hΩ_open hΩ_bdd hD hm hdu
    hc hu ha hf hv hpde]
  congr 1
  rw [isGaussGreenBoundaryDomain_iff] at hD
  have hres : D.boundaryMeasure.restrict (frontier Ω) = D.boundaryMeasure :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hD.2.2.2.2.1)
  have hR : (∫ x, gN x * v x ∂(D.boundaryMeasure.restrict Γ_N)) =
      ∫ x in frontier Ω, Γ_N.indicator (fun x ↦ gN x * v x) x ∂D.boundaryMeasure := by
    rw [← integral_indicator hΓ_N]; nth_rw 1 [← hres]
  rw [hR]
  refine setIntegral_congr_ae isClosed_frontier.measurableSet ?_
  have hae_part : ∀ᵐ x ∂D.boundaryMeasure, x ∈ frontier Ω → x ∈ Γ_D ∪ Γ_N := by
    rw [ae_iff]
    exact measure_mono_null (show {x | ¬(x ∈ frontier Ω → x ∈ Γ_D ∪ Γ_N)} ⊆
      frontier Ω \ (Γ_D ∪ Γ_N) from fun x hx ↦ by push Not at hx; exact hx) hnull
  filter_upwards [hae_part] with x hx hxf
  rcases hx hxf with hxD | hxN
  · simp [Set.indicator_of_notMem (hdisj.notMem_of_mem_left hxD), hv_D x hxf hxD]
  · rw [Set.indicator_of_mem hxN, hbc_N x hxf hxN]

/-- Concrete 3D strong-implies-weak theorem on open Euclidean balls `Metric.ball x₀ R` (`0 < R`)
via `PaperLib`'s `isGaussGreenBoundaryDomain_ball3`. -/
theorem weakParabolicEq_ball3_of_strong {x₀ : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 < R)
    {Γ_D Γ_N : Set (EuclideanSpace ℝ (Fin 3))} (hΓ_N : MeasurableSet Γ_N)
    (hdisj : Disjoint Γ_D Γ_N) (hcov : frontier (Metric.ball x₀ R) ⊆ Γ_D ∪ Γ_N)
    {m c a f gN du u v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : Continuous m) (hdu : Continuous du) (hc : ContDiff ℝ 1 c)
    (hu : ContDiff ℝ 2 u) (ha : Continuous a) (hf : Continuous f)
    (hgN : Continuous gN) (hv : ContDiff ℝ 1 v)
    (hpde : ∀ x ∈ Metric.ball x₀ R,
      m x * du x - fderivDivergence (fun y ↦ c y • gradient u y) x + a x * u x = f x)
    (hbc_N : ∀ x ∈ frontier (Metric.ball x₀ R), x ∈ Γ_N →
      c x * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
        (gradient u x) ((ballGaussGreenBundle3 x₀ R).outwardNormal x) = gN x)
    (hv_D : ∀ x ∈ frontier (Metric.ball x₀ R), x ∈ Γ_D → v x = 0) :
    weakParabolicEq (Metric.ball x₀ R)
      ((ballGaussGreenBundle3 x₀ R).boundaryMeasure.restrict Γ_N) m c a f gN du u v :=
  weakParabolicEq_of_strong_of_isGaussGreenBoundaryDomain Metric.isOpen_ball Metric.isBounded_ball
    (isGaussGreenBoundaryDomain_ball3 x₀ hR) hΓ_N hdisj
    (by rw [Set.sdiff_eq_empty.mpr hcov, measure_empty]) hm hdu hc hu ha hf hgN hv hpde hbc_N hv_D

/-- Union of the four open boundary edges of `rect2D a₁ b₁ a₂ b₂`. -/
def rect2DOpenEdges (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (vec2D b₁ '' Set.Ioo a₂ b₂) ∪ (vec2D a₁ '' Set.Ioo a₂ b₂) ∪
    ((fun x₁ ↦ vec2D x₁ b₂) '' Set.Ioo a₁ b₁) ∪ ((fun x₁ ↦ vec2D x₁ a₂) '' Set.Ioo a₁ b₁)

/-- Definitional unfolding of `rect2DOpenEdges`. -/
theorem rect2DOpenEdges_def (a₁ b₁ a₂ b₂ : ℝ) :
    rect2DOpenEdges a₁ b₁ a₂ b₂ =
      (vec2D b₁ '' Set.Ioo a₂ b₂) ∪ (vec2D a₁ '' Set.Ioo a₂ b₂) ∪
        ((fun x₁ ↦ vec2D x₁ b₂) '' Set.Ioo a₁ b₁) ∪
          ((fun x₁ ↦ vec2D x₁ a₂) '' Set.Ioo a₁ b₁) := by rfl

/-- One-dimensional arclength boundary measure on the four edges of `rect2D a₁ b₁ a₂ b₂`, defined
as the sum of pushforwards of 1D Lebesgue measure along the four edge parametrizations. -/
noncomputable def rect2DBoundaryMeasure (a₁ b₁ a₂ b₂ : ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Set.Ioo a₂ b₂)).map (vec2D b₁) +
    (volume.restrict (Set.Ioo a₂ b₂)).map (vec2D a₁) +
    (volume.restrict (Set.Ioo a₁ b₁)).map (fun x₁ ↦ vec2D x₁ b₂) +
    (volume.restrict (Set.Ioo a₁ b₁)).map (fun x₁ ↦ vec2D x₁ a₂)
theorem rect2DBoundaryMeasure_def (a₁ b₁ a₂ b₂ : ℝ) :
    rect2DBoundaryMeasure a₁ b₁ a₂ b₂ =
      (volume.restrict (Set.Ioo a₂ b₂)).map (vec2D b₁) +
        (volume.restrict (Set.Ioo a₂ b₂)).map (vec2D a₁) +
        (volume.restrict (Set.Ioo a₁ b₁)).map (fun x₁ ↦ vec2D x₁ b₂) +
        (volume.restrict (Set.Ioo a₁ b₁)).map (fun x₁ ↦ vec2D x₁ a₂) := by rfl

/-- Outward unit normal vector field on the four open boundary edges of `rect2D a₁ b₁ a₂ b₂`. -/
noncomputable def rect2DOutwardNormal (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if x 0 = b₁ then vec2D 1 0 else if x 0 = a₁ then vec2D (-1) 0
    else if x 1 = b₂ then vec2D 0 1 else if x 1 = a₂ then vec2D 0 (-1) else 0
theorem rect2DOutwardNormal_def (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rect2DOutwardNormal a₁ b₁ a₂ b₂ x = by
      classical
      exact if x 0 = b₁ then vec2D 1 0 else if x 0 = a₁ then vec2D (-1) 0
        else if x 1 = b₂ then vec2D 0 1 else if x 1 = a₂ then vec2D 0 (-1) else 0 := by rfl

/-- Evaluation of `rect2DOutwardNormal` on the right open edge `x₀ = b₁`. -/
theorem rect2DOutwardNormal_right {a₁ b₁ a₂ b₂ : ℝ} (x₂ : ℝ) :
    rect2DOutwardNormal a₁ b₁ a₂ b₂ (vec2D b₁ x₂) = vec2D 1 0 := by
  classical simp [rect2DOutwardNormal_def]
/-- Evaluation of `rect2DOutwardNormal` on the left open edge `x₀ = a₁` (`a₁ < b₁`). -/
theorem rect2DOutwardNormal_left {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (x₂ : ℝ) :
    rect2DOutwardNormal a₁ b₁ a₂ b₂ (vec2D a₁ x₂) = vec2D (-1) 0 := by
  classical simp [rect2DOutwardNormal_def, ha₁.ne]
/-- Evaluation of `rect2DOutwardNormal` on the top open edge `x₁ = b₂` (`x₁ ∈ (a₁, b₁)`). -/
theorem rect2DOutwardNormal_top {a₁ b₁ a₂ b₂ : ℝ} {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Ioo a₁ b₁) :
    rect2DOutwardNormal a₁ b₁ a₂ b₂ (vec2D x₁ b₂) = vec2D 0 1 := by
  classical simp [rect2DOutwardNormal_def, hx₁.2.ne, hx₁.1.ne']
/-- Evaluation of `rect2DOutwardNormal` on the bottom open edge `x₁ = a₂` (`a₂ < b₂`,
`x₁ ∈ (a₁, b₁)`). -/
theorem rect2DOutwardNormal_bottom {a₁ b₁ a₂ b₂ : ℝ} (ha₂ : a₂ < b₂) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Set.Ioo a₁ b₁) :
    rect2DOutwardNormal a₁ b₁ a₂ b₂ (vec2D x₁ a₂) = vec2D 0 (-1) := by
  classical simp [rect2DOutwardNormal_def, hx₁.2.ne, hx₁.1.ne', ha₂.ne]

/-- Canonical `GaussGreenBundle 2` on the open rectangle `rect2D a₁ b₁ a₂ b₂`. -/
noncomputable def rect2DGaussGreenBundle (a₁ b₁ a₂ b₂ : ℝ) : GaussGreenBundle 2 where
  interiorSet := rect2D a₁ b₁ a₂ b₂
  boundarySet := frontier (rect2D a₁ b₁ a₂ b₂)
  interiorMeasure := volume
  boundaryMeasure := rect2DBoundaryMeasure a₁ b₁ a₂ b₂
  outwardNormal := rect2DOutwardNormal a₁ b₁ a₂ b₂

private lemma isBounded_rect2D (a₁ b₁ a₂ b₂ : ℝ) : Bornology.IsBounded (rect2D a₁ b₁ a₂ b₂) :=
  (((isCompact_Icc.prod isCompact_Icc).image prodEquivEucl2D.continuous).isBounded).subset
    fun x hx ↦ ⟨(x 0, x 1), ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩,
      by rw [prodEquivEucl2D_apply]; ext i; fin_cases i <;> rfl⟩

private lemma measurable_rect2DOutwardNormal (a₁ b₁ a₂ b₂ : ℝ) :
    Measurable (rect2DOutwardNormal a₁ b₁ a₂ b₂) := by
  classical
  have hm (r : Fin 2) (c : ℝ) : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x r = c} :=
    (measurableSet_singleton c).preimage (EuclideanSpace.proj r).continuous.measurable
  exact Measurable.ite (hm 0 b₁) measurable_const <| Measurable.ite (hm 0 a₁) measurable_const <|
    Measurable.ite (hm 1 b₂) measurable_const <|
      Measurable.ite (hm 1 a₂) measurable_const measurable_const

private lemma norm_vec2D_unit (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : ‖vec2D a b‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [vec2D, sq_abs, hab]

private lemma mem_closure_rect2D_iff {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closure (rect2D a₁ b₁ a₂ b₂) ↔ x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂ := by
  have himg : rect2D a₁ b₁ a₂ b₂ =
      prodEquivEucl2D.toHomeomorph '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) := by
    ext y; refine ⟨fun hy ↦ ⟨(y 0, y 1), hy, ?_⟩,
      fun ⟨p, hp, h⟩ ↦ h ▸ by simpa [prodEquivEucl2D_apply] using hp⟩
    change prodEquivEucl2D (y 0, y 1) = y
    rw [prodEquivEucl2D_apply]; ext i; fin_cases i <;> rfl
  rw [himg, ← prodEquivEucl2D.toHomeomorph.image_closure, closure_prod_eq, closure_Ioo ha₁.ne,
    closure_Ioo ha₂.ne]
  refine ⟨fun ⟨p, hp, h⟩ ↦ h ▸ by
      rw [show prodEquivEucl2D.toHomeomorph p = prodEquivEucl2D p from rfl,
        prodEquivEucl2D_apply, vec2D_zero, vec2D_one]
      exact hp,
    fun hx ↦ ⟨(x 0, x 1), hx,
      by change prodEquivEucl2D (x 0, x 1) = x; rw [prodEquivEucl2D_apply]; ext i
         fin_cases i <;> rfl⟩⟩

private lemma rect2DOpenEdges_subset_frontier {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) :
    rect2DOpenEdges a₁ b₁ a₂ b₂ ⊆ frontier (rect2D a₁ b₁ a₂ b₂) := by
  intro x hx
  have hnot : x ∉ interior (rect2D a₁ b₁ a₂ b₂) := by
    rw [(isOpen_rect2D a₁ b₁ a₂ b₂).interior_eq, mem_rect2D_iff]
    rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;> simp
  refine ⟨(mem_closure_rect2D_iff ha₁ ha₂).mpr ?_, hnot⟩
  rcases hx with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
  · exact ⟨⟨ha₁.le, le_rfl⟩, Set.Ioo_subset_Icc_self ht⟩
  · exact ⟨⟨le_rfl, ha₁.le⟩, Set.Ioo_subset_Icc_self ht⟩
  · exact ⟨Set.Ioo_subset_Icc_self ht, ⟨ha₂.le, le_rfl⟩⟩
  · exact ⟨Set.Ioo_subset_Icc_self ht, ⟨le_rfl, ha₂.le⟩⟩

private lemma integrable_edge_pushforward {α β : ℝ}
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG_sm : StronglyMeasurable G)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ)
    {q : ℝ → ℝ} (hq : Continuous q) (heq : ∀ t ∈ Set.Ioo α β, G (γ t) = q t) :
    Integrable G ((volume.restrict (Set.Ioo α β)).map γ) := by
  rw [integrable_map_measure hG_sm.aestronglyMeasurable hγ.measurable.aemeasurable]
  exact ((hq.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioo_subset_Icc_self).congr_fun (fun t ht ↦ (heq t ht).symm) measurableSet_Ioo

private lemma rect2DBoundaryMeasure_edge_integral {a₁ b₁ a₂ b₂ : ℝ}
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hG_sm : StronglyMeasurable G)
    {qR qL qT qB : ℝ → ℝ} (hqR : Continuous qR) (hqL : Continuous qL)
    (hqT : Continuous qT) (hqB : Continuous qB)
    (hR : ∀ t ∈ Set.Ioo a₂ b₂, G (vec2D b₁ t) = qR t)
    (hL : ∀ t ∈ Set.Ioo a₂ b₂, G (vec2D a₁ t) = -qL t)
    (hT : ∀ t ∈ Set.Ioo a₁ b₁, G (vec2D t b₂) = qT t)
    (hB : ∀ t ∈ Set.Ioo a₁ b₁, G (vec2D t a₂) = -qB t) :
    Integrable G (rect2DBoundaryMeasure a₁ b₁ a₂ b₂) ∧
      ∫ x, G x ∂rect2DBoundaryMeasure a₁ b₁ a₂ b₂ =
        (∫ x₂ in Set.Ioo a₂ b₂, (qR x₂ - qL x₂)) + (∫ x₁ in Set.Ioo a₁ b₁, (qT x₁ - qB x₁)) := by
  have hiR := integrable_edge_pushforward hG_sm (continuous_vec2D_right b₁) hqR hR
  have hiL := integrable_edge_pushforward hG_sm (continuous_vec2D_right a₁) hqL.neg hL
  have hiT := integrable_edge_pushforward hG_sm (continuous_vec2D_left b₂) hqT hT
  have hiB := integrable_edge_pushforward hG_sm (continuous_vec2D_left a₂) hqB.neg hB
  have hioo {α β : ℝ} {q : ℝ → ℝ} (hq : Continuous q) : IntegrableOn q (Set.Ioo α β) :=
    (hq.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  refine ⟨((hiR.add_measure hiL).add_measure hiT).add_measure hiB, ?_⟩
  rw [rect2DBoundaryMeasure_def, integral_add_measure ((hiR.add_measure hiL).add_measure hiT) hiB,
    integral_add_measure (hiR.add_measure hiL) hiT, integral_add_measure hiR hiL,
    integral_map (continuous_vec2D_right b₁).measurable.aemeasurable hG_sm.aestronglyMeasurable,
    integral_map (continuous_vec2D_right a₁).measurable.aemeasurable hG_sm.aestronglyMeasurable,
    integral_map (continuous_vec2D_left b₂).measurable.aemeasurable hG_sm.aestronglyMeasurable,
    integral_map (continuous_vec2D_left a₂).measurable.aemeasurable hG_sm.aestronglyMeasurable,
    setIntegral_congr_fun measurableSet_Ioo hR, setIntegral_congr_fun measurableSet_Ioo hL,
    integral_neg, setIntegral_congr_fun measurableSet_Ioo hT,
    setIntegral_congr_fun measurableSet_Ioo hB, integral_neg,
    integral_sub (hioo hqR) (hioo hqL), integral_sub (hioo hqT) (hioo hqB)]
  abel

private lemma rect2DBoundaryMeasure_compl_eq_zero {a₁ b₁ a₂ b₂ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (hsub : rect2DOpenEdges a₁ b₁ a₂ b₂ ⊆ S) :
    rect2DBoundaryMeasure a₁ b₁ a₂ b₂ Sᶜ = 0 := by
  have hedge {α β : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ)
      (hγsub : γ '' Set.Ioo α β ⊆ S) :
      ((volume.restrict (Set.Ioo α β)).map γ) Sᶜ = 0 := by
    rw [Measure.map_apply hγ.measurable hS.compl]
    have h0 : (volume.restrict (Set.Ioo α β)) (Set.Ioo α β)ᶜ = 0 := by
      simp [Measure.restrict_apply measurableSet_Ioo.compl]
    exact measure_mono_null (show γ ⁻¹' Sᶜ ⊆ (Set.Ioo α β)ᶜ from
      fun t ht hmem ↦ ht (hγsub ⟨t, hmem, rfl⟩)) h0
  rw [rect2DBoundaryMeasure_def, add_apply, add_apply, add_apply,
    hedge (continuous_vec2D_right b₁) (fun _ hx ↦ hsub (Or.inl <| Or.inl <| Or.inl hx)),
    hedge (continuous_vec2D_right a₁) (fun _ hx ↦ hsub (Or.inl <| Or.inl <| Or.inr hx)),
    hedge (continuous_vec2D_left b₂) (fun _ hx ↦ hsub (Or.inl <| Or.inr hx)),
    hedge (continuous_vec2D_left a₂) (fun _ hx ↦ hsub (Or.inr hx))]
  simp

/-- Every non-degenerate rectangle `rect2D a₁ b₁ a₂ b₂` (`a₁ < b₁`, `a₂ < b₂`) satisfies
`PaperLib`'s `IsGaussGreenBoundaryDomain` predicate with respect to `rect2DGaussGreenBundle`. -/
theorem isGaussGreenBoundaryDomain_rect2D {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) :
    IsGaussGreenBoundaryDomain (rect2D a₁ b₁ a₂ b₂) (rect2DGaussGreenBundle a₁ b₁ a₂ b₂) := by
  have hfin : IsFiniteMeasure (rect2DBoundaryMeasure a₁ b₁ a₂ b₂) :=
    ⟨by rw [rect2DBoundaryMeasure_def]; simp [add_apply]⟩
  have hcompl : rect2DBoundaryMeasure a₁ b₁ a₂ b₂ (frontier (rect2D a₁ b₁ a₂ b₂))ᶜ = 0 :=
    rect2DBoundaryMeasure_compl_eq_zero isClosed_frontier.measurableSet
      (rect2DOpenEdges_subset_frontier ha₁ ha₂)
  have hnorm : ∀ x ∈ frontier (rect2D a₁ b₁ a₂ b₂), ‖rect2DOutwardNormal a₁ b₁ a₂ b₂ x‖ = 1 := by
    intro x ⟨hxcl, hxnot⟩
    rw [mem_closure_rect2D_iff ha₁ ha₂] at hxcl
    rw [(isOpen_rect2D a₁ b₁ a₂ b₂).interior_eq, mem_rect2D_iff] at hxnot
    have hbdry : x 0 = b₁ ∨ x 0 = a₁ ∨ x 1 = b₂ ∨ x 1 = a₂ := by
      by_contra h; push Not at h
      exact hxnot ⟨⟨lt_of_le_of_ne hxcl.1.1 h.2.1.symm, lt_of_le_of_ne hxcl.1.2 h.1⟩,
        ⟨lt_of_le_of_ne hxcl.2.1 h.2.2.2.symm, lt_of_le_of_ne hxcl.2.2 h.2.2.1⟩⟩
    classical rw [rect2DOutwardNormal_def]
    split_ifs
    · exact norm_vec2D_unit 1 0 (by norm_num)
    · exact norm_vec2D_unit (-1) 0 (by norm_num)
    · exact norm_vec2D_unit 0 1 (by norm_num)
    · exact norm_vec2D_unit 0 (-1) (by norm_num)
    · exfalso; tauto
  rw [isGaussGreenBoundaryDomain_iff]
  refine ⟨rfl, rfl, rfl, hfin, hcompl, measurable_rect2DOutwardNormal a₁ b₁ a₂ b₂, hnorm,
    fun F hF ↦ ?_⟩
  have hdiv_cont : Continuous (fderivDivergence F) := by
    have hsum : fderivDivergence F = fun x ↦
        fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 1 1) := by
      ext x; rw [fderivDivergence_apply, Fin.sum_univ_two]
    have hc (r : Fin 2) : Continuous
        fun x ↦ fderiv ℝ (fun y ↦ F y r) x (EuclideanSpace.single r 1) :=
      (((contDiff_coord2D hF r).fderiv_right
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply contDiff_const).continuous
    rw [hsum]; exact (hc 0).add (hc 1)
  let G : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (F x) (rect2DOutwardNormal a₁ b₁ a₂ b₂ x)
  have hG_sm : StronglyMeasurable G := (continuous_inner.measurable.comp
    (hF.continuous.measurable.prodMk
      (measurable_rect2DOutwardNormal a₁ b₁ a₂ b₂))).stronglyMeasurable
  obtain ⟨hG_int, hG_eq⟩ := rect2DBoundaryMeasure_edge_integral hG_sm
    ((EuclideanSpace.proj 0).continuous.comp (hF.continuous.comp (continuous_vec2D_right b₁)))
    ((EuclideanSpace.proj 0).continuous.comp (hF.continuous.comp (continuous_vec2D_right a₁)))
    ((EuclideanSpace.proj 1).continuous.comp (hF.continuous.comp (continuous_vec2D_left b₂)))
    ((EuclideanSpace.proj 1).continuous.comp (hF.continuous.comp (continuous_vec2D_left a₂)))
    (fun t _ ↦ by dsimp only [G]; rw [rect2DOutwardNormal_right, PiLp.inner_apply,
      Fin.sum_univ_two]; simp)
    (fun t _ ↦ by dsimp only [G]; rw [rect2DOutwardNormal_left ha₁, PiLp.inner_apply,
      Fin.sum_univ_two]; simp)
    (fun t ht ↦ by dsimp only [G]; rw [rect2DOutwardNormal_top ht, PiLp.inner_apply,
      Fin.sum_univ_two]; simp)
    (fun t ht ↦ by dsimp only [G]; rw [rect2DOutwardNormal_bottom ha₂ ht, PiLp.inner_apply,
      Fin.sum_univ_two]; simp)
  have hres : (rect2DBoundaryMeasure a₁ b₁ a₂ b₂).restrict (frontier (rect2D a₁ b₁ a₂ b₂)) =
      rect2DBoundaryMeasure a₁ b₁ a₂ b₂ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)
  dsimp only [rect2DGaussGreenBundle]
  refine ⟨integrableOn_rect2D_of_continuous hdiv_cont,
    by simpa [IntegrableOn, hres] using hG_int, ?_⟩
  rw [integral_rect2D_fderivDivergence ha₁.le ha₂.le hF, show
    (∫ x in frontier (rect2D a₁ b₁ a₂ b₂),
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (F x) (rect2DOutwardNormal a₁ b₁ a₂ b₂ x)
      ∂rect2DBoundaryMeasure a₁ b₁ a₂ b₂) = ∫ x, G x ∂rect2DBoundaryMeasure a₁ b₁ a₂ b₂ from by
        dsimp only [G]; rw [hres], hG_eq]
  simp

/-- Strong-to-weak variational identity on `rect2D a₁ b₁ a₂ b₂` (`a₁ ≤ b₁`, `a₂ ≤ b₂`): any smooth
solution satisfying `m x * du x - fderivDivergence (fun y ↦ c y • gradient u y) x + a x * u x = f x`
on the open rectangle satisfies the weak variational identity with explicit normal flux integrals
along the four edges. -/
theorem strong_to_weak_rect2D {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    {m c a f du u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm : Continuous m) (hdu : Continuous du) (hc : ContDiff ℝ 1 c)
    (hu : ContDiff ℝ 2 u) (ha : Continuous a) (hf : Continuous f) (hv : ContDiff ℝ 1 v)
    (hpde : ∀ x ∈ rect2D a₁ b₁ a₂ b₂,
      m x * du x - fderivDivergence (fun y ↦ c y • gradient u y) x + a x * u x = f x) :
    (∫ x in rect2D a₁ b₁ a₂ b₂, m x * du x * v x) +
      diffusionReactionForm (rect2D a₁ b₁ a₂ b₂) c a u v =
      (∫ x in rect2D a₁ b₁ a₂ b₂, f x * v x) +
        ((∫ x₂ in Set.Ioo a₂ b₂,
            (c (vec2D b₁ x₂) * gradient u (vec2D b₁ x₂) 0 * v (vec2D b₁ x₂) -
              c (vec2D a₁ x₂) * gradient u (vec2D a₁ x₂) 0 * v (vec2D a₁ x₂))) +
          (∫ x₁ in Set.Ioo a₁ b₁,
            (c (vec2D x₁ b₂) * gradient u (vec2D x₁ b₂) 1 * v (vec2D x₁ b₂) -
              c (vec2D x₁ a₂) * gradient u (vec2D x₁ a₂) 1 * v (vec2D x₁ a₂)))) := by
  rcases ha₁.eq_or_lt with rfl | ha₁_lt
  · simp [show rect2D a₁ a₁ a₂ b₂ = ∅ by ext x; simp, diffusionReactionForm_def]
  rcases ha₂.eq_or_lt with rfl | ha₂_lt
  · simp [show rect2D a₁ b₁ a₂ a₂ = ∅ by ext x; simp, diffusionReactionForm_def]
  have hD := isGaussGreenBoundaryDomain_rect2D ha₁_lt ha₂_lt
  rw [strong_to_weak_of_isGaussGreenBoundaryDomain (isOpen_rect2D a₁ b₁ a₂ b₂)
    (isBounded_rect2D a₁ b₁ a₂ b₂) hD hm hdu hc hu ha hf hv hpde]
  congr 1; rw [isGaussGreenBoundaryDomain_iff] at hD
  have hres : (rect2DBoundaryMeasure a₁ b₁ a₂ b₂).restrict (frontier (rect2D a₁ b₁ a₂ b₂)) =
      rect2DBoundaryMeasure a₁ b₁ a₂ b₂ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hD.2.2.2.2.1)
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ c x *
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (gradient u x) (rect2DOutwardNormal a₁ b₁ a₂ b₂ x) * v x
  have hgu_cont : Continuous (gradient u) := (contDiff_one_gradient hu).continuous
  have hG_sm : StronglyMeasurable G :=
    ((hc.continuous.measurable.mul (continuous_inner.measurable.comp
      (hgu_cont.measurable.prodMk (measurable_rect2DOutwardNormal a₁ b₁ a₂ b₂)))).mul
      hv.continuous.measurable).stronglyMeasurable
  have hqV (x₀ : ℝ) : Continuous
      fun t ↦ c (vec2D x₀ t) * gradient u (vec2D x₀ t) 0 * v (vec2D x₀ t) :=
    ((hc.continuous.comp (continuous_vec2D_right x₀)).mul ((EuclideanSpace.proj 0).continuous.comp
      (hgu_cont.comp (continuous_vec2D_right x₀)))).mul
      (hv.continuous.comp (continuous_vec2D_right x₀))
  have hqH (y₀ : ℝ) : Continuous
      fun t ↦ c (vec2D t y₀) * gradient u (vec2D t y₀) 1 * v (vec2D t y₀) :=
    ((hc.continuous.comp (continuous_vec2D_left y₀)).mul ((EuclideanSpace.proj 1).continuous.comp
      (hgu_cont.comp (continuous_vec2D_left y₀)))).mul
      (hv.continuous.comp (continuous_vec2D_left y₀))
  have hG_eq := (rect2DBoundaryMeasure_edge_integral hG_sm (hqV b₁) (hqV a₁) (hqH b₂) (hqH a₂)
    (fun t _ ↦ by dsimp only [G]; rw [rect2DOutwardNormal_right, PiLp.inner_apply,
      Fin.sum_univ_two]; simp)
    (fun t _ ↦ by dsimp only [G]; rw [rect2DOutwardNormal_left ha₁_lt, PiLp.inner_apply,
      Fin.sum_univ_two]; simp)
    (fun t ht ↦ by dsimp only [G]; rw [rect2DOutwardNormal_top ht, PiLp.inner_apply,
      Fin.sum_univ_two]; simp)
    (fun t ht ↦ by dsimp only [G]; rw [rect2DOutwardNormal_bottom ha₂_lt ht, PiLp.inner_apply,
      Fin.sum_univ_two]; simp)).2
  simpa [rect2DGaussGreenBundle, G, hres] using hG_eq

/-- Strong-implies-weak theorem in `weakParabolicEq` form on a non-degenerate rectangle
`rect2D a₁ b₁ a₂ b₂` (`a₁ < b₁`, `a₂ < b₂`) with mixed Dirichlet–Neumann boundary partition: if
`u` solves the strong PDE on `rect2D a₁ b₁ a₂ b₂`, satisfies the Neumann flux condition
`c (∇u · n) = g_N` on `Γ_N`, and the test function `v` vanishes on the remaining open boundary
edges, then `weakParabolicEq` holds with respect to `(rect2DBoundaryMeasure a₁ b₁ a₂ b₂).restrict
Γ_N`. -/
theorem weakParabolicEq_rect2D_of_strong {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    {Γ_N : Set (EuclideanSpace ℝ (Fin 2))} (hΓ_N : MeasurableSet Γ_N)
    {m c a f gN du u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hm : Continuous m) (hdu : Continuous du) (hc : ContDiff ℝ 1 c)
    (hu : ContDiff ℝ 2 u) (ha : Continuous a) (hf : Continuous f)
    (hgN : Continuous gN) (hv : ContDiff ℝ 1 v)
    (hpde : ∀ x ∈ rect2D a₁ b₁ a₂ b₂,
      m x * du x - fderivDivergence (fun y ↦ c y • gradient u y) x + a x * u x = f x)
    (hbc_N : ∀ x ∈ rect2DOpenEdges a₁ b₁ a₂ b₂, x ∈ Γ_N →
      c x * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _
        (gradient u x) (rect2DOutwardNormal a₁ b₁ a₂ b₂ x) = gN x)
    (hv_D : ∀ x ∈ rect2DOpenEdges a₁ b₁ a₂ b₂, x ∉ Γ_N → v x = 0) :
    weakParabolicEq (rect2D a₁ b₁ a₂ b₂)
      ((rect2DBoundaryMeasure a₁ b₁ a₂ b₂).restrict Γ_N) m c a f gN du u v := by
  have hm_edge {r s : Fin 2} (c₀ α β : ℝ) :
      MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x r = c₀ ∧ x s ∈ Set.Ioo α β} :=
    ((measurableSet_singleton c₀).preimage (EuclideanSpace.proj r).continuous.measurable).inter
      (measurableSet_Ioo.preimage (EuclideanSpace.proj s).continuous.measurable)
  have hed_meas : MeasurableSet (rect2DOpenEdges a₁ b₁ a₂ b₂) := by
    have hV (c₀ α β : ℝ) : vec2D c₀ '' Set.Ioo α β =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = c₀ ∧ x 1 ∈ Set.Ioo α β} := by
      ext x; exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨rfl, ht⟩,
        fun ⟨h0, h1⟩ ↦ ⟨x 1, h1, by ext i; fin_cases i <;> simp [h0]⟩⟩
    have hH (c₀ α β : ℝ) : (fun x₁ ↦ vec2D x₁ c₀) '' Set.Ioo α β =
        {x : EuclideanSpace ℝ (Fin 2) | x 1 = c₀ ∧ x 0 ∈ Set.Ioo α β} := by
      ext x; exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨rfl, ht⟩,
        fun ⟨h1, h0⟩ ↦ ⟨x 0, h0, by ext i; fin_cases i <;> simp [h1]⟩⟩
    rw [rect2DOpenEdges_def, hV, hV, hH, hH]
    exact (((hm_edge b₁ a₂ b₂).union (hm_edge a₁ a₂ b₂)).union (hm_edge b₂ a₁ b₁)).union
      (hm_edge a₂ a₁ b₁)
  have hed_compl : rect2DBoundaryMeasure a₁ b₁ a₂ b₂ (rect2DOpenEdges a₁ b₁ a₂ b₂)ᶜ = 0 :=
    rect2DBoundaryMeasure_compl_eq_zero hed_meas Set.Subset.rfl
  let Γ_D := rect2DOpenEdges a₁ b₁ a₂ b₂ \ Γ_N
  let Γ_N' := rect2DOpenEdges a₁ b₁ a₂ b₂ ∩ Γ_N
  have hnull : (rect2DGaussGreenBundle a₁ b₁ a₂ b₂).boundaryMeasure
      (frontier (rect2D a₁ b₁ a₂ b₂) \ (Γ_D ∪ Γ_N')) = 0 :=
    measure_mono_null (show frontier (rect2D a₁ b₁ a₂ b₂) \ (Γ_D ∪ Γ_N') ⊆
      (rect2DOpenEdges a₁ b₁ a₂ b₂)ᶜ from fun x ⟨_, hx⟩ hed ↦ hx (by
        by_cases hxN : x ∈ Γ_N
        · exact Or.inr ⟨hed, hxN⟩
        · exact Or.inl ⟨hed, hxN⟩)) hed_compl
  have hres : (rect2DBoundaryMeasure a₁ b₁ a₂ b₂).restrict Γ_N' =
      (rect2DBoundaryMeasure a₁ b₁ a₂ b₂).restrict Γ_N := by
    have h0 : ((rect2DBoundaryMeasure a₁ b₁ a₂ b₂).restrict Γ_N) (rect2DOpenEdges a₁ b₁ a₂ b₂)ᶜ =
        0 := by
      rw [Measure.restrict_apply hed_meas.compl]
      exact measure_mono_null Set.inter_subset_left hed_compl
    have h1 := Measure.restrict_eq_self_of_ae_mem (s := rect2DOpenEdges a₁ b₁ a₂ b₂)
      (mem_ae_iff.mpr h0)
    rw [← h1, Measure.restrict_restrict hed_meas]
  rw [← hres]
  exact weakParabolicEq_of_strong_of_isGaussGreenBoundaryDomain (isOpen_rect2D a₁ b₁ a₂ b₂)
    (isBounded_rect2D a₁ b₁ a₂ b₂) (isGaussGreenBoundaryDomain_rect2D ha₁ ha₂) (hed_meas.inter hΓ_N)
    (Set.disjoint_iff.mpr fun _ ⟨hD, hN⟩ ↦ hD.2 hN.2) hnull hm hdu hc hu ha hf hgN hv hpde
    (fun x _ hxN ↦ hbc_N x hxN.1 hxN.2) (fun x _ hxD ↦ hv_D x hxD.1 hxD.2)

end Rect2DGreen

/-! ### 4. Galerkin Expansion, Global FEM Matrices, and Semi-Discrete Equivalence -/

section GalerkinSemiDiscretization

/-- Finite-dimensional Galerkin basis expansion `u_h(x) = ∑_i u_i φ_i(x)` associated with basis
functions `φ : I → X → ℝ` and nodal coefficient vector `u : I → ℝ`. -/
noncomputable def galerkinFun {I X : Type*} [Fintype I] (φ : I → X → ℝ) (u : I → ℝ) (x : X) :
    ℝ :=
  ∑ i : I, u i * φ i x
/-- Unapplied definitional unfolding of `galerkinFun`. -/
theorem galerkinFun_def {I X : Type*} [Fintype I] (φ : I → X → ℝ) (u : I → ℝ) :
    galerkinFun φ u = fun x ↦ ∑ i : I, u i * φ i x := by rfl
@[simp, grind =] theorem galerkinFun_apply {I X : Type*} [Fintype I] (φ : I → X → ℝ)
    (u : I → ℝ) (x : X) : galerkinFun φ u x = ∑ i : I, u i * φ i x := by rfl
/-- The Galerkin expansion of the zero coefficient vector is the zero function. -/
theorem galerkinFun_zero {I X : Type*} [Fintype I] (φ : I → X → ℝ) :
    galerkinFun φ 0 = 0 := by ext x; simp
/-- Additivity of `galerkinFun` in the nodal coefficient vector `u`. -/
theorem galerkinFun_add {I X : Type*} [Fintype I] (φ : I → X → ℝ) (u v : I → ℝ) :
    galerkinFun φ (u + v) = galerkinFun φ u + galerkinFun φ v := by
  ext x; simp [add_mul, Finset.sum_add_distrib]
/-- Scalar homogeneity of `galerkinFun` in the nodal coefficient vector `u`. -/
theorem galerkinFun_smul {I X : Type*} [Fintype I] (φ : I → X → ℝ) (c : ℝ) (u : I → ℝ) :
    galerkinFun φ (c • u) = c • galerkinFun φ u := by ext x; simp [mul_assoc, Finset.mul_sum]
/-- Evaluating `galerkinFun` on a single coordinate pulse `Pi.single i c` recovers `c • φ i`. -/
theorem galerkinFun_single {I X : Type*} [Fintype I] [DecidableEq I] (φ : I → X → ℝ)
    (i : I) (c : ℝ) : galerkinFun φ (Pi.single i c) = c • φ i := by ext x; simp [Pi.single_apply]
/-- Every Galerkin expansion `galerkinFun φ u` belongs to the linear span of the basis family
`φ`. -/
theorem galerkinFun_mem_span {I X : Type*} [Fintype I] (φ : I → X → ℝ) (u : I → ℝ) :
    galerkinFun φ u ∈ Submodule.span ℝ (Set.range φ) := by
  rw [show galerkinFun φ u = ∑ i : I, u i • φ i from by ext x; simp [Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Time differentiation of a time-dependent Galerkin expansion
`s ↦ ∑_i u_i(s) φ_i(x)` at time `t` yields `galerkinFun φ uDot x`. -/
theorem hasDerivAt_galerkinFun {I X : Type*} [Fintype I] (φ : I → X → ℝ)
    {u : I → ℝ → ℝ} {uDot : I → ℝ} {t : ℝ}
    (hu : ∀ i : I, HasDerivAt (u i) (uDot i) t) (x : X) :
    HasDerivAt (fun s ↦ galerkinFun φ (fun i ↦ u i s) x) (galerkinFun φ uDot x) t := by
  simp only [galerkinFun_apply]; exact HasDerivAt.fun_sum fun i _ ↦ (hu i).mul_const (φ i x)

/-- Spatial Euclidean gradient of a Galerkin expansion `galerkinFun φ u` at `x` when every basis
function `φ i` is differentiable at `x`. -/
theorem gradient_galerkinFun {I : Type*} [Fintype I] {d : ℕ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} (u : I → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i : I, DifferentiableAt ℝ (φ i) x) :
    gradient (galerkinFun φ u) x = ∑ i : I, u i • gradient (φ i) x := by
  rw [galerkinFun_def, gradient_eucl_finset_sum Finset.univ fun i _ ↦ (hφ i).const_mul (u i)]
  exact Finset.sum_congr rfl fun i _ ↦ gradient_eucl_smul (u i) (φ i) x

/-- Global finite element mass matrix `M_{ij} = ∫_Ω m(x) φ_j(x) φ_i(x) dx`. -/
noncomputable def globalMassMatrix {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, m x * φ j x * φ i x
theorem globalMassMatrix_def {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    globalMassMatrix Ω m φ = Matrix.of fun i j ↦ ∫ x in Ω, m x * φ j x * φ i x := by rfl
@[simp, grind =] theorem globalMassMatrix_apply {I : Type*} {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    globalMassMatrix Ω m φ i j = ∫ x in Ω, m x * φ j x * φ i x := by rfl

/-- Global finite element conductivity matrix
`C_{ij} = ∫_Ω c(x) (∇φ_j(x) · ∇φ_i(x)) dx`. -/
noncomputable def globalConductivityMatrix {I : Type*} {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦
    ∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x)
theorem globalConductivityMatrix_def {I : Type*} {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    globalConductivityMatrix Ω c φ = Matrix.of fun i j ↦ ∫ x in Ω,
      c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x) := by rfl
@[simp, grind =] theorem globalConductivityMatrix_apply {I : Type*} {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    globalConductivityMatrix Ω c φ i j = ∫ x in Ω,
      c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x) := by rfl

/-- Global finite element reaction matrix `A_{ij} = ∫_Ω a(x) φ_j(x) φ_i(x) dx`. -/
noncomputable def globalReactionMatrix {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, a x * φ j x * φ i x
theorem globalReactionMatrix_def {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    globalReactionMatrix Ω a φ = Matrix.of fun i j ↦ ∫ x in Ω, a x * φ j x * φ i x := by rfl
@[simp, grind =] theorem globalReactionMatrix_apply {I : Type*} {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    globalReactionMatrix Ω a φ i j = ∫ x in Ω, a x * φ j x * φ i x := by rfl

/-- Global finite element diffusion–reaction stiffness matrix `K_{ij} = a(φ_j, φ_i)`. -/
noncomputable def globalStiffnessMatrix {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ diffusionReactionForm Ω c a (φ j) (φ i)
theorem globalStiffnessMatrix_def {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    globalStiffnessMatrix Ω c a φ =
      Matrix.of fun i j ↦ diffusionReactionForm Ω c a (φ j) (φ i) := by rfl
@[simp, grind =] theorem globalStiffnessMatrix_apply {I : Type*} {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c a : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    globalStiffnessMatrix Ω c a φ i j = diffusionReactionForm Ω c a (φ j) (φ i) := by rfl

/-- Global finite element right-hand side load vector
`f_i = ∫_Ω f(x) φ_i(x) dx + ∫ g_N(x) φ_i(x) dσ(x)`. -/
noncomputable def globalLoadVec {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (f gN : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) : I → ℝ :=
  fun i ↦ (∫ x in Ω, f x * φ i x) + (∫ x, gN x * φ i x ∂σ)
theorem globalLoadVec_def {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (f gN : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    globalLoadVec Ω σ f gN φ = fun i ↦ (∫ x in Ω, f x * φ i x) + (∫ x, gN x * φ i x ∂σ) := by rfl
@[simp, grind =] theorem globalLoadVec_apply {I : Type*} {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (f gN : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    globalLoadVec Ω σ f gN φ i = (∫ x in Ω, f x * φ i x) + (∫ x, gN x * φ i x ∂σ) := by rfl

/-- Structural identity `A = M(a)` showing that the reaction matrix has the exact mass-matrix
integral form with weight `a`. -/
theorem globalReactionMatrix_eq_globalMassMatrix {I : Type*} {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    globalReactionMatrix Ω a φ = globalMassMatrix Ω a φ := by
  ext i j; simp [globalReactionMatrix_apply, globalMassMatrix_apply]

/-- Decomposition `K = C + A` of the global stiffness matrix into conductivity and reaction
matrices. -/
theorem globalStiffnessMatrix_eq_add {I : Type*} {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c a : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    globalStiffnessMatrix Ω c a φ =
      globalConductivityMatrix Ω c φ + globalReactionMatrix Ω a φ := by
  ext i j; simp [diffusionReactionForm_def]

/-- Symmetry `Mᵀ = M` of `globalMassMatrix`. -/
theorem globalMassMatrix_isSymm {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    (globalMassMatrix Ω m φ).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [globalMassMatrix_apply]; congr 1; ext x; ring
/-- Symmetry `Cᵀ = C` of `globalConductivityMatrix`. -/
theorem globalConductivityMatrix_isSymm {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    (globalConductivityMatrix Ω c φ).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by
    simp only [globalConductivityMatrix_apply]; congr 1; ext x; rw [real_inner_comm]
/-- Symmetry `Aᵀ = A` of `globalReactionMatrix`. -/
theorem globalReactionMatrix_isSymm {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    (globalReactionMatrix Ω a φ).IsSymm := by
  rw [globalReactionMatrix_eq_globalMassMatrix]; exact globalMassMatrix_isSymm Ω a φ
/-- Symmetry `Kᵀ = K` of `globalStiffnessMatrix`. -/
theorem globalStiffnessMatrix_isSymm {I : Type*} {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c a : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    (globalStiffnessMatrix Ω c a φ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [globalStiffnessMatrix_apply]; exact diffusionReactionForm_comm Ω c a (φ i) (φ j)

/-- Positive semidefiniteness of `globalMassMatrix` when `m ≥ 0` on `Ω` and pairwise weighted basis
products are integrable on `Ω`. -/
theorem globalMassMatrix_posSemidef {I : Type*} {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ∀ x ∈ Ω, 0 ≤ m x)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm_int : ∀ i j : I, IntegrableOn (fun x ↦ m x * φ j x * φ i x) Ω) :
    (globalMassMatrix Ω m φ).PosSemidef := by
  refine ⟨(Matrix.conjTranspose_eq_transpose_of_trivial _).trans (globalMassMatrix_isSymm Ω m φ),
    fun w ↦ ?_⟩
  have hsum_eq : (w.sum fun i wi ↦ w.sum fun j wj ↦ star wi * globalMassMatrix Ω m φ i j * wj) =
      ∫ x in Ω, m x * (∑ i ∈ w.support, w i * φ i x) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, globalMassMatrix_apply]
    have hp : (∑ i ∈ w.support, ∑ j ∈ w.support, w i * (∫ x in Ω, m x * φ j x * φ i x) * w j) =
        ∑ i ∈ w.support, ∫ x in Ω, ∑ j ∈ w.support, w i * w j * (m x * φ j x * φ i x) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_congr rfl fun j _ ↦ by
            rw [show w i * (∫ x in Ω, m x * φ j x * φ i x) * w j =
              (w i * w j) * ∫ x in Ω, m x * φ j x * φ i x from by ring, ← integral_const_mul],
          ← integral_finsetSum w.support fun j _ ↦ (hm_int i j).const_mul (w i * w j)]
    rw [hp, ← integral_finsetSum w.support fun i _ ↦
      integrable_finsetSum w.support fun j _ ↦ (hm_int i j).const_mul (w i * w j)]
    congr 1; ext x; simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]; exact setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hm x hx) (sq_nonneg _)

/-- Positive semidefiniteness of `globalConductivityMatrix` when `c ≥ 0` on `Ω` and pairwise
weighted gradient inner products are integrable on `Ω`. -/
theorem globalConductivityMatrix_posSemidef {I : Type*} {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ∀ x ∈ Ω, 0 ≤ c x)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_int : ∀ i j : I, IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (gradient (φ j) x) (gradient (φ i) x)) Ω) :
    (globalConductivityMatrix Ω c φ).PosSemidef := by
  refine ⟨(Matrix.conjTranspose_eq_transpose_of_trivial _).trans
    (globalConductivityMatrix_isSymm Ω c φ), fun w ↦ ?_⟩
  have hsum_eq : (w.sum fun i wi ↦ w.sum fun j wj ↦
      star wi * globalConductivityMatrix Ω c φ i j * wj) =
      ∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (∑ j ∈ w.support, w j • gradient (φ j) x) (∑ i ∈ w.support, w i • gradient (φ i) x) := by
    simp only [Finsupp.sum, star_trivial, globalConductivityMatrix_apply]
    have hp : (∑ i ∈ w.support, ∑ j ∈ w.support, w i * (∫ x in Ω, c x *
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x)) * w j) =
        ∑ i ∈ w.support, ∫ x in Ω, ∑ j ∈ w.support, w i * w j * (c x *
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_congr rfl fun j _ ↦ by
            rw [show w i * (∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
                (gradient (φ j) x) (gradient (φ i) x)) * w j =
              (w i * w j) * ∫ x in Ω, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
                (gradient (φ j) x) (gradient (φ i) x) from by ring, ← integral_const_mul],
          ← integral_finsetSum w.support fun j _ ↦ (hc_int i j).const_mul (w i * w j)]
    rw [hp, ← integral_finsetSum w.support fun i _ ↦
      integrable_finsetSum w.support fun j _ ↦ (hc_int i j).const_mul (w i * w j)]
    congr 1; ext x; rw [sum_inner, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [hsum_eq]; exact setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hc x hx) real_inner_self_nonneg

/-- Positive semidefiniteness of `globalStiffnessMatrix` when `c ≥ 0` and `a ≥ 0` on `Ω` and the
conductivity and reaction basis integrands are integrable on `Ω`. -/
theorem globalStiffnessMatrix_posSemidef {I : Type*} {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {c a : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ∀ x ∈ Ω, 0 ≤ c x) (ha : ∀ x ∈ Ω, 0 ≤ a x)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_int : ∀ i j : I, IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (gradient (φ j) x) (gradient (φ i) x)) Ω)
    (ha_int : ∀ i j : I, IntegrableOn (fun x ↦ a x * φ j x * φ i x) Ω) :
    (globalStiffnessMatrix Ω c a φ).PosSemidef := by
  rw [globalStiffnessMatrix_eq_add, globalReactionMatrix_eq_globalMassMatrix]
  exact (globalConductivityMatrix_posSemidef hΩ hc hc_int).add
    (globalMassMatrix_posSemidef hΩ ha ha_int)

/-- Testing `weakParabolicEq` against every `v_h` in the linear span `V_h = span_ℝ(range φ)` is
equivalent to testing against each basis function `φ i` under almost-everywhere differentiability on
`Ω`. -/
theorem forall_mem_span_weakParabolicEq_iff {I : Type*} {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    {m c a f gN du u : EuclideanSpace ℝ (Fin d) → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_diff : ∀ i : I, ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (φ i) x)
    (hm_int : ∀ i : I, IntegrableOn (fun x ↦ m x * du x * φ i x) Ω)
    (hc_int : ∀ i : I, IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient u x) (gradient (φ i) x)) Ω)
    (ha_int : ∀ i : I, IntegrableOn (fun x ↦ a x * u x * φ i x) Ω)
    (hf_int : ∀ i : I, IntegrableOn (fun x ↦ f x * φ i x) Ω)
    (hg_int : ∀ i : I, Integrable (fun x ↦ gN x * φ i x) σ) :
    (∀ v_h ∈ Submodule.span ℝ (Set.range φ), weakParabolicEq Ω σ m c a f gN du u v_h) ↔
      ∀ i : I, weakParabolicEq Ω σ m c a f gN du u (φ i) := by
  refine ⟨fun h i ↦ h (φ i) (Submodule.subset_span ⟨i, rfl⟩), fun hbasis v_h hv_h ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv_h
  rw [show (w.sum fun i r ↦ r • φ i) = fun x ↦ ∑ i ∈ w.support, w i * φ i x from by
    ext x; simp [Finsupp.sum, Finset.sum_apply]]
  exact weakParabolicEq_finset_sum w.support
    (fun i _ ↦ (hφ_diff i).mono fun x hx ↦ hx.const_mul (w i))
    (fun i _ ↦ IntegrableOn.congr_fun ((hm_int i).const_mul (w i)) (fun _ _ ↦ by ring) hΩ)
    (fun i _ ↦ IntegrableOn.congr_fun ((hc_int i).const_mul (w i))
      (fun _ _ ↦ by rw [gradient_eucl_smul, real_inner_smul_right]; ring) hΩ)
    (fun i _ ↦ IntegrableOn.congr_fun ((ha_int i).const_mul (w i)) (fun _ _ ↦ by ring) hΩ)
    (fun i _ ↦ IntegrableOn.congr_fun ((hf_int i).const_mul (w i)) (fun _ _ ↦ by ring) hΩ)
    (fun i _ ↦ by
      rw [show (fun x ↦ gN x * (w i * φ i x)) = fun x ↦ w i * (gN x * φ i x) from
        funext fun _ ↦ by ring]
      exact (hg_int i).const_mul (w i))
    (fun i _ ↦ weakParabolicEq_smul (w i) (hbasis i))

/-- Equivalence between basis-tested weak Galerkin equations for `galerkinFun φ uDot` and
`galerkinFun φ u` and the componentwise index-sum system under almost-everywhere differentiability
on `Ω`. -/
theorem weakParabolicEq_galerkinFun_iff_indices {I : Type*} [Fintype I] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    {m c a : EuclideanSpace ℝ (Fin d) → ℝ} (f gN : EuclideanSpace ℝ (Fin d) → ℝ)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_diff : ∀ j : I, ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (φ j) x)
    (hm_int : ∀ i j : I, IntegrableOn (fun x ↦ m x * φ j x * φ i x) Ω)
    (hc_int : ∀ i j : I, IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (gradient (φ j) x) (gradient (φ i) x)) Ω)
    (ha_int : ∀ i j : I, IntegrableOn (fun x ↦ a x * φ j x * φ i x) Ω)
    (uDot u : I → ℝ) :
    (∀ i : I, weakParabolicEq Ω σ m c a f gN (galerkinFun φ uDot) (galerkinFun φ u) (φ i)) ↔
      ∀ i : I,
        (∑ j : I, uDot j * ∫ x in Ω, m x * φ j x * φ i x) +
          (∑ j : I, u j * diffusionReactionForm Ω c a (φ j) (φ i)) =
          (∫ x in Ω, f x * φ i x) + (∫ x, gN x * φ i x ∂σ) := by
  refine forall_congr' fun i ↦ ?_
  have hm_eq : ∫ x in Ω, m x * galerkinFun φ uDot x * φ i x =
      ∑ j : I, uDot j * ∫ x in Ω, m x * φ j x * φ i x := by
    rw [show (fun x ↦ m x * galerkinFun φ uDot x * φ i x) =
        fun x ↦ ∑ j : I, uDot j * (m x * φ j x * φ i x) from funext fun x ↦ by
          simp only [galerkinFun_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring,
      integral_finsetSum Finset.univ fun j _ ↦ (hm_int i j).const_mul (uDot j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (uDot j) _
  have ha_eq : diffusionReactionForm Ω c a (galerkinFun φ u) (φ i) =
      ∑ j : I, u j * diffusionReactionForm Ω c a (φ j) (φ i) := by
    rw [galerkinFun_def, diffusionReactionForm_sum_left Finset.univ
      (fun j _ ↦ (hφ_diff j).mono fun x hx ↦ hx.const_mul (u j))
      (fun j _ ↦ IntegrableOn.congr_fun ((hc_int i j).const_mul (u j))
        (fun _ _ ↦ by rw [gradient_eucl_smul, real_inner_smul_left]; ring) hΩ)
      (fun j _ ↦ IntegrableOn.congr_fun ((ha_int i j).const_mul (u j)) (fun _ _ ↦ by ring) hΩ)]
    exact Finset.sum_congr rfl fun j _ ↦ diffusionReactionForm_smul_left Ω c a (u j) (φ j) (φ i)
  rw [weakParabolicEq_iff, hm_eq, ha_eq]

/-- Algebraic equivalence between the componentwise index-sum Galerkin equations and the matrix
semi-discrete ODE `M *ᵥ uDot + K *ᵥ u = f`. -/
theorem indices_format_iff_mulVec_eq {I : Type*} [Fintype I] {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (m c a f gN : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (uDot u : I → ℝ) :
    (∀ i : I,
      (∑ j : I, uDot j * ∫ x in Ω, m x * φ j x * φ i x) +
        (∑ j : I, u j * diffusionReactionForm Ω c a (φ j) (φ i)) =
        (∫ x in Ω, f x * φ i x) + (∫ x, gN x * φ i x ∂σ)) ↔
      globalMassMatrix Ω m φ *ᵥ uDot + globalStiffnessMatrix Ω c a φ *ᵥ u =
        globalLoadVec Ω σ f gN φ := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, globalMassMatrix_apply,
    globalStiffnessMatrix_apply, globalLoadVec_apply, mul_comm]

/-- End-to-end equivalence at time `t` between the full Galerkin variational formulation over
`V_h = span_ℝ(range φ)` and the semi-discrete matrix ODE `M *ᵥ uDot + K *ᵥ (u · t) = f` whenever
`∀ j, HasDerivAt (u j) (uDot j) t`, assuming almost-everywhere differentiability of the basis
functions on `Ω`. -/
theorem galerkin_variational_iff_mulVec_eq {I : Type*} [Fintype I] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    {m c a f gN : EuclideanSpace ℝ (Fin d) → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : I → ℝ → ℝ} {uDot : I → ℝ} {t : ℝ}
    (hu : ∀ j : I, HasDerivAt (u j) (uDot j) t)
    (hφ_diff : ∀ j : I, ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (φ j) x)
    (hm_int : ∀ i j : I, IntegrableOn (fun x ↦ m x * φ j x * φ i x) Ω)
    (hc_int : ∀ i j : I, IntegrableOn
      (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (gradient (φ j) x) (gradient (φ i) x)) Ω)
    (ha_int : ∀ i j : I, IntegrableOn (fun x ↦ a x * φ j x * φ i x) Ω)
    (hf_int : ∀ i : I, IntegrableOn (fun x ↦ f x * φ i x) Ω)
    (hg_int : ∀ i : I, Integrable (fun x ↦ gN x * φ i x) σ) :
    (∀ v_h ∈ Submodule.span ℝ (Set.range φ),
      weakParabolicEq Ω σ m c a f gN
        (fun x ↦ deriv (fun s ↦ galerkinFun φ (fun j ↦ u j s) x) t)
        (galerkinFun φ (fun j ↦ u j t)) v_h) ↔
      globalMassMatrix Ω m φ *ᵥ uDot + globalStiffnessMatrix Ω c a φ *ᵥ (fun j ↦ u j t) =
        globalLoadVec Ω σ f gN φ := by
  rw [show (fun x ↦ deriv (fun s ↦ galerkinFun φ (fun j ↦ u j s) x) t) = galerkinFun φ uDot from
    funext fun x ↦ (hasDerivAt_galerkinFun φ hu x).deriv]
  have hm_span (i : I) : IntegrableOn (fun x ↦ m x * galerkinFun φ uDot x * φ i x) Ω :=
    IntegrableOn.congr_fun
      (integrable_finsetSum Finset.univ fun j _ ↦ (hm_int i j).const_mul (uDot j)) (fun x _ ↦ by
        simp only [galerkinFun_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring) hΩ
  have hc_span (i : I) : IntegrableOn (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (galerkinFun φ (fun j ↦ u j t)) x) (gradient (φ i) x)) Ω :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hc_int i j).const_mul (u j t)).congr
      ((ae_all_iff.mpr hφ_diff).mono fun x hx ↦ by
        dsimp only; rw [gradient_galerkinFun (fun j ↦ u j t) hx, sum_inner, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left]; ring)
  have ha_span (i : I) : IntegrableOn (fun x ↦ a x * galerkinFun φ (fun j ↦ u j t) x * φ i x) Ω :=
    IntegrableOn.congr_fun
      (integrable_finsetSum Finset.univ fun j _ ↦ (ha_int i j).const_mul (u j t)) (fun x _ ↦ by
        simp only [galerkinFun_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring) hΩ
  rw [forall_mem_span_weakParabolicEq_iff hΩ hφ_diff hm_span hc_span ha_span hf_int hg_int,
    weakParabolicEq_galerkinFun_iff_indices hΩ σ f gN hφ_diff hm_int hc_int ha_int,
    indices_format_iff_mulVec_eq]

/-- Benchmark evaluation on the unit square `rect2D 0 1 0 1`: the identity vector field has
divergence `2` and total outward boundary flux `2`. -/
theorem integral_rect2D_fderivDivergence_id_unitSquare :
    (∫ x in rect2D 0 1 0 1, fderivDivergence id x) = 2 := by
  rw [integral_rect2D_fderivDivergence (by norm_num) (by norm_num) contDiff_id]; simp; norm_num

/-- Benchmark instantiation on `rect2D 0 1 0 1` with planar linear coordinate basis
`![fun x ↦ x 0, fun x ↦ x 1]`: both the global mass matrix and the global stiffness matrix with unit
coefficients are positive semidefinite. -/
theorem posSemidef_globalStiffnessMatrix_rect2D_linearBasis :
    (globalMassMatrix (rect2D 0 1 0 1) (fun _ ↦ 1) ![fun x ↦ x 0, fun x ↦ x 1]).PosSemidef ∧
      (globalStiffnessMatrix (rect2D 0 1 0 1) (fun _ ↦ 1) (fun _ ↦ 1)
        ![fun x ↦ x 0, fun x ↦ x 1]).PosSemidef := by
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun x ↦ x 0, fun x ↦ x 1]
  have hφ_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (φ i) := by
    intro i; fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    · exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hm_int (i j : Fin 2) : IntegrableOn (fun x ↦ (1 : ℝ) * φ j x * φ i x) (rect2D 0 1 0 1) :=
    integrableOn_rect2D_of_continuous <|
      (continuous_const.mul (hφ_c1 j).continuous).mul (hφ_c1 i).continuous
  have hc_int (i j : Fin 2) : IntegrableOn (fun x ↦ (1 : ℝ) * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _
      (gradient (φ j) x) (gradient (φ i) x)) (rect2D 0 1 0 1) :=
    integrableOn_rect2D_of_continuous <| continuous_const.mul
      ((continuous_gradient (hφ_c1 j)).inner (continuous_gradient (hφ_c1 i)))
  exact ⟨globalMassMatrix_posSemidef (measurableSet_rect2D 0 1 0 1) (fun _ _ ↦ zero_le_one) hm_int,
    globalStiffnessMatrix_posSemidef (measurableSet_rect2D 0 1 0 1) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ zero_le_one) hc_int hm_int⟩

end GalerkinSemiDiscretization

attribute [nolint defsWithUnderscore]
  vec2D rect2D rect2DOpenEdges rect2DOutwardNormal rect2DBoundaryMeasure rect2DGaussGreenBundle
  diffusionReactionForm weakParabolicEq galerkinFun globalMassMatrix globalConductivityMatrix
  globalReactionMatrix globalStiffnessMatrix globalLoadVec

end Papers.arxiv_2204_03893
