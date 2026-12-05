module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esra Erkan, Kazuhiko Takano, Mehmet
   Gülbahar, "Locally Product-like Statistical Manifolds and Their Hypersurfaces",
   arXiv:2212.02862v1, https://arxiv.org/abs/2212.02862v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_02862.Defs

import PaperLib.Geometry.Riemannian.PullbackConnection
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Ambient Curvature Identities, Product Space Forms, and `Takano:lemma:3`

Ambient curvature results from Sections 3 and 5 of Erkan--Takano--Gülbahar:

- The product-space-form curvature tensor `R_o` (`main.tex:613–621`), its characterization of
  `SatisfiesProductSpaceForm`, the algebraic symmetry `productSpaceFormTensor_firstBianchi`,
  commutation `productSpaceFormTensor_F_comm`, the differential second Bianchi identity
  `productSpaceFormTensor_secondBianchi` under `IsLocallyProductLike`, and duality with `(∇*, F*)`
  (`satisfiesProductSpaceForm_dual`, `satisfiesProductSpaceForm_dual_iff`).
- `Takano:lemma:3` (`main.tex:214–224`): pointwise flatness at any point where `F_x ≠ ±I`
  (`lemma_3_eq_zero_of_nontrivial_at`), propagation of global non-triviality `F ≠ ±I` to pointwise
  non-triviality on connected manifolds (`isPointwiseNontrivial_of_isNontrivial`), sharp flatness
  theorems (`lemma_3_flat_of_isPointwiseNontrivial`, `lemma_3_flat_of_connected`), and the explicit
  disconnected counterexample on `{p ∈ S² | p₀ ≠ 0}` (`not_lemma_3_literal_disconnected`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Product-Space-Form Curvature Tensor `(o)` (`main.tex:613–621`) -/

section ProductSpaceForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The product-space-form `(1, 3)`-curvature tensor `R_o` (`main.tex:613–615`) on an almost
product-like Riemannian manifold `(M, g, F, F*)`:
`R_o(u, v) w = c • (g(v, w) u - g(u, w) v + g(v, F w) F u - g(u, F w) F v +`
`(g(F u, v) - g(u, F v)) F w)`. -/
def productSpaceFormTensor
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (c : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ
    (fun u v ↦
      { toFun := fun w ↦
          c • (g.inner x v w • u - g.inner x u w • v +
            g.inner x v (S.F x w) • S.F x u - g.inner x u (S.F x w) • S.F x v +
            (g.inner x (S.F x u) v - g.inner x u (S.F x v)) • S.F x w)
        map_add' := fun w₁ w₂ ↦ by
          simp only [map_add, smul_add, add_smul]
          module
        map_smul' := fun r w ↦ by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply]
          module })
    (fun u₁ u₂ v ↦ LinearMap.ext fun w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_apply, LinearMap.add_apply]
      module)
    (fun r u v ↦ LinearMap.ext fun w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_apply, smul_eq_mul,
        LinearMap.smul_apply]
      module)
    (fun u v₁ v₂ ↦ LinearMap.ext fun w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_apply, LinearMap.add_apply]
      module)
    (fun r u v ↦ LinearMap.ext fun w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_apply, smul_eq_mul,
        LinearMap.smul_apply]
      module)

/-- Definitional unfolding lemma for `productSpaceFormTensor`. -/
theorem productSpaceFormTensor_def
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (c : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    productSpaceFormTensor S c x u v w =
      c • (g.inner x v w • u - g.inner x u w • v +
        g.inner x v (S.F x w) • S.F x u - g.inner x u (S.F x w) • S.F x v +
        (g.inner x (S.F x u) v - g.inner x u (S.F x v)) • S.F x w) := by
  rw [productSpaceFormTensor]
  rfl

/-- Pointwise evaluation of `productSpaceFormTensor`. -/
@[simp]
theorem productSpaceFormTensor_apply
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (c : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    productSpaceFormTensor S c x u v w =
      c • (g.inner x v w • u - g.inner x u w • v +
        g.inner x v (S.F x w) • S.F x u - g.inner x u (S.F x w) • S.F x v +
        (g.inner x (S.F x u) v - g.inner x u (S.F x v)) • S.F x w) :=
  productSpaceFormTensor_def S c x u v w

/-- At `c = 0`, the product-space-form curvature tensor vanishes identically. -/
@[simp]
theorem productSpaceFormTensor_zero
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (x : M) :
    productSpaceFormTensor S 0 x = 0 := by
  ext u v w
  simp

/-- Antisymmetry `R_o(u, v) = -R_o(v, u)` in the first two arguments. -/
theorem productSpaceFormTensor_antisymm
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (c : ℝ) (x : M)
    (u v : TangentSpace I x) :
    productSpaceFormTensor S c x u v = -productSpaceFormTensor S c x v u := by
  ext w
  simp only [productSpaceFormTensor_apply, LinearMap.neg_apply,
    g.symm x (S.F x v) u, g.symm x v (S.F x u)]
  module

/-- Alternating property `R_o(u, u) = 0`. -/
@[simp]
theorem productSpaceFormTensor_self
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (c : ℝ) (x : M)
    (u : TangentSpace I x) :
    productSpaceFormTensor S c x u u = 0 := by
  ext w
  simp only [productSpaceFormTensor_apply, LinearMap.zero_apply, g.symm x (S.F x u) u]
  module

/-- Characterization of `SatisfiesProductSpaceForm` as pointwise equality of curvature tensors
`cov.curvatureTensor x = productSpaceFormTensor S c x`. -/
theorem satisfiesProductSpaceForm_iff_eq_tensor [FiniteDimensional ℝ E] [T2Space M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    SatisfiesProductSpaceForm S cov c ↔
      ∀ x : M, cov.curvatureTensor x = productSpaceFormTensor S c x := by
  rw [satisfiesProductSpaceForm_iff]
  refine ⟨fun h x ↦ ?_, fun h x u v w ↦ ?_⟩
  · ext u v w
    exact h x u v w
  · have hx := congr($(h x) u v w)
    simpa only [productSpaceFormTensor_apply] using hx

/-- Algebraic first Bianchi identity for `R_o` (`main.tex:617`):
`R_o(u, v) w + R_o(v, w) u + R_o(w, u) v = 0`. -/
theorem productSpaceFormTensor_firstBianchi
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (c : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    productSpaceFormTensor S c x u v w +
      productSpaceFormTensor S c x v w u +
      productSpaceFormTensor S c x w u v = 0 := by
  simp only [productSpaceFormTensor_apply]
  rw [g.symm x v w, g.symm x w u, g.symm x u v,
    g.symm x (S.F x u) v, g.symm x (S.F x v) w, g.symm x (S.F x w) u]
  module

/-- Commutation `F R_o(u, v) w = R_o(u, v) (F w)` (`main.tex:618`). -/
theorem productSpaceFormTensor_F_comm
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (c : ℝ) (x : M)
    (u v w : TangentSpace I x) :
    S.F x (productSpaceFormTensor S c x u v w) =
      productSpaceFormTensor S c x u v (S.F x w) := by
  simp only [productSpaceFormTensor_apply, map_smul, map_add, map_sub, S.F_sq]
  module

/-- Dual pairing identity for `R_o` (`main.tex:620–621`):
`g(R_o(u, v) z, w) + g(z, R_o^*(u, v) w) = 0`. -/
theorem inner_productSpaceFormTensor_eq_neg_dual
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (c : ℝ) (x : M)
    (u v z w : TangentSpace I x) :
    g.inner x (productSpaceFormTensor S c x u v z) w =
      -g.inner x z (productSpaceFormTensor S.dual c x u v w) := by
  simp only [productSpaceFormTensor_apply, AlmostProductLikeStructure.dual_F,
    map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply, smul_eq_mul]
  rw [g.symm x u w, g.symm x v w,
    S.inner_F_eq x u w, S.inner_F_eq x v w,
    S.inner_eq_FStar x v z, g.symm x (S.FStar x v) z,
    S.inner_eq_FStar x u z, g.symm x (S.FStar x u) z,
    S.inner_F_eq x z w, g.symm x v z, g.symm x u z,
    S.inner_F_eq x u v, S.inner_eq_FStar x u v]
  ring

/-- Helper expressing `(∇_X R_o)(Y, Z) W` in terms of `g.toNondegenerateMetric.cubicForm cov`
when `IsLocallyProductLike S cov`. -/
private theorem cov_productSpaceFormTensor_sub [FiniteDimensional ℝ E]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hlp : IsLocallyProductLike S cov) (c : ℝ)
    {X Y Z W : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) (x : M) :
    cov (fun y ↦ productSpaceFormTensor S c y (Y y) (Z y) (W y)) x (X x) -
        productSpaceFormTensor S c x (cov Y x (X x)) (Z x) (W x) -
        productSpaceFormTensor S c x (Y x) (cov Z x (X x)) (W x) -
        productSpaceFormTensor S c x (Y x) (Z x) (cov W x (X x)) =
      c • (g.toNondegenerateMetric.cubicForm cov x (X x) (Z x) (W x) • Y x -
        g.toNondegenerateMetric.cubicForm cov x (X x) (Y x) (W x) • Z x +
        g.toNondegenerateMetric.cubicForm cov x (X x) (Z x) (S.F x (W x)) • S.F x (Y x) -
        g.toNondegenerateMetric.cubicForm cov x (X x) (Y x) (S.F x (W x)) • S.F x (Z x) +
        (g.toNondegenerateMetric.cubicForm cov x (X x) (S.F x (Y x)) (Z x) -
          g.toNondegenerateMetric.cubicForm cov x (X x) (Y x) (S.F x (Z x))) •
          S.F x (W x)) := by
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiable (by simp) x
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiable (by simp) x
  have hWd : MDiffAt (T% W) x := hW.mdifferentiable (by simp) x
  have hFYd : MDiffAt (T% fun y ↦ S.F y (Y y)) x := S.mdifferentiableAt_F_apply hYd
  have hFZd : MDiffAt (T% fun y ↦ S.F y (Z y)) x := S.mdifferentiableAt_F_apply hZd
  have hFWd : MDiffAt (T% fun y ↦ S.F y (W y)) x := S.mdifferentiableAt_F_apply hWd
  have hpair {A B : Π y : M, TangentSpace I y}
      (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      MDiffAt (fun y ↦ g.inner y (A y) (B y)) x := by
    simpa only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
      g.toNondegenerateMetric.mdifferentiableAt_apply hA hB
  have hterm {f : M → ℝ} {U : Π y : M, TangentSpace I y}
      (hf : MDiffAt f x) (hU : MDiffAt (T% U) x) :
      cov (f • U) x (X x) = f x • cov U x (X x) + mvfderiv I f x (X x) • U x := by
    rw [cov.covariantDerivative_smul_section_apply hf hU (X x)]
  have hderiv {A B : Π y : M, TangentSpace I y}
      (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      mvfderiv I (fun y ↦ g.inner y (A y) (B y)) x (X x) =
        g.toNondegenerateMetric.cubicForm cov x (X x) (A x) (B x) +
          g.inner x (cov A x (X x)) (B x) + g.inner x (A x) (cov B x (X x)) := by
    have hd := cov.derivBilinearTensor_apply (b := g.toNondegenerateMetric)
      (fun _ _ ↦ g.toNondegenerateMetric.mdifferentiableAt_apply) hA hB (X x)
    simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      ← g.toNondegenerateMetric.cubicForm_apply] at hd
    linarith
  have hpar := (isLocallyProductLike_iff S cov).mp hlp |>.2
  have hpY : cov (fun y ↦ S.F y (Y y)) x (X x) = S.F x (cov Y x (X x)) := hpar Y x (X x) hYd
  have hpZ : cov (fun y ↦ S.F y (Z y)) x (X x) = S.F x (cov Z x (X x)) := hpar Z x (X x) hZd
  have hpW : cov (fun y ↦ S.F y (W y)) x (X x) = S.F x (cov W x (X x)) := hpar W x (X x) hWd
  let s₁ : Π y : M, TangentSpace I y := fun y ↦ g.inner y (Z y) (W y) • Y y
  let s₂ : Π y : M, TangentSpace I y := fun y ↦ g.inner y (Y y) (W y) • Z y
  let s₃ : Π y : M, TangentSpace I y := fun y ↦ g.inner y (Z y) (S.F y (W y)) • S.F y (Y y)
  let s₄ : Π y : M, TangentSpace I y := fun y ↦ g.inner y (Y y) (S.F y (W y)) • S.F y (Z y)
  let s₅ : Π y : M, TangentSpace I y :=
    fun y ↦ (g.inner y (S.F y (Y y)) (Z y) - g.inner y (Y y) (S.F y (Z y))) • S.F y (W y)
  have hs₁ : MDiffAt (T% s₁) x := (hpair hZd hWd).smul_section hYd
  have hs₂ : MDiffAt (T% s₂) x := (hpair hYd hWd).smul_section hZd
  have hs₃ : MDiffAt (T% s₃) x := (hpair hZd hFWd).smul_section hFYd
  have hs₄ : MDiffAt (T% s₄) x := (hpair hYd hFWd).smul_section hFZd
  have hs₅ : MDiffAt (T% s₅) x := ((hpair hFYd hZd).sub (hpair hYd hFZd)).smul_section hFWd
  have hs12 : MDiffAt (T% (s₁ - s₂)) x := mdifferentiableAt_sub_section hs₁ hs₂
  have hs123 : MDiffAt (T% (s₁ - s₂ + s₃)) x := mdifferentiableAt_add_section hs12 hs₃
  have hs1234 : MDiffAt (T% (s₁ - s₂ + s₃ - s₄)) x := mdifferentiableAt_sub_section hs123 hs₄
  have hsum : MDiffAt (T% (s₁ - s₂ + s₃ - s₄ + s₅)) x := mdifferentiableAt_add_section hs1234 hs₅
  have hfun : (fun y ↦ productSpaceFormTensor S c y (Y y) (Z y) (W y)) =
      (fun _ : M ↦ c) • (s₁ - s₂ + s₃ - s₄ + s₅) := by
    funext y
    simp only [productSpaceFormTensor_apply, Pi.smul_apply', Pi.add_apply, Pi.sub_apply,
      s₁, s₂, s₃, s₄, s₅]
  have hcov_body : cov (s₁ - s₂ + s₃ - s₄ + s₅) x (X x) =
      cov s₁ x (X x) - cov s₂ x (X x) + cov s₃ x (X x) - cov s₄ x (X x) + cov s₅ x (X x) := by
    rw [cov.isCovariantDerivativeOnUniv.add hs1234 hs₅, add_apply,
      cov.isCovariantDerivativeOnUniv.sub hs123 hs₄, sub_apply,
      cov.isCovariantDerivativeOnUniv.add hs12 hs₃, add_apply,
      cov.isCovariantDerivativeOnUniv.sub hs₁ hs₂, sub_apply]
  rw [hfun, hterm mdifferentiableAt_const hsum, mvfderiv_const, zero_apply, zero_smul, add_zero,
    hcov_body]
  have ht₁ : cov s₁ x (X x) =
      g.inner x (Z x) (W x) • cov Y x (X x) +
        mvfderiv I (fun y ↦ g.inner y (Z y) (W y)) x (X x) • Y x :=
    hterm (hpair hZd hWd) hYd
  have ht₂ : cov s₂ x (X x) =
      g.inner x (Y x) (W x) • cov Z x (X x) +
        mvfderiv I (fun y ↦ g.inner y (Y y) (W y)) x (X x) • Z x :=
    hterm (hpair hYd hWd) hZd
  have ht₃ : cov s₃ x (X x) =
      g.inner x (Z x) (S.F x (W x)) • cov (fun y ↦ S.F y (Y y)) x (X x) +
        mvfderiv I (fun y ↦ g.inner y (Z y) (S.F y (W y))) x (X x) • S.F x (Y x) :=
    hterm (hpair hZd hFWd) hFYd
  have ht₄ : cov s₄ x (X x) =
      g.inner x (Y x) (S.F x (W x)) • cov (fun y ↦ S.F y (Z y)) x (X x) +
        mvfderiv I (fun y ↦ g.inner y (Y y) (S.F y (W y))) x (X x) • S.F x (Z x) :=
    hterm (hpair hYd hFWd) hFZd
  have ht₅ : cov s₅ x (X x) =
      (g.inner x (S.F x (Y x)) (Z x) - g.inner x (Y x) (S.F x (Z x))) •
          cov (fun y ↦ S.F y (W y)) x (X x) +
        mvfderiv I (fun y ↦ g.inner y (S.F y (Y y)) (Z y) - g.inner y (Y y) (S.F y (Z y)))
          x (X x) • S.F x (W x) :=
    hterm ((hpair hFYd hZd).sub (hpair hYd hFZd)) hFWd
  rw [ht₁, ht₂, ht₃, ht₄, ht₅,
    mvfderiv_fun_sub (hpair hFYd hZd) (hpair hYd hFZd), sub_apply,
    hderiv hZd hWd, hderiv hYd hWd, hderiv hZd hFWd, hderiv hYd hFWd,
    hderiv hFYd hZd, hderiv hYd hFZd, hpY, hpZ, hpW]
  simp only [productSpaceFormTensor_apply]
  module

/-- Differential second Bianchi identity for `R_o` on a locally product-like statistical manifold
(`main.tex:617`): the cyclic sum of `(∇_X R_o)(Y, Z) W` vanishes for all smooth vector fields
`X, Y, Z, W`. -/
theorem productSpaceFormTensor_secondBianchi [FiniteDimensional ℝ E]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hlp : IsLocallyProductLike S cov) (c : ℝ)
    {X Y Z W : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) (x : M) :
    (cov (fun y ↦ productSpaceFormTensor S c y (Y y) (Z y) (W y)) x (X x) -
      productSpaceFormTensor S c x (cov Y x (X x)) (Z x) (W x) -
      productSpaceFormTensor S c x (Y x) (cov Z x (X x)) (W x) -
      productSpaceFormTensor S c x (Y x) (Z x) (cov W x (X x))) +
    (cov (fun y ↦ productSpaceFormTensor S c y (Z y) (X y) (W y)) x (Y x) -
      productSpaceFormTensor S c x (cov Z x (Y x)) (X x) (W x) -
      productSpaceFormTensor S c x (Z x) (cov X x (Y x)) (W x) -
      productSpaceFormTensor S c x (Z x) (X x) (cov W x (Y x))) +
    (cov (fun y ↦ productSpaceFormTensor S c y (X y) (Y y) (W y)) x (Z x) -
      productSpaceFormTensor S c x (cov X x (Z x)) (Y x) (W x) -
      productSpaceFormTensor S c x (X x) (cov Y x (Z x)) (W x) -
      productSpaceFormTensor S c x (X x) (Y x) (cov W x (Z x))) = 0 := by
  rw [cov_productSpaceFormTensor_sub S hlp c hY hZ hW x,
    cov_productSpaceFormTensor_sub S hlp c hZ hX hW x,
    cov_productSpaceFormTensor_sub S hlp c hX hY hW x]
  have hcod := ((isLocallyProductLike_def S cov).mp hlp).1.isCodazziPair
  let C := g.toNondegenerateMetric.cubicForm cov x
  have hc12 (u v w : TangentSpace I x) : C u v w = C v u w :=
    hcod.cubicForm_swap_first_second x u v w
  have hc_cyc (u v w : TangentSpace I x) : C u v w = C w u v := by
    rw [hcod.cubicForm_swap_first_third x u v w,
      g.toNondegenerateMetric.cubicForm_swap_second_third cov x w v u]
  change c • (C (X x) (Z x) (W x) • Y x - C (X x) (Y x) (W x) • Z x +
      C (X x) (Z x) (S.F x (W x)) • S.F x (Y x) -
      C (X x) (Y x) (S.F x (W x)) • S.F x (Z x) +
      (C (X x) (S.F x (Y x)) (Z x) - C (X x) (Y x) (S.F x (Z x))) • S.F x (W x)) +
    c • (C (Y x) (X x) (W x) • Z x - C (Y x) (Z x) (W x) • X x +
      C (Y x) (X x) (S.F x (W x)) • S.F x (Z x) -
      C (Y x) (Z x) (S.F x (W x)) • S.F x (X x) +
      (C (Y x) (S.F x (Z x)) (X x) - C (Y x) (Z x) (S.F x (X x))) • S.F x (W x)) +
    c • (C (Z x) (Y x) (W x) • X x - C (Z x) (X x) (W x) • Y x +
      C (Z x) (Y x) (S.F x (W x)) • S.F x (X x) -
      C (Z x) (X x) (S.F x (W x)) • S.F x (Y x) +
      (C (Z x) (S.F x (X x)) (Y x) - C (Z x) (X x) (S.F x (Y x))) • S.F x (W x)) = 0
  rw [hc12 (X x) (Z x) (W x), hc12 (Y x) (X x) (W x), hc12 (Z x) (Y x) (W x),
    hc12 (X x) (Z x) (S.F x (W x)), hc12 (Y x) (X x) (S.F x (W x)),
    hc12 (Z x) (Y x) (S.F x (W x)),
    hc_cyc (X x) (S.F x (Y x)) (Z x), hc_cyc (Y x) (S.F x (Z x)) (X x),
    hc_cyc (Z x) (S.F x (X x)) (Y x)]
  module

/-- Duality forward direction for `(o)` (`main.tex:620–621`): if `(M, g, ∇, F)` satisfies
`SatisfiesProductSpaceForm S cov c`, then `(M, g, ∇*, F*)` satisfies
`SatisfiesProductSpaceForm S.dual (g.toNondegenerateMetric.conjugateConnection cov) c`. -/
theorem satisfiesProductSpaceForm_dual [FiniteDimensional ℝ E] [T2Space M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ)
    (h : SatisfiesProductSpaceForm S cov c) :
    SatisfiesProductSpaceForm S.dual (g.toNondegenerateMetric.conjugateConnection cov) c := by
  rw [satisfiesProductSpaceForm_iff_eq_tensor] at h ⊢
  intro x
  ext u v w
  rw [← sub_eq_zero]
  refine (g.toNondegenerateMetric.nondegenerate x).2 _ fun z ↦ ?_
  change (g.toNondegenerateMetric x) z
    ((g.toNondegenerateMetric.conjugateConnection cov).curvatureTensor x u v w -
      productSpaceFormTensor S.dual c x u v w) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub, ← neg_eq_zero]
  have h1 := inner_curvatureTensor_eq_neg_dual g cov x u v z w
  have h2 := inner_productSpaceFormTensor_eq_neg_dual S c x u v z w
  have hx := congr($(h x) u v z)
  rw [hx] at h1
  linarith

/-- Duality equivalence for `(o)` (`main.tex:620–621`):
`SatisfiesProductSpaceForm S.dual (g.toNondegenerateMetric.conjugateConnection cov) c ↔`
`SatisfiesProductSpaceForm S cov c`. -/
theorem satisfiesProductSpaceForm_dual_iff [FiniteDimensional ℝ E] [T2Space M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    SatisfiesProductSpaceForm S.dual (g.toNondegenerateMetric.conjugateConnection cov) c ↔
      SatisfiesProductSpaceForm S cov c := by
  refine ⟨fun h ↦ ?_, satisfiesProductSpaceForm_dual S cov c⟩
  have h' := satisfiesProductSpaceForm_dual S.dual
    (g.toNondegenerateMetric.conjugateConnection cov) c h
  simpa only [S.dual_dual, g.toNondegenerateMetric.conjugateConnection_conjugateConnection] using h'

end ProductSpaceForm

/-! ### 2. `Takano:lemma:3`, Connectedness Propagation, and Disconnected Counterexample -/

section Lemma3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Parallelism of `F` with respect to `cov` implies `F` commutes with the curvature tensor:
`F(R(u, v) w) = R(u, v) (F w)` (`main.tex:218`). -/
theorem IsLocallyProductLike.F_curvatureTensor [FiniteDimensional ℝ E] [T2Space M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {S : AlmostProductLikeStructure I M g}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hlp : IsLocallyProductLike S cov) (x : M) (u v w : TangentSpace I x) :
    S.F x (cov.curvatureTensor x u v w) = cov.curvatureTensor x u v (S.F x w) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hFZ : CMDiff ∞ (T% fun y ↦ S.F y (Z y)) := S.contMDiff_F_apply hZ
  have hpar := (isLocallyProductLike_iff S cov).mp hlp |>.2
  have hYZ : (fun y ↦ cov (fun z ↦ S.F z (Z z)) y (Y y)) =
      fun y ↦ S.F y (cov Z y (Y y)) :=
    funext fun y ↦ hpar Z y (Y y) (hZ.mdifferentiable (by simp) y)
  have hXZ : (fun y ↦ cov (fun z ↦ S.F z (Z z)) y (X y)) =
      fun y ↦ S.F y (cov Z y (X y)) :=
    funext fun y ↦ hpar Z y (X y) (hZ.mdifferentiable (by simp) y)
  have hcovYZ : MDiffAt (T% fun y ↦ cov Z y (Y y)) x :=
    (cov.contMDiff_apply hY hZ).mdifferentiable (by simp) x
  have hcovXZ : MDiffAt (T% fun y ↦ cov Z y (X y)) x :=
    (cov.contMDiff_apply hX hZ).mdifferentiable (by simp) x
  rw [cov.curvatureTensor_apply x hX hY hZ, cov.curvatureTensor_apply x hX hY hFZ,
    curvatureOperator_apply, curvatureOperator_apply, hYZ, hXZ,
    hpar (fun y ↦ cov Z y (Y y)) x (X x) hcovYZ,
    hpar (fun y ↦ cov Z y (X y)) x (Y x) hcovXZ,
    hpar Z x (mlieBracket I X Y x) (hZ.mdifferentiable (by simp) x)]
  simp only [map_sub]

/-- Pointwise repair of `Takano:lemma:3` (`main.tex:214–224`): if `(M, g, ∇, F)` is locally
product-like, has constant curvature `c`, and `F_x ≠ ±I` at some point `x : M`, then `c = 0`. -/
theorem lemma_3_eq_zero_of_nontrivial_at [FiniteDimensional ℝ E] [T2Space M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {c : ℝ}
    (hlp : IsLocallyProductLike S cov) (hc : IsConstantCurvature g cov c)
    (hne : ∃ x : M, S.F x ≠ ContinuousLinearMap.id ℝ (TangentSpace I x) ∧
      S.F x ≠ -ContinuousLinearMap.id ℝ (TangentSpace I x)) :
    c = 0 := by
  obtain ⟨x, hpos, hneg⟩ := hne
  have hu : ∃ u : TangentSpace I x, S.F x u ≠ -u := by
    by_contra! h
    apply hneg
    ext v
    exact h v
  have hw : ∃ w : TangentSpace I x, S.F x w ≠ w := by
    by_contra! h
    apply hpos
    ext v
    exact h v
  obtain ⟨u, hu⟩ := hu
  obtain ⟨w, hw⟩ := hw
  let vPlus : TangentSpace I x := u + S.F x u
  let vMinus : TangentSpace I x := w - S.F x w
  have hvPlus_ne : vPlus ≠ 0 := fun h0 ↦ hu (eq_neg_of_add_eq_zero_right h0)
  have hvMinus_ne : vMinus ≠ 0 := fun h0 ↦ hw (sub_eq_zero.mp h0).symm
  have hFvPlus : S.F x vPlus = vPlus := by
    simp only [vPlus, map_add, S.F_sq]
    exact add_comm _ _
  have hFvMinus : S.F x vMinus = -vMinus := by
    simp only [vMinus, map_sub, S.F_sq]
    module
  have hcomm := hlp.F_curvatureTensor x vPlus vMinus vPlus
  rw [isConstantCurvature_iff] at hc
  rw [hc x vPlus vMinus vPlus, hFvPlus, hc x vPlus vMinus vPlus, map_smul, map_sub, map_smul,
    map_smul, hFvPlus, hFvMinus] at hcomm
  have hdiff : (2 * c * g.inner x vPlus vPlus) • vMinus = 0 := by
    have h0 := sub_eq_zero.mpr hcomm
    calc (2 * c * g.inner x vPlus vPlus) • vMinus
      _ = c • (g.inner x vMinus vPlus • vPlus - g.inner x vPlus vPlus • (-vMinus)) -
            c • (g.inner x vMinus vPlus • vPlus - g.inner x vPlus vPlus • vMinus) := by module
      _ = 0 := h0
  rcases smul_eq_zero.mp hdiff with hcoeff | hzero
  · have hgpos : g.inner x vPlus vPlus ≠ 0 := (g.pos x vPlus hvPlus_ne).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hgpos)).resolve_left two_ne_zero
  · exact absurd hzero hvMinus_ne

/-- Smoothness of the identity `(1, 1)`-tensor field on `TM`. -/
private theorem contMDiff_id_endomorphism :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a x hx₁ hx₂ ↦ ?_
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Trivialization.continuousLinearMapAt_symmL _ hx₁]

/-- An open-and-closed vanishing locus for any smooth idempotent `(1, 1)`-tensor field `A`. -/
private theorem isClopen_endomorphism_eq_zero
    (A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (A x)))
    (hsq : ∀ (x : M) (v : TangentSpace I x), A x (A x v) = A x v) :
    IsClopen {x : M | A x = 0} := by
  have hzero_iff (x₀ x : M)
      (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet) :
      A x = 0 ↔ ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) E
        (TangentSpace I : M → Type _) x₀ x x₀ x (A x) = 0 := by
    let e := trivializationAt E (TangentSpace I : M → Type _) x₀
    constructor
    · intro h
      ext v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        h, zero_apply, map_zero]
    · intro h
      ext w
      have hw := congr($(h) (e.continuousLinearMapAt ℝ x w))
      dsimp only [e] at hw
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        Trivialization.symmL_continuousLinearMapAt _ hx, zero_apply] at hw
      exact (e.continuousLinearEquivAt ℝ x hx).injective <| by
        dsimp only [e]
        simpa only [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hx, zero_apply,
          map_zero] using hw
  have hopen : IsOpen {x : M | A x = 0} := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    let e := trivializationAt E (TangentSpace I : M → Type _) x₀
    have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
    let T : M → E →L[ℝ] E := fun x ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) E
        (TangentSpace I : M → Type _) x₀ x x₀ x (A x)
    have hTcont : ContinuousAt T x₀ := ((contMDiffAt_hom_bundle _).mp (hA x₀)).2.continuousAt
    have hT0 : T x₀ = 0 := (hzero_iff x₀ x₀ hmem).mp hx₀
    have hnorm : ContinuousAt (fun x ↦ ‖T x‖) x₀ := hTcont.norm
    have hlt : ∀ᶠ x in 𝓝 x₀, ‖T x‖ < 1 := by
      have h0 : ‖T x₀‖ < 1 := by simp [hT0]
      exact hnorm.eventually (gt_mem_nhds h0)
    filter_upwards [e.open_baseSet.mem_nhds hmem, hlt] with x hx hnx
    have hTsq : (T x).comp (T x) = T x := by
      rw [← ContinuousLinearMap.inCoordinates_comp (A x) (A x) hx]
      congr 1
      ext v
      exact hsq x v
    have hle : ‖T x‖ ≤ ‖T x‖ * ‖T x‖ := by
      calc ‖T x‖ = ‖(T x).comp (T x)‖ := congrArg norm hTsq.symm
        _ ≤ ‖T x‖ * ‖T x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    have hn0 : ‖T x‖ = 0 := by nlinarith [norm_nonneg (T x)]
    exact (hzero_iff x₀ x hx).mpr (norm_eq_zero.mp hn0)
  have hclosed : IsClosed {x : M | A x = 0} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x₀ hx₀
    let e := trivializationAt E (TangentSpace I : M → Type _) x₀
    have hmem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
    let T : M → E →L[ℝ] E := fun x ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) E
        (TangentSpace I : M → Type _) x₀ x x₀ x (A x)
    have hTcont : ContinuousAt T x₀ := ((contMDiffAt_hom_bundle _).mp (hA x₀)).2.continuousAt
    have hTne : T x₀ ≠ 0 := mt (hzero_iff x₀ x₀ hmem).mpr hx₀
    filter_upwards [e.open_baseSet.mem_nhds hmem, hTcont.eventually_ne hTne] with x hx hTx
    exact mt (hzero_iff x₀ x hx).mp hTx
  exact ⟨hclosed, hopen⟩

/-- On a connected manifold, global non-triviality `F ≠ ±I` (`S.IsNontrivial`) propagates to
pointwise non-triviality `F_x ≠ ±I` at every point (`S.IsPointwiseNontrivial`). -/
theorem AlmostProductLikeStructure.isPointwiseNontrivial_of_isNontrivial [ConnectedSpace M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g) (hn : S.IsNontrivial) :
    S.IsPointwiseNontrivial := by
  let _ : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  have hId : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) :=
    contMDiff_id_endomorphism
  have hP_eq (x : M) : S.projPos x =
      (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (TangentSpace I x) + S.F x) := by
    ext v
    have h1 := congr($(S.projPos_add_projNeg x) v)
    have h2 := congr($(S.projPos_sub_projNeg x) v)
    simp only [add_apply, sub_apply, ContinuousLinearMap.id_apply] at h1 h2
    simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply]
    calc S.projPos x v
      _ = (1 / 2 : ℝ) • ((S.projPos x v + S.projNeg x v) +
            (S.projPos x v - S.projNeg x v)) := by module
      _ = (1 / 2 : ℝ) • (v + S.F x v) := by rw [h1, h2]
  have hQ_eq (x : M) : S.projNeg x =
      (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (TangentSpace I x) - S.F x) := by
    ext v
    have h1 := congr($(S.projPos_add_projNeg x) v)
    have h2 := congr($(S.projPos_sub_projNeg x) v)
    simp only [add_apply, sub_apply, ContinuousLinearMap.id_apply] at h1 h2
    simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply]
    calc S.projNeg x v
      _ = (1 / 2 : ℝ) • ((S.projPos x v + S.projNeg x v) -
            (S.projPos x v - S.projNeg x v)) := by module
      _ = (1 / 2 : ℝ) • (v - S.F x v) := by rw [h1, h2]
  have hP_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.projPos x)) :=
    ((contMDiff_const (c := (1 / 2 : ℝ))).smul_section
      (hId.add_section S.contMDiff_F)).congr fun x ↦ by
      congr 1
      simp only [Pi.smul_apply', Pi.add_apply]
      exact hP_eq x
  have hQ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.projNeg x)) :=
    ((contMDiff_const (c := (1 / 2 : ℝ))).smul_section
      (hId.sub_section S.contMDiff_F)).congr fun x ↦ by
      congr 1
      simp only [Pi.smul_apply', Pi.sub_apply]
      exact hQ_eq x
  have hclQ : IsClopen {x : M | S.projNeg x = 0} :=
    isClopen_endomorphism_eq_zero S.projNeg hQ_smooth S.projNeg_sq
  have hclP : IsClopen {x : M | S.projPos x = 0} :=
    isClopen_endomorphism_eq_zero S.projPos hP_smooth S.projPos_sq
  rw [AlmostProductLikeStructure.isNontrivial_iff] at hn
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hn
  have hQ_empty : {x : M | S.projNeg x = 0} = ∅ := by
    refine (isClopen_iff.mp hclQ).resolve_right fun hu ↦ hx₁ ?_
    have hq : S.projNeg x₁ = 0 := by
      change x₁ ∈ {x : M | S.projNeg x = 0}
      rw [hu]
      trivial
    have hp : S.projPos x₁ = ContinuousLinearMap.id ℝ (TangentSpace I x₁) := by
      simpa only [hq, add_zero] using S.projPos_add_projNeg x₁
    exact (S.F_eq_id_iff x₁).mpr ⟨hp, hq⟩
  have hP_empty : {x : M | S.projPos x = 0} = ∅ := by
    refine (isClopen_iff.mp hclP).resolve_right fun hu ↦ hx₂ ?_
    have hp : S.projPos x₂ = 0 := by
      change x₂ ∈ {x : M | S.projPos x = 0}
      rw [hu]
      trivial
    have hq : S.projNeg x₂ = ContinuousLinearMap.id ℝ (TangentSpace I x₂) := by
      simpa only [hp, zero_add] using S.projPos_add_projNeg x₂
    exact (S.F_eq_neg_id_iff x₂).mpr ⟨hp, hq⟩
  rw [AlmostProductLikeStructure.isPointwiseNontrivial_iff]
  intro x
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hmem : x ∈ {y : M | S.projNeg y = 0} := ((S.F_eq_id_iff x).mp h1).2
    rw [hQ_empty] at hmem
    exact hmem
  · have hmem : x ∈ {y : M | S.projPos y = 0} := ((S.F_eq_neg_id_iff x).mp h2).1
    rw [hP_empty] at hmem
    exact hmem

/-- Sharp repair of `Takano:lemma:3` under pointwise non-triviality (`F_x ≠ ±I` everywhere): on
any nonempty locally product-like statistical manifold of constant curvature `c`, `c = 0` and the
curvature tensor vanishes identically. -/
theorem lemma_3_flat_of_isPointwiseNontrivial [FiniteDimensional ℝ E] [T2Space M] [Nonempty M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {c : ℝ}
    (hlp : IsLocallyProductLike S cov) (hc : IsConstantCurvature g cov c)
    (hpw : S.IsPointwiseNontrivial) :
    c = 0 ∧ ∀ x : M, cov.curvatureTensor x = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  rw [AlmostProductLikeStructure.isPointwiseNontrivial_iff] at hpw
  have hc0 : c = 0 := lemma_3_eq_zero_of_nontrivial_at S hlp hc ⟨x₀, hpw x₀⟩
  refine ⟨hc0, fun x ↦ ?_⟩
  ext u v w
  rw [isConstantCurvature_iff] at hc
  rw [hc x u v w, hc0, zero_smul]
  rfl

/-- Sharp repair of `Takano:lemma:3` under connectedness: on any connected locally product-like
statistical manifold with `F ≠ ±I` (`S.IsNontrivial`) and constant curvature `c`, `c = 0` and the
curvature tensor vanishes identically. -/
theorem lemma_3_flat_of_connected [FiniteDimensional ℝ E] [T2Space M] [ConnectedSpace M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (S : AlmostProductLikeStructure I M g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {c : ℝ}
    (hlp : IsLocallyProductLike S cov) (hc : IsConstantCurvature g cov c)
    (hn : S.IsNontrivial) :
    c = 0 ∧ ∀ x : M, cov.curvatureTensor x = 0 :=
  lemma_3_flat_of_isPointwiseNontrivial S hlp hc (S.isPointwiseNontrivial_of_isNontrivial hn)

end Lemma3

section Counterexample

open scoped Bundle TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Curvature tensor of the Levi-Civita connection on an open submanifold `U` equals the pullback
of the ambient Levi-Civita curvature tensor under `tangentSpaceOpenEquiv`. -/
private theorem curvatureTensor_open_leviCivitaConnection
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (U : TopologicalSpace.Opens M) (x : U) (u v w : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I U).curvatureTensor x u v w =
      (tangentSpaceOpenEquiv (I := I) x).symm
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor (x : M)
          (tangentSpaceOpenEquiv (I := I) x u)
          (tangentSpaceOpenEquiv (I := I) x v)
          (tangentSpaceOpenEquiv (I := I) x w)) := by
  let ι : C^∞⟮I, U; I, M⟯ := ⟨Subtype.val, contMDiff_subtype_val⟩
  let covM := CovariantDerivative.leviCivitaConnection I M
  let pb := covM.pullback I ι
  let liftSec (Y : Π y : U, TangentSpace I y) :
      Π y : U, ((ι : U → M) *ᵖ (TangentSpace I : M → Type _)) y :=
    fun y ↦ tangentSpaceOpenEquiv (I := I) y (Y y)
  have h_lift_diff {Y : Π y : U, TangentSpace I y} {y : U} (hY : MDiffAt (T% Y) y) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun z ↦ TotalSpace.mk' E
          (E := (ι : U → M) *ᵖ (TangentSpace I : M → Type _)) z (liftSec Y z)) y := by
    have htm := ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)).mdifferentiableAt (by simp) |>.comp y hY
    have heq : tangentMap I I (Subtype.val : U → M) ∘ (T% Y) =
        fun z : U ↦ (⟨(z : M), liftSec Y z⟩ : TangentBundle I M) := by
      funext z
      exact tangentMap_subtype_val ⟨z, Y z⟩
    rw [heq] at htm
    rw [mdifferentiableAt_section (IB := I) (F := E)
      (E := (ι : U → M) *ᵖ (TangentSpace I : M → Type _)) (s := liftSec Y)]
    exact (mdifferentiableAt_totalSpace I _).mp htm |>.2
  have h_lift_smooth {Y : Π y : U, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) :
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun z ↦ TotalSpace.mk' E
          (E := (ι : U → M) *ᵖ (TangentSpace I : M → Type _)) z (liftSec Y z)) := by
    refine (Bundle.Pullback.contMDiff_iff ι ι.contMDiff).2 ⟨contMDiff_id, ?_⟩
    have htm := ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp hY
    refine htm.congr fun z ↦ ?_
    exact (tangentMap_subtype_val ⟨z, Y z⟩).symm
  let cov' : CovariantDerivative I E (fun y : U ↦ TangentSpace I y) :=
    { toFun := fun Y y ↦
        (tangentSpaceOpenEquiv (I := I) y).symm.toContinuousLinearMap.comp (pb (liftSec Y) y)
      isCovariantDerivativeOnUniv :=
        { add := fun {Y Z y} hY hZ _ ↦ by
            have hsum : liftSec (Y + Z) = liftSec Y + liftSec Z := by
              funext z
              exact map_add (tangentSpaceOpenEquiv (I := I) z) (Y z) (Z z)
            ext a
            simp only [add_apply]
            have hadd := pb.isCovariantDerivativeOnUniv.add (h_lift_diff hY) (h_lift_diff hZ)
              (Set.mem_univ y)
            rw [← hsum] at hadd
            have ha := congr($(hadd) a)
            change (tangentSpaceOpenEquiv (I := I) y).symm (pb (liftSec (Y + Z)) y a) = _
            rw [ha]
            let u₁ : TangentSpace I (y : M) := pb (liftSec Y) y a
            let u₂ : TangentSpace I (y : M) := pb (liftSec Z) y a
            change (tangentSpaceOpenEquiv (I := I) y).symm (u₁ + u₂) = _
            exact map_add (tangentSpaceOpenEquiv (I := I) y).symm u₁ u₂
          leibniz := fun {Y f y} hY hf _ ↦ by
            have hsm : liftSec (f • Y) = f • liftSec Y := by
              funext z
              exact map_smul (tangentSpaceOpenEquiv (I := I) z) (f z) (Y z)
            ext a
            simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
            have hleib := pb.isCovariantDerivativeOnUniv.leibniz (h_lift_diff hY) hf
              (Set.mem_univ y)
            rw [← hsm] at hleib
            have ha := congr($(hleib) a)
            change (tangentSpaceOpenEquiv (I := I) y).symm (pb (liftSec (f • Y)) y a) = _
            rw [ha]
            let u₁ : TangentSpace I (y : M) := pb (liftSec Y) y a
            let u₂ : TangentSpace I (y : M) := liftSec Y y
            change (tangentSpaceOpenEquiv (I := I) y).symm
              (f y • u₁ + (d% f y) a • u₂) = _
            rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply]
            rfl } }
  have hcov'_smooth : ContMDiffCovariantDerivative cov' ∞ := by
    refine ⟨⟨fun {Y} hY ↦ ?_⟩⟩
    rw [contMDiffOn_univ] at hY ⊢
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := E) (W := TangentSpace I) (fun y ↦ cov' Y y)).2 fun X hX ↦ ?_
    let Z : Π y : U, ((ι : U → M) *ᵖ (TangentSpace I : M → Type _)) y :=
      fun y ↦ pb (liftSec Y) y (X y)
    have hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E (E := (ι : U → M) *ᵖ (TangentSpace I : M → Type _)) y (Z y)) :=
      pb.contMDiff_apply hX (h_lift_smooth hY)
    have hZ_lift : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y : U ↦ (⟨(y : M), Z y⟩ : TangentBundle I M)) :=
      ((Bundle.Pullback.contMDiff_iff ι ι.contMDiff).1 hZ).2
    intro y₀
    rw [contMDiffAt_section_iff y₀]
    let eU := trivializationAt E (TangentSpace I : U → Type _) y₀
    let eM := trivializationAt E (TangentSpace I : M → Type _) (y₀ : M)
    have hZ_coord : ContMDiffAt I 𝓘(ℝ, E) ∞
        (fun y : U ↦ (eM ⟨(y : M), Z y⟩).2) y₀ :=
      (contMDiffAt_totalSpace_iff.mp (hZ_lift y₀)).2
    refine hZ_coord.congr_of_eventuallyEq ?_
    filter_upwards [eU.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) y₀),
      continuousAt_subtype_val.eventually (eM.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (y₀ : M))),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) y₀] with y hyU hyM hsymm
    let Zy : TangentSpace I (y : M) := Z y
    let z : E := (eM ⟨(y : M), Zy⟩).2
    have hzy : (tangentSpaceOpenEquiv (I := I) y).symm Zy = eU.symmL ℝ y z := by
      apply (tangentSpaceOpenEquiv (I := I) y).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hsymm z]
      dsimp only [z]
      rw [← eM.continuousLinearMapAt_apply_of_mem ℝ hyM Zy, eM.symmL_continuousLinearMapAt hyM Zy]
    change (eU ⟨y, (tangentSpaceOpenEquiv (I := I) y).symm Zy⟩).2 = z
    rw [hzy, ← eU.continuousLinearMapAt_apply_of_mem ℝ hyU, eU.continuousLinearMapAt_symmL hyU]
  have hι_coe : (ι : U → M) = Subtype.val := rfl
  have hι_mfderiv (z : U) : mfderiv I I ι z = tangentSpaceOpenEquiv (I := I) z := by
    rw [hι_coe, mfderiv_subtype_val]
  have exists_amb (y : U) {W : Π z : U, TangentSpace I z} (hW : MDiffAt (T% W) y) :
      ∃ WAmb : Π z : M, TangentSpace I z,
        MDiffAt (T% WAmb) (y : M) ∧ ∀ z : U, WAmb (ι z) = liftSec W z := by
    classical
    have hMinf : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hUinf : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
    let Ψ : M → U := fun z ↦ if hz : z ∈ U then ⟨z, hz⟩ else y
    have hΨ_eq : Subtype.val ∘ Ψ =ᶠ[𝓝 (y : M)] id := by
      filter_upwards [U.isOpen.mem_nhds y.2] with z hz
      change z ∈ U at hz
      have hΨz : Ψ z = ⟨z, hz⟩ := dite_eq_left hz
      change (Ψ z : M) = z
      rw [hΨz]
    have hΨ : ContMDiffAt I I ∞ Ψ (y : M) :=
      (TauCeti.ContMDiffAt.subtypeVal_comp_iff U Ψ (y : M)).mp
        (contMDiffAt_id.congr_of_eventuallyEq hΨ_eq)
    have hΨ_y : Ψ (y : M) = y := dite_eq_left y.2
    let WAmb : Π z : M, TangentSpace I z :=
      fun z ↦ if hz : z ∈ U then tangentSpaceOpenEquiv (I := I) ⟨z, hz⟩ (W ⟨z, hz⟩) else 0
    have hWAmb_ev : (fun z : M ↦ (⟨z, WAmb z⟩ : TangentBundle I M)) =ᶠ[𝓝 (y : M)]
        fun z ↦ tangentMap I I (Subtype.val : U → M) ⟨Ψ z, W (Ψ z)⟩ := by
      filter_upwards [U.isOpen.mem_nhds y.2] with z hz
      change z ∈ U at hz
      have hΨz : Ψ z = ⟨z, hz⟩ := dite_eq_left hz
      have hWAmb_z : WAmb z = tangentSpaceOpenEquiv (I := I) ⟨z, hz⟩ (W ⟨z, hz⟩) :=
        dite_eq_left hz
      change (⟨z, WAmb z⟩ : TangentBundle I M) =
        tangentMap I I (Subtype.val : U → M) ⟨Ψ z, W (Ψ z)⟩
      rw [hWAmb_z, hΨz, tangentMap_subtype_val]
    have hWAmb : MDiffAt (T% WAmb) (y : M) := by
      refine MDifferentiableAt.congr_of_eventuallyEq ?_ hWAmb_ev
      have htm := ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiff_tangentMap
        (m := ∞) (by simp)).mdifferentiableAt (by simp) (x := ⟨y, W y⟩)
      have hWΨ := (hΨ_y ▸ hW).comp (y : M) (hΨ.mdifferentiableAt (by simp))
      exact htm.comp_of_eq (y : M) hWΨ (congrArg (fun a : U ↦ (⟨a, W a⟩ : TangentBundle I U)) hΨ_y)
    refine ⟨WAmb, hWAmb, fun z ↦ ?_⟩
    exact dite_eq_left z.2
  have hstep (y : U) (W : Π z : U, TangentSpace I z) (v : TangentSpace I y) :
      tangentSpaceOpenEquiv (I := I) y (cov' W y v) =
        (pb (liftSec W) y v : TangentSpace I (y : M)) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hmet : cov'.IsMetricCompatible (M := U) (V := TangentSpace I) := by
    rw [CovariantDerivative.isMetricCompatible_iff]
    intro y X Y Z hX hY hZ
    obtain ⟨XAmb, hXAmb, hXAmb_comp⟩ := exists_amb y hX
    obtain ⟨YAmb, hYAmb, hYAmb_comp⟩ := exists_amb y hY
    obtain ⟨ZAmb, hZAmb, hZAmb_comp⟩ := exists_amb y hZ
    have hX0 : XAmb (y : M) = liftSec X y := hXAmb_comp y
    have hY0_eq : YAmb (y : M) = liftSec Y y := hYAmb_comp y
    have hZ0_eq : ZAmb (y : M) = liftSec Z y := hZAmb_comp y
    have hMinf : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hfun : (fun z : U ↦ inner ℝ (Y z) (Z z)) =
        (fun w : M ↦ inner ℝ (YAmb w) (ZAmb w)) ∘ ι := by
      funext z
      rw [inner_tangentSpace_open]
      change inner ℝ (liftSec Y z) (liftSec Z z) = inner ℝ (YAmb (ι z)) (ZAmb (ι z))
      rw [hYAmb_comp z, hZAmb_comp z]
      rfl
    have hdiff_amb : MDiffAt (fun w : M ↦ inner ℝ (YAmb w) (ZAmb w)) (y : M) :=
      TauCeti.Manifold.mdifferentiableAt_inner hYAmb hZAmb
    have hmc := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      XAmb hYAmb hZAmb
    have hpbY : (pb (liftSec Y) y (X y) : TangentSpace I (y : M)) =
        covM YAmb (y : M) (XAmb (y : M)) := by
      have hc := CovariantDerivative.pullback_comp_apply covM ι
        (ι.contMDiff.mdifferentiable (by simp) y) hYAmb (X y)
      rw [funext hYAmb_comp] at hc
      have hsub : (pb (liftSec Y) y (X y) : TangentSpace I (y : M)) =
          covM YAmb (ι y) (mfderiv I I ι y (X y)) := hc
      rw [hsub, hι_mfderiv y]
      change covM YAmb (y : M) (liftSec X y) = _
      rw [hX0]
    have hpbZ : (pb (liftSec Z) y (X y) : TangentSpace I (y : M)) =
        covM ZAmb (y : M) (XAmb (y : M)) := by
      have hc := CovariantDerivative.pullback_comp_apply covM ι
        (ι.contMDiff.mdifferentiable (by simp) y) hZAmb (X y)
      rw [funext hZAmb_comp] at hc
      have hsub : (pb (liftSec Z) y (X y) : TangentSpace I (y : M)) =
          covM ZAmb (ι y) (mfderiv I I ι y (X y)) := hc
      rw [hsub, hι_mfderiv y]
      change covM ZAmb (y : M) (liftSec X y) = _
      rw [hX0]
    rw [hfun, hι_coe, mvfderiv_comp_apply y hdiff_amb
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) y) (X y), mfderiv_subtype_val]
    change mvfderiv I (fun w : M ↦ inner ℝ (YAmb w) (ZAmb w)) (y : M) (liftSec X y) = _
    rw [← hX0, hmc]
    have hY0 : inner ℝ (cov' Y y (X y)) (Z y) =
        inner ℝ (covM YAmb (y : M) (XAmb (y : M))) (ZAmb (y : M)) := by
      rw [inner_tangentSpace_open]
      change inner ℝ (tangentSpaceOpenEquiv (I := I) y (cov' Y y (X y))) (liftSec Z y) = _
      rw [hstep y Y (X y), hpbY, ← hZ0_eq]
    have hZ0 : inner ℝ (Y y) (cov' Z y (X y)) =
        inner ℝ (YAmb (y : M)) (covM ZAmb (y : M) (XAmb (y : M))) := by
      rw [inner_tangentSpace_open]
      change inner ℝ (liftSec Y y) (tangentSpaceOpenEquiv (I := I) y (cov' Z y (X y))) = _
      rw [hstep y Z (X y), hpbZ, ← hY0_eq]
      rfl
    dsimp only
    rw [hY0, hZ0]
  have htor : cov'.torsion = 0 := by
    rw [cov'.torsion_eq_zero_iff]
    intro X Y y hX hY
    have hMinf : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hUinf : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
    obtain ⟨XAmb, hXAmb, hXAmb_comp⟩ := exists_amb y hX
    obtain ⟨YAmb, hYAmb, hYAmb_comp⟩ := exists_amb y hY
    have hX0 : XAmb (y : M) = liftSec X y := hXAmb_comp y
    have hY0 : YAmb (y : M) = liftSec Y y := hYAmb_comp y
    have hpbY : (pb (liftSec Y) y (X y) : TangentSpace I (y : M)) =
        covM YAmb (y : M) (XAmb (y : M)) := by
      have hc := CovariantDerivative.pullback_comp_apply covM ι
        (ι.contMDiff.mdifferentiable (by simp) y) hYAmb (X y)
      rw [funext hYAmb_comp] at hc
      have hsub : (pb (liftSec Y) y (X y) : TangentSpace I (y : M)) =
          covM YAmb (ι y) (mfderiv I I ι y (X y)) := hc
      rw [hsub, hι_mfderiv y]
      change covM YAmb (y : M) (liftSec X y) = _
      rw [hX0]
    have hpbX : (pb (liftSec X) y (Y y) : TangentSpace I (y : M)) =
        covM XAmb (y : M) (YAmb (y : M)) := by
      have hc := CovariantDerivative.pullback_comp_apply covM ι
        (ι.contMDiff.mdifferentiable (by simp) y) hXAmb (Y y)
      rw [funext hXAmb_comp] at hc
      have hsub : (pb (liftSec X) y (Y y) : TangentSpace I (y : M)) =
          covM XAmb (ι y) (mfderiv I I ι y (Y y)) := hc
      rw [hsub, hι_mfderiv y]
      change covM XAmb (y : M) (liftSec Y y) = _
      rw [hY0]
    have htorM := (CovariantDerivative.torsion_eq_zero_iff covM).mp
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I).torsion hXAmb hYAmb
    have hlie : tangentSpaceOpenEquiv (I := I) y (mlieBracket I X Y y) =
        mlieBracket I XAmb YAmb (y : M) := by
      refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt hXAmb hYAmb ?_
      let φ : M → E := extChartAt I (y : M)
      have hφ_comp : φ ∘ ι = extChartAt I y := by
        funext z
        simp [φ, ι, extChartAt, TopologicalSpace.Opens.chartAt_eq,
          OpenPartialHomeomorph.subtypeRestr_coe]
      have hφ_eq (Z : Π z : U, TangentSpace I z) (ZAmb : Π z : M, TangentSpace I z)
          (hZAmb_eq : ∀ z : U, ZAmb (ι z) = tangentSpaceOpenEquiv (I := I) z (Z z)) :
          (fun z : U ↦ mvfderiv I (extChartAt I y) z (Z z)) =ᶠ[𝓝 y]
            (fun w : M ↦ mvfderiv I φ w (ZAmb w)) ∘ Subtype.val := by
        filter_upwards [(contMDiff_subtype_val (I := I) (U := U) (n := ∞)).continuous.continuousAt
          |>.preimage_mem_nhds (chart_source_mem_nhds H (y : M))] with z hz
        have hφz : MDiffAt φ (z : M) :=
          (contMDiffAt_extChartAt' (I := I) (n := ∞) hz).mdifferentiableAt (by simp)
        rw [← hφ_comp, hι_coe, mvfderiv_comp_apply z (g := φ) (f := Subtype.val) hφz
          ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) z) (Z z), mfderiv_subtype_val]
        change mvfderiv I φ (z : M) (tangentSpaceOpenEquiv (I := I) z (Z z)) =
          mvfderiv I φ (z : M) (ZAmb (ι z))
        rw [hZAmb_eq z]
      have hdiff_mvf (ZAmb : Π w : M, TangentSpace I w) (hZAmb : MDiffAt (T% ZAmb) (y : M)) :
          MDiffAt (fun w : M ↦ mvfderiv I φ w (ZAmb w)) (y : M) :=
        TauCeti.mdifferentiableAt_mvfderiv_apply (contMDiffAt_extChartAt (n := ∞)) (by simp) hZAmb
      have hL : mvfderiv I φ (y : M) (tangentSpaceOpenEquiv (I := I) y (mlieBracket I X Y y)) =
          mvfderiv I (extChartAt I y) y (mlieBracket I X Y y) := by
        have hm : mfderiv I I Subtype.val y (mlieBracket I X Y y) =
            tangentSpaceOpenEquiv (I := I) y (mlieBracket I X Y y) := by
          rw [mfderiv_subtype_val]
          rfl
        rw [← hm, ← mvfderiv_comp_apply y (g := φ) (f := Subtype.val)
          ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp))
          ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) y), ← hι_coe, hφ_comp]
      rw [hL, mvfderiv_mlieBracket (contMDiffAt_extChartAt (n := ∞)) (by simp) hX hY,
        (hφ_eq Y YAmb hYAmb_comp).mvfderiv_eq, (hφ_eq X XAmb hXAmb_comp).mvfderiv_eq,
        mvfderiv_comp_apply y (hdiff_mvf YAmb hYAmb)
          ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) y) (X y),
        mvfderiv_comp_apply y (hdiff_mvf XAmb hXAmb)
          ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) y) (Y y)]
      simp only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      change mvfderiv I (fun w ↦ mvfderiv I φ w (YAmb w)) (y : M) (liftSec X y) -
          mvfderiv I (fun w ↦ mvfderiv I φ w (XAmb w)) (y : M) (liftSec Y y) = _
      rw [← hX0, ← hY0]
    apply (tangentSpaceOpenEquiv (I := I) y).injective
    rw [map_sub, hstep y Y (X y), hstep y X (Y y), hpbY, hpbX, htorM, hlie]
  have hagree : ∀ σ : Π y : U, TangentSpace I y, CMDiff ∞ (T% σ) →
      ∀ y : U, (CovariantDerivative.leviCivitaConnection I U) σ y = cov' σ y := by
    intro σ hσ y
    ext a
    exact (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := U) I).uniqueness
      I ⟨hmet, htor⟩ (hσ.mdifferentiable (by simp) y) a
  rw [(CovariantDerivative.leviCivitaConnection I U).curvatureTensor_congr hagree x]
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hop : tangentSpaceOpenEquiv (I := I) x (cov'.curvatureOperator X Y Z x) =
      pb.curvatureOperator X Y (liftSec Z) x := by
    have hcovY : (fun y : U ↦ tangentSpaceOpenEquiv (I := I) y (cov' Z y (Y y))) =
        fun y : U ↦ (pb (liftSec Z) y (Y y) : TangentSpace I (y : M)) := by
      funext y
      exact hstep y Z (Y y)
    have hcovX : (fun y : U ↦ tangentSpaceOpenEquiv (I := I) y (cov' Z y (X y))) =
        fun y : U ↦ (pb (liftSec Z) y (X y) : TangentSpace I (y : M)) := by
      funext y
      exact hstep y Z (X y)
    rw [cov'.curvatureOperator_apply, pb.curvatureOperator_apply, map_sub, map_sub,
      hstep x (fun y ↦ cov' Z y (Y y)) (X x),
      hstep x (fun y ↦ cov' Z y (X y)) (Y x),
      hstep x Z (mlieBracket I X Y x)]
    change (pb (fun y ↦ tangentSpaceOpenEquiv (I := I) y (cov' Z y (Y y))) x (X x)) -
        (pb (fun y ↦ tangentSpaceOpenEquiv (I := I) y (cov' Z y (X y))) x (Y x)) -
        pb (liftSec Z) x (mlieBracket I X Y x) = _
    rw [hcovY, hcovX]
  rw [cov'.curvatureTensor_apply x hX hY hZ]
  apply ((tangentSpaceOpenEquiv (I := I) x).eq_symm_apply).mpr
  rw [hop, ← pb.curvatureTensor_apply x hX hY (h_lift_smooth hZ),
    CovariantDerivative.curvatureTensor_pullback_apply covM ι x (X x) (Y x) (liftSec Z x),
    hι_mfderiv x]
  rfl

/-- Literal counterexample to `Takano:lemma:3` when connectedness and pointwise non-triviality
are omitted: on the disconnected open submanifold `U = {p ∈ S² | p₀ ≠ 0}` with the round metric
and its Levi-Civita connection `∇`, setting `F = +I` on `{p₀ > 0}` and `F = -I` on `{p₀ < 0}`
yields a locally product-like statistical manifold with `F ≠ ±I` globally (`S.IsNontrivial`) and
constant curvature `c = 1 ≠ 0`. -/
theorem not_lemma_3_literal_disconnected :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : T2Space M) (_ : IsManifold (𝓡 2) ∞ M)
      (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : M ↦ TangentSpace (𝓡 2) x))
      (cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
        (fun x : M ↦ TangentSpace (𝓡 2) x))
      (_ : ContMDiffCovariantDerivative cov ∞)
      (S : AlmostProductLikeStructure (𝓡 2) M g) (c : ℝ),
      IsLocallyProductLike S cov ∧ S.IsNontrivial ∧ IsConstantCurvature g cov c ∧ c ≠ 0 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let E₃ := EuclideanSpace ℝ (Fin 3)
  have hfin : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let S2 := Metric.sphere (0 : E₃) 1
  let U : TopologicalSpace.Opens S2 :=
    ⟨{p : S2 | (p : E₃) 0 ≠ 0}, isOpen_ne.preimage
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val)⟩
  have : IsManifold (𝓡 2) ∞ S2 := IsManifold.of_le (n := ω) le_top
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ E₂ (fun x : S2 ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) le_top
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ E₂ (fun x : U ↦ TangentSpace (𝓡 2) x) :=
    TauCeti.Manifold.instIsContMDiffRiemannianBundleOpen U
  let g : ContMDiffRiemannianMetric (𝓡 2) ∞ E₂ (fun x : U ↦ TangentSpace (𝓡 2) x) :=
    TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓡 2) (n := ∞) U
  let cov : CovariantDerivative (𝓡 2) E₂ (fun x : U ↦ TangentSpace (𝓡 2) x) :=
    CovariantDerivative.leviCivitaConnection (𝓡 2) U
  let F : ∀ x : U, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x := fun x ↦
    if 0 < ((x : S2) : E₃) 0 then ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) x)
    else -ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) x)
  have hUpos : IsOpen {x : U | 0 < ((x : S2) : E₃) 0} :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hUneg : IsOpen {x : U | ((x : S2) : E₃) 0 < 0} :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
  have hF_smooth : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E₂ →L[ℝ] E₂)) ∞
      (fun x : U ↦ TotalSpace.mk' (E₂ →L[ℝ] E₂)
        (E := fun y : U ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y) x (F x)) := by
    have hId : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E₂ →L[ℝ] E₂)) ∞
        (fun x : U ↦ TotalSpace.mk' (E₂ →L[ℝ] E₂)
          (E := fun y : U ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y) x
          (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) x))) :=
      contMDiff_id_endomorphism
    have hNeg := hId.clm_bundle_neg
    intro x
    by_cases hx : 0 < ((x : S2) : E₃) 0
    · refine (hId x).congr_of_eventuallyEq ?_
      filter_upwards [hUpos.mem_nhds hx] with y hy
      simp [F, hy]
    · have hxlt : ((x : S2) : E₃) 0 < 0 := lt_of_le_of_ne (not_lt.mp hx) x.2
      refine (hNeg x).congr_of_eventuallyEq ?_
      filter_upwards [hUneg.mem_nhds hxlt] with y hy
      simp [F, not_lt.mpr hy.le]
  let S : AlmostProductLikeStructure (𝓡 2) U g :=
    { F := F
      FStar := F
      contMDiff_F := hF_smooth
      contMDiff_FStar := hF_smooth
      F_sq := fun x v ↦ by
        dsimp only [F]
        split_ifs <;> simp
      inner_F_eq := fun x u v ↦ by
        dsimp only [F]
        split_ifs <;> simp }
  have hlp : IsLocallyProductLike S cov := by
    rw [isLocallyProductLike_iff]
    refine ⟨?_, fun Y x v hY ↦ ?_⟩
    · have hlc : (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2) U).IsLeviCivitaConnection
          cov :=
        ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
          (𝓡 2) U
      have hg_eq : g.toNondegenerateMetric =
          ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 2) U := by
        ext y a b
        simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
          ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, g,
          TauCeti.Manifold.contMDiffRiemannianMetricOpen_inner,
          TauCeti.Manifold.inner_tangentSpace_open]
      rw [hg_eq, ContMDiffNondegenerateMetric.isStatisticalConnection_iff]
      refine ⟨(cov.isTorsionFree_iff_torsion_eq_zero).mpr hlc.torsion, ?_⟩
      rw [ContMDiffNondegenerateMetric.isCodazziPair_def]
      intro y a b d
      simp only [ContMDiffNondegenerateMetric.cubicForm_apply, hlc.derivBilinearTensor_eq_zero y,
        zero_apply]
    · by_cases hx : 0 < ((x : S2) : E₃) 0
      · have hev : (fun y ↦ S.F y (Y y)) =ᶠ[𝓝 x] Y := by
          filter_upwards [hUpos.mem_nhds hx] with y hy
          simp only [S, F, hy, ↓reduceIte, ContinuousLinearMap.id_apply]
          rfl
        rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (S.mdifferentiableAt_F_apply hY) hY Filter.univ_mem hev]
        simp only [S, F, hx, ↓reduceIte, ContinuousLinearMap.id_apply]
      · have hxlt : ((x : S2) : E₃) 0 < 0 := lt_of_le_of_ne (not_lt.mp hx) x.2
        have hev : (fun y ↦ S.F y (Y y)) =ᶠ[𝓝 x] -Y := by
          filter_upwards [hUneg.mem_nhds hxlt] with y hy
          simp only [S, F, not_lt.mpr hy.le, ↓reduceIte, neg_apply,
            ContinuousLinearMap.id_apply]
          rfl
        rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (S.mdifferentiableAt_F_apply hY) (mdifferentiableAt_neg_section hY)
          Filter.univ_mem hev, cov.isCovariantDerivativeOnUniv.neg hY (Set.mem_univ x)]
        simp only [S, F, hx, ↓reduceIte, neg_apply, ContinuousLinearMap.id_apply]
  have hnt : S.IsNontrivial := by
    let e₀ : E₃ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have he0_norm : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e₀, EuclideanSpace.single]
    have hpPos : e₀ ∈ S2 := by simp [S2, he0_norm]
    have hpNeg : -e₀ ∈ S2 := by simp [S2, he0_norm]
    have hxPos_mem : (⟨e₀, hpPos⟩ : S2) ∈ U := by
      change (e₀ : E₃) 0 ≠ 0
      simp [e₀, EuclideanSpace.single]
    have hxNeg_mem : (⟨-e₀, hpNeg⟩ : S2) ∈ U := by
      change (-e₀ : E₃) 0 ≠ 0
      rw [PiLp.neg_apply]
      simp [e₀, EuclideanSpace.single]
    let xPos : U := ⟨⟨e₀, hpPos⟩, hxPos_mem⟩
    let xNeg : U := ⟨⟨-e₀, hpNeg⟩, hxNeg_mem⟩
    have hFPos : S.F xPos = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) xPos) := by
      have h0 : 0 < ((xPos : S2) : E₃) 0 := by simp [xPos, e₀, EuclideanSpace.single]
      simp [S, F, h0]
    have hFNeg : S.F xNeg = -ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) xNeg) := by
      have h0 : ¬ 0 < ((xNeg : S2) : E₃) 0 := by
        change ¬ 0 < (-e₀ : E₃) 0
        rw [PiLp.neg_apply]
        simp [e₀, EuclideanSpace.single]
      simp [S, F, h0]
    have hne_id (x : U) :
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) x) ≠
          -ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) x) := by
      intro h
      let v : TangentSpace (𝓡 2) x :=
        (tangentSpaceCastModel (𝓡 2) x).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      have hv_ne : v ≠ 0 := by
        intro hv0
        have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E₂) = 0 := by
          simpa [v] using congrArg (tangentSpaceCastModel (𝓡 2) x) hv0
        have h10 := congrArg (fun z : E₂ ↦ z 0) h1
        simp [EuclideanSpace.single] at h10
      have hv2 : (2 : ℝ) • v = 0 := by
        have hv := congr($h v)
        simp only [ContinuousLinearMap.id_apply, neg_apply] at hv
        calc (2 : ℝ) • v = v + v := two_smul ℝ v
          _ = -v + v := by rw [← hv]
          _ = 0 := neg_add_cancel v
      exact hv_ne ((smul_eq_zero.mp hv2).resolve_left two_ne_zero)
    rw [AlmostProductLikeStructure.isNontrivial_iff]
    exact ⟨⟨xNeg, by rw [hFNeg]; exact (hne_id xNeg).symm⟩,
      ⟨xPos, by rw [hFPos]; exact hne_id xPos⟩⟩
  have hcurv : IsConstantCurvature g cov 1 := by
    rw [isConstantCurvature_iff]
    intro x a b d
    rw [curvatureTensor_open_leviCivitaConnection U x a b d, TauCeti.curvatureTensor_sphere,
      map_sub, map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    simp only [g, TauCeti.Manifold.contMDiffRiemannianMetricOpen_inner, one_smul]
    rfl
  exact ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, g, cov, inferInstance,
    S, 1, hlp, hnt, hcurv, one_ne_zero⟩

end Counterexample

end Papers.arxiv_2212_02862

end
