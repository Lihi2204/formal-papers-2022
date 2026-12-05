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

public import PaperLib.Geometry.Riemannian.PullbackConnection
public import Papers.arxiv_2212_02862.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

/-!
# Statistical Submanifolds: Induced Metric, Projections, and Smoothness

Canonical submanifold geometry along a smooth immersion `ι : C^∞⟮I, M; J, N⟯` into a Riemannian
manifold `(N, gN)`: induced metric `gM`, orthogonal tangential and normal projections, normal bundle
predicates, and smoothness on pullback tangent bundles.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### 1. Induced Metric, Tangential and Normal Projections -/

section SubmanifoldProj

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N]

/-- Induced Riemannian metric `g = ι^* g~` on the immersed submanifold `M`. -/
def inducedMetric (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯)
    (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)) :
    ContMDiffRiemannianMetric I ∞ E_M (fun x : M ↦ TangentSpace I x) :=
  gN.pullback ι ι.contMDiff hinj

omit [FiniteDimensional ℝ E_N] in
/-- Evaluation of `inducedMetric`. -/
@[simp]
theorem inducedMetric_inner
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (u v : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x u v =
      gN.inner (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v) := by
  rw [inducedMetric]
  exact gN.pullback_inner ι ι.contMDiff hinj x u v

/-- Orthogonal tangential projection `(·)^⊤ : T_{ι x} N →L[ℝ] T_x M` with respect to `gN`. -/
def tanProj (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)) (x : M) :
    TangentSpace J (ι x) →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (inducedMetric gN ι hinj).toNondegenerateMetric.sharp x
        ((gN.inner (ι x) w).comp (mfderiv I J ι x))
      map_add' := fun w₁ w₂ ↦ by rw [← map_add]; congr 1; ext u; simp
      map_smul' := fun r w ↦ by rw [← map_smul]; congr 1; ext u; simp }

/-- Evaluation formula for `tanProj`. -/
theorem tanProj_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (w : TangentSpace J (ι x)) :
    tanProj gN ι hinj x w =
      (inducedMetric gN ι hinj).toNondegenerateMetric.sharp x
        ((gN.inner (ι x) w).comp (mfderiv I J ι x)) := by
  rw [tanProj]; rfl

/-- Defining metric identity for `tanProj` (left slot). -/
theorem inner_inducedMetric_tanProj_left
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (w : TangentSpace J (ι x)) (u : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x (tanProj gN ι hinj x w) u =
      gN.inner (ι x) w (mfderiv I J ι x u) := by
  have h := (inducedMetric gN ι hinj).toNondegenerateMetric.apply_apply_sharp x
    ((gN.inner (ι x) w).comp (mfderiv I J ι x)) u
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h
  rw [tanProj_apply, (inducedMetric gN ι hinj).symm]
  exact h

/-- Defining metric identity for `tanProj` (right slot). -/
theorem inner_inducedMetric_tanProj_right
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (u : TangentSpace I x) (w : TangentSpace J (ι x)) :
    (inducedMetric gN ι hinj).inner x u (tanProj gN ι hinj x w) =
      gN.inner (ι x) (mfderiv I J ι x u) w := by
  rw [(inducedMetric gN ι hinj).symm x, inner_inducedMetric_tanProj_left, gN.symm]

/-- `tanProj` is a left inverse to `dι_x`. -/
@[simp]
theorem tanProj_mfderiv
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (v : TangentSpace I x) :
    tanProj gN ι hinj x (mfderiv I J ι x v) = v := by
  let gM := inducedMetric gN ι hinj
  rw [← sub_eq_zero]
  refine (gM.toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
  change (gM.toNondegenerateMetric x) u (tanProj gN ι hinj x (mfderiv I J ι x v) - v) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub,
    inner_inducedMetric_tanProj_right, inducedMetric_inner, sub_self]

/-- Orthogonal normal projection `(·)^⊥ : T_{ι x} N →L[ℝ] T_{ι x} N` onto `(dι_x(T_x M))^⊥`. -/
def normalProj (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)) (x : M) :
    TangentSpace J (ι x) →L[ℝ] TangentSpace J (ι x) :=
  ContinuousLinearMap.id ℝ (TangentSpace J (ι x)) -
    (mfderiv I J ι x).comp (tanProj gN ι hinj x)

/-- Evaluation formula for `normalProj`. -/
theorem normalProj_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (w : TangentSpace J (ι x)) :
    normalProj gN ι hinj x w = w - mfderiv I J ι x (tanProj gN ι hinj x w) := by
  rw [normalProj]; rfl

/-- Direct-sum decomposition `w = dι(w^⊤) + w^⊥`. -/
theorem mfderiv_tanProj_add_normalProj
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (w : TangentSpace J (ι x)) :
    mfderiv I J ι x (tanProj gN ι hinj x w) + normalProj gN ι hinj x w = w := by
  rw [normalProj_apply]; abel

/-- `tanProj ∘ normalProj = 0`. -/
@[simp]
theorem tanProj_normalProj
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (w : TangentSpace J (ι x)) :
    tanProj gN ι hinj x (normalProj gN ι hinj x w) = 0 := by
  rw [normalProj_apply, map_sub, tanProj_mfderiv, sub_self]

/-- `normalProj ∘ dι = 0`. -/
@[simp]
theorem normalProj_mfderiv
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (v : TangentSpace I x) :
    normalProj gN ι hinj x (mfderiv I J ι x v) = 0 := by
  rw [normalProj_apply, tanProj_mfderiv, sub_self]

/-- Idempotence `normalProj ∘ normalProj = normalProj`. -/
@[simp]
theorem normalProj_normalProj
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (w : TangentSpace J (ι x)) :
    normalProj gN ι hinj x (normalProj gN ι hinj x w) = normalProj gN ι hinj x w := by
  rw [normalProj_apply, tanProj_normalProj, map_zero, sub_zero]

/-- Orthogonality of tangential vectors and normal projections (left). -/
@[simp]
theorem inner_mfderiv_normalProj
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (u : TangentSpace I x) (w : TangentSpace J (ι x)) :
    gN.inner (ι x) (mfderiv I J ι x u) (normalProj gN ι hinj x w) = 0 := by
  rw [normalProj_apply, map_sub, ← inducedMetric_inner gN ι hinj,
    inner_inducedMetric_tanProj_right, sub_self]

/-- Orthogonality of normal projections and tangential vectors (right). -/
@[simp]
theorem inner_normalProj_mfderiv
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (w : TangentSpace J (ι x)) (u : TangentSpace I x) :
    gN.inner (ι x) (normalProj gN ι hinj x w) (mfderiv I J ι x u) = 0 := by
  rw [gN.symm, inner_mfderiv_normalProj]

/-- Self-adjointness of `normalProj` (left-to-both). -/
theorem inner_normalProj_left
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (u v : TangentSpace J (ι x)) :
    gN.inner (ι x) (normalProj gN ι hinj x u) v =
      gN.inner (ι x) (normalProj gN ι hinj x u) (normalProj gN ι hinj x v) := by
  conv_lhs => rw [← mfderiv_tanProj_add_normalProj gN ι hinj x v]
  rw [map_add, inner_normalProj_mfderiv, zero_add]

/-- Self-adjointness of `normalProj` (right-to-left). -/
theorem inner_normalProj_right
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (u v : TangentSpace J (ι x)) :
    gN.inner (ι x) u (normalProj gN ι hinj x v) =
      gN.inner (ι x) (normalProj gN ι hinj x u) v := by
  rw [gN.symm, inner_normalProj_left, gN.symm, ← inner_normalProj_left]

/-- Predicate asserting that `v ∈ T_{ι x} N` is normal to `M` at `x`. -/
def IsNormalVector (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (x : M) (v : TangentSpace J (ι x)) : Prop :=
  ∀ u : TangentSpace I x, gN.inner (ι x) (mfderiv I J ι x u) v = 0

/-- Normal-vector membership iff `tanProj = 0`. -/
theorem isNormalVector_iff_tanProj_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (v : TangentSpace J (ι x)) :
    IsNormalVector gN ι x v ↔ tanProj gN ι hinj x v = 0 := by
  let gM := inducedMetric gN ι hinj
  rw [IsNormalVector]
  constructor
  · intro hv
    refine (gM.toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
    change (gM.toNondegenerateMetric x) u (tanProj gN ι hinj x v) = 0
    rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      inner_inducedMetric_tanProj_right, hv u]
  · intro hv u
    rw [← inner_inducedMetric_tanProj_right gN ι hinj, hv, map_zero]

/-- Normal-vector membership iff `normalProj x v = v`. -/
theorem isNormalVector_iff_normalProj_eq_self
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (v : TangentSpace J (ι x)) :
    IsNormalVector gN ι x v ↔ normalProj gN ι hinj x v = v := by
  rw [isNormalVector_iff_tanProj_eq_zero gN ι hinj, normalProj_apply]
  constructor
  · intro h; rw [h, map_zero, sub_zero]
  · intro h; exact hinj x ((sub_eq_self.mp h).trans (map_zero _).symm)

/-- Every `normalProj` image is a normal vector. -/
theorem isNormalVector_normalProj
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (x : M) (w : TangentSpace J (ι x)) :
    IsNormalVector gN ι x (normalProj gN ι hinj x w) := by
  rw [IsNormalVector]; exact fun u ↦ inner_mfderiv_normalProj gN ι hinj x u w

/-- `tanProj` vanishes on normal vectors. -/
@[simp]
theorem IsNormalVector.tanProj_eq_zero
    {gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y)}
    {ι : C^∞⟮I, M; J, N⟯} {hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)}
    {x : M} {v : TangentSpace J (ι x)} (hv : IsNormalVector gN ι x v) :
    tanProj gN ι hinj x v = 0 :=
  (isNormalVector_iff_tanProj_eq_zero gN ι hinj x v).mp hv

/-- `normalProj` fixes normal vectors. -/
@[simp]
theorem IsNormalVector.normalProj_eq_self
    {gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y)}
    {ι : C^∞⟮I, M; J, N⟯} {hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)}
    {x : M} {v : TangentSpace J (ι x)} (hv : IsNormalVector gN ι x v) :
    normalProj gN ι hinj x v = v :=
  (isNormalVector_iff_normalProj_eq_self gN ι hinj x v).mp hv

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Orthogonality of normal vectors to `dι_x u`. -/
theorem IsNormalVector.inner_mfderiv_eq_zero
    {gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y)}
    {ι : C^∞⟮I, M; J, N⟯} {x : M} {v : TangentSpace J (ι x)} (hv : IsNormalVector gN ι x v)
    (u : TangentSpace I x) :
    gN.inner (ι x) (mfderiv I J ι x u) v = 0 := by
  rw [IsNormalVector] at hv; exact hv u

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Normal vectors are invariant under addition. -/
theorem IsNormalVector.add
    {gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y)}
    {ι : C^∞⟮I, M; J, N⟯} {x : M} {u v : TangentSpace J (ι x)}
    (hu : IsNormalVector gN ι x u) (hv : IsNormalVector gN ι x v) :
    IsNormalVector gN ι x (u + v) := by
  rw [IsNormalVector]; intro w
  rw [map_add, hu.inner_mfderiv_eq_zero w, hv.inner_mfderiv_eq_zero w, add_zero]

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Normal vectors are invariant under scalar multiplication. -/
theorem IsNormalVector.smul
    {gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y)}
    {ι : C^∞⟮I, M; J, N⟯} {x : M} (r : ℝ) {v : TangentSpace J (ι x)}
    (hv : IsNormalVector gN ι x v) :
    IsNormalVector gN ι x (r • v) := by
  rw [IsNormalVector]; intro w
  rw [map_smul, hv.inner_mfderiv_eq_zero w, smul_zero]

section Smoothness

variable [T2Space M]

omit [FiniteDimensional ℝ E_M] [FiniteDimensional ℝ E_N] [T2Space M] in
/-- Pushing forward a smooth vector field on `M` along `ι` yields a smooth section of
`ι *ᵖ TangentSpace J`. -/
theorem contMDiff_mfderiv_comp_section (ι : C^∞⟮I, M; J, N⟯)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (mfderiv I J ι x (X x))) := by
  have htan : ContMDiff I (J.prod 𝓘(ℝ, E_N)) ∞
      (fun x ↦ Pullback.lift ι
        (TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
          x (mfderiv I J ι x (X x)))) := by
    have hcomp := (ι.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hX
    exact hcomp.congr fun x ↦ by
      change tangentMap I J ι (TotalSpace.mk' E_M x (X x)) =
        ⟨ι x, mfderiv I J ι x (X x)⟩
      rfl
  exact (Bundle.Pullback.contMDiff_iff ι ι.contMDiff).2 ⟨contMDiff_id, htan⟩

omit [FiniteDimensional ℝ E_N] in
/-- `dι` as a smooth bundle homomorphism `TM → ι *ᵖ TN`. -/
theorem contMDiff_mfderiv (ι : C^∞⟮I, M; J, N⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] E_N)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ]
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x (mfderiv I J ι x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
    (G := E_N) (W := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (fun x ↦ mfderiv I J ι x)).2 fun _ hX ↦ contMDiff_mfderiv_comp_section ι hX

/-- Applying `tanProj` to a smooth section of `ι *ᵖ TN` yields a smooth vector field on `M`. -/
theorem contMDiff_tanProj_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {W : Π x : M, TangentSpace J (ι x)}
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (W x))) :
    CMDiff ∞ (T% fun x ↦ tanProj gN ι hinj x (W x)) := by
  let gM := inducedMetric gN ι hinj
  let Φ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ :=
    fun x ↦ (gN.inner (ι x) (W x)).comp (mfderiv I J ι x)
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (Φ x)) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
      (G := ℝ) (W := Bundle.Trivial M ℝ)
      (fun x ↦ (Φ x : TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x))).2 fun U hU ↦ ?_
    have hWlift : ContMDiff I (J.prod 𝓘(ℝ, E_N)) ∞
        (fun x ↦ TotalSpace.mk' E_N (E := TangentSpace J) (ι x) (W x)) :=
      (Bundle.Pullback.contMDiff_lift ι ι.contMDiff).comp hW
    have hUlift : ContMDiff I (J.prod 𝓘(ℝ, E_N)) ∞
        (fun x ↦ TotalSpace.mk' E_N (E := TangentSpace J) (ι x) (mfderiv I J ι x (U x))) :=
      (Bundle.Pullback.contMDiff_lift ι ι.contMDiff).comp (contMDiff_mfderiv_comp_section ι hU)
    have hgN : ∀ x : M, ContMDiffAt I (J.prod 𝓘(ℝ, E_N →L[ℝ] E_N →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E_N →L[ℝ] E_N →L[ℝ] ℝ)
          (E := fun z ↦ TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ)
          (ι y) (gN.inner (ι y))) x :=
      fun x ↦ (gN.contMDiff (ι x)).comp x ι.contMDiff.contMDiffAt
    intro x; rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
    have hpair : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ gN.inner (ι y) (W y) (mfderiv I J ι y (U y))) x := by
      have h1 := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : N ↦ ℝ)
        (hgN x) (hWlift x) (hUlift x)
      simpa using (contMDiffAt_totalSpace_iff.mp h1).2
    exact hpair.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ rfl)
  exact (gM.toNondegenerateMetric.contMDiff_sharp le_rfl hΦ).congr fun x ↦
    congrArg (TotalSpace.mk' E_M x) (tanProj_apply gN ι hinj x (W x)).symm

/-- `tanProj` is a smooth bundle homomorphism `ι *ᵖ TN → TM`. -/
theorem contMDiff_tanProj
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N →L[ℝ] E_M)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_N →L[ℝ] E_M)
        (E := fun y : M ↦ ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ]
          TangentSpace I y) x (tanProj gN ι hinj x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_N)
    (V := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (G := E_M) (W := TangentSpace I) (tanProj gN ι hinj)).2 fun _ hW ↦
      contMDiff_tanProj_apply gN ι hinj hW

/-- Applying `normalProj` to a smooth section of `ι *ᵖ TN` yields a smooth section of
`ι *ᵖ TN`. -/
theorem contMDiff_normalProj_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {W : Π x : M, TangentSpace J (ι x)}
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (W x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (normalProj gN ι hinj x (W x))) := by
  let W' : Π x : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x := W
  let dT : Π x : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x :=
    fun x ↦ mfderiv I J ι x (tanProj gN ι hinj x (W x))
  have hdT : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun x ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (dT x)) :=
    contMDiff_mfderiv_comp_section ι (contMDiff_tanProj_apply gN ι hinj hW)
  exact (ContMDiff.sub_section (s := W') (t := dT) hW hdT).congr fun x ↦
    congrArg (TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x)
      (normalProj_apply gN ι hinj x (W x)).symm

/-- `normalProj` is a smooth bundle endomorphism of `ι *ᵖ TN`. -/
theorem contMDiff_normalProj
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N →L[ℝ] E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_N →L[ℝ] E_N)
        (E := fun y : M ↦ ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ]
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x
        (normalProj gN ι hinj x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_N)
    (V := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (G := E_N) (W := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (normalProj gN ι hinj)).2 fun _ hW ↦ contMDiff_normalProj_apply gN ι hinj hW

end Smoothness

end SubmanifoldProj

end Papers.arxiv_2212_02862

end
