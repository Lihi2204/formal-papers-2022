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

public import Papers.arxiv_2212_02862.SubmanifoldGauss

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Statistical Submanifolds: `(f, h, t, s)` Decomposition and Covariant Derivatives

Tangential-normal decomposition of an almost product-like structure `(F, F*)` along an immersed
submanifold `ι : M → N` into `(f, h, t, s)` and `(f*, h*, t*, s*)` (`main.tex:275–301`), algebraic
and metric identities, `Takano:lemma:5`, `F`-invariance and `F`-anti-invariance, covariant
derivatives `(∇_X f, \overline{D}_X h, \overline{∇}_X t, D_X s)` (`main.tex:402–405`), and the
duality pairing identities (`main.tex:384–387`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

section SubmanifoldDecomposition

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N]

/-! ### 1. Operators `(f, h, t, s)` and Basic Properties -/

/-- Tangential part `f X = (F (dι X))^⊤` of an ambient almost product-like structure
(`main.tex:277`). -/
def submF (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (tanProj gN ι hinj x).comp ((S.F (ι x)).comp (mfderiv I J ι x))

/-- Normal part `h X = (F (dι X))^⊥` of `F` on tangent vectors (`main.tex:277`). -/
def submH (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace J (ι x) :=
  (normalProj gN ι hinj x).comp ((S.F (ι x)).comp (mfderiv I J ι x))

/-- Tangential part `t V = (F V)^⊤` of `F` on ambient/normal vectors (`main.tex:281`). -/
def submT (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) :
    TangentSpace J (ι x) →L[ℝ] TangentSpace I x :=
  (tanProj gN ι hinj x).comp (S.F (ι x))

/-- Normal part `s V = (F V)^⊥` of `F` on ambient/normal vectors (`main.tex:281`). -/
def submS (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) :
    TangentSpace J (ι x) →L[ℝ] TangentSpace J (ι x) :=
  (normalProj gN ι hinj x).comp (S.F (ι x))

/-- Pointwise evaluation of `submF`. -/
@[simp]
theorem submF_apply (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u : TangentSpace I x) :
    submF gN ι hinj S x u = tanProj gN ι hinj x (S.F (ι x) (mfderiv I J ι x u)) := by
  rw [submF]; rfl

/-- Pointwise evaluation of `submH`. -/
@[simp]
theorem submH_apply (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u : TangentSpace I x) :
    submH gN ι hinj S x u = normalProj gN ι hinj x (S.F (ι x) (mfderiv I J ι x u)) := by
  rw [submH]; rfl

/-- Pointwise evaluation of `submT`. -/
@[simp]
theorem submT_apply (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (v : TangentSpace J (ι x)) :
    submT gN ι hinj S x v = tanProj gN ι hinj x (S.F (ι x) v) := by
  rw [submT]; rfl

/-- Pointwise evaluation of `submS`. -/
@[simp]
theorem submS_apply (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (v : TangentSpace J (ι x)) :
    submS gN ι hinj S x v = normalProj gN ι hinj x (S.F (ι x) v) := by
  rw [submS]; rfl

/-- `h u` is always a normal vector. -/
theorem isNormalVector_submH
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u : TangentSpace I x) :
    IsNormalVector gN ι x (submH gN ι hinj S x u) := by
  rw [submH_apply]; exact isNormalVector_normalProj gN ι hinj x _

/-- `s v` is always a normal vector. -/
theorem isNormalVector_submS
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (v : TangentSpace J (ι x)) :
    IsNormalVector gN ι x (submS gN ι hinj S x v) := by
  rw [submS_apply]; exact isNormalVector_normalProj gN ι hinj x _

/-- `tanProj (h u) = 0`. -/
theorem tanProj_submH
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u : TangentSpace I x) :
    tanProj gN ι hinj x (submH gN ι hinj S x u) = 0 :=
  (isNormalVector_submH gN ι hinj S x u).tanProj_eq_zero

/-- `tanProj (s v) = 0`. -/
theorem tanProj_submS
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (v : TangentSpace J (ι x)) :
    tanProj gN ι hinj x (submS gN ι hinj S x v) = 0 :=
  (isNormalVector_submS gN ι hinj S x v).tanProj_eq_zero

/-- Tangent decomposition `F(dι u) = dι(f u) + h u` (`main.tex:277`). -/
theorem F_mfderiv_eq_submF_add_submH
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u : TangentSpace I x) :
    S.F (ι x) (mfderiv I J ι x u) =
      mfderiv I J ι x (submF gN ι hinj S x u) + submH gN ι hinj S x u := by
  rw [submF_apply, submH_apply, mfderiv_tanProj_add_normalProj]

/-- Ambient decomposition `F v = dι(t v) + s v` (`main.tex:281`). -/
theorem F_eq_submT_add_submS
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (v : TangentSpace J (ι x)) :
    S.F (ι x) v = mfderiv I J ι x (submT gN ι hinj S x v) + submS gN ι hinj S x v := by
  rw [submT_apply, submS_apply, mfderiv_tanProj_add_normalProj]

/-- Biduality `(f*)* = f` (`main.tex:285`). -/
theorem submF_dual_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    submF gN ι hinj S.dual.dual = submF gN ι hinj S := by
  rw [S.dual_dual]

/-- Biduality `(h*)* = h` (`main.tex:285`). -/
theorem submH_dual_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    submH gN ι hinj S.dual.dual = submH gN ι hinj S := by
  rw [S.dual_dual]

/-- Biduality `(t*)* = t` (`main.tex:285`). -/
theorem submT_dual_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    submT gN ι hinj S.dual.dual = submT gN ι hinj S := by
  rw [S.dual_dual]

/-- Biduality `(s*)* = s` (`main.tex:285`). -/
theorem submS_dual_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    submS gN ι hinj S.dual.dual = submS gN ι hinj S := by
  rw [S.dual_dual]

/-! ### 2. Smoothness and Differentiability of `(f, h, t, s)` -/

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Smoothness of `x ↦ S.F (ι x)` as a bundle endomorphism of `ι *ᵖ TN`. -/
theorem contMDiff_pullback_F
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N →L[ℝ] E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_N →L[ℝ] E_N)
        (E := fun y : M ↦ ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ]
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x (S.F (ι x))) :=
  (Bundle.Pullback.contMDiff_hom_section_iff ι ι.contMDiff (fun x ↦ S.F (ι x))).2
    (S.contMDiff_F.comp ι.contMDiff)

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Smoothness of `y ↦ S.F (ι y) (W y)` for smooth sections `W` of `ι *ᵖ TN`. -/
theorem contMDiff_pullback_F_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN)
    {W : Π y : M, TangentSpace J (ι y)}
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun y : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun y : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (S.F (ι y) (W y))) := by
  have hWlift : ContMDiff I (J.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (E := TangentSpace J) (ι y) (W y)) :=
    (Bundle.Pullback.contMDiff_lift ι ι.contMDiff).comp hW
  have hFW : ContMDiff I (J.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (E := TangentSpace J) (ι y) (S.F (ι y) (W y))) :=
    fun x ↦ ((S.contMDiff_F (ι x)).comp x ι.contMDiff.contMDiffAt).clm_bundle_apply
      (hWlift x)
  exact (Bundle.Pullback.contMDiff_iff ι ι.contMDiff).2 ⟨contMDiff_id, hFW⟩

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Applying `x ↦ S.F (ι x)` preserves differentiability of pullback sections at `x`. -/
theorem mdifferentiableAt_pullback_F_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN)
    {W : Π y : M, TangentSpace J (ι y)} {x : M}
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (S.F (ι y) (W y))) x := by
  let W' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := W
  let FW : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ S.F (ι y) (W y)
  have hWlift : MDiffAt
      (fun y ↦ TotalSpace.mk' E_N (E := TangentSpace J) (ι y) (W' y)) x := by
    have hsec := (mdifferentiableAt_section (IB := I) (F := E_N)
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) (s := W')).mp hW
    rw [mdifferentiableAt_totalSpace]
    exact ⟨ι.contMDiff.mdifferentiable (by simp) x, hsec⟩
  have hF : MDiffAt (fun y ↦ TotalSpace.mk' (E_N →L[ℝ] E_N)
      (E := fun z ↦ TangentSpace J z →L[ℝ] TangentSpace J z) (ι y) (S.F (ι y))) x :=
    ((S.contMDiff_F (ι x)).comp x ι.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hFWlift : MDiffAt
      (fun y ↦ TotalSpace.mk' E_N (E := TangentSpace J) (ι y) (FW y)) x :=
    hF.clm_bundle_apply (b := ι) hWlift
  have hsec : MDiffAt
      (fun y ↦ ((trivializationAt E_N (TangentSpace J) (ι x)) ⟨ι y, FW y⟩).2) x :=
    ((mdifferentiableAt_totalSpace ..).mp hFWlift).2
  exact (mdifferentiableAt_section (IB := I) (F := E_N)
    (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) (s := FW)).2 hsec

section SmoothDecomp

variable [T2Space M]

/-- Smoothness of `submF` as a section of `End(TM)`. -/
theorem contMDiff_submF
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (submF gN ι hinj S x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
    (G := E_M) (W := TangentSpace I) (submF gN ι hinj S)).2 fun _ hY ↦
    contMDiff_tanProj_apply gN ι hinj
      (contMDiff_pullback_F_apply gN ι S (contMDiff_mfderiv_comp_section ι hY))

/-- Smoothness of `submH` as a bundle homomorphism `TM →L ι *ᵖ TN`. -/
theorem contMDiff_submH
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] E_N)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ]
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x
        (submH gN ι hinj S x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
    (G := E_N) (W := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (submH gN ι hinj S)).2 fun _ hY ↦
    contMDiff_normalProj_apply gN ι hinj
      (contMDiff_pullback_F_apply gN ι S (contMDiff_mfderiv_comp_section ι hY))

/-- Smoothness of `submT` as a bundle homomorphism `ι *ᵖ TN →L TM`. -/
theorem contMDiff_submT
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N →L[ℝ] E_M)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_N →L[ℝ] E_M)
        (E := fun y : M ↦ ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ]
          TangentSpace I y) x
        (submT gN ι hinj S x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_N)
    (V := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (G := E_M) (W := TangentSpace I) (submT gN ι hinj S)).2 fun _ hW ↦
    contMDiff_tanProj_apply gN ι hinj (contMDiff_pullback_F_apply gN ι S hW)

/-- Smoothness of `submS` as a bundle endomorphism `ι *ᵖ TN →L ι *ᵖ TN`. -/
theorem contMDiff_submS
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    ContMDiff I (I.prod 𝓘(ℝ, E_N →L[ℝ] E_N)) ∞
      (fun x : M ↦ TotalSpace.mk' (E_N →L[ℝ] E_N)
        (E := fun y : M ↦ ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ]
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x
        (submS gN ι hinj S x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_N)
    (V := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (G := E_N) (W := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
    (submS gN ι hinj S)).2 fun _ hW ↦
    contMDiff_normalProj_apply gN ι hinj (contMDiff_pullback_F_apply gN ι S hW)

/-- Differentiability of `y ↦ (W y)^⊤` at `x`. -/
theorem mdifferentiableAt_tanProj_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {W : Π y : M, TangentSpace J (ι y)} {x : M}
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x) :
    MDiffAt (T% fun y ↦ tanProj gN ι hinj y (W y)) x :=
  ((contMDiff_tanProj gN ι hinj x).mdifferentiableAt (by simp)).clm_bundle_apply
    (E₁ := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) (E₂ := TangentSpace I) hW

/-- Differentiability of `y ↦ (W y)^⊥` at `x`. -/
theorem mdifferentiableAt_normalProj_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {W : Π y : M, TangentSpace J (ι y)} {x : M}
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (normalProj gN ι hinj y (W y))) x := by
  let W' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := W
  let dT : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (tanProj gN ι hinj y (W y))
  have hdT : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (dT y)) x :=
    mdifferentiableAt_mfderiv_comp ι (mdifferentiableAt_tanProj_apply gN ι hinj hW)
  exact (mdifferentiableAt_sub_section (s := W') (t := dT) hW hdT).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ congrArg
      (TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
      (normalProj_apply gN ι hinj y (W y)))

/-- Differentiability of `y ↦ f_y(Y y)` at `x`. -/
theorem mdifferentiableAt_submF_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% fun y ↦ submF gN ι hinj S y (Y y)) x :=
  ((contMDiff_submF gN ι hinj S x).mdifferentiableAt (by simp)).clm_bundle_apply hY

/-- Differentiability of `y ↦ h_y(Y y)` at `x`. -/
theorem mdifferentiableAt_submH_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (submH gN ι hinj S y (Y y))) x :=
  mdifferentiableAt_normalProj_apply gN ι hinj
    (mdifferentiableAt_pullback_F_apply gN ι S (mdifferentiableAt_mfderiv_comp ι hY))

/-- Differentiability of `y ↦ t_y(V y)` at `x`. -/
theorem mdifferentiableAt_submT_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN)
    {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x) :
    MDiffAt (T% fun y ↦ submT gN ι hinj S y (V y)) x :=
  mdifferentiableAt_tanProj_apply gN ι hinj (mdifferentiableAt_pullback_F_apply gN ι S hV)

/-- Differentiability of `y ↦ s_y(V y)` at `x`. -/
theorem mdifferentiableAt_submS_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN)
    {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (submS gN ι hinj S y (V y))) x :=
  mdifferentiableAt_normalProj_apply gN ι hinj (mdifferentiableAt_pullback_F_apply gN ι S hV)

/-- Every normal vector `v ∈ (T_x M)^⊥` extends to a global smooth normal section along `ι`. -/
theorem exists_contMDiff_normal_section_eq [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {x : M} {v : TangentSpace J (ι x)} (hv : IsNormalVector gN ι x v) :
    ∃ V : Π y : M, TangentSpace J (ι y),
      ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) ∧
      (∀ y, IsNormalVector gN ι y (V y)) ∧ V x = v := by
  obtain ⟨σ, hσ, hσx⟩ := FiberBundle.exists_contMDiff_section_eq J E_N ∞ v
  have hσ_pb : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (σ (ι y))) := by
    rw [Bundle.Pullback.contMDiff_iff ι ι.contMDiff]
    exact ⟨contMDiff_id, hσ.comp ι.contMDiff⟩
  refine ⟨fun y ↦ normalProj gN ι hinj y (σ (ι y)),
    contMDiff_normalProj_apply gN ι hinj hσ_pb,
    fun y ↦ isNormalVector_normalProj gN ι hinj y _, ?_⟩
  change normalProj gN ι hinj x (σ (ι x)) = v
  rw [hσx, hv.normalProj_eq_self]

end SmoothDecomp

/-! ### 3. Algebraic and Metric Identities for `(f, h, t, s)` -/

private theorem submF_submT_eq_tanProj_of_F_sq
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (v : TangentSpace J (ι x)) :
    submF gN ι hinj S x (submT gN ι hinj S x v) + submT gN ι hinj S x (submS gN ι hinj S x v) =
      tanProj gN ι hinj x v := by
  have h1 : S.F (ι x) (S.F (ι x) v) =
      S.F (ι x) (mfderiv I J ι x (submT gN ι hinj S x v)) + S.F (ι x) (submS gN ι hinj S x v) := by
    rw [F_eq_submT_add_submS gN ι hinj S x v, map_add]
  have h2 := congrArg (tanProj gN ι hinj x) h1
  rw [S.F_sq, map_add, ← submF_apply, ← submT_apply] at h2
  exact h2.symm

private theorem submH_submT_add_submS_sq_eq_normalProj
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (v : TangentSpace J (ι x)) :
    submH gN ι hinj S x (submT gN ι hinj S x v) + submS gN ι hinj S x (submS gN ι hinj S x v) =
      normalProj gN ι hinj x v := by
  have h1 : S.F (ι x) (S.F (ι x) v) =
      S.F (ι x) (mfderiv I J ι x (submT gN ι hinj S x v)) + S.F (ι x) (submS gN ι hinj S x v) := by
    rw [F_eq_submT_add_submS gN ι hinj S x v, map_add]
  have h2 := congrArg (normalProj gN ι hinj x) h1
  rw [S.F_sq, map_add, ← submH_apply, ← submS_apply] at h2
  exact h2.symm

/-- `f^2 X = X - t (h X)` (`main.tex:288`). -/
theorem submF_sq_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u : TangentSpace I x) :
    submF gN ι hinj S x (submF gN ι hinj S x u) =
      u - submT gN ι hinj S x (submH gN ι hinj S x u) := by
  have h := submF_submT_eq_tanProj_of_F_sq gN ι hinj S x (mfderiv I J ι x u)
  rw [tanProj_mfderiv, submT_apply, ← submF_apply, submS_apply, ← submH_apply] at h
  exact eq_sub_of_add_eq h

/-- `h(f X) + s(h X) = 0` (`main.tex:288`). -/
theorem submH_submF_add_submS_submH
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u : TangentSpace I x) :
    submH gN ι hinj S x (submF gN ι hinj S x u) +
        submS gN ι hinj S x (submH gN ι hinj S x u) = 0 := by
  have h := submH_submT_add_submS_sq_eq_normalProj gN ι hinj S x (mfderiv I J ι x u)
  rw [normalProj_mfderiv, submT_apply, ← submF_apply] at h
  conv_lhs at h =>
    arg 2
    arg 2
    rw [submS_apply, ← submH_apply]
  exact h

/-- `f(t V) + t(s V) = 0` for `V` normal (`main.tex:288`). -/
theorem submF_submT_add_submT_submS
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) {x : M} {v : TangentSpace J (ι x)}
    (hv : IsNormalVector gN ι x v) :
    submF gN ι hinj S x (submT gN ι hinj S x v) +
        submT gN ι hinj S x (submS gN ι hinj S x v) = 0 := by
  have h := submF_submT_eq_tanProj_of_F_sq gN ι hinj S x v
  rwa [hv.tanProj_eq_zero] at h

/-- `s^2 V = V - h(t V)` for `V` normal (`main.tex:288`). -/
theorem submS_sq_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) {x : M} {v : TangentSpace J (ι x)}
    (hv : IsNormalVector gN ι x v) :
    submS gN ι hinj S x (submS gN ι hinj S x v) =
      v - submH gN ι hinj S x (submT gN ι hinj S x v) := by
  have h := submH_submT_add_submS_sq_eq_normalProj gN ι hinj S x v
  rw [hv.normalProj_eq_self] at h
  exact eq_sub_of_add_eq' h

/-- Adjointness `g(f X, Y) = g(X, f* Y)` (`main.tex:297`). -/
theorem inner_submF_left
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u w : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x (submF gN ι hinj S x u) w =
      (inducedMetric gN ι hinj).inner x u (submF gN ι hinj S.dual x w) := by
  rw [submF_apply, inner_inducedMetric_tanProj_left, S.inner_F_eq, submF_apply,
    inner_inducedMetric_tanProj_right, S.dual_F]

/-- Metric compatibility `g(f X, f* Y) = g(X, Y) - g~(h X, h* Y)` (`main.tex:297`). -/
theorem inner_submF_submF_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u w : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x (submF gN ι hinj S x u) (submF gN ι hinj S.dual x w) =
      (inducedMetric gN ι hinj).inner x u w -
        gN.inner (ι x) (submH gN ι hinj S x u) (submH gN ι hinj S.dual x w) := by
  have hF := S.inner_F_FStar (ι x) (mfderiv I J ι x u) (mfderiv I J ι x w)
  rw [← inducedMetric_inner gN ι hinj, F_mfderiv_eq_submF_add_submH gN ι hinj S x u] at hF
  have hdual : S.FStar (ι x) (mfderiv I J ι x w) =
      mfderiv I J ι x (submF gN ι hinj S.dual x w) + submH gN ι hinj S.dual x w := by
    rw [← S.dual_F]
    exact F_mfderiv_eq_submF_add_submH gN ι hinj S.dual x w
  rw [hdual] at hF
  simp only [map_add, add_apply] at hF
  rw [← inducedMetric_inner gN ι hinj,
    (isNormalVector_submH gN ι hinj S.dual x w).inner_mfderiv_eq_zero,
    gN.symm (ι x) (submH gN ι hinj S x u) (mfderiv I J ι x _),
    (isNormalVector_submH gN ι hinj S x u).inner_mfderiv_eq_zero] at hF
  linarith

/-- Pairing `g~(h X, V) = g(X, t* V)` for `V` normal (`main.tex:298`). -/
theorem inner_submH_left
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) {x : M} (u : TangentSpace I x)
    {v : TangentSpace J (ι x)} (hv : IsNormalVector gN ι x v) :
    gN.inner (ι x) (submH gN ι hinj S x u) v =
      (inducedMetric gN ι hinj).inner x u (submT gN ι hinj S.dual x v) := by
  rw [submH_apply, ← inner_normalProj_right, hv.normalProj_eq_self, S.inner_F_eq,
    submT_apply, S.dual_F, inner_inducedMetric_tanProj_right]

/-- Pairing `g~(h* X, V) = g(X, t V)` for `V` normal (`main.tex:298`). -/
theorem inner_submH_dual_left
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) {x : M} (u : TangentSpace I x)
    {v : TangentSpace J (ι x)} (hv : IsNormalVector gN ι x v) :
    gN.inner (ι x) (submH gN ι hinj S.dual x u) v =
      (inducedMetric gN ι hinj).inner x u (submT gN ι hinj S x v) := by
  simpa only [submT_dual_dual] using inner_submH_left gN ι hinj S.dual u hv

/-- Pairing `g~(s U, V) = g~(U, s* V)` for `U, V` normal (`main.tex:299`). -/
theorem inner_submS_left
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) {x : M} {u v : TangentSpace J (ι x)}
    (hu : IsNormalVector gN ι x u) (hv : IsNormalVector gN ι x v) :
    gN.inner (ι x) (submS gN ι hinj S x u) v =
      gN.inner (ι x) u (submS gN ι hinj S.dual x v) := by
  rw [submS_apply, ← inner_normalProj_right, hv.normalProj_eq_self, S.inner_F_eq,
    submS_apply, S.dual_F, inner_normalProj_right, hu.normalProj_eq_self]

/-- Metric identity `g~(s U, s* V) = g~(U, V) - g(t U, t* V)` for `U, V` normal
(`main.tex:299`). -/
theorem inner_submS_submS_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) {x : M} {u v : TangentSpace J (ι x)}
    (hu : IsNormalVector gN ι x u) (hv : IsNormalVector gN ι x v) :
    gN.inner (ι x) (submS gN ι hinj S x u) (submS gN ι hinj S.dual x v) =
      gN.inner (ι x) u v -
        (inducedMetric gN ι hinj).inner x (submT gN ι hinj S x u) (submT gN ι hinj S.dual x v) := by
  have _ := hu
  have _ := hv
  have hF := S.inner_F_FStar (ι x) u v
  have h1 : S.F (ι x) u = mfderiv I J ι x (submT gN ι hinj S x u) + submS gN ι hinj S x u :=
    F_eq_submT_add_submS gN ι hinj S x u
  have h2 : S.FStar (ι x) v =
      mfderiv I J ι x (submT gN ι hinj S.dual x v) + submS gN ι hinj S.dual x v := by
    rw [← S.dual_F]
    exact F_eq_submT_add_submS gN ι hinj S.dual x v
  rw [h1, h2] at hF
  simp only [map_add, add_apply] at hF
  rw [← inducedMetric_inner gN ι hinj,
    (isNormalVector_submS gN ι hinj S.dual x v).inner_mfderiv_eq_zero,
    gN.symm (ι x) (submS gN ι hinj S x u) (mfderiv I J ι x _),
    (isNormalVector_submS gN ι hinj S x u).inner_mfderiv_eq_zero] at hF
  linarith

/-! ### 4. Vanishing Equivalences, `Takano:lemma:5`, and Invariance -/

/-- `f = 0 ↔ f* = 0` at `p` (`main.tex:301`). -/
theorem submF_eq_zero_iff_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    submF gN ι hinj S p = 0 ↔ submF gN ι hinj S.dual p = 0 := by
  suffices ∀ S' : AlmostProductLikeStructure J N gN,
      submF gN ι hinj S' p = 0 → submF gN ι hinj S'.dual p = 0 from
    ⟨this S, fun h ↦ by simpa only [submF_dual_dual] using this S.dual h⟩
  intro S' hS'
  ext u
  rw [zero_apply, ← sub_eq_zero, sub_zero]
  refine ((inducedMetric gN ι hinj).toNondegenerateMetric.nondegenerate p).2 _ fun w ↦ ?_
  change ((inducedMetric gN ι hinj).toNondegenerateMetric p) w (submF gN ι hinj S'.dual p u) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, ← inner_submF_left, hS',
    zero_apply, map_zero, zero_apply]

/-- `s|_(TM)^⊥ = 0 ↔ s*|_(TM)^⊥ = 0` at `p` (`main.tex:301`). -/
theorem submS_normal_eq_zero_iff_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v → submS gN ι hinj S p v = 0) ↔
      ∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v → submS gN ι hinj S.dual p v = 0 := by
  suffices ∀ S' : AlmostProductLikeStructure J N gN,
      (∀ v, IsNormalVector gN ι p v → submS gN ι hinj S' p v = 0) →
      ∀ v, IsNormalVector gN ι p v → submS gN ι hinj S'.dual p v = 0 from
    ⟨this S, fun h ↦ by simpa only [submS_dual_dual] using this S.dual h⟩
  intro S' hS' v hv
  let u := submS gN ι hinj S'.dual p v
  have hu : IsNormalVector gN ι p u := isNormalVector_submS gN ι hinj S'.dual p v
  by_contra hne
  have hpos := gN.pos (ι p) u hne
  rw [← inner_submS_left gN ι hinj S' hu hv, hS' u hu, map_zero, zero_apply] at hpos
  exact hpos.false

/-- `h = 0 ↔ t*|_(TM)^⊥ = 0` at `p` (`main.tex:301`). -/
theorem submH_eq_zero_iff_submT_dual_normal_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    submH gN ι hinj S p = 0 ↔
      ∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v → submT gN ι hinj S.dual p v = 0 := by
  constructor
  · intro hS v hv
    by_contra hne
    have hpos := (inducedMetric gN ι hinj).pos p _ hne
    rw [← inner_submH_left gN ι hinj S _ hv, hS, zero_apply, map_zero, zero_apply] at hpos
    exact hpos.false
  · intro hT
    ext u
    rw [zero_apply]
    have hu := isNormalVector_submH gN ι hinj S p u
    by_contra hne
    have hpos := gN.pos (ι p) _ hne
    rw [inner_submH_left gN ι hinj S u hu, hT _ hu, map_zero] at hpos
    exact hpos.false

/-- `t|_(TM)^⊥ = 0 ↔ h* = 0` at `p` (`main.tex:301`). -/
theorem submT_normal_eq_zero_iff_submH_dual_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v → submT gN ι hinj S p v = 0) ↔
      submH gN ι hinj S.dual p = 0 := by
  simpa only [submT_dual_dual] using
    (submH_eq_zero_iff_submT_dual_normal_eq_zero gN ι hinj S.dual p).symm

/-- Pointwise characterization `F(T_p M) ⊂ T_p M ↔ h_p = 0`. -/
theorem forall_F_mfderiv_mem_tangent_iff_submH_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ u : TangentSpace I p, ∃ u' : TangentSpace I p,
        S.F (ι p) (mfderiv I J ι p u) = mfderiv I J ι p u') ↔
      submH gN ι hinj S p = 0 := by
  constructor
  · intro h
    ext u
    obtain ⟨u', hu'⟩ := h u
    rw [zero_apply, submH_apply, hu', normalProj_mfderiv]
  · intro h u
    refine ⟨submF gN ι hinj S p u, ?_⟩
    rw [F_mfderiv_eq_submF_add_submH, h, zero_apply, add_zero]

/-- Pointwise characterization `F(T_p M) ⊂ (T_p M)^⊥ ↔ f_p = 0`. -/
theorem forall_F_mfderiv_isNormal_iff_submF_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ u : TangentSpace I p, IsNormalVector gN ι p (S.F (ι p) (mfderiv I J ι p u))) ↔
      submF gN ι hinj S p = 0 := by
  constructor
  · intro h
    ext u
    rw [zero_apply, submF_apply]
    exact (h u).tanProj_eq_zero
  · intro h u
    have heq : S.F (ι p) (mfderiv I J ι p u) = submH gN ι hinj S p u := by
      rw [F_mfderiv_eq_submF_add_submH, h, zero_apply, map_zero, zero_add]
    rw [heq]
    exact isNormalVector_submH gN ι hinj S p u

/-- Pointwise characterization `F((T_p M)^⊥) ⊂ T_p M ↔ s_p|_(TM)^⊥ = 0`. -/
theorem forall_F_normal_mem_tangent_iff_submS_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v →
        ∃ u' : TangentSpace I p, S.F (ι p) v = mfderiv I J ι p u') ↔
      ∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v → submS gN ι hinj S p v = 0 := by
  constructor
  · intro h v hv
    obtain ⟨u', hu'⟩ := h v hv
    rw [submS_apply, hu', normalProj_mfderiv]
  · intro h v hv
    refine ⟨submT gN ι hinj S p v, ?_⟩
    rw [F_eq_submT_add_submS, h v hv, add_zero]

/-- Pointwise characterization `F((T_p M)^⊥) ⊂ (T_p M)^⊥ ↔ t_p|_(TM)^⊥ = 0`. -/
theorem forall_F_normal_isNormal_iff_submT_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v →
        IsNormalVector gN ι p (S.F (ι p) v)) ↔
      ∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v → submT gN ι hinj S p v = 0 := by
  constructor
  · intro h v hv
    rw [submT_apply]
    exact (h v hv).tanProj_eq_zero
  · intro h v hv
    have heq : S.F (ι p) v = submS gN ι hinj S p v := by
      rw [F_eq_submT_add_submS, h v hv, map_zero, zero_add]
    rw [heq]
    exact isNormalVector_submS gN ι hinj S p v

/-- `Takano:lemma:5` part (1) (`main.tex:306`):
`F(T_p M) ⊂ T_p M ↔ F*((T_p M)^⊥) ⊂ (T_p M)^⊥`. -/
theorem lemma_5_1
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ u : TangentSpace I p, ∃ u' : TangentSpace I p,
        S.F (ι p) (mfderiv I J ι p u) = mfderiv I J ι p u') ↔
      ∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v →
        IsNormalVector gN ι p (S.FStar (ι p) v) := by
  rw [forall_F_mfderiv_mem_tangent_iff_submH_eq_zero gN ι hinj,
    submH_eq_zero_iff_submT_dual_normal_eq_zero gN ι hinj,
    ← S.dual_F, ← forall_F_normal_isNormal_iff_submT_eq_zero gN ι hinj S.dual p, S.dual_F]

/-- `Takano:lemma:5` part (2) (`main.tex:308`):
`F(T_p M) ⊂ (T_p M)^⊥ ↔ F*(T_p M) ⊂ (T_p M)^⊥`. -/
theorem lemma_5_2
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ u : TangentSpace I p, IsNormalVector gN ι p (S.F (ι p) (mfderiv I J ι p u))) ↔
      ∀ u : TangentSpace I p, IsNormalVector gN ι p (S.FStar (ι p) (mfderiv I J ι p u)) := by
  rw [forall_F_mfderiv_isNormal_iff_submF_eq_zero gN ι hinj, submF_eq_zero_iff_dual,
    ← S.dual_F, ← forall_F_mfderiv_isNormal_iff_submF_eq_zero gN ι hinj S.dual p, S.dual_F]

/-- `Takano:lemma:5` part (3) (`main.tex:310`):
`F((T_p M)^⊥) ⊂ T_p M ↔ F*((T_p M)^⊥) ⊂ T_p M`. -/
theorem lemma_5_3
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v →
        ∃ u' : TangentSpace I p, S.F (ι p) v = mfderiv I J ι p u') ↔
      ∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v →
        ∃ u' : TangentSpace I p, S.FStar (ι p) v = mfderiv I J ι p u' := by
  rw [forall_F_normal_mem_tangent_iff_submS_eq_zero gN ι hinj, submS_normal_eq_zero_iff_dual,
    ← S.dual_F, ← forall_F_normal_mem_tangent_iff_submS_eq_zero gN ι hinj S.dual p, S.dual_F]

/-- `Takano:lemma:5` part (4) (`main.tex:312`):
`F((T_p M)^⊥) ⊂ (T_p M)^⊥ ↔ F*(T_p M) ⊂ T_p M`. -/
theorem lemma_5_4
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) (p : M) :
    (∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v →
        IsNormalVector gN ι p (S.F (ι p) v)) ↔
      ∀ u : TangentSpace I p, ∃ u' : TangentSpace I p,
        S.FStar (ι p) (mfderiv I J ι p u) = mfderiv I J ι p u' := by
  have h := (lemma_5_1 gN ι hinj S.dual p).symm
  rwa [S.dual_F, S.dual_FStar] at h

/-- `F`-invariance of an immersed submanifold (`main.tex:316`):
`F(T_p M) ⊂ T_p M` at every `p : M`. -/
def IsFInvariant
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN) : Prop :=
  ∀ (p : M) (u : TangentSpace I p), ∃ u' : TangentSpace I p,
    S.F (ι p) (mfderiv I J ι p u) = mfderiv I J ι p u'

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Definitional unfolding of `IsFInvariant`. -/
theorem isFInvariant_def
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN) :
    IsFInvariant gN ι S ↔
      ∀ (p : M) (u : TangentSpace I p), ∃ u' : TangentSpace I p,
        S.F (ι p) (mfderiv I J ι p u) = mfderiv I J ι p u' := by
  rw [IsFInvariant]

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Characterization of `IsFInvariant`. -/
@[simp]
theorem isFInvariant_iff
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN) :
    IsFInvariant gN ι S ↔
      ∀ (p : M) (u : TangentSpace I p), ∃ u' : TangentSpace I p,
        S.F (ι p) (mfderiv I J ι p u) = mfderiv I J ι p u' :=
  isFInvariant_def gN ι S

/-- `F`-invariance holds iff `h = 0` everywhere (`main.tex:317`). -/
theorem isFInvariant_iff_submH_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    IsFInvariant gN ι S ↔ ∀ p : M, submH gN ι hinj S p = 0 := by
  rw [IsFInvariant]
  exact forall_congr' fun p ↦ forall_F_mfderiv_mem_tangent_iff_submH_eq_zero gN ι hinj S p

/-- `F`-invariance holds iff `t* = 0` on normal vectors everywhere (`main.tex:317`). -/
theorem isFInvariant_iff_submT_dual_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    IsFInvariant gN ι S ↔
      ∀ (p : M) (v : TangentSpace J (ι p)), IsNormalVector gN ι p v →
        submT gN ι hinj S.dual p v = 0 := by
  rw [isFInvariant_iff_submH_eq_zero gN ι hinj]
  exact forall_congr' fun p ↦ submH_eq_zero_iff_submT_dual_normal_eq_zero gN ι hinj S p

/-- `F`-anti-invariance of an immersed submanifold (`main.tex:651`):
`F(T_p M) ⊂ (T_p M)^⊥` at every `p : M`. -/
def IsFAntiInvariant
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN) : Prop :=
  ∀ (p : M) (u : TangentSpace I p), IsNormalVector gN ι p (S.F (ι p) (mfderiv I J ι p u))

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Definitional unfolding of `IsFAntiInvariant`. -/
theorem isFAntiInvariant_def
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN) :
    IsFAntiInvariant gN ι S ↔
      ∀ (p : M) (u : TangentSpace I p),
        IsNormalVector gN ι p (S.F (ι p) (mfderiv I J ι p u)) := by
  rw [IsFAntiInvariant]

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N] in
/-- Characterization of `IsFAntiInvariant`. -/
@[simp]
theorem isFAntiInvariant_iff
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN) :
    IsFAntiInvariant gN ι S ↔
      ∀ (p : M) (u : TangentSpace I p),
        IsNormalVector gN ι p (S.F (ι p) (mfderiv I J ι p u)) :=
  isFAntiInvariant_def gN ι S

/-- `F`-anti-invariance holds iff `f = 0` everywhere. -/
theorem isFAntiInvariant_iff_submF_eq_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    IsFAntiInvariant gN ι S ↔ ∀ p : M, submF gN ι hinj S p = 0 := by
  rw [IsFAntiInvariant]
  exact forall_congr' fun p ↦ forall_F_mfderiv_isNormal_iff_submF_eq_zero gN ι hinj S p

/-- `M` is `F`-anti-invariant iff `M` is `F*`-anti-invariant (`Takano:lemma:5` part (2)). -/
theorem isFAntiInvariant_iff_dual
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (S : AlmostProductLikeStructure J N gN) :
    IsFAntiInvariant gN ι S ↔ IsFAntiInvariant gN ι S.dual := by
  rw [IsFAntiInvariant, IsFAntiInvariant]
  refine forall_congr' fun p ↦ ?_
  rw [lemma_5_2 gN ι hinj S p, S.dual_F]

/-! ### 5. Covariant Derivatives of `(f, h, t, s)` and Duality Pairings -/

private theorem normalCov_zero
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (x : M) (u : TangentSpace I x) :
    normalCov gN ι hinj covN (0 : Π y : M, TangentSpace J (ι y)) x u = 0 := by
  let z : Π y : M, TangentSpace J (ι y) := 0
  have hz : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (z y)) x :=
    ((contMDiff_zeroSection (IB := I) (n := 1) ℝ
      ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x).mdifferentiableAt
        one_ne_zero).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h := normalCov_add gN ι hinj covN hz hz u
  have h00 : z + z = z := zero_add z
  change normalCov gN ι hinj covN (z + z) x u =
    normalCov gN ι hinj covN z x u + normalCov gN ι hinj covN z x u at h
  rw [h00] at h
  have h' : normalCov gN ι hinj covN z x u + 0 =
      normalCov gN ι hinj covN z x u + normalCov gN ι hinj covN z x u := (add_zero _).trans h
  exact (add_left_cancel h').symm

private theorem normalCov_sum {ι' : Type*} (s : Finset ι')
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {V : ι' → Π y : M, TangentSpace J (ι y)} {x : M}
    (hV : ∀ i ∈ s, MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V i y)) x)
    (u : TangentSpace I x) :
    normalCov gN ι hinj covN (∑ i ∈ s, V i) x u =
      ∑ i ∈ s, normalCov gN ι hinj covN (V i) x u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normalCov_zero]
  | @insert a s ha ih =>
    let V' : ι' → Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
    have ha' : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V a y)) x :=
      hV a (Finset.mem_insert_self a s)
    have hs' : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y ((∑ i ∈ s, V i) y)) x := by
      refine (MDifferentiableAt.sum_section (s := s) (t := V')
        fun i hi ↦ hV i (Finset.mem_insert_of_mem hi)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Finset.sum_apply]; rfl
    rw [Finset.sum_insert ha, normalCov_add gN ι hinj covN ha' hs' u,
      Finset.sum_insert ha, ih fun i hi ↦ hV i (Finset.mem_insert_of_mem hi)]

/-- Covariant derivative `(∇_X f) Y = ∇_X(f Y) - f(∇_X Y)` (`main.tex:403`). -/
def covDerivF (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (inducedCov gN ι hinj covN).hom (inducedCov gN ι hinj covN) (submF gN ι hinj S) x

/-- Pointwise evaluation of `covDerivF` on any differentiable vector field `Y`. -/
theorem covDerivF_apply [T2Space M]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    covDerivF gN ι hinj covN S x u (Y x) =
      inducedCov gN ι hinj covN (fun y ↦ submF gN ι hinj S y (Y y)) x u -
        submF gN ι hinj S x (inducedCov gN ι hinj covN Y x u) := by
  rw [covDerivF]
  exact (inducedCov gN ι hinj covN).hom_apply (inducedCov gN ι hinj covN)
    ((contMDiff_submF gN ι hinj S x).mdifferentiableAt (by simp)) hY u

private theorem covDerivH_aux [T2Space M]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    let e := trivializationAt E_M (TangentSpace I) x
    let b := Module.finBasis ℝ E_M
    normalCov gN ι hinj covN (fun y ↦ submH gN ι hinj S y (Y y)) x u -
        submH gN ι hinj S x (inducedCov gN ι hinj covN Y x u) =
      ∑ i : Fin (Module.finrank ℝ E_M),
        b.coord i (e.continuousLinearMapAt ℝ x (Y x)) •
          (normalCov gN ι hinj covN
              (fun y ↦ submH gN ι hinj S y (e.localFrame b i y)) x u -
            submH gN ι hinj S x (inducedCov gN ι hinj covN (e.localFrame b i) x u)) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_M (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E_M (TangentSpace I) x
  let b := Module.finBasis ℝ E_M
  let covM := inducedCov gN ι hinj covN
  have hxM : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I) x
  let fr (i : Fin (Module.finrank ℝ E_M)) : Π y : M, TangentSpace I y := e.localFrame b i
  have hfr (i : Fin (Module.finrank ℝ E_M)) : MDiffAt (T% (fr i)) x :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hxM)
  let c (i : Fin (Module.finrank ℝ E_M)) (y : M) : ℝ :=
    b.coord i (e.continuousLinearMapAt ℝ y (Y y))
  have hc (i : Fin (Module.finrank ℝ E_M)) : MDiffAt (c i) x := by
    have hclm : MDiffAt (fun y ↦ e.continuousLinearMapAt ℝ y (Y y)) x := by
      refine (((mdifferentiableAt_section (IB := I) (F := E_M)
          (s := Y)).mp hY).congr_of_eventuallyEq ?_)
      filter_upwards [e.open_baseSet.mem_nhds hxM] with y hy
      exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Y y)
    exact (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hclm
  have hY_ev : ∀ᶠ y in 𝓝 x, Y y = (∑ i, c i • fr i) y := by
    filter_upwards [e.open_baseSet.mem_nhds hxM] with y hy
    simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (Y y)
  let hfrS (i : Fin (Module.finrank ℝ E_M)) : Π y : M, TangentSpace J (ι y) :=
    fun y ↦ submH gN ι hinj S y (fr i y)
  let hfrS' (i : Fin (Module.finrank ℝ E_M)) :
      Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := hfrS i
  have hhfrS (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (hfrS' i y)) x :=
    mdifferentiableAt_submH_apply gN ι hinj S (hfr i)
  have hHY : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (submH gN ι hinj S y (Y y))) x :=
    mdifferentiableAt_submH_apply gN ι hinj S hY
  have hH_ev : (fun y ↦ submH gN ι hinj S y (Y y)) =ᶠ[𝓝 x] ∑ i, c i • hfrS i := by
    filter_upwards [hY_ev] with y hy
    have hYsum : Y y = ∑ i, c i y • fr i y := by
      rw [hy, Finset.sum_apply]; rfl
    have hRsum : (∑ i, c i • hfrS i) y = ∑ i, c i y • hfrS i y := by
      rw [Finset.sum_apply]; rfl
    change submH gN ι hinj S y (Y y) = (∑ i, c i • hfrS i) y
    rw [hYsum, map_sum, hRsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  have hHsum : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        ((∑ i, c i • hfrS i) y)) x := by
    refine (MDifferentiableAt.sum_section (s := Finset.univ) (t := fun i ↦ c i • hfrS' i)
      fun i _ ↦ (hc i).smul_section (hhfrS i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Finset.sum_apply]; rfl
  have hD : normalCov gN ι hinj covN (fun y ↦ submH gN ι hinj S y (Y y)) x u =
      ∑ i, (c i x • normalCov gN ι hinj covN (hfrS i) x u +
        mvfderiv I (c i) x u • hfrS i x) := by
    rw [normalCov_congr_of_eventuallyEq gN ι hinj covN hHY hHsum hH_ev,
      normalCov_sum Finset.univ gN ι hinj covN (V := fun i ↦ c i • hfrS i)
        (fun i _ ↦ (hc i).smul_section (hhfrS i)) u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact normalCov_smul gN ι hinj covN (hhfrS i) (hc i)
      (isNormalVector_submH gN ι hinj S x (fr i x)) u
  have hYsum : MDiffAt (T% (∑ i, c i • fr i)) x := by
    simpa only [Finset.sum_apply] using MDifferentiableAt.sum_section (s := Finset.univ)
      fun i _ ↦ (hc i).smul_section (hfr i)
  have hN1 : covM Y x u = ∑ i, covM (c i • fr i) x u := by
    have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u)
      (covM.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY hYsum Filter.univ_mem hY_ev)
    rw [TauCeti.Manifold.covariantDerivative_sum covM.isCovariantDerivativeOnUniv
      (Set.mem_univ x) fun i _ ↦ (hc i).smul_section (hfr i)] at h0
    simpa only [FunLike.coe_sum, Finset.sum_apply] using h0
  have hN2 : covM Y x u =
      ∑ i, (c i x • covM (fr i) x u + mvfderiv I (c i) x u • fr i x) := by
    rw [hN1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hleb := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u)
      (covM.isCovariantDerivativeOnUniv.leibniz (hfr i) (hc i) (Set.mem_univ x))
    simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using hleb
  rw [hD, hN2, map_sum]
  simp only [map_add, map_smul, Finset.sum_add_distrib]
  have hcancel :
      (∑ i, c i x • normalCov gN ι hinj covN (hfrS i) x u +
        ∑ i, mvfderiv I (c i) x u • hfrS i x) -
      (∑ i, c i x • submH gN ι hinj S x (covM (fr i) x u) +
        ∑ i, mvfderiv I (c i) x u • hfrS i x) =
      ∑ i, c i x • (normalCov gN ι hinj covN (hfrS i) x u -
        submH gN ι hinj S x (covM (fr i) x u)) := by
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub]
  exact hcancel

/-- Mixed covariant derivative `(\overline{D}_X h) Y = D_X(h Y) - h(∇_X Y)`
(`main.tex:403`). -/
def covDerivH [T2Space M]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace J (ι x) :=
  let eval (u v : TangentSpace I x) : TangentSpace J (ι x) :=
    normalCov gN ι hinj covN
        (fun y ↦ submH gN ι hinj S y (FiberBundle.extend E_M v y)) x u -
      submH gN ι hinj S x (inducedCov gN ι hinj covN (FiberBundle.extend E_M v) x u)
  let heval (v u : TangentSpace I x) :
      eval u v = ∑ i : Fin (Module.finrank ℝ E_M),
        (Module.finBasis ℝ E_M).coord i
          ((trivializationAt E_M (TangentSpace I) x).continuousLinearMapAt ℝ x v) •
          (normalCov gN ι hinj covN
              (fun y ↦ submH gN ι hinj S y
                ((trivializationAt E_M (TangentSpace I) x).localFrame
                  (Module.finBasis ℝ E_M) i y)) x u -
            submH gN ι hinj S x (inducedCov gN ι hinj covN
              ((trivializationAt E_M (TangentSpace I) x).localFrame
                (Module.finBasis ℝ E_M) i) x u)) := by
    have h := covDerivH_aux gN ι hinj covN S
      (FiberBundle.mdifferentiableAt_extend I E_M v) u
    simpa only [FiberBundle.extend_apply_self] using h
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ eval u v
          map_add' := fun v₁ v₂ ↦ by
            rw [heval (v₁ + v₂) u, heval v₁ u, heval v₂ u, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_add, map_add, add_smul]
          map_smul' := fun r v ↦ by
            rw [heval (r • v) u, heval v u, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, map_smul, smul_assoc]; rfl }
      map_add' := fun u₁ u₂ ↦ by
        ext v; change eval (u₁ + u₂) v = eval u₁ v + eval u₂ v
        simp only [eval, map_add]
        abel
      map_smul' := fun r u ↦ by
        ext v; change eval (r • u) v = r • eval u v
        simp only [eval, map_smul, smul_sub] }

/-- Pointwise evaluation of `covDerivH` on any differentiable vector field `Y`. -/
theorem covDerivH_apply_eq [T2Space M]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    covDerivH gN ι hinj covN S x u (Y x) =
      normalCov gN ι hinj covN (fun y ↦ submH gN ι hinj S y (Y y)) x u -
        submH gN ι hinj S x (inducedCov gN ι hinj covN Y x u) := by
  have h1 := covDerivH_aux gN ι hinj covN S hY u
  have h2 := covDerivH_aux gN ι hinj covN S
    (FiberBundle.mdifferentiableAt_extend I E_M (Y x)) u
  rw [FiberBundle.extend_apply_self] at h2
  rw [covDerivH]
  change (normalCov gN ι hinj covN
      (fun y ↦ submH gN ι hinj S y (FiberBundle.extend E_M (Y x) y)) x u -
    submH gN ι hinj S x (inducedCov gN ι hinj covN (FiberBundle.extend E_M (Y x)) x u)) = _
  rw [h2, h1]

/-- Values of `covDerivH` are always normal vectors. -/
theorem isNormalVector_covDerivH [T2Space M]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN) (x : M) (u v : TangentSpace I x) :
    IsNormalVector gN ι x (covDerivH gN ι hinj covN S x u v) := by
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E_M v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E_M v
  have hv : V x = v := FiberBundle.extend_apply_self E_M v
  rw [← hv, covDerivH_apply_eq gN ι hinj covN S hV u]
  exact (isNormalVector_normalCov gN ι hinj covN _ x u).add
    ((isNormalVector_submH gN ι hinj S x _).smul (-1 : ℝ)) |> fun h ↦ by
      simpa only [neg_one_smul, sub_eq_add_neg] using h

/-- Mixed covariant derivative `(\overline{∇}_X t) V = ∇_X(t V) - t(D_X V)` (`main.tex:404`). -/
def covDerivT (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN)
    (V : Π y : M, TangentSpace J (ι y)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  inducedCov gN ι hinj covN (fun y ↦ submT gN ι hinj S y (V y)) x -
    (submT gN ι hinj S x).comp (normalCov gN ι hinj covN V x)

/-- Pointwise evaluation of `covDerivT`. -/
@[simp]
theorem covDerivT_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN)
    (V : Π y : M, TangentSpace J (ι y)) (x : M) (u : TangentSpace I x) :
    covDerivT gN ι hinj covN S V x u =
      inducedCov gN ι hinj covN (fun y ↦ submT gN ι hinj S y (V y)) x u -
        submT gN ι hinj S x (normalCov gN ι hinj covN V x u) := by
  rw [covDerivT]; rfl

/-- Normal covariant derivative `(D_X s) V = D_X(s V) - s(D_X V)` (`main.tex:404`). -/
def covDerivS (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN)
    (V : Π y : M, TangentSpace J (ι y)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace J (ι x) :=
  normalCov gN ι hinj covN (fun y ↦ submS gN ι hinj S y (V y)) x -
    (submS gN ι hinj S x).comp (normalCov gN ι hinj covN V x)

/-- Pointwise evaluation of `covDerivS`. -/
@[simp]
theorem covDerivS_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN)
    (V : Π y : M, TangentSpace J (ι y)) (x : M) (u : TangentSpace I x) :
    covDerivS gN ι hinj covN S V x u =
      normalCov gN ι hinj covN (fun y ↦ submS gN ι hinj S y (V y)) x u -
        submS gN ι hinj S x (normalCov gN ι hinj covN V x u) := by
  rw [covDerivS]; rfl

/-- `covDerivS` always takes values in normal vectors. -/
theorem isNormalVector_covDerivS
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN)
    (V : Π y : M, TangentSpace J (ι y)) (x : M) (u : TangentSpace I x) :
    IsNormalVector gN ι x (covDerivS gN ι hinj covN S V x u) := by
  rw [covDerivS_apply]
  have h1 := isNormalVector_normalCov gN ι hinj covN (fun y ↦ submS gN ι hinj S y (V y)) x u
  have h2 := isNormalVector_submS gN ι hinj S x (normalCov gN ι hinj covN V x u)
  simpa only [neg_one_smul, sub_eq_add_neg] using h1.add (h2.smul (-1 : ℝ))

/-- Duality pairing `g((∇_Z f) X, Y) = g(X, (∇*_Z f*) Y)` (`main.tex:385`). -/
theorem inner_covDerivF_left [T2Space M]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN) (x : M)
    (z u w : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x (covDerivF gN ι hinj covN S x z u) w =
      (inducedMetric gN ι hinj).inner x u
        (covDerivF gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) S.dual x z w) := by
  let gM := inducedMetric gN ι hinj
  let covM := inducedCov gN ι hinj covN
  let covN' := gN.toNondegenerateMetric.conjugateConnection covN
  let covM' := inducedCov gN ι hinj covN'
  let U : Π y : M, TangentSpace I y := FiberBundle.extend E_M u
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E_M w
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I E_M u
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E_M w
  have hu : U x = u := FiberBundle.extend_apply_self E_M u
  have hw : W x = w := FiberBundle.extend_apply_self E_M w
  have hconj : gM.toNondegenerateMetric.AreConjugateConnections covM covM' := by
    rw [show covM' = gM.toNondegenerateMetric.conjugateConnection covM from
      inducedCov_conjugateConnection gN ι hinj covN]
    exact gM.toNondegenerateMetric.areConjugateConnections_conjugateConnection covM
  have hconj' := (gM.toNondegenerateMetric.areConjugateConnections_iff covM covM').mp hconj
  have h1 := hconj' (mdifferentiableAt_submF_apply gN ι hinj S hU) hW z
  have h2 := hconj' hU (mdifferentiableAt_submF_apply gN ι hinj S.dual hW) z
  have hfun : (fun y ↦ gM.toNondegenerateMetric y (submF gN ι hinj S y (U y)) (W y)) =
      fun y ↦ gM.toNondegenerateMetric y (U y) (submF gN ι hinj S.dual y (W y)) := by
    funext y
    simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    exact inner_submF_left gN ι hinj S y (U y) (W y)
  rw [hfun] at h1
  have heq := h1.symm.trans h2
  simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hu, hw] at heq
  rw [← hu, covDerivF_apply gN ι hinj covN S hU z, hu]
  rw [← hw, covDerivF_apply gN ι hinj covN' S.dual hW z, hw]
  rw [map_sub, sub_apply, map_sub]
  have hp1 : gM.inner x (submF gN ι hinj S x (covM U x z)) w =
      gM.inner x (covM U x z) (submF gN ι hinj S.dual x w) :=
    inner_submF_left gN ι hinj S x (covM U x z) w
  have hp2 : gM.inner x (submF gN ι hinj S x u) (covM' W x z) =
      gM.inner x u (submF gN ι hinj S.dual x (covM' W x z)) :=
    inner_submF_left gN ι hinj S x u (covM' W x z)
  linarith

/-- Duality pairing `g~((D_X s) U, V) = g~(U, (D*_X s*) V)` for normal vector fields `U, V`
(`main.tex:386`). -/
theorem inner_covDerivS_left [T2Space M]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN)
    {U V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hU : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (U y)) x)
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hUn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (U y))
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y))
    (z : TangentSpace I x) :
    gN.inner (ι x) (covDerivS gN ι hinj covN S U x z) (V x) =
      gN.inner (ι x) (U x)
        (covDerivS gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) S.dual V x z) := by
  let covN' := gN.toNondegenerateMetric.conjugateConnection covN
  have hUx : IsNormalVector gN ι x (U x) := hUn.self_of_nhds
  have hVx : IsNormalVector gN ι x (V x) := hVn.self_of_nhds
  have h1 := mvfderiv_inner_normal gN ι hinj covN
    (mdifferentiableAt_submS_apply gN ι hinj S hU) hV
    (isNormalVector_submS gN ι hinj S x (U x)) hVx z
  have h2 := mvfderiv_inner_normal gN ι hinj covN
    hU (mdifferentiableAt_submS_apply gN ι hinj S.dual hV)
    hUx (isNormalVector_submS gN ι hinj S.dual x (V x)) z
  have hev : (fun y ↦ gN.inner (ι y) (submS gN ι hinj S y (U y)) (V y)) =ᶠ[𝓝 x]
      fun y ↦ gN.inner (ι y) (U y) (submS gN ι hinj S.dual y (V y)) := by
    filter_upwards [hUn, hVn] with y hyU hyV
    exact inner_submS_left gN ι hinj S hyU hyV
  rw [hev.mvfderiv_eq] at h1
  have heq := h1.symm.trans h2
  rw [covDerivS_apply, covDerivS_apply, map_sub, sub_apply, map_sub]
  have hp1 : gN.inner (ι x) (submS gN ι hinj S x (normalCov gN ι hinj covN U x z)) (V x) =
      gN.inner (ι x) (normalCov gN ι hinj covN U x z) (submS gN ι hinj S.dual x (V x)) :=
    inner_submS_left gN ι hinj S (isNormalVector_normalCov gN ι hinj covN U x z) hVx
  have hp2 : gN.inner (ι x) (submS gN ι hinj S x (U x)) (normalCov gN ι hinj covN' V x z) =
      gN.inner (ι x) (U x) (submS gN ι hinj S.dual x (normalCov gN ι hinj covN' V x z)) :=
    inner_submS_left gN ι hinj S hUx (isNormalVector_normalCov gN ι hinj covN' V x z)
  linarith

end SubmanifoldDecomposition

end Papers.arxiv_2212_02862

end
