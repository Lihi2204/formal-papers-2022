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

public import Papers.arxiv_2212_02862.SubmanifoldDecomp

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Hypersurfaces of Almost Product-like and Locally Product-like Statistical Manifolds

Normal line decomposition (`ξ`, `μ`, `eq11`–`eq13`, `lem2`), tangential hypersurfaces (`def4`,
`eq14`–`eq16`, `etaaa`, `lemm:3` `eq21`–`eq25`, `lemm:2`), induced almost para contact-like
metric structure (§6 `Cor`), Section 5 Weingarten `κ` (`eq26`–`eq29`), `prop:5a` (`eq32`–`eq34`,
`eq33ab`, `eq33`), and `prop:8a` (`eq40`, `eq42`) for `arXiv:2212.02862`.

## Source correspondence
- `main.tex:680–758`: §4 normal line and tangential hypersurfaces.
- `main.tex:825–892`: §5 Gauss/Weingarten, `prop:5a`, `prop:8a`.
- `main.tex:1041–1068`: §6 induced para contact-like metric.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

section HypersurfaceBase
variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] {H_M : Type*}
  [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H_M M] {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] {H_N : Type*}
  [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H_N N] [IsManifold J ∞ N]

private abbrev Pb (ι : C^∞⟮I, M; J, N⟯) := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)

private lemma contMDiff_oneForm [IsManifold I ∞ M] [FiniteDimensional ℝ E_M] [T2Space M]
    (f : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hf : ∀ U : Π x : M, TangentSpace I x, CMDiff ∞ (T% U) →
      ∀ x : M, ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ f y (U y)) x) :
    ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] ℝ)) ∞ (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (f x)) :=
  (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I) (G := ℝ)
    (W := Bundle.Trivial M ℝ) (fun x ↦ (f x : TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x))).2
    fun U hU x ↦ contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, hf U hU x⟩

/-! ### 1. Hypersurface Normal Line & Decomposition (§4, `main.tex:680–708`) -/

section NormalScalar
variable (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯)
private theorem contMDiff_pullback_inner {A B : Π x : M, TangentSpace J (ι x)}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun x ↦ TotalSpace.mk' E_N (E := Pb ι) x (A x)))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun x ↦ TotalSpace.mk' E_N (E := Pb ι) x (B x))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ gN.inner (ι x) (A x) (B x)) := fun x ↦
  (contMDiffAt_totalSpace_iff.mp <| ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : N ↦ ℝ)
    ((gN.contMDiff (ι x)).comp x ι.contMDiff.contMDiffAt)
    ((Bundle.Pullback.contMDiff_lift ι ι.contMDiff).comp hA x)
    ((Bundle.Pullback.contMDiff_lift ι ι.contMDiff).comp hB x)).2.congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)
variable (S : AlmostProductLikeStructure J N gN) (Nvec : Π x : M, TangentSpace J (ι x))
/-- Scalar normal function `μ(x) = g~(F N, N)` along a hypersurface (`main.tex:683, 689`). -/
def hypMu (x : M) : ℝ := gN.inner (ι x) (S.F (ι x) (Nvec x)) (Nvec x)
/-- Pointwise evaluation of `hypMu`. -/
@[simp] theorem hypMu_apply (x : M) :
    hypMu gN ι S Nvec x = gN.inner (ι x) (S.F (ι x) (Nvec x)) (Nvec x) := by rw [hypMu]
/-- Equality `μ₁ = μ₂` (`main.tex:689`): `g~(F N, N) = g~(F* N, N)`. -/
theorem hypMu_dual_eq (x : M) : hypMu gN ι S Nvec x = hypMu gN ι S.dual Nvec x := by
  rw [hypMu_apply, hypMu_apply, S.dual_F, S.inner_F_eq, gN.symm]
/-- Smoothness of `μ` for a smooth section `Nvec`. -/
theorem contMDiff_hypMu (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun x : M ↦
    TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (Nvec x))) :
    ContMDiff I 𝓘(ℝ) ∞ (hypMu gN ι S Nvec) :=
  contMDiff_pullback_inner gN ι (contMDiff_pullback_F_apply gN ι S hNdiff) hNdiff
end NormalScalar

section HypersurfaceNormal
variable [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N]
  (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
/-- For a hypersurface (`dim N = dim M + 1`), `ker(tanProj)` has dimension `1` at every point. -/
theorem finrank_ker_tanProj_eq_one (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (x : M) : Module.finrank ℝ (LinearMap.ker (tanProj gN ι hinj x).toLinearMap) = 1 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (tanProj gN ι hinj x).toLinearMap
  rw [LinearMap.range_eq_top.mpr fun u ↦ ⟨mfderiv I J ι x u, tanProj_mfderiv gN ι hinj x u⟩,
    finrank_top] at hsum; change Module.finrank ℝ E_M + _ = Module.finrank ℝ E_N at hsum; omega
include hinj in
/-- Any normal vector at a point of a hypersurface is `g~(v, N) N`. -/
theorem isNormalVector_eq_inner_smul_unitNormal
    (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1) {x : M} {n v : TangentSpace J (ι x)}
    (hn : IsNormalVector gN ι x n) (hunit : gN.inner (ι x) n n = 1)
    (hv : IsNormalVector gN ι x v) : v = gN.inner (ι x) v n • n := by
  let K := LinearMap.ker (tanProj gN ι hinj x).toLinearMap
  have hn_mem : n ∈ K := by simpa [K] using hn.tanProj_eq_zero
  have hn_ne : (⟨n, hn_mem⟩ : K) ≠ 0 := fun h0 ↦ by
    have : n = 0 := congrArg Subtype.val h0; simp [this] at hunit
  have hspan : Submodule.span ℝ {(⟨n, hn_mem⟩ : K)} = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_singleton hn_ne, finrank_ker_tanProj_eq_one gN ι hinj hdim x])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ Submodule.mem_top : (⟨v, by simpa [K] using hv.tanProj_eq_zero⟩ : K) ∈ _)
  have hvc : c • n = v := congrArg Subtype.val hc; rw [show gN.inner (ι x) v n = c by
    rw [← hvc, map_smul, smul_apply, smul_eq_mul, hunit, mul_one], hvc]
section HypXiDefs
variable (S : AlmostProductLikeStructure J N gN) (Nvec : Π x : M, TangentSpace J (ι x))
/-- Tangential vector field `ξ = t N = (F N)^⊤` along a hypersurface (`main.tex:683`). -/
def hypXi (x : M) : TangentSpace I x := submT gN ι hinj S x (Nvec x)
/-- Pointwise evaluation of `hypXi`. -/
theorem hypXi_apply (x : M) :
    hypXi gN ι hinj S Nvec x = submT gN ι hinj S x (Nvec x) := by rw [hypXi]
/-- Biduality `(ξ*)* = ξ` (`main.tex:718`). -/
theorem hypXi_dual_dual : hypXi gN ι hinj S.dual.dual Nvec = hypXi gN ι hinj S Nvec := by
  funext x; rw [hypXi_apply, hypXi_apply, submT_dual_dual]
/-- Smoothness of `ξ` (and hence `ξ*` via `S.dual`) for a smooth section `Nvec`. -/
theorem contMDiff_hypXi [T2Space M] (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun x : M ↦
    TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (Nvec x))) :
    CMDiff ∞ (T% fun x ↦ hypXi gN ι hinj S Nvec x) :=
  (contMDiff_tanProj_apply gN ι hinj (contMDiff_pullback_F_apply gN ι S hNdiff)).congr fun x ↦
    congrArg (TotalSpace.mk' E_M x) (by rw [hypXi_apply, submT_apply])
end HypXiDefs
section PointwiseNormal
variable (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  (S : AlmostProductLikeStructure J N gN) {Nvec : Π x : M, TangentSpace J (ι x)} {x : M}
  (hNn : IsNormalVector gN ι x (Nvec x)) (hNunit : gN.inner (ι x) (Nvec x) (Nvec x) = 1)
include hdim hNn hNunit
/-- Normal part `s(N) = μ N` along a hypersurface. -/
theorem submS_unitNormal_eq_hypMu :
    submS gN ι hinj S x (Nvec x) = hypMu gN ι S Nvec x • Nvec x := by
  have hi : gN.inner (ι x) (submS gN ι hinj S x (Nvec x)) (Nvec x) = hypMu gN ι S Nvec x := by
    rw [submS_apply, ← inner_normalProj_right, hNn.normalProj_eq_self, hypMu_apply]
  exact hi ▸ isNormalVector_eq_inner_smul_unitNormal gN ι hinj hdim hNn hNunit
    (isNormalVector_submS gN ι hinj S x (Nvec x))
/-- Equation `(11)` (`main.tex:690–692`): `F N = dι(ξ) + μ N`. -/
theorem eq11 : S.F (ι x) (Nvec x) =
    mfderiv I J ι x (hypXi gN ι hinj S Nvec x) + hypMu gN ι S Nvec x • Nvec x := by
  rw [F_eq_submT_add_submS gN ι hinj S x (Nvec x), hypXi_apply,
    submS_unitNormal_eq_hypMu gN ι hinj hdim S hNn hNunit]
/-- Equation `(12)` (`main.tex:694–696`): `F* N = dι(ξ*) + μ N`. -/
theorem eq12 : S.FStar (ι x) (Nvec x) =
    mfderiv I J ι x (hypXi gN ι hinj S.dual Nvec x) + hypMu gN ι S Nvec x • Nvec x := by
  rw [← S.dual_F, hypMu_dual_eq gN ι S Nvec x]; exact eq11 gN ι hinj hdim S.dual hNn hNunit
/-- Equation `(13)` (`main.tex:698–700`): `1 - μ^2 = g(ξ, ξ*)`. -/
theorem eq13 : 1 - (hypMu gN ι S Nvec x) ^ 2 = (inducedMetric gN ι hinj).inner x
    (hypXi gN ι hinj S Nvec x) (hypXi gN ι hinj S.dual Nvec x) := by
  have h1 := S.inner_F_FStar (ι x) (Nvec x) (Nvec x)
  rw [hNunit, eq11 gN ι hinj hdim S hNn hNunit, eq12 gN ι hinj hdim S hNn hNunit] at h1
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    ← inducedMetric_inner gN ι hinj, hNn.inner_mfderiv_eq_zero,
    gN.symm (ι x) (Nvec x) (mfderiv I J ι x _), hNunit] at h1; linarith
/-- `lem2` part (i) (`main.tex:705`): if `μ = 1`, then `ξ` and `ξ*` are orthogonal. -/
theorem lem2_part_i (hmu : hypMu gN ι S Nvec x = 1) : (inducedMetric gN ι hinj).inner x
    (hypXi gN ι hinj S Nvec x) (hypXi gN ι hinj S.dual Nvec x) = 0 := by
  have h := eq13 gN ι hinj hdim S hNn hNunit; rw [hmu] at h; linarith
/-- `lem2` part (ii) (`main.tex:706`): if `μ = 0`, then `g(ξ, ξ*) = 1`. -/
theorem lem2_part_ii (hmu : hypMu gN ι S Nvec x = 0) : (inducedMetric gN ι hinj).inner x
    (hypXi gN ι hinj S Nvec x) (hypXi gN ι hinj S.dual Nvec x) = 1 := by
  have h := eq13 gN ι hinj hdim S hNn hNunit; rw [hmu] at h; linarith
end PointwiseNormal
end HypersurfaceNormal

/-! ### 2. Tangential Hypersurfaces & Para Contact-like Structure (`def4`, `lemm:3`, `lemm:2`) -/

section TangentialPred
variable (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN)
  (Nvec : Π x : M, TangentSpace J (ι x))
/-- A tangential hypersurface (`def4`, `main.tex:710–712`): `F N` and `F* N` lie in `TM`. -/
def IsTangentialHypersurface : Prop := ∀ x : M,
  (∃ u : TangentSpace I x, S.F (ι x) (Nvec x) = mfderiv I J ι x u) ∧
  (∃ u' : TangentSpace I x, S.FStar (ι x) (Nvec x) = mfderiv I J ι x u')
/-- Definitional unfolding of `IsTangentialHypersurface`. -/
theorem isTangentialHypersurface_def : IsTangentialHypersurface gN ι S Nvec ↔ ∀ x : M,
    (∃ u : TangentSpace I x, S.F (ι x) (Nvec x) = mfderiv I J ι x u) ∧
    (∃ u' : TangentSpace I x, S.FStar (ι x) (Nvec x) = mfderiv I J ι x u') := by
  rw [IsTangentialHypersurface]
/-- Simp characterization of `IsTangentialHypersurface`. -/
@[simp] theorem isTangentialHypersurface_iff : IsTangentialHypersurface gN ι S Nvec ↔ ∀ x : M,
    (∃ u : TangentSpace I x, S.F (ι x) (Nvec x) = mfderiv I J ι x u) ∧
    (∃ u' : TangentSpace I x, S.FStar (ι x) (Nvec x) = mfderiv I J ι x u') :=
  isTangentialHypersurface_def gN ι S Nvec
/-- Tangential hypersurface condition is invariant under duality `S ↔ S.dual`. -/
theorem isTangentialHypersurface_iff_dual :
    IsTangentialHypersurface gN ι S Nvec ↔ IsTangentialHypersurface gN ι S.dual Nvec := by
  simp only [isTangentialHypersurface_iff, S.dual_F, S.dual_FStar]
  exact forall_congr' fun _ ↦ and_comm
end TangentialPred

section HypersurfaceGeom
variable [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] [FiniteDimensional ℝ E_N]
  (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
section TangentialChar
variable (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  (S : AlmostProductLikeStructure J N gN) (Nvec : Π x : M, TangentSpace J (ι x))
  (hNn : ∀ x, IsNormalVector gN ι x (Nvec x)) (hNunit : ∀ x, gN.inner (ι x) (Nvec x) (Nvec x) = 1)
include hinj hdim hNn hNunit
/-- A hypersurface is tangential iff `μ = 0` everywhere. -/
theorem isTangentialHypersurface_iff_mu_eq_zero :
    IsTangentialHypersurface gN ι S Nvec ↔ ∀ x : M, hypMu gN ι S Nvec x = 0 := by
  refine ⟨fun htan x ↦ ?_, fun hmu x ↦ ?_⟩
  · obtain ⟨⟨u, hu⟩, _⟩ := htan x; rw [hypMu_apply, hu]; exact (hNn x).inner_mfderiv_eq_zero u
  · exact ⟨⟨hypXi gN ι hinj S Nvec x, by rw [eq11 gN ι hinj hdim S (hNn x) (hNunit x), hmu x,
        zero_smul, add_zero]⟩, ⟨hypXi gN ι hinj S.dual Nvec x, by
        rw [eq12 gN ι hinj hdim S (hNn x) (hNunit x), hmu x, zero_smul, add_zero]⟩⟩
/-- A hypersurface is tangential iff `F N` is everywhere tangential. -/
theorem isTangentialHypersurface_iff_F_mem : IsTangentialHypersurface gN ι S Nvec ↔
    ∀ x : M, ∃ u : TangentSpace I x, S.F (ι x) (Nvec x) = mfderiv I J ι x u := by
  refine ⟨fun htan x ↦ (htan x).1, fun hF ↦ ?_⟩
  rw [isTangentialHypersurface_iff_mu_eq_zero gN ι hinj hdim S Nvec hNn hNunit]
  intro x; obtain ⟨u, hu⟩ := hF x; rw [hypMu_apply, hu]; exact (hNn x).inner_mfderiv_eq_zero u
/-- A hypersurface is tangential iff `s|_(TM)^⊥ = 0` everywhere. -/
theorem isTangentialHypersurface_iff_submS_eq_zero : IsTangentialHypersurface gN ι S Nvec ↔
    ∀ x v, IsNormalVector gN ι x v → submS gN ι hinj S x v = 0 := by
  refine ⟨fun htan x v hv ↦ ?_, fun hS ↦ ?_⟩
  · have hmu := (isTangentialHypersurface_iff_mu_eq_zero gN ι hinj hdim S Nvec hNn hNunit).mp htan x
    rw [isNormalVector_eq_inner_smul_unitNormal gN ι hinj hdim (hNn x) (hNunit x) hv, map_smul,
      submS_unitNormal_eq_hypMu gN ι hinj hdim S (hNn x) (hNunit x), hmu, zero_smul, smul_zero]
  · rw [isTangentialHypersurface_iff_F_mem gN ι hinj hdim S Nvec hNn hNunit]
    refine fun x ↦ ⟨hypXi gN ι hinj S Nvec x, ?_⟩
    rw [F_eq_submT_add_submS gN ι hinj S x (Nvec x), hS x (Nvec x) (hNn x), add_zero, hypXi_apply]
end TangentialChar
section HypPhiEta
variable (S : AlmostProductLikeStructure J N gN)
/-- Hypersurface tangential `(1, 1)`-tensor `φ = f` (`main.tex:721`). -/
def hypPhi (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x := submF gN ι hinj S x
/-- Definitional unfolding of `hypPhi`. -/
theorem hypPhi_def : hypPhi gN ι hinj S = submF gN ι hinj S := by funext x; rw [hypPhi]
/-- Pointwise evaluation of `hypPhi`. -/
theorem hypPhi_apply (x : M) (u : TangentSpace I x) :
    hypPhi gN ι hinj S x u = submF gN ι hinj S x u := by rw [hypPhi]
/-- Biduality `(φ*)* = φ` (`main.tex:756`). -/
theorem hypPhi_dual_dual : hypPhi gN ι hinj S.dual.dual = hypPhi gN ι hinj S := by
  funext x; rw [hypPhi_def, submF_dual_dual, hypPhi_def]
/-- `lemm:2` part 1 (`main.tex:753`): `g(φ X, Y) = g(X, φ* Y)`. -/
theorem lemm_2_inner_phi_left (x : M) (u v : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x (hypPhi gN ι hinj S x u) v =
      (inducedMetric gN ι hinj).inner x u (hypPhi gN ι hinj S.dual x v) :=
  inner_submF_left gN ι hinj S x u v
variable (Nvec : Π x : M, TangentSpace J (ι x))
/-- Hypersurface `1`-form `η(u) = g(u, ξ)` (`main.tex:729`). -/
def hypEta (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (inducedMetric gN ι hinj).inner x (hypXi gN ι hinj S Nvec x)
/-- Pointwise evaluation of `hypEta` (`main.tex:729`). -/
theorem hypEta_apply (x : M) (u : TangentSpace I x) : hypEta gN ι hinj S Nvec x u =
    (inducedMetric gN ι hinj).inner x u (hypXi gN ι hinj S Nvec x) :=
  (inducedMetric gN ι hinj).symm x _ _
/-- Dual hypersurface `1`-form `η*(u) = g(u, ξ*)` (`main.tex:729`). -/
def hypEtaStar (x : M) : TangentSpace I x →L[ℝ] ℝ := hypEta gN ι hinj S.dual Nvec x
/-- Definitional unfolding of `hypEtaStar`. -/
theorem hypEtaStar_def : hypEtaStar gN ι hinj S Nvec = hypEta gN ι hinj S.dual Nvec := by
  funext x; rw [hypEtaStar]
/-- Pointwise evaluation of `hypEtaStar` (`main.tex:729`). -/
theorem hypEtaStar_apply (x : M) (u : TangentSpace I x) : hypEtaStar gN ι hinj S Nvec x u =
    (inducedMetric gN ι hinj).inner x u (hypXi gN ι hinj S.dual Nvec x) :=
  hypEta_apply gN ι hinj S.dual Nvec x u
/-- Biduality `(η*)* = η` (`main.tex:731`). -/
@[simp] theorem hypEtaStar_dual_eq :
    hypEtaStar gN ι hinj S.dual Nvec = hypEta gN ι hinj S Nvec := by
  funext x; rw [hypEtaStar_def, hypEta]; simp only [hypXi_dual_dual]; rfl
/-- Smoothness of `η` as a `1`-form on `M`. -/
theorem contMDiff_hypEta [T2Space M] (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun x : M ↦
    TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (Nvec x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] ℝ)) ∞ (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (hypEta gN ι hinj S Nvec x)) :=
  contMDiff_oneForm _ fun _ hU x ↦
    (contMDiffAt_totalSpace_iff.mp (((inducedMetric gN ι hinj).contMDiff x).clm_bundle_apply₂
      (contMDiff_hypXi gN ι hinj S Nvec hNdiff x) (hU x))).2.congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
/-- Smoothness of `η*` as a `1`-form on `M`. -/
theorem contMDiff_hypEtaStar [T2Space M] (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun x : M ↦
    TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (Nvec x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] ℝ)) ∞ (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (hypEtaStar gN ι hinj S Nvec x)) :=
  contMDiff_hypEta gN ι hinj S.dual Nvec hNdiff
end HypPhiEta
section PointwiseTangential
variable (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  (S : AlmostProductLikeStructure J N gN) {Nvec : Π x : M, TangentSpace J (ι x)} {x : M}
  (hNn : IsNormalVector gN ι x (Nvec x)) (hNunit : gN.inner (ι x) (Nvec x) (Nvec x) = 1)
include hdim hNn hNunit
/-- Normal part `h u = η*(u) • N` on a hypersurface. -/
theorem submH_eq_hypEtaStar_smul (u : TangentSpace I x) :
    submH gN ι hinj S x u = hypEtaStar gN ι hinj S Nvec x u • Nvec x := by
  have hs := isNormalVector_eq_inner_smul_unitNormal gN ι hinj hdim hNn hNunit
    (isNormalVector_submH gN ι hinj S x u)
  rwa [inner_submH_left gN ι hinj S u hNn, ← hypXi_apply, ← hypEtaStar_apply] at hs
/-- Dual normal part `h* u = η(u) • N` on a hypersurface. -/
theorem submH_dual_eq_hypEta_smul (u : TangentSpace I x) :
    submH gN ι hinj S.dual x u = hypEta gN ι hinj S Nvec x u • Nvec x := by
  simpa only [hypEtaStar_dual_eq] using submH_eq_hypEtaStar_smul gN ι hinj hdim S.dual hNn hNunit u
/-- Equation `(15)` (`main.tex:720–722`): `F(dι u) = dι(φ u) + η*(u) N`. -/
theorem eq15 (u : TangentSpace I x) : S.F (ι x) (mfderiv I J ι x u) =
    mfderiv I J ι x (hypPhi gN ι hinj S x u) + hypEtaStar gN ι hinj S Nvec x u • Nvec x := by
  rw [F_mfderiv_eq_submF_add_submH, hypPhi_apply,
    submH_eq_hypEtaStar_smul gN ι hinj hdim S hNn hNunit]
/-- Equation `(16)` (`main.tex:724–726`): `F*(dι u) = dι(φ* u) + η(u) N`. -/
theorem eq16 (u : TangentSpace I x) : S.FStar (ι x) (mfderiv I J ι x u) =
    mfderiv I J ι x (hypPhi gN ι hinj S.dual x u) + hypEta gN ι hinj S Nvec x u • Nvec x := by
  rw [← S.dual_F, ← hypEtaStar_dual_eq gN ι hinj S Nvec]
  exact eq15 gN ι hinj hdim S.dual hNn hNunit u
/-- `lemm:3` equation `(21)` (`main.tex:735`): `φ^2 X = X - η*(X) ξ`. -/
theorem eq21 (u : TangentSpace I x) : hypPhi gN ι hinj S x (hypPhi gN ι hinj S x u) =
    u - hypEtaStar gN ι hinj S Nvec x u • hypXi gN ι hinj S Nvec x := by
  rw [hypPhi_apply, hypPhi_apply, submF_sq_apply,
    submH_eq_hypEtaStar_smul gN ι hinj hdim S hNn hNunit, map_smul, hypXi_apply]
/-- `lemm:3` equation `(23)` (`main.tex:740`): `(φ*)^2 X = X - η(X) ξ*`. -/
theorem eq23 (u : TangentSpace I x) : hypPhi gN ι hinj S.dual x (hypPhi gN ι hinj S.dual x u) =
    u - hypEta gN ι hinj S Nvec x u • hypXi gN ι hinj S.dual Nvec x := by
  simpa only [hypEtaStar_dual_eq] using eq21 gN ι hinj hdim S.dual hNn hNunit u
/-- `lemm:2` part 2 (`main.tex:754`): `g(φ X, φ* Y) = g(X, Y) - η*(X) η(Y)`. -/
theorem lemm_2_inner_phi_phiStar (u v : TangentSpace I x) :
    (inducedMetric gN ι hinj).inner x (hypPhi gN ι hinj S x u) (hypPhi gN ι hinj S.dual x v) =
      (inducedMetric gN ι hinj).inner x u v -
        hypEtaStar gN ι hinj S Nvec x u * hypEta gN ι hinj S Nvec x v := by
  rw [hypPhi_apply, hypPhi_apply, inner_submF_submF_dual, submH_eq_hypEtaStar_smul gN ι hinj hdim S
      hNn hNunit, submH_dual_eq_hypEta_smul gN ι hinj hdim S hNn hNunit]
  simp only [map_smul, smul_apply, smul_eq_mul, hNunit]; ring
end PointwiseTangential
section GlobalTangential
variable (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  (S : AlmostProductLikeStructure J N gN) {Nvec : Π x : M, TangentSpace J (ι x)}
  (hNn : ∀ x, IsNormalVector gN ι x (Nvec x))
  (hNunit : ∀ x, gN.inner (ι x) (Nvec x) (Nvec x) = 1) (htan : IsTangentialHypersurface gN ι S Nvec)
include hdim hNn hNunit htan
/-- Equation `(14)` (`main.tex:715–717`): `F N = dι(ξ)` and `F* N = dι(ξ*)`. -/
theorem eq14 (x : M) : S.F (ι x) (Nvec x) = mfderiv I J ι x (hypXi gN ι hinj S Nvec x) ∧
    S.FStar (ι x) (Nvec x) = mfderiv I J ι x (hypXi gN ι hinj S.dual Nvec x) :=
  have hmu := (isTangentialHypersurface_iff_mu_eq_zero gN ι hinj hdim S Nvec hNn hNunit).mp htan x
  ⟨by rw [eq11 gN ι hinj hdim S (hNn x) (hNunit x), hmu, zero_smul, add_zero],
   by rw [eq12 gN ι hinj hdim S (hNn x) (hNunit x), hmu, zero_smul, add_zero]⟩
/-- Evaluation `η(ξ*) = 1` on a tangential hypersurface (`main.tex:731`). -/
theorem hypEta_hypXi_dual (x : M) :
    hypEta gN ι hinj S Nvec x (hypXi gN ι hinj S.dual Nvec x) = 1 := by
  rw [hypEta_apply, (inducedMetric gN ι hinj).symm]
  exact lem2_part_ii gN ι hinj hdim S (hNn x) (hNunit x)
    ((isTangentialHypersurface_iff_mu_eq_zero gN ι hinj hdim S Nvec hNn hNunit).mp htan x)
/-- Evaluation `η*(ξ) = 1` on a tangential hypersurface (`main.tex:731`). -/
theorem hypEtaStar_hypXi (x : M) :
    hypEtaStar gN ι hinj S Nvec x (hypXi gN ι hinj S Nvec x) = 1 := by
  have h := hypEta_hypXi_dual gN ι hinj hdim S.dual hNn hNunit
    ((isTangentialHypersurface_iff_dual gN ι S Nvec).mp htan) x
  simpa only [hypEtaStar_def, hypXi_dual_dual] using h
/-- Bundled pairing identities `etaaa` (`main.tex:729–731`). -/
theorem etaaa (x : M) (u : TangentSpace I x) : hypEtaStar gN ι hinj S Nvec x u =
      (inducedMetric gN ι hinj).inner x u (hypXi gN ι hinj S.dual Nvec x) ∧
    hypEta gN ι hinj S Nvec x u =
      (inducedMetric gN ι hinj).inner x u (hypXi gN ι hinj S Nvec x) ∧
    hypEta gN ι hinj S Nvec x (hypXi gN ι hinj S.dual Nvec x) = 1 ∧
    hypEtaStar gN ι hinj S Nvec x (hypXi gN ι hinj S Nvec x) = 1 :=
  ⟨hypEtaStar_apply gN ι hinj S Nvec x u, hypEta_apply gN ι hinj S Nvec x u,
    hypEta_hypXi_dual gN ι hinj hdim S hNn hNunit htan x,
    hypEtaStar_hypXi gN ι hinj hdim S hNn hNunit htan x⟩
/-- `lemm:3` equation `(22)` (`main.tex:738`): `η*(φ X) = 0`. -/
theorem eq22 (x : M) (u : TangentSpace I x) :
    hypEtaStar gN ι hinj S Nvec x (hypPhi gN ι hinj S x u) = 0 := by
  have h := submH_submF_add_submS_submH gN ι hinj S x u
  rw [(isTangentialHypersurface_iff_submS_eq_zero gN ι hinj hdim S Nvec hNn hNunit).mp htan
      x _ (isNormalVector_submH gN ι hinj S x u), add_zero, ← hypPhi_apply gN ι hinj S,
    submH_eq_hypEtaStar_smul gN ι hinj hdim S (hNn x) (hNunit x)] at h
  simpa only [map_smul, smul_apply, smul_eq_mul, hNunit x, mul_one, map_zero, zero_apply] using
    congrArg (fun v ↦ gN.inner (ι x) v (Nvec x)) h
/-- `lemm:3` equation `(24)` (`main.tex:743`): `η(φ* X) = 0`. -/
theorem eq24 (x : M) (u : TangentSpace I x) :
    hypEta gN ι hinj S Nvec x (hypPhi gN ι hinj S.dual x u) = 0 := by
  simpa only [hypEtaStar_dual_eq] using eq22 gN ι hinj hdim S.dual hNn hNunit
    ((isTangentialHypersurface_iff_dual gN ι S Nvec).mp htan) x u
/-- `lemm:3` equation `(25)` (`main.tex:746`): `φ ξ = 0` and `φ* ξ* = 0`. -/
theorem eq25 (x : M) : hypPhi gN ι hinj S x (hypXi gN ι hinj S Nvec x) = 0 ∧
    hypPhi gN ι hinj S.dual x (hypXi gN ι hinj S.dual Nvec x) = 0 :=
  ⟨by
    rw [hypPhi_apply, hypXi_apply]
    simpa [(isTangentialHypersurface_iff_submS_eq_zero gN ι hinj hdim S Nvec hNn hNunit).mp htan x
      _ (hNn x)] using submF_submT_add_submT_submS gN ι hinj S (hNn x),
   by
    rw [hypPhi_apply, hypXi_apply]
    simpa [(isTangentialHypersurface_iff_submS_eq_zero gN ι hinj hdim S.dual Nvec hNn hNunit).mp
      ((isTangentialHypersurface_iff_dual gN ι S Nvec).mp htan) x _ (hNn x)] using
      submF_submT_add_submT_submS gN ι hinj S.dual (hNn x)⟩
end GlobalTangential
section ParaContact
variable [T2Space M] (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  (S : AlmostProductLikeStructure J N gN) (Nvec : Π x : M, TangentSpace J (ι x))
  (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun x : M ↦ TotalSpace.mk' E_N
    (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (Nvec x)))
  (hNn : ∀ x, IsNormalVector gN ι x (Nvec x))
  (hNunit : ∀ x, gN.inner (ι x) (Nvec x) (Nvec x) = 1) (htan : IsTangentialHypersurface gN ι S Nvec)
/-- Induced `AlmostParaContactLikeStructure` on a tangential hypersurface (`main.tex:1062–1065`). -/
def hypParaContactLike : AlmostParaContactLikeStructure I M where
  φ := hypPhi gN ι hinj S; φStar := hypPhi gN ι hinj S.dual
  ξ := hypXi gN ι hinj S Nvec; ξStar := hypXi gN ι hinj S.dual Nvec
  η := hypEta gN ι hinj S Nvec; ηStar := hypEtaStar gN ι hinj S Nvec
  contMDiff_φ := contMDiff_submF gN ι hinj S; contMDiff_φStar := contMDiff_submF gN ι hinj S.dual
  contMDiff_ξ := contMDiff_hypXi gN ι hinj S Nvec hNdiff
  contMDiff_ξStar := contMDiff_hypXi gN ι hinj S.dual Nvec hNdiff
  contMDiff_η := contMDiff_hypEta gN ι hinj S Nvec hNdiff
  contMDiff_ηStar := contMDiff_hypEtaStar gN ι hinj S Nvec hNdiff
  φ_sq x u := eq21 gN ι hinj hdim S (hNn x) (hNunit x) u
  φ_ξ x := (eq25 gN ι hinj hdim S hNn hNunit htan x).1
  η_ξStar x := hypEta_hypXi_dual gN ι hinj hdim S hNn hNunit htan x
  η_φStar x u := eq24 gN ι hinj hdim S hNn hNunit htan x u
  φStar_sq x u := eq23 gN ι hinj hdim S (hNn x) (hNunit x) u
  φStar_ξStar x := (eq25 gN ι hinj hdim S hNn hNunit htan x).2
  ηStar_ξ x := hypEtaStar_hypXi gN ι hinj hdim S hNn hNunit htan x
  ηStar_φ x u := eq22 gN ι hinj hdim S hNn hNunit htan x u
/-- Tangential `(1, 1)`-tensor field `φ` of `hypParaContactLike`. -/
@[simp] theorem hypParaContactLike_φ : (hypParaContactLike gN ι hinj hdim S Nvec hNdiff
    hNn hNunit htan).φ = hypPhi gN ι hinj S := by rw [hypParaContactLike]
/-- Dual `(1, 1)`-tensor field `φ*` of `hypParaContactLike`. -/
@[simp] theorem hypParaContactLike_φStar : (hypParaContactLike gN ι hinj hdim S Nvec hNdiff
    hNn hNunit htan).φStar = hypPhi gN ι hinj S.dual := by rw [hypParaContactLike]
/-- Characteristic vector field `ξ` of `hypParaContactLike`. -/
@[simp] theorem hypParaContactLike_ξ : (hypParaContactLike gN ι hinj hdim S Nvec hNdiff
    hNn hNunit htan).ξ = hypXi gN ι hinj S Nvec := by rw [hypParaContactLike]
/-- Dual characteristic vector field `ξ*` of `hypParaContactLike`. -/
@[simp] theorem hypParaContactLike_ξStar : (hypParaContactLike gN ι hinj hdim S Nvec hNdiff
    hNn hNunit htan).ξStar = hypXi gN ι hinj S.dual Nvec := by rw [hypParaContactLike]
/-- Primal `1`-form `η` of `hypParaContactLike`. -/
@[simp] theorem hypParaContactLike_η : (hypParaContactLike gN ι hinj hdim S Nvec hNdiff
    hNn hNunit htan).η = hypEta gN ι hinj S Nvec := by rw [hypParaContactLike]
/-- Dual `1`-form `η*` of `hypParaContactLike`. -/
@[simp] theorem hypParaContactLike_ηStar : (hypParaContactLike gN ι hinj hdim S Nvec hNdiff
    hNn hNunit htan).ηStar = hypEtaStar gN ι hinj S Nvec := by rw [hypParaContactLike]
/-- Section 6 `Cor` (`main.tex:1063–1065`): tangential hypersurfaces are para contact-like. -/
theorem hypParaContactLike_isMetric : (hypParaContactLike gN ι hinj hdim S Nvec hNdiff
    hNn hNunit htan).IsMetric (inducedMetric gN ι hinj) := by
  rw [AlmostParaContactLikeStructure.isMetric_iff]
  exact fun x u v ↦ lemm_2_inner_phi_phiStar gN ι hinj hdim S (hNn x) (hNunit x) u v
end ParaContact

/-! ### 3. Section 5 Weingarten `κ`, `prop:5a`, and `prop:8a` (`main.tex:825–892`) -/

section PullbackParallel
omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] in
private lemma pullback_sum_localFrame {d : ℕ}
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) {x : M}
    {W : Π y : M, Pb ι y} (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := Pb ι) y (W y)) x)
    {fr : Fin d → Π z : N, TangentSpace J z} (hfr : ∀ i, MDiffAt (T% fun z ↦ fr i z) (ι x))
    {c : Fin d → M → ℝ} (hc : ∀ i, MDiffAt (c i) x)
    (hW_ev : W =ᶠ[𝓝 x] ∑ i, c i • fun y ↦ (fr i (ι y) : Pb ι y)) (u : TangentSpace I x) :
    ((covN.pullback I ι) W x u : TangentSpace J (ι x)) = ∑ i,
      (c i x • covN (fr i) (ι x) (mfderiv I J ι x u) + mvfderiv I (c i) x u • fr i (ι x)) := by
  let pb := covN.pullback I ι; have hι : MDiffAt ι x := ι.contMDiff.mdifferentiable (by simp) x
  let fr_pb (i : Fin d) (y : M) : Pb ι y := fr i (ι y)
  have hfr_pb (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := Pb ι) y (fr_pb i y)) x :=
    (mdifferentiableAt_section (IB := I) (F := E_N) (s := fr_pb i)).2
      (((mdifferentiableAt_section (IB := J) (F := E_N) (s := fr i)).mp (hfr i)).comp x hι)
  have hterm (i) := (hc i).smul_section (hfr_pb i)
  have hW_ev' : W =ᶠ[𝓝 x] ∑ i, c i • fr_pb i := hW_ev
  have hsum_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := Pb ι) y ((∑ i, c i • fr_pb i) y)) x := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section (s := Finset.univ) fun i _ ↦
      hterm i
  have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] Pb ι x ↦ (L u : TangentSpace J (ι x)))
    (pb.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hW hsum_diff Filter.univ_mem hW_ev')
  rw [TauCeti.Manifold.covariantDerivative_sum pb.isCovariantDerivativeOnUniv (Set.mem_univ x)
    fun i _ ↦ hterm i] at h0
  change (pb W x u : TangentSpace J (ι x)) = ((∑ i, pb (c i • fr_pb i) x) u : _) at h0
  rw [h0, FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hleb := congrArg (fun L : TangentSpace I x →L[ℝ] Pb ι x ↦ L u)
    (pb.isCovariantDerivativeOnUniv.leibniz (hfr_pb i) (hc i) (Set.mem_univ x))
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleb
  let u1 : TangentSpace J (ι x) := pb (fr_pb i) x u; change (pb (c i • fr_pb i) x u :
    TangentSpace J (ι x)) = c i x • u1 + mvfderiv I (c i) x u • fr i (ι x) at hleb
  rw [hleb]; dsimp only [u1]; rw [CovariantDerivative.pullback_comp_apply covN ι hι (hfr i) u]

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] in
private theorem pullback_F_apply_eq_F_pullback
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (S : AlmostProductLikeStructure J N gN) (hloc : IsLocallyProductLike S covN)
    {W : Π y : M, TangentSpace J (ι y)} {x : M} (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := Pb ι) y (W y)) x) (u : TangentSpace I x) :
    ((covN.pullback I ι) (fun y ↦ (S.F (ι y) (W y) : Pb ι y)) x u : TangentSpace J (ι x)) =
      S.F (ι x) ((covN.pullback I ι) (W : Π y : M, Pb ι y) x u) := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_N (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E_N (TangentSpace J) (ι x); let b := Module.finBasis ℝ E_N
  have hxN := FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace J) (ι x)
  let d := Module.finrank ℝ E_N; let fr (i : Fin d) : Π z : N, TangentSpace J z := e.localFrame b i
  have hfr (i) : MDiffAt (T% fun z ↦ fr i z) (ι x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hxN)
  let Ffr (i : Fin d) : Π z : N, TangentSpace J z := fun z ↦ S.F z (fr i z)
  have hFfr (i) : MDiffAt (T% fun z ↦ Ffr i z) (ι x) := S.mdifferentiableAt_F_apply (hfr i)
  let W' : Π y : M, Pb ι y := W; let FW' : Π y : M, Pb ι y := fun y ↦ S.F (ι y) (W y)
  let c (i : Fin d) (y : M) : ℝ := b.coord i (e.continuousLinearMapAt ℝ (ι y) (W y))
  have hpre : ∀ᶠ y in 𝓝 x, ι y ∈ e.baseSet :=
    ι.contMDiff.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hxN)
  have hc (i) : MDiffAt (c i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x
      (((mdifferentiableAt_section (IB := I) (F := E_N) (s := W')).mp hW).congr_of_eventuallyEq
        (hpre.mono fun y hy ↦ e.continuousLinearMapAt_apply_of_mem ℝ hy (W y)))
  have hW_ev : W' =ᶠ[𝓝 x] ∑ i, c i • fun y ↦ (fr i (ι y) : Pb ι y) := hpre.mono fun y hy ↦ by
    change W y = ((∑ i, c i • fun y ↦ fr i (ι y)) y); simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (W y)
  have hFW_ev : FW' =ᶠ[𝓝 x] ∑ i, c i • fun y ↦ (Ffr i (ι y) : Pb ι y) := hW_ev.mono fun y hy ↦ by
    have hy' : W y = ∑ i, c i y • fr i (ι y) := by
      have h1 : (W' y : Pb ι y) = ((∑ i, c i • fun z ↦ (fr i (ι z) : Pb ι z)) y) := hy
      rw [Finset.sum_apply] at h1; exact h1
    change S.F (ι y) (W y) = ((∑ i, c i • fun y ↦ Ffr i (ι y)) y)
    rw [hy', map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  have hpar := ((isLocallyProductLike_iff S covN).mp hloc).2
  change ((covN.pullback I ι) FW' x u : TangentSpace J (ι x)) =
    S.F (ι x) ((covN.pullback I ι) W' x u)
  rw [pullback_sum_localFrame ι covN (mdifferentiableAt_pullback_F_apply gN ι S hW) hFfr hc hFW_ev
      u, pullback_sum_localFrame ι covN hW hfr hc hW_ev u, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_add, map_smul, map_smul, hpar (fr i) (ι x) (mfderiv I J ι x u) (hfr i)]
end PullbackParallel

section WeingartenForms
variable (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
section HypWeingartenDefs
variable (Nvec : Π x : M, TangentSpace J (ι x))
/-- Scalar second fundamental form `'σ(X, Y) = g(A*_N X, Y)` (`main.tex:830, 835`). -/
def hypScalarSecondFund (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((inducedMetric gN ι hinj).inner x).comp
    (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x))
/-- Pointwise evaluation of `hypScalarSecondFund`. -/
theorem hypScalarSecondFund_apply (x : M) (u v : TangentSpace I x) :
    hypScalarSecondFund gN ι hinj covN Nvec x u v = (inducedMetric gN ι hinj).inner x
      (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u) v := by
  rw [hypScalarSecondFund]; rfl
/-- Compatibility `'σ(u, v) = g~(σ(u, v), N)`. -/
theorem hypScalarSecondFund_eq_inner_secondFundForm (x : M) (u v : TangentSpace I x) :
    hypScalarSecondFund gN ι hinj covN Nvec x u v =
      gN.inner (ι x) (secondFundForm gN ι hinj covN x u v) (Nvec x) := by
  rw [hypScalarSecondFund_apply, (inducedMetric gN ι hinj).symm,
    ← inner_secondFundForm_eq_shapeOp_dual]
/-- Normal connection `1`-form `κ(X) = g~(D_X N, N)` (`main.tex:831`). -/
def kappaForm (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (gN.inner (ι x) (Nvec x)).comp (normalCov gN ι hinj covN Nvec x)
/-- Pointwise evaluation of `kappaForm`. -/
@[simp] theorem kappaForm_apply (x : M) (u : TangentSpace I x) : kappaForm gN ι hinj covN Nvec x u =
    gN.inner (ι x) (normalCov gN ι hinj covN Nvec x u) (Nvec x) := by
  rw [kappaForm, ContinuousLinearMap.comp_apply, gN.symm]
/-- Smoothness of `κ` as a `1`-form on `M`. -/
theorem contMDiff_kappaForm [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covN ∞]
    (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun x : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (Nvec x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] ℝ)) ∞ (fun x : M ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (kappaForm gN ι hinj covN Nvec x)) :=
  contMDiff_oneForm _ fun _ hU x ↦ (contMDiff_pullback_inner gN ι hNdiff
    (contMDiff_normalCov_apply gN ι hinj covN hNdiff hU) x).congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)
end HypWeingartenDefs
section WeingartenGauss
variable (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  {Nvec : Π x : M, TangentSpace J (ι x)} {x : M} (hNn : IsNormalVector gN ι x (Nvec x))
  (hNunit : gN.inner (ι x) (Nvec x) (Nvec x) = 1)
include hdim hNn hNunit
/-- Hypersurface second fundamental form `σ(u, v) = g(A*_N u, v) N`. -/
theorem secondFundForm_eq_hypScalarSecondFund_smul (u v : TangentSpace I x) :
    secondFundForm gN ι hinj covN x u v = (inducedMetric gN ι hinj).inner x
        (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u) v •
      Nvec x := by
  have hs := isNormalVector_eq_inner_smul_unitNormal gN ι hinj hdim hNn hNunit
    (isNormalVector_secondFundForm gN ι hinj covN x u v)
  rwa [← hypScalarSecondFund_eq_inner_secondFundForm, hypScalarSecondFund_apply] at hs
/-- Equation `(26)` (`main.tex:838`): `∇~_X (dι Y) = dι(∇_X Y) + g(A*_N X, Y) N`. -/
theorem eq26 {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    ((covN.pullback I ι) (fun y : M ↦ (mfderiv I J ι y (Y y) :
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u : TangentSpace J (ι x)) =
      mfderiv I J ι x (inducedCov gN ι hinj covN Y x u) + (inducedMetric gN ι hinj).inner x
        (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u)
        (Y x) • Nvec x := by
  rw [gaussFormula gN ι hinj covN hY u,
    secondFundForm_eq_hypScalarSecondFund_smul gN ι hinj covN hdim hNn hNunit]
/-- Equation `(28)` (`main.tex:844`): `∇~*_X (dι Y) = dι(∇*_X Y) + g(A_N X, Y) N`. -/
theorem eq28 {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    (((gN.toNondegenerateMetric.conjugateConnection covN).pullback I ι) (fun y : M ↦
        (mfderiv I J ι y (Y y) : ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y))
        x u : TangentSpace J (ι x)) = mfderiv I J ι x (inducedCov gN ι hinj
          (gN.toNondegenerateMetric.conjugateConnection covN) Y x u) +
        (inducedMetric gN ι hinj).inner x (shapeOp gN ι hinj covN x (Nvec x) u) (Y x) •
          Nvec x := by
  simpa only [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection] using
    eq26 gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) hdim hNn hNunit hY u
end WeingartenGauss
/-- Normal covariant derivative of a unit normal field: `D_X N = κ(X) N`. -/
theorem normalCov_unitNormal (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
    (Nvec : Π x : M, TangentSpace J (ι x)) {x : M} (hNn : IsNormalVector gN ι x (Nvec x))
    (hNunit : gN.inner (ι x) (Nvec x) (Nvec x) = 1) (u : TangentSpace I x) :
    normalCov gN ι hinj covN Nvec x u = kappaForm gN ι hinj covN Nvec x u • Nvec x := by
  have hs := isNormalVector_eq_inner_smul_unitNormal gN ι hinj hdim hNn hNunit
    (isNormalVector_normalCov gN ι hinj covN Nvec x u)
  rwa [← kappaForm_apply] at hs
/-- Duality `κ* = -κ` (`main.tex:836`). -/
theorem kappaForm_dual {Nvec : Π x : M, TangentSpace J (ι x)} {x : M}
    (hNdiff : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y : M ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Nvec y)) x)
    (hNn : IsNormalVector gN ι x (Nvec x)) (hNunit : ∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1)
    (u : TangentSpace I x) : kappaForm gN ι hinj
      (gN.toNondegenerateMetric.conjugateConnection covN) Nvec x u =
      -kappaForm gN ι hinj covN Nvec x u := by
  have h := mvfderiv_inner_normal gN ι hinj covN hNdiff hNdiff hNn hNn u
  simp only [show (fun y ↦ gN.inner (ι y) (Nvec y) (Nvec y)) = fun _ ↦ 1 from funext hNunit,
    mvfderiv_const, zero_apply, gN.symm (ι x) (Nvec x), ← kappaForm_apply] at h; linarith
section WeingartenNormal
variable (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  {Nvec : Π x : M, TangentSpace J (ι x)} {x : M}
  (hNdiff : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y : M ↦ TotalSpace.mk' E_N
    (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Nvec y)) x)
  (hNn : ∀ y, IsNormalVector gN ι y (Nvec y))
include hdim hNdiff hNn
/-- Equation `(27)` (`main.tex:841`): `∇~_X N = -dι(A_N X) + κ(X) N`. -/
theorem eq27 (hNunit : gN.inner (ι x) (Nvec x) (Nvec x) = 1) (u : TangentSpace I x) :
    ((covN.pullback I ι) (Nvec : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
        x u : TangentSpace J (ι x)) = -mfderiv I J ι x (shapeOp gN ι hinj covN x (Nvec x) u) +
      kappaForm gN ι hinj covN Nvec x u • Nvec x := by
  rw [weingartenFormula gN ι hinj covN hNdiff (Filter.Eventually.of_forall hNn),
    normalCov_unitNormal gN ι hinj covN hdim Nvec (hNn x) hNunit]
/-- Equation `(29)` (`main.tex:847`): `∇~*_X N = -dι(A*_N X) - κ(X) N`. -/
theorem eq29 (hNunit : ∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1) (u : TangentSpace I x) :
    (((gN.toNondegenerateMetric.conjugateConnection covN).pullback I ι)
        (Nvec : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x u :
          TangentSpace J (ι x)) = -mfderiv I J ι x (shapeOp gN ι hinj
          (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u) -
        kappaForm gN ι hinj covN Nvec x u • Nvec x := by
  rw [eq27 gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) hdim hNdiff hNn (hNunit x),
    kappaForm_dual gN ι hinj covN hNdiff (hNn x) hNunit, neg_smul, sub_eq_add_neg]
end WeingartenNormal
end WeingartenForms

section TangentialProductProp
variable [instT2M : T2Space M] (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1)
  (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
  (S : AlmostProductLikeStructure J N gN) (hloc : IsLocallyProductLike S covN)
  {Nvec : Π x : M, TangentSpace J (ι x)}
  (hNdiff : ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun x : M ↦ TotalSpace.mk' E_N
    (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x (Nvec x)))
  (hNn : ∀ x, IsNormalVector gN ι x (Nvec x))
  (hNunit : ∀ x, gN.inner (ι x) (Nvec x) (Nvec x) = 1) (htan : IsTangentialHypersurface gN ι S Nvec)
include instT2M hdim hloc hNdiff hNn hNunit htan
private theorem pullback_F_unitNormal_eq (x : M) (u : TangentSpace I x) :
    mfderiv I J ι x (inducedCov gN ι hinj covN (hypXi gN ι hinj S Nvec) x u) +
        hypEta gN ι hinj S Nvec x (shapeOp gN ι hinj
          (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u) • Nvec x =
      mfderiv I J ι x (-hypPhi gN ι hinj S x (shapeOp gN ι hinj covN x (Nvec x) u) +
          kappaForm gN ι hinj covN Nvec x u • hypXi gN ι hinj S Nvec x) -
        hypEtaStar gN ι hinj S Nvec x (shapeOp gN ι hinj covN x (Nvec x) u) • Nvec x := by
  have hNx := (hNdiff x).mdifferentiableAt (by simp)
  have h := pullback_F_apply_eq_F_pullback gN ι covN S hloc hNx u
  change ((covN.pullback I ι) (fun y ↦ (S.F (ι y) (Nvec y) : Pb ι y)) x u :
      TangentSpace J (ι x)) = S.F (ι x) ((covN.pullback I ι) (Nvec : Π y : M, Pb ι y) x u) at h
  rw [show (fun y ↦ (S.F (ι y) (Nvec y) : Pb ι y)) = fun y ↦ (mfderiv I J ι y
        (hypXi gN ι hinj S Nvec y) : Pb ι y) from funext fun y ↦ (eq14 gN ι hinj hdim S hNn hNunit
        htan y).1, eq26 gN ι hinj covN hdim (hNn x) (hNunit x)
      (((contMDiff_hypXi gN ι hinj S Nvec hNdiff) x).mdifferentiableAt (by simp)) u, ← hypEta_apply,
    eq27 gN ι hinj covN hdim hNx hNn (hNunit x) u, map_add, map_neg, map_smul,
    eq15 gN ι hinj hdim S (hNn x) (hNunit x), (eq14 gN ι hinj hdim S hNn hNunit htan x).1] at h
  rw [h, map_add, map_neg, map_smul]; abel
/-- `prop:5a` equation `(32)` (`main.tex:853`): `∇_X ξ = -φ(A_N X) + κ(X) ξ`. -/
theorem eq32 (x : M) (u : TangentSpace I x) :
    inducedCov gN ι hinj covN (hypXi gN ι hinj S Nvec) x u =
      -hypPhi gN ι hinj S x (shapeOp gN ι hinj covN x (Nvec x) u) +
        kappaForm gN ι hinj covN Nvec x u • hypXi gN ι hinj S Nvec x := by
  simpa only [map_add, map_sub, map_smul, tanProj_mfderiv, (hNn x).tanProj_eq_zero, smul_zero,
    add_zero, sub_zero] using congrArg (tanProj gN ι hinj x)
    (pullback_F_unitNormal_eq gN ι hinj hdim covN S hloc hNdiff hNn hNunit htan x u)
/-- `prop:5a` equation `(34)` (`main.tex:856`): `∇*_X ξ* = -φ*(A*_N X) - κ(X) ξ*`. -/
theorem eq34 (x : M) (u : TangentSpace I x) :
    inducedCov gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
        (hypXi gN ι hinj S.dual Nvec) x u = -hypPhi gN ι hinj S.dual x (shapeOp gN ι hinj
          (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u) -
        kappaForm gN ι hinj covN Nvec x u • hypXi gN ι hinj S.dual Nvec x := by
  have h := eq32 gN ι hinj hdim (gN.toNondegenerateMetric.conjugateConnection covN) S.dual
    ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) hNdiff hNn hNunit
    ((isTangentialHypersurface_iff_dual gN ι S Nvec).mp htan) x u
  rwa [kappaForm_dual gN ι hinj covN ((hNdiff x).mdifferentiableAt (by simp)) (hNn x) hNunit u,
    neg_smul, ← sub_eq_add_neg] at h
/-- `prop:5a` equation `(33ab)` part 1 (`main.tex:859`): `η(A*_N X) + η*(A_N X) = 0`. -/
theorem eq33ab_1 (x : M) (u : TangentSpace I x) :
    hypEta gN ι hinj S Nvec x
        (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u) +
      hypEtaStar gN ι hinj S Nvec x (shapeOp gN ι hinj covN x (Nvec x) u) = 0 := by
  have h := congrArg (fun v ↦ gN.inner (ι x) v (Nvec x))
    (pullback_F_unitNormal_eq gN ι hinj hdim covN S hloc hNdiff hNn hNunit htan x u)
  simp only [map_add, add_apply, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    (hNn x).inner_mfderiv_eq_zero, hNunit x, mul_one] at h; linarith
/-- `prop:5a` equation `(33ab)` part 2 (`main.tex:859`): `A_N ξ* + A*_N ξ = 0`. -/
theorem eq33ab_2 (x : M) : shapeOp gN ι hinj covN x (Nvec x) (hypXi gN ι hinj S.dual Nvec x) +
    shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x)
      (hypXi gN ι hinj S Nvec x) = 0 := by
  let gM := inducedMetric gN ι hinj; have hstat := ((isLocallyProductLike_def S covN).mp hloc).1
  refine (gM.toNondegenerateMetric.nondegenerate x).1 _ fun u ↦ ?_
  change (gM.toNondegenerateMetric x) (_ + _) u = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_add, add_apply,
    shapeOp_self_adjoint gN ι hinj
      ((gN.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff covN).mpr
        hstat).isTorsionFree x (Nvec x),
    shapeOp_dual_self_adjoint gN ι hinj hstat.isTorsionFree x (Nvec x),
    gM.symm x (hypXi gN ι hinj S.dual Nvec x), gM.symm x (hypXi gN ι hinj S Nvec x),
    ← hypEtaStar_apply, ← hypEta_apply, add_comm]
  exact eq33ab_1 gN ι hinj hdim covN S hloc hNdiff hNn hNunit htan x u
/-- `prop:5a` equation `(33)` (`main.tex:862`): `κ(X) = η*(∇_X ξ) = -η(∇*_X ξ*)`. -/
theorem eq33 (x : M) (u : TangentSpace I x) : kappaForm gN ι hinj covN Nvec x u =
      hypEtaStar gN ι hinj S Nvec x (inducedCov gN ι hinj covN (hypXi gN ι hinj S Nvec) x u) ∧
    kappaForm gN ι hinj covN Nvec x u = -hypEta gN ι hinj S Nvec x
      (inducedCov gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
        (hypXi gN ι hinj S.dual Nvec) x u) :=
  ⟨by rw [eq32 gN ι hinj hdim covN S hloc hNdiff hNn hNunit htan x u, map_add, map_neg, map_smul,
        eq22 gN ι hinj hdim S hNn hNunit htan x,
        hypEtaStar_hypXi gN ι hinj hdim S hNn hNunit htan x]
      ring,
   by rw [eq34 gN ι hinj hdim covN S hloc hNdiff hNn hNunit htan x u, map_sub, map_neg, map_smul,
        eq24 gN ι hinj hdim S hNn hNunit htan x,
        hypEta_hypXi_dual gN ι hinj hdim S hNn hNunit htan x]
      ring⟩
/-- `prop:8a` (`main.tex:877`): `(∇_X φ) Y = g(A*_N X, Y) ξ + η*(Y) A_N X`. -/
theorem eq40 (x : M) (u v : TangentSpace I x) :
    covDerivF gN ι hinj covN S x u v = (inducedMetric gN ι hinj).inner x
        (shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u) v •
        hypXi gN ι hinj S Nvec x +
      hypEtaStar gN ι hinj S Nvec x v • shapeOp gN ι hinj covN x (Nvec x) u := by
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E_M v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I E_M v
  have hv : V x = v := FiberBundle.extend_apply_self E_M v; let Nvec' : Π y : M, Pb ι y := Nvec
  have hNx : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N (E := Pb ι) y
      (Nvec' y)) x := (hNdiff x).mdifferentiableAt (by simp)
  let φV : Π y : M, TangentSpace I y := fun y ↦ submF gN ι hinj S y (V y)
  have hφV : MDiffAt (T% φV) x := mdifferentiableAt_submF_apply gN ι hinj S hV
  let dφV : Π y : M, Pb ι y := fun y ↦ mfderiv I J ι y (φV y)
  let ηsV : M → ℝ := fun y ↦ hypEtaStar gN ι hinj S Nvec y (V y)
  have hηsV : MDiffAt ηsV x :=
    ((inducedMetric gN ι hinj).toNondegenerateMetric.mdifferentiableAt_apply hV
      (((contMDiff_hypXi gN ι hinj S.dual Nvec hNdiff) x).mdifferentiableAt
        (by simp))).congr_of_eventuallyEq
      (.of_forall fun y ↦ by dsimp only [ηsV]; rw [hypEtaStar_apply]; simp)
  let a : TangentSpace J (ι x) := (covN.pullback I ι) dφV x u
  let b : TangentSpace J (ι x) := (covN.pullback I ι) (ηsV • Nvec') x u
  have hpb_smul : tanProj gN ι hinj x b =
      -(hypEtaStar gN ι hinj S Nvec x v • shapeOp gN ι hinj covN x (Nvec x) u) := by
    have hleb := congrArg (fun L : TangentSpace I x →L[ℝ] Pb ι x ↦ L u)
      ((covN.pullback I ι).isCovariantDerivativeOnUniv.leibniz hNx hηsV (Set.mem_univ x))
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleb
    let t1 : TangentSpace J (ι x) := (covN.pullback I ι) Nvec' x u
    let t2 : TangentSpace J (ι x) := Nvec x
    change b = ηsV x • t1 + mvfderiv I ηsV x u • t2 at hleb
    rw [hleb, map_add, map_smul, map_smul]; dsimp only [t1, t2]
    rw [(hNn x).tanProj_eq_zero, smul_zero, add_zero, eq27 gN ι hinj covN hdim hNx hNn (hNunit x) u,
      map_add, map_neg, map_smul, tanProj_mfderiv, (hNn x).tanProj_eq_zero, smul_zero, add_zero,
      smul_neg]; simp [ηsV, hv, Nvec']
  have hmain := congrArg (tanProj gN ι hinj x)
    (pullback_F_apply_eq_F_pullback gN ι covN S hloc (mdifferentiableAt_mfderiv_comp ι hV) u)
  rw [show (fun y ↦ (S.F (ι y) (mfderiv I J ι y (V y)) : Pb ι y)) = dφV + ηsV • Nvec' from
      funext fun y ↦ eq15 gN ι hinj hdim S (hNn y) (hNunit y) (V y),
    show ((covN.pullback I ι) (dφV + ηsV • Nvec') x u : TangentSpace J (ι x)) = a + b by
      rw [(covN.pullback I ι).isCovariantDerivativeOnUniv.add
        (mdifferentiableAt_mfderiv_comp ι hφV) (hηsV.smul_section hNx) (Set.mem_univ x)]; rfl,
    map_add, show tanProj gN ι hinj x a = inducedCov gN ι hinj covN φV x u by
      dsimp only [a]
      rw [gaussFormula gN ι hinj covN hφV u, map_add, tanProj_mfderiv, tanProj_secondFundForm,
        add_zero], hpb_smul, ← sub_eq_add_neg, eq26 gN ι hinj covN hdim (hNn x) (hNunit x) hV u, hv,
    map_add, map_smul, (eq14 gN ι hinj hdim S hNn hNunit htan x).1, map_add, map_smul,
    tanProj_mfderiv, ← submF_apply] at hmain
  dsimp only [φV] at hmain; rw [← hv, covDerivF_apply gN ι hinj covN S hV u, hv, sub_eq_iff_eq_add,
    eq_add_of_sub_eq hmain]; abel
/-- `prop:8a` (`main.tex:880`): `(∇*_X φ*) Y = g(A_N X, Y) ξ* + η(Y) A*_N X`. -/
theorem eq42 (x : M) (u v : TangentSpace I x) :
    covDerivF gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) S.dual x u v =
      (inducedMetric gN ι hinj).inner x (shapeOp gN ι hinj covN x (Nvec x) u) v •
          hypXi gN ι hinj S.dual Nvec x +
        hypEta gN ι hinj S Nvec x v •
          shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) x (Nvec x) u := by
  simpa only [gN.toNondegenerateMetric.conjugateConnection_conjugateConnection, hypEtaStar_dual_eq]
    using eq40 gN ι hinj hdim (gN.toNondegenerateMetric.conjugateConnection covN) S.dual
      ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) hNdiff hNn hNunit
      ((isTangentialHypersurface_iff_dual gN ι S Nvec).mp htan) x u v
end TangentialProductProp
end HypersurfaceGeom
end HypersurfaceBase

end Papers.arxiv_2212_02862

end
