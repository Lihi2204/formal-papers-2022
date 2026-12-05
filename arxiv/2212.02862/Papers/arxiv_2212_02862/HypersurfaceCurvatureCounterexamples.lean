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

public import Papers.arxiv_2212_02862.HypersurfaceCurvature

import PaperLib.Geometry.Riemannian.PullbackConnection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Counterexamples for Literal `(Tk:1)` and Literal `Thm 1006–1010`

Explicit model-space counterexamples establishing the literal disproofs in Section 5 of
Erkan--Takano--Gülbahar (`main.tex:979, 1006–1010`):

- `tk_1_counterexample` / `tk_1_literal_disproof`: `3`-dimensional tangential hypersurface in flat
  Euclidean `ℝ⁴` with `F = diag(1, 1, -1, -1)` and `c = 0` refuting literal `(Tk:1)`
  (`R(X, Y)(φ Z)` on the LHS).
- `thm_1006_dim_one_counterexample` / `thm_1006_literal_disproof`: global `1`-dimensional totally
  geodesic tangential hypersurface in `(ℝ², g = [[2 + y², 1], [1, 2 + x²]])` with `F = diag(1, -1)`
  and `c = 1 / 2 ≠ 0` showing `2 ≤ dim M` is sharp in `thm_1006_sharp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### 1. Model-Space Pullback Helpers and Literal `(Tk:1)` Disproof (`main.tex:979`) -/

section ModelSpacePullbackHelpers
private def constVS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a z : E) :
    TangentSpace 𝓘(ℝ, E) z := (NormedSpace.fromTangentSpace z).symm a
private theorem from_constVS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a z : E) :
    NormedSpace.fromTangentSpace z (constVS a z) = a := ContinuousLinearEquiv.apply_symm_apply _ a
private theorem contMDiff_constVS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (constVS a)) := by
  refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 ?_
  change ContDiff ℝ ∞ (fun z : E ↦ (constVS a z : E))
  rw [show (fun z : E ↦ (constVS a z : E)) = fun _ ↦ a from
    funext fun z ↦ NormedSpace.fromTangentSpace_symm_apply z a]; exact contDiff_const
private theorem leviCivita_constVS {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E (constVS a) x v = 0 := by
  rw [show (constVS a : Π z : E, TangentSpace 𝓘(ℝ, E) z) = fun _ ↦ a from
    funext fun z ↦ NormedSpace.fromTangentSpace_symm_apply z a,
    leviCivitaConnection_const_model_space a x, zero_apply]
private theorem contMDiff_pullback_model_space
    {E_M E_N : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    (ι : C^∞⟮𝓘(ℝ, E_M), E_M; 𝓘(ℝ, E_N), E_N⟯) {s : E_M → E_N} (hs : ContDiff ℝ ∞ s) :
    ContMDiff 𝓘(ℝ, E_M) (𝓘(ℝ, E_M).prod 𝓘(ℝ, E_N)) ∞ (fun y : E_M ↦ TotalSpace.mk' E_N
      (E := (ι : E_M → E_N) *ᵖ (TangentSpace 𝓘(ℝ, E_N) : E_N → Type _)) y
      ((NormedSpace.fromTangentSpace (ι y)).symm (s y))) := by
  let b := Module.finBasis ℝ E_N
  have hfrPb (i) : ContMDiff 𝓘(ℝ, E_M) (𝓘(ℝ, E_M).prod 𝓘(ℝ, E_N)) ∞ (fun y : E_M ↦ TotalSpace.mk'
      E_N (E := (ι : E_M → E_N) *ᵖ (TangentSpace 𝓘(ℝ, E_N) : E_N → Type _)) y
      (constVS (b i) (ι y))) := (Bundle.Pullback.contMDiff_iff ι ι.contMDiff).2
    ⟨contMDiff_id, ((contMDiff_constVS (b i)).comp ι.contMDiff).congr fun _ ↦ rfl⟩
  refine (ContMDiff.sum_section (s := Finset.univ) fun i _ ↦ (((LinearMap.toContinuousLinearMap
    (b.coord i)).contDiff.comp hs).contMDiff).smul_section (hfrPb i)).congr fun y ↦
      congrArg (TotalSpace.mk' E_N y) ((NormedSpace.fromTangentSpace (ι y)).injective <| by
        change s y = NormedSpace.fromTangentSpace (ι y) (∑ i, b.coord i (s y) • constVS (b i) (ι y))
        rw [map_sum]; simp_rw [map_smul, from_constVS]; exact (b.sum_repr (s y)).symm)
private theorem pullback_leviCivita_model_space
    {E_M E_N : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    [NormedAddCommGroup E_N] [InnerProductSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    (ι : C^∞⟮𝓘(ℝ, E_M), E_M; 𝓘(ℝ, E_N), E_N⟯) {s : E_M → E_N} {x : E_M}
    (hs : DifferentiableAt ℝ s x) (u : TangentSpace 𝓘(ℝ, E_M) x) :
    NormedSpace.fromTangentSpace (ι x)
      ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E_N) E_N).pullback 𝓘(ℝ, E_M) ι
        (fun y : E_M ↦ ((NormedSpace.fromTangentSpace (ι y)).symm (s y) :
          ((ι : E_M → E_N) *ᵖ (TangentSpace 𝓘(ℝ, E_N) : E_N → Type _)) y)) x u) =
      fderiv ℝ s x (NormedSpace.fromTangentSpace x u) := by
  let b := Module.finBasis ℝ E_N; let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E_N) E_N
  let pb := cov.pullback 𝓘(ℝ, E_M) ι; let c (i) (y : E_M) : ℝ := b.coord i (s y)
  let frPb (i) : Π y : E_M,
      ((ι : E_M → E_N) *ᵖ (TangentSpace 𝓘(ℝ, E_N) : E_N → Type _)) y :=
    fun y ↦ constVS (b i) (ι y)
  have hc (i) : MDiffAt (c i) x :=
    ((LinearMap.toContinuousLinearMap (b.coord i)).differentiableAt.comp x hs).mdifferentiableAt
  have hfrPb (i) : MDifferentiableAt 𝓘(ℝ, E_M) (𝓘(ℝ, E_M).prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (ι : E_M → E_N) *ᵖ
        (TangentSpace 𝓘(ℝ, E_N) : E_N → Type _)) y (frPb i y)) x :=
    ((contMDiff_pullback_model_space ι (contDiff_const (c := b i))) x).mdifferentiableAt (by simp)
  have hs_eq : (fun y : E_M ↦ ((NormedSpace.fromTangentSpace (ι y)).symm (s y) :
      ((ι : E_M → E_N) *ᵖ (TangentSpace 𝓘(ℝ, E_N) : E_N → Type _)) y)) = ∑ i, c i • frPb i := by
    funext y; apply (NormedSpace.fromTangentSpace (ι y)).injective
    have hsum_y : ((∑ i, c i • frPb i) y : TangentSpace 𝓘(ℝ, E_N) (ι y)) =
        ∑ i, c i y • constVS (b i) (ι y) := by
      simp only [Finset.sum_apply, Pi.smul_apply']; rfl
    rw [hsum_y, map_sum]; simp_rw [map_smul, from_constVS]; exact (b.sum_repr (s y)).symm
  have hsum := congrArg (fun L : TangentSpace 𝓘(ℝ, E_M) x →L[ℝ] ((ι : E_M → E_N) *ᵖ
      (TangentSpace 𝓘(ℝ, E_N) : E_N → Type _)) x ↦ L u)
    (TauCeti.Manifold.covariantDerivative_sum (s := Finset.univ)
      pb.isCovariantDerivativeOnUniv (Set.mem_univ x) fun i _ ↦ (hc i).smul_section (hfrPb i))
  simp only [FunLike.coe_sum, Finset.sum_apply] at hsum; rw [hs_eq]
  let term : Fin (Module.finrank ℝ E_N) → TangentSpace 𝓘(ℝ, E_N) (ι x) :=
    fun i ↦ pb (c i • frPb i) x u
  have h0 : (pb (∑ i, c i • frPb i) x u : TangentSpace 𝓘(ℝ, E_N) (ι x)) = ∑ i, term i := hsum
  rw [show NormedSpace.fromTangentSpace (ι x) (pb (∑ i, c i • frPb i) x u) =
      NormedSpace.fromTangentSpace (ι x) (∑ i, term i) from
    congrArg (NormedSpace.fromTangentSpace (ι x)) h0, map_sum]
  have hterm (i : Fin (Module.finrank ℝ E_N)) :
      NormedSpace.fromTangentSpace (ι x) (term i) =
        b.coord i (fderiv ℝ s x (NormedSpace.fromTangentSpace x u)) • b i := by
    have hleb := congrArg (fun L : TangentSpace 𝓘(ℝ, E_M) x →L[ℝ] ((ι : E_M → E_N) *ᵖ
        (TangentSpace 𝓘(ℝ, E_N) : E_N → Type _)) x ↦ L u)
      (pb.isCovariantDerivativeOnUniv.leibniz (hfrPb i) (hc i) (Set.mem_univ x))
    let v1 : TangentSpace 𝓘(ℝ, E_N) (ι x) := pb (frPb i) x u
    have h0' : v1 = 0 :=
      (CovariantDerivative.pullback_comp_apply cov ι (ι.contMDiff.mdifferentiable (by simp) x)
        ((contMDiff_constVS (b i) (ι x)).mdifferentiableAt (by simp)) u).trans
        (leviCivita_constVS (b i) (ι x) _)
    have hcd : mvfderiv 𝓘(ℝ, E_M) (c i) x u =
        b.coord i (fderiv ℝ s x (NormedSpace.fromTangentSpace x u)) := by
      have hfd := (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp x hs.hasFDerivAt
      rw [TauCeti.mvfderiv_eq_fderiv_apply, show c i = (b.coord i).toContinuousLinearMap ∘ s from
        rfl, hfd.fderiv]; rfl
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleb
    have hleb' : term i =
        c i x • v1 + mvfderiv 𝓘(ℝ, E_M) (c i) x u • constVS (b i) (ι x) := hleb
    simp only [hleb', map_smul, h0', smul_zero, zero_add, hcd, from_constVS]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  exact b.sum_repr (fderiv ℝ s x (NormedSpace.fromTangentSpace x u))
private def modelEndo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E)
    (x : E) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap.comp
    (T.comp (NormedSpace.fromTangentSpace x).toContinuousLinearMap)
private theorem modelEndo_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) (u : TangentSpace 𝓘(ℝ, E) x) :
    NormedSpace.fromTangentSpace x (modelEndo T x u) = T (NormedSpace.fromTangentSpace x u) := by
  dsimp [modelEndo]; simp
private theorem contMDiff_modelEndo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] E) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x : E ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y) x
      (modelEndo T x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, E)) (F := E) (V := TangentSpace 𝓘(ℝ, E))
    (G := E) (W := TangentSpace 𝓘(ℝ, E)) (modelEndo T)).2 fun X hX ↦ ?_
  rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
  rw [show (fun x : E ↦ (modelEndo T x (X x) : E)) = T ∘ (fun x ↦ (X x : E)) from funext fun x ↦ by
    have h := modelEndo_apply T x (X x)
    rwa [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply] at h]
  exact T.contDiff.comp hX
private theorem leviCivita_modelEndo_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : E →L[ℝ] E)
    {Y : Π x : E, TangentSpace 𝓘(ℝ, E) x} {x : E} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E (fun y ↦ modelEndo T y (Y y)) x v =
      modelEndo T x (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E Y x v) := by
  have hYd := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
  have hTY : ∀ y, (modelEndo T y (Y y) : E) = T (Y y) := fun y ↦ by
    have h := modelEndo_apply T y (Y y)
    rwa [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply] at h
  apply (NormedSpace.fromTangentSpace x).injective
  have h1 := leviCivitaConnection_eq_fderiv_model_space (x := x)
    ((T.differentiableAt.comp x hYd).congr_of_eventuallyEq (Filter.Eventually.of_forall hTY))
    (NormedSpace.fromTangentSpace x v)
  have h2 := leviCivitaConnection_eq_fderiv_model_space hYd (NormedSpace.fromTangentSpace x v)
  have hcasts (z w : E) :
      (tangentSpaceCastModel 𝓘(ℝ, E) z).symm w = (NormedSpace.fromTangentSpace z).symm w := rfl
  rw [hcasts, ContinuousLinearEquiv.symm_apply_apply] at h1 h2
  have hf : fderiv ℝ (fun y ↦ modelEndo T y (Y y)) x = T.comp (fderiv ℝ Y x) :=
    ((T.hasFDerivAt.comp x hYd.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hTY)).fderiv
  change tangentSpaceCastModel 𝓘(ℝ, E) x _ = _
  rw [h1, hf, ContinuousLinearMap.comp_apply, ← h2, modelEndo_apply]; rfl
private theorem isNormalVector_of_inner_mfderiv
    {E_M H_M M E_N H_N N : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    [FiniteDimensional ℝ E_M] [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M}
    [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M] [NormedAddCommGroup E_N]
    [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N] [TopologicalSpace H_N]
    {J : ModelWithCorners ℝ E_N H_N} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {x : M} {v : TangentSpace J (ι x)}
    (h : ∀ u : TangentSpace I x, gN.inner (ι x) (mfderiv I J ι x u) v = 0) :
    IsNormalVector gN ι x v := by
  rw [isNormalVector_iff_tanProj_eq_zero gN ι hinj]
  refine ((inducedMetric gN ι hinj).toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
  change ((inducedMetric gN ι hinj).toNondegenerateMetric x) u (tanProj gN ι hinj x v) = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, inner_inducedMetric_tanProj_right, h u]
private theorem isPointwiseNontrivial_modelEndo {n : ℕ}
    {gN : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) y)}
    (S : AlmostProductLikeStructure (𝓡 n) (EuclideanSpace ℝ (Fin n)) gN)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hF : ∀ x, S.F x = modelEndo T x) (kp kn : Fin n)
    (hp : T (EuclideanSpace.single kp 1) = EuclideanSpace.single kp 1)
    (hn : T (EuclideanSpace.single kn 1) = -(EuclideanSpace.single kn 1)) :
    S.IsPointwiseNontrivial := by
  rw [AlmostProductLikeStructure.isPointwiseNontrivial_iff]; intro x
  have h0 (k : Fin n) : constVS (EuclideanSpace.single k 1) x ≠ 0 := fun h ↦ by
    have h' := congrArg (fun z ↦ NormedSpace.fromTangentSpace x z k) h
    simp [from_constVS, EuclideanSpace.single] at h'
  have he (k : Fin n) (s : ℝ) (hs : T (EuclideanSpace.single k 1) = s • EuclideanSpace.single k 1) :
      S.F x (constVS (EuclideanSpace.single k 1) x) = s • constVS (EuclideanSpace.single k 1) x :=
    (NormedSpace.fromTangentSpace x).injective <| by
      rw [hF x, modelEndo_apply, map_smul, from_constVS, hs]
  refine ⟨fun h ↦ h0 kn ?_, fun h ↦ h0 kp ?_⟩
  · exact (smul_eq_zero.mp (show (2 : ℝ) • constVS (EuclideanSpace.single kn 1) x = 0 by
      rw [two_smul ℝ, add_eq_zero_iff_eq_neg]
      simpa [h] using he kn (-1) (by simpa using hn))).resolve_left two_ne_zero
  · exact (smul_eq_zero.mp (show (2 : ℝ) • constVS (EuclideanSpace.single kp 1) x = 0 by
      rw [two_smul ℝ, add_eq_zero_iff_eq_neg]
      simpa [h] using (he kp 1 (by simpa using hp)).symm)).resolve_left two_ne_zero
private theorem isNontrivial_of_pointwise {E_N H_N N : Type*} [NormedAddCommGroup E_N]
    [NormedSpace ℝ E_N] [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N}
    [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N] [Nonempty N]
    {gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y)}
    (S : AlmostProductLikeStructure J N gN) (hpw : S.IsPointwiseNontrivial) : S.IsNontrivial :=
  let ⟨x⟩ := ‹Nonempty N›; (AlmostProductLikeStructure.isNontrivial_iff S).mpr
    ⟨⟨x, ((AlmostProductLikeStructure.isPointwiseNontrivial_iff S).mp hpw x).1⟩,
      ⟨x, ((AlmostProductLikeStructure.isPointwiseNontrivial_iff S).mp hpw x).2⟩⟩
private theorem contDiff_proj_comp {n : ℕ} (i : Fin n) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y i)) :=
  hf.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞))
private theorem hasFDerivAt_proj_comp {n : ℕ} (i : Fin n) {f : ℝ → ℝ} {f' : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : HasDerivAt f f' (x i)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y i))
      (f' • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  simpa [Function.comp_def] using hf.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
end ModelSpacePullbackHelpers

section Tk1Counterexample
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private def e4 (i : Fin 4) : E4 := EuclideanSpace.single i 1
private def vec4 (a b c d : ℝ) : E4 := a • e4 0 + b • e4 1 + c • e4 2 + d • e4 3
private theorem vec4_coord (a b c d : ℝ) :
    vec4 a b c d 0 = a ∧ vec4 a b c d 1 = b ∧ vec4 a b c d 2 = c ∧ vec4 a b c d 3 = d := by
  simp [vec4, e4, EuclideanSpace.single]
private theorem inner_vec4 (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    inner ℝ (vec4 a₁ b₁ c₁ d₁) (vec4 a₂ b₂ c₂ d₂) = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ + d₁ * d₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [vec4_coord]; ring
private theorem contDiff_vec4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun x ↦ vec4 (a x) (b x) (c x) (d x)) :=
  (((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)).add
    (hd.smul contDiff_const)
private theorem hasFDerivAt_vec4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : E → ℝ} {a' b' c' d' : E →L[ℝ] ℝ} {x : E} (ha : HasFDerivAt a a' x)
    (hb : HasFDerivAt b b' x) (hc : HasFDerivAt c c' x) (hd : HasFDerivAt d d' x) :
    HasFDerivAt (fun y ↦ vec4 (a y) (b y) (c y) (d y))
      (a'.smulRight (e4 0) + b'.smulRight (e4 1) + c'.smulRight (e4 2) + d'.smulRight (e4 3)) x :=
  (((ha.smul_const (e4 0)).add (hb.smul_const (e4 1))).add (hc.smul_const (e4 2))).add
    (hd.smul_const (e4 3))
private def g4 : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun y : E4 ↦ TangentSpace (𝓡 4) y) :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
private theorem g4_inner (x : E4) (u v : TangentSpace (𝓡 4) x) : g4.inner x u v =
    inner ℝ (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) := by
  rw [g4, Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]; rfl
private abbrev cov4 : CovariantDerivative (𝓡 4) E4 (fun y : E4 ↦ TangentSpace (𝓡 4) y) :=
  CovariantDerivative.leviCivitaConnection (𝓡 4) E4
private theorem hg4_nd :
    g4.toNondegenerateMetric = ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 4) E4 := by
  ext p u v; simp [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, g4_inner,
    NormedSpace.fromTangentSpace_apply]; rfl
private theorem hlc4 :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 4) E4).IsLeviCivitaConnection cov4 :=
  ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
    (𝓡 4) E4
private theorem conjugateConnection_cov4 :
    g4.toNondegenerateMetric.conjugateConnection cov4 = cov4 := by
  have hdiff : g4.toNondegenerateMetric.conjugateDiffOneForm cov4 = 0 := by
    funext x; ext z v; rw [← sub_eq_zero]
    refine (g4.toNondegenerateMetric.nondegenerate x).2 _ fun y ↦ ?_
    change g4.toNondegenerateMetric x y
      (g4.toNondegenerateMetric.conjugateDiffOneForm cov4 x z v - 0) = 0
    rw [map_sub, map_zero, sub_zero, g4.toNondegenerateMetric.apply_conjugateDiffOneForm, hg4_nd,
      hlc4.derivBilinearTensor_eq_zero x, zero_apply, zero_apply, zero_apply]
  ext Z x v; rw [g4.toNondegenerateMetric.conjugateConnection_apply, hdiff]; simp
private def F4Model : E4 →L[ℝ] E4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (e4 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (e4 1) -
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (e4 2) -
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (e4 3)
private theorem F4Model_apply (u : E4) : F4Model u = vec4 (u 0) (u 1) (-u 2) (-u 3) := by
  simp only [F4Model, vec4, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, neg_smul]; abel
private def S4 : AlmostProductLikeStructure (𝓡 4) E4 g4 where
  F := modelEndo F4Model; FStar := modelEndo F4Model
  contMDiff_F := contMDiff_modelEndo F4Model; contMDiff_FStar := contMDiff_modelEndo F4Model
  F_sq x u := (NormedSpace.fromTangentSpace x).injective <| by
    ext i; fin_cases i <;> simp [modelEndo_apply, F4Model_apply, vec4_coord]
  inner_F_eq x u v := by
    rw [g4_inner, g4_inner, modelEndo_apply, modelEndo_apply, F4Model_apply, F4Model_apply,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [vec4_coord]
private theorem isLocallyProductLike_S4 : IsLocallyProductLike S4 cov4 := by
  rw [isLocallyProductLike_iff]; refine ⟨?_, fun Y x v hY ↦ leviCivita_modelEndo_comm F4Model hY v⟩
  rw [hg4_nd, ContMDiffNondegenerateMetric.isStatisticalConnection_iff]
  refine ⟨(cov4.isTorsionFree_iff_torsion_eq_zero).mpr hlc4.torsion,
    (ContMDiffNondegenerateMetric.isCodazziPair_def _ _).mpr fun p a b d ↦ ?_⟩
  simp only [ContMDiffNondegenerateMetric.cubicForm_apply, hlc4.derivBilinearTensor_eq_zero p,
    zero_apply]
private theorem satisfiesProductSpaceForm_S4 : SatisfiesProductSpaceForm S4 cov4 0 := by
  rw [satisfiesProductSpaceForm_iff]; intro x u v w
  rw [TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]; simp
private theorem isPointwiseNontrivial_S4 : S4.IsPointwiseNontrivial :=
  isPointwiseNontrivial_modelEndo S4 F4Model (fun _ ↦ rfl) 0 2
    (by ext i; fin_cases i <;> simp [F4Model_apply, vec4_coord, EuclideanSpace.single])
    (by ext i; fin_cases i <;> simp [F4Model_apply, vec4_coord, EuclideanSpace.single])
private def ι4 : C^∞⟮𝓡 3, E3; 𝓡 4, E4⟯ :=
  ⟨fun x : E3 ↦ vec4 ((Real.exp (x 0) + 2) * Real.cos (x 1)) ((Real.exp (x 0) + 2) * Real.sin (x 1))
      ((Real.exp (x 0) + 1) * Real.cos (x 2)) ((Real.exp (x 0) + 1) * Real.sin (x 2)),
    (by have h0 := contDiff_proj_comp (0 : Fin 3) Real.contDiff_exp
        exact contDiff_vec4 ((h0.add contDiff_const).mul (contDiff_proj_comp 1 Real.contDiff_cos))
          ((h0.add contDiff_const).mul (contDiff_proj_comp 1 Real.contDiff_sin))
          ((h0.add contDiff_const).mul (contDiff_proj_comp 2 Real.contDiff_cos))
          ((h0.add contDiff_const).mul (contDiff_proj_comp 2 Real.contDiff_sin)) :
      ContDiff ℝ ∞ _).contMDiff⟩
private theorem mfderiv_ι4 (x : E3) (u : TangentSpace (𝓡 3) x) :
    NormedSpace.fromTangentSpace (ι4 x) (mfderiv (𝓡 3) (𝓡 4) ι4 x u) =
      let u' := NormedSpace.fromTangentSpace x u
      vec4 (Real.exp (x 0) * u' 0 * Real.cos (x 1) - (Real.exp (x 0) + 2) * Real.sin (x 1) * u' 1)
        (Real.exp (x 0) * u' 0 * Real.sin (x 1) + (Real.exp (x 0) + 2) * Real.cos (x 1) * u' 1)
        (Real.exp (x 0) * u' 0 * Real.cos (x 2) - (Real.exp (x 0) + 1) * Real.sin (x 2) * u' 2)
        (Real.exp (x 0) * u' 0 * Real.sin (x 2) +
          (Real.exp (x 0) + 1) * Real.cos (x 2) * u' 2) := by
  have he := hasFDerivAt_proj_comp (0 : Fin 3) (Real.hasDerivAt_exp (x 0))
  have ha := he.add (hasFDerivAt_const (2 : ℝ) x); have hb := he.add (hasFDerivAt_const (1 : ℝ) x)
  have hd : HasFDerivAt (ι4 : E3 → E4) _ x := hasFDerivAt_vec4
    (ha.mul (hasFDerivAt_proj_comp 1 (Real.hasDerivAt_cos (x 1))))
    (ha.mul (hasFDerivAt_proj_comp 1 (Real.hasDerivAt_sin (x 1))))
    (hb.mul (hasFDerivAt_proj_comp 2 (Real.hasDerivAt_cos (x 2))))
    (hb.mul (hasFDerivAt_proj_comp 2 (Real.hasDerivAt_sin (x 2))))
  rw [show NormedSpace.fromTangentSpace (ι4 x) (mfderiv (𝓡 3) (𝓡 4) ι4 x u) =
      fderiv ℝ (ι4 : E3 → E4) x (NormedSpace.fromTangentSpace x u) by
    rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply]; rfl, hd.fderiv]
  ext i; fin_cases i <;> simp [vec4_coord, e4, EuclideanSpace.single] <;> ring
private theorem hinj4 (x : E3) : Function.Injective (mfderiv (𝓡 3) (𝓡 4) ι4 x) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hf : NormedSpace.fromTangentSpace (ι4 x) (mfderiv (𝓡 3) (𝓡 4) ι4 x u) = 0 := by
    rw [hu, map_zero]
  rw [mfderiv_ι4] at hf; dsimp only at hf; set u' := NormedSpace.fromTangentSpace x u
  have hc (i : Fin 4) := congrArg (fun z : E4 ↦ z i) hf
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  simp only [vec4_coord, PiLp.zero_apply] at h0 h1 h2 h3
  have hmul0 : Real.exp (x 0) * u' 0 = 0 := by
    linear_combination Real.cos (x 1) * h0 + Real.sin (x 1) * h1 -
      (Real.exp (x 0) * u' 0) * Real.cos_sq_add_sin_sq (x 1)
  have hu0 : u' 0 = 0 := (mul_eq_zero.mp hmul0).resolve_left (Real.exp_pos _).ne'
  have hmul1 : (Real.exp (x 0) + 2) * u' 1 = 0 := by
    linear_combination -Real.sin (x 1) * h0 + Real.cos (x 1) * h1 -
      ((Real.exp (x 0) + 2) * u' 1) * Real.cos_sq_add_sin_sq (x 1)
  have hu1 : u' 1 = 0 := (mul_eq_zero.mp hmul1).resolve_left (by linarith [Real.exp_pos (x 0)])
  have hmul2 : (Real.exp (x 0) + 1) * u' 2 = 0 := by
    linear_combination -Real.sin (x 2) * h2 + Real.cos (x 2) * h3 -
      ((Real.exp (x 0) + 1) * u' 2) * Real.cos_sq_add_sin_sq (x 2)
  have hu2 : u' 2 = 0 := (mul_eq_zero.mp hmul2).resolve_left (by linarith [Real.exp_pos (x 0)])
  apply (NormedSpace.fromTangentSpace x).injective; rw [map_zero]; ext i; fin_cases i <;> assumption
private def Nvec4 (x : E3) : TangentSpace (𝓡 4) (ι4 x) :=
  (NormedSpace.fromTangentSpace (ι4 x)).symm
    ((1 / Real.sqrt 2) • vec4 (Real.cos (x 1)) (Real.sin (x 1)) (-Real.cos (x 2)) (-Real.sin (x 2)))
private theorem hN4diff : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E4)) ∞ (fun x : E3 ↦ TotalSpace.mk' E4
    (E := (ι4 : E3 → E4) *ᵖ (TangentSpace (𝓡 4) : E4 → Type _)) x (Nvec4 x)) :=
  contMDiff_pullback_model_space ι4 (contDiff_const (c := (1 / Real.sqrt 2 : ℝ)) |>.smul <|
    contDiff_vec4 (contDiff_proj_comp 1 Real.contDiff_cos) (contDiff_proj_comp 1 Real.contDiff_sin)
      (contDiff_proj_comp 2 Real.contDiff_cos).neg (contDiff_proj_comp 2 Real.contDiff_sin).neg)
private theorem hN4n (x : E3) : IsNormalVector g4 ι4 x (Nvec4 x) := by
  refine isNormalVector_of_inner_mfderiv g4 ι4 hinj4 fun u ↦ ?_
  rw [g4_inner, mfderiv_ι4]; dsimp only
  rw [Nvec4, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_right, inner_vec4]
  set u' := NormedSpace.fromTangentSpace x u
  rw [show (Real.exp (x 0) * u' 0 * Real.cos (x 1) - (Real.exp (x 0) + 2) * Real.sin (x 1) *
        u' 1) * Real.cos (x 1) + (Real.exp (x 0) * u' 0 * Real.sin (x 1) +
        (Real.exp (x 0) + 2) * Real.cos (x 1) * u' 1) * Real.sin (x 1) +
      (Real.exp (x 0) * u' 0 * Real.cos (x 2) - (Real.exp (x 0) + 1) * Real.sin (x 2) * u' 2) *
        (-Real.cos (x 2)) + (Real.exp (x 0) * u' 0 * Real.sin (x 2) +
        (Real.exp (x 0) + 1) * Real.cos (x 2) * u' 2) * (-Real.sin (x 2)) = 0 by
      linear_combination (Real.exp (x 0) * u' 0) * Real.cos_sq_add_sin_sq (x 1) -
        (Real.exp (x 0) * u' 0) * Real.cos_sq_add_sin_sq (x 2), mul_zero]
private theorem hN4unit (x : E3) : g4.inner (ι4 x) (Nvec4 x) (Nvec4 x) = 1 := by
  rw [g4_inner, Nvec4, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left,
    real_inner_smul_right, inner_vec4, show Real.cos (x 1) * Real.cos (x 1) +
      Real.sin (x 1) * Real.sin (x 1) + (-Real.cos (x 2)) * (-Real.cos (x 2)) +
      (-Real.sin (x 2)) * (-Real.sin (x 2)) = 2 by
    linear_combination Real.cos_sq_add_sin_sq (x 1) + Real.cos_sq_add_sin_sq (x 2)]
  field_simp; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
private theorem h4tan : IsTangentialHypersurface g4 ι4 S4 Nvec4 := by
  rw [isTangentialHypersurface_iff_F_mem g4 ι4 hinj4 (by simp) S4 Nvec4 hN4n hN4unit]; intro x
  refine ⟨constVS ((Real.exp (-x 0) / Real.sqrt 2) • EuclideanSpace.single 0 1) x,
    (NormedSpace.fromTangentSpace (ι4 x)).injective <| by
      rw [show S4.F (ι4 x) (Nvec4 x) = modelEndo F4Model (ι4 x) (Nvec4 x) from rfl, modelEndo_apply,
        Nvec4, ContinuousLinearEquiv.apply_symm_apply, map_smul, F4Model_apply, mfderiv_ι4]
      dsimp only; rw [from_constVS]
      have he : Real.exp (x 0) * (Real.exp (-x 0) / Real.sqrt 2) = 1 / Real.sqrt 2 := by
        rw [← mul_div_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div]
      ext i; fin_cases i <;> simp [vec4_coord, EuclideanSpace.single, smul_eq_mul, he]⟩
private def x4_frame (k : Fin 3) (y : E3) : TangentSpace (𝓡 3) y :=
  constVS (EuclideanSpace.single k 1) y
private theorem tk1_sff_eval :
    let e1 := x4_frame 1 0; let e2 := x4_frame 2 0
    secondFundForm g4 ι4 hinj4 cov4 0 e1 e1 = (-3 / Real.sqrt 2) • Nvec4 0 ∧
      secondFundForm g4 ι4 hinj4 cov4 0 e1 e2 = 0 ∧
      secondFundForm g4 ι4 hinj4 cov4 0 e2 e2 = Real.sqrt 2 • Nvec4 0 := by
  let e0 := x4_frame 0 0
  have hd0 : NormedSpace.fromTangentSpace (ι4 0) (mfderiv (𝓡 3) (𝓡 4) ι4 0 e0) = vec4 1 0 1 0 := by
    rw [mfderiv_ι4]; dsimp only; simp [e0, x4_frame, from_constVS, EuclideanSpace.single]
  have hN0 : NormedSpace.fromTangentSpace (ι4 0) (Nvec4 0) = (1 / Real.sqrt 2) • vec4 1 0 (-1) 0 :=
    by rw [Nvec4, ContinuousLinearEquiv.apply_symm_apply]; simp
  have hXd (k : Fin 3) : MDifferentiableAt (𝓡 3) (𝓡 3).tangent (T% (x4_frame k)) (0 : E3) :=
    (contMDiff_constVS (EuclideanSpace.single k (1 : ℝ)) 0).mdifferentiableAt (by simp)
  let s1 : E3 → E4 := fun y ↦
    vec4 (-(Real.exp (y 0) + 2) * Real.sin (y 1)) ((Real.exp (y 0) + 2) * Real.cos (y 1)) 0 0
  let s2 : E3 → E4 := fun y ↦
    vec4 0 0 (-(Real.exp (y 0) + 1) * Real.sin (y 2)) ((Real.exp (y 0) + 1) * Real.cos (y 2))
  have hs_ev (k : Fin 3) (s : E3 → E4) (hs : ∀ y, NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι4 y)
        (mfderiv (𝓡 3) (𝓡 4) ι4 y (x4_frame k y)) = s y) : (fun y : E3 ↦ (mfderiv (𝓡 3) (𝓡 4) ι4 y
        (x4_frame k y) : ((ι4 : E3 → E4) *ᵖ (TangentSpace (𝓡 4) : E4 → Type _)) y)) =
      fun y ↦ constVS (s y) (ι4 y) := funext fun y ↦
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι4 y)).injective ((hs y).trans (from_constVS ..).symm)
  have hs1 := hs_ev 1 s1 fun y ↦ by rw [mfderiv_ι4]; dsimp only; ext i; fin_cases i <;>
    simp [x4_frame, from_constVS, s1, vec4_coord, EuclideanSpace.single]; ring
  have hs2 := hs_ev 2 s2 fun y ↦ by rw [mfderiv_ι4]; dsimp only; ext i; fin_cases i <;>
    simp [x4_frame, from_constVS, s2, vec4_coord, EuclideanSpace.single]; ring
  have he0 := hasFDerivAt_proj_comp (0 : Fin 3) (x := (0 : E3)) (Real.hasDerivAt_exp ((0 : E3) 0))
  have hd1 : HasFDerivAt s1 _ 0 := hasFDerivAt_vec4
    ((he0.add (hasFDerivAt_const 2 0)).neg.mul (hasFDerivAt_proj_comp 1 (Real.hasDerivAt_sin 0)))
    ((he0.add (hasFDerivAt_const 2 0)).mul (hasFDerivAt_proj_comp 1 (Real.hasDerivAt_cos 0)))
    (hasFDerivAt_const 0 0) (hasFDerivAt_const 0 0)
  have hd2' : HasFDerivAt s2 _ 0 := hasFDerivAt_vec4 (hasFDerivAt_const 0 0) (hasFDerivAt_const 0 0)
    ((he0.add (hasFDerivAt_const 1 0)).neg.mul (hasFDerivAt_proj_comp 2 (Real.hasDerivAt_sin 0)))
    ((he0.add (hasFDerivAt_const 1 0)).mul (hasFDerivAt_proj_comp 2 (Real.hasDerivAt_cos 0)))
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpb_ev {s : E3 → E4} {s' : E3 →L[ℝ] E4} (hd : HasFDerivAt s s' 0) (k : Fin 3) :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι4 0) (cov4.pullback (𝓡 3) ι4
        (fun y : E3 ↦ (constVS (s y) (ι4 y) : ((ι4 : E3 → E4) *ᵖ (TangentSpace (𝓡 4) :
          E4 → Type _)) y)) 0 (x4_frame k 0)) =
        s' (NormedSpace.fromTangentSpace (0 : E3) (x4_frame k 0)) := by
    dsimp only [constVS, cov4]
    simpa [hd.fderiv] using pullback_leviCivita_model_space ι4 hd.differentiableAt (x4_frame k 0)
  have hbr {s : E3 → E4} {s' : E3 →L[ℝ] E4} (k j : Fin 3) (a b : ℝ)
      (hs : (fun y : E3 ↦ (mfderiv (𝓡 3) (𝓡 4) ι4 y (x4_frame k y) :
        ((ι4 : E3 → E4) *ᵖ (TangentSpace (𝓡 4) : E4 → Type _)) y)) =
        fun y ↦ constVS (s y) (ι4 y)) (hd : HasFDerivAt s s' 0)
      (he : s' (NormedSpace.fromTangentSpace (0 : E3) (x4_frame j 0)) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι4 0)
          (mfderiv (𝓡 3) (𝓡 4) ι4 0 (a • e0) + b • Nvec4 0)) :
      secondFundForm g4 ι4 hinj4 cov4 0 (x4_frame j 0) (x4_frame k 0) = b • Nvec4 0 := by
    rw [secondFundForm_apply_eq g4 ι4 hinj4 cov4 (hXd k) (x4_frame j 0), hs,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι4 0)).injective ((hpb_ev hd j).trans he),
      map_add, normalProj_mfderiv, zero_add, ((hN4n 0).smul b).normalProj_eq_self]
  refine ⟨?_, ?_, ?_⟩
  · refine hbr 1 1 (-3 / 2) (-3 / Real.sqrt 2) hs1 hd1 ?_
    simp only [map_add, map_smul, hd0, hN0]; ext i; fin_cases i <;>
      simp [x4_frame, from_constVS, e4, vec4_coord, EuclideanSpace.single, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] <;> · field_simp; nlinarith [hsq2]
  · rw [secondFundForm_apply_eq g4 ι4 hinj4 cov4 (hXd 2) (x4_frame 1 0), hs2]
    exact (congrArg (normalProj g4 ι4 hinj4 0)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ι4 0)).injective ((hpb_ev hd2' 1).trans (by
        ext i; fin_cases i <;> simp [x4_frame, from_constVS, e4, EuclideanSpace.single] :
        _ = (0 : E4)) |>.trans (map_zero _).symm))).trans (map_zero _)
  · refine hbr 2 2 (-1) (Real.sqrt 2) hs2 hd2' ?_
    simp only [map_add, map_smul, hd0, hN0]; ext i; fin_cases i <;>
      simp [x4_frame, from_constVS, e4, vec4_coord, EuclideanSpace.single, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
/-- Explicit `3`-dimensional tangential hypersurface counterexample in flat Euclidean `ℝ⁴` with
`F = diag(1, 1, -1, -1)` and `c = 0` showing that literal `(Tk:1)` (`main.tex:979`, LHS
`R(X, Y)(φ Z)`) fails even on connected nonempty `3`-dimensional manifolds with
`S.IsPointwiseNontrivial`. -/
theorem tk_1_counterexample :
    ∃ (E_M : Type) (_ : NormedAddCommGroup E_M)
      (_ : NormedSpace ℝ E_M) (_ : FiniteDimensional ℝ E_M) (H_M : Type) (_ : TopologicalSpace H_M)
      (I : ModelWithCorners ℝ E_M H_M)
      (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace H_M M) (_ : T2Space M)
      (_ : IsManifold I ∞ M) (_ : ConnectedSpace M) (_ : Nonempty M)
      (E_N : Type) (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N)
      (_ : FiniteDimensional ℝ E_N) (H_N : Type) (_ : TopologicalSpace H_N)
      (J : ModelWithCorners ℝ E_N H_N)
      (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace H_N N) (_ : T2Space N)
      (_ : IsManifold J ∞ N) (_ : ConnectedSpace N) (_ : Nonempty N)
      (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
      (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
      (_ : ContMDiffCovariantDerivative covN ∞)
      (S : AlmostProductLikeStructure J N gN) (c : ℝ) (ι : C^∞⟮I, M; J, N⟯)
      (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
      (Nvec : Π x : M, TangentSpace J (ι x)),
      Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1 ∧ 2 ≤ Module.finrank ℝ E_M ∧
        IsLocallyProductLike S covN ∧ S.IsNontrivial ∧ S.IsPointwiseNontrivial ∧
        SatisfiesProductSpaceForm S covN c ∧ ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
          (fun y : M ↦ TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
            y (Nvec y)) ∧ (∀ y, IsNormalVector gN ι y (Nvec y)) ∧
        (∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1) ∧ IsTangentialHypersurface gN ι S Nvec ∧
        ∃ (x : M) (u v w : TangentSpace I x),
          let covM := inducedCov gN ι hinj covN; let gM := inducedMetric gN ι hinj
          let A := shapeOp gN ι hinj covN; let φ := hypPhi gN ι hinj S x
          let A' := shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
          covM.curvatureTensor x u v (φ w) ≠
            c • (gM.inner x v w • u - gM.inner x u w • v + gM.inner x v (φ w) • φ u -
                gM.inner x u (φ w) • φ v + (gM.inner x (φ u) v - gM.inner x u (φ v)) • φ w) +
              gM.inner x (A' x (Nvec x) v) w • A x (Nvec x) u -
              gM.inner x (A' x (Nvec x) u) w • A x (Nvec x) v := by
  let e1 := x4_frame 1 0; let e2 := x4_frame 2 0
  have hd2 : NormedSpace.fromTangentSpace (ι4 0) (mfderiv (𝓡 3) (𝓡 4) ι4 0 e2) = vec4 0 0 0 2 := by
    rw [mfderiv_ι4]; dsimp only; simp [e2, x4_frame, from_constVS, EuclideanSpace.single]; norm_num
  have hφ2 : hypPhi g4 ι4 hinj4 S4 0 e2 = -e2 := by
    rw [hypPhi_apply, submF_apply, show S4.F (ι4 0) (mfderiv (𝓡 3) (𝓡 4) ι4 0 e2) =
        mfderiv (𝓡 3) (𝓡 4) ι4 0 (-e2) from (NormedSpace.fromTangentSpace (ι4 0)).injective <| by
      rw [show S4.F (ι4 0) _ = modelEndo F4Model (ι4 0) _ from rfl, modelEndo_apply, map_neg,
        map_neg, hd2, F4Model_apply]; ext i; fin_cases i <;> simp [vec4_coord], tanProj_mfderiv]
  obtain ⟨hσ11, hσ12, hσ22⟩ := tk1_sff_eval
  let gM := inducedMetric g4 ι4 hinj4; let A := shapeOp g4 ι4 hinj4 cov4
  let A' := shapeOp g4 ι4 hinj4 (g4.toNondegenerateMetric.conjugateConnection cov4)
  have hAe1 : gM.inner 0 (A 0 (Nvec4 0) e1) e1 = -3 / Real.sqrt 2 := by
    dsimp only [gM, A]
    rw [gM.symm, ← inner_secondFundForm_dual_eq_shapeOp, conjugateConnection_cov4]
    change g4.inner (ι4 0) (secondFundForm g4 ι4 hinj4 cov4 0 e1 e1) (Nvec4 0) = _
    rw [hσ11, map_smul, smul_apply, hN4unit 0, smul_eq_mul, mul_one]
  have hA'e (u : TangentSpace (𝓡 3) (0 : E3)) : gM.inner 0 (A' 0 (Nvec4 0) u) e2 =
      g4.inner (ι4 0) (secondFundForm g4 ι4 hinj4 cov4 0 u e2) (Nvec4 0) := by
    dsimp only [gM, A']; rw [gM.symm, ← inner_secondFundForm_dual_eq_shapeOp,
      g4.toNondegenerateMetric.conjugateConnection_conjugateConnection]
  have hA'e2 : gM.inner 0 (A' 0 (Nvec4 0) e2) e2 = Real.sqrt 2 := by
    rw [hA'e, hσ22, map_smul, smul_apply, hN4unit 0, smul_eq_mul, mul_one]
  have hA'e12 : gM.inner 0 (A' 0 (Nvec4 0) e1) e2 = 0 := by
    rw [hA'e, hσ12, (g4.inner (ι4 0)).map_zero, zero_apply]
  refine ⟨E3, inferInstance, inferInstance, inferInstance, E3, inferInstance, 𝓡 3, E3,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, E4,
    inferInstance, inferInstance, inferInstance, E4, inferInstance, 𝓡 4, E4, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, g4, cov4,
    inferInstance, S4, 0, ι4, hinj4, Nvec4, by simp, by simp, isLocallyProductLike_S4,
    isNontrivial_of_pointwise S4 isPointwiseNontrivial_S4, isPointwiseNontrivial_S4,
    satisfiesProductSpaceForm_S4, hN4diff, hN4n, hN4unit, h4tan, 0, e1, e2, e2, fun heq ↦ ?_⟩
  have hin := congrArg (fun z ↦ gM.inner 0 z e1) heq
  have hsubm := subm_o_eq_1 g4 ι4 hinj4
    (((isLocallyProductLike_def S4 cov4).mp isLocallyProductLike_S4).1.isTorsionFree)
    S4 satisfiesProductSpaceForm_S4 0 e1 e2 e2
  dsimp only at hin hsubm; rw [zero_smul, zero_add] at hsubm; rw [hφ2, map_neg, hsubm] at hin
  change gM.inner 0 (-(A 0 (secondFundForm g4 ι4 hinj4 cov4 0 e2 e2) e1 -
      A 0 (secondFundForm g4 ι4 hinj4 cov4 0 e1 e2) e2)) e1 =
      gM.inner 0 ((0 : ℝ) • _ + gM.inner 0 (A' 0 (Nvec4 0) e2) e2 • A 0 (Nvec4 0) e1 -
        gM.inner 0 (A' 0 (Nvec4 0) e1) e2 • A 0 (Nvec4 0) e2) e1 at hin
  rw [hσ22, hσ12] at hin
  simp only [ContinuousLinearMap.map_zero, zero_apply, sub_zero, map_smul, smul_apply, zero_smul,
    zero_add, hA'e2, hA'e12, map_neg, neg_apply, hAe1, smul_eq_mul] at hin
  rw [mul_div_cancel₀ _ (by positivity)] at hin; linarith
/-- Literal disproof of `(Tk:1)` (`main.tex:979`, LHS `R(X, Y)(φ Z)`): even on connected nonempty
manifolds with `2 ≤ dim M`, `S.IsNontrivial`, and `S.IsPointwiseNontrivial`, replacing `R(X, Y) Z`
with `R(X, Y)(φ Z)` fails (`tk_1_counterexample` yields `+3 ≠ -3`). -/
theorem tk_1_literal_disproof :
    ¬ ∀ (E_M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
        (_ : FiniteDimensional ℝ E_M) (H_M : Type)
        (_ : TopologicalSpace H_M) (I : ModelWithCorners ℝ E_M H_M) (M : Type)
        (_ : TopologicalSpace M) (_ : ChartedSpace H_M M) (_ : T2Space M)
        (_ : IsManifold I ∞ M) (_ : ConnectedSpace M) (_ : Nonempty M) (E_N : Type)
        (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N) (_ : FiniteDimensional ℝ E_N)
        (H_N : Type) (_ : TopologicalSpace H_N) (J : ModelWithCorners ℝ E_N H_N)
        (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace H_N N)
        (_ : T2Space N) (_ : IsManifold J ∞ N)
        (_ : ConnectedSpace N) (_ : Nonempty N)
        (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
        (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
        (_ : ContMDiffCovariantDerivative covN ∞) (S : AlmostProductLikeStructure J N gN)
        (c : ℝ) (ι : C^∞⟮I, M; J, N⟯)
        (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
        (Nvec : Π x : M, TangentSpace J (ι x)),
        Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1 → 2 ≤ Module.finrank ℝ E_M →
          IsLocallyProductLike S covN → S.IsNontrivial → S.IsPointwiseNontrivial →
          SatisfiesProductSpaceForm S covN c → ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
            (fun y : M ↦ TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
              y (Nvec y)) → (∀ y, IsNormalVector gN ι y (Nvec y)) →
          (∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1) → IsTangentialHypersurface gN ι S Nvec →
          ∀ (x : M) (u v w : TangentSpace I x),
            let covM := inducedCov gN ι hinj covN; let gM := inducedMetric gN ι hinj
            let A := shapeOp gN ι hinj covN; let φ := hypPhi gN ι hinj S x
            let A' := shapeOp gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN)
            covM.curvatureTensor x u v (φ w) =
              c • (gM.inner x v w • u - gM.inner x u w • v + gM.inner x v (φ w) • φ u -
                  gM.inner x u (φ w) • φ v +
                  (gM.inner x (φ u) v - gM.inner x u (φ v)) • φ w) +
                gM.inner x (A' x (Nvec x) v) w • A x (Nvec x) u -
                gM.inner x (A' x (Nvec x) u) w • A x (Nvec x) v := fun H ↦ by
  obtain ⟨E_M, _, _, _, H_M, _, I, M, _, _, _, _, hconnM, hneM, E_N, _, _, _, H_N, _, J, N,
    _, _, _, _, hconnN, hneN, gN, covN, _, S, c, ι, hinj, Nvec, hdim, hdimM, hloc, hnt, hpw, ho,
    hNdiff, hNn, hNunit, htan, x, u, v, w, hne⟩ := tk_1_counterexample
  exact hne (H E_M _ _ _ H_M _ I M _ _ _ _ hconnM hneM E_N _ _ _ H_N _ J N _ _ _ _ hconnN hneN
    gN covN _ S c ι hinj Nvec hdim hdimM hloc hnt hpw ho hNdiff hNn hNunit htan x u v w)
end Tk1Counterexample

/-! ### 2. Dimension-One Counterexample to Literal `Thm 1006–1010` (`main.tex:1006–1010`) -/

section Thm1006Counterexample
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def e2 (i : Fin 2) : E2 := EuclideanSpace.single i 1
private def vec2 (a b : ℝ) : E2 := a • e2 0 + b • e2 1
private theorem vec2_coord (a b : ℝ) : vec2 a b 0 = a ∧ vec2 a b 1 = b := by
  simp [vec2, e2, EuclideanSpace.single]
private theorem contDiff_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x ↦ vec2 (a x) (b x)) := (ha.smul contDiff_const).add (hb.smul contDiff_const)
private def g2Map (p : E2) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  let L (i j : Fin 2) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j)
  (2 + (p 1) ^ 2) • L 0 0 + L 0 1 + L 1 0 + (2 + (p 0) ^ 2) • L 1 1
private theorem g2Map_apply (p u v : E2) : g2Map p u v =
    (2 + (p 1) ^ 2) * (u 0 * v 0) + u 0 * v 1 + u 1 * v 0 + (2 + (p 0) ^ 2) * (u 1 * v 1) := by
  simp only [g2Map, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
private theorem contMDiff_g2Form :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E2 →L[ℝ] E2 →L[ℝ] ℝ)) ∞ (fun x : E2 ↦ TotalSpace.mk'
      (E2 →L[ℝ] E2 →L[ℝ] ℝ) (E := fun y : E2 ↦ TangentSpace (𝓡 2) y →L[ℝ]
        TangentSpace (𝓡 2) y →L[ℝ] ℝ) x (g2Map x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 2) (F := E2) (V := TangentSpace (𝓡 2))
    (G := E2 →L[ℝ] ℝ) (W := fun y : E2 ↦ TangentSpace (𝓡 2) y →L[ℝ] Bundle.Trivial E2 ℝ y)
    (fun y ↦ (g2Map y : TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ))).2
    fun X hX ↦ (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 2) (F := E2) (V := TangentSpace (𝓡 2))
      (G := ℝ) (W := Bundle.Trivial E2 ℝ)
      (fun y ↦ (g2Map y (X y) : TangentSpace (𝓡 2) y →L[ℝ] ℝ))).2 fun Y hY ↦ ?_
  rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
  let p (i : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) i; let dp (i : Fin 2) := (p i).contDiff (n := ∞)
  let cx (i : Fin 2) := (dp i).comp hX; let cy (i : Fin 2) := (dp i).comp hY
  intro x; rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hcd : ContDiff ℝ ∞ (fun y : E2 ↦ g2Map y (X y) (Y y)) := by
    rw [show (fun y : E2 ↦ g2Map y (X y) (Y y)) = fun y ↦ (2 + (p 1 y) ^ 2) * (p 0 (X y) *
        p 0 (Y y)) + p 0 (X y) * p 1 (Y y) + p 1 (X y) * p 0 (Y y) + (2 + (p 0 y) ^ 2) *
        (p 1 (X y) * p 1 (Y y)) from funext fun y ↦ g2Map_apply y (X y) (Y y)]
    exact ((((contDiff_const (c := (2 : ℝ)).add ((dp 1).pow 2)).mul ((cx 0).mul (cy 0))).add
      ((cx 0).mul (cy 1))).add ((cx 1).mul (cy 0))).add
        ((contDiff_const (c := (2 : ℝ)).add ((dp 0).pow 2)).mul ((cx 1).mul (cy 1)))
  exact (hcd.contMDiff x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
private def g2 : ContMDiffRiemannianMetric (𝓡 2) ∞ E2 (fun y : E2 ↦ TangentSpace (𝓡 2) y) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection ⟨fun x ↦ g2Map x, contMDiff_g2Form⟩
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x u v ↦ by
          change g2Map x (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) =
            g2Map x (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x u)
          rw [g2Map_apply, g2Map_apply]; ring, fun x u hu ↦ by
          set u' := NormedSpace.fromTangentSpace x u
          have hu' : u' ≠ 0 := by simpa [u'] using hu
          change 0 < g2Map x u' u'
          rw [show g2Map x u' u' = (u' 0) ^ 2 + (x 1 * u' 0) ^ 2 + (u' 0 + u' 1) ^ 2 +
              (u' 1) ^ 2 + (x 0 * u' 1) ^ 2 by rw [g2Map_apply]; ring]
          rcases (show u' 0 ≠ 0 ∨ u' 1 ≠ 0 by
            by_contra! h0; exact hu' (by ext i; fin_cases i; exacts [h0.1, h0.2])) with h | h <;>
            linarith [sq_nonneg (x 1 * u' 0), sq_nonneg (x 0 * u' 1), sq_nonneg (u' 0 + u' 1),
              sq_nonneg (u' 0), sq_nonneg (u' 1), sq_pos_iff.mpr h]⟩)
private theorem g2_inner (x : E2) (u v : TangentSpace (𝓡 2) x) :
    let u' := NormedSpace.fromTangentSpace x u; let v' := NormedSpace.fromTangentSpace x v
    g2.inner x u v = (2 + (x 1) ^ 2) * (u' 0 * v' 0) + u' 0 * v' 1 + u' 1 * v' 0 +
      (2 + (x 0) ^ 2) * (u' 1 * v' 1) :=
  (Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x u v).trans
    (g2Map_apply x _ _)
private def F2Model : E2 →L[ℝ] E2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e2 0) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e2 1)
private theorem F2Model_apply (u : E2) : F2Model u = vec2 (u 0) (-u 1) := by
  simp only [F2Model, vec2, sub_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, neg_smul]; abel
private def det2 (p : E2) : ℝ := (2 + (p 1) ^ 2) * (2 + (p 0) ^ 2) - 1
private theorem det2_pos (p : E2) : 0 < det2 p := by
  dsimp [det2]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
private def F2StarMap (p : E2) : E2 →L[ℝ] E2 :=
  let a := 2 + (p 1) ^ 2; let b := 2 + (p 0) ^ 2; let m := a * b + 1; let d := det2 p
  let L (i j : Fin 2) : E2 →L[ℝ] E2 := (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (e2 i)
  ((m / d) • L 0 0 + (2 * b / d) • L 0 1) - ((2 * a / d) • L 1 0 + (m / d) • L 1 1)
private theorem F2StarMap_apply (p u : E2) : F2StarMap p u = vec2
      ((((2 + (p 1) ^ 2) * (2 + (p 0) ^ 2) + 1) * u 0 + 2 * (2 + (p 0) ^ 2) * u 1) / det2 p)
      (-((2 * (2 + (p 1) ^ 2) * u 0 +
          ((2 + (p 1) ^ 2) * (2 + (p 0) ^ 2) + 1) * u 1) / det2 p)) := by
  simp only [F2StarMap, vec2, sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, neg_smul]
  ext i; fin_cases i <;> simp [e2, EuclideanSpace.single] <;> ring
private def F2Star (x : E2) : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x :=
  (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap.comp
    ((F2StarMap x).comp (NormedSpace.fromTangentSpace x).toContinuousLinearMap)
private abbrev constVS2 (a z : E2) : TangentSpace (𝓡 2) z := constVS a z
private theorem from_constVS2 (a z : E2) : NormedSpace.fromTangentSpace z (constVS2 a z) = a :=
  ContinuousLinearEquiv.apply_symm_apply _ a
private theorem constVS2_eq (z : E2) (v : TangentSpace (𝓡 2) z) :
    constVS2 (NormedSpace.fromTangentSpace z v) z = v := ContinuousLinearEquiv.symm_apply_apply _ v
private theorem mvfderiv_constVS2 (f : E2 → ℝ) (p z : E2) :
    mvfderiv (𝓡 2) f p (constVS2 z p) = fderiv ℝ f p z := by
  change mvfderiv 𝓘(ℝ, E2) f p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z) = _
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  exact congrArg (fderiv ℝ f p) (NormedSpace.fromTangentSpace_symm_apply p z)
private theorem contMDiff_F2Star :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E2 →L[ℝ] E2)) ∞ (fun x : E2 ↦ TotalSpace.mk' (E2 →L[ℝ] E2)
      (E := fun y : E2 ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y) x (F2Star x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 2) (F := E2) (V := TangentSpace (𝓡 2))
    (G := E2) (W := TangentSpace (𝓡 2)) F2Star).2 fun X hX ↦ ?_
  rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
  let p (i : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) i; let dp (i : Fin 2) := (p i).contDiff (n := ∞)
  have ha := (contDiff_const (c := (2 : ℝ))).add ((dp 1).pow 2)
  have hb := (contDiff_const (c := (2 : ℝ))).add ((dp 0).pow 2)
  rw [show (fun x : E2 ↦ (F2Star x (X x) : E2)) = fun x ↦ vec2
      ((((2 + (p 1 x) ^ 2) * (2 + (p 0 x) ^ 2) + 1) * p 0 (X x) + 2 * (2 + (p 0 x) ^ 2) *
        p 1 (X x)) / det2 x) (-((2 * (2 + (p 1 x) ^ 2) * p 0 (X x) + ((2 + (p 1 x) ^ 2) *
        (2 + (p 0 x) ^ 2) + 1) * p 1 (X x)) / det2 x)) from funext fun x ↦ by
    have h : NormedSpace.fromTangentSpace x (F2Star x (X x)) =
        F2StarMap x (NormedSpace.fromTangentSpace x (X x)) := by dsimp [F2Star]; simp
    rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply] at h
    exact h.trans (F2StarMap_apply x (X x))]
  exact contDiff_vec2 (((((ha.mul hb).add (contDiff_const (c := (1 : ℝ)))).mul
    ((dp 0).comp hX)).add (((contDiff_const (c := (2 : ℝ))).mul hb).mul ((dp 1).comp hX))).div
    ((ha.mul hb).sub (contDiff_const (c := (1 : ℝ)))) fun y ↦ (det2_pos y).ne')
    ((((((contDiff_const (c := (2 : ℝ))).mul ha).mul ((dp 0).comp hX)).add
      (((ha.mul hb).add (contDiff_const (c := (1 : ℝ)))).mul ((dp 1).comp hX))).div
      ((ha.mul hb).sub (contDiff_const (c := (1 : ℝ)))) (fun y ↦ (det2_pos y).ne')).neg)
private def S2 : AlmostProductLikeStructure (𝓡 2) E2 g2 where
  F := modelEndo F2Model; FStar := F2Star
  contMDiff_F := contMDiff_modelEndo F2Model; contMDiff_FStar := contMDiff_F2Star
  F_sq x u := (NormedSpace.fromTangentSpace x).injective <| by
    ext i; fin_cases i <;> simp [modelEndo_apply, F2Model_apply, vec2_coord]
  inner_F_eq x u v := by
    rw [g2_inner, g2_inner, modelEndo_apply, F2Model_apply,
      show NormedSpace.fromTangentSpace x (F2Star x v) =
        F2StarMap x (NormedSpace.fromTangentSpace x v) by dsimp [F2Star]; simp, F2StarMap_apply]
    simp only [vec2_coord]; have hd := (det2_pos x).ne'; dsimp [det2] at hd ⊢; field_simp; ring
private theorem isPointwiseNontrivial_S2 : S2.IsPointwiseNontrivial :=
  isPointwiseNontrivial_modelEndo S2 F2Model (fun _ ↦ rfl) 0 1
    (by ext i; fin_cases i <;> simp [F2Model_apply, vec2_coord, EuclideanSpace.single])
    (by ext i; fin_cases i <;> simp [F2Model_apply, vec2_coord, EuclideanSpace.single])
private def B2 (p : E2) :
    TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p :=
  let L (i : Fin 2) : E2 →L[ℝ] E2 →L[ℝ] E2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (e2 i))
  (-2 * p 1) • L 0 + (-2 * p 0) • L 1
private theorem B2_apply (p : E2) (u v : TangentSpace (𝓡 2) p) :
    NormedSpace.fromTangentSpace p (B2 p u v) =
      vec2 (-2 * p 1 * NormedSpace.fromTangentSpace p u 0 * NormedSpace.fromTangentSpace p v 0)
        (-2 * p 0 * NormedSpace.fromTangentSpace p u 1 * NormedSpace.fromTangentSpace p v 1) := by
  let L (i : Fin 2) : E2 →L[ℝ] E2 →L[ℝ] E2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (e2 i))
  change (((-2 * p 1) • L 0 + (-2 * p 0) • L 1)
      (NormedSpace.fromTangentSpace p u) (NormedSpace.fromTangentSpace p v)) = _
  ext i; fin_cases i <;>
    simp [L, vec2, e2, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring
private abbrev flat2 : CovariantDerivative (𝓡 2) E2 (fun y : E2 ↦ TangentSpace (𝓡 2) y) :=
  CovariantDerivative.leviCivitaConnection (𝓡 2) E2
private abbrev cov2 : CovariantDerivative (𝓡 2) E2 (fun y : E2 ↦ TangentSpace (𝓡 2) y) :=
  flat2.addOneForm B2
private theorem contMDiff_B2_apply {X Y : Π x : E2, TangentSpace (𝓡 2) x}
    (hX : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% X))
    (hY : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% Y)) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% (fun x : E2 ↦ B2 x (X x) (Y x))) := by
  rw [contMDiff_vectorSpace_iff_contDiff] at hX hY ⊢
  let p (i : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) i; let dp (i : Fin 2) := (p i).contDiff (n := ∞)
  rw [show (fun y : E2 ↦ (B2 y (X y) (Y y) : E2)) = fun y ↦ vec2
      (-2 * p 1 y * p 0 (X y) * p 0 (Y y)) (-2 * p 0 y * p 1 (X y) * p 1 (Y y)) from funext fun y ↦
    by have h := B2_apply y (X y) (Y y); rwa [NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply] at h]
  exact contDiff_vec2
    ((((contDiff_const (c := (-2 : ℝ))).mul (dp 1)).mul ((dp 0).comp hX)).mul ((dp 0).comp hY))
    ((((contDiff_const (c := (-2 : ℝ))).mul (dp 0)).mul ((dp 1).comp hX)).mul ((dp 1).comp hY))
private theorem contMDiff_cov2 : ContMDiffCovariantDerivative cov2 ∞ where
  contMDiff := ⟨fun {σ} hσ ↦ contMDiffOn_univ.mpr <| (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 2)
    (F := E2) (V := TangentSpace (𝓡 2)) (G := E2) (W := TangentSpace (𝓡 2)) (cov2 σ)).2 fun _X hX ↦
    have hσu : ContMDiff (𝓡 2) (𝓡 2).tangent (∞ + 1) (T% σ) := contMDiffOn_univ.mp hσ
    (flat2.contMDiff_apply hX hσu).add_section (contMDiff_B2_apply (hσu.of_le le_self_add) hX)⟩
private theorem isLocallyProductLike_S2 : IsLocallyProductLike S2 cov2 := by
  rw [isLocallyProductLike_iff]
  refine ⟨(g2.toNondegenerateMetric.isStatisticalConnection_iff cov2).mpr ⟨?_, ?_⟩,
    fun Y x v hY ↦ ?_⟩
  · exact CovariantDerivative.isTorsionFree_addOneForm
      ((flat2.isTorsionFree_iff_torsion_eq_zero).mpr
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).torsion)
      fun x u v ↦ (NormedSpace.fromTangentSpace x).injective
        (by rw [B2_apply, B2_apply]; congr 1 <;> ring)
  · refine (g2.toNondegenerateMetric.isCodazziPair_def cov2).mpr fun p u v w ↦ ?_
    let u' := NormedSpace.fromTangentSpace p u; let v' := NormedSpace.fromTangentSpace p v
    have hC (a : E2) : MDifferentiableAt (𝓡 2) (𝓡 2).tangent (T% (constVS2 a)) p :=
      (contMDiff_constVS a p).mdifferentiableAt (by simp)
    have hcov (a : E2) : cov2 (constVS2 a) p = B2 p (constVS2 a p) := by
      ext z
      rw [cov2, CovariantDerivative.addOneForm_apply, add_apply, leviCivita_constVS, zero_add]
    have hCval (a b z : E2) :
        mvfderiv (𝓡 2) (fun y ↦ g2.inner y (constVS2 a y) (constVS2 b y)) p (constVS2 z p) -
          g2.inner p (cov2 (constVS2 a) p (constVS2 z p)) (constVS2 b p) -
          g2.inner p (constVS2 a p) (cov2 (constVS2 b) p (constVS2 z p)) = 2 * p 1 * (z 1 * a 0 *
            b 0 + z 0 * a 0 * b 1 + z 0 * b 0 * a 1) + 4 * p 1 * (2 + (p 1) ^ 2) * z 0 * a 0 *
            b 0 + 2 * p 0 * (z 0 * a 1 * b 1 + z 1 * a 1 * b 0 + z 1 * b 1 * a 0) + 4 * p 0 *
            (2 + (p 0) ^ 2) * z 1 * a 1 * b 1 := by
      let pr (i : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) i
      have hp (i : Fin 2) := (pr i).hasFDerivAt (x := p)
      have hg_fun : (fun y ↦ g2.inner y (constVS2 a y) (constVS2 b y)) = fun y : E2 ↦
          (2 + (pr 1 y) ^ 2) * (a 0 * b 0) + (a 0 * b 1 + a 1 * b 0) +
          (2 + (pr 0 y) ^ 2) * (a 1 * b 1) := funext fun y ↦ by
        simp only [g2_inner, from_constVS2, pr, EuclideanSpace.coe_proj]; ring
      rw [hg_fun, mvfderiv_constVS2, (((((hasFDerivAt_const (2 : ℝ) p).fun_add
          ((hp 1).pow 2)).mul_const (a 0 * b 0)).fun_add (hasFDerivAt_const
          (a 0 * b 1 + a 1 * b 0) p)).fun_add (((hasFDerivAt_const (2 : ℝ) p).fun_add
          ((hp 0).pow 2)).mul_const (a 1 * b 1))).fderiv, hcov a, hcov b]
      simp only [g2_inner, add_apply, smul_apply, zero_apply, from_constVS2, pow_one,
        pr, EuclideanSpace.coe_proj, smul_eq_mul, B2_apply, vec2_coord, Nat.add_one_sub_one]; ring
    simp_rw [ContMDiffNondegenerateMetric.cubicForm_apply]
    conv_lhs => rw [← constVS2_eq p v, ← constVS2_eq p w, ← constVS2_eq p u]
    conv_rhs => rw [← constVS2_eq p u, ← constVS2_eq p w, ← constVS2_eq p v]
    rw [cov2.derivBilinearTensor_apply (fun _ _ ↦ g2.toNondegenerateMetric.mdifferentiableAt_apply)
        (hC v') (hC (NormedSpace.fromTangentSpace p w)) _,
      cov2.derivBilinearTensor_apply (fun _ _ ↦ g2.toNondegenerateMetric.mdifferentiableAt_apply)
        (hC u') (hC (NormedSpace.fromTangentSpace p w)) _]
    simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    rw [hCval v' _ (NormedSpace.fromTangentSpace p u),
      hCval u' _ (NormedSpace.fromTangentSpace p v)]; dsimp only [u', v']; ring
  · change cov2 (fun y ↦ modelEndo F2Model y (Y y)) x v = modelEndo F2Model x (cov2 Y x v)
    rw [cov2, CovariantDerivative.addOneForm_apply, add_apply, CovariantDerivative.addOneForm_apply,
      add_apply, map_add, leviCivita_modelEndo_comm F2Model hY v]
    congr 1; apply (NormedSpace.fromTangentSpace x).injective
    ext i; fin_cases i <;> simp [B2_apply, modelEndo_apply, F2Model_apply, vec2_coord]
private theorem satisfiesProductSpaceForm_S2 :
    have := contMDiff_cov2; SatisfiesProductSpaceForm S2 cov2 (1 / 2) := by
  have := contMDiff_cov2; rw [satisfiesProductSpaceForm_iff]; intro p u v w
  let u' := NormedSpace.fromTangentSpace p u; let v' := NormedSpace.fromTangentSpace p v
  let w' := NormedSpace.fromTangentSpace p w
  have hC (a : E2) : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% (constVS2 a)) := contMDiff_constVS a
  have hZd (a b : E2) : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (T% (fun y ↦ flat2 (constVS2 a) y (constVS2 b y))) p :=
    (show (fun y ↦ TotalSpace.mk' E2 y (flat2 (constVS2 a) y (constVS2 b y))) = fun y ↦
      TotalSpace.mk' E2 y 0 from funext fun y ↦ congrArg (TotalSpace.mk' E2 y)
      (leviCivita_constVS a y _)) ▸ (contMDiff_zeroSection (F := E2) (IB := 𝓡 2) (n := ∞) ℝ
      (TangentSpace (𝓡 2)) p).mdifferentiableAt (by simp)
  have hcurv := CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero flat2
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).torsion B2
    ((hC u' p).mdifferentiableAt (by simp)) ((hC v' p).mdifferentiableAt (by simp))
    (hZd w' u') (hZd w' v') ((contMDiff_B2_apply (hC w') (hC u') p).mdifferentiableAt (by simp))
    ((contMDiff_B2_apply (hC w') (hC v') p).mdifferentiableAt (by simp))
  have hfl0 : flat2.curvatureOperator (constVS2 u') (constVS2 v') (constVS2 w') p = 0 := by
    rw [← flat2.curvatureTensor_apply p (hC u') (hC v') (hC w'),
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]; rfl
  have hflB (a b : E2) (z : TangentSpace (𝓡 2) p) :
      NormedSpace.fromTangentSpace p (flat2 (fun y ↦ B2 y (constVS2 a y) (constVS2 b y)) p z) =
        vec2 (-2 * NormedSpace.fromTangentSpace p z 1 * a 0 * b 0)
          (-2 * NormedSpace.fromTangentSpace p z 0 * a 1 * b 1) := by
    have hp (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := p)
    have hfd : HasFDerivAt (fun y : E2 ↦ NormedSpace.fromTangentSpace y
        (B2 y (constVS2 a y) (constVS2 b y))) _ p :=
      ((((hp 1).const_mul (-2 * a 0 * b 0)).smul_const (e2 0)).fun_add
        (((hp 0).const_mul (-2 * a 1 * b 1)).smul_const (e2 1))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          have h := B2_apply y (constVS2 a y) (constVS2 b y)
          simp only [from_constVS2, vec2] at h; dsimp only; rw [h]
          ext i; fin_cases i <;>
            simp [e2, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring)
    have hlc := leviCivitaConnection_eq_fderiv_model_space (x := p) hfd.differentiableAt
      (NormedSpace.fromTangentSpace p z)
    rw [show (tangentSpaceCastModel (𝓡 2) p).symm (NormedSpace.fromTangentSpace p z) = z from
      ContinuousLinearEquiv.symm_apply_apply _ z, hfd.fderiv] at hlc
    change tangentSpaceCastModel 𝓘(ℝ, E2) p
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E2) E2
          (fun y ↦ NormedSpace.fromTangentSpace y (B2 y (constVS2 a y) (constVS2 b y))) p z) = _
    rw [hlc]
    ext i; fin_cases i <;>
      simp [vec2_coord, e2, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;> ring
  simp only [hfl0, zero_add, leviCivita_constVS, map_zero, sub_zero] at hcurv
  rw [← cov2.curvatureTensor_apply p (hC u') (hC v') (hC w'), constVS2_eq, constVS2_eq,
    constVS2_eq] at hcurv
  apply (NormedSpace.fromTangentSpace p).injective; rw [hcurv]; simp only [map_add, map_sub,
    map_smul]; rw [hflB, hflB]; simp only [B2_apply, show S2.F p = modelEndo F2Model p from rfl,
    modelEndo_apply, F2Model_apply, g2_inner]; dsimp only [u', v', w']
  ext i; fin_cases i <;>
    (simp [vec2_coord, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
private def ι2 : C^∞⟮𝓘(ℝ), ℝ; 𝓡 2, E2⟯ :=
  ⟨fun t ↦ vec2 t t, (contDiff_vec2 contDiff_id contDiff_id).contMDiff⟩
private theorem mfderiv_ι2 (t : ℝ) (u : TangentSpace 𝓘(ℝ) t) :
    NormedSpace.fromTangentSpace (ι2 t) (mfderiv 𝓘(ℝ) (𝓡 2) ι2 t u) =
      vec2 (NormedSpace.fromTangentSpace t u) (NormedSpace.fromTangentSpace t u) := by
  have hfd : HasFDerivAt (ι2 : ℝ → E2) ((ContinuousLinearMap.id ℝ ℝ).smulRight (vec2 1 1)) t := by
    rw [show (ι2 : ℝ → E2) = fun y ↦ y • vec2 1 1 from funext fun y ↦ by
      change vec2 y y = y • vec2 1 1; simp [vec2, smul_add]]
    exact (hasFDerivAt_id t).smul_const (vec2 1 1)
  rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply, hfd.fderiv]
  change ((ContinuousLinearMap.id ℝ ℝ).smulRight (vec2 1 1)) (NormedSpace.fromTangentSpace t u) = _
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, vec2, smul_add,
    smul_smul, mul_one]
private theorem hinj2 (t : ℝ) : Function.Injective (mfderiv 𝓘(ℝ) (𝓡 2) ι2 t) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have h := congrArg (fun z ↦ NormedSpace.fromTangentSpace (ι2 t) z 0) hu
  rw [mfderiv_ι2, map_zero, PiLp.zero_apply, (vec2_coord _ _).1] at h
  exact (NormedSpace.fromTangentSpace t).injective (by rw [h, map_zero])
private def Nvec2 (t : ℝ) : TangentSpace (𝓡 2) (ι2 t) :=
  (NormedSpace.fromTangentSpace (ι2 t)).symm ((1 / Real.sqrt (2 * (1 + t ^ 2))) • vec2 1 (-1))
private theorem hN2diff : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, E2)) ∞ (fun t : ℝ ↦ TotalSpace.mk' E2
    (E := (ι2 : ℝ → E2) *ᵖ (TangentSpace (𝓡 2) : E2 → Type _)) t (Nvec2 t)) :=
  contMDiff_pullback_model_space ι2 ((contDiff_const.div ((contDiff_const.mul
    (contDiff_const.add (contDiff_id.pow 2))).sqrt fun t ↦ by positivity)
    fun t ↦ by positivity).smul (contDiff_const (c := vec2 1 (-1))))
private theorem hN2n (t : ℝ) : IsNormalVector g2 ι2 t (Nvec2 t) := by
  refine isNormalVector_of_inner_mfderiv g2 ι2 hinj2 fun u ↦ ?_
  rw [g2_inner, mfderiv_ι2, Nvec2, ContinuousLinearEquiv.apply_symm_apply,
    show ι2 t = vec2 t t from rfl]; simp only [vec2_coord, PiLp.smul_apply, smul_eq_mul]; ring
private theorem hN2unit (t : ℝ) : g2.inner (ι2 t) (Nvec2 t) (Nvec2 t) = 1 := by
  rw [g2_inner, Nvec2, ContinuousLinearEquiv.apply_symm_apply, show ι2 t = vec2 t t from rfl]
  simp only [vec2_coord, PiLp.smul_apply, smul_eq_mul]
  have hne : Real.sqrt (2 * (1 + t ^ 2)) ≠ 0 := by positivity
  field_simp; nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ 2 * (1 + t ^ 2))]
private theorem h2tan : IsTangentialHypersurface g2 ι2 S2 Nvec2 := by
  rw [isTangentialHypersurface_iff_F_mem g2 ι2 hinj2 (by simp) S2 Nvec2 hN2n hN2unit]; intro t
  refine ⟨constVS (1 / Real.sqrt (2 * (1 + t ^ 2))) t,
    (NormedSpace.fromTangentSpace (ι2 t)).injective <| by
      rw [show S2.F (ι2 t) (Nvec2 t) = modelEndo F2Model (ι2 t) (Nvec2 t) from rfl,
        modelEndo_apply, Nvec2, ContinuousLinearEquiv.apply_symm_apply, map_smul, F2Model_apply,
        mfderiv_ι2, from_constVS]; ext i; fin_cases i <;> simp [PiLp.smul_apply, vec2_coord]⟩
private theorem h2tg : IsTotallyGeodesic g2 ι2 hinj2 cov2 := by
  rw [isTotallyGeodesic_iff]; intro t
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  let u' := NormedSpace.fromTangentSpace t u; let v' := NormedSpace.fromTangentSpace t v
  rw [show v = constVS v' t from (ContinuousLinearEquiv.symm_apply_apply _ v).symm,
    secondFundForm_apply_eq g2 ι2 hinj2 cov2 ((contMDiff_constVS v' t).mdifferentiableAt
      (by simp)) u, show (fun s : ℝ ↦ (mfderiv 𝓘(ℝ) (𝓡 2) ι2 s (constVS v' s) : ((ι2 : ℝ → E2) *ᵖ
      (TangentSpace (𝓡 2) : E2 → Type _)) s)) = fun s ↦ constVS2 (vec2 v' v') (ι2 s) from
      funext fun s ↦ (NormedSpace.fromTangentSpace (ι2 s)).injective
        (by rw [mfderiv_ι2, from_constVS, from_constVS2]), CovariantDerivative.pullback_comp_apply
      cov2 ι2 (ι2.contMDiff.mdifferentiable (by simp) t) ((contMDiff_constVS (vec2 v' v')
      (ι2 t)).mdifferentiableAt (by simp)) u, cov2, CovariantDerivative.addOneForm_apply, add_apply,
    leviCivita_constVS, zero_add, show B2 (ι2 t) (constVS2 (vec2 v' v') (ι2 t))
      (mfderiv 𝓘(ℝ) (𝓡 2) ι2 t u) = mfderiv 𝓘(ℝ) (𝓡 2) ι2 t (constVS (-2 * t * v' * u') t) from
      (NormedSpace.fromTangentSpace (ι2 t)).injective (by
        rw [B2_apply, mfderiv_ι2, mfderiv_ι2]; dsimp only [u']; rw [from_constVS2, from_constVS]
        simp [show ι2 t = vec2 t t from rfl, vec2_coord, mul_assoc]), normalProj_mfderiv]; simp
/-- Explicit global `1`-dimensional totally geodesic tangential hypersurface counterexample in
`(ℝ², g = [[2+y², 1], [1, 2+x²]])` with `F = diag(1, -1)` and `c = 1/2 ≠ 0` showing that literal
`Thm 1006–1010` (`main.tex:1006–1010`) fails when `dim M = 1`. -/
theorem thm_1006_dim_one_counterexample :
    ∃ (E_M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
      (_ : FiniteDimensional ℝ E_M) (H_M : Type) (_ : TopologicalSpace H_M)
      (I : ModelWithCorners ℝ E_M H_M) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace H_M M)
      (_ : T2Space M) (_ : IsManifold I ∞ M) (_ : ConnectedSpace M) (_ : Nonempty M) (E_N : Type)
      (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N) (_ : FiniteDimensional ℝ E_N)
      (H_N : Type) (_ : TopologicalSpace H_N) (J : ModelWithCorners ℝ E_N H_N) (N : Type)
      (_ : TopologicalSpace N) (_ : ChartedSpace H_N N) (_ : T2Space N) (_ : IsManifold J ∞ N)
      (_ : ConnectedSpace N) (_ : Nonempty N)
      (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
      (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
      (_ : ContMDiffCovariantDerivative covN ∞) (S : AlmostProductLikeStructure J N gN) (c : ℝ)
      (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
      (Nvec : Π x : M, TangentSpace J (ι x)),
      Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1 ∧ Module.finrank ℝ E_M = 1 ∧
        IsLocallyProductLike S covN ∧ S.IsNontrivial ∧ S.IsPointwiseNontrivial ∧
        SatisfiesProductSpaceForm S covN c ∧ c = 1 / 2 ∧ ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞
          (fun y : M ↦ TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _))
            y (Nvec y)) ∧ (∀ y, IsNormalVector gN ι y (Nvec y)) ∧
        (∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1) ∧ IsTangentialHypersurface gN ι S Nvec ∧
        IsTotallyGeodesic gN ι hinj covN ∧ ∃ y : N, covN.curvatureTensor y ≠ 0 := by
  have := contMDiff_cov2
  have hR0 : cov2.curvatureTensor (0 : E2) ≠ 0 := fun h0 ↦ by
    let e0 : TangentSpace (𝓡 2) (0 : E2) := constVS2 (vec2 1 0) 0
    let e1 : TangentSpace (𝓡 2) (0 : E2) := constVS2 (vec2 0 1) 0
    have hsp := (satisfiesProductSpaceForm_iff S2 cov2 (1 / 2)).mp satisfiesProductSpaceForm_S2
      0 e0 e1 e0
    rw [show cov2.curvatureTensor (0 : E2) e0 e1 e0 = 0 by simp [h0]] at hsp
    have hc := congrArg (fun z : TangentSpace (𝓡 2) (0 : E2) ↦
      NormedSpace.fromTangentSpace (0 : E2) z 0) hsp
    simp only [map_zero, PiLp.zero_apply, map_add, map_sub, map_smul, show S2.F 0 =
      modelEndo F2Model 0 from rfl, modelEndo_apply, F2Model_apply, g2_inner, e0, e1,
      from_constVS2, vec2_coord, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc
    norm_num at hc
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, ℝ, inferInstance, 𝓘(ℝ), ℝ, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, E2, inferInstance,
    inferInstance, inferInstance, E2, inferInstance, 𝓡 2, E2, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, g2, cov2, contMDiff_cov2, S2,
    1 / 2, ι2, hinj2, Nvec2, by simp, Module.finrank_self ℝ, isLocallyProductLike_S2,
    isNontrivial_of_pointwise S2 isPointwiseNontrivial_S2, isPointwiseNontrivial_S2,
    satisfiesProductSpaceForm_S2, rfl, hN2diff, hN2n, hN2unit, h2tan, h2tg, 0, hR0⟩
/-- Literal disproof of `Thm 1006–1010` (`main.tex:1006–1010`): omitting the dimension hypothesis
`2 ≤ dim M` leaves the flatness conclusion false even for connected nonempty manifolds with
`S.IsNontrivial` and `S.IsPointwiseNontrivial` (`thm_1006_dim_one_counterexample` has `c = 1/2`). -/
theorem thm_1006_literal_disproof :
    ¬ ∀ (E_M : Type)
        (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M) (_ : FiniteDimensional ℝ E_M)
        (H_M : Type) (_ : TopologicalSpace H_M) (I : ModelWithCorners ℝ E_M H_M) (M : Type)
        (_ : TopologicalSpace M) (_ : ChartedSpace H_M M) (_ : T2Space M) (_ : IsManifold I ∞ M)
        (_ : ConnectedSpace M) (_ : Nonempty M)
        (E_N : Type) (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N)
        (_ : FiniteDimensional ℝ E_N) (H_N : Type) (_ : TopologicalSpace H_N)
        (J : ModelWithCorners ℝ E_N H_N) (N : Type) (_ : TopologicalSpace N)
        (_ : ChartedSpace H_N N) (_ : T2Space N) (_ : IsManifold J ∞ N) (_ : ConnectedSpace N)
        (_ : Nonempty N) (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
        (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
        (_ : ContMDiffCovariantDerivative covN ∞) (S : AlmostProductLikeStructure J N gN)
        (c : ℝ) (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
        (Nvec : Π x : M, TangentSpace J (ι x)),
        Module.finrank ℝ E_N = Module.finrank ℝ E_M + 1 → IsLocallyProductLike S covN →
          S.IsNontrivial → S.IsPointwiseNontrivial → SatisfiesProductSpaceForm S covN c →
          ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y : M ↦ TotalSpace.mk' E_N
            (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Nvec y)) →
          (∀ y, IsNormalVector gN ι y (Nvec y)) → (∀ y, gN.inner (ι y) (Nvec y) (Nvec y) = 1) →
          IsTangentialHypersurface gN ι S Nvec → IsTotallyGeodesic gN ι hinj covN →
          ∀ y : N, covN.curvatureTensor y = 0 := fun H ↦ by
  obtain ⟨E_M, _, _, _, H_M, _, I, M, _, _, hT2M, hManM, hconnM, hneM, E_N, _, _, _, H_N, _, J, N,
    _, _, hT2N, hManN, hconnN, hneN, gN, covN, _, S, c, ι, hinj, Nvec, hdim, _, hloc, hnt, hpw, ho,
    _, hNdiff, hNn, hNunit, htan, htg, y, hy⟩ := thm_1006_dim_one_counterexample
  exact hy (H E_M _ _ _ H_M _ I M _ _ hT2M hManM hconnM hneM E_N _ _ _ H_N _ J N _ _ hT2N hManN
    hconnN hneN gN covN _ S c ι hinj Nvec hdim hloc hnt hpw ho hNdiff hNn hNunit htan htg y)
end Thm1006Counterexample

end Papers.arxiv_2212_02862

end
