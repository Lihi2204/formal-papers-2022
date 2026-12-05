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

public import Papers.arxiv_2212_02862.SubmanifoldCurvatureEqs

import PaperLib.Geometry.Riemannian.PullbackConnection
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Sharpness Counterexamples on `S² × S²` for `Takano:thm:646`

Explicit `S² × S²` counterexamples demonstrating the sharpness of both additional hypotheses
`2 ≤ Module.finrank ℝ E_M` and `[ConnectedSpace M]` in `thm_646_sharp` (`main.tex:646–653`, noting
`main.tex:644` even states `dim M > 2`):

- `thm_646_dim_one_counterexample`: connected `1`-dimensional totally geodesic immersion
  `ι(t) = (γ(2 t), γ(t))` of `ℝ` into `(S² × S², g_prod, F(u, v) = (u, -v))` (`c = 1 / 2`).
- `thm_646_disconnected_counterexample`: disconnected `2`-dimensional totally geodesic immersion of
  `{p ∈ S² | p₂ ≠ 0}` into `S² × S²` matching `p ↦ (p, p₀)` on `{p₂ > 0}` and `p ↦ (p, p)` on
  `{p₂ < 0}` (`c = 1 / 2`).
- `thm_646_missing_hypotheses_disproof`: literal disproof of the unguarded statement of
  `main.tex:646–653` without `2 ≤ dim M` and `[ConnectedSpace M]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold Metric TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

section S2ProdCounterexamples

open scoped TauCeti

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev S2Prod := S2 × S2
private abbrev IS2 := 𝓡 2
private abbrev IN := (𝓡 2).prod (𝓡 2)

private theorem instFactFinrankE3 : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem instIsManifoldS2Inf : IsManifold IS2 ∞ S2 :=
  IsManifold.of_le (n := ω) le_top

private theorem instIsContMDiffRiemannianBundleS2Inf :
    IsContMDiffRiemannianBundle IS2 ∞ E2 (fun x : S2 ↦ TangentSpace IS2 x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

attribute [local instance] instFactFinrankE3 instIsManifoldS2Inf
  instIsContMDiffRiemannianBundleS2Inf

private noncomputable def gS2Prod :
    ContMDiffRiemannianMetric IN ∞ (E2 × E2) (fun p : S2Prod ↦ TangentSpace IN p) :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

private theorem gS2Prod_inner_eq (p : S2Prod) (v w : TangentSpace IN p) :
    gS2Prod.inner p v w = inner ℝ v w := by
  rw [gS2Prod, Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

private theorem gS2Prod_toNondegenerateMetric_eq :
    gS2Prod.toNondegenerateMetric =
      ContMDiffNondegenerateMetric.ofRiemannianBundle IN S2Prod := by
  ext p v w
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, gS2Prod_inner_eq]

private def prodF (p : S2Prod) : TangentSpace IN p →L[ℝ] TangentSpace IN p :=
  let e := tangentSpaceProdEquiv (I := IS2) (J := IS2) p
  e.symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ (TangentSpace IS2 p.1) (TangentSpace IS2 p.2)).prod
      (-ContinuousLinearMap.snd ℝ (TangentSpace IS2 p.1) (TangentSpace IS2 p.2))).comp
      e.toContinuousLinearMap)

private theorem tangentSpaceProdEquiv_prodF (p : S2Prod) (v : TangentSpace IN p) :
    tangentSpaceProdEquiv p (prodF p v) =
      ((tangentSpaceProdEquiv p v).1, -(tangentSpaceProdEquiv p v).2) := by
  dsimp [prodF]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem contMDiff_prodF :
    ContMDiff IN (IN.prod 𝓘(ℝ, (E2 × E2) →L[ℝ] (E2 × E2))) ∞
      (fun p : S2Prod ↦ TotalSpace.mk' ((E2 × E2) →L[ℝ] (E2 × E2))
        (E := fun q : S2Prod ↦ TangentSpace IN q →L[ℝ] TangentSpace IN q) p (prodF p)) := by
  let c₀ : (E2 × E2) →L[ℝ] (E2 × E2) :=
    (ContinuousLinearMap.fst ℝ E2 E2).prod (-ContinuousLinearMap.snd ℝ E2 E2)
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const (c := fun _ ↦ c₀)
    fun a p hp₁ _ ↦ ?_
  have hp' : p ∈ (chartAt (ModelProd E2 E2) a).source := by simpa using hp₁
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  have h1 := tangentSpaceProdEquiv_symmL_trivializationAt (I := IS2) (J := IS2) hp' v
  let e := trivializationAt (E2 × E2) (TangentSpace IN) a
  have hsymm_eq : prodF p (e.symmL ℝ p v) = e.symmL ℝ p (c₀ v) := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodF, h1, tangentSpaceProdEquiv_symmL_trivializationAt hp']
    exact Prod.ext rfl (map_neg _ _).symm
  rw [hsymm_eq, e.continuousLinearMapAt_symmL (R := ℝ) hp₁]

private def SProd : AlmostProductLikeStructure IN S2Prod gS2Prod where
  F := prodF
  FStar := prodF
  contMDiff_F := contMDiff_prodF
  contMDiff_FStar := contMDiff_prodF
  F_sq p v := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodF, tangentSpaceProdEquiv_prodF, neg_neg]
  inner_F_eq p u v := by
    simp only [gS2Prod_inner_eq, inner_tangentSpace_prod, tangentSpaceProdEquiv_prodF,
      inner_neg_left, inner_neg_right]

private theorem SProd_F (p : S2Prod) : SProd.F p = prodF p := rfl

private abbrev covProd :
    CovariantDerivative IN (E2 × E2) (fun p : S2Prod ↦ TangentSpace IN p) :=
  CovariantDerivative.leviCivitaConnection IN S2Prod

private theorem isLocallyProductLike_SProd : IsLocallyProductLike SProd covProd := by
  rw [isLocallyProductLike_def]
  have hlc : (ContMDiffNondegenerateMetric.ofRiemannianBundle IN S2Prod).IsLeviCivitaConnection
      covProd :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      IN S2Prod
  have hstat : gS2Prod.toNondegenerateMetric.IsStatisticalConnection covProd := by
    rw [gS2Prod_toNondegenerateMetric_eq, ContMDiffNondegenerateMetric.isStatisticalConnection_iff]
    refine ⟨covProd.isTorsionFree_iff_torsion_eq_zero.mpr hlc.torsion, ?_⟩
    rw [ContMDiffNondegenerateMetric.isCodazziPair_def]
    intro p a b d
    simp only [ContMDiffNondegenerateMetric.cubicForm_apply, hlc.derivBilinearTensor_eq_zero p,
      zero_apply]
  refine ⟨hstat, fun p ↦ ?_⟩
  ext v u
  rw [zero_apply, zero_apply]
  obtain ⟨Y₁, hY₁, hY₁p⟩ := exists_contMDiff_section_eq IS2 E2 ∞ (tangentSpaceProdEquiv p u).1
  obtain ⟨Y₂, hY₂, hY₂p⟩ := exists_contMDiff_section_eq IS2 E2 ∞ (tangentSpaceProdEquiv p u).2
  let Y : Π q : S2Prod, TangentSpace IN q := prodVectorField Y₁ Y₂
  have hY : ContMDiff IN IN.tangent ∞ (T% Y) := contMDiff_prodVectorField hY₁ hY₂
  have hYp : Y p = u := by
    apply (tangentSpaceProdEquiv p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, hY₁p, hY₂p]
  rw [← hYp, covProd.hom_apply covProd (SProd.mdifferentiableAt_F p)
    ((hY p).mdifferentiableAt (by simp)) v, sub_eq_zero]
  have hFY_eq : (fun q ↦ SProd.F q (Y q)) = prodVectorField Y₁ (-Y₂) := by
    funext q
    apply (tangentSpaceProdEquiv q).injective
    rw [SProd_F, tangentSpaceProdEquiv_prodF, tangentSpaceProdEquiv_prodVectorField,
      tangentSpaceProdEquiv_prodVectorField]
    rfl
  rw [hFY_eq]
  apply (tangentSpaceProdEquiv p).injective
  have hY₁d : MDifferentiableAt IS2 IS2.tangent (T% Y₁) p.1 :=
    (hY₁ p.1).mdifferentiableAt (by simp)
  have hY₂d : MDifferentiableAt IS2 IS2.tangent (T% Y₂) p.2 :=
    (hY₂ p.2).mdifferentiableAt (by simp)
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hY₁d
      (mdifferentiableAt_neg_section hY₂d),
    SProd_F, tangentSpaceProdEquiv_prodF,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hY₁d hY₂d]
  have hneg : leviCivitaConnection IS2 S2 (-Y₂) p.2 = -(leviCivitaConnection IS2 S2 Y₂ p.2) :=
    (leviCivitaConnection IS2 S2).isCovariantDerivativeOnUniv.neg hY₂d (Set.mem_univ p.2)
  rw [hneg]
  simp only [neg_apply]

private theorem isPointwiseNontrivial_SProd : SProd.IsPointwiseNontrivial := by
  rw [AlmostProductLikeStructure.isPointwiseNontrivial_iff]
  intro p
  let v₁ : TangentSpace IS2 p.1 :=
    (tangentSpaceCastModel IS2 p.1).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let v₂ : TangentSpace IS2 p.2 :=
    (tangentSpaceCastModel IS2 p.2).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : E2 ↦ z 0) (congrArg (tangentSpaceCastModel IS2 p.1) h0)
    simp [v₁, EuclideanSpace.single] at h
  have hv₂ : v₂ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : E2 ↦ z 0) (congrArg (tangentSpaceCastModel IS2 p.2) h0)
    simp [v₂, EuclideanSpace.single] at h
  refine ⟨fun h1 ↦ hv₂ ?_, fun h2 ↦ hv₁ ?_⟩
  · have h1w : prodF p ((tangentSpaceProdEquiv p).symm (0, v₂)) =
        (tangentSpaceProdEquiv p).symm (0, v₂) := by
      rw [← SProd_F, h1, ContinuousLinearMap.id_apply]
    have h := congrArg (fun z : TangentSpace IN p ↦ (tangentSpaceProdEquiv p z).2) h1w
    rw [tangentSpaceProdEquiv_prodF, ContinuousLinearEquiv.apply_symm_apply] at h
    have h' : (2 : ℝ) • v₂ = 0 := by
      rw [two_smul ℝ v₂]
      exact add_eq_zero_iff_eq_neg.mpr h.symm
    exact (smul_eq_zero.mp h').resolve_left two_ne_zero
  · have h2w : prodF p ((tangentSpaceProdEquiv p).symm (v₁, 0)) =
        -((tangentSpaceProdEquiv p).symm (v₁, 0)) := by
      rw [← SProd_F, h2, neg_apply, ContinuousLinearMap.id_apply]
    have h := congrArg (fun z : TangentSpace IN p ↦ (tangentSpaceProdEquiv p z).1) h2w
    rw [tangentSpaceProdEquiv_prodF, map_neg, ContinuousLinearEquiv.apply_symm_apply] at h
    have h' : (2 : ℝ) • v₁ = 0 := by
      rw [two_smul ℝ v₁]
      exact add_eq_zero_iff_eq_neg.mpr h
    exact (smul_eq_zero.mp h').resolve_left two_ne_zero

private theorem isNontrivial_SProd : SProd.IsNontrivial := by
  let e₀ : S2 := ⟨EuclideanSpace.single (0 : Fin 3) 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [EuclideanSpace.single]⟩
  have hpw := (AlmostProductLikeStructure.isPointwiseNontrivial_iff SProd).mp
    isPointwiseNontrivial_SProd (e₀, e₀)
  rw [AlmostProductLikeStructure.isNontrivial_iff]
  exact ⟨⟨(e₀, e₀), hpw.1⟩, ⟨(e₀, e₀), hpw.2⟩⟩

private theorem satisfiesProductSpaceForm_SProd :
    SatisfiesProductSpaceForm SProd covProd (1 / 2 : ℝ) := by
  rw [satisfiesProductSpaceForm_iff]
  intro p u v w
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    TauCeti.curvatureTensor_sphere, TauCeti.curvatureTensor_sphere]
  simp only [map_smul, map_add, map_sub, gS2Prod_inner_eq, inner_tangentSpace_prod,
    SProd_F, tangentSpaceProdEquiv_prodF, inner_neg_left, inner_neg_right]
  apply Prod.ext
  · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub]
    module
  · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub]
    module

private theorem covDerivSigma_eq_zero_of_isTotallyGeodesic
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I ∞ M]
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N] [IsManifold J ∞ N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞] (htg : IsTotallyGeodesic gN ι hinj covN)
    (x : M) (u v w : TangentSpace I x) :
    covDerivSigma gN ι hinj covN x u v w = 0 := by
  have hσ := (isTotallyGeodesic_iff gN ι hinj covN).mp htg
  have hz : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        ((0 : Π z : M, TangentSpace J (ι z)) y)) x :=
    (contMDiff_zeroSection (IB := I) (n := 1) ℝ
      ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x).mdifferentiableAt one_ne_zero
  have hnz : normalCov gN ι hinj covN (0 : Π y : M, TangentSpace J (ι y)) x u = 0 := by
    have h := normalCov_add gN ι hinj covN (V := 0) (W := 0) hz hz u
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [← FiberBundle.extend_apply_self E_M v, ← FiberBundle.extend_apply_self E_M w,
    covDerivSigma_apply_eq gN ι hinj covN (FiberBundle.mdifferentiableAt_extend I E_M v)
      (FiberBundle.mdifferentiableAt_extend I E_M w) u,
    show (fun y ↦ secondFundForm gN ι hinj covN y (FiberBundle.extend E_M v y)
      (FiberBundle.extend E_M w y)) = 0 from funext fun y ↦ by simp [hσ y], hnz, hσ x]
  simp

private abbrev EmbSpace := WithLp 2 (E3 × E3)

private noncomputable def embL1 : E3 →L[ℝ] EmbSpace :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.inl ℝ E3 E3)

private noncomputable def embL2 : E3 →L[ℝ] EmbSpace :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.inr ℝ E3 E3)

private noncomputable def embS2Prod (p : S2Prod) : EmbSpace :=
  WithLp.toLp 2 ((p.1 : E3), (p.2 : E3))

private theorem embS2Prod_eq (p : S2Prod) :
    embS2Prod p = embL1 (p.1 : E3) + embL2 (p.2 : E3) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3).injective
  simp [embS2Prod, embL1, embL2]

private theorem contMDiff_embS2Prod :
    ContMDiff IN 𝓘(ℝ, EmbSpace) ω embS2Prod := by
  rw [show embS2Prod = fun p ↦ embL1 (p.1 : E3) + embL2 (p.2 : E3) from funext embS2Prod_eq]
  exact (embL1.contDiff.contMDiff.comp
      ((contMDiff_coe_sphere (E := E3) (n := 2)).comp contMDiff_fst)).add
    (embL2.contDiff.contMDiff.comp
      ((contMDiff_coe_sphere (E := E3) (n := 2)).comp contMDiff_snd))

private theorem mvfderiv_embS2Prod (p : S2Prod) (v : TangentSpace IN p) :
    mvfderiv IN embS2Prod p v =
      WithLp.toLp 2
        (mvfderiv IS2 ((↑) : S2 → E3) p.1 (tangentSpaceProdEquiv p v).1,
         mvfderiv IS2 ((↑) : S2 → E3) p.2 (tangentSpaceProdEquiv p v).2) := by
  have h1 : MDifferentiableAt IN 𝓘(ℝ, E3) (fun q : S2Prod ↦ (q.1 : E3)) p :=
    ((contMDiff_coe_sphere (E := E3) (n := 2) (m := 1)).comp contMDiff_fst).mdifferentiable
      one_ne_zero p
  have h2 : MDifferentiableAt IN 𝓘(ℝ, E3) (fun q : S2Prod ↦ (q.2 : E3)) p :=
    ((contMDiff_coe_sphere (E := E3) (n := 2) (m := 1)).comp contMDiff_snd).mdifferentiable
      one_ne_zero p
  have hL1 : MDifferentiableAt IN 𝓘(ℝ, EmbSpace) (fun q : S2Prod ↦ embL1 (q.1 : E3)) p :=
    embL1.mdifferentiableAt.comp p h1
  have hL2 : MDifferentiableAt IN 𝓘(ℝ, EmbSpace) (fun q : S2Prod ↦ embL2 (q.2 : E3)) p :=
    embL2.mdifferentiableAt.comp p h2
  rw [show embS2Prod = fun q ↦ embL1 (q.1 : E3) + embL2 (q.2 : E3) from funext embS2Prod_eq,
    mvfderiv_fun_add hL1 hL2, add_apply,
    show (fun q : S2Prod ↦ embL1 (q.1 : E3)) = (embL1 : E3 → EmbSpace) ∘
      (fun q : S2Prod ↦ (q.1 : E3)) from rfl,
    show (fun q : S2Prod ↦ embL2 (q.2 : E3)) = (embL2 : E3 → EmbSpace) ∘
      (fun q : S2Prod ↦ (q.2 : E3)) from rfl,
    embL1.mvfderiv_comp_apply h1 v, embL2.mvfderiv_comp_apply h2 v]
  rw [show (fun q : S2Prod ↦ (q.1 : E3)) = ((↑) : S2 → E3) ∘ Prod.fst from rfl,
    show (fun q : S2Prod ↦ (q.2 : E3)) = ((↑) : S2 → E3) ∘ Prod.snd from rfl,
    mvfderiv_comp_apply p
      ((contMDiff_coe_sphere (E := E3) (n := 2) (m := 1)).mdifferentiable one_ne_zero p.1)
      ((contMDiffAt_fst (n := ∞)).mdifferentiableAt (by simp)) v,
    mvfderiv_comp_apply p
      ((contMDiff_coe_sphere (E := E3) (n := 2) (m := 1)).mdifferentiable one_ne_zero p.2)
      ((contMDiffAt_snd (n := ∞)).mdifferentiableAt (by simp)) v]
  have hL1_eq (x : E3) : WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3 (embL1 x) = (x, 0) := rfl
  have hL2_eq (y : E3) : WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3 (embL2 y) = (0, y) := rfl
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3).injective
  rw [map_add, hL1_eq, hL2_eq]
  apply Prod.ext
  · simp only [Prod.fst_add, mfderiv_fst, add_zero, tangentSpaceProdEquiv_apply]; rfl
  · simp only [Prod.snd_add, mfderiv_snd, zero_add, tangentSpaceProdEquiv_apply]; rfl

private theorem inner_eq_inner_mvfderiv_embS2Prod (p : S2Prod) (v w : TangentSpace IN p) :
    inner ℝ v w = inner ℝ (mvfderiv IN embS2Prod p v) (mvfderiv IN embS2Prod p w) := by
  rw [mvfderiv_embS2Prod, mvfderiv_embS2Prod, WithLp.prod_inner_apply, inner_tangentSpace_prod,
    inner_tangentSpace_sphere, inner_tangentSpace_sphere]

private noncomputable def dimOneE0 : S2 :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [EuclideanSpace.single]⟩

private noncomputable def dimOneE1 : S2 :=
  ⟨EuclideanSpace.single (1 : Fin 3) 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [EuclideanSpace.single]⟩

private theorem dimOneHe : inner ℝ (dimOneE0 : E3) (dimOneE1 : E3) = 0 := by
  rw [PiLp.inner_apply]; simp [dimOneE0, dimOneE1, EuclideanSpace.single]

private noncomputable def dimOneGamma : ℝ → S2 :=
  TauCeti.sphereGreatCircle (E := E3) dimOneE0 dimOneE1 dimOneHe

private theorem contMDiff_dimOneGamma : ContMDiff 𝓘(ℝ) IS2 ∞ dimOneGamma :=
  (TauCeti.contMDiff_sphereGreatCircle dimOneE0 dimOneE1 dimOneHe).of_le le_top

private noncomputable def dimOneImm : C^∞⟮𝓘(ℝ), ℝ; IN, S2Prod⟯ :=
  ⟨fun t ↦ (dimOneGamma (2 * t), dimOneGamma t),
    (contMDiff_dimOneGamma.comp (contDiff_const.mul contDiff_id).contMDiff).prodMk
      contMDiff_dimOneGamma⟩

private noncomputable def dimOneUnitVec (t : ℝ) : TangentSpace 𝓘(ℝ) t :=
  (NormedSpace.fromTangentSpace t).symm (1 : ℝ)

private theorem dimOneUnitVec_apply (t : ℝ) : dimOneUnitVec t = (1 : ℝ) :=
  NormedSpace.fromTangentSpace_symm_apply t 1

private theorem dimOneImm_mfderiv (t : ℝ) :
    mfderiv 𝓘(ℝ) IN dimOneImm t (dimOneUnitVec t) =
      (tangentSpaceProdEquiv (dimOneImm t)).symm
        ((2 : ℝ) • curveVelocity IS2 dimOneGamma (2 * t),
         curveVelocity IS2 dimOneGamma t) := by
  have h2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r : ℝ ↦ 2 * r) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hγ1 : MDifferentiableAt 𝓘(ℝ) IS2 (fun r ↦ dimOneGamma (2 * r)) t :=
    (contMDiff_dimOneGamma.comp h2).mdifferentiable (by simp) t
  have hγ2 : MDifferentiableAt 𝓘(ℝ) IS2 dimOneGamma t :=
    contMDiff_dimOneGamma.mdifferentiable (by simp) t
  have hfst : mfderiv 𝓘(ℝ) IS2 (fun r ↦ dimOneGamma (2 * r)) t (dimOneUnitVec t) =
      (2 : ℝ) • curveVelocity IS2 dimOneGamma (2 * t) := by
    have hm2 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ ↦ 2 * r) t (dimOneUnitVec t) =
        (NormedSpace.fromTangentSpace (2 * t)).symm (2 : ℝ) := by
      have hd : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      apply (NormedSpace.fromTangentSpace (2 * t)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_apply,
        ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
        hd.hasFDerivAt.fderiv]
      simp [dimOneUnitVec_apply]
    rw [show (fun r ↦ dimOneGamma (2 * r)) = dimOneGamma ∘ (fun r : ℝ ↦ 2 * r) from rfl,
      mfderiv_comp_apply t (contMDiff_dimOneGamma.mdifferentiable (by simp) (2 * t))
        (h2.mdifferentiable (by simp) t) (dimOneUnitVec t), hm2]
    have h2eq : (NormedSpace.fromTangentSpace (2 * t)).symm (2 : ℝ) =
        (2 : ℝ) • dimOneUnitVec (2 * t) := by
      apply (NormedSpace.fromTangentSpace (2 * t)).injective
      simp [dimOneUnitVec]
    rw [h2eq, map_smul, curveVelocity_apply, dimOneUnitVec_apply]
  have hsnd : mfderiv 𝓘(ℝ) IS2 dimOneGamma t (dimOneUnitVec t) =
      curveVelocity IS2 dimOneGamma t := by
    rw [curveVelocity_apply, dimOneUnitVec_apply]
  let w0 : TangentSpace IN (dimOneImm t) :=
    ((mfderiv 𝓘(ℝ) IS2 (fun r ↦ dimOneGamma (2 * r)) t).prod
      (mfderiv 𝓘(ℝ) IS2 dimOneGamma t)) (dimOneUnitVec t)
  have hprod : tangentSpaceProdEquiv (dimOneImm t)
        (mfderiv 𝓘(ℝ) IN dimOneImm t (dimOneUnitVec t)) =
      tangentSpaceProdEquiv (dimOneImm t) w0 :=
    congrArg (fun L ↦ tangentSpaceProdEquiv (dimOneImm t) (L (dimOneUnitVec t)))
      (hγ1.hasMFDerivAt.prodMk hγ2.hasMFDerivAt).mfderiv
  apply (tangentSpaceProdEquiv (dimOneImm t)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hprod]
  simp only [w0, ContinuousLinearMap.prod_apply, hfst, hsnd]
  let rhs : TangentSpace IN (dimOneImm t) :=
    ((2 : ℝ) • curveVelocity IS2 dimOneGamma (2 * t), curveVelocity IS2 dimOneGamma t)
  exact tangentSpaceProdEquiv_apply (I := IS2) (J := IS2) (dimOneImm t) rhs

private theorem dimOneImm_inj (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ) IN dimOneImm t) := by
  have hne1 : mfderiv 𝓘(ℝ) IN dimOneImm t (dimOneUnitVec t) ≠ 0 := by
    intro h0
    have h2 := congrArg
      (fun z : TangentSpace IN (dimOneImm t) ↦ (tangentSpaceProdEquiv (dimOneImm t) z).2) h0
    rw [dimOneImm_mfderiv t, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceProdEquiv_apply] at h2
    have hn : ‖curveVelocity IS2 dimOneGamma t‖ = 1 :=
      TauCeti.norm_curveVelocity_sphereGreatCircle dimOneE0 dimOneE1 dimOneHe t
    rw [show curveVelocity IS2 dimOneGamma t = 0 from h2, norm_zero] at hn
    exact zero_ne_one hn
  intro u v huv
  have h := sub_eq_zero.mpr huv
  have huv' : u - v = (NormedSpace.fromTangentSpace t (u - v)) • dimOneUnitVec t := by
    apply (NormedSpace.fromTangentSpace t).injective
    simp [dimOneUnitVec]
  rw [← map_sub, huv', map_smul] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hne1)

private theorem dimOneImm_isTotallyGeodesic :
    IsTotallyGeodesic gS2Prod dimOneImm dimOneImm_inj covProd := by
  rw [isTotallyGeodesic_iff]
  intro t
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [zero_apply]
  have hsig11 : secondFundForm gS2Prod dimOneImm dimOneImm_inj covProd t
      (dimOneUnitVec t) (dimOneUnitVec t) = 0 := by
    have hY_eq : FiberBundle.extend ℝ (dimOneUnitVec t) = dimOneUnitVec := by
      funext y
      rw [extend_eq_trivializationAt_symm]
      change (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) t).symm y (1 : ℝ) = (1 : ℝ)
      rw [← (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) t).symmL_apply (R := ℝ) (by simp),
        TangentBundle.symmL_model_space]
      rfl
    have hY : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% dimOneUnitVec) t :=
      hY_eq ▸ FiberBundle.mdifferentiableAt_extend 𝓘(ℝ) ℝ (dimOneUnitVec t)
    have hσ := secondFundForm_apply_eq gS2Prod dimOneImm dimOneImm_inj covProd hY (dimOneUnitVec t)
    have hpb : (covProd.pullback 𝓘(ℝ) dimOneImm)
        (fun y : ℝ ↦ (mfderiv 𝓘(ℝ) IN dimOneImm y (dimOneUnitVec y) :
          ((dimOneImm : ℝ → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _)) y))
        t (dimOneUnitVec t) =
        alongCurve covProd dimOneImm (curveVelocity IN dimOneImm) t := by
      have hsec := mdifferentiableAt_mfderiv_comp dimOneImm hY
      have hcv : (fun y : ℝ ↦ (mfderiv 𝓘(ℝ) IN dimOneImm y (dimOneUnitVec y) :
          ((dimOneImm : ℝ → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _)) y)) =
          fun y ↦ curveVelocity IN dimOneImm y :=
        funext fun y ↦ by rw [curveVelocity_apply, dimOneUnitVec_apply]
      rw [show dimOneUnitVec t = (1 : ℝ) from dimOneUnitVec_apply t,
        pullback_curve_apply_one_eq_alongCurve covProd dimOneImm
          (dimOneImm.contMDiff.mdifferentiable (by simp) t) hsec]
      exact congrArg (fun V ↦ alongCurve covProd dimOneImm V t) hcv
    have hacc : alongCurve covProd dimOneImm (curveVelocity IN dimOneImm) t = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      have : IsManifold IN 2 S2Prod := IsManifold.of_le (n := ∞) (by norm_num)
      have hVcoord :=
        differentiableAt_sectionCoord_curveVelocity (dimOneImm : ℝ → S2Prod)
          (dimOneImm.contMDiff.of_le (by norm_num)).contMDiffOn isOpen_univ (Set.mem_univ t)
      have hcurve_emb :
          (fun r ↦ mvfderiv IN embS2Prod (dimOneImm r) (curveVelocity IN dimOneImm r)) =
          fun r ↦ WithLp.toLp 2
            ((2 : ℝ) • (-Real.sin (2 * r) • (dimOneE0 : E3) +
               Real.cos (2 * r) • (dimOneE1 : E3)),
             -Real.sin r • (dimOneE0 : E3) + Real.cos r • (dimOneE1 : E3)) := by
        funext r
        rw [mvfderiv_embS2Prod, curveVelocity_apply, ← dimOneUnitVec_apply r, dimOneImm_mfderiv r,
          ContinuousLinearEquiv.apply_symm_apply]
        change WithLp.toLp 2
            (mvfderiv IS2 ((↑) : S2 → E3) (dimOneGamma (2 * r))
              ((2 : ℝ) • curveVelocity IS2 dimOneGamma (2 * r)),
             mvfderiv IS2 ((↑) : S2 → E3) (dimOneGamma r)
              (curveVelocity IS2 dimOneGamma r)) = _
        rw [dimOneGamma, map_smul, TauCeti.mvfderiv_coe_curveVelocity_sphereGreatCircle,
          TauCeti.mvfderiv_coe_curveVelocity_sphereGreatCircle]
      let a : EmbSpace := WithLp.toLp 2
        (-(4 : ℝ) • (dimOneGamma (2 * t) : E3), -(dimOneGamma t : E3))
      have ha : HasDerivAt
          (fun r ↦ mvfderiv IN embS2Prod (dimOneImm r) (curveVelocity IN dimOneImm r)) a t := by
        rw [hcurve_emb]
        have hd1 : HasDerivAt
            (fun r ↦ (2 : ℝ) •
              (-Real.sin (2 * r) • (dimOneE0 : E3) + Real.cos (2 * r) • (dimOneE1 : E3)))
            (-(4 : ℝ) • (dimOneGamma (2 * t) : E3)) t := by
          have h2r : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 t := by
            simpa using (hasDerivAt_id t).const_mul 2
          have hs := (((Real.hasDerivAt_sin (2 * t)).comp t h2r).smul_const (dimOneE0 : E3)).neg
          have hc := ((Real.hasDerivAt_cos (2 * t)).comp t h2r).smul_const (dimOneE1 : E3)
          convert (hs.add hc).const_smul (2 : ℝ) using 1
          · funext r
            simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Function.comp_def]
            module
          · rw [dimOneGamma, TauCeti.coe_sphereGreatCircle]; module
        have hd2 : HasDerivAt
            (fun r ↦ -Real.sin r • (dimOneE0 : E3) + Real.cos r • (dimOneE1 : E3))
            (-(dimOneGamma t : E3)) t := by
          convert (((Real.hasDerivAt_sin t).smul_const (dimOneE0 : E3)).neg).add
            ((Real.hasDerivAt_cos t).smul_const (dimOneE1 : E3)) using 1
          · funext r; simp only [Pi.add_apply, Pi.neg_apply]; module
          · rw [dimOneGamma, TauCeti.coe_sphereGreatCircle]; module
        exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 E3).symm.hasFDerivAt.comp_hasDerivAt t
          (hd1.prodMk hd2))
      have hlc :=
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
          IN).inner_alongCurve_eq_inner (contMDiff_embS2Prod.of_le le_top).contMDiffAt
          inner_eq_inner_mvfderiv_embS2Prod (dimOneImm.contMDiff.mdifferentiable (by simp) t)
          hVcoord ha w
      rw [hlc, mvfderiv_embS2Prod, WithLp.prod_inner_apply, inner_zero_left]
      change inner ℝ (-(4 : ℝ) • ((dimOneImm t).1 : E3))
            (mvfderiv IS2 ((↑) : S2 → E3) (dimOneImm t).1
              (tangentSpaceProdEquiv (dimOneImm t) w).1) +
          inner ℝ (-((dimOneImm t).2 : E3))
            (mvfderiv IS2 ((↑) : S2 → E3) (dimOneImm t).2
              (tangentSpaceProdEquiv (dimOneImm t) w).2) = 0
      rw [real_inner_smul_left, inner_neg_left,
        TauCeti.inner_coe_mvfderiv_subtypeVal_sphere,
        TauCeti.inner_coe_mvfderiv_subtypeVal_sphere]
      ring
    rw [hσ, hpb, hacc, map_zero]
  have hu' : u = (NormedSpace.fromTangentSpace t u) • dimOneUnitVec t := by
    apply (NormedSpace.fromTangentSpace t).injective; simp [dimOneUnitVec]
  have hv' : v = (NormedSpace.fromTangentSpace t v) • dimOneUnitVec t := by
    apply (NormedSpace.fromTangentSpace t).injective; simp [dimOneUnitVec]
  rw [hu', hv', map_smul, map_smul, smul_apply, hsig11, smul_zero, smul_zero]

/-- Explicit `1`-dimensional connected totally geodesic counterexample on `N = S² × S²`
(`F(u, v) = (u, -v)`, `c = 1 / 2`) showing `thm_646_sharp` fails without `2 ≤ dim M`
(`main.tex:646–653`, where `main.tex:644` even assumes `dim M > 2`): `M = ℝ` embedded via
`ι(t) = (γ(2 t), γ(t))` along a great circle `γ`. -/
theorem thm_646_dim_one_counterexample :
    ∃ (E_M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
      (_ : FiniteDimensional ℝ E_M) (H_M : Type) (_ : TopologicalSpace H_M)
      (I : ModelWithCorners ℝ E_M H_M) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace H_M M) (_ : T2Space M) (_ : IsManifold I ∞ M)
      (_ : ConnectedSpace M) (_ : Nonempty M)
      (E_N : Type) (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N)
      (_ : FiniteDimensional ℝ E_N) (H_N : Type) (_ : TopologicalSpace H_N)
      (J : ModelWithCorners ℝ E_N H_N) (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace H_N N) (_ : T2Space N) (_ : IsManifold J ∞ N)
      (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
      (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
      (_ : ContMDiffCovariantDerivative covN ∞)
      (S : AlmostProductLikeStructure J N gN) (c : ℝ)
      (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)),
      Module.finrank ℝ E_M = 1 ∧
        IsLocallyProductLike S covN ∧ S.IsNontrivial ∧ S.IsPointwiseNontrivial ∧
        SatisfiesProductSpaceForm S covN c ∧ IsTotallyGeodesic gN ι hinj covN ∧
        (∀ (x : M) (u v w : TangentSpace I x), covDerivSigma gN ι hinj covN x u v w = 0) ∧
        c ≠ 0 ∧ ¬ IsFInvariant gN ι S ∧ ¬ IsFAntiInvariant gN ι S := by
  have hnotInv : ¬ IsFInvariant gS2Prod dimOneImm SProd := by
    intro hinv
    rw [isFInvariant_iff] at hinv
    obtain ⟨u', hu'⟩ := hinv 0 (dimOneUnitVec 0)
    have hu'' : u' = (NormedSpace.fromTangentSpace 0 u') • dimOneUnitVec 0 := by
      apply (NormedSpace.fromTangentSpace 0).injective; simp [dimOneUnitVec]
    rw [hu'', map_smul] at hu'
    have h_aux : ∀ (q : S2Prod) (hq : q = (dimOneGamma (2 * 0), dimOneGamma 0))
        (v : TangentSpace IN q) (c : ℝ),
        tangentSpaceProdEquiv q v =
          ((2 : ℝ) • curveVelocity IS2 dimOneGamma (2 * 0), curveVelocity IS2 dimOneGamma 0) →
        SProd.F q v = c • v → False := by
      rintro q rfl v c hv hF
      have h1 := congrArg (fun z : TangentSpace IN _ ↦ (tangentSpaceProdEquiv _ z).1) hF
      have h2 := congrArg (fun z : TangentSpace IN _ ↦ (tangentSpaceProdEquiv _ z).2) hF
      rw [SProd_F, tangentSpaceProdEquiv_prodF, map_smul, hv] at h1 h2
      rw [Prod.smul_fst] at h1
      rw [Prod.smul_snd] at h2
      dsimp only at h1 h2
      have hv0 : curveVelocity IS2 dimOneGamma 0 ≠ 0 := by
        intro hz
        have hn : ‖curveVelocity IS2 dimOneGamma 0‖ = 1 :=
          TauCeti.norm_curveVelocity_sphereGreatCircle dimOneE0 dimOneE1 dimOneHe 0
        rw [hz, norm_zero] at hn
        exact zero_ne_one hn
      have hv20 : curveVelocity IS2 dimOneGamma (2 * 0) ≠ 0 := by
        intro hz
        have hn : ‖curveVelocity IS2 dimOneGamma (2 * 0)‖ = 1 :=
          TauCeti.norm_curveVelocity_sphereGreatCircle dimOneE0 dimOneE1 dimOneHe (2 * 0)
        rw [hz, norm_zero] at hn
        exact zero_ne_one hn
      have hceq : c = -1 := by
        have hsum : (1 + c) • curveVelocity IS2 dimOneGamma 0 = 0 := by
          rw [add_smul, one_smul, ← h2, add_neg_cancel]
        exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp hsum).resolve_right hv0)
      rw [hceq, smul_smul] at h1
      have h4 : (4 : ℝ) • curveVelocity IS2 dimOneGamma (2 * 0) = 0 := by
        calc (4 : ℝ) • curveVelocity IS2 dimOneGamma (2 * 0)
          _ = (2 : ℝ) • curveVelocity IS2 dimOneGamma (2 * 0) -
                ((-1 * 2 : ℝ) • curveVelocity IS2 dimOneGamma (2 * 0)) := by
            module
          _ = 0 := sub_eq_zero.mpr h1
      exact hv20 ((smul_eq_zero.mp h4).resolve_left (by norm_num))
    exact h_aux (dimOneImm 0) rfl _ (NormedSpace.fromTangentSpace 0 u')
      (by rw [dimOneImm_mfderiv 0, ContinuousLinearEquiv.apply_symm_apply]; rfl) hu'
  have hnotAnti : ¬ IsFAntiInvariant gS2Prod dimOneImm SProd := by
    intro hanti
    rw [isFAntiInvariant_iff] at hanti
    have hnorm := (hanti 0 (dimOneUnitVec 0)).inner_mfderiv_eq_zero (dimOneUnitVec 0)
    have h_aux : ∀ (q : S2Prod) (hq : q = (dimOneGamma (2 * 0), dimOneGamma 0))
        (v : TangentSpace IN q),
        tangentSpaceProdEquiv q v =
          ((2 : ℝ) • curveVelocity IS2 dimOneGamma (2 * 0), curveVelocity IS2 dimOneGamma 0) →
        gS2Prod.inner q v (SProd.F q v) = 0 → False := by
      rintro q rfl v hv h0
      rw [gS2Prod_inner_eq, inner_tangentSpace_prod, SProd_F, tangentSpaceProdEquiv_prodF,
        hv] at h0
      dsimp only at h0
      rw [real_inner_smul_left, real_inner_smul_right, inner_neg_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, dimOneGamma,
        TauCeti.norm_curveVelocity_sphereGreatCircle,
        TauCeti.norm_curveVelocity_sphereGreatCircle] at h0
      norm_num at h0
    exact h_aux (dimOneImm 0) rfl _
      (by rw [dimOneImm_mfderiv 0, ContinuousLinearEquiv.apply_symm_apply]; rfl) hnorm
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, ℝ, inferInstance, 𝓘(ℝ), ℝ,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    E2 × E2, inferInstance, inferInstance, inferInstance,
    ModelProd E2 E2, inferInstance, IN, S2Prod, inferInstance, inferInstance, inferInstance,
    inferInstance, gS2Prod, covProd, inferInstance, SProd, (1 / 2 : ℝ), dimOneImm, dimOneImm_inj,
    Module.finrank_self ℝ, isLocallyProductLike_SProd, isNontrivial_SProd,
    isPointwiseNontrivial_SProd, satisfiesProductSpaceForm_SProd, dimOneImm_isTotallyGeodesic,
    covDerivSigma_eq_zero_of_isTotallyGeodesic gS2Prod dimOneImm dimOneImm_inj covProd
      dimOneImm_isTotallyGeodesic,
    by norm_num, hnotInv, hnotAnti⟩

private noncomputable def discU : TopologicalSpace.Opens S2 :=
  ⟨{p : S2 | (p : E3) 2 ≠ 0}, isOpen_ne.preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)⟩

private noncomputable def discP0 : S2 :=
  ⟨EuclideanSpace.single (2 : Fin 3) 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [EuclideanSpace.single]⟩

private theorem isOpen_discUpos :
    IsOpen {p : discU | 0 < ((p : S2) : E3) 2} :=
  isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val))

private theorem isOpen_discUneg :
    IsOpen {p : discU | ((p : S2) : E3) 2 < 0} :=
  isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)) continuous_const

private noncomputable def discImmFun (p : discU) : S2Prod :=
  if 0 < ((p : S2) : E3) 2 then (p.1, discP0) else (p.1, p.1)

private theorem contMDiff_discImmFun : ContMDiff IS2 IN ∞ discImmFun := by
  have hPos : ContMDiff IS2 IN ∞ (fun p : discU ↦ (p.1, discP0)) :=
    contMDiff_subtype_val.prodMk contMDiff_const
  have hNeg : ContMDiff IS2 IN ∞ (fun p : discU ↦ (p.1, p.1)) :=
    contMDiff_subtype_val.prodMk contMDiff_subtype_val
  intro p
  by_cases hp : 0 < ((p : S2) : E3) 2
  · refine (hPos p).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_discUpos.mem_nhds hp] with q hq
    simp [discImmFun, hq]
  · have hp_lt : ((p : S2) : E3) 2 < 0 := lt_of_le_of_ne (not_lt.mp hp) p.2
    refine (hNeg p).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_discUneg.mem_nhds hp_lt] with q hq
    simp [discImmFun, not_lt.mpr hq.le]

private noncomputable def discImm : C^∞⟮IS2, discU; IN, S2Prod⟯ :=
  ⟨discImmFun, contMDiff_discImmFun⟩

private theorem discImm_mfderiv_pos {p : discU} (hp : 0 < ((p : S2) : E3) 2)
    (v : TangentSpace IS2 p) :
    mfderiv IS2 IN discImm p v =
      (tangentSpaceProdEquiv (discImm p)).symm (tangentSpaceOpenEquiv (I := IS2) p v, 0) := by
  have hev : (discImm : discU → S2Prod) =ᶠ[𝓝 p] fun q : discU ↦ (q.1, discP0) := by
    filter_upwards [isOpen_discUpos.mem_nhds hp] with q hq
    simp [discImm, discImmFun, hq]
  have hval : MDifferentiableAt IS2 IS2 (Subtype.val : discU → S2) p :=
    (contMDiff_subtype_val (I := IS2) (U := discU) (n := ∞)).mdifferentiable (by simp) p
  have hmf := congrArg (fun L ↦ tangentSpaceProdEquiv (discImm p) (L v))
    (((hval.hasMFDerivAt.prodMk
      (hasMFDerivAt_const (I := IS2) (I' := IS2) (c := discP0) (x := p))).congr_of_eventuallyEq
        hev).mfderiv)
  have hιp : (p.1, discP0) = discImm p := by simp [discImm, discImmFun, hp]
  have hCast : ∀ (y : S2Prod) (hy : (p.1, discP0) = y) (w : TangentSpace IN (p.1, discP0)),
      tangentSpaceProdEquiv (I := IS2) (J := IS2) y (tangentSpaceCast IN (p.1, discP0) y w) =
        tangentSpaceProdEquiv (I := IS2) (J := IS2) (p.1, discP0) w := by
    rintro y rfl w
    rfl
  let w0 : TangentSpace IN (p.1, discP0) := ((mfderiv IS2 IS2 Subtype.val p).prod 0) v
  change tangentSpaceProdEquiv (discImm p) (mfderiv IS2 IN discImm p v) =
    tangentSpaceProdEquiv (discImm p) (tangentSpaceCast IN (p.1, discP0) (discImm p) w0) at hmf
  rw [hCast (discImm p) hιp] at hmf
  apply (tangentSpaceProdEquiv (discImm p)).injective
  let rhs : TangentSpace IN (p.1, discP0) := (tangentSpaceOpenEquiv (I := IS2) p v, 0)
  have hw0 : w0 = rhs := by
    dsimp only [w0, rhs]
    rw [ContinuousLinearMap.prod_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      zero_apply]; rfl
  rw [ContinuousLinearEquiv.apply_symm_apply, hmf, hw0]
  exact tangentSpaceProdEquiv_apply (I := IS2) (J := IS2) (p.1, discP0) rhs

private theorem discImm_mfderiv_neg {p : discU} (hp : ((p : S2) : E3) 2 < 0)
    (v : TangentSpace IS2 p) :
    mfderiv IS2 IN discImm p v =
      (tangentSpaceProdEquiv (discImm p)).symm
        (tangentSpaceOpenEquiv (I := IS2) p v, tangentSpaceOpenEquiv (I := IS2) p v) := by
  have hev : (discImm : discU → S2Prod) =ᶠ[𝓝 p] fun q : discU ↦ (q.1, q.1) := by
    filter_upwards [isOpen_discUneg.mem_nhds hp] with q hq
    simp [discImm, discImmFun, not_lt.mpr hq.le]
  have hval : MDifferentiableAt IS2 IS2 (Subtype.val : discU → S2) p :=
    (contMDiff_subtype_val (I := IS2) (U := discU) (n := ∞)).mdifferentiable (by simp) p
  have hmf := congrArg (fun L ↦ tangentSpaceProdEquiv (discImm p) (L v))
    (((hval.hasMFDerivAt.prodMk hval.hasMFDerivAt).congr_of_eventuallyEq hev).mfderiv)
  have hιp : (p.1, p.1) = discImm p := by simp [discImm, discImmFun, not_lt.mpr hp.le]
  have hCast : ∀ (y : S2Prod) (hy : (p.1, p.1) = y) (w : TangentSpace IN (p.1, p.1)),
      tangentSpaceProdEquiv (I := IS2) (J := IS2) y (tangentSpaceCast IN (p.1, p.1) y w) =
        tangentSpaceProdEquiv (I := IS2) (J := IS2) (p.1, p.1) w := by
    rintro y rfl w
    rfl
  let w0 : TangentSpace IN (p.1, p.1) :=
    ((mfderiv IS2 IS2 Subtype.val p).prod (mfderiv IS2 IS2 Subtype.val p)) v
  change tangentSpaceProdEquiv (discImm p) (mfderiv IS2 IN discImm p v) =
    tangentSpaceProdEquiv (discImm p) (tangentSpaceCast IN (p.1, p.1) (discImm p) w0) at hmf
  rw [hCast (discImm p) hιp] at hmf
  apply (tangentSpaceProdEquiv (discImm p)).injective
  let rhs : TangentSpace IN (p.1, p.1) :=
    (tangentSpaceOpenEquiv (I := IS2) p v, tangentSpaceOpenEquiv (I := IS2) p v)
  have hw0 : w0 = rhs := by
    dsimp only [w0, rhs]
    rw [ContinuousLinearMap.prod_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]; rfl
  rw [ContinuousLinearEquiv.apply_symm_apply, hmf, hw0]
  exact tangentSpaceProdEquiv_apply (I := IS2) (J := IS2) (p.1, p.1) rhs

private theorem discImm_inj (p : discU) :
    Function.Injective (mfderiv IS2 IN discImm p) := by
  intro u v huv
  have h1 := congrArg
    (fun z : TangentSpace IN (discImm p) ↦ (tangentSpaceProdEquiv (discImm p) z).1) huv
  by_cases hp : 0 < ((p : S2) : E3) 2
  · rw [discImm_mfderiv_pos hp u, discImm_mfderiv_pos hp v,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
    dsimp only at h1
    exact (tangentSpaceOpenEquiv (I := IS2) p).injective h1
  · have hp_lt : ((p : S2) : E3) 2 < 0 := lt_of_le_of_ne (not_lt.mp hp) p.2
    rw [discImm_mfderiv_neg hp_lt u, discImm_mfderiv_neg hp_lt v,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
    dsimp only at h1
    exact (tangentSpaceOpenEquiv (I := IS2) p).injective h1

private theorem discImm_normalProj_pullback_pos {p : discU} (hp : 0 < ((p : S2) : E3) 2)
    (u : TangentSpace IS2 p) {YAmb : Π y : S2, TangentSpace IS2 y}
    (hYAmb : ContMDiff IS2 IS2.tangent ∞ (T% YAmb))
    (hY_diff : MDifferentiableAt IS2 IS2.tangent
      (T% (fun y : discU ↦ (tangentSpaceOpenEquiv (I := IS2) y).symm (YAmb y.1))) p) :
    normalProj gS2Prod discImm discImm_inj p
      ((covProd.pullback IS2 discImm) (fun y ↦ mfderiv IS2 IN discImm y
        ((tangentSpaceOpenEquiv (I := IS2) y).symm (YAmb y.1))) p u) = 0 := by
  let Y : Π y : discU, TangentSpace IS2 y :=
    fun y ↦ (tangentSpaceOpenEquiv (I := IS2) y).symm (YAmb y.1)
  let pb := covProd.pullback IS2 discImm
  let dY : Π y : discU, ((discImm : discU → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _)) y :=
    fun y ↦ mfderiv IS2 IN discImm y (Y y)
  have hdY : MDifferentiableAt IS2 (IS2.prod 𝓘(ℝ, E2 × E2))
      (fun y ↦ TotalSpace.mk' (E2 × E2)
        (E := (discImm : discU → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _)) y (dY y)) p :=
    mdifferentiableAt_mfderiv_comp discImm hY_diff
  have hYAmb_d : MDifferentiableAt IS2 IS2.tangent (T% YAmb) p.1 :=
    (hYAmb p.1).mdifferentiableAt (by simp)
  let W : Π q : S2Prod, TangentSpace IN q := prodVectorField YAmb 0
  have hW : ContMDiff IN IN.tangent ∞ (T% W) :=
    contMDiff_prodVectorField hYAmb (contMDiff_zeroSection ℝ (TangentSpace IS2))
  have hWpb : MDifferentiableAt IS2 (IS2.prod 𝓘(ℝ, E2 × E2))
      (fun y ↦ TotalSpace.mk' (E2 × E2)
        (E := (discImm : discU → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _))
        y (W (discImm y))) p :=
    ((Bundle.Pullback.contMDiff_iff discImm discImm.contMDiff).2
      ⟨contMDiff_id, hW.comp discImm.contMDiff⟩ p).mdifferentiableAt (by simp)
  have hev : dY =ᶠ[𝓝 p] fun y ↦ W (discImm y) := by
    filter_upwards [isOpen_discUpos.mem_nhds hp] with y hy
    have hιy : (discImm y).1 = y.1 := by simp [discImm, discImmFun, hy]
    change mfderiv IS2 IN discImm y (Y y) = W (discImm y)
    rw [discImm_mfderiv_pos hy (Y y)]
    apply (tangentSpaceProdEquiv (discImm y)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField, hιy]
    dsimp only [Y]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hcongr := congrArg (fun L : TangentSpace IS2 p →L[ℝ]
      ((discImm : discU → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _)) p ↦
      (L u : TangentSpace IN (discImm p)))
    (pb.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hdY hWpb Filter.univ_mem hev)
  have hcomp := CovariantDerivative.pullback_comp_apply covProd discImm
    (discImm.contMDiff.mdifferentiable (by simp) p)
    ((hW (discImm p)).mdifferentiableAt (by simp)) u
  have hιp : discImm p = (p.1, discP0) := by simp [discImm, discImmFun, hp]
  have h0d : MDifferentiableAt IS2 IS2.tangent
      (T% (0 : Π z : S2, TangentSpace IS2 z)) discP0 :=
    (contMDiff_zeroSection ℝ (TangentSpace IS2)).mdifferentiableAt one_ne_zero
  have hzero :
      leviCivitaConnection IS2 S2 (0 : Π z : S2, TangentSpace IS2 z) discP0 = 0 :=
    (leviCivitaConnection IS2 S2).isCovariantDerivativeOnUniv.zero (Set.mem_univ discP0)
  have h_eq : ∀ q : S2Prod, q = (p.1, discP0) →
      ∀ (d : TangentSpace IN q), tangentSpaceProdEquiv q d =
        (tangentSpaceOpenEquiv (I := IS2) p u, 0) →
      tangentSpaceProdEquiv q (covProd W q d) =
        (leviCivitaConnection IS2 S2 YAmb p.1 (tangentSpaceOpenEquiv (I := IS2) p u), 0) := by
    rintro q rfl d hd
    have hprod := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (I := IS2) (J := IS2) (M := S2) (N := S2) hYAmb_d h0d d
    change tangentSpaceProdEquiv (p.1, discP0)
        (leviCivitaConnection IN S2Prod (prodVectorField YAmb 0) (p.1, discP0) d) = _
    rw [hprod, hd, hzero, zero_apply]
  have hd_eq : tangentSpaceProdEquiv (discImm p) (mfderiv IS2 IN discImm p u) =
      (tangentSpaceOpenEquiv (I := IS2) p u, 0) := by
    rw [discImm_mfderiv_pos hp u, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have h_rhs := discImm_mfderiv_pos hp ((tangentSpaceOpenEquiv (I := IS2) p).symm
    (leviCivitaConnection IS2 S2 YAmb p.1 (tangentSpaceOpenEquiv (I := IS2) p u)))
  have hWval : covProd W (discImm p) (mfderiv IS2 IN discImm p u) =
      mfderiv IS2 IN discImm p ((tangentSpaceOpenEquiv (I := IS2) p).symm
        (leviCivitaConnection IS2 S2 YAmb p.1 (tangentSpaceOpenEquiv (I := IS2) p u))) := by
    apply (tangentSpaceProdEquiv (discImm p)).injective
    rw [h_eq (discImm p) hιp (mfderiv IS2 IN discImm p u) hd_eq, h_rhs,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]; rfl
  rw [hcongr, hcomp, hWval, normalProj_mfderiv]

private theorem discImm_normalProj_pullback_neg {p : discU} (hp_lt : ((p : S2) : E3) 2 < 0)
    (u : TangentSpace IS2 p) {YAmb : Π y : S2, TangentSpace IS2 y}
    (hYAmb : ContMDiff IS2 IS2.tangent ∞ (T% YAmb))
    (hY_diff : MDifferentiableAt IS2 IS2.tangent
      (T% (fun y : discU ↦ (tangentSpaceOpenEquiv (I := IS2) y).symm (YAmb y.1))) p) :
    normalProj gS2Prod discImm discImm_inj p
      ((covProd.pullback IS2 discImm) (fun y ↦ mfderiv IS2 IN discImm y
        ((tangentSpaceOpenEquiv (I := IS2) y).symm (YAmb y.1))) p u) = 0 := by
  let Y : Π y : discU, TangentSpace IS2 y :=
    fun y ↦ (tangentSpaceOpenEquiv (I := IS2) y).symm (YAmb y.1)
  let pb := covProd.pullback IS2 discImm
  let dY : Π y : discU, ((discImm : discU → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _)) y :=
    fun y ↦ mfderiv IS2 IN discImm y (Y y)
  have hdY : MDifferentiableAt IS2 (IS2.prod 𝓘(ℝ, E2 × E2))
      (fun y ↦ TotalSpace.mk' (E2 × E2)
        (E := (discImm : discU → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _)) y (dY y)) p :=
    mdifferentiableAt_mfderiv_comp discImm hY_diff
  have hYAmb_d : MDifferentiableAt IS2 IS2.tangent (T% YAmb) p.1 :=
    (hYAmb p.1).mdifferentiableAt (by simp)
  let W : Π q : S2Prod, TangentSpace IN q := prodVectorField YAmb YAmb
  have hW : ContMDiff IN IN.tangent ∞ (T% W) := contMDiff_prodVectorField hYAmb hYAmb
  have hWpb : MDifferentiableAt IS2 (IS2.prod 𝓘(ℝ, E2 × E2))
      (fun y ↦ TotalSpace.mk' (E2 × E2)
        (E := (discImm : discU → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _))
        y (W (discImm y))) p :=
    ((Bundle.Pullback.contMDiff_iff discImm discImm.contMDiff).2
      ⟨contMDiff_id, hW.comp discImm.contMDiff⟩ p).mdifferentiableAt (by simp)
  have hev : dY =ᶠ[𝓝 p] fun y ↦ W (discImm y) := by
    filter_upwards [isOpen_discUneg.mem_nhds hp_lt] with y hy
    have hιy : discImm y = (y.1, y.1) := by simp [discImm, discImmFun, not_lt.mpr hy.le]
    change mfderiv IS2 IN discImm y (Y y) = W (discImm y)
    rw [discImm_mfderiv_neg hy (Y y)]
    apply (tangentSpaceProdEquiv (discImm y)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField,
      congrArg Prod.fst hιy, congrArg Prod.snd hιy]
    dsimp only [Y]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hcongr := congrArg (fun L : TangentSpace IS2 p →L[ℝ]
      ((discImm : discU → S2Prod) *ᵖ (TangentSpace IN : S2Prod → Type _)) p ↦
      (L u : TangentSpace IN (discImm p)))
    (pb.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hdY hWpb Filter.univ_mem hev)
  have hcomp := CovariantDerivative.pullback_comp_apply covProd discImm
    (discImm.contMDiff.mdifferentiable (by simp) p)
    ((hW (discImm p)).mdifferentiableAt (by simp)) u
  have hιp : discImm p = (p.1, p.1) := by simp [discImm, discImmFun, not_lt.mpr hp_lt.le]
  have h_eq : ∀ q : S2Prod, q = (p.1, p.1) →
      ∀ (d : TangentSpace IN q), tangentSpaceProdEquiv q d =
        (tangentSpaceOpenEquiv (I := IS2) p u, tangentSpaceOpenEquiv (I := IS2) p u) →
      tangentSpaceProdEquiv q (covProd W q d) =
        (leviCivitaConnection IS2 S2 YAmb p.1 (tangentSpaceOpenEquiv (I := IS2) p u),
         leviCivitaConnection IS2 S2 YAmb p.1 (tangentSpaceOpenEquiv (I := IS2) p u)) := by
    rintro q rfl d hd
    have hprod := tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (I := IS2) (J := IS2) (M := S2) (N := S2) hYAmb_d hYAmb_d d
    change tangentSpaceProdEquiv (p.1, p.1)
        (leviCivitaConnection IN S2Prod (prodVectorField YAmb YAmb) (p.1, p.1) d) = _
    rw [hprod, hd]
  have hd_eq : tangentSpaceProdEquiv (discImm p) (mfderiv IS2 IN discImm p u) =
      (tangentSpaceOpenEquiv (I := IS2) p u, tangentSpaceOpenEquiv (I := IS2) p u) := by
    rw [discImm_mfderiv_neg hp_lt u, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have h_rhs := discImm_mfderiv_neg hp_lt ((tangentSpaceOpenEquiv (I := IS2) p).symm
    (leviCivitaConnection IS2 S2 YAmb p.1 (tangentSpaceOpenEquiv (I := IS2) p u)))
  have hWval : covProd W (discImm p) (mfderiv IS2 IN discImm p u) =
      mfderiv IS2 IN discImm p ((tangentSpaceOpenEquiv (I := IS2) p).symm
        (leviCivitaConnection IS2 S2 YAmb p.1 (tangentSpaceOpenEquiv (I := IS2) p u))) := by
    apply (tangentSpaceProdEquiv (discImm p)).injective
    rw [h_eq (discImm p) hιp (mfderiv IS2 IN discImm p u) hd_eq, h_rhs,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]; rfl
  rw [hcongr, hcomp, hWval, normalProj_mfderiv]

private theorem discImm_isTotallyGeodesic :
    IsTotallyGeodesic gS2Prod discImm discImm_inj covProd := by
  rw [isTotallyGeodesic_iff]
  intro p
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [zero_apply]
  obtain ⟨YAmb, hYAmb, hYAmb_p⟩ := exists_contMDiff_section_eq IS2 E2 ∞
    (tangentSpaceOpenEquiv (I := IS2) p v)
  let Y : Π y : discU, TangentSpace IS2 y :=
    fun y ↦ (tangentSpaceOpenEquiv (I := IS2) y).symm (YAmb y.1)
  have hYp : Y p = v := by
    dsimp only [Y]; rw [hYAmb_p, ContinuousLinearEquiv.symm_apply_apply]
  have hY_diff : MDifferentiableAt IS2 IS2.tangent (T% Y) p := by
    let eU := trivializationAt E2 (TangentSpace IS2 : discU → Type _) p
    let eS := trivializationAt E2 (TangentSpace IS2 : S2 → Type _) (p : S2)
    have hcoord : MDifferentiableAt IS2 𝓘(ℝ, E2)
        (fun y : discU ↦ (eS ⟨(y : S2), YAmb y.1⟩).2) p :=
      ((mdifferentiableAt_totalSpace IS2 _).mp
        (((hYAmb p.1).mdifferentiableAt (by simp)).comp p
          ((contMDiff_subtype_val (I := IS2) (U := discU) (n := ∞)).mdifferentiable
            (by simp) p))).2
    rw [mdifferentiableAt_section (IB := IS2) (F := E2) (s := Y)]
    refine hcoord.congr_of_eventuallyEq ?_
    filter_upwards [eU.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E2 (TangentSpace IS2 : discU → Type _) p),
      continuousAt_subtype_val.eventually (eS.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E2 (TangentSpace IS2 : S2 → Type _) (p : S2))),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := IS2) p]
      with y hyU hyS hsymm
    let z : E2 := (eS ⟨(y : S2), YAmb y.1⟩).2
    have hzy : (tangentSpaceOpenEquiv (I := IS2) y).symm (YAmb y.1) = eU.symmL ℝ y z := by
      apply (tangentSpaceOpenEquiv (I := IS2) y).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hsymm z]
      dsimp only [z]
      rw [← eS.continuousLinearMapAt_apply_of_mem ℝ hyS (YAmb y.1),
        eS.symmL_continuousLinearMapAt hyS (YAmb y.1)]
    change (eU ⟨y, Y y⟩).2 = z
    rw [show Y y = eU.symmL ℝ y z from hzy, ← eU.continuousLinearMapAt_apply_of_mem ℝ hyU,
      eU.continuousLinearMapAt_symmL hyU]
  have hσ := secondFundForm_apply_eq gS2Prod discImm discImm_inj covProd hY_diff u
  rw [hYp] at hσ
  rw [hσ]
  by_cases hp : 0 < ((p : S2) : E3) 2
  · exact discImm_normalProj_pullback_pos hp u hYAmb hY_diff
  · have hp_lt : ((p : S2) : E3) 2 < 0 := lt_of_le_of_ne (not_lt.mp hp) p.2
    exact discImm_normalProj_pullback_neg hp_lt u hYAmb hY_diff

/-- Explicit `2`-dimensional disconnected totally geodesic counterexample on `N = S² × S²`
(`F(u, v) = (u, -v)`, `c = 1 / 2`) showing `thm_646_sharp` fails without `[ConnectedSpace M]`
(`main.tex:646–653`): `M = {p ∈ S² | p₂ ≠ 0}` embedded via `(p, p₀)` on `{p₂ > 0}` and `(p, p)` on
`{p₂ < 0}`. -/
theorem thm_646_disconnected_counterexample :
    ∃ (E_M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
      (_ : FiniteDimensional ℝ E_M) (H_M : Type) (_ : TopologicalSpace H_M)
      (I : ModelWithCorners ℝ E_M H_M) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace H_M M) (_ : T2Space M) (_ : IsManifold I ∞ M) (_ : Nonempty M)
      (E_N : Type) (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N)
      (_ : FiniteDimensional ℝ E_N) (H_N : Type) (_ : TopologicalSpace H_N)
      (J : ModelWithCorners ℝ E_N H_N) (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace H_N N) (_ : T2Space N) (_ : IsManifold J ∞ N)
      (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
      (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
      (_ : ContMDiffCovariantDerivative covN ∞)
      (S : AlmostProductLikeStructure J N gN) (c : ℝ)
      (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)),
      2 ≤ Module.finrank ℝ E_M ∧ Module.finrank ℝ E_M = 2 ∧
        IsLocallyProductLike S covN ∧ S.IsNontrivial ∧ S.IsPointwiseNontrivial ∧
        SatisfiesProductSpaceForm S covN c ∧ IsTotallyGeodesic gN ι hinj covN ∧
        (∀ (x : M) (u v w : TangentSpace I x), covDerivSigma gN ι hinj covN x u v w = 0) ∧
        c ≠ 0 ∧ ¬ IsFInvariant gN ι S ∧ ¬ IsFAntiInvariant gN ι S := by
  let xPos : discU := ⟨discP0, by change (discP0 : E3) 2 ≠ 0; simp [discP0, EuclideanSpace.single]⟩
  let xNeg : discU := ⟨-discP0, by
    change (-discP0 : E3) 2 ≠ 0; rw [PiLp.neg_apply]; simp [discP0, EuclideanSpace.single]⟩
  have : Nonempty discU := ⟨xPos⟩
  have hnotInv : ¬ IsFInvariant gS2Prod discImm SProd := by
    intro hinv
    rw [isFInvariant_iff] at hinv
    let v : TangentSpace IS2 xNeg :=
      (tangentSpaceCastModel IS2 xNeg).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hv : v ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun z : E2 ↦ z 0) (congrArg (tangentSpaceCastModel IS2 xNeg) h0)
      simp [v, EuclideanSpace.single] at h
    have hxNeg_lt : ((xNeg : S2) : E3) 2 < 0 := by
      change (-discP0 : E3) 2 < 0; rw [PiLp.neg_apply]; simp [discP0, EuclideanSpace.single]
    obtain ⟨u', hu'⟩ := hinv xNeg v
    have h1 := congrArg
      (fun z : TangentSpace IN (discImm xNeg) ↦ (tangentSpaceProdEquiv (discImm xNeg) z).1) hu'
    have h2 := congrArg
      (fun z : TangentSpace IN (discImm xNeg) ↦ (tangentSpaceProdEquiv (discImm xNeg) z).2) hu'
    rw [discImm_mfderiv_neg hxNeg_lt v, discImm_mfderiv_neg hxNeg_lt u'] at h1 h2
    simp only [SProd_F, tangentSpaceProdEquiv_prodF,
      ContinuousLinearEquiv.apply_symm_apply] at h1 h2
    have heq : tangentSpaceOpenEquiv (I := IS2) xNeg v =
        -(tangentSpaceOpenEquiv (I := IS2) xNeg v) := h1.trans h2.symm
    have h2v_im : (2 : ℝ) • tangentSpaceOpenEquiv (I := IS2) xNeg v = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact heq
    exact hv ((tangentSpaceOpenEquiv (I := IS2) xNeg).injective
      (by rw [map_zero]; exact (smul_eq_zero.mp h2v_im).resolve_left two_ne_zero))
  have hnotAnti : ¬ IsFAntiInvariant gS2Prod discImm SProd := by
    intro hanti
    rw [isFAntiInvariant_iff] at hanti
    let v : TangentSpace IS2 xPos :=
      (tangentSpaceCastModel IS2 xPos).symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hv : v ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun z : E2 ↦ z 0) (congrArg (tangentSpaceCastModel IS2 xPos) h0)
      simp [v, EuclideanSpace.single] at h
    have hxPos_gt : 0 < ((xPos : S2) : E3) 2 := by
      change 0 < (discP0 : E3) 2; simp [discP0, EuclideanSpace.single]
    have hnorm := (hanti xPos v).inner_mfderiv_eq_zero v
    rw [discImm_mfderiv_pos hxPos_gt v] at hnorm
    simp only [gS2Prod_inner_eq, inner_tangentSpace_prod, SProd_F, tangentSpaceProdEquiv_prodF,
      ContinuousLinearEquiv.apply_symm_apply, neg_zero, inner_zero_right, add_zero] at hnorm
    have hv0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hnorm
    exact hv ((tangentSpaceOpenEquiv (I := IS2) xPos).injective (by rw [map_zero]; exact hv0))
  exact ⟨E2, inferInstance, inferInstance, inferInstance, E2, inferInstance, IS2, discU,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    E2 × E2, inferInstance, inferInstance, inferInstance, ModelProd E2 E2, inferInstance, IN,
    S2Prod, inferInstance, inferInstance, inferInstance, inferInstance, gS2Prod, covProd,
    inferInstance, SProd, (1 / 2 : ℝ), discImm, discImm_inj,
    by norm_num [finrank_euclideanSpace_fin],
    finrank_euclideanSpace_fin, isLocallyProductLike_SProd, isNontrivial_SProd,
    isPointwiseNontrivial_SProd, satisfiesProductSpaceForm_SProd, discImm_isTotallyGeodesic,
    covDerivSigma_eq_zero_of_isTotallyGeodesic gS2Prod discImm discImm_inj covProd
      discImm_isTotallyGeodesic,
    by norm_num, hnotInv, hnotAnti⟩

/-- Literal disproof of `main.tex:646–653` when `2 ≤ Module.finrank ℝ E_M` or
`[ConnectedSpace M]` is omitted: both the unguarded literal statement and each single-hypothesis
omission (`[ConnectedSpace M]` without `2 ≤ dim M`, or `2 ≤ dim M` without `[ConnectedSpace M]`)
are false even under `S.IsPointwiseNontrivial` and `IsTotallyGeodesic`. -/
theorem thm_646_missing_hypotheses_disproof :
    (¬ ∀ (E_M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
        (_ : FiniteDimensional ℝ E_M) (H_M : Type) (_ : TopologicalSpace H_M)
        (I : ModelWithCorners ℝ E_M H_M) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace H_M M) (_ : T2Space M) (_ : IsManifold I ∞ M) (_ : Nonempty M)
        (E_N : Type) (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N)
        (_ : FiniteDimensional ℝ E_N) (H_N : Type) (_ : TopologicalSpace H_N)
        (J : ModelWithCorners ℝ E_N H_N) (N : Type) (_ : TopologicalSpace N)
        (_ : ChartedSpace H_N N) (_ : T2Space N) (_ : IsManifold J ∞ N)
        (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
        (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
        (_ : ContMDiffCovariantDerivative covN ∞)
        (S : AlmostProductLikeStructure J N gN) (c : ℝ)
        (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)),
        IsLocallyProductLike S covN → S.IsNontrivial → S.IsPointwiseNontrivial →
          SatisfiesProductSpaceForm S covN c →
          (∀ (x : M) (u v w : TangentSpace I x), covDerivSigma gN ι hinj covN x u v w = 0) →
          c = 0 ∨ IsFInvariant gN ι S ∨ IsFAntiInvariant gN ι S) ∧
    (¬ ∀ (E_M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
        (_ : FiniteDimensional ℝ E_M) (H_M : Type) (_ : TopologicalSpace H_M)
        (I : ModelWithCorners ℝ E_M H_M) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace H_M M) (_ : T2Space M) (_ : IsManifold I ∞ M)
        (_ : ConnectedSpace M) (_ : Nonempty M)
        (E_N : Type) (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N)
        (_ : FiniteDimensional ℝ E_N) (H_N : Type) (_ : TopologicalSpace H_N)
        (J : ModelWithCorners ℝ E_N H_N) (N : Type) (_ : TopologicalSpace N)
        (_ : ChartedSpace H_N N) (_ : T2Space N) (_ : IsManifold J ∞ N)
        (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
        (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
        (_ : ContMDiffCovariantDerivative covN ∞)
        (S : AlmostProductLikeStructure J N gN) (c : ℝ)
        (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)),
        IsLocallyProductLike S covN → S.IsNontrivial → S.IsPointwiseNontrivial →
          SatisfiesProductSpaceForm S covN c → IsTotallyGeodesic gN ι hinj covN →
          (∀ (x : M) (u v w : TangentSpace I x), covDerivSigma gN ι hinj covN x u v w = 0) →
          c = 0 ∨ IsFInvariant gN ι S ∨ IsFAntiInvariant gN ι S) ∧
    (¬ ∀ (E_M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
        (_ : FiniteDimensional ℝ E_M) (H_M : Type) (_ : TopologicalSpace H_M)
        (I : ModelWithCorners ℝ E_M H_M) (M : Type) (_ : TopologicalSpace M)
        (_ : ChartedSpace H_M M) (_ : T2Space M) (_ : IsManifold I ∞ M) (_ : Nonempty M)
        (E_N : Type) (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N)
        (_ : FiniteDimensional ℝ E_N) (H_N : Type) (_ : TopologicalSpace H_N)
        (J : ModelWithCorners ℝ E_N H_N) (N : Type) (_ : TopologicalSpace N)
        (_ : ChartedSpace H_N N) (_ : T2Space N) (_ : IsManifold J ∞ N)
        (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
        (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
        (_ : ContMDiffCovariantDerivative covN ∞)
        (S : AlmostProductLikeStructure J N gN) (c : ℝ)
        (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)),
        2 ≤ Module.finrank ℝ E_M →
          IsLocallyProductLike S covN → S.IsNontrivial → S.IsPointwiseNontrivial →
          SatisfiesProductSpaceForm S covN c → IsTotallyGeodesic gN ι hinj covN →
          (∀ (x : M) (u v w : TangentSpace I x), covDerivSigma gN ι hinj covN x u v w = 0) →
          c = 0 ∨ IsFInvariant gN ι S ∨ IsFAntiInvariant gN ι S) := by
  obtain ⟨EM1, _, _, _, HM1, _, I1, M1, _, _, _, _, hconn1, hne1,
    EN1, _, _, _, HN1, _, J1, N1, _, _, _, _, g1, cov1, _, S1, c1, ι1, hinj1,
    _, hloc1, hnt1, hpw1, ho1, htg1, hpar1, hc1, hinv1, hanti1⟩ :=
    thm_646_dim_one_counterexample
  obtain ⟨EM2, _, _, _, HM2, _, I2, M2, _, _, _, _, hne2,
    EN2, _, _, _, HN2, _, J2, N2, _, _, _, _, g2, cov2, _, S2, c2, ι2, hinj2,
    hdim2, _, hloc2, hnt2, hpw2, ho2, htg2, hpar2, hc2, hinv2, hanti2⟩ :=
    thm_646_disconnected_counterexample
  refine ⟨fun H ↦ ?_, fun H ↦ ?_, fun H ↦ ?_⟩
  · exact (H EM1 _ _ _ HM1 _ I1 M1 _ _ _ _ hne1 EN1 _ _ _ HN1 _ J1 N1 _ _ _ _ g1 cov1 _ S1 c1 ι1
      hinj1 hloc1 hnt1 hpw1 ho1 hpar1).elim hc1 (Or.elim · hinv1 hanti1)
  · exact (H EM1 _ _ _ HM1 _ I1 M1 _ _ _ _ hconn1 hne1 EN1 _ _ _ HN1 _ J1 N1 _ _ _ _ g1 cov1 _
      S1 c1 ι1 hinj1 hloc1 hnt1 hpw1 ho1 htg1 hpar1).elim hc1 (Or.elim · hinv1 hanti1)
  · exact (H EM2 _ _ _ HM2 _ I2 M2 _ _ _ _ hne2 EN2 _ _ _ HN2 _ J2 N2 _ _ _ _ g2 cov2 _ S2 c2 ι2
      hinj2 hdim2 hloc2 hnt2 hpw2 ho2 htg2 hpar2).elim hc2 (Or.elim · hinv2 hanti2)

end S2ProdCounterexamples

end Papers.arxiv_2212_02862

end
