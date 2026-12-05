module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "V-shaped action
   functional with delay", arXiv:2206.06735v1, https://arxiv.org/abs/2206.06735, DOI:
   https://doi.org/10.1134/s1560354723510020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06735.DelayBound

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

/-!
# Constrained Rabinowitz Multiplier and Vertical Translation Covariance

Section 1 (lines 186–200) and Section 4 (lines 453–505) of Urs Frauenfelder's *V-shaped action
functional with delay* (`arXiv:2206.06735v1`), proved under standard Lean axioms:

1. **Slice regularity, constrained Rabinowitz multiplier, and action dissipation**:
   `contDiff_sliceEnergy`, `contDiff_actionThree_cylSlice`,
   `lagrangeMultiplier_eq_neg_actionThree`, `isRabinowitzTwoGradientFlow_iff_exists_multiplier`,
   `hasDerivAt_actionThree_cylSlice_of_isRabinowitzTwoGradientFlow`
   ($\partial_s \mathcal{A}_3(v_s) = -g_J(\partial_s v_s, \partial_s v_s) \le 0$), and
   `antitone_actionThree_of_isRabinowitzTwoGradientFlow`.
2. **Vertical translation covariance of perturbed Cauchy–Riemann equations and slice energy**:
   `isPerturbedCauchyRiemann_translateCylinder_iff`,
   `isRabinowitzTwoGradientFlow_cylProj_of_isPerturbedCauchyRiemann`,
   `isRabinowitzTwoGradientFlow_cylProj_of_isVShapedDelayGradientFlow`,
   `isRabinowitzTwoGradientFlow_cylProj_of_isRabinowitzOneGradientFlow`,
   `sliceEnergy_cylProj_add_deriv_cylTau_sq`, and
   `sliceEnergy_translateCylinder_of_forall_isNormalizedLoop`.

## Main declarations

- `Papers.arxiv_2206_06735.contDiff_sliceEnergy`,
  `Papers.arxiv_2206_06735.contDiff_actionThree_cylSlice`,
  `Papers.arxiv_2206_06735.lagrangeMultiplier_eq_neg_actionThree`,
  `Papers.arxiv_2206_06735.isRabinowitzTwoGradientFlow_iff_exists_multiplier`,
  `Papers.arxiv_2206_06735.hasDerivAt_actionThree_cylSlice_of_isRabinowitzTwoGradientFlow`,
  `Papers.arxiv_2206_06735.antitone_actionThree_of_isRabinowitzTwoGradientFlow`.
- `Papers.arxiv_2206_06735.isPerturbedCauchyRiemann_translateCylinder_iff`,
  `Papers.arxiv_2206_06735.isRabinowitzTwoGradientFlow_cylProj_of_isPerturbedCauchyRiemann`,
  `Papers.arxiv_2206_06735.isRabinowitzTwoGradientFlow_cylProj_of_isVShapedDelayGradientFlow`,
  `Papers.arxiv_2206_06735.isRabinowitzTwoGradientFlow_cylProj_of_isRabinowitzOneGradientFlow`,
  `Papers.arxiv_2206_06735.sliceEnergy_cylProj_add_deriv_cylTau_sq`,
  `Papers.arxiv_2206_06735.sliceEnergy_translateCylinder_of_forall_isNormalizedLoop`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`, Sections 1 & 4):
  - Lines 186–196 (`\eqref{gradrab2}`, `\eqref{percr}`):
    `lagrangeMultiplier_eq_neg_actionThree`,
    `isRabinowitzTwoGradientFlow_iff_exists_multiplier`,
    `isRabinowitzTwoGradientFlow_cylProj_of_isRabinowitzOneGradientFlow`.
  - Lines 455–480: `isPerturbedCauchyRiemann_translateCylinder_iff`,
    `isRabinowitzTwoGradientFlow_cylProj_of_isVShapedDelayGradientFlow`,
    `sliceEnergy_cylProj_add_deriv_cylTau_sq`,
    `sliceEnergy_translateCylinder_of_forall_isNormalizedLoop`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Papers.arxiv_2206_06735

section RegularityAndActionThree

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private lemma sliceEnergy_eq_integral (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (u : SymplectizationCylinder I M) (s : ℝ) :
    sliceEnergy α J u s =
      ∫ t in (0 : ℝ)..1,
        (SmoothForm.symplectizationForm α).eval₂ (u (s, (t : AddCircle (1 : ℝ))))
          (cylPartialS u s (t : AddCircle (1 : ℝ)))
          (J.freezeSmooth (t : AddCircle (1 : ℝ)) (u (s, (t : AddCircle (1 : ℝ))))
            (cylPartialS u s (t : AddCircle (1 : ℝ)))) := by
  rw [sliceEnergy_def, l2Metric_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let t' : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))
  let F : ℝ × M → (ℝ × E) → ℝ := fun p ξ ↦
    (SmoothForm.symplectizationForm α).eval₂ p ξ (J.freezeSmooth t' p ξ)
  exact congrArg₂ F (cylSlice_apply u s t') (cylPartialSField_apply u s t')

omit [IsManifold I ∞ M] in
private lemma continuous_deriv_fst_cyl (v : SymplectizationCylinder I M) (s : ℝ) :
    Continuous fun t : ℝ ↦ deriv (fun u ↦ (v (u, (t : AddCircle (1 : ℝ)))).1) s := by
  have hr_s : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (v (p.1, (p.2 : AddCircle (1 : ℝ)))).1) := by
    have hr_top : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (v (p.1, (p.2 : AddCircle (1 : ℝ)))).1) := by
      rw [← contMDiff_iff_contDiff]
      have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
          (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact contMDiff_fst.prodMk ((AddCircle.contMDiff_coe (1 : ℝ) ∞).comp contMDiff_snd)
      exact (v.contMDiff.comp hmap).fst
    exact hr_top.of_le (by norm_num)
  have hfd := hr_s.continuous_fderiv one_ne_zero
  have hcomp1 : Continuous fun t : ℝ ↦
      fderiv ℝ (fun p : ℝ × ℝ ↦ (v (p.1, (p.2 : AddCircle (1 : ℝ)))).1) (s, t) :=
    hfd.comp (continuous_const.prodMk continuous_id)
  have hclm : Continuous fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦
      L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ) |>.continuous
  have hfd1 : Continuous fun t : ℝ ↦
      fderiv ℝ (fun x ↦ (v (x, (t : AddCircle (1 : ℝ)))).1) s := by
    refine (hclm.comp hcomp1).congr fun t ↦ ?_
    have h1 := hr_s.differentiable one_ne_zero (s, t)
    have h2 : HasFDerivAt (fun x : ℝ ↦ (x, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
    exact ((h1.hasFDerivAt.comp s h2).fderiv).symm
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hfd1 |>.congr fun t ↦ by
    simp

private lemma contDiff_sliceEnergy_integrand (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (SmoothForm.symplectizationForm α).eval₂ (v (p.1, (p.2 : AddCircle (1 : ℝ))))
        (cylPartialS v p.1 (p.2 : AddCircle (1 : ℝ)))
        (J.freezeSmooth (p.2 : AddCircle (1 : ℝ)) (v (p.1, (p.2 : AddCircle (1 : ℝ))))
          (cylPartialS v p.1 (p.2 : AddCircle (1 : ℝ))))) := by
  have hds := contMDiff_cylPartialS v
  have hJ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ))
      ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E))) ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦ TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E)) (v q)
        (J.tangentEndomorphism (q.2, v q))) :=
    ((J.contMDiff_tangentEndomorphism.of_le le_rfl).comp
      (contMDiff_snd.prodMk v.contMDiff)).congr fun _ ↦ rfl
  have hJds : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I).tangent ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦
        TotalSpace.mk' (ℝ × E) (v q) (J.freezeSmooth q.2 (v q) (cylPartialS v q.1 q.2))) := by
    refine (hJ.clm_bundle_apply hds).congr fun q ↦ ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    have he := DFunLike.congr_fun
      (ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism J q.2) (v q)
    exact (DFunLike.congr_fun he (cylPartialS v q.1 q.2)).trans
      (J.freeze_apply q.2 (v q) (cylPartialS v q.1 q.2))
  have hsm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : ℝ × AddCircle (1 : ℝ) ↦
      (SmoothForm.symplectizationForm α).eval₂ (v q) (cylPartialS v q.1 q.2)
        (J.freezeSmooth q.2 (v q) (cylPartialS v q.1 q.2))) :=
    (SmoothForm.symplectizationForm α).contMDiff_apply hds hJds
  have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((AddCircle.contMDiff_coe (1 : ℝ) ∞).comp contMDiff_snd)
  rw [← contMDiff_iff_contDiff]
  exact hsm.comp hmap

/-- The slice energy density $s \mapsto g_J(\partial_s v_s, \partial_s v_s)$ of a smooth cylinder
is smooth on $\mathbb{R}$. -/
theorem contDiff_sliceEnergy (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationCylinder I M) : ContDiff ℝ ∞ (sliceEnergy α J v) := by
  have hEq : sliceEnergy α J v = fun s ↦ ∫ t in (0 : ℝ)..1,
      (SmoothForm.symplectizationForm α).eval₂ (v (s, (t : AddCircle (1 : ℝ))))
        (cylPartialS v s (t : AddCircle (1 : ℝ)))
        (J.freezeSmooth (t : AddCircle (1 : ℝ)) (v (s, (t : AddCircle (1 : ℝ))))
          (cylPartialS v s (t : AddCircle (1 : ℝ)))) :=
    funext (sliceEnergy_eq_integral α J v)
  rw [hEq]
  exact (contDiff_sliceEnergy_integrand α J v).parametric_intervalIntegral

private lemma contDiff_areaIntegrand (α : SmoothForm I M ℝ 1)
    (v : SymplectizationCylinder I M) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      Real.exp (v (p.1, (p.2 : AddCircle (1 : ℝ)))).1 *
        α.1 (v (p.1, (p.2 : AddCircle (1 : ℝ)))).2
          ![Manifold.curveVelocity I
            (fun u : ℝ ↦ (v (p.1, (u : AddCircle (1 : ℝ)))).2) p.2]) := by
  have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((AddCircle.contMDiff_coe (1 : ℝ) ∞).comp contMDiff_snd)
  have hdt := contMDiff_cylPartialT v
  have hliouv : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I).tangent ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦
        TotalSpace.mk' (ℝ × E) (v q)
          (ContactGeometry.symplectizationLiouvilleField (I := I) (v q))) :=
    (ContactGeometry.contMDiff_symplectizationLiouvilleField (I := I) (M := M)).comp v.contMDiff
  have hα_sm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : ℝ × AddCircle (1 : ℝ) ↦
        Real.exp (v q).1 *
          α.1 (v q).2 ![(Manifold.tangentSpaceProdEquiv (v q) (cylPartialT v q.1 q.2)).2]) :=
    ((SmoothForm.symplectizationForm α).contMDiff_apply hliouv hdt).congr fun q ↦
      (SmoothForm.eval₂_symplectizationForm_liouville_left α (v q) (cylPartialT v q.1 q.2)).symm
  have heq : (fun p : ℝ × ℝ ↦
      Real.exp (v (p.1, (p.2 : AddCircle (1 : ℝ)))).1 *
        α.1 (v (p.1, (p.2 : AddCircle (1 : ℝ)))).2
          ![Manifold.curveVelocity I
            (fun u : ℝ ↦ (v (p.1, (u : AddCircle (1 : ℝ)))).2) p.2]) =
      fun p : ℝ × ℝ ↦
        Real.exp (v (p.1, (p.2 : AddCircle (1 : ℝ)))).1 *
          α.1 (v (p.1, (p.2 : AddCircle (1 : ℝ)))).2
            ![(Manifold.tangentSpaceProdEquiv (v (p.1, (p.2 : AddCircle (1 : ℝ))))
              (cylPartialT v p.1 (p.2 : AddCircle (1 : ℝ)))).2] := by
    funext ⟨s, t⟩
    have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (loopLift (cylSlice v s)) t :=
      ((contMDiff_loopLift (cylSlice v s)) t).mdifferentiableAt (by simp)
    rw [loopLift_def] at hdiff
    have hsl_fn : (fun u : ℝ ↦ (cylSlice v s (u : AddCircle (1 : ℝ))).2) =
        fun u : ℝ ↦ (v (s, (u : AddCircle (1 : ℝ)))).2 := funext fun u ↦ by simp
    have hvel : Manifold.curveVelocity I
        (fun u : ℝ ↦ (v (s, (u : AddCircle (1 : ℝ)))).2) t =
        (Manifold.tangentSpaceProdEquiv (v (s, (t : AddCircle (1 : ℝ))))
          (cylPartialT v s (t : AddCircle (1 : ℝ)))).2 := by
      rw [Manifold.tangentSpaceProdEquiv_apply, cylPartialT_eq_loopVelocity,
        loopVelocity_coe_eq_curveVelocity, loopLift_def, Manifold.curveVelocity_apply,
        Manifold.curveVelocity_apply, ← hsl_fn]
      exact hdiff.mfderiv_snd_apply (1 : ℝ)
    rw [hvel]
  rw [heq, ← contMDiff_iff_contDiff]
  exact hα_sm.comp hmap

/-- For any smooth cylinder $v$, the slicewise Rabinowitz action $s \mapsto \mathcal{A}_3(v_s)$
is smooth on $\mathbb{R}$. -/
theorem contDiff_actionThree_cylSlice (α : SmoothForm I M ℝ 1)
    (v : SymplectizationCylinder I M) :
    ContDiff ℝ ∞ (fun s ↦ actionThree α (cylSlice v s)) := by
  have hEq : (fun s ↦ actionThree α (cylSlice v s)) =
      -(fun s ↦ ∫ t in (0 : ℝ)..1,
        Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1 *
          α.1 (v (s, (t : AddCircle (1 : ℝ)))).2
            ![Manifold.curveVelocity I
              (fun u : ℝ ↦ (v (s, (u : AddCircle (1 : ℝ)))).2) t]) := by
    funext s
    rw [Pi.neg_apply, actionThree_def, symplectizationAreaIntegral_eq_integral]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hsl_fn : (fun u : ℝ ↦ (cylSlice v s (u : AddCircle (1 : ℝ))).2) =
        fun u : ℝ ↦ (v (s, (u : AddCircle (1 : ℝ)))).2 := funext fun u ↦ by simp
    rw [hsl_fn, cylSlice_apply]
  rw [hEq]
  exact (contDiff_areaIntegrand α v).parametric_intervalIntegral.neg

/-- Uniqueness of the $t$-independent Lagrange multiplier along the normalized constraint
$\overline{\mathcal{L}}$: if every slice $v_s \in \overline{\mathcal{L}}$ and $v$ solves the
perturbed Cauchy–Riemann equation with $t$-independent Reeb factor $\tau(s)$, then
$\tau(s) = -\mathcal{A}_3(v_s)$. -/
theorem lagrangeMultiplier_eq_neg_actionThree [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M}
    (hv : ∀ s, IsNormalizedLoop (cylSlice v s)) {τ : ℝ → ℝ}
    (hcr : IsPerturbedCauchyRiemann α J (fun s _ ↦ τ s) v) (s₀ : ℝ) :
    τ s₀ = -actionThree α (cylSlice v s₀) := by
  rw [isPerturbedCauchyRiemann_def] at hcr
  have hmean_zero : (∫ t in (0 : ℝ)..1,
      Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun s ↦ (v (s, (t : AddCircle (1 : ℝ)))).1) s₀) = 0 := by
    have hconst : (fun s ↦ loopExpMean (cylSlice v s)) = fun _ ↦ (1 : ℝ) :=
      funext fun s ↦ (isNormalizedLoop_iff _).mp (hv s)
    have hd0 : HasDerivAt (fun s ↦ loopExpMean (cylSlice v s)) 0 s₀ := by
      rw [hconst]; exact hasDerivAt_const s₀ 1
    exact (hasDerivAt_loopExpMean_cylSlice v s₀).unique hd0
  have hpt (t : ℝ) :
      deriv (fun s ↦ (v (s, (t : AddCircle (1 : ℝ)))).1) s₀ =
        α.1 (v (s₀, (t : AddCircle (1 : ℝ)))).2
          ![Manifold.curveVelocity I (fun u ↦ (v (s₀, (u : AddCircle (1 : ℝ)))).2) t] -
          τ s₀ := by
    let t' : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))
    have hflow := congrArg
      (fun ξ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (s₀, t')).1
        (Manifold.tangentSpaceProdEquiv (v (s₀, t')) ξ).1)
      (hcr s₀ t')
    have hJ_fst := (hJ.freezeSmooth t').fst_apply hα (v (s₀, t'))
    rw [map_add, Prod.fst_add, map_add, map_zero, Prod.fst_zero, map_zero,
      ← deriv_r_cylSlice_eq v s₀ t, hJ_fst] at hflow
    have hsnd : (Manifold.tangentSpaceProdEquiv (v (s₀, t'))
        (cylPartialT v s₀ t' -
          τ s₀ • SmoothForm.symplectizationReebField α (v (s₀, t')))).2 =
        Manifold.curveVelocity I (fun u ↦ (v (s₀, (u : AddCircle (1 : ℝ)))).2) t -
          τ s₀ • α.reebVectorField (v (s₀, t')).2 := by
      rw [map_sub, Prod.snd_sub, map_smul, Prod.smul_snd,
        SmoothForm.tangentSpaceProdEquiv_symplectizationReebField]
      congr 1
      have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (loopLift (cylSlice v s₀)) t :=
        ((contMDiff_loopLift (cylSlice v s₀)) t).mdifferentiableAt (by simp)
      rw [loopLift_def] at hdiff
      have hsl_fn : (fun u : ℝ ↦ (cylSlice v s₀ (u : AddCircle (1 : ℝ))).2) =
          fun u : ℝ ↦ (v (s₀, (u : AddCircle (1 : ℝ)))).2 := funext fun u ↦ by simp
      rw [Manifold.tangentSpaceProdEquiv_apply, cylPartialT_eq_loopVelocity,
        loopVelocity_coe_eq_curveVelocity, loopLift_def, Manifold.curveVelocity_apply,
        Manifold.curveVelocity_apply, ← hsl_fn]
      exact (hdiff.mfderiv_snd_apply (1 : ℝ)).symm
    rw [hsnd, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_smul, smul_eq_mul,
      SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
      hα.apply_reebVectorField, mul_one] at hflow
    linarith
  have ha_cont : Continuous fun t : ℝ ↦
      Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 *
        α.1 (v (s₀, (t : AddCircle (1 : ℝ)))).2
          ![Manifold.curveVelocity I (fun u : ℝ ↦ (v (s₀, (u : AddCircle (1 : ℝ)))).2) t] :=
    (contDiff_areaIntegrand α v).continuous.comp (continuous_const.prodMk continuous_id)
  have hexp_c : Continuous fun t : ℝ ↦ Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 := by
    simpa only [cylSlice_apply] using continuous_exp_loopR_lift (cylSlice v s₀)
  have hint_eq : (∫ t in (0 : ℝ)..1,
      Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun s ↦ (v (s, (t : AddCircle (1 : ℝ)))).1) s₀) =
      symplectizationAreaIntegral α (cylSlice v s₀) -
        τ s₀ * loopExpMean (cylSlice v s₀) := by
    have hcongr : (fun t : ℝ ↦
        Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 *
          deriv (fun s ↦ (v (s, (t : AddCircle (1 : ℝ)))).1) s₀) =
        fun t : ℝ ↦
          Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 *
            α.1 (v (s₀, (t : AddCircle (1 : ℝ)))).2
              ![Manifold.curveVelocity I (fun u : ℝ ↦ (v (s₀, (u : AddCircle (1 : ℝ)))).2) t] -
            τ s₀ * Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 := by
      funext t; rw [hpt t]; ring
    rw [hcongr, intervalIntegral.integral_sub (ha_cont.intervalIntegrable 0 1)
      ((hexp_c.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, symplectizationAreaIntegral_eq_integral,
      loopExpMean_def]
    simp only [cylSlice_apply]
    refine sub_left_inj.mpr (intervalIntegral.integral_congr fun t _ ↦ ?_)
    have hsl_fn : (fun u : ℝ ↦ (cylSlice v s₀ (u : AddCircle (1 : ℝ))).2) =
        fun u : ℝ ↦ (v (s₀, (u : AddCircle (1 : ℝ)))).2 := funext fun u ↦ by simp
    rw [hsl_fn, cylSlice_apply]
  rw [hmean_zero, (isNormalizedLoop_iff _).mp (hv s₀), mul_one] at hint_eq
  rw [actionThree_def]
  linarith

/-- Multiplier characterization of constrained Rabinowitz gradient flow lines: a smooth cylinder
$v$ satisfies `IsRabinowitzTwoGradientFlow α J v` if and only if $v_s \in \overline{\mathcal{L}}$
for every $s \in \mathbb{R}$ and $v$ solves the perturbed Cauchy–Riemann equation for some
$t$-independent multiplier $\tau : \mathbb{R} \to \mathbb{R}$. -/
theorem isRabinowitzTwoGradientFlow_iff_exists_multiplier [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationCylinder I M) :
    IsRabinowitzTwoGradientFlow α J v ↔
      (∀ s, IsNormalizedLoop (cylSlice v s)) ∧
        ∃ τ : ℝ → ℝ, IsPerturbedCauchyRiemann α J (fun s _ ↦ τ s) v := by
  rw [isRabinowitzTwoGradientFlow_def]
  refine ⟨fun ⟨hcr, hnorm⟩ ↦ ⟨hnorm, ⟨fun s ↦ -actionThree α (cylSlice v s), hcr⟩⟩,
    fun ⟨hnorm, ⟨τ, hcr⟩⟩ ↦ ⟨?_, hnorm⟩⟩
  have hτ : (fun s (_ : AddCircle (1 : ℝ)) ↦ -actionThree α (cylSlice v s)) =
      fun s _ ↦ τ s :=
    funext fun s ↦ funext fun _ ↦ (lagrangeMultiplier_eq_neg_actionThree hα hJ hnorm hcr s).symm
  rwa [hτ]

/-- Along any gradient flow cylinder of the constrained Rabinowitz functional $\mathcal{A}_3$,
$\partial_s \mathcal{A}_3(v_s) = -g_J(\partial_s v_s, \partial_s v_s)$. -/
theorem hasDerivAt_actionThree_cylSlice_of_isRabinowitzTwoGradientFlow [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {v : SymplectizationCylinder I M} (hv : IsRabinowitzTwoGradientFlow α J v) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ actionThree α (cylSlice v s)) (-sliceEnergy α J v s₀) s₀ := by
  rw [isRabinowitzTwoGradientFlow_def, isPerturbedCauchyRiemann_def] at hv
  have hd := (hasDerivAt_symplectizationAreaIntegral_cylSlice α v s₀).neg
  have hact : (-fun s ↦ symplectizationAreaIntegral α (cylSlice v s)) =
      fun s ↦ actionThree α (cylSlice v s) := funext fun s ↦ by simp [actionThree_def]
  rw [hact] at hd
  refine hd.congr_deriv (congrArg Neg.neg ?_)
  have hmean_zero : (∫ t in (0 : ℝ)..1,
      Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun s ↦ (v (s, (t : AddCircle (1 : ℝ)))).1) s₀) = 0 := by
    have hconst : (fun s ↦ loopExpMean (cylSlice v s)) = fun _ ↦ (1 : ℝ) :=
      funext fun s ↦ (isNormalizedLoop_iff _).mp (hv.2 s)
    have hd0 : HasDerivAt (fun s ↦ loopExpMean (cylSlice v s)) 0 s₀ := by
      rw [hconst]; exact hasDerivAt_const s₀ 1
    exact (hasDerivAt_loopExpMean_cylSlice v s₀).unique hd0
  have hpt (t : ℝ) :
      (SmoothForm.symplectizationForm α).eval₂ (v (s₀, (t : AddCircle (1 : ℝ))))
        (cylPartialS v s₀ (t : AddCircle (1 : ℝ)))
        (loopVelocity (cylSlice v s₀) (t : AddCircle (1 : ℝ))) =
      (SmoothForm.symplectizationForm α).eval₂ (v (s₀, (t : AddCircle (1 : ℝ))))
        (cylPartialS v s₀ (t : AddCircle (1 : ℝ)))
        (J.freezeSmooth (t : AddCircle (1 : ℝ)) (v (s₀, (t : AddCircle (1 : ℝ))))
          (cylPartialS v s₀ (t : AddCircle (1 : ℝ)))) +
        (-actionThree α (cylSlice v s₀)) *
          (Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 *
            deriv (fun s ↦ (v (s, (t : AddCircle (1 : ℝ)))).1) s₀) := by
    let t' : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))
    let Jt := (J.freezeSmooth t').toEndomorphism (v (s₀, t'))
    have hflow := congrArg Jt (hv.1 s₀ t')
    rw [map_add, map_zero] at hflow
    have hJsq : Jt (J.freezeSmooth t' (v (s₀, t'))
        (cylPartialT v s₀ t' -
          (-actionThree α (cylSlice v s₀)) •
            SmoothForm.symplectizationReebField α (v (s₀, t')))) =
        -(cylPartialT v s₀ t' -
          (-actionThree α (cylSlice v s₀)) •
            SmoothForm.symplectizationReebField α (v (s₀, t'))) :=
      (J.freezeSmooth t').apply_apply (v (s₀, t')) _
    rw [hJsq] at hflow
    have hdt : cylPartialT v s₀ t' =
        J.freezeSmooth t' (v (s₀, t')) (cylPartialS v s₀ t') +
          (-actionThree α (cylSlice v s₀)) •
            SmoothForm.symplectizationReebField α (v (s₀, t')) :=
      sub_eq_iff_eq_add.mp (neg_inj.mp (eq_neg_of_add_eq_zero_right hflow))
    have hvel_eq :
        (SmoothForm.symplectizationForm α).eval₂ (v (s₀, t')) (cylPartialS v s₀ t')
          (loopVelocity (cylSlice v s₀) t') =
        (SmoothForm.symplectizationForm α).eval₂ (v (s₀, t')) (cylPartialS v s₀ t')
          (cylPartialT v s₀ t') :=
      congrArg ((SmoothForm.symplectizationForm α).eval₂ (v (s₀, t')) (cylPartialS v s₀ t'))
        (cylPartialT_eq_loopVelocity v s₀ t').symm
    refine hvel_eq.trans ?_
    rw [hdt, SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_smul_right, smul_eq_mul,
      hα.eval₂_symplectizationForm_reeb_right, ← deriv_r_cylSlice_eq v s₀ t]
  have hcont1 : Continuous fun t : ℝ ↦
      (SmoothForm.symplectizationForm α).eval₂ (v (s₀, (t : AddCircle (1 : ℝ))))
        (cylPartialS v s₀ (t : AddCircle (1 : ℝ)))
        (J.freezeSmooth (t : AddCircle (1 : ℝ)) (v (s₀, (t : AddCircle (1 : ℝ))))
          (cylPartialS v s₀ (t : AddCircle (1 : ℝ)))) :=
    (contDiff_sliceEnergy_integrand α J v).continuous.comp (continuous_const.prodMk continuous_id)
  have hcont2 : Continuous fun t : ℝ ↦
      Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun s ↦ (v (s, (t : AddCircle (1 : ℝ)))).1) s₀ := by
    have hexp_c : Continuous fun t : ℝ ↦ Real.exp (v (s₀, (t : AddCircle (1 : ℝ)))).1 := by
      simpa only [cylSlice_apply] using continuous_exp_loopR_lift (cylSlice v s₀)
    exact hexp_c.mul (continuous_deriv_fst_cyl v s₀)
  refine (intervalIntegral.integral_congr fun t _ ↦ hpt t).trans ?_
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1)
    ((hcont2.const_mul _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, hmean_zero, mul_zero, add_zero,
    ← sliceEnergy_eq_integral]

/-- Along any gradient flow cylinder of $\mathcal{A}_3$, $s \mapsto \mathcal{A}_3(v_s)$ is
antitone (monotone nonincreasing). -/
theorem antitone_actionThree_of_isRabinowitzTwoGradientFlow [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M}
    (hv : IsRabinowitzTwoGradientFlow α J v) :
    Antitone (fun s ↦ actionThree α (cylSlice v s)) := by
  have hdiff : ∀ s, DifferentiableAt ℝ (fun u ↦ actionThree α (cylSlice v u)) s := fun s ↦
    (hasDerivAt_actionThree_cylSlice_of_isRabinowitzTwoGradientFlow hα hv s).differentiableAt
  refine antitone_of_deriv_nonpos hdiff fun s ↦ ?_
  rw [(hasDerivAt_actionThree_cylSlice_of_isRabinowitzTwoGradientFlow hα hv s).deriv]
  exact neg_nonpos.mpr (sliceEnergy_nonneg hα hJ v s)

end RegularityAndActionThree

section TranslationCovariance

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private lemma cylPartialS_translateCylinder (v : SymplectizationCylinder I M) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (s₀ : ℝ) (t₀ : AddCircle (1 : ℝ)) :
    cylPartialS (translateCylinder v ρ hρ) s₀ t₀ =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun r : ℝ ↦ r + ρ s₀) id) (v (s₀, t₀))
        (cylPartialS v s₀ t₀) +
        deriv ρ s₀ •
          ContactGeometry.symplectizationLiouvilleField (I := I)
            (Prod.map (fun r : ℝ ↦ r + ρ s₀) id (v (s₀, t₀))) := by
  let q₀ : ℝ × M := ((v (s₀, t₀)).1 + ρ s₀, (v (s₀, t₀)).2)
  let ξ_w : TangentSpace (𝓘(ℝ).prod I) q₀ := cylPartialS (translateCylinder v ρ hρ) s₀ t₀
  let ξ_map : TangentSpace (𝓘(ℝ).prod I) q₀ :=
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun r : ℝ ↦ r + ρ s₀) id) (v (s₀, t₀))
      (cylPartialS v s₀ t₀)
  let ξ_l : TangentSpace (𝓘(ℝ).prod I) q₀ :=
    ContactGeometry.symplectizationLiouvilleField (I := I) q₀
  have hw_q : translateCylinder v ρ hρ (s₀, t₀) = q₀ := translateCylinder_apply v ρ hρ (s₀, t₀)
  suffices h_eq : ξ_w = ξ_map + deriv ρ s₀ • ξ_l from h_eq
  apply (Manifold.tangentSpaceProdEquiv q₀).injective
  rw [map_add, map_smul]
  dsimp only [ξ_l]
  rw [ContactGeometry.tangentSpaceProdEquiv_symplectizationLiouvilleField]
  have hfst_q :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) q₀.1
        (Manifold.tangentSpaceProdEquiv q₀ ξ_w).1 =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (translateCylinder v ρ hρ (s₀, t₀)).1
        (Manifold.tangentSpaceProdEquiv (translateCylinder v ρ hρ (s₀, t₀))
          (cylPartialS (translateCylinder v ρ hρ) s₀ t₀)).1 := by
    let F1 : ℝ × M → (ℝ × E) → ℝ := fun p ξ ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p ξ).1
    exact congrFun (congrArg F1 hw_q.symm) (cylPartialS (translateCylinder v ρ hρ) s₀ t₀)
  have hsnd_q :
      ((Manifold.tangentSpaceProdEquiv q₀ ξ_w).2 : E) =
      ((Manifold.tangentSpaceProdEquiv (translateCylinder v ρ hρ (s₀, t₀))
        (cylPartialS (translateCylinder v ρ hρ) s₀ t₀)).2 : E) := by
    let F2 : ℝ × M → (ℝ × E) → E := fun p ξ ↦
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p ξ).2
    exact congrFun (congrArg F2 hw_q.symm) (cylPartialS (translateCylinder v ρ hρ) s₀ t₀)
  have h1 : NormedSpace.fromTangentSpace (𝕜 := ℝ) (translateCylinder v ρ hρ (s₀, t₀)).1
      (Manifold.tangentSpaceProdEquiv (translateCylinder v ρ hρ (s₀, t₀))
        (cylPartialS (translateCylinder v ρ hρ) s₀ t₀)).1 =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (s₀, t₀)).1
        (Manifold.tangentSpaceProdEquiv (v (s₀, t₀)) (cylPartialS v s₀ t₀)).1 +
        deriv ρ s₀ := by
    have hw_s : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun s ↦ translateCylinder v ρ hρ (s, t₀)) :=
      (translateCylinder v ρ hρ).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have hv_s : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun s ↦ v (s, t₀)) :=
      v.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have hdw := (hw_s s₀).mdifferentiableAt (by simp)
    have hdv := (hv_s s₀).mdifferentiableAt (by simp)
    have hder_w : deriv (fun s ↦ (translateCylinder v ρ hρ (s, t₀)).1) s₀ =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (translateCylinder v ρ hρ (s₀, t₀)).1
          (Manifold.tangentSpaceProdEquiv (translateCylinder v ρ hρ (s₀, t₀))
            (cylPartialS (translateCylinder v ρ hρ) s₀ t₀)).1 := by
      have hd1 : deriv (fun s ↦ (translateCylinder v ρ hρ (s, t₀)).1) s₀ =
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (translateCylinder v ρ hρ (s₀, t₀)).1
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s ↦ (translateCylinder v ρ hρ (s, t₀)).1) s₀ (1 : ℝ)) := by
        rw [← TauCeti.Manifold.curveVelocity_eq_deriv, TauCeti.Manifold.curveVelocity_apply]
        rfl
      rw [cylPartialS_eq_curveVelocity, Manifold.curveVelocity_apply, hd1,
        hdw.mfderiv_fst_apply (1 : ℝ), Manifold.tangentSpaceProdEquiv_apply]
    have hder_v : deriv (fun s ↦ (v (s, t₀)).1) s₀ =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (s₀, t₀)).1
          (Manifold.tangentSpaceProdEquiv (v (s₀, t₀)) (cylPartialS v s₀ t₀)).1 := by
      have hd1 : deriv (fun s ↦ (v (s, t₀)).1) s₀ =
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (s₀, t₀)).1
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s ↦ (v (s, t₀)).1) s₀ (1 : ℝ)) := by
        rw [← TauCeti.Manifold.curveVelocity_eq_deriv, TauCeti.Manifold.curveVelocity_apply]
        rfl
      rw [cylPartialS_eq_curveVelocity, Manifold.curveVelocity_apply, hd1,
        hdv.mfderiv_fst_apply (1 : ℝ), Manifold.tangentSpaceProdEquiv_apply]
    rw [← hder_w, ← hder_v]
    have hvr_diff : DifferentiableAt ℝ (fun s ↦ (v (s, t₀)).1) s₀ :=
      (hv_s.fst s₀).mdifferentiableAt (by simp) |>.differentiableAt
    have hρ_diff : DifferentiableAt ℝ ρ s₀ := hρ.differentiable (by simp) s₀
    have hsum : HasDerivAt (fun s ↦ (translateCylinder v ρ hρ (s, t₀)).1)
        (deriv (fun s ↦ (v (s, t₀)).1) s₀ + deriv ρ s₀) s₀ := by
      refine (hvr_diff.hasDerivAt.add hρ_diff.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)
      simp
    exact hsum.deriv
  refine Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q₀.1).injective ?_) ?_
  · rw [hfst_q, Prod.fst_add, Prod.smul_fst, map_add, map_smul]
    dsimp only [ξ_map, q₀]
    rw [ContactGeometry.mfderiv_symplectizationTranslation_fst, h1]
    simp
  · rw [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
    dsimp only [ξ_map, q₀]
    rw [ContactGeometry.mfderiv_symplectizationTranslation_snd]
    change (_ : E) = (_ : E)
    refine hsnd_q.trans ?_
    have hw_s : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun s ↦ translateCylinder v ρ hρ (s, t₀)) :=
      (translateCylinder v ρ hρ).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have hv_s : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun s ↦ v (s, t₀)) :=
      v.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have hdw := (hw_s s₀).mdifferentiableAt (by simp)
    have hdv := (hv_s s₀).mdifferentiableAt (by simp)
    have hsnd_eq : (fun s ↦ (translateCylinder v ρ hρ (s, t₀)).2) = fun s ↦ (v (s, t₀)).2 :=
      funext fun s ↦ by simp
    have hw_snd : ((Manifold.tangentSpaceProdEquiv (translateCylinder v ρ hρ (s₀, t₀))
          (cylPartialS (translateCylinder v ρ hρ) s₀ t₀)).2 : E) =
        (mfderiv 𝓘(ℝ) I (fun s ↦ (translateCylinder v ρ hρ (s, t₀)).2) s₀ (1 : ℝ) : E) := by
      rw [cylPartialS_eq_curveVelocity, Manifold.curveVelocity_apply,
        Manifold.tangentSpaceProdEquiv_apply, ← hdw.mfderiv_snd_apply (1 : ℝ)]
    have hv_snd : ((Manifold.tangentSpaceProdEquiv (v (s₀, t₀))
          (cylPartialS v s₀ t₀)).2 : E) =
        (mfderiv 𝓘(ℝ) I (fun s ↦ (v (s, t₀)).2) s₀ (1 : ℝ) : E) := by
      rw [cylPartialS_eq_curveVelocity, Manifold.curveVelocity_apply,
        Manifold.tangentSpaceProdEquiv_apply, ← hdv.mfderiv_snd_apply (1 : ℝ)]
    rw [hw_snd, hv_snd, hsnd_eq]
    rfl

omit [IsManifold I ∞ M] in
private lemma cylPartialT_translateCylinder (v : SymplectizationCylinder I M) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (s₀ : ℝ) (t₀ : AddCircle (1 : ℝ)) :
    cylPartialT (translateCylinder v ρ hρ) s₀ t₀ =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun r : ℝ ↦ r + ρ s₀) id) (v (s₀, t₀))
        (cylPartialT v s₀ t₀) := by
  have hmap : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      (Prod.map (fun r : ℝ ↦ r + ρ s₀) (id : M → M)) :=
    ((contDiff_id.add contDiff_const).contMDiff).prodMap contMDiff_id
  have hv_t : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun t ↦ v (s₀, t)) :=
    v.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hcomp : (fun t ↦ translateCylinder v ρ hρ (s₀, t)) =
      Prod.map (fun r : ℝ ↦ r + ρ s₀) id ∘ fun t ↦ v (s₀, t) := by
    funext t; exact Prod.ext (by simp) (by simp)
  have hinc : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun t' : AddCircle (1 : ℝ) ↦ (s₀, t')) t₀
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const s₀ t₀).prodMk (hasMFDerivAt_id t₀)
  have hw := ((translateCylinder v ρ hρ).contMDiff (s₀, t₀)).mdifferentiableAt (by simp)
  have hv := (v.contMDiff (s₀, t₀)).mdifferentiableAt (by simp)
  have h1 : cylPartialT (translateCylinder v ρ hρ) s₀ t₀ =
      mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (fun t ↦ translateCylinder v ρ hρ (s₀, t)) t₀ (1 : ℝ) := by
    rw [cylPartialT_def, show (fun t ↦ translateCylinder v ρ hρ (s₀, t)) =
      (translateCylinder v ρ hρ) ∘ fun t ↦ (s₀, t) from rfl,
      mfderiv_comp t₀ hw hinc.mdifferentiableAt, hinc.mfderiv]
    rfl
  have h2 : cylPartialT v s₀ t₀ =
      mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (fun t ↦ v (s₀, t)) t₀ (1 : ℝ) := by
    rw [cylPartialT_def, show (fun t ↦ v (s₀, t)) = v ∘ fun t ↦ (s₀, t) from rfl,
      mfderiv_comp t₀ hv hinc.mdifferentiableAt, hinc.mfderiv]
    rfl
  rw [h1, h2, hcomp, mfderiv_comp t₀ ((hmap (v (s₀, t₀))).mdifferentiableAt (by simp))
    ((hv_t t₀).mdifferentiableAt (by simp))]
  rfl

private lemma symplectizationReebField_translate (α : SmoothForm I M ℝ 1) (c : ℝ) (p : ℝ × M) :
    SmoothForm.symplectizationReebField α (p.1 + c, p.2) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun r : ℝ ↦ r + c) id) p
        (SmoothForm.symplectizationReebField α p) := by
  apply (Manifold.tangentSpaceProdEquiv (p.1 + c, p.2)).injective
  refine Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 + c)).injective ?_) ?_
  · rw [ContactGeometry.mfderiv_symplectizationTranslation_fst,
      SmoothForm.tangentSpaceProdEquiv_symplectizationReebField,
      SmoothForm.tangentSpaceProdEquiv_symplectizationReebField]
    simp
  · rw [ContactGeometry.mfderiv_symplectizationTranslation_snd,
      SmoothForm.tangentSpaceProdEquiv_symplectizationReebField,
      SmoothForm.tangentSpaceProdEquiv_symplectizationReebField]

omit [IsManifold I ∞ M] in
private lemma mfderiv_symplectizationTranslation_injective (c : ℝ) (p : ℝ × M) :
    Function.Injective
      (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun r : ℝ ↦ r + c) id) p) := by
  intro v₁ v₂ h
  apply (Manifold.tangentSpaceProdEquiv p).injective
  refine Prod.ext ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective ?_) ?_
  · have h1 := congrArg
      (fun z ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 + c)
        (Manifold.tangentSpaceProdEquiv (p.1 + c, p.2) z).1) h
    rwa [ContactGeometry.mfderiv_symplectizationTranslation_fst,
      ContactGeometry.mfderiv_symplectizationTranslation_fst] at h1
  · have h2 := congrArg (fun z ↦ (Manifold.tangentSpaceProdEquiv (p.1 + c, p.2) z).2) h
    rwa [ContactGeometry.mfderiv_symplectizationTranslation_snd,
      ContactGeometry.mfderiv_symplectizationTranslation_snd] at h2

/-- Covariance of `IsPerturbedCauchyRiemann` under $s$-dependent vertical translation
$\rho_* v = (r + \rho(s), x)$ for an SFT-like family $J$: $\rho_* v$ solves the perturbed
Cauchy–Riemann equation with coefficient $\tau'$ if and only if $v$ solves it with coefficient
$\tau'(s, t) + \partial_s \rho(s)$. -/
theorem isPerturbedCauchyRiemann_translateCylinder_iff {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationCylinder I M)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (τ' : ℝ → AddCircle (1 : ℝ) → ℝ) :
    IsPerturbedCauchyRiemann α J τ' (translateCylinder v ρ hρ) ↔
      IsPerturbedCauchyRiemann α J (fun s t ↦ τ' s t + deriv ρ s) v := by
  rw [isPerturbedCauchyRiemann_def, isPerturbedCauchyRiemann_def]
  refine forall₂_congr fun s t ↦ ?_
  let w := translateCylinder v ρ hρ
  let q : ℝ × M := ((v (s, t)).1 + ρ s, (v (s, t)).2)
  let Φ := Prod.map (fun r : ℝ ↦ r + ρ s) (id : M → M)
  let dΦ : TangentSpace (𝓘(ℝ).prod I) (v (s, t)) →L[ℝ] TangentSpace (𝓘(ℝ).prod I) q :=
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) Φ (v (s, t))
  let Jq := (J.freezeSmooth t).toEndomorphism q
  let Jv := (J.freezeSmooth t).toEndomorphism (v (s, t))
  have hw_q : w (s, t) = q := translateCylinder_apply v ρ hρ (s, t)
  have hΦ_reeb :
      dΦ (SmoothForm.symplectizationReebField α (v (s, t))) =
        SmoothForm.symplectizationReebField α q :=
    (symplectizationReebField_translate α (ρ s) (v (s, t))).symm
  have hr_inv (ξ : TangentSpace (𝓘(ℝ).prod I) (v (s, t))) :
      Jq (dΦ ξ) = dΦ (Jv ξ) :=
    ((hJ.freezeSmooth t).r_invariant (ρ s) (v (s, t)) ξ).symm
  have hliouv :
      ContactGeometry.symplectizationLiouvilleField (I := I) q =
        -(dΦ (Jv (SmoothForm.symplectizationReebField α (v (s, t))))) := by
    have hmap_l : Jq (ContactGeometry.symplectizationLiouvilleField (I := I) q) =
        dΦ (SmoothForm.symplectizationReebField α (v (s, t))) :=
      ((hJ.freezeSmooth t).map_liouville q).trans hΦ_reeb.symm
    have hsq := congrArg Jq hmap_l
    have happ : Jq (Jq (ContactGeometry.symplectizationLiouvilleField (I := I) q)) =
        -ContactGeometry.symplectizationLiouvilleField (I := I) q :=
      (J.freezeSmooth t).apply_apply q _
    rw [happ, hr_inv] at hsq
    exact neg_eq_iff_eq_neg.mp hsq
  let lhs_w : TangentSpace (𝓘(ℝ).prod I) (w (s, t)) :=
    cylPartialS w s t +
      J.freezeSmooth t (w (s, t))
        (cylPartialT w s t - τ' s t • SmoothForm.symplectizationReebField α (w (s, t)))
  let lhs_q : TangentSpace (𝓘(ℝ).prod I) q :=
    (dΦ (cylPartialS v s t) +
      deriv ρ s • ContactGeometry.symplectizationLiouvilleField (I := I) q) +
      Jq (dΦ (cylPartialT v s t) - τ' s t • SmoothForm.symplectizationReebField α q)
  let rhs : TangentSpace (𝓘(ℝ).prod I) (v (s, t)) :=
    cylPartialS v s t +
      Jv (cylPartialT v s t -
        (τ' s t + deriv ρ s) • SmoothForm.symplectizationReebField α (v (s, t)))
  have hw_to_q : (lhs_w : ℝ × E) = (lhs_q : ℝ × E) := by
    let E_cr : ℝ × M → (ℝ × E) → (ℝ × E) → ℝ × E := fun p ξs ξt ↦
      let ξs' : TangentSpace (𝓘(ℝ).prod I) p := ξs
      let ξt' : TangentSpace (𝓘(ℝ).prod I) p := ξt
      ξs' + J.freezeSmooth t p (ξt' - τ' s t • SmoothForm.symplectizationReebField α p)
    have h1 : (lhs_w : ℝ × E) = E_cr q (cylPartialS w s t) (cylPartialT w s t) :=
      congrFun (congrFun (congrArg E_cr hw_q) (cylPartialS w s t)) (cylPartialT w s t)
    exact h1.trans (congrArg₂ (E_cr q) (cylPartialS_translateCylinder v ρ hρ s t)
      (cylPartialT_translateCylinder v ρ hρ s t))
  have hlin_q : lhs_q = dΦ rhs := by
    dsimp only [lhs_q, rhs]
    rw [← hΦ_reeb, hliouv, map_sub, map_smul, hr_inv, hr_inv, add_smul, sub_add_eq_sub_sub,
      map_sub, map_sub, map_smul, map_smul, map_add, map_sub, map_sub, map_smul, map_smul]
    module
  have hlin : (lhs_w : ℝ × E) = (dΦ rhs : ℝ × E) := hw_to_q.trans hlin_q
  change lhs_w = 0 ↔ rhs = 0
  refine ⟨fun h ↦ mfderiv_symplectizationTranslation_injective (ρ s) (v (s, t)) ?_,
    fun h ↦ ?_⟩
  · have h0 : (dΦ rhs : ℝ × E) = (dΦ 0 : ℝ × E) :=
      hlin.symm.trans (h.trans (map_zero dΦ).symm)
    exact h0
  · have h0 : (lhs_w : ℝ × E) = (0 : ℝ × E) :=
      hlin.trans ((congrArg dΦ h).trans (map_zero dΦ))
    exact h0

/-- Any solution $v$ of the perturbed Cauchy–Riemann equation with $t$-independent Reeb factor
$\tau(s)$ projects under $\Pi_*$ to a constrained Rabinowitz gradient flow cylinder. -/
theorem isRabinowitzTwoGradientFlow_cylProj_of_isPerturbedCauchyRiemann [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M} {τ : ℝ → ℝ}
    (hcr : IsPerturbedCauchyRiemann α J (fun s _ ↦ τ s) v) :
    IsRabinowitzTwoGradientFlow α J (cylProj v) := by
  rw [isRabinowitzTwoGradientFlow_iff_exists_multiplier hα hJ]
  refine ⟨isNormalizedLoop_cylSlice_cylProj v, ⟨fun s ↦ τ s + deriv (cylTau v) s, ?_⟩⟩
  rw [cylProj_eq_translateCylinder, isPerturbedCauchyRiemann_translateCylinder_iff hJ]
  have hcoeff : (fun s (_ : AddCircle (1 : ℝ)) ↦
      (τ s + deriv (cylTau v) s) + deriv (fun u ↦ -cylTau v u) s) = fun s _ ↦ τ s := by
    funext s _
    have hneg : deriv (fun u ↦ -cylTau v u) s = -deriv (cylTau v) s :=
      ((contDiff_cylTau v).differentiable (by simp) s).hasDerivAt.neg.deriv
    rw [hneg]
    ring
  rwa [hcoeff]

/-- Every delay gradient flow cylinder of $\mathcal{A}_1$ projects under $\Pi_*$ to a constrained
Rabinowitz gradient flow cylinder of $\mathcal{A}_3$. -/
theorem isRabinowitzTwoGradientFlow_cylProj_of_isVShapedDelayGradientFlow [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M}
    (hv : IsVShapedDelayGradientFlow α J v) :
    IsRabinowitzTwoGradientFlow α J (cylProj v) :=
  isRabinowitzTwoGradientFlow_cylProj_of_isPerturbedCauchyRiemann hα hJ
    ((isVShapedDelayGradientFlow_def α J v).mp hv)

/-- Every unconstrained Rabinowitz gradient flow cylinder of $\mathcal{A}_2$ projects under
$\Pi_*$ to a constrained Rabinowitz gradient flow cylinder of $\mathcal{A}_3$. -/
theorem isRabinowitzTwoGradientFlow_cylProj_of_isRabinowitzOneGradientFlow [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M} {τ : ℝ → ℝ}
    (hv : IsRabinowitzOneGradientFlow α J v τ) :
    IsRabinowitzTwoGradientFlow α J (cylProj v) :=
  isRabinowitzTwoGradientFlow_cylProj_of_isPerturbedCauchyRiemann hα hJ
    ((isRabinowitzOneGradientFlow_def α J v τ).mp hv).2.1

private lemma sliceEnergy_translateCylinder_eq [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationCylinder I M)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (s : ℝ) :
    sliceEnergy α J (translateCylinder v ρ hρ) s =
      Real.exp (ρ s) *
        (sliceEnergy α J v s +
          2 * deriv ρ s *
            (∫ t in (0 : ℝ)..1,
              Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1 *
                deriv (fun u ↦ (v (u, (t : AddCircle (1 : ℝ)))).1) s) +
          (deriv ρ s) ^ 2 * loopExpMean (cylSlice v s)) := by
  let w := translateCylinder v ρ hρ
  have hpt (t : ℝ) :
      (SmoothForm.symplectizationForm α).eval₂ (w (s, (t : AddCircle (1 : ℝ))))
        (cylPartialS w s (t : AddCircle (1 : ℝ)))
        (J.freezeSmooth (t : AddCircle (1 : ℝ)) (w (s, (t : AddCircle (1 : ℝ))))
          (cylPartialS w s (t : AddCircle (1 : ℝ)))) =
      Real.exp (ρ s) *
        ((SmoothForm.symplectizationForm α).eval₂ (v (s, (t : AddCircle (1 : ℝ))))
          (cylPartialS v s (t : AddCircle (1 : ℝ)))
          (J.freezeSmooth (t : AddCircle (1 : ℝ)) (v (s, (t : AddCircle (1 : ℝ))))
            (cylPartialS v s (t : AddCircle (1 : ℝ)))) +
          2 * deriv ρ s *
            (Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1 *
              deriv (fun u ↦ (v (u, (t : AddCircle (1 : ℝ)))).1) s) +
          (deriv ρ s) ^ 2 * Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1) := by
    let t' : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))
    let q : ℝ × M := ((v (s, t')).1 + ρ s, (v (s, t')).2)
    let dΦ := mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Prod.map (fun r : ℝ ↦ r + ρ s) id) (v (s, t'))
    let ξ₀ : TangentSpace (𝓘(ℝ).prod I) q := dΦ (cylPartialS v s t')
    let liouv : TangentSpace (𝓘(ℝ).prod I) q :=
      ContactGeometry.symplectizationLiouvilleField (I := I) q
    let Jq := (J.freezeSmooth t').toEndomorphism q
    have hw_q : w (s, t') = q := translateCylinder_apply v ρ hρ (s, t')
    have h0 :
        (SmoothForm.symplectizationForm α).eval₂ (w (s, t')) (cylPartialS w s t')
          (J.freezeSmooth t' (w (s, t')) (cylPartialS w s t')) =
        (SmoothForm.symplectizationForm α).eval₂ q (ξ₀ + deriv ρ s • liouv)
          (Jq (ξ₀ + deriv ρ s • liouv)) := by
      let E2 : ℝ × M → (ℝ × E) → ℝ := fun p η ↦
        (SmoothForm.symplectizationForm α).eval₂ p η (J.freezeSmooth t' p η)
      exact congrArg₂ E2 hw_q (cylPartialS_translateCylinder v ρ hρ s t')
    have hJq_liouv : Jq liouv = SmoothForm.symplectizationReebField α q :=
      (hJ.freezeSmooth t').map_liouville q
    have hterm1 : (SmoothForm.symplectizationForm α).eval₂ q ξ₀ (Jq ξ₀) =
        Real.exp (ρ s) *
          (SmoothForm.symplectizationForm α).eval₂ (v (s, t')) (cylPartialS v s t')
            (J.freezeSmooth t' (v (s, t')) (cylPartialS v s t')) :=
      (hJ.freezeSmooth t').eval₂_symplectization_translation (ρ s) (v (s, t'))
        (cylPartialS v s t') (cylPartialS v s t')
    have hterm2 : (SmoothForm.symplectizationForm α).eval₂ q ξ₀
          (SmoothForm.symplectizationReebField α q) =
        Real.exp (ρ s) *
          (Real.exp (v (s, t')).1 *
            deriv (fun u ↦ (v (u, (t : AddCircle (1 : ℝ)))).1) s) := by
      rw [hα.eval₂_symplectizationForm_reeb_right q ξ₀,
        ContactGeometry.mfderiv_symplectizationTranslation_fst (ρ s) (v (s, t'))
          (cylPartialS v s t'),
        ← deriv_r_cylSlice_eq v s t]
      dsimp only [q]
      rw [Real.exp_add]
      ring
    have hterm3 : (SmoothForm.symplectizationForm α).eval₂ q liouv (Jq ξ₀) =
        (SmoothForm.symplectizationForm α).eval₂ q ξ₀
          (SmoothForm.symplectizationReebField α q) := by
      have hcomp := (hJ.compatible_symplectization hα t').invariant.apply q liouv (Jq ξ₀)
      have hsq : J.freezeSmooth t' q (Jq ξ₀) = -ξ₀ := (J.freezeSmooth t').apply_apply q ξ₀
      rw [hsq, SmoothBundleForm.eval₂_neg_right,
        SmoothBundleForm.eval₂_swap (SmoothForm.symplectizationForm α) q _ ξ₀, neg_neg] at hcomp
      exact hcomp.symm.trans (congrArg _ hJq_liouv)
    have hterm4 : (SmoothForm.symplectizationForm α).eval₂ q liouv
          (SmoothForm.symplectizationReebField α q) =
        Real.exp (ρ s) * Real.exp (v (s, t')).1 := by
      rw [hα.eval₂_symplectizationForm_reeb_right q liouv]
      dsimp only [liouv, q]
      rw [ContactGeometry.tangentSpaceProdEquiv_symplectizationLiouvilleField,
        ContinuousLinearEquiv.apply_symm_apply, Real.exp_add]
      ring
    rw [h0, map_add, map_smul, hJq_liouv, SmoothBundleForm.eval₂_add_left,
      SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_add_right,
      SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_left,
      SmoothBundleForm.eval₂_smul_right, SmoothBundleForm.eval₂_smul_right,
      hterm3, hterm1, hterm2, hterm4]
    ring
  have hc1 : IntervalIntegrable (fun t : ℝ ↦
      (SmoothForm.symplectizationForm α).eval₂ (v (s, (t : AddCircle (1 : ℝ))))
        (cylPartialS v s (t : AddCircle (1 : ℝ)))
        (J.freezeSmooth (t : AddCircle (1 : ℝ)) (v (s, (t : AddCircle (1 : ℝ))))
          (cylPartialS v s (t : AddCircle (1 : ℝ))))) volume 0 1 :=
    ((contDiff_sliceEnergy_integrand α J v).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hexp_c : Continuous fun t : ℝ ↦ Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1 := by
    simpa only [cylSlice_apply] using continuous_exp_loopR_lift (cylSlice v s)
  have hc2 : IntervalIntegrable (fun t : ℝ ↦
      Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun u ↦ (v (u, (t : AddCircle (1 : ℝ)))).1) s) volume 0 1 :=
    (hexp_c.mul (continuous_deriv_fst_cyl v s)).intervalIntegrable 0 1
  have hc3 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1)
      volume 0 1 :=
    hexp_c.intervalIntegrable 0 1
  rw [sliceEnergy_eq_integral α J w s, intervalIntegral.integral_congr fun t _ ↦ hpt t,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc1.add (hc2.const_mul (2 * deriv ρ s)))
      (hc3.const_mul ((deriv ρ s) ^ 2)),
    intervalIntegral.integral_add hc1 (hc2.const_mul (2 * deriv ρ s)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← sliceEnergy_eq_integral α J v s, loopExpMean_def]
  simp only [cylSlice_apply]

/-- Exact slice energy identity for the normalized projection $\Pi_* v$:
$g_J(\partial_s(\Pi_* v)_s, \partial_s(\Pi_* v)_s) + (\partial_s \tau(s))^2 =
e^{-\tau(s)} g_J(\partial_s v_s, \partial_s v_s)$. -/
theorem sliceEnergy_cylProj_add_deriv_cylTau_sq [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationCylinder I M) (s : ℝ) :
    sliceEnergy α J (cylProj v) s + (deriv (cylTau v) s) ^ 2 =
      Real.exp (-cylTau v s) * sliceEnergy α J v s := by
  have hd_tau : HasDerivAt (cylTau v)
      ((∫ t in (0 : ℝ)..1,
        Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1 *
          deriv (fun u ↦ (v (u, (t : AddCircle (1 : ℝ)))).1) s) /
        loopExpMean (cylSlice v s)) s := by
    have heq : cylTau v = fun u ↦ Real.log (loopExpMean (cylSlice v u)) :=
      funext fun u ↦ cylTau_def v u
    rw [heq]
    exact (hasDerivAt_loopExpMean_cylSlice v s).log (loopExpMean_pos (cylSlice v s)).ne'
  have hint_eq : (∫ t in (0 : ℝ)..1,
      Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun u ↦ (v (u, (t : AddCircle (1 : ℝ)))).1) s) =
      Real.exp (cylTau v s) * deriv (cylTau v) s := by
    have hpos : loopExpMean (cylSlice v s) ≠ 0 := (loopExpMean_pos (cylSlice v s)).ne'
    rw [hd_tau.deriv, cylTau_def, Real.exp_log (loopExpMean_pos (cylSlice v s))]
    field_simp
  rw [cylProj_eq_translateCylinder, sliceEnergy_translateCylinder_eq hα hJ v
      (fun u ↦ -cylTau v u) (contDiff_cylTau v).neg s,
    hint_eq, cylTau_def, Real.exp_log (loopExpMean_pos (cylSlice v s)),
    Real.exp_neg, Real.exp_log (loopExpMean_pos (cylSlice v s))]
  have hneg_der : deriv (fun u ↦ -cylTau v u) s = -deriv (cylTau v) s :=
    ((contDiff_cylTau v).differentiable (by simp) s).hasDerivAt.neg.deriv
  rw [hneg_der]
  have hpos : loopExpMean (cylSlice v s) ≠ 0 := (loopExpMean_pos (cylSlice v s)).ne'
  field_simp
  ring

/-- Slice energy formula for an $s$-dependent vertical translation $\rho_* v$ of a cylinder $v$
with normalized slices $v_s \in \overline{\mathcal{L}}$:
$g_J(\partial_s(\rho_* v)_s, \partial_s(\rho_* v)_s) =
e^{\rho(s)} (g_J(\partial_s v_s, \partial_s v_s) + (\partial_s \rho(s))^2)$. -/
theorem sliceEnergy_translateCylinder_of_forall_isNormalizedLoop [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {v : SymplectizationCylinder I M}
    (hv : ∀ s, IsNormalizedLoop (cylSlice v s)) (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (s : ℝ) :
    sliceEnergy α J (translateCylinder v ρ hρ) s =
      Real.exp (ρ s) * (sliceEnergy α J v s + (deriv ρ s) ^ 2) := by
  have hint_zero : (∫ t in (0 : ℝ)..1,
      Real.exp (v (s, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun u ↦ (v (u, (t : AddCircle (1 : ℝ)))).1) s) = 0 := by
    have hconst : (fun u ↦ loopExpMean (cylSlice v u)) = fun _ ↦ (1 : ℝ) :=
      funext fun u ↦ (isNormalizedLoop_iff _).mp (hv u)
    have hd0 : HasDerivAt (fun u ↦ loopExpMean (cylSlice v u)) 0 s := by
      rw [hconst]; exact hasDerivAt_const s 1
    exact (hasDerivAt_loopExpMean_cylSlice v s).unique hd0
  rw [sliceEnergy_translateCylinder_eq hα hJ v ρ hρ s, hint_zero,
    (isNormalizedLoop_iff _).mp (hv s)]
  ring

end TranslationCovariance

end Papers.arxiv_2206_06735
