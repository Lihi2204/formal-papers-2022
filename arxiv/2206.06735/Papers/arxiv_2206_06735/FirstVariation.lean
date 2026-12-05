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

public import Papers.arxiv_2206_06735.GradientFlow

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy

/-!
# First Variation and `L²`-Gradient Identity for `A_θ`

Section 2 (lines 237–269, 320–346) of Urs Frauenfelder's *V-shaped action functional with delay*
(`arXiv:2206.06735v1`):

1. **First variation of $\mathcal{A}_\theta$ (`\eqref{diff}`)**:
   `firstVariationActionTheta`, `firstVariationActionTheta_eq_integral`,
   `hasDerivAt_symplectizationAreaIntegral_cylSlice`, and `hasDerivAt_actionTheta_cylSlice`.
2. **$L^2$-gradient characterization (`\eqref{grad}`) and energy dissipation**:
   `firstVariationActionTheta_eq_l2Metric_actionThetaGrad`, `l2Metric_gradient_unique`,
   `l2Metric_eq_firstVariationActionTheta_iff`,
   `hasDerivAt_actionTheta_cylSlice_eq_neg_l2Metric_grad`,
   `hasDerivAt_actionOne_cylSlice_of_isVShapedDelayGradientFlow`, and
   `antitone_actionOne_of_isVShapedDelayGradientFlow`.

## Main declarations

- `Papers.arxiv_2206_06735.firstVariationActionTheta`,
  `Papers.arxiv_2206_06735.firstVariationActionTheta_eq_integral`,
  `Papers.arxiv_2206_06735.hasDerivAt_symplectizationAreaIntegral_cylSlice`,
  `Papers.arxiv_2206_06735.hasDerivAt_actionTheta_cylSlice`.
- `Papers.arxiv_2206_06735.firstVariationActionTheta_eq_l2Metric_actionThetaGrad`,
  `Papers.arxiv_2206_06735.l2Metric_gradient_unique`,
  `Papers.arxiv_2206_06735.l2Metric_eq_firstVariationActionTheta_iff`,
  `Papers.arxiv_2206_06735.hasDerivAt_actionOne_cylSlice_of_isVShapedDelayGradientFlow`,
  `Papers.arxiv_2206_06735.antitone_actionOne_of_isVShapedDelayGradientFlow`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`, Section 2):
  - Lines 245–269 (`\eqref{diff}`): `firstVariationActionTheta`,
    `firstVariationActionTheta_eq_integral`, `hasDerivAt_symplectizationAreaIntegral_cylSlice`,
    `hasDerivAt_actionTheta_cylSlice`.
  - Lines 320–346 (`\eqref{grad}`): `firstVariationActionTheta_eq_l2Metric_actionThetaGrad`,
    `l2Metric_gradient_unique`, `l2Metric_eq_firstVariationActionTheta_iff`,
    `hasDerivAt_actionTheta_cylSlice_eq_neg_l2Metric_grad`,
    `hasDerivAt_actionOne_cylSlice_of_isVShapedDelayGradientFlow`,
    `antitone_actionOne_of_isVShapedDelayGradientFlow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2206_06735

section FirstVariation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The first variation functional $d\mathcal{A}_\theta(v)\widehat{v}$ of $\mathcal{A}_\theta$
along a loop tangent vector $\widehat{v} \in T_v \mathcal{L}$. -/
def firstVariationActionTheta (α : SmoothForm I M ℝ 1) (θ : ℝ) (v : SymplectizationLoop I M)
    (ξ : LoopTangentVector I v) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    ((SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
      (loopVelocity v (t : AddCircle (1 : ℝ))) (ξ (t : AddCircle (1 : ℝ))) +
      tauTheta θ v (t : AddCircle (1 : ℝ)) *
        Real.exp (v (t : AddCircle (1 : ℝ))).1 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
            (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
              (ξ (t : AddCircle (1 : ℝ)))).1)

theorem firstVariationActionTheta_def (α : SmoothForm I M ℝ 1) (θ : ℝ)
    (v : SymplectizationLoop I M) (ξ : LoopTangentVector I v) :
    firstVariationActionTheta α θ v ξ =
      ∫ t in (0 : ℝ)..1,
        ((SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (loopVelocity v (t : AddCircle (1 : ℝ))) (ξ (t : AddCircle (1 : ℝ))) +
          tauTheta θ v (t : AddCircle (1 : ℝ)) *
            Real.exp (v (t : AddCircle (1 : ℝ))).1 *
              NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
                (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
                  (ξ (t : AddCircle (1 : ℝ)))).1) :=
  (rfl)

/-- Congruence of `firstVariationActionTheta` under loop equality. -/
theorem firstVariationActionTheta_congr (α : SmoothForm I M ℝ 1) (θ : ℝ)
    {v₁ v₂ : SymplectizationLoop I M} (hv : v₁ = v₂) {ξ₁ : LoopTangentVector I v₁}
    {ξ₂ : LoopTangentVector I v₂} (hξ : hv ▸ ξ₁ = ξ₂) :
    firstVariationActionTheta α θ v₁ ξ₁ = firstVariationActionTheta α θ v₂ ξ₂ := by
  cases hv
  cases hξ
  rfl

/-- On a finite-dimensional contact manifold, the first variation equals
$\int_0^1 \omega(\partial_t v - \tau_\theta(v, t) R(v), \widehat{v})\,dt$. -/
theorem firstVariationActionTheta_eq_integral [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (θ : ℝ) (v : SymplectizationLoop I M)
    (ξ : LoopTangentVector I v) :
    firstVariationActionTheta α θ v ξ =
      ∫ t in (0 : ℝ)..1,
        (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (loopVelocity v (t : AddCircle (1 : ℝ)) -
            tauTheta θ v (t : AddCircle (1 : ℝ)) •
              SmoothForm.symplectizationReebField α (v (t : AddCircle (1 : ℝ))))
          (ξ (t : AddCircle (1 : ℝ))) := by
  rw [firstVariationActionTheta_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sub_eq_add_neg, SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_smul_left, smul_eq_mul, hα.eval₂_symplectizationForm_reeb_left]
  ring

private lemma continuous_firstVariation_term1 (α : SmoothForm I M ℝ 1)
    (v : SymplectizationLoop I M) (ξ : LoopTangentVector I v) :
    Continuous fun t : AddCircle (1 : ℝ) ↦
      (SmoothForm.symplectizationForm α).eval₂ (v t) (loopVelocity v t) (ξ t) := by
  have hω : IsSmoothForm (𝓘(ℝ).prod I) 0 (SmoothForm.symplectizationForm α).1 :=
    (SmoothForm.symplectizationForm α).isSmoothForm.of_le bot_le
  rw [continuous_iff_continuousAt]
  intro t₀
  simp_rw [SmoothBundleForm.eval₂_apply]
  exact hω.tendsto_apply (l := nhds t₀) (x := fun t ↦ v t) (x₀ := v t₀)
    (v := fun t i ↦ ![loopVelocity v t, ξ t] i) (v₀ := ![loopVelocity v t₀, ξ t₀])
    v.contMDiff.continuous.continuousAt
    (fun j ↦ by
      fin_cases j
      · exact (loopVelocity v).contMDiff_toFun.continuous.continuousAt
      · exact ξ.contMDiff_toFun.continuous.continuousAt)

private lemma continuous_firstVariation_term2 (θ : ℝ) (v : SymplectizationLoop I M)
    (ξ : LoopTangentVector I v) :
    Continuous fun t : AddCircle (1 : ℝ) ↦
      tauTheta θ v t * Real.exp (v t).1 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (v t).1
          (Manifold.tangentSpaceProdEquiv (v t) (ξ t)).1 := by
  have h1 : Continuous (fun t ↦ tauTheta θ v t * Real.exp (v t).1) :=
    (contMDiff_tauTheta θ v).continuous.mul (Real.continuous_exp.comp v.contMDiff.fst.continuous)
  have hξ_prod : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I).tangent ∞
      (fun t ↦ TotalSpace.mk' (ℝ × E) (v t) (ξ t)) := ξ.contMDiff_toFun
  have hfst_tan : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun t ↦ (⟨(v t).1, (Manifold.tangentSpaceProdEquiv (v t) (ξ t)).1⟩ :
        TangentBundle 𝓘(ℝ) ℝ)) :=
    (contMDiff_equivTangentBundleProd.comp hξ_prod).fst.congr fun t ↦ by
      simp [equivTangentBundleProd, Manifold.tangentSpaceProdEquiv_apply]
  have h2 : Continuous fun t : AddCircle (1 : ℝ) ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (v t).1
        (Manifold.tangentSpaceProdEquiv (v t) (ξ t)).1 :=
    ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp hfst_tan).continuous
  exact h1.mul h2

private lemma intervalIntegrable_firstVariation_term1 (α : SmoothForm I M ℝ 1)
    (v : SymplectizationLoop I M) (ξ : LoopTangentVector I v) :
    IntervalIntegrable (fun t : ℝ ↦
      (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
        (loopVelocity v (t : AddCircle (1 : ℝ))) (ξ (t : AddCircle (1 : ℝ)))) volume 0 1 :=
  ((continuous_firstVariation_term1 α v ξ).comp
    (AddCircle.contMDiff_coe (1 : ℝ) 0).continuous).intervalIntegrable 0 1

private lemma intervalIntegrable_firstVariation_term2 (θ : ℝ) (v : SymplectizationLoop I M)
    (ξ : LoopTangentVector I v) :
    IntervalIntegrable (fun t : ℝ ↦
      tauTheta θ v (t : AddCircle (1 : ℝ)) * Real.exp (v (t : AddCircle (1 : ℝ))).1 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
          (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
            (ξ (t : AddCircle (1 : ℝ)))).1) volume 0 1 :=
  ((continuous_firstVariation_term2 θ v ξ).comp
    (AddCircle.contMDiff_coe (1 : ℝ) 0).continuous).intervalIntegrable 0 1

/-- Linearity of `firstVariationActionTheta`: additivity in the variation vector field. -/
theorem firstVariationActionTheta_add (α : SmoothForm I M ℝ 1) (θ : ℝ)
    (v : SymplectizationLoop I M) (ξ₁ ξ₂ : LoopTangentVector I v) :
    firstVariationActionTheta α θ v (ξ₁ + ξ₂) =
      firstVariationActionTheta α θ v ξ₁ + firstVariationActionTheta α θ v ξ₂ := by
  simp only [firstVariationActionTheta_def]
  have hsplit (ξ : LoopTangentVector I v) :
      (∫ t in (0 : ℝ)..1,
        ((SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (loopVelocity v (t : AddCircle (1 : ℝ))) (ξ (t : AddCircle (1 : ℝ))) +
          tauTheta θ v (t : AddCircle (1 : ℝ)) * Real.exp (v (t : AddCircle (1 : ℝ))).1 *
            NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
              (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
                (ξ (t : AddCircle (1 : ℝ)))).1)) =
      (∫ t in (0 : ℝ)..1,
        (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (loopVelocity v (t : AddCircle (1 : ℝ))) (ξ (t : AddCircle (1 : ℝ)))) +
      (∫ t in (0 : ℝ)..1,
        tauTheta θ v (t : AddCircle (1 : ℝ)) * Real.exp (v (t : AddCircle (1 : ℝ))).1 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
            (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
              (ξ (t : AddCircle (1 : ℝ)))).1) :=
    intervalIntegral.integral_add (intervalIntegrable_firstVariation_term1 α v ξ)
      (intervalIntegrable_firstVariation_term2 θ v ξ)
  rw [hsplit (ξ₁ + ξ₂), hsplit ξ₁, hsplit ξ₂]
  have h1 : (∫ t in (0 : ℝ)..1,
      (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
        (loopVelocity v (t : AddCircle (1 : ℝ))) ((ξ₁ + ξ₂) (t : AddCircle (1 : ℝ)))) =
      (∫ t in (0 : ℝ)..1,
        (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (loopVelocity v (t : AddCircle (1 : ℝ))) (ξ₁ (t : AddCircle (1 : ℝ)))) +
      (∫ t in (0 : ℝ)..1,
        (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (loopVelocity v (t : AddCircle (1 : ℝ))) (ξ₂ (t : AddCircle (1 : ℝ)))) := by
    simp_rw [LoopTangentVector.coe_add, SmoothBundleForm.eval₂_add_right]
    exact intervalIntegral.integral_add (intervalIntegrable_firstVariation_term1 α v ξ₁)
      (intervalIntegrable_firstVariation_term1 α v ξ₂)
  have h2 : (∫ t in (0 : ℝ)..1,
      tauTheta θ v (t : AddCircle (1 : ℝ)) * Real.exp (v (t : AddCircle (1 : ℝ))).1 *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
          (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
            ((ξ₁ + ξ₂) (t : AddCircle (1 : ℝ)))).1) =
      (∫ t in (0 : ℝ)..1,
        tauTheta θ v (t : AddCircle (1 : ℝ)) * Real.exp (v (t : AddCircle (1 : ℝ))).1 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
            (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
              (ξ₁ (t : AddCircle (1 : ℝ)))).1) +
      (∫ t in (0 : ℝ)..1,
        tauTheta θ v (t : AddCircle (1 : ℝ)) * Real.exp (v (t : AddCircle (1 : ℝ))).1 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
            (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
              (ξ₂ (t : AddCircle (1 : ℝ)))).1) := by
    have heq : (fun t : ℝ ↦
        tauTheta θ v (t : AddCircle (1 : ℝ)) * Real.exp (v (t : AddCircle (1 : ℝ))).1 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
            (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
              ((ξ₁ + ξ₂) (t : AddCircle (1 : ℝ)))).1) =
        fun t : ℝ ↦
          tauTheta θ v (t : AddCircle (1 : ℝ)) * Real.exp (v (t : AddCircle (1 : ℝ))).1 *
            NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
              (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
                (ξ₁ (t : AddCircle (1 : ℝ)))).1 +
          tauTheta θ v (t : AddCircle (1 : ℝ)) * Real.exp (v (t : AddCircle (1 : ℝ))).1 *
            NormedSpace.fromTangentSpace (𝕜 := ℝ) (v (t : AddCircle (1 : ℝ))).1
              (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
                (ξ₂ (t : AddCircle (1 : ℝ)))).1 := by
      funext t
      simp only [LoopTangentVector.coe_add, map_add, Prod.fst_add]
      ring
    rw [heq]
    exact intervalIntegral.integral_add (intervalIntegrable_firstVariation_term2 θ v ξ₁)
      (intervalIntegrable_firstVariation_term2 θ v ξ₂)
  rw [h1, h2]; ring

/-- Linearity of `firstVariationActionTheta`: homogeneity in the variation vector field. -/
theorem firstVariationActionTheta_smul (α : SmoothForm I M ℝ 1) (θ : ℝ)
    (v : SymplectizationLoop I M) (c : ℝ) (ξ : LoopTangentVector I v) :
    firstVariationActionTheta α θ v (c • ξ) = c * firstVariationActionTheta α θ v ξ := by
  simp only [firstVariationActionTheta_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [LoopTangentVector.coe_smul, SmoothBundleForm.eval₂_smul_right, map_smul,
    Prod.smul_fst]
  ring

omit [IsManifold I ∞ M] in
private lemma contMDiff_cylinder_lift (w : SymplectizationCylinder I M) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
  have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((AddCircle.contMDiff_coe (1 : ℝ) ∞).comp contMDiff_snd)
  exact w.contMDiff.comp hmap

omit [IsManifold I ∞ M] in
private lemma mfderiv_cylinder_lift_one_zero (w : SymplectizationCylinder I M) (s t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
        (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) (s, t) ((1 : ℝ), (0 : ℝ)) =
      cylPartialS w s (t : AddCircle (1 : ℝ)) := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
      (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) (s, t) :=
    ((contMDiff_cylinder_lift w) (s, t)).mdifferentiableAt (by simp)
  rw [← TauCeti.Manifold.curveVelocity_eq_mfderiv_fst
    (f := fun s' t' ↦ w (s', (t' : AddCircle (1 : ℝ)))) hdiff,
    cylPartialS_eq_curveVelocity]

private lemma mfderiv_cylinder_lift_zero_one (w : SymplectizationCylinder I M) (s t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
        (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) (s, t) ((0 : ℝ), (1 : ℝ)) =
      cylPartialT w s (t : AddCircle (1 : ℝ)) := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
      (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) (s, t) :=
    ((contMDiff_cylinder_lift w) (s, t)).mdifferentiableAt (by simp)
  rw [← TauCeti.Manifold.curveVelocity_eq_mfderiv_snd
    (f := fun s' t' ↦ w (s', (t' : AddCircle (1 : ℝ)))) hdiff,
    cylPartialT_eq_loopVelocity, loopVelocity_coe_eq_curveVelocity]
  have hslice : (fun t' : ℝ ↦ w (s, (t' : AddCircle (1 : ℝ)))) =
      fun t' : ℝ ↦ (cylSlice w s) (t' : AddCircle (1 : ℝ)) :=
    funext fun t' ↦ (cylSlice_apply w s (t' : AddCircle (1 : ℝ))).symm
  rw [hslice, loopLift_def]

/-- Exact derivative of the symplectization area integral along a smooth cylinder:
$\frac{d}{ds} \int_{S^1} w_s^* \lambda =
\int_0^1 \omega(\partial_s w(s, t), \partial_t w(s, t))\,dt$. -/
theorem hasDerivAt_symplectizationAreaIntegral_cylSlice (α : SmoothForm I M ℝ 1)
    (w : SymplectizationCylinder I M) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ symplectizationAreaIntegral α (cylSlice w s))
      (∫ t in (0 : ℝ)..1,
        (SmoothForm.symplectizationForm α).eval₂ (w (s₀, (t : AddCircle (1 : ℝ))))
          (cylPartialS w s₀ (t : AddCircle (1 : ℝ)))
          (loopVelocity (cylSlice w s₀) (t : AddCircle (1 : ℝ)))) s₀ := by
  let u : ℝ × ℝ → ℝ × M := fun p ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) 2 u :=
    (contMDiff_cylinder_lift w).of_le (by norm_num)
  let F : ℝ → ℝ → ℝ := fun s t ↦
    (SmoothForm.symplectizationForm α).eval₂ (w (s, (t : AddCircle (1 : ℝ))))
      (cylPartialS w s (t : AddCircle (1 : ℝ)))
      (loopVelocity (cylSlice w s) (t : AddCircle (1 : ℝ)))
  have hrect (s : ℝ) :
      symplectizationAreaIntegral α (cylSlice w s) -
          symplectizationAreaIntegral α (cylSlice w s₀) =
        ∫ s' in s₀..s, ∫ t in (0 : ℝ)..1, F s' t := by
    have hstokes := TauCeti.rectangleIntegral_mextDeriv (α := α.symplectization.1)
      (α.symplectization.isSmoothForm.of_le (by simp)) hu (s₀, 0) (s, 1)
    have hside :
        TauCeti.pathIntegral α.symplectization.1 (fun x ↦ u (x, 1)) s₀ s =
          TauCeti.pathIntegral α.symplectization.1 (fun x ↦ u (x, 0)) s₀ s := by
      congr 1; funext x
      have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        simp [AddCircle.coe_period]
      simp [u, h10]
    have hsl (s' : ℝ) :
        TauCeti.pathIntegral α.symplectization.1 (fun t ↦ u (s', t)) 0 1 =
          symplectizationAreaIntegral α (cylSlice w s') := by
      rw [symplectizationAreaIntegral_eq_pathIntegral, loopLift_def]
      congr 1; funext t; simp [u]
    rw [hside, sub_self, sub_zero, hsl s, hsl s₀] at hstokes
    rw [← hstokes, TauCeti.rectangleIntegral_eq]
    refine intervalIntegral.integral_congr fun s' _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← mextDerivₗ_apply (I := 𝓘(ℝ).prod I) (k := 1), ← SmoothForm.symplectizationForm_def]
    change (SmoothForm.symplectizationForm α).1 (u (s', t))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) u (s', t) (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) u (s', t) (0, 1)] = F s' t
    rw [mfderiv_cylinder_lift_one_zero, mfderiv_cylinder_lift_zero_one]
    have hF_eq : F s' t =
        (SmoothForm.symplectizationForm α).eval₂ (w (s', (t : AddCircle (1 : ℝ))))
          (cylPartialS w s' (t : AddCircle (1 : ℝ)))
          (cylPartialT w s' (t : AddCircle (1 : ℝ))) := by
      dsimp only [F]
      rw [← cylPartialT_eq_loopVelocity]
    dsimp only [u]
    rw [hF_eq, SmoothBundleForm.eval₂_apply]
  have hF_cont : Continuous (fun s ↦ ∫ t in (0 : ℝ)..1, F s t) := by
    have hcont_t : Continuous (fun q : ℝ × AddCircle (1 : ℝ) ↦
        (SmoothForm.symplectizationForm α).eval₂ (w q) (cylPartialS w q.1 q.2)
          (cylPartialT w q.1 q.2)) := by
      have hω : IsSmoothForm (𝓘(ℝ).prod I) 0 (SmoothForm.symplectizationForm α).1 :=
        (SmoothForm.symplectizationForm α).isSmoothForm.of_le bot_le
      have hds := contMDiff_cylPartialS w
      have hdt := contMDiff_cylPartialT w
      rw [continuous_iff_continuousAt]
      intro q₀
      simp_rw [SmoothBundleForm.eval₂_apply]
      exact hω.tendsto_apply (l := nhds q₀) (x := fun q ↦ w q) (x₀ := w q₀)
        (v := fun q i ↦ ![cylPartialS w q.1 q.2, cylPartialT w q.1 q.2] i)
        (v₀ := ![cylPartialS w q₀.1 q₀.2, cylPartialT w q₀.1 q₀.2])
        w.contMDiff.continuous.continuousAt
        (fun j ↦ by
          fin_cases j
          · exact hds.continuous.continuousAt
          · exact hdt.continuous.continuousAt)
    have hFc : Continuous (Function.uncurry fun s t ↦ F s t) := by
      have heq : (Function.uncurry fun s t ↦ F s t) = fun p : ℝ × ℝ ↦
          (SmoothForm.symplectizationForm α).eval₂ (w (p.1, (p.2 : AddCircle (1 : ℝ))))
            (cylPartialS w p.1 (p.2 : AddCircle (1 : ℝ)))
            (cylPartialT w p.1 (p.2 : AddCircle (1 : ℝ))) := by
        funext ⟨s, t⟩
        dsimp only [Function.uncurry_apply_pair, F]
        rw [cylPartialT_eq_loopVelocity]
      rw [heq]
      exact hcont_t.comp (continuous_fst.prodMk
        ((AddCircle.contMDiff_coe (1 : ℝ) 0).continuous.comp continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hFc 0 1
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hF_cont.intervalIntegrable s₀ s₀) (hF_cont.stronglyMeasurableAtFilter _ _)
    hF_cont.continuousAt
  have hconst := (hasDerivAt_const s₀ (symplectizationAreaIntegral α (cylSlice w s₀))).add hd
  simp only [zero_add] at hconst
  refine hconst.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply]
  linarith [hrect s]

omit [IsManifold I ∞ M] in
private lemma deriv_fst_cylSlice_eq (w : SymplectizationCylinder I M) (s₀ t : ℝ) :
    deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀ =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (w (s₀, (t : AddCircle (1 : ℝ)))).1
        (Manifold.tangentSpaceProdEquiv (w (s₀, (t : AddCircle (1 : ℝ))))
          (cylPartialS w s₀ (t : AddCircle (1 : ℝ)))).1 := by
  let γ : ℝ → ℝ × M := fun s ↦ w (s, (t : AddCircle (1 : ℝ)))
  have hγ : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) γ s₀ := by
    have hmap : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (fun s : ℝ ↦ (s, (t : AddCircle (1 : ℝ)))) :=
      contMDiff_id.prodMk contMDiff_const
    exact ((w.contMDiff.comp hmap) s₀).mdifferentiableAt (by simp)
  have hfst := hγ.mfderiv_fst_apply (1 : ℝ)
  have hvel : mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) γ s₀ (1 : ℝ) =
      cylPartialS w s₀ (t : AddCircle (1 : ℝ)) := by
    rw [cylPartialS_eq_curveVelocity, Manifold.curveVelocity_apply]
  have hderiv : deriv (fun s ↦ (γ s).1) s₀ =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ s₀).1
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s ↦ (γ s).1) s₀ (1 : ℝ)) := by
    rw [← TauCeti.Manifold.curveVelocity_eq_deriv, TauCeti.Manifold.curveVelocity_apply]
    rfl
  rw [hfst] at hderiv
  rw [hderiv, hvel, Manifold.tangentSpaceProdEquiv_apply]

/-- Differentiation of the slicewise action functional along any smooth cylinder:
$\frac{d}{ds} \mathcal{A}_\theta(w_s) = d\mathcal{A}_\theta(w_s)(\partial_s w_s)$. -/
theorem hasDerivAt_actionTheta_cylSlice (α : SmoothForm I M ℝ 1) (θ : ℝ)
    (w : SymplectizationCylinder I M) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ actionTheta α θ (cylSlice w s))
      (firstVariationActionTheta α θ (cylSlice w s₀) (cylPartialSField w s₀)) s₀ := by
  have hr_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (w (p.1, (p.2 : AddCircle (1 : ℝ)))).1) := by
    rw [← contMDiff_iff_contDiff]
    exact (contMDiff_cylinder_lift w).fst
  have hcont_fderiv {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
      Continuous (fun t : ℝ ↦ fderiv ℝ (fun x ↦ g (x, t)) s₀) := by
    have heq : (fun t : ℝ ↦ fderiv ℝ (fun x ↦ g (x, t)) s₀) =
        fun t : ℝ ↦ (fderiv ℝ g (s₀, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
      funext t
      exact ((hg.differentiable one_ne_zero (s₀, t)).hasFDerivAt.comp s₀
        ((hasFDerivAt_id s₀).prodMk (hasFDerivAt_const t s₀))).fderiv
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
      ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
  have hexp_smooth : ContDiff ℝ 1
      (fun p : ℝ × ℝ ↦ Real.exp (w (p.1, (p.2 : AddCircle (1 : ℝ)))).1) :=
    (Real.contDiff_exp.comp hr_smooth).of_le (by norm_num)
  have hf1 := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s t ↦ Real.exp (w (s, (t : AddCircle (1 : ℝ)))).1) (x₀ := s₀) (u := Set.univ)
    Filter.univ_mem (a := (0 : ℝ)) (b := (1 : ℝ)) hexp_smooth.contDiffOn
  have hd_mean : HasDerivAt (fun s ↦ loopExpMean (cylSlice w s))
      (∫ t in (0 : ℝ)..1,
        Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
          deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) s₀ := by
    have hd1 := hf1.hasDerivAt
    have heq1 : (fun s ↦ ∫ t in (0 : ℝ)..1, Real.exp (w (s, (t : AddCircle (1 : ℝ)))).1) =
        fun s ↦ loopExpMean (cylSlice w s) := by
      funext s; simp [loopExpMean_def]
    rw [heq1] at hd1
    refine hd1.congr_deriv ?_
    rw [ContinuousLinearMap.intervalIntegral_apply
      ((hcont_fderiv hexp_smooth).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [fderiv_apply_one_eq_deriv]
    have hdt : HasDerivAt (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1)
        (deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) s₀ :=
      ((hr_smooth.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable
        (by simp) s₀).hasDerivAt
    exact (hdt.exp).deriv
  have hd_term2 : HasDerivAt (fun s ↦ θ * vShapedFunction (loopExpMean (cylSlice w s)))
      (θ * Real.log (loopExpMean (cylSlice w s₀)) *
        ∫ t in (0 : ℝ)..1,
          Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
            deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) s₀ := by
    have hcomp := (hasDerivAt_vShapedFunction (loopExpMean_pos (cylSlice w s₀))).comp s₀ hd_mean
    simpa only [Function.comp_def, mul_assoc] using hcomp.const_mul θ
  have hv_smooth : ContDiff ℝ 1
      (fun p : ℝ × ℝ ↦ vShapedFunction (Real.exp (w (p.1, (p.2 : AddCircle (1 : ℝ)))).1)) :=
    (contDiff_vShapedFunction_exp.comp hr_smooth).of_le (by norm_num)
  have hf3 := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s t ↦ vShapedFunction (Real.exp (w (s, (t : AddCircle (1 : ℝ)))).1))
    (x₀ := s₀) (u := Set.univ) Filter.univ_mem (a := (0 : ℝ)) (b := (1 : ℝ)) hv_smooth.contDiffOn
  have hd_term3 : HasDerivAt
      (fun s ↦ (1 - θ) * ∫ t in (0 : ℝ)..1,
        vShapedFunction (Real.exp (w (s, (t : AddCircle (1 : ℝ)))).1))
      ((1 - θ) * ∫ t in (0 : ℝ)..1,
        (w (s₀, (t : AddCircle (1 : ℝ)))).1 * Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
          deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) s₀ := by
    have hd3 := hf3.hasDerivAt.const_mul (1 - θ)
    refine hd3.congr_deriv ?_
    rw [ContinuousLinearMap.intervalIntegral_apply
      ((hcont_fderiv hv_smooth).intervalIntegrable 0 1)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [fderiv_apply_one_eq_deriv]
    have hdt : HasDerivAt (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1)
        (deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) s₀ :=
      ((hr_smooth.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable
        (by simp) s₀).hasDerivAt
    have hcomp := (hasDerivAt_vShapedFunction
      (Real.exp_pos (w (s₀, (t : AddCircle (1 : ℝ)))).1)).comp s₀ (hdt.exp)
    rw [Real.log_exp] at hcomp
    change deriv (vShapedFunction ∘ fun x ↦ Real.exp (w (x, (t : AddCircle (1 : ℝ)))).1) s₀ = _
    rw [hcomp.deriv]
    ring
  have hd_term1 := (hasDerivAt_symplectizationAreaIntegral_cylSlice α w s₀).neg
  have hact : (fun s ↦ actionTheta α θ (cylSlice w s)) =
      ((-fun s ↦ symplectizationAreaIntegral α (cylSlice w s)) +
        fun s ↦ θ * vShapedFunction (loopExpMean (cylSlice w s))) +
        fun s ↦ (1 - θ) * ∫ t in (0 : ℝ)..1,
          vShapedFunction (Real.exp (w (s, (t : AddCircle (1 : ℝ)))).1) := by
    funext s
    dsimp only [Pi.add_apply, Pi.neg_apply]
    rw [actionTheta_def]
    simp only [cylSlice_apply]
  rw [hact]
  convert (hd_term1.add hd_term2).add hd_term3 using 1
  rw [firstVariationActionTheta_def]
  have hint1 := intervalIntegrable_firstVariation_term1 α (cylSlice w s₀) (cylPartialSField w s₀)
  have hint2 := intervalIntegrable_firstVariation_term2 θ (cylSlice w s₀) (cylPartialSField w s₀)
  have hderiv_cont : Continuous
      (fun t : ℝ ↦ deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) :=
    ((hcont_fderiv (hr_smooth.of_le (by norm_num))).clm_apply continuous_const).congr fun t ↦ by
      rw [fderiv_apply_one_eq_deriv]
  have hr_slice_cont : Continuous (fun t : ℝ ↦ (w (s₀, (t : AddCircle (1 : ℝ)))).1) :=
    (hr_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hint_e : IntervalIntegrable (fun t : ℝ ↦
      Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) volume 0 1 :=
    ((Real.continuous_exp.comp hr_slice_cont).mul hderiv_cont).intervalIntegrable 0 1
  have hint_re : IntervalIntegrable (fun t : ℝ ↦
      (w (s₀, (t : AddCircle (1 : ℝ)))).1 * Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) volume 0 1 :=
    ((hr_slice_cont.mul (Real.continuous_exp.comp hr_slice_cont)).mul
      hderiv_cont).intervalIntegrable 0 1
  rw [add_assoc, intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint_e.const_mul _) (hint_re.const_mul _)]
  congr 1
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [SmoothBundleForm.eval₂_swap]
    have hp : w (s₀, (t : AddCircle (1 : ℝ))) = cylSlice w s₀ (t : AddCircle (1 : ℝ)) :=
      (cylSlice_apply w s₀ (t : AddCircle (1 : ℝ))).symm
    revert hp
    generalize w (s₀, (t : AddCircle (1 : ℝ))) = p
    rintro rfl
    rw [cylPartialSField_apply]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hfst :
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (cylSlice w s₀ (t : AddCircle (1 : ℝ))).1
          (Manifold.tangentSpaceProdEquiv (cylSlice w s₀ (t : AddCircle (1 : ℝ)))
            (cylPartialSField w s₀ (t : AddCircle (1 : ℝ)))).1 =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (w (s₀, (t : AddCircle (1 : ℝ)))).1
          (Manifold.tangentSpaceProdEquiv (w (s₀, (t : AddCircle (1 : ℝ))))
            (cylPartialS w s₀ (t : AddCircle (1 : ℝ)))).1 := by
      have hp : w (s₀, (t : AddCircle (1 : ℝ))) = cylSlice w s₀ (t : AddCircle (1 : ℝ)) :=
        (cylSlice_apply w s₀ (t : AddCircle (1 : ℝ))).symm
      revert hp
      generalize w (s₀, (t : AddCircle (1 : ℝ))) = p
      rintro rfl
      rw [cylPartialSField_apply]
    rw [hfst, ← deriv_fst_cylSlice_eq w s₀ t]
    simp only [tauTheta_def, cylSlice_apply]
    ring

end FirstVariation

section GradientCharacterization

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The $L^2$-metric pairing with `actionThetaGrad` equals the first variation
$d\mathcal{A}_\theta(v)\widehat{v}$. -/
theorem firstVariationActionTheta_eq_l2Metric_actionThetaGrad {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (θ : ℝ) (v : SymplectizationLoop I M)
    (ξ : LoopTangentVector I v) :
    firstVariationActionTheta α θ v ξ =
      l2Metric α J v (actionThetaGrad α hα J θ v) ξ := by
  rw [firstVariationActionTheta_eq_integral hα, l2Metric_symm hα hJ, l2Metric_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [actionThetaGrad_apply, (J.freezeSmooth (t : AddCircle (1 : ℝ))).apply_apply,
    SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap]

/-- Uniqueness of the $L^2$-gradient on $T_v \mathcal{L}$ by positive definiteness of $g_J$. -/
theorem l2Metric_gradient_unique {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationLoop I M)
    {η₁ η₂ : LoopTangentVector I v} (h : ∀ ξ, l2Metric α J v η₁ ξ = l2Metric α J v η₂ ξ) :
    η₁ = η₂ := by
  have h0 : l2Metric α J v (η₁ - η₂) (η₁ - η₂) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ η₂, l2Metric_add_left, l2Metric_smul_left,
      h (η₁ + (-1 : ℝ) • η₂)]
    ring
  exact sub_eq_zero.mp ((l2Metric_self_eq_zero_iff hα hJ v (η₁ - η₂)).mp h0)

/-- Variational characterization of `actionThetaGrad α hα J θ v` as the unique $g_J$-gradient. -/
theorem l2Metric_eq_firstVariationActionTheta_iff {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (θ : ℝ) (v : SymplectizationLoop I M)
    (η : LoopTangentVector I v) :
    (∀ ξ, l2Metric α J v η ξ = firstVariationActionTheta α θ v ξ) ↔
      η = actionThetaGrad α hα J θ v := by
  refine ⟨fun h ↦ l2Metric_gradient_unique hα hJ v fun ξ ↦ ?_, fun h ξ ↦ ?_⟩
  · rw [h ξ, firstVariationActionTheta_eq_l2Metric_actionThetaGrad hα hJ θ v ξ]
  · rw [h, ← firstVariationActionTheta_eq_l2Metric_actionThetaGrad hα hJ θ v ξ]

/-- Along any gradient flow cylinder of $\mathcal{A}_\theta$, the slicewise action satisfies
$\frac{d}{ds} \mathcal{A}_\theta(w_s) = -g_J(\partial_s w_s, \partial_s w_s)$. -/
theorem hasDerivAt_actionTheta_cylSlice_eq_neg_l2Metric_grad {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {θ : ℝ} {w : SymplectizationCylinder I M}
    (hw : IsActionThetaGradientFlow α J θ w) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ actionTheta α θ (cylSlice w s)) (-sliceEnergy α J w s₀) s₀ := by
  have hd := hasDerivAt_actionTheta_cylSlice α θ w s₀
  have hflow := (isActionThetaGradientFlow_iff_add_actionThetaGrad hα J θ w).mp hw s₀
  have hgrad : actionThetaGrad α hα J θ (cylSlice w s₀) = -cylPartialSField w s₀ :=
    eq_neg_of_add_eq_zero_right hflow
  rw [firstVariationActionTheta_eq_l2Metric_actionThetaGrad hα hJ, hgrad, ← neg_one_smul ℝ,
    l2Metric_smul_left, ← sliceEnergy_def] at hd
  simpa using hd

/-- Specialization to $\theta = 1$: along any delay gradient flow cylinder of $\mathcal{A}_1$,
$\frac{d}{ds}\mathcal{A}_1(w_s) = -g_J(\partial_s w_s, \partial_s w_s)$. -/
theorem hasDerivAt_actionOne_cylSlice_of_isVShapedDelayGradientFlow {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ actionOne α (cylSlice w s)) (-sliceEnergy α J w s₀) s₀ := by
  have hfun : (fun s ↦ actionOne α (cylSlice w s)) = fun s ↦ actionTheta α 1 (cylSlice w s) :=
    funext fun s ↦ by rw [actionOne_eq, actionTheta_def]; simp
  rw [hfun]
  exact hasDerivAt_actionTheta_cylSlice_eq_neg_l2Metric_grad hα hJ
    ((isVShapedDelayGradientFlow_iff_isActionThetaGradientFlow_one α J w).mp hw) s₀

/-- Along a gradient flow cylinder of $\mathcal{A}_1$, $s \mapsto \mathcal{A}_1(w_s)$ is
antitone (monotone nonincreasing). -/
theorem antitone_actionOne_of_isVShapedDelayGradientFlow {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) :
    Antitone (fun s ↦ actionOne α (cylSlice w s)) := by
  refine antitone_of_deriv_nonpos
    (fun s ↦
      (hasDerivAt_actionOne_cylSlice_of_isVShapedDelayGradientFlow hα hJ hw s).differentiableAt)
    fun s ↦ ?_
  rw [(hasDerivAt_actionOne_cylSlice_of_isVShapedDelayGradientFlow hα hJ hw s).deriv]
  exact neg_nonpos.mpr (sliceEnergy_nonneg hα hJ w s)

/-- The slicewise derivative of $\mathcal{A}_1$ along a delay gradient flow is strictly negative
at every $s_0$ where $\partial_s w_{s_0} \neq 0$. -/
theorem deriv_actionOne_cylSlice_lt_zero_of_cylPartialS_ne_zero {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) {s₀ : ℝ} (hne : cylPartialSField w s₀ ≠ 0) :
    deriv (fun s ↦ actionOne α (cylSlice w s)) s₀ < 0 := by
  rw [(hasDerivAt_actionOne_cylSlice_of_isVShapedDelayGradientFlow hα hJ hw s₀).deriv,
    neg_lt_zero, sliceEnergy_def]
  exact lt_of_le_of_ne (l2Metric_self_nonneg hα hJ _ _) fun h0 ↦
    hne ((l2Metric_self_eq_zero_iff hα hJ _ _).mp h0.symm)

end GradientCharacterization

end Papers.arxiv_2206_06735
