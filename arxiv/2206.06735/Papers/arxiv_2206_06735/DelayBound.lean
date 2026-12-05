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

public import PaperLib.Analysis.Sobolev.CausalConvolution
public import Papers.arxiv_2206_06735.CriticalPoints

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.CompactOpen

/-!
# Delay Parameter ODE and Uniform Lower Bound (Lemma 2)

Section 3 (lines 374–451) of Urs Frauenfelder's *V-shaped action functional with delay*
(`arXiv:2206.06735v1`):

1. **Loop $1$-jet convergence**: `loopTangentLift` and continuity of `loopExpMean`,
   `symplectizationAreaIntegral`, and `actionOne` under uniform $C^1$ convergence of loops on $S^1$.
2. **Differential equations for $T(s) = \int_0^1 e^{r(s, t)}\,dt$ and $\tau(s) = \ln T(s)$
   (`\eqref{der}`)**:
   `hasDerivAt_loopExpMean_cylSlice_of_isVShapedDelayGradientFlow`
   ($\partial_s T(s) = 1 - \mathcal{A}_1(v_s) - T(s)$) and
   `hasDerivAt_cylTau_of_isVShapedDelayGradientFlow`
   ($\partial_s \tau(s) = \frac{1 - \mathcal{A}_1(v_s)}{e^{\tau(s)}} - 1$).
3. **Exponential upper bound (`\eqref{T}`) and Lemma 2**:
   `exp_cylTau_le_one_sub_actionOne_atTop` ($e^{\tau(s)} \le 1 - \mathcal{A}_1(v_+)$) and
   `deriv_cylTau_ge_of_isVShapedDelayGradientFlow`
   ($\partial_s \tau(s) \ge -\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_+)}
   > -1$).

## Main declarations

- `Papers.arxiv_2206_06735.loopTangentLift`,
  `Papers.arxiv_2206_06735.tendsto_loopExpMean_cylSlice`,
  `Papers.arxiv_2206_06735.tendsto_cylTau_cylSlice`,
  `Papers.arxiv_2206_06735.tendsto_symplectizationAreaIntegral`,
  `Papers.arxiv_2206_06735.tendsto_actionOne`.
- `Papers.arxiv_2206_06735.hasDerivAt_loopExpMean_cylSlice_of_isVShapedDelayGradientFlow`,
  `Papers.arxiv_2206_06735.hasDerivAt_cylTau_of_isVShapedDelayGradientFlow`.
- `Papers.arxiv_2206_06735.exp_cylTau_le_one_sub_actionOne_atTop`,
  `Papers.arxiv_2206_06735.deriv_cylTau_ge_of_isVShapedDelayGradientFlow`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`, Section 3):
  - Lines 381–399 (`\eqref{der}`):
    `hasDerivAt_loopExpMean_cylSlice_of_isVShapedDelayGradientFlow`,
    `hasDerivAt_cylTau_of_isVShapedDelayGradientFlow`.
  - Lines 409–445 (`\eqref{T}`): `exp_cylTau_le_one_sub_actionOne_atTop`.
  - Lines 121–126, 447–451 (Lemma 2 `\label{l2}`):
    `deriv_cylTau_ge_of_isVShapedDelayGradientFlow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2206_06735

section LoopJetConvergence

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The $1$-jet lift $t \mapsto (v(t), \partial_t v(t)) \in T(\mathbb{R} \times M)$ of a
symplectization loop as a continuous map on $S^1$. -/
def loopTangentLift (v : SymplectizationLoop I M) :
    C(AddCircle (1 : ℝ), TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) where
  toFun t := TotalSpace.mk' (ℝ × E) (v t) (loopVelocity v t)
  continuous_toFun := (loopVelocity v).contMDiff_toFun.continuous

@[simp, grind =]
theorem loopTangentLift_apply (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) :
    loopTangentLift v t = TotalSpace.mk' (ℝ × E) (v t) (loopVelocity v t) := (rfl)

private lemma continuous_tangentBundle_proj_fst :
    Continuous (fun z : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦ z.proj.1) :=
  continuous_fst.comp
    (contMDiff_proj (n := ∞) (IB := 𝓘(ℝ).prod I)
      (TangentSpace (𝓘(ℝ).prod I) : ℝ × M → Type _)).continuous

private lemma continuous_expMean_on_tangentMap :
    Continuous (fun γ : C(AddCircle (1 : ℝ), TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) ↦
      ∫ t in (0 : ℝ)..1, Real.exp (γ (t : AddCircle (1 : ℝ))).proj.1) := by
  let F : C(AddCircle (1 : ℝ), TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) → ℝ → ℝ :=
    fun γ t ↦ Real.exp (γ (t : AddCircle (1 : ℝ))).proj.1
  have hF : Continuous (Function.uncurry F) := by
    have hev : Continuous (fun p :
        C(AddCircle (1 : ℝ), TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) × ℝ ↦
        p.1 (p.2 : AddCircle (1 : ℝ))) :=
      Continuous.eval continuous_fst
        ((AddCircle.contMDiff_coe (1 : ℝ) 0).continuous.comp continuous_snd)
    exact Real.continuous_exp.comp (continuous_tangentBundle_proj_fst.comp hev)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF 0 1

/-- Convergence of `loopExpMean` along any filter under $C^1$ convergence of cylinder slices. -/
theorem tendsto_loopExpMean_cylSlice {α_f : Type*} {l : Filter α_f}
    {w : α_f → SymplectizationLoop I M} {v₀ : SymplectizationLoop I M}
    (hlim : Tendsto (fun s ↦ loopTangentLift (w s)) l (𝓝 (loopTangentLift v₀))) :
    Tendsto (fun s ↦ loopExpMean (w s)) l (𝓝 (loopExpMean v₀)) := by
  simp_rw [loopExpMean_def]
  exact continuous_expMean_on_tangentMap.continuousAt.tendsto.comp hlim

/-- Convergence of `cylTau` along any filter under $C^1$ convergence of cylinder slices. -/
theorem tendsto_cylTau_cylSlice {l : Filter ℝ} {w : SymplectizationCylinder I M}
    {v₀ : SymplectizationLoop I M}
    (hlim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) l (𝓝 (loopTangentLift v₀))) :
    Tendsto (cylTau w) l (𝓝 (Real.log (loopExpMean v₀))) := by
  have heq : cylTau w = fun s ↦ Real.log (loopExpMean (cylSlice w s)) :=
    funext fun s ↦ cylTau_def w s
  rw [heq]
  exact (Real.continuousAt_log (loopExpMean_pos v₀).ne').tendsto.comp
    (tendsto_loopExpMean_cylSlice hlim)

private lemma continuous_area_integrand_on_totalSpace (α : SmoothForm I M ℝ 1) :
    Continuous (fun z : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
      Real.exp z.proj.1 * α.1 z.proj.2 ![(Manifold.tangentSpaceProdEquiv z.proj z.2).2]) := by
  have hω : IsSmoothForm I 0 α.1 := α.isSmoothForm.of_le bot_le
  have hproj_M : ContMDiff (𝓘(ℝ).prod I).tangent I ∞
      (fun z : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦ z.proj.2) :=
    (contMDiff_proj (n := ∞) (IB := 𝓘(ℝ).prod I)
      (TangentSpace (𝓘(ℝ).prod I) : ℝ × M → Type _)).snd
  have htan_M : ContMDiff (𝓘(ℝ).prod I).tangent I.tangent ∞
      (fun z : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
        (⟨z.proj.2, (Manifold.tangentSpaceProdEquiv z.proj z.2).2⟩ : TangentBundle I M)) :=
    (contMDiff_equivTangentBundleProd.comp contMDiff_id).snd.congr fun z ↦ by
      simp [equivTangentBundleProd]
  have hα_cont : Continuous (fun z : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦
      α.1 z.proj.2 ![(Manifold.tangentSpaceProdEquiv z.proj z.2).2]) := by
    rw [continuous_iff_continuousAt]
    intro z₀
    exact hω.tendsto_apply (l := nhds z₀) (x := fun z ↦ z.proj.2) (x₀ := z₀.proj.2)
      (v := fun z i ↦ ![(Manifold.tangentSpaceProdEquiv z.proj z.2).2] i)
      (v₀ := ![(Manifold.tangentSpaceProdEquiv z₀.proj z₀.2).2])
      hproj_M.continuous.continuousAt
      (fun j ↦ by fin_cases j; exact htan_M.continuous.continuousAt)
  exact (Real.continuous_exp.comp continuous_tangentBundle_proj_fst).mul hα_cont

private lemma continuous_area_on_tangentMap (α : SmoothForm I M ℝ 1) :
    Continuous (fun γ : C(AddCircle (1 : ℝ), TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) ↦
      ∫ t in (0 : ℝ)..1,
        Real.exp (γ (t : AddCircle (1 : ℝ))).proj.1 *
          α.1 (γ (t : AddCircle (1 : ℝ))).proj.2
            ![(Manifold.tangentSpaceProdEquiv (γ (t : AddCircle (1 : ℝ))).proj
              (γ (t : AddCircle (1 : ℝ))).2).2]) := by
  let F : C(AddCircle (1 : ℝ), TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) → ℝ → ℝ := fun γ t ↦
    Real.exp (γ (t : AddCircle (1 : ℝ))).proj.1 *
      α.1 (γ (t : AddCircle (1 : ℝ))).proj.2
        ![(Manifold.tangentSpaceProdEquiv (γ (t : AddCircle (1 : ℝ))).proj
          (γ (t : AddCircle (1 : ℝ))).2).2]
  have hF : Continuous (Function.uncurry F) := by
    have hev : Continuous (fun p :
        C(AddCircle (1 : ℝ), TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) × ℝ ↦
        p.1 (p.2 : AddCircle (1 : ℝ))) :=
      Continuous.eval continuous_fst
        ((AddCircle.contMDiff_coe (1 : ℝ) 0).continuous.comp continuous_snd)
    exact (continuous_area_integrand_on_totalSpace α).comp hev
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF 0 1

private lemma symplectizationAreaIntegral_eq_tangentLift_integral (α : SmoothForm I M ℝ 1)
    (v : SymplectizationLoop I M) :
    symplectizationAreaIntegral α v =
      ∫ t in (0 : ℝ)..1,
        Real.exp (loopTangentLift v (t : AddCircle (1 : ℝ))).proj.1 *
          α.1 (loopTangentLift v (t : AddCircle (1 : ℝ))).proj.2
            ![(Manifold.tangentSpaceProdEquiv
              (loopTangentLift v (t : AddCircle (1 : ℝ))).proj
              (loopTangentLift v (t : AddCircle (1 : ℝ))).2).2] := by
  rw [symplectizationAreaIntegral_eq_integral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hvel : Manifold.curveVelocity I (fun u : ℝ ↦ (v (u : AddCircle (1 : ℝ))).2) t =
      (Manifold.tangentSpaceProdEquiv (v (t : AddCircle (1 : ℝ)))
        (loopVelocity v (t : AddCircle (1 : ℝ)))).2 := by
    have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (loopLift v) t :=
      ((contMDiff_loopLift v) t).mdifferentiableAt (by simp)
    rw [loopLift_def] at hdiff
    rw [Manifold.tangentSpaceProdEquiv_apply, loopVelocity_coe_eq_curveVelocity, loopLift_def,
      Manifold.curveVelocity_apply, Manifold.curveVelocity_apply]
    exact hdiff.mfderiv_snd_apply (1 : ℝ)
  rw [hvel]
  rfl

/-- Convergence of `symplectizationAreaIntegral` under $C^1$ convergence of loops. -/
theorem tendsto_symplectizationAreaIntegral {α_f : Type*} {l : Filter α_f}
    (α : SmoothForm I M ℝ 1) {w : α_f → SymplectizationLoop I M} {v₀ : SymplectizationLoop I M}
    (hlim : Tendsto (fun s ↦ loopTangentLift (w s)) l (𝓝 (loopTangentLift v₀))) :
    Tendsto (fun s ↦ symplectizationAreaIntegral α (w s)) l
      (𝓝 (symplectizationAreaIntegral α v₀)) := by
  simp_rw [symplectizationAreaIntegral_eq_tangentLift_integral]
  exact (continuous_area_on_tangentMap α).continuousAt.tendsto.comp hlim

/-- Convergence of `actionOne` under $C^1$ convergence of loops. -/
theorem tendsto_actionOne {α_f : Type*} {l : Filter α_f}
    (α : SmoothForm I M ℝ 1) {w : α_f → SymplectizationLoop I M} {v₀ : SymplectizationLoop I M}
    (hlim : Tendsto (fun s ↦ loopTangentLift (w s)) l (𝓝 (loopTangentLift v₀))) :
    Tendsto (fun s ↦ actionOne α (w s)) l (𝓝 (actionOne α v₀)) := by
  have heq : (fun s ↦ actionOne α (w s)) =
      fun s ↦ -symplectizationAreaIntegral α (w s) + vShapedFunction (loopExpMean (w s)) :=
    funext fun s ↦ actionOne_eq α (w s)
  rw [heq, actionOne_eq]
  exact (tendsto_symplectizationAreaIntegral α hlim).neg.add
    ((continuousAt_vShapedFunction (loopExpMean_pos v₀)).tendsto.comp
      (tendsto_loopExpMean_cylSlice hlim))

end LoopJetConvergence

section DelayODE

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The $s$-derivative of the $\mathbb{R}$-coordinate $r(s, t)$ along a cylinder equals the
first component of `cylPartialS`. -/
theorem deriv_r_cylSlice_eq (w : SymplectizationCylinder I M) (s₀ t : ℝ) :
    deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀ =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (w (s₀, (t : AddCircle (1 : ℝ)))).1
        (Manifold.tangentSpaceProdEquiv (w (s₀, (t : AddCircle (1 : ℝ))))
          (cylPartialS w s₀ (t : AddCircle (1 : ℝ)))).1 := by
  have hw_s : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun s ↦ w (s, (t : AddCircle (1 : ℝ)))) :=
    w.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I)
      (fun s ↦ w (s, (t : AddCircle (1 : ℝ)))) s₀ :=
    (hw_s s₀).mdifferentiableAt (by simp)
  have hfst := hdiff.mfderiv_fst_apply (1 : ℝ)
  have hderiv : deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀ =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (w (s₀, (t : AddCircle (1 : ℝ)))).1
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀ (1 : ℝ)) := by
    rw [← TauCeti.Manifold.curveVelocity_eq_deriv, TauCeti.Manifold.curveVelocity_apply]
    rfl
  rw [cylPartialS_eq_curveVelocity, Manifold.curveVelocity_apply, hderiv, hfst,
    Manifold.tangentSpaceProdEquiv_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Derivative of the slicewise exponential mean $s \mapsto \int_0^1 e^{r(s, t)}\,dt$. -/
theorem hasDerivAt_loopExpMean_cylSlice (w : SymplectizationCylinder I M) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ loopExpMean (cylSlice w s))
      (∫ t in (0 : ℝ)..1,
        Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
          deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) s₀ := by
  have hr_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (w (p.1, (p.2 : AddCircle (1 : ℝ)))).1) := by
    rw [← contMDiff_iff_contDiff]
    have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiff_fst.prodMk ((AddCircle.contMDiff_coe (1 : ℝ) ∞).comp contMDiff_snd)
    exact (w.contMDiff.comp hmap).fst
  have hexp_smooth : ContDiff ℝ 1
      (fun p : ℝ × ℝ ↦ Real.exp (w (p.1, (p.2 : AddCircle (1 : ℝ)))).1) :=
    (Real.contDiff_exp.comp hr_smooth).of_le (by norm_num)
  have hf := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s t ↦ Real.exp (w (s, (t : AddCircle (1 : ℝ)))).1)
    (x₀ := s₀) (u := Set.univ) Filter.univ_mem (a := (0 : ℝ)) (b := (1 : ℝ)) hexp_smooth.contDiffOn
  have hd := hf.hasDerivAt
  have heq : (fun s ↦ ∫ t in (0 : ℝ)..1, Real.exp (w (s, (t : AddCircle (1 : ℝ)))).1) =
      fun s ↦ loopExpMean (cylSlice w s) := by
    funext s; simp [loopExpMean_def]
  rw [heq] at hd
  refine hd.congr_deriv ?_
  have hcont_fd : Continuous fun t : ℝ ↦
      fderiv ℝ (fun x ↦ Real.exp (w (x, (t : AddCircle (1 : ℝ)))).1) s₀ := by
    have hfd := hexp_smooth.continuous_fderiv one_ne_zero
    have hcomp1 : Continuous fun t : ℝ ↦
        fderiv ℝ (fun p : ℝ × ℝ ↦ Real.exp (w (p.1, (p.2 : AddCircle (1 : ℝ)))).1) (s₀, t) :=
      hfd.comp (continuous_const.prodMk continuous_id)
    have hclm : Continuous fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦
        L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ) |>.continuous
    refine (hclm.comp hcomp1).congr fun t ↦ ?_
    have h1 := hexp_smooth.differentiable one_ne_zero (s₀, t)
    have h2 : HasFDerivAt (fun x : ℝ ↦ (x, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s₀ :=
      (hasFDerivAt_id s₀).prodMk (hasFDerivAt_const t s₀)
    exact ((h1.hasFDerivAt.comp s₀ h2).fderiv).symm
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont_fd.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [fderiv_apply_one_eq_deriv]
  have hdt : HasDerivAt (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1)
      (deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) s₀ :=
    ((hr_smooth.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable
      (by simp) s₀).hasDerivAt
  exact hdt.exp.deriv

/-- Along any delay gradient flow cylinder of $\mathcal{A}_1$, the exponential mean
$T(s) = \int_0^1 e^{r(s, t)}\,dt$ satisfies $\partial_s T(s) = 1 - \mathcal{A}_1(v_s) - T(s)$. -/
theorem hasDerivAt_loopExpMean_cylSlice_of_isVShapedDelayGradientFlow
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ loopExpMean (cylSlice w s))
      (1 - actionOne α (cylSlice w s₀) - loopExpMean (cylSlice w s₀)) s₀ := by
  rw [isVShapedDelayGradientFlow_def, isPerturbedCauchyRiemann_def] at hw
  refine (hasDerivAt_loopExpMean_cylSlice w s₀).congr_deriv ?_
  have hpt (t : ℝ) :
      deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀ =
        α.1 (w (s₀, (t : AddCircle (1 : ℝ)))).2
          ![Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t] -
          cylTau w s₀ := by
    have hflow := congrArg
      (fun ξ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (w (s₀, (t : AddCircle (1 : ℝ)))).1
        (Manifold.tangentSpaceProdEquiv (w (s₀, (t : AddCircle (1 : ℝ)))) ξ).1)
      (hw s₀ (t : AddCircle (1 : ℝ)))
    have hJ_fst := (hJ.freezeSmooth (t : AddCircle (1 : ℝ))).fst_apply hα
      (w (s₀, (t : AddCircle (1 : ℝ))))
    rw [map_add, Prod.fst_add, map_add, map_zero, Prod.fst_zero, map_zero,
      ← deriv_r_cylSlice_eq w s₀ t, hJ_fst] at hflow
    have hsnd : (Manifold.tangentSpaceProdEquiv (w (s₀, (t : AddCircle (1 : ℝ))))
        (cylPartialT w s₀ (t : AddCircle (1 : ℝ)) -
          cylTau w s₀ •
            SmoothForm.symplectizationReebField α (w (s₀, (t : AddCircle (1 : ℝ)))))).2 =
        Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t -
          cylTau w s₀ • α.reebVectorField (w (s₀, (t : AddCircle (1 : ℝ)))).2 := by
      rw [map_sub, Prod.snd_sub, map_smul, Prod.smul_snd,
        SmoothForm.tangentSpaceProdEquiv_symplectizationReebField]
      congr 1
      have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (loopLift (cylSlice w s₀)) t :=
        ((contMDiff_loopLift (cylSlice w s₀)) t).mdifferentiableAt (by simp)
      rw [loopLift_def] at hdiff
      have hsl_fn : (fun u : ℝ ↦ (cylSlice w s₀ (u : AddCircle (1 : ℝ))).2) =
          fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2 := funext fun u ↦ by simp
      rw [Manifold.tangentSpaceProdEquiv_apply, cylPartialT_eq_loopVelocity,
        loopVelocity_coe_eq_curveVelocity, loopLift_def, Manifold.curveVelocity_apply,
        Manifold.curveVelocity_apply, ← hsl_fn]
      exact (hdiff.mfderiv_snd_apply (1 : ℝ)).symm
    have hvec : ![Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t -
        cylTau w s₀ • α.reebVectorField (w (s₀, (t : AddCircle (1 : ℝ)))).2] =
        Function.update
          ![Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t] 0
          (Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t -
            cylTau w s₀ • α.reebVectorField (w (s₀, (t : AddCircle (1 : ℝ)))).2) := by
      ext i; fin_cases i; simp
    have hupd_id : Function.update
        ![Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t] 0
        (Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t) =
        ![Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t] := by
      ext i; fin_cases i; simp
    have hupd_reeb : Function.update
        ![Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t] 0
        (α.reebVectorField (w (s₀, (t : AddCircle (1 : ℝ)))).2) =
        ![α.reebVectorField (w (s₀, (t : AddCircle (1 : ℝ)))).2] := by
      ext i; fin_cases i; simp
    rw [hsnd, hvec, ContinuousAlternatingMap.map_update_sub, hupd_id,
      ContinuousAlternatingMap.map_update_smul, hupd_reeb, smul_eq_mul,
      hα.apply_reebVectorField, mul_one] at hflow
    linarith
  have hint_eq : (∫ t in (0 : ℝ)..1,
      Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
        deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) =
      symplectizationAreaIntegral α (cylSlice w s₀) -
        cylTau w s₀ * loopExpMean (cylSlice w s₀) := by
    have hcongr : (fun t : ℝ ↦
        Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
          deriv (fun s ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) s₀) =
        fun t : ℝ ↦
          Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
            α.1 (w (s₀, (t : AddCircle (1 : ℝ)))).2
              ![Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t] -
            cylTau w s₀ * Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 := by
      funext t; rw [hpt t]; ring
    have hexp_c : Continuous fun t : ℝ ↦ Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 := by
      simpa only [cylSlice_apply] using continuous_exp_loopR_lift (cylSlice w s₀)
    have ha_cont : Continuous fun t : ℝ ↦
        Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
          α.1 (w (s₀, (t : AddCircle (1 : ℝ)))).2
            ![Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t] := by
      have hvel_eq (t : ℝ) :
          Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t =
            (Manifold.tangentSpaceProdEquiv (cylSlice w s₀ (t : AddCircle (1 : ℝ)))
              (loopVelocity (cylSlice w s₀) (t : AddCircle (1 : ℝ)))).2 := by
        have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (loopLift (cylSlice w s₀)) t :=
          ((contMDiff_loopLift (cylSlice w s₀)) t).mdifferentiableAt (by simp)
        rw [loopLift_def] at hdiff
        have hsl_fn : (fun u : ℝ ↦ (cylSlice w s₀ (u : AddCircle (1 : ℝ))).2) =
            fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2 := funext fun u ↦ by simp
        rw [Manifold.tangentSpaceProdEquiv_apply, loopVelocity_coe_eq_curveVelocity, loopLift_def,
          Manifold.curveVelocity_apply, Manifold.curveVelocity_apply, ← hsl_fn]
        exact hdiff.mfderiv_snd_apply (1 : ℝ)
      have heq_in : (fun t : ℝ ↦
          Real.exp (w (s₀, (t : AddCircle (1 : ℝ)))).1 *
            α.1 (w (s₀, (t : AddCircle (1 : ℝ)))).2
              ![Manifold.curveVelocity I (fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2) t]) =
          fun t : ℝ ↦
            Real.exp (loopTangentLift (cylSlice w s₀) (t : AddCircle (1 : ℝ))).proj.1 *
              α.1 (loopTangentLift (cylSlice w s₀) (t : AddCircle (1 : ℝ))).proj.2
                ![(Manifold.tangentSpaceProdEquiv
                  (loopTangentLift (cylSlice w s₀) (t : AddCircle (1 : ℝ))).proj
                  (loopTangentLift (cylSlice w s₀) (t : AddCircle (1 : ℝ))).2).2] := by
        funext t
        rw [hvel_eq t, loopTangentLift_apply]
        dsimp only
        rw [cylSlice_apply]
      rw [heq_in]
      exact (continuous_area_integrand_on_totalSpace α).comp
        ((loopTangentLift (cylSlice w s₀)).continuous.comp
          (AddCircle.contMDiff_coe (1 : ℝ) 0).continuous)
    rw [hcongr, intervalIntegral.integral_sub (ha_cont.intervalIntegrable 0 1)
      ((hexp_c.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, symplectizationAreaIntegral_eq_integral,
      loopExpMean_def]
    simp only [cylSlice_apply]
    refine sub_left_inj.mpr (intervalIntegral.integral_congr fun t _ ↦ ?_)
    have hsl_fn : (fun u : ℝ ↦ (cylSlice w s₀ (u : AddCircle (1 : ℝ))).2) =
        fun u : ℝ ↦ (w (s₀, (u : AddCircle (1 : ℝ)))).2 := funext fun u ↦ by simp
    rw [hsl_fn, cylSlice_apply]
  rw [hint_eq, actionOne_eq, vShapedFunction_def, ← cylTau_def]
  ring

/-- Along any delay gradient flow cylinder of $\mathcal{A}_1$, the delay factor
$\tau(s) = \ln \int_0^1 e^{r(s, t)}\,dt$ satisfies
$\partial_s \tau(s) = \frac{1 - \mathcal{A}_1(v_s)}{e^{\tau(s)}} - 1$. -/
theorem hasDerivAt_cylTau_of_isVShapedDelayGradientFlow
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) (s₀ : ℝ) :
    HasDerivAt (cylTau w)
      ((1 - actionOne α (cylSlice w s₀)) / Real.exp (cylTau w s₀) - 1) s₀ := by
  have heq : cylTau w = fun s ↦ Real.log (loopExpMean (cylSlice w s)) :=
    funext fun s ↦ cylTau_def w s
  rw [heq]
  have hd := (hasDerivAt_loopExpMean_cylSlice_of_isVShapedDelayGradientFlow hα hJ hw s₀).log
    (loopExpMean_pos (cylSlice w s₀)).ne'
  refine hd.congr_deriv ?_
  have hpos : loopExpMean (cylSlice w s₀) ≠ 0 := (loopExpMean_pos (cylSlice w s₀)).ne'
  dsimp only
  rw [Real.exp_log (loopExpMean_pos (cylSlice w s₀))]
  field_simp

/-- Along any delay gradient flow cylinder of $\mathcal{A}_1$ converging asymptotically as
$s \to \pm\infty$, $e^{\tau(s)} \le 1 - \mathcal{A}_1(v_+)$ for every $s \in \mathbb{R}$. -/
theorem exp_cylTau_le_one_sub_actionOne_atTop
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) {v_minus v_plus : SymplectizationLoop I M}
    (hv_minus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atBot
      (𝓝 (loopTangentLift v_minus)))
    (hv_plus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atTop
      (𝓝 (loopTangentLift v_plus)))
    (s : ℝ) :
    Real.exp (cylTau w s) ≤ 1 - actionOne α v_plus := by
  have hanti := antitone_actionOne_of_isVShapedDelayGradientFlow hα hJ hw
  have hlim_minus := tendsto_actionOne α hv_minus_lim
  have hlim_plus := tendsto_actionOne α hv_plus_lim
  have hge_plus (u : ℝ) : actionOne α v_plus ≤ actionOne α (cylSlice w u) :=
    le_of_tendsto (a := actionOne α v_plus) hlim_plus
      (Eventually.mono (eventually_ge_atTop u) fun y huy ↦ hanti huy)
  have hle_minus (u : ℝ) : actionOne α (cylSlice w u) ≤ actionOne α v_minus :=
    ge_of_tendsto (a := actionOne α v_minus) hlim_minus
      (Eventually.mono (eventually_le_atBot u) fun y hyu ↦ hanti hyu)
  have hact_cont : Continuous (fun u ↦ actionOne α (cylSlice w u)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_actionOne_cylSlice_of_isVShapedDelayGradientFlow hα hJ hw u).continuousAt
  let f : ℝ → ℝ := fun u ↦ 1 - actionOne α (cylSlice w u)
  let Mf : ℝ := |1 - actionOne α v_plus| + |1 - actionOne α v_minus|
  have hf_cont : Continuous f := continuous_const.sub hact_cont
  have hbf (u : ℝ) : |f u| ≤ Mf := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -(1 - actionOne α v_minus) ≤ |1 - actionOne α v_minus| := neg_le_abs _
      have h2 : 0 ≤ |1 - actionOne α v_plus| := abs_nonneg _
      dsimp only [f, Mf]
      linarith [hle_minus u]
    · have h1 : 1 - actionOne α v_plus ≤ |1 - actionOne α v_plus| := le_abs_self _
      have h2 : 0 ≤ |1 - actionOne α v_minus| := abs_nonneg _
      dsimp only [f, Mf]
      linarith [hge_plus u]
  have hT_lim := tendsto_loopExpMean_cylSlice hv_minus_lim
  obtain ⟨S₀, hS₀⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp hT_lim 1 zero_lt_one)
  have hT_cont : Continuous (fun u ↦ loopExpMean (cylSlice w u)) :=
    (contDiff_loopExpMean_cylSlice w).continuous
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := min S₀ 0) (b := 0)).bddAbove_image
    hT_cont.continuousOn
  let MT : ℝ := max (loopExpMean v_minus + 1) (max M₁ 0)
  have hbdT (u : ℝ) (hu : u ≤ 0) : |loopExpMean (cylSlice w u)| ≤ MT := by
    rw [abs_of_pos (loopExpMean_pos _)]
    rcases le_or_gt u S₀ with hle | hgt
    · have hd := hS₀ u hle
      rw [Real.dist_eq, abs_lt] at hd
      exact le_trans (by linarith) (le_max_left _ _)
    · have hmem : u ∈ Set.Icc (min S₀ 0) 0 := ⟨min_le_of_left_le hgt.le, hu⟩
      exact le_trans (hM₁ ⟨u, hmem, rfl⟩)
        (le_trans (le_max_left _ _) (le_max_right _ _))
  have hT_eq : loopExpMean (cylSlice w s) = realLineDampedIntegral f s :=
    eq_realLineDampedIntegral_of_hasDerivAt_add_eq hf_cont hbf
      (hasDerivAt_loopExpMean_cylSlice_of_isVShapedDelayGradientFlow hα hJ hw)
      (fun u ↦ by dsimp only [f]; ring) hbdT s
  have hmono := realLineDampedIntegral_mono hf_cont continuous_const hbf
    (Mg := |1 - actionOne α v_plus|) (fun _ ↦ le_rfl)
    (fun u ↦ by dsimp only [f]; linarith [hge_plus u]) s
  rw [cylTau_def, Real.exp_log (loopExpMean_pos (cylSlice w s)), hT_eq]
  exact hmono.trans_eq (realLineDampedIntegral_const (1 - actionOne α v_plus) s)

/-- Along any solution $w$ of the delay gradient flow equation for $\mathcal{A}_1$ converging
asymptotically in $C^1$ to critical points $v_\pm = \lim_{s \to \pm\infty} w_s$, the derivative of
$\tau(s) = \ln \int_0^1 e^{r(s, t)}\,dt$ satisfies
$\partial_s \tau(s) \ge -\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_+)}
> -1$ for every $s \in \mathbb{R}$. -/
theorem deriv_cylTau_ge_of_isVShapedDelayGradientFlow [T2Space M] [SigmaCompactSpace M]
    [I.Boundaryless] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) {v_minus v_plus : SymplectizationLoop I M}
    (hv_minus_crit : IsCriticalPoint α 1 v_minus)
    (hv_plus_crit : IsCriticalPoint α 1 v_plus)
    (hv_minus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atBot
      (𝓝 (loopTangentLift v_minus)))
    (hv_plus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atTop
      (𝓝 (loopTangentLift v_plus)))
    (s : ℝ) :
    -(actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_plus) ≤
        deriv (cylTau w) s ∧
      -1 < -(actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_plus) := by
  have hanti := antitone_actionOne_of_isVShapedDelayGradientFlow hα hJ hw
  have hlim_minus := tendsto_actionOne α hv_minus_lim
  have hlt_plus : actionOne α v_plus < 1 := by
    have h1 : actionOne α v_plus = actionTheta α 1 v_plus := by
      rw [actionOne_eq, actionTheta_def]; simp
    rw [h1]
    exact actionTheta_lt_one_of_isCriticalPoint hα hv_plus_crit
  have hlt_minus : actionOne α v_minus < 1 := by
    have h1 : actionOne α v_minus = actionTheta α 1 v_minus := by
      rw [actionOne_eq, actionTheta_def]; simp
    rw [h1]
    exact actionTheta_lt_one_of_isCriticalPoint hα hv_minus_crit
  have hs_le_minus : actionOne α (cylSlice w s) ≤ actionOne α v_minus :=
    ge_of_tendsto (a := actionOne α v_minus) hlim_minus
      (Eventually.mono (eventually_le_atBot s) fun y hys ↦ hanti hys)
  have hT_le : Real.exp (cylTau w s) ≤ 1 - actionOne α v_plus :=
    exp_cylTau_le_one_sub_actionOne_atTop hα hJ hw hv_minus_lim hv_plus_lim s
  have hpos_num : 0 < 1 - actionOne α (cylSlice w s) := by linarith
  have hpos_den : 0 < 1 - actionOne α v_plus := by linarith
  have hpos_exp : 0 < Real.exp (cylTau w s) := Real.exp_pos _
  rw [(hasDerivAt_cylTau_of_isVShapedDelayGradientFlow hα hJ hw s).deriv]
  refine ⟨?_, ?_⟩
  · have hdiv : (1 - actionOne α (cylSlice w s)) / (1 - actionOne α v_plus) ≤
        (1 - actionOne α (cylSlice w s)) / Real.exp (cylTau w s) :=
      div_le_div_of_nonneg_left hpos_num.le hpos_exp hT_le
    have hnum : (1 - actionOne α v_minus) / (1 - actionOne α v_plus) ≤
        (1 - actionOne α (cylSlice w s)) / (1 - actionOne α v_plus) :=
      div_le_div_of_nonneg_right (by linarith) hpos_den.le
    have hrewrite : (1 - actionOne α v_minus) / (1 - actionOne α v_plus) - 1 =
        -(actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_plus) := by
      field_simp; ring
    linarith
  · rw [lt_div_iff₀ hpos_den]
    linarith

end DelayODE

section CylinderLaplacianDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The cylinder Laplacian $\Delta r(s, t) = \partial_s^2 r(s, t) + \partial_t^2 r(s, t)$ of the
$\mathbb{R}$-coordinate $r(s, t) = (w(s, [t]))_1$ on $\mathbb{R} \times \mathbb{R}$. -/
def cylLaplacianR (w : SymplectizationCylinder I M) (s t : ℝ) : ℝ :=
  deriv (fun u : ℝ ↦ deriv (fun u' : ℝ ↦ (w (u', (t : AddCircle (1 : ℝ)))).1) u) s +
    deriv (fun v : ℝ ↦ deriv (fun v' : ℝ ↦ (w (s, (v' : AddCircle (1 : ℝ)))).1) v) t

theorem cylLaplacianR_def (w : SymplectizationCylinder I M) (s t : ℝ) :
    cylLaplacianR w s t =
      deriv (fun u : ℝ ↦ deriv (fun u' : ℝ ↦ (w (u', (t : AddCircle (1 : ℝ)))).1) u) s +
        deriv (fun v : ℝ ↦ deriv (fun v' : ℝ ↦ (w (s, (v' : AddCircle (1 : ℝ)))).1) v) t :=
  (rfl)

end CylinderLaplacianDef

end Papers.arxiv_2206_06735
