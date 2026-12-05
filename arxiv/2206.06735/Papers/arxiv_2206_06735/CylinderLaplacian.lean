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

import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Cylinder Laplacian Identity and Uniform Lower Bound

Asymptotic upper bound on $\partial_s \tau(s)$, first-order component PDEs for $r(s, t)$, exact
cylinder Laplacian identity, and sharp uniform lower bound on $\Delta r$ corresponding to
Section 1 (lines 127–132, Eq. (5)) of Urs Frauenfelder's *V-shaped action functional with
delay* (`arXiv:2206.06735v1`):

1. **Dual exponential lower bound and upper bound on $\partial_s \tau(s)$**:
   `one_sub_actionOne_atBot_le_exp_cylTau` ($1 - \mathcal{A}_1(v_-) \le e^{\tau(s)}$),
   `deriv_cylTau_le_of_isVShapedDelayGradientFlow`
   ($\partial_s \tau(s) \le
   \frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_-)}$),
   and `deriv_cylTau_bounds_of_isVShapedDelayGradientFlow`.
2. **Pullback Cartan identity and first-order PDEs for $r(s, t)$**:
   `deriv_contactForm_cylPartialT_sub_deriv_cylPartialS`
   ($\partial_s(\alpha(\partial_t x)) - \partial_t(\alpha(\partial_s x)) =
   d\alpha(\partial_s x, \partial_t x)$), `deriv_s_r_of_isVShapedDelayGradientFlow`
   ($\partial_s r = \alpha(\partial_t x) - \tau(s)$), `deriv_t_r_of_isVShapedDelayGradientFlow`
   ($\partial_t r = -\alpha(\partial_s x)$), and `cylPartialSKer`.
3. **Exact cylinder Laplacian identity and repaired Eq. (5)**:
   `cylLaplacianR_add_deriv_cylTau_eq`
   ($\Delta r(s, t) + \partial_s \tau(s) =
   d\alpha((\partial_s x)^\xi, J_{t,\xi}((\partial_s x)^\xi))$),
   `cylLaplacianR_ge_neg_deriv_cylTau` ($-\partial_s \tau(s) \le \Delta r(s, t)$),
   `cylLaplacianR_ge_of_isVShapedDelayGradientFlow`
   ($-\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_-)} \le \Delta r(s, t)$),
   and `cylLaplacianR_ge_one_sub_exp_sub_of_isCriticalPoint`
   ($1 - e^{(v_+(0)).1 - (v_-(0)).1} \le \Delta r(s, t)$).

## Main declarations

- `Papers.arxiv_2206_06735.one_sub_actionOne_atBot_le_exp_cylTau`,
  `Papers.arxiv_2206_06735.deriv_cylTau_le_of_isVShapedDelayGradientFlow`,
  `Papers.arxiv_2206_06735.deriv_cylTau_bounds_of_isVShapedDelayGradientFlow`.
- `Papers.arxiv_2206_06735.deriv_contactForm_cylPartialT_sub_deriv_cylPartialS`,
  `Papers.arxiv_2206_06735.deriv_s_r_of_isVShapedDelayGradientFlow`,
  `Papers.arxiv_2206_06735.deriv_t_r_of_isVShapedDelayGradientFlow`,
  `Papers.arxiv_2206_06735.cylPartialSKer`.
- `Papers.arxiv_2206_06735.cylLaplacianR_add_deriv_cylTau_eq`,
  `Papers.arxiv_2206_06735.cylLaplacianR_ge_neg_deriv_cylTau`,
  `Papers.arxiv_2206_06735.cylLaplacianR_ge_of_isVShapedDelayGradientFlow`,
  `Papers.arxiv_2206_06735.cylLaplacianR_ge_one_sub_exp_sub_of_isCriticalPoint`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`, Section 1):
  - Lines 127–132 (Eq. (5)): `cylLaplacianR_add_deriv_cylTau_eq`,
    `cylLaplacianR_ge_neg_deriv_cylTau`, `cylLaplacianR_ge_of_isVShapedDelayGradientFlow`,
    `cylLaplacianR_ge_one_sub_exp_sub_of_isCriticalPoint` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2206_06735

section DualDelayLowerBound

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Dual exponential lower bound: along any delay gradient flow cylinder of $\mathcal{A}_1$
converging asymptotically as $s \to \pm\infty$, $1 - \mathcal{A}_1(v_-) \le e^{\tau(s)}$ for every
$s \in \mathbb{R}$. -/
theorem one_sub_actionOne_atBot_le_exp_cylTau
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) {v_minus v_plus : SymplectizationLoop I M}
    (hv_minus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atBot
      (𝓝 (loopTangentLift v_minus)))
    (hv_plus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atTop
      (𝓝 (loopTangentLift v_plus)))
    (s : ℝ) :
    1 - actionOne α v_minus ≤ Real.exp (cylTau w s) := by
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
      dsimp only [f, Mf]; linarith [hle_minus u]
    · have h1 : 1 - actionOne α v_plus ≤ |1 - actionOne α v_plus| := le_abs_self _
      have h2 : 0 ≤ |1 - actionOne α v_minus| := abs_nonneg _
      dsimp only [f, Mf]; linarith [hge_plus u]
  obtain ⟨S₀, hS₀⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp (tendsto_loopExpMean_cylSlice hv_minus_lim) 1 zero_lt_one)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := min S₀ 0) (b := 0)).bddAbove_image
    (contDiff_loopExpMean_cylSlice w).continuous.continuousOn
  let MT : ℝ := max (loopExpMean v_minus + 1) (max M₁ 0)
  have hbdT (u : ℝ) (hu : u ≤ 0) : |loopExpMean (cylSlice w u)| ≤ MT := by
    rw [abs_of_pos (loopExpMean_pos _)]
    rcases le_or_gt u S₀ with hle | hgt
    · have hd := hS₀ u hle
      rw [Real.dist_eq, abs_lt] at hd
      exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (hM₁ ⟨u, ⟨min_le_of_left_le hgt.le, hu⟩, rfl⟩)
        (le_trans (le_max_left _ _) (le_max_right _ _))
  have hT_eq : loopExpMean (cylSlice w s) = realLineDampedIntegral f s :=
    eq_realLineDampedIntegral_of_hasDerivAt_add_eq hf_cont hbf
      (hasDerivAt_loopExpMean_cylSlice_of_isVShapedDelayGradientFlow hα hJ hw)
      (fun u ↦ by dsimp only [f]; ring) hbdT s
  have hmono := realLineDampedIntegral_mono continuous_const hf_cont
    (Mf := |1 - actionOne α v_minus|) (fun _ ↦ le_rfl) hbf
    (fun u ↦ by dsimp only [f]; linarith [hle_minus u]) s
  rw [cylTau_def, Real.exp_log (loopExpMean_pos (cylSlice w s)), hT_eq]
  exact (realLineDampedIntegral_const (1 - actionOne α v_minus) s).symm.trans_le hmono

end DualDelayLowerBound

section DualDelayUpperDeriv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] [I.Boundaryless]

/-- Uniform upper bound on $\partial_s \tau(s)$: along any delay gradient flow cylinder of
$\mathcal{A}_1$ converging asymptotically as $s \to -\infty$ to a critical point $v_-$ and as
$s \to +\infty$ to a loop $v_+$, the delay derivative satisfies
$\partial_s \tau(s) \le \frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_-)}$
for every $s \in \mathbb{R}$. -/
theorem deriv_cylTau_le_of_isVShapedDelayGradientFlow
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) {v_minus v_plus : SymplectizationLoop I M}
    (hv_minus_crit : IsCriticalPoint α 1 v_minus)
    (hv_minus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atBot
      (𝓝 (loopTangentLift v_minus)))
    (hv_plus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atTop
      (𝓝 (loopTangentLift v_plus)))
    (s : ℝ) :
    deriv (cylTau w) s ≤
      (actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_minus) := by
  have hanti := antitone_actionOne_of_isVShapedDelayGradientFlow hα hJ hw
  have hge_plus : actionOne α v_plus ≤ actionOne α (cylSlice w s) :=
    le_of_tendsto (a := actionOne α v_plus) (tendsto_actionOne α hv_plus_lim)
      (Eventually.mono (eventually_ge_atTop s) fun y hsy ↦ hanti hsy)
  have hs_le_minus : actionOne α (cylSlice w s) ≤ actionOne α v_minus :=
    ge_of_tendsto (a := actionOne α v_minus) (tendsto_actionOne α hv_minus_lim)
      (Eventually.mono (eventually_le_atBot s) fun y hys ↦ hanti hys)
  have hlt_minus : actionOne α v_minus < 1 := by
    have h1 : actionOne α v_minus = actionTheta α 1 v_minus := by
      rw [actionOne_eq, actionTheta_def]; simp
    exact h1 ▸ actionTheta_lt_one_of_isCriticalPoint hα hv_minus_crit
  have hT_ge := one_sub_actionOne_atBot_le_exp_cylTau hα hJ hw hv_minus_lim hv_plus_lim s
  have hpos_den : 0 < 1 - actionOne α v_minus := by linarith
  rw [(hasDerivAt_cylTau_of_isVShapedDelayGradientFlow hα hJ hw s).deriv]
  have hnum : (1 - actionOne α (cylSlice w s)) / Real.exp (cylTau w s) ≤
      (1 - actionOne α v_plus) / Real.exp (cylTau w s) :=
    div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hdiv : (1 - actionOne α v_plus) / Real.exp (cylTau w s) ≤
      (1 - actionOne α v_plus) / (1 - actionOne α v_minus) :=
    div_le_div_of_nonneg_left (by linarith) hpos_den hT_ge
  have hrewrite : (1 - actionOne α v_plus) / (1 - actionOne α v_minus) - 1 =
      (actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_minus) := by
    field_simp; ring
  linarith

/-- Two-sided uniform bounds on $\partial_s \tau(s)$ along any delay gradient flow cylinder of
$\mathcal{A}_1$ converging asymptotically to critical points $v_\pm$ as $s \to \pm\infty$. -/
theorem deriv_cylTau_bounds_of_isVShapedDelayGradientFlow
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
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
      deriv (cylTau w) s ≤
        (actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_minus) :=
  ⟨(deriv_cylTau_ge_of_isVShapedDelayGradientFlow hα hJ hw hv_minus_crit hv_plus_crit
      hv_minus_lim hv_plus_lim s).1,
    deriv_cylTau_le_of_isVShapedDelayGradientFlow hα hJ hw hv_minus_crit
      hv_minus_lim hv_plus_lim s⟩

end DualDelayUpperDeriv

section CylinderPullback

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private lemma contMDiff_cylLift (w : SymplectizationCylinder I M) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
  have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : ℝ × ℝ ↦ (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((AddCircle.contMDiff_coe (1 : ℝ) ∞).comp contMDiff_snd)
  exact w.contMDiff.comp hmap

omit [IsManifold I ∞ M] in
private lemma contMDiff_cylLift_snd (w : SymplectizationCylinder I M) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ ↦ (w (p.1, (p.2 : AddCircle (1 : ℝ)))).2) :=
  (contMDiff_cylLift w).snd

omit [IsManifold I ∞ M] in
private lemma mfderiv_cylLift_snd_one_zero (w : SymplectizationCylinder I M) (s t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ ↦ (w (p.1, (p.2 : AddCircle (1 : ℝ)))).2)
        (s, t) ((1 : ℝ), (0 : ℝ)) =
      (Manifold.tangentSpaceProdEquiv (w (s, (t : AddCircle (1 : ℝ))))
        (cylPartialS w s (t : AddCircle (1 : ℝ)))).2 := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
      (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) (s, t) :=
    ((contMDiff_cylLift w) (s, t)).mdifferentiableAt (by simp)
  have hsnd := hdiff.mfderiv_snd_apply ((1 : ℝ), (0 : ℝ))
  have hone : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
      (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) (s, t) ((1 : ℝ), (0 : ℝ)) =
      cylPartialS w s (t : AddCircle (1 : ℝ)) := by
    rw [← TauCeti.Manifold.curveVelocity_eq_mfderiv_fst
      (f := fun s' t' ↦ w (s', (t' : AddCircle (1 : ℝ)))) hdiff,
      cylPartialS_eq_curveVelocity]
  rw [Manifold.tangentSpaceProdEquiv_apply, ← hone]
  exact hsnd

private lemma mfderiv_cylLift_snd_zero_one (w : SymplectizationCylinder I M) (s t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ ↦ (w (p.1, (p.2 : AddCircle (1 : ℝ)))).2)
        (s, t) ((0 : ℝ), (1 : ℝ)) =
      (Manifold.tangentSpaceProdEquiv (w (s, (t : AddCircle (1 : ℝ))))
        (cylPartialT w s (t : AddCircle (1 : ℝ)))).2 := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
      (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) (s, t) :=
    ((contMDiff_cylLift w) (s, t)).mdifferentiableAt (by simp)
  have hsnd := hdiff.mfderiv_snd_apply ((0 : ℝ), (1 : ℝ))
  have hzero : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I)
      (fun p : ℝ × ℝ ↦ w (p.1, (p.2 : AddCircle (1 : ℝ)))) (s, t) ((0 : ℝ), (1 : ℝ)) =
      cylPartialT w s (t : AddCircle (1 : ℝ)) := by
    rw [← TauCeti.Manifold.curveVelocity_eq_mfderiv_snd
      (f := fun s' t' ↦ w (s', (t' : AddCircle (1 : ℝ)))) hdiff,
      cylPartialT_eq_loopVelocity, loopVelocity_coe_eq_curveVelocity]
    have hslice : (fun t' : ℝ ↦ w (s, (t' : AddCircle (1 : ℝ)))) =
        fun t' : ℝ ↦ (cylSlice w s) (t' : AddCircle (1 : ℝ)) :=
      funext fun t' ↦ (cylSlice_apply w s (t' : AddCircle (1 : ℝ))).symm
    rw [hslice, loopLift_def]
  rw [Manifold.tangentSpaceProdEquiv_apply, ← hzero]
  exact hsnd

private def cylPullbackForm (α : SmoothForm I M ℝ 1) (w : SymplectizationCylinder I M) :
    (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  (SmoothForm.mpullback (fun q : ℝ × ℝ ↦ (w (q.1, (q.2 : AddCircle (1 : ℝ)))).2)
    (contMDiff_cylLift_snd w) α).1

private lemma contDiff_cylPullbackForm (α : SmoothForm I M ℝ 1)
    (w : SymplectizationCylinder I M) :
    ContDiff ℝ ∞ (cylPullbackForm α w) :=
  TauCeti.isSmoothForm_modelSpace_iff.mp
    (SmoothForm.mpullback (fun q : ℝ × ℝ ↦ (w (q.1, (q.2 : AddCircle (1 : ℝ)))).2)
      (contMDiff_cylLift_snd w) α).isSmoothForm

private lemma cylPullbackForm_apply_zero_one (α : SmoothForm I M ℝ 1)
    (w : SymplectizationCylinder I M) (p : ℝ × ℝ) :
    cylPullbackForm α w p (fun _ ↦ ((0 : ℝ), (1 : ℝ))) =
      α.1 (w (p.1, (p.2 : AddCircle (1 : ℝ)))).2
        ![(Manifold.tangentSpaceProdEquiv (w (p.1, (p.2 : AddCircle (1 : ℝ))))
          (cylPartialT w p.1 (p.2 : AddCircle (1 : ℝ)))).2] := by
  let v₀ : Fin 1 → TangentSpace 𝓘(ℝ, ℝ × ℝ) p := fun _ ↦ ((0 : ℝ), (1 : ℝ))
  refine (SmoothForm.mpullback_apply
    (fun q : ℝ × ℝ ↦ (w (q.1, (q.2 : AddCircle (1 : ℝ)))).2)
    (contMDiff_cylLift_snd w) α p v₀).trans ?_
  congr 1; ext i; fin_cases i
  exact mfderiv_cylLift_snd_zero_one w p.1 p.2

private lemma cylPullbackForm_apply_one_zero (α : SmoothForm I M ℝ 1)
    (w : SymplectizationCylinder I M) (p : ℝ × ℝ) :
    cylPullbackForm α w p (fun _ ↦ ((1 : ℝ), (0 : ℝ))) =
      α.1 (w (p.1, (p.2 : AddCircle (1 : ℝ)))).2
        ![(Manifold.tangentSpaceProdEquiv (w (p.1, (p.2 : AddCircle (1 : ℝ))))
          (cylPartialS w p.1 (p.2 : AddCircle (1 : ℝ)))).2] := by
  let v₁ : Fin 1 → TangentSpace 𝓘(ℝ, ℝ × ℝ) p := fun _ ↦ ((1 : ℝ), (0 : ℝ))
  refine (SmoothForm.mpullback_apply
    (fun q : ℝ × ℝ ↦ (w (q.1, (q.2 : AddCircle (1 : ℝ)))).2)
    (contMDiff_cylLift_snd w) α p v₁).trans ?_
  congr 1; ext i; fin_cases i
  exact mfderiv_cylLift_snd_one_zero w p.1 p.2

private lemma contDiff_contactForm_cylPartialT (α : SmoothForm I M ℝ 1)
    (w : SymplectizationCylinder I M) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      α.1 (w (p.1, (p.2 : AddCircle (1 : ℝ)))).2
        ![(Manifold.tangentSpaceProdEquiv (w (p.1, (p.2 : AddCircle (1 : ℝ))))
          (cylPartialT w p.1 (p.2 : AddCircle (1 : ℝ)))).2]) := by
  have heq : (fun p : ℝ × ℝ ↦
      α.1 (w (p.1, (p.2 : AddCircle (1 : ℝ)))).2
        ![(Manifold.tangentSpaceProdEquiv (w (p.1, (p.2 : AddCircle (1 : ℝ))))
          (cylPartialT w p.1 (p.2 : AddCircle (1 : ℝ)))).2]) =
      fun p : ℝ × ℝ ↦ cylPullbackForm α w p (fun _ ↦ ((0 : ℝ), (1 : ℝ))) :=
    funext fun p ↦ (cylPullbackForm_apply_zero_one α w p).symm
  rw [heq]
  exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
    (fun _ : Fin 1 ↦ ((0 : ℝ), (1 : ℝ)))).contDiff.comp (contDiff_cylPullbackForm α w)

/-- Coordinate exterior-derivative identity on a symplectization cylinder: for every smooth
$1$-form $\alpha$ on $M$,
$\partial_s(\alpha_{x(s, t)}(\partial_t x(s, t))) -
\partial_t(\alpha_{x(s, t)}(\partial_s x(s, t))) =
d\alpha_{x(s, t)}(\partial_s x(s, t), \partial_t x(s, t))$. -/
theorem deriv_contactForm_cylPartialT_sub_deriv_cylPartialS (α : SmoothForm I M ℝ 1)
    (w : SymplectizationCylinder I M) (s t : ℝ) :
    deriv (fun u : ℝ ↦
        α.1 (w (u, (t : AddCircle (1 : ℝ)))).2
          ![(Manifold.tangentSpaceProdEquiv (w (u, (t : AddCircle (1 : ℝ))))
            (cylPartialT w u (t : AddCircle (1 : ℝ)))).2]) s -
      deriv (fun v : ℝ ↦
        α.1 (w (s, (v : AddCircle (1 : ℝ)))).2
          ![(Manifold.tangentSpaceProdEquiv (w (s, (v : AddCircle (1 : ℝ))))
            (cylPartialS w s (v : AddCircle (1 : ℝ)))).2]) t =
      (mextDerivₗ I 1 α).eval₂ (w (s, (t : AddCircle (1 : ℝ)))).2
        (Manifold.tangentSpaceProdEquiv (w (s, (t : AddCircle (1 : ℝ))))
          (cylPartialS w s (t : AddCircle (1 : ℝ)))).2
        (Manifold.tangentSpaceProdEquiv (w (s, (t : AddCircle (1 : ℝ))))
          (cylPartialT w s (t : AddCircle (1 : ℝ)))).2 := by
  let xLift : ℝ × ℝ → M := fun q ↦ (w (q.1, (q.2 : AddCircle (1 : ℝ)))).2
  have hxLift : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ xLift := contMDiff_cylLift_snd w
  let β : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 := SmoothForm.mpullback xLift hxLift α
  let e₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (s, t) := ((1 : ℝ), (0 : ℝ))
  let e₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (s, t) := ((0 : ℝ), (1 : ℝ))
  have hω_smooth : ContDiff ℝ ∞ (cylPullbackForm α w) := contDiff_cylPullbackForm α w
  have hω_diff : DifferentiableAt ℝ (cylPullbackForm α w) (s, t) :=
    hω_smooth.differentiable (by simp) (s, t)
  have hnat : (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 β).eval₂ (s, t) e₁ e₂ =
      (mextDerivₗ I 1 α).eval₂ (w (s, (t : AddCircle (1 : ℝ)))).2
        (Manifold.tangentSpaceProdEquiv (w (s, (t : AddCircle (1 : ℝ))))
          (cylPartialS w s (t : AddCircle (1 : ℝ)))).2
        (Manifold.tangentSpaceProdEquiv (w (s, (t : AddCircle (1 : ℝ))))
          (cylPartialT w s (t : AddCircle (1 : ℝ)))).2 := by
    rw [SmoothForm.mextDerivₗ_mpullback xLift hxLift 1 α]
    refine (SmoothForm.eval₂_mpullback xLift hxLift (mextDerivₗ I 1 α) (s, t) e₁ e₂).trans ?_
    dsimp only [xLift, e₁, e₂]
    rw [mfderiv_cylLift_snd_one_zero, mfderiv_cylLift_snd_zero_one]
  have hext : (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 β).eval₂ (s, t) e₁ e₂ =
      fderiv ℝ (fun y : ℝ × ℝ ↦ cylPullbackForm α w y (fun _ ↦ ((0 : ℝ), (1 : ℝ))))
          (s, t) ((1 : ℝ), (0 : ℝ)) -
        fderiv ℝ (fun y : ℝ × ℝ ↦ cylPullbackForm α w y (fun _ ↦ ((1 : ℝ), (0 : ℝ))))
          (s, t) ((0 : ℝ), (1 : ℝ)) := by
    refine (SmoothBundleForm.eval₂_apply (mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 β) (s, t) e₁ e₂).trans ?_
    rw [mextDerivₗ_apply]
    refine (DFunLike.congr_fun (TauCeti.mextDeriv_eq_extDeriv β.1 (s, t)) ![e₁, e₂]).trans ?_
    exact TauCeti.extDeriv_apply_pair_of_differentiableAt hω_diff ((1 : ℝ), (0 : ℝ))
      ((0 : ℝ), (1 : ℝ))
  have hg₁ : ContDiff ℝ ∞
      (fun y : ℝ × ℝ ↦ cylPullbackForm α w y (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
      (fun _ : Fin 1 ↦ ((0 : ℝ), (1 : ℝ)))).contDiff.comp hω_smooth
  have hg₂ : ContDiff ℝ ∞
      (fun y : ℝ × ℝ ↦ cylPullbackForm α w y (fun _ ↦ ((1 : ℝ), (0 : ℝ)))) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
      (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ)))).contDiff.comp hω_smooth
  have hd₁ : deriv (fun u : ℝ ↦
      α.1 (w (u, (t : AddCircle (1 : ℝ)))).2
        ![(Manifold.tangentSpaceProdEquiv (w (u, (t : AddCircle (1 : ℝ))))
          (cylPartialT w u (t : AddCircle (1 : ℝ)))).2]) s =
      fderiv ℝ (fun y : ℝ × ℝ ↦ cylPullbackForm α w y (fun _ ↦ ((0 : ℝ), (1 : ℝ))))
        (s, t) ((1 : ℝ), (0 : ℝ)) := by
    have hfn : (fun u : ℝ ↦
        α.1 (w (u, (t : AddCircle (1 : ℝ)))).2
          ![(Manifold.tangentSpaceProdEquiv (w (u, (t : AddCircle (1 : ℝ))))
            (cylPartialT w u (t : AddCircle (1 : ℝ)))).2]) =
        fun u : ℝ ↦ cylPullbackForm α w (u, t) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) :=
      funext fun u ↦ (cylPullbackForm_apply_zero_one α w (u, t)).symm
    rw [hfn]
    have hcomp := (hg₁.differentiable (by simp) (s, t)).hasFDerivAt.comp s
      ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const t s))
    exact hcomp.hasDerivAt.deriv
  have hd₂ : deriv (fun v : ℝ ↦
      α.1 (w (s, (v : AddCircle (1 : ℝ)))).2
        ![(Manifold.tangentSpaceProdEquiv (w (s, (v : AddCircle (1 : ℝ))))
          (cylPartialS w s (v : AddCircle (1 : ℝ)))).2]) t =
      fderiv ℝ (fun y : ℝ × ℝ ↦ cylPullbackForm α w y (fun _ ↦ ((1 : ℝ), (0 : ℝ))))
        (s, t) ((0 : ℝ), (1 : ℝ)) := by
    have hfn : (fun v : ℝ ↦
        α.1 (w (s, (v : AddCircle (1 : ℝ)))).2
          ![(Manifold.tangentSpaceProdEquiv (w (s, (v : AddCircle (1 : ℝ))))
            (cylPartialS w s (v : AddCircle (1 : ℝ)))).2]) =
        fun v : ℝ ↦ cylPullbackForm α w (s, v) (fun _ ↦ ((1 : ℝ), (0 : ℝ))) :=
      funext fun v ↦ (cylPullbackForm_apply_one_zero α w (s, v)).symm
    rw [hfn]
    have hcomp := (hg₂.differentiable (by simp) (s, t)).hasFDerivAt.comp t
      ((hasFDerivAt_const s t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))
    exact hcomp.hasDerivAt.deriv
  rw [hd₁, hd₂, ← hext, hnat]

end CylinderPullback

section FirstOrderPDE

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The $t$-derivative of the $\mathbb{R}$-coordinate $r(s, t)$ along a cylinder equals the first
component of `cylPartialT`. -/
theorem deriv_t_r_cylSlice_eq (w : SymplectizationCylinder I M) (s t₀ : ℝ) :
    deriv (fun t : ℝ ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) t₀ =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (w (s, (t₀ : AddCircle (1 : ℝ)))).1
        (Manifold.tangentSpaceProdEquiv (w (s, (t₀ : AddCircle (1 : ℝ))))
          (cylPartialT w s (t₀ : AddCircle (1 : ℝ)))).1 := by
  have hw_t : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun t : ℝ ↦ w (s, (t : AddCircle (1 : ℝ)))) :=
    w.contMDiff.comp (contMDiff_const.prodMk (AddCircle.contMDiff_coe (1 : ℝ) ∞))
  have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I)
      (fun t : ℝ ↦ w (s, (t : AddCircle (1 : ℝ)))) t₀ :=
    (hw_t t₀).mdifferentiableAt (by simp)
  have hfst := hdiff.mfderiv_fst_apply (1 : ℝ)
  have hderiv : deriv (fun t : ℝ ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) t₀ =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (w (s, (t₀ : AddCircle (1 : ℝ)))).1
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ (w (s, (t : AddCircle (1 : ℝ)))).1) t₀ (1 : ℝ)) := by
    rw [← TauCeti.Manifold.curveVelocity_eq_deriv, TauCeti.Manifold.curveVelocity_apply]
    rfl
  have hsl : loopLift (cylSlice w s) = fun t : ℝ ↦ w (s, (t : AddCircle (1 : ℝ))) := by
    rw [loopLift_def]; funext t; exact cylSlice_apply w s (t : AddCircle (1 : ℝ))
  rw [cylPartialT_eq_loopVelocity, loopVelocity_coe_eq_curveVelocity, hsl,
    Manifold.curveVelocity_apply, hderiv, hfst, Manifold.tangentSpaceProdEquiv_apply]

omit [FiniteDimensional ℝ E] in
private lemma cylPartialT_sub_reeb_eq_map_cylPartialS
    {α : SmoothForm I M ℝ 1}
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    {w : SymplectizationCylinder I M} (hw : IsVShapedDelayGradientFlow α J w)
    (s : ℝ) (t : AddCircle (1 : ℝ)) :
    cylPartialT w s t - cylTau w s • SmoothForm.symplectizationReebField α (w (s, t)) =
      J.freezeSmooth t (w (s, t)) (cylPartialS w s t) := by
  rw [isVShapedDelayGradientFlow_def, isPerturbedCauchyRiemann_def] at hw
  have h0 := eq_neg_of_add_eq_zero_right (hw s t)
  have hJ := congrArg (J.freezeSmooth t (w (s, t))) h0
  have hlhs : J.freezeSmooth t (w (s, t))
      (J.freezeSmooth t (w (s, t))
        (cylPartialT w s t - cylTau w s • SmoothForm.symplectizationReebField α (w (s, t)))) =
      -(cylPartialT w s t - cylTau w s • SmoothForm.symplectizationReebField α (w (s, t))) :=
    (J.freezeSmooth t).apply_apply (w (s, t)) _
  have hrhs : J.freezeSmooth t (w (s, t)) (-cylPartialS w s t) =
      -J.freezeSmooth t (w (s, t)) (cylPartialS w s t) := by
    change (J.freezeSmooth t).toEndomorphism (w (s, t)) (-cylPartialS w s t) = _
    exact map_neg _ _
  rw [hlhs, hrhs] at hJ
  exact neg_inj.mp hJ

/-- First-order $s$-derivative of $r(s, t)$ along any delay gradient flow cylinder of
$\mathcal{A}_1$: $\partial_s r(s, t) = \alpha_{x(s, t)}(\partial_t x(s, t)) - \tau(s)$. -/
theorem deriv_s_r_of_isVShapedDelayGradientFlow
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) (s t : ℝ) :
    deriv (fun u : ℝ ↦ (w (u, (t : AddCircle (1 : ℝ)))).1) s =
      α.1 (w (s, (t : AddCircle (1 : ℝ)))).2
        ![(Manifold.tangentSpaceProdEquiv (w (s, (t : AddCircle (1 : ℝ))))
          (cylPartialT w s (t : AddCircle (1 : ℝ)))).2] -
        cylTau w s := by
  rw [isVShapedDelayGradientFlow_def, isPerturbedCauchyRiemann_def] at hw
  let t' : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))
  let p : ℝ × M := w (s, t')
  have hflow := congrArg
    (fun ξ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p ξ).1)
    (hw s t')
  have hJ_fst := (hJ.freezeSmooth t').fst_apply hα p
    (cylPartialT w s t' - cylTau w s • SmoothForm.symplectizationReebField α p)
  rw [map_add, Prod.fst_add, map_add, map_zero, Prod.fst_zero, map_zero,
    ← deriv_r_cylSlice_eq w s t, hJ_fst] at hflow
  have hsnd : (Manifold.tangentSpaceProdEquiv p
      (cylPartialT w s t' - cylTau w s • SmoothForm.symplectizationReebField α p)).2 =
      (Manifold.tangentSpaceProdEquiv p (cylPartialT w s t')).2 -
        cylTau w s • α.reebVectorField p.2 := by
    rw [map_sub, Prod.snd_sub, map_smul, Prod.smul_snd,
      SmoothForm.tangentSpaceProdEquiv_symplectizationReebField]
  rw [hsnd, ← SmoothForm.degreeOneEquiv_coe_apply, map_sub, map_smul, smul_eq_mul,
    SmoothForm.degreeOneEquiv_coe_apply, SmoothForm.degreeOneEquiv_coe_apply,
    hα.apply_reebVectorField, mul_one] at hflow
  linarith

/-- First-order $t$-derivative of $r(s, t)$ along any delay gradient flow cylinder of
$\mathcal{A}_1$: $\partial_t r(s, t) = -\alpha_{x(s, t)}(\partial_s x(s, t))$. -/
theorem deriv_t_r_of_isVShapedDelayGradientFlow
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) (s t : ℝ) :
    deriv (fun v : ℝ ↦ (w (s, (v : AddCircle (1 : ℝ)))).1) t =
      -α.1 (w (s, (t : AddCircle (1 : ℝ)))).2
        ![(Manifold.tangentSpaceProdEquiv (w (s, (t : AddCircle (1 : ℝ))))
          (cylPartialS w s (t : AddCircle (1 : ℝ)))).2] := by
  let t' : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))
  let p : ℝ × M := w (s, t')
  have hcr := congrArg
    (fun ξ ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 (Manifold.tangentSpaceProdEquiv p ξ).1)
    (cylPartialT_sub_reeb_eq_map_cylPartialS hw s t')
  rw [map_sub, Prod.fst_sub, map_sub, map_smul, Prod.smul_fst,
    SmoothForm.tangentSpaceProdEquiv_symplectizationReebField, smul_zero, map_zero, sub_zero,
    ← deriv_t_r_cylSlice_eq w s t,
    (hJ.freezeSmooth t').fst_apply hα p (cylPartialS w s t')] at hcr
  exact hcr

/-- Contact-distribution projection
$(\partial_s x(s, t))^\xi =
\partial_s x(s, t) - \alpha_{x(s, t)}(\partial_s x(s, t)) R_\alpha(x(s, t)) \in \ker \alpha$
of the $M$-component of `cylPartialS`. -/
def cylPartialSKer (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (w : SymplectizationCylinder I M) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    α.kerDistribution (w (s, t)).2 :=
  ⟨(Manifold.tangentSpaceProdEquiv (w (s, t)) (cylPartialS w s t)).2 -
      α.1 (w (s, t)).2
        ![(Manifold.tangentSpaceProdEquiv (w (s, t)) (cylPartialS w s t)).2] •
        α.reebVectorField (w (s, t)).2,
    SmoothForm.kerProj_mem_kerDistribution α hα (w (s, t)).2 _⟩

theorem cylPartialSKer_def (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (w : SymplectizationCylinder I M) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    cylPartialSKer α hα w s t =
      ⟨(Manifold.tangentSpaceProdEquiv (w (s, t)) (cylPartialS w s t)).2 -
          α.1 (w (s, t)).2
            ![(Manifold.tangentSpaceProdEquiv (w (s, t)) (cylPartialS w s t)).2] •
            α.reebVectorField (w (s, t)).2,
        SmoothForm.kerProj_mem_kerDistribution α hα (w (s, t)).2 _⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_cylPartialSKer (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (w : SymplectizationCylinder I M) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    (cylPartialSKer α hα w s t : TangentSpace I (w (s, t)).2) =
      (Manifold.tangentSpaceProdEquiv (w (s, t)) (cylPartialS w s t)).2 -
        α.1 (w (s, t)).2
          ![(Manifold.tangentSpaceProdEquiv (w (s, t)) (cylPartialS w s t)).2] •
          α.reebVectorField (w (s, t)).2 :=
  (rfl)

private lemma cylPartialT_snd_of_isVShapedDelayGradientFlow
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    (Manifold.tangentSpaceProdEquiv (w (s, t)) (cylPartialT w s t)).2 =
      ((hJ.freezeSmooth t).kerAlmostComplex (w (s, t))
          (cylPartialSKer α hα w s t) : TangentSpace I (w (s, t)).2) +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (w (s, t)).1
            (Manifold.tangentSpaceProdEquiv (w (s, t)) (cylPartialS w s t)).1 + cylTau w s) •
          α.reebVectorField (w (s, t)).2 := by
  have hcr := congrArg (fun ξ ↦ (Manifold.tangentSpaceProdEquiv (w (s, t)) ξ).2)
    (cylPartialT_sub_reeb_eq_map_cylPartialS hw s t)
  rw [map_sub, Prod.snd_sub, map_smul, Prod.smul_snd,
    SmoothForm.tangentSpaceProdEquiv_symplectizationReebField,
    (hJ.freezeSmooth t).snd_apply hα (w (s, t)) (cylPartialS w s t)] at hcr
  rw [eq_add_of_sub_eq hcr, add_assoc, ← add_smul]
  rfl

/-- Exact cylinder Laplacian identity along any delay gradient flow cylinder of $\mathcal{A}_1$:
$\Delta r(s, t) + \partial_s \tau(s) =
d\alpha_{x(s, t)}((\partial_s x(s, t))^\xi, J_{t,\xi}((\partial_s x(s, t))^\xi))$. -/
theorem cylLaplacianR_add_deriv_cylTau_eq
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) (s t : ℝ) :
    cylLaplacianR w s t + deriv (cylTau w) s =
      (mextDerivₗ I 1 α).eval₂ (w (s, (t : AddCircle (1 : ℝ)))).2
        (cylPartialSKer α hα w s (t : AddCircle (1 : ℝ)) :
          TangentSpace I (w (s, (t : AddCircle (1 : ℝ)))).2)
        ((hJ.freezeSmooth (t : AddCircle (1 : ℝ))).kerAlmostComplex
          (w (s, (t : AddCircle (1 : ℝ))))
          (cylPartialSKer α hα w s (t : AddCircle (1 : ℝ))) :
          TangentSpace I (w (s, (t : AddCircle (1 : ℝ)))).2) := by
  let t' : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))
  let p : ℝ × M := w (s, t')
  have hds_fn : (fun u : ℝ ↦ deriv (fun u' : ℝ ↦ (w (u', t')).1) u) =
      fun u : ℝ ↦ α.1 (w (u, t')).2
        ![(Manifold.tangentSpaceProdEquiv (w (u, t')) (cylPartialT w u t')).2] - cylTau w u :=
    funext fun u ↦ deriv_s_r_of_isVShapedDelayGradientFlow hα hJ hw u t
  have hdt_fn : (fun v : ℝ ↦ deriv (fun v' : ℝ ↦ (w (s, (v' : AddCircle (1 : ℝ)))).1) v) =
      -fun v : ℝ ↦ α.1 (w (s, (v : AddCircle (1 : ℝ)))).2
        ![(Manifold.tangentSpaceProdEquiv (w (s, (v : AddCircle (1 : ℝ))))
          (cylPartialS w s (v : AddCircle (1 : ℝ)))).2] :=
    funext fun v ↦ deriv_t_r_of_isVShapedDelayGradientFlow hα hJ hw s v
  have hdiff_s : DifferentiableAt ℝ
      (fun u : ℝ ↦ α.1 (w (u, t')).2
        ![(Manifold.tangentSpaceProdEquiv (w (u, t')) (cylPartialT w u t')).2]) s :=
    ((contDiff_contactForm_cylPartialT α w).comp
      (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable (by simp) s
  have hτ_diff : DifferentiableAt ℝ (cylTau w) s :=
    (contDiff_cylTau w).differentiable (by simp) s
  have hsub_deriv : deriv (fun u : ℝ ↦
      α.1 (w (u, t')).2 ![(Manifold.tangentSpaceProdEquiv (w (u, t')) (cylPartialT w u t')).2] -
        cylTau w u) s =
      deriv (fun u : ℝ ↦
        α.1 (w (u, t')).2
          ![(Manifold.tangentSpaceProdEquiv (w (u, t')) (cylPartialT w u t')).2]) s -
        deriv (cylTau w) s :=
    (hdiff_s.hasDerivAt.sub hτ_diff.hasDerivAt).deriv
  have hlhs : cylLaplacianR w s t + deriv (cylTau w) s =
      (mextDerivₗ I 1 α).eval₂ p.2
        (Manifold.tangentSpaceProdEquiv p (cylPartialS w s t')).2
        (Manifold.tangentSpaceProdEquiv p (cylPartialT w s t')).2 := by
    rw [cylLaplacianR_def, hds_fn, hdt_fn, hsub_deriv, deriv.neg]
    linarith [deriv_contactForm_cylPartialT_sub_deriv_cylPartialS α w s t]
  rw [hlhs]
  have hs_decomp : (Manifold.tangentSpaceProdEquiv p (cylPartialS w s t')).2 =
      (cylPartialSKer α hα w s t' : TangentSpace I p.2) +
        α.1 p.2 ![(Manifold.tangentSpaceProdEquiv p (cylPartialS w s t')).2] •
          α.reebVectorField p.2 := by
    rw [coe_cylPartialSKer, sub_add_cancel]
  have hreeb_l (v : TangentSpace I p.2) :
      (mextDerivₗ I 1 α).eval₂ p.2 (α.reebVectorField p.2) v = 0 := by
    rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
    exact hα.mextDeriv_reebVectorField_left p.2 v
  have hreeb_r (v : TangentSpace I p.2) :
      (mextDerivₗ I 1 α).eval₂ p.2 v (α.reebVectorField p.2) = 0 := by
    rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
    exact hα.mextDeriv_reebVectorField_right p.2 v
  rw [hs_decomp, cylPartialT_snd_of_isVShapedDelayGradientFlow hα hJ hw s t',
    SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_smul_left, hreeb_l, smul_zero,
    add_zero, SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_smul_right, hreeb_r,
    smul_zero, add_zero]

/-- Pointwise differential inequality along any delay gradient flow cylinder of $\mathcal{A}_1$:
$-\partial_s \tau(s) \le \Delta r(s, t)$ for all $s, t \in \mathbb{R}$. -/
theorem cylLaplacianR_ge_neg_deriv_cylTau
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) (s t : ℝ) :
    -deriv (cylTau w) s ≤ cylLaplacianR w s t := by
  have hid := cylLaplacianR_add_deriv_cylTau_eq hα hJ hw s t
  set u := cylPartialSKer α hα w s (t : AddCircle (1 : ℝ))
  have hnonneg : 0 ≤
      (mextDerivₗ I 1 α).eval₂ (w (s, (t : AddCircle (1 : ℝ)))).2 u.1
        ((hJ.freezeSmooth (t : AddCircle (1 : ℝ))).kerAlmostComplex
          (w (s, (t : AddCircle (1 : ℝ)))) u :
          TangentSpace I (w (s, (t : AddCircle (1 : ℝ)))).2) := by
    by_cases hu : u = 0
    · rw [congrArg Subtype.val hu, Submodule.coe_zero, SmoothBundleForm.eval₂_zero_left]
    · exact ((hJ.freezeSmooth (t : AddCircle (1 : ℝ))).ker_eval₂_pos
        (w (s, (t : AddCircle (1 : ℝ)))) hu).le
  linarith

end FirstOrderPDE

section AsymptoticLaplacianBound

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] [I.Boundaryless]

/-- Sharp uniform lower bound on the cylinder Laplacian $\Delta r(s, t)$: along any delay gradient
flow cylinder of $\mathcal{A}_1$ converging asymptotically as $s \to -\infty$ to a critical point
$v_-$ and as $s \to +\infty$ to a loop $v_+$,
$-\frac{\mathcal{A}_1(v_-) - \mathcal{A}_1(v_+)}{1 - \mathcal{A}_1(v_-)} \le \Delta r(s, t)$
for all $s, t \in \mathbb{R}$. -/
theorem cylLaplacianR_ge_of_isVShapedDelayGradientFlow
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) {v_minus v_plus : SymplectizationLoop I M}
    (hv_minus_crit : IsCriticalPoint α 1 v_minus)
    (hv_minus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atBot
      (𝓝 (loopTangentLift v_minus)))
    (hv_plus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atTop
      (𝓝 (loopTangentLift v_plus)))
    (s t : ℝ) :
    -(actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_minus) ≤
      cylLaplacianR w s t := by
  have hlapl := cylLaplacianR_ge_neg_deriv_cylTau hα hJ hw s t
  have htau := deriv_cylTau_le_of_isVShapedDelayGradientFlow hα hJ hw hv_minus_crit
    hv_minus_lim hv_plus_lim s
  have hneg : -(actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_minus) =
      -((actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_minus)) :=
    neg_div _ _
  linarith

/-- Asymptotic period formulation of the cylinder Laplacian lower bound: when both $v_-$ and $v_+$
are critical points of $\mathcal{A}_1$, the uniform lower bound equals
$1 - e^{(v_+(0)).1 - (v_-(0)).1} \le \Delta r(s, t)$ for all $s, t \in \mathbb{R}$. -/
theorem cylLaplacianR_ge_one_sub_exp_sub_of_isCriticalPoint
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) {w : SymplectizationCylinder I M}
    (hw : IsVShapedDelayGradientFlow α J w) {v_minus v_plus : SymplectizationLoop I M}
    (hv_minus_crit : IsCriticalPoint α 1 v_minus)
    (hv_plus_crit : IsCriticalPoint α 1 v_plus)
    (hv_minus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atBot
      (𝓝 (loopTangentLift v_minus)))
    (hv_plus_lim : Tendsto (fun s ↦ loopTangentLift (cylSlice w s)) atTop
      (𝓝 (loopTangentLift v_plus)))
    (s t : ℝ) :
    1 - Real.exp ((v_plus 0).1 - (v_minus 0).1) ≤ cylLaplacianR w s t := by
  have hbound := cylLaplacianR_ge_of_isVShapedDelayGradientFlow hα hJ hw hv_minus_crit
    hv_minus_lim hv_plus_lim s t
  have ha_minus : actionOne α v_minus = 1 - Real.exp (v_minus 0).1 := by
    have h1 : actionOne α v_minus = actionTheta α 1 v_minus := by
      rw [actionOne_eq, actionTheta_def]; simp
    rw [h1, actionTheta_eq_of_isCriticalPoint hα hv_minus_crit]
  have ha_plus : actionOne α v_plus = 1 - Real.exp (v_plus 0).1 := by
    have h1 : actionOne α v_plus = actionTheta α 1 v_plus := by
      rw [actionOne_eq, actionTheta_def]; simp
    rw [h1, actionTheta_eq_of_isCriticalPoint hα hv_plus_crit]
  have hrew : -(actionOne α v_minus - actionOne α v_plus) / (1 - actionOne α v_minus) =
      1 - Real.exp ((v_plus 0).1 - (v_minus 0).1) := by
    rw [ha_minus, ha_plus, Real.exp_sub]
    have hexp_ne : Real.exp (v_minus 0).1 ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  linarith

end AsymptoticLaplacianBound

end Papers.arxiv_2206_06735
