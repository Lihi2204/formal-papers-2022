module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01055.Defs
public import TauCeti.Analysis.PDE.Wave.DAlembert

import PaperLib.Analysis.Wave.Duhamel
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Duhamel Representation, Finite Propagation Speed, and Slice Bounds

This module develops the one-dimensional Duhamel representation, nonlinear finite speed of
propagation, free edge-moment slice identity, and characteristic nonlinear lower bound for
classical forward-time solutions of the $(1 + 1)$-dimensional cosmological wave equation
$$\partial_t^2 u = \alpha (\partial_x u)^2 + \partial_x^2 u$$
on $[0, T) \times \mathbb{R}$ (`main.tex`, Appendix B).

## Main declarations

- **Regularity extraction from `IsCosmologicalWaveSolBefore`**:
  `Papers.arxiv_2205_01055.contDiff_one_initial_disp_of_isCosmologicalWaveSolBefore`,
  `Papers.arxiv_2205_01055.continuous_initial_vel_of_isCosmologicalWaveSolBefore`,
  `Papers.arxiv_2205_01055.continuousOn_deriv_space_of_isCosmologicalWaveSolBefore`.
- **Inhomogeneous 1D d'Alembert / Duhamel representation**:
  `Papers.arxiv_2205_01055.eq_dAlembert_add_duhamel_of_isCosmologicalWaveSolBefore`,
  `Papers.arxiv_2205_01055.eq_dAlembert_add_half_duhamel_of_normalized`.
- **Nonlinear finite speed of propagation**:
  `Papers.arxiv_2205_01055.eq_zero_and_deriv_eq_zero_of_isCosmologicalWaveSolBefore`.
- **Free edge-moment slice identity**:
  `Papers.arxiv_2205_01055.integral_dAlembert_eq_integral_edgeWaveMoment`.
- **Characteristic slice lower bound**:
  `Papers.arxiv_2205_01055.le_waveNonlinearSlice`,
  `Papers.arxiv_2205_01055.le_waveNonlinearSlice_of_isCosmologicalWaveSolBefore`.

## Source correspondence

`main.tex` (`arXiv:2205.01055`):
- Lines 800–801, 996–997: `eq_zero_and_deriv_eq_zero_of_isCosmologicalWaveSolBefore`.
- `\label{eq:uxt}` (lines 813–820): `eq_dAlembert_add_duhamel_of_isCosmologicalWaveSolBefore`,
  `eq_dAlembert_add_half_duhamel_of_normalized`.
- Lines 821–835: `integral_dAlembert_eq_integral_edgeWaveMoment`.
- `\label{lem:3}` (lines 842–846, lines 990–1066): `le_waveNonlinearSlice`,
  `le_waveNonlinearSlice_of_isCosmologicalWaveSolBefore`.

## Formalization notes

In the proof of `\label{lem:3}` (`main.tex` lines 1013–1043), the source writes the
time-threshold cutoff in the domain decomposition as `t - X_0` on lines 1014, 1020, and 1026
whereas the matching integral limit on line 1037 (and the compatibility condition
`2t - \tau + X_0 \le \tau + X`) uses `t - X_1` with `X_1 = (X - X_0)/2`, and line 1027 writes
`\tau + x` for `\tau + X`. The formalized bound `le_waveNonlinearSlice` avoids this case split
via Tonelli's theorem and holds for all `t \ge 0` without assuming finite support of `u_x`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set TauCeti.PDE intervalIntegral
open scoped ContDiff Topology

/-! ### 1. Regularity Extraction and Interior Second-Partial Structure -/

section Regularity

private lemma uniqueDiffOn_slab (T : ℝ) :
    UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set ℝ)) :=
  UniqueDiffOn.prod (uniqueDiffOn_Ico 0 T) uniqueDiffOn_univ

private lemma fderivWithin_slab_apply_zero_one {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α β T f g u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    deriv (u t) x = fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (t, x) (0, 1) := by
  have hc1 := (isCosmologicalWaveSolBefore_iff.1 h).2.1
  have hmem : ((t, x) : ℝ × ℝ) ∈ Ico 0 T ×ˢ (univ : Set ℝ) := ⟨ht, trivial⟩
  have hdiff := (hc1.differentiableOn one_ne_zero (t, x) hmem).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (t, y)) (0, 1) univ x :=
    (TauCeti.hasDerivAt_prodMk_right t x).hasDerivWithinAt
  have hcomp := hdiff.comp_hasDerivWithinAt x hline fun y _ ↦ ⟨ht, trivial⟩
  exact (hasDerivWithinAt_univ.1 hcomp).deriv

private lemma fderivWithin_slab_zero_apply_one_zero {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α β T f g u) (x : ℝ) :
    g x = fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (0, x) (1, 0) := by
  rcases isCosmologicalWaveSolBefore_iff.1 h with ⟨hT, hc1, _, _, hg, _⟩
  have hmem : ((0, x) : ℝ × ℝ) ∈ Ico 0 T ×ˢ (univ : Set ℝ) := ⟨⟨le_rfl, hT⟩, trivial⟩
  have hdiff := (hc1.differentiableOn one_ne_zero (0, x) hmem).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, x)) (1, 0) (Ico 0 T) 0 :=
    (TauCeti.hasDerivAt_prodMk_left (0 : ℝ) x).hasDerivWithinAt
  have hcomp := hdiff.comp_hasDerivWithinAt 0 hline fun t ht ↦
    (⟨ht, trivial⟩ : (t, x) ∈ Ico 0 T ×ˢ (univ : Set ℝ))
  have huniq : UniqueDiffWithinAt ℝ (Ico 0 T) 0 := uniqueDiffOn_Ico 0 T 0 ⟨le_rfl, hT⟩
  exact huniq.eq_deriv (Ico 0 T) ((hg x).mono Ico_subset_Ici_self) hcomp

private lemma fderivWithin_slab_eq_fderiv_of_mem_Ioo {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α β T f g u) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (t, x) = fderiv ℝ (uncurry u) (t, x) := by
  have hc2 := (isCosmologicalWaveSolBefore_iff.1 h).2.2.1
  have hS0 : IsOpen (Ioo 0 T ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hUdiff : DifferentiableAt ℝ (uncurry u) (t, x) :=
    (hc2.differentiableOn (by norm_num) (t, x) ⟨ht, trivial⟩).differentiableAt
      (hS0.mem_nhds ⟨ht, trivial⟩)
  exact hUdiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_slab T (t, x) ⟨Ioo_subset_Ico_self ht, trivial⟩)

private lemma interior_second_partials_pde {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α β T f g u) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ) :
    fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (1, 0) (1, 0) =
        α * (deriv (u t) x) ^ 2 + β * fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (0, 1) (0, 1) ∧
      fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ (uncurry u)) (t, x) (0, 1) (1, 0) := by
  rcases isCosmologicalWaveSolBefore_iff.1 h with ⟨_, _, hc2, _, _, hpde⟩
  set U := uncurry u
  have hS0 : IsOpen (Ioo 0 T ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hU2 : ContDiffAt ℝ 2 U (t, x) := hc2.contDiffAt (hS0.mem_nhds ⟨ht, trivial⟩)
  have hD : DifferentiableAt ℝ (fderiv ℝ U) (t, x) :=
    (hU2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have ht_ev : deriv (fun r ↦ u r x) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ U (s, x) (1, 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hUs : DifferentiableAt ℝ U (s, x) :=
      (hc2.differentiableOn (by norm_num) (s, x) ⟨hs, trivial⟩).differentiableAt
        (hS0.mem_nhds ⟨hs, trivial⟩)
    exact (TauCeti.hasDerivAt_parameterCurve_uncurry hUs).deriv
  have hx_eq : deriv (u t) = fun y ↦ fderiv ℝ U (t, y) (0, 1) := by
    ext y
    have hUy : DifferentiableAt ℝ U (t, y) :=
      (hc2.differentiableOn (by norm_num) (t, y) ⟨ht, trivial⟩).differentiableAt
        (hS0.mem_nhds ⟨ht, trivial⟩)
    exact (TauCeti.hasDerivAt_timeSlice_uncurry hUy).deriv
  have hpde' := hpde t ht x
  rw [ht_ev.deriv_eq, hx_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hD (1, 0)).deriv,
    (TauCeti.hasDerivAt_fderiv_apply_snd hD (0, 1)).deriv, ← hx_eq] at hpde'
  exact ⟨hpde', (hU2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)⟩

/-- The initial displacement `f` of a classical cosmological wave solution on $[0, T) \times
\mathbb{R}$ is continuously differentiable ($C^1$) on $\mathbb{R}$. -/
theorem contDiff_one_initial_disp_of_isCosmologicalWaveSolBefore
    {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α β T f g u) : ContDiff ℝ 1 f := by
  rcases isCosmologicalWaveSolBefore_iff.1 h with ⟨hT, hc1, _, hf, _, _⟩
  have hf_eq : f = fun x ↦ uncurry u (0, x) := funext fun x ↦ (hf x).symm
  rw [hf_eq, ← contDiffOn_univ]
  exact hc1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ ↦ ⟨⟨le_rfl, hT⟩, trivial⟩

/-- The initial velocity `g` of a classical cosmological wave solution on $[0, T) \times
\mathbb{R}$ is continuous on $\mathbb{R}$. -/
theorem continuous_initial_vel_of_isCosmologicalWaveSolBefore
    {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α β T f g u) : Continuous g := by
  rcases isCosmologicalWaveSolBefore_iff.1 h with ⟨hT, hc1, _, _, _, _⟩
  have hD : ContinuousOn (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ)) (Ico 0 T ×ˢ univ) :=
    hc1.continuousOn_fderivWithin (uniqueDiffOn_slab T) le_rfl
  have hg_eq : g = fun x ↦ fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (0, x) (1, 0) :=
    funext (fderivWithin_slab_zero_apply_one_zero h)
  rw [hg_eq]
  exact continuousOn_univ.1
    ((hD.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨⟨le_rfl, hT⟩, trivial⟩).clm_apply continuousOn_const)

/-- The spatial derivative `(t, x) ↦ deriv (u t) x` of a classical cosmological wave solution on
$[0, T) \times \mathbb{R}$ is jointly continuous on $[0, T) \times \mathbb{R}$. -/
theorem continuousOn_deriv_space_of_isCosmologicalWaveSolBefore
    {α β T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α β T f g u) :
    ContinuousOn (uncurry fun t x ↦ deriv (u t) x) (Ico 0 T ×ˢ univ) := by
  rcases isCosmologicalWaveSolBefore_iff.1 h with ⟨_, hc1, _, _, _, _⟩
  have hD : ContinuousOn (fun p ↦ fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) p (0, 1))
      (Ico 0 T ×ˢ univ) :=
    (hc1.continuousOn_fderivWithin (uniqueDiffOn_slab T) le_rfl).clm_apply continuousOn_const
  exact hD.congr fun p hp ↦ fderivWithin_slab_apply_zero_one h hp.1 p.2

end Regularity

/-! ### 2. Parametric Interval Integral Continuity Helper -/

section ParametricIntegrals

private lemma continuousOn_intervalIntegral_Icc {a b : ℝ} (H : ℝ → ℝ → ℝ)
    (hH : ContinuousOn (uncurry H) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, H p.1 y) (Icc a b ×ˢ univ) := by
  intro ⟨t₀, z₀⟩ ht₀
  set R : ℝ := |z₀| + 1
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-R) R
  have hz₀_R : z₀ ∈ Icc (-R) R := ⟨by linarith [neg_abs_le z₀], by linarith [le_abs_self z₀]⟩
  have hK_nhds : K ∈ 𝓝[Icc a b ×ˢ univ] (t₀, z₀) :=
    mem_nhdsWithin.2 ⟨univ ×ˢ Ioo (-R) R, isOpen_univ.prod isOpen_Ioo,
      ⟨trivial, by linarith [neg_abs_le z₀], by linarith [le_abs_self z₀]⟩,
      fun _ hp ↦ ⟨hp.2.1, Ioo_subset_Icc_self hp.1.2⟩⟩
  have hHK : ContinuousOn (uncurry H) K := hH.mono (prod_mono Subset.rfl (subset_univ _))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hHK
  set M : ℝ := max M₀ 0
  have h1 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..z₀, H p.1 y) K (t₀, z₀) := by
    have hswap : ContinuousOn (uncurry fun y t ↦ H t y) (Icc (-R) R ×ˢ Icc a b) :=
      hHK.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
    have hc := intervalIntegral.continuousOn_integral_upper_of_continuousOn
      (a := (0 : ℝ)) (s := fun _ ↦ z₀) hswap
      ⟨by linarith [abs_nonneg z₀], by linarith [abs_nonneg z₀]⟩ continuousOn_const
      (fun _ _ ↦ hz₀_R)
    exact (hc t₀ ht₀.1).comp
      (continuous_fst.continuousWithinAt : ContinuousWithinAt Prod.fst K (t₀, z₀))
      fun _ hp ↦ hp.1
  have h2 : Tendsto (fun p : ℝ × ℝ ↦ ∫ y in z₀..p.2, H p.1 y) (𝓝[K] (t₀, z₀)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
      (g := fun p : ℝ × ℝ ↦ M * |p.2 - z₀|) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact norm_integral_le_of_norm_le_const fun y hy ↦ (hM₀ (p.1, y)
        ⟨hp.1, uIcc_subset_Icc hz₀_R hp.2 (uIoc_subset_uIcc hy)⟩).trans (le_max_left _ _)
    · have hlim : Tendsto (fun p : ℝ × ℝ ↦ M * |p.2 - z₀|) (𝓝 (t₀, z₀)) (𝓝 (M * |z₀ - z₀|)) :=
        ((continuous_const.mul (continuous_snd.sub continuous_const).abs).continuousAt).tendsto
      rw [sub_self, abs_zero, mul_zero] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
  have heq : (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, H p.1 y) =ᶠ[𝓝[K] (t₀, z₀)]
      fun p : ℝ × ℝ ↦ (∫ y in (0 : ℝ)..z₀, H p.1 y) + ∫ y in z₀..p.2, H p.1 y := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hu : Continuous (H p.1) := continuousOn_univ.1 <|
      hH.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hp.1, trivial⟩
    exact (integral_add_adjacent_intervals (hu.intervalIntegrable _ _)
      (hu.intervalIntegrable _ _)).symm
  have hsum : Tendsto (fun p : ℝ × ℝ ↦ (∫ y in (0 : ℝ)..z₀, H p.1 y) + ∫ y in z₀..p.2, H p.1 y)
      (𝓝[K] (t₀, z₀)) (𝓝 (∫ y in (0 : ℝ)..z₀, H t₀ y)) := by
    simpa only [add_zero] using h1.tendsto.add h2
  exact (hsum.congr' heq.symm).mono_left (nhdsWithin_le_iff.2 hK_nhds)

end ParametricIntegrals

/-! ### 3. Inhomogeneous 1D d'Alembert / Duhamel Representation -/

section Duhamel

private lemma eq_dAlembert_add_duhamel_eps {α T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α 1 T f g u) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ)
    {ε : ℝ} (hε : ε ∈ Ioo 0 t) :
    u t x = (1 / 2) * (u ε (x + t - ε) + u ε (x - t + ε)) +
        (1 / 2) * (∫ y in (x - t + ε)..(x + t - ε),
          fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (ε, y) (1, 0)) +
        (α / 2) * ∫ τ in ε..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2 := by
  rcases isCosmologicalWaveSolBefore_iff.1 h with ⟨_, _, hc2, _, _, _⟩
  have hεT : ε ∈ Ioo 0 T := ⟨hε.1, hε.2.trans ht.2⟩
  have hshift := h.timeShift hεT
  let uε : ℝ → ℝ → ℝ := fun s y ↦ u (ε + s) y
  let wε : ℝ → ℝ → ℝ := fun s y ↦ α * (deriv (uε s) y) ^ 2
  have huε : ContDiffOn ℝ 2 (uncurry uε) (Ico 0 (T - ε) ×ˢ univ) :=
    hc2.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd :
        ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (ε + p.1, p.2))).contDiffOn
      fun p hp ↦ ⟨⟨by linarith [hε.1, hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
  have hwε : ContinuousOn (uncurry wε) (Ico 0 (T - ε) ×ˢ univ) :=
    continuousOn_const.mul ((continuousOn_deriv_space_of_isCosmologicalWaveSolBefore hshift).pow 2)
  have hd : ∀ y : ℝ, HasDerivAt (fun s ↦ uε s y) (fderiv ℝ (uncurry u) (ε, y) (1, 0)) 0 :=
    fun y ↦ by
      have hUε : DifferentiableAt ℝ (uncurry u) (ε, y) :=
        (hc2.differentiableOn (by norm_num) (ε, y) ⟨hεT, trivial⟩).differentiableAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hεT, trivial⟩)
      simpa only [Function.comp_def, id_eq, mul_one] using
        (TauCeti.hasDerivAt_parameterCurve_uncurry hUε).comp_of_eq (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add ε) (add_zero ε).symm
  have hrep := TauCeti.PDE.eq_dAlembert_add_waveDuhamel_of_Ico_deriv huε hwε
    (fun s hs y ↦ by
      rw [(isCosmologicalWaveSolBefore_iff.1 hshift).2.2.2.2.2 s hs y]; dsimp [wε]; ring)
    (fun y ↦ (hd y).differentiableAt) ⟨sub_nonneg.2 hε.2.le, sub_lt_sub_right ht.2 ε⟩ x
  have hvel0 : (fun y ↦ deriv (fun s ↦ uε s y) 0) =
      fun y ↦ fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (ε, y) (1, 0) :=
    funext fun y ↦ by rw [(hd y).deriv, fderivWithin_slab_eq_fderiv_of_mem_Ioo h hεT y]
  have hdA : dAlembert (uε 0) (fun y ↦ deriv (fun s ↦ uε s y) 0) (t - ε) x =
      (1 / 2) * (u ε (x + t - ε) + u ε (x - t + ε)) +
        (1 / 2) * (∫ y in (x - t + ε)..(x + t - ε),
          fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (ε, y) (1, 0)) := by
    rw [show uε 0 = u ε from funext fun y ↦ by simp [uε], hvel0, dAlembert_def]
    simp only [smul_eq_mul, show x + (t - ε) = x + t - ε by ring,
      show x - (t - ε) = x - t + ε by ring]
    norm_num
  have hduh : waveDuhamel wε (t - ε) x =
      (α / 2) * ∫ τ in ε..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2 := by
    rw [waveDuhamel_def, smul_eq_mul]
    have h1 : ∀ s, (∫ ξ in x - (t - ε) + s..x + (t - ε) - s, wε s ξ) =
        α * ∫ ξ in x - t + (ε + s)..x + t - (ε + s), (deriv (u (ε + s)) ξ) ^ 2 := fun s ↦ by
      dsimp [wε, uε]
      rw [intervalIntegral.integral_const_mul,
        show x - (t - ε) + s = x - t + (ε + s) by ring,
        show x + (t - ε) - s = x + t - (ε + s) by ring]
    simp_rw [h1, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_add_left (f := fun τ ↦
      ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2) ε]
    simp only [add_zero, add_sub_cancel]; ring
  rw [show uε (t - ε) x = u t x by dsimp [uε]; ring_nf, hdA, hduh] at hrep
  exact hrep

/-- **Inhomogeneous 1D d'Alembert / Duhamel representation.** Every classical forward-time
solution of $\partial_t^2 u = \alpha (\partial_x u)^2 + \partial_x^2 u$ on $[0, T) \times
\mathbb{R}$ satisfies
$$u(t, x) = \mathrm{dAlembert}\,f\,g\,t\,x + \frac{\alpha}{2} \int_0^t
  \int_{x - t + \tau}^{x + t - \tau} (\partial_x u(\tau, \xi))^2\,\mathrm{d}\xi\,\mathrm{d}\tau$$
for all $t \in [0, T)$ and $x \in \mathbb{R}$. -/
theorem eq_dAlembert_add_duhamel_of_isCosmologicalWaveSolBefore
    {α T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α 1 T f g u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    u t x = dAlembert f g t x +
      (α / 2) * ∫ τ in (0 : ℝ)..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [(isCosmologicalWaveSolBefore_iff.1 h).2.2.2.1 x]
  have ht_oo : t ∈ Ioo 0 T := ⟨ht_pos, ht.2⟩
  rcases isCosmologicalWaveSolBefore_iff.1 h with ⟨_, hc1, _, hf, _, _⟩
  set U := uncurry u
  set S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  have hD_cont : ContinuousOn (fun p ↦ fderivWithin ℝ U S p (1, 0)) S :=
    (hc1.continuousOn_fderivWithin (uniqueDiffOn_slab T) le_rfl).clm_apply continuousOn_const
  have hv_cont : ContinuousOn (uncurry fun τ ξ ↦ (deriv (u τ) ξ) ^ 2) S :=
    (continuousOn_deriv_space_of_isCosmologicalWaveSolBefore h).pow 2
  have hmaps1 : MapsTo (fun ε ↦ x - t + ε) (Icc 0 t) (Icc (x - t) (x + t)) :=
    fun ε hε ↦ ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hmaps2 : MapsTo (fun ε ↦ x + t - ε) (Icc 0 t) (Icc (x - t) (x + t)) :=
    fun ε hε ↦ ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hnhds_Icc : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 t] 0 := nhdsWithin_le_iff.2
    (mem_nhdsWithin.2 ⟨Iio t, isOpen_Iio, ht_pos, fun _ hy ↦ ⟨hy.2.le, hy.1.le⟩⟩)
  have hG_cont : ContinuousOn (fun τ ↦ ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2)
      (Icc 0 t) :=
    intervalIntegral.continuousOn_integral_of_continuousOn
      (hv_cont.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun _ hp ↦ ⟨⟨hp.2.1, hp.2.2.trans_lt ht.2⟩, trivial⟩)
      (continuousOn_const.add continuousOn_id) (continuousOn_const.sub continuousOn_id)
      hmaps1 hmaps2
  have hlim_u1 : Tendsto (fun ε ↦ u ε (x + t - ε)) (𝓝[>] 0) (𝓝 (f (x + t))) := by
    have hc := (hc1.continuousOn.comp
      (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id) :
        ContinuousOn (fun ε ↦ (ε, x + t - ε)) (Icc 0 t))
      fun _ hε ↦ ⟨⟨hε.1, hε.2.trans_lt ht.2⟩, trivial⟩) 0 ⟨le_rfl, ht_pos.le⟩
    simpa [Function.comp_def, U, hf (x + t)] using hc.tendsto.mono_left hnhds_Icc
  have hlim_u2 : Tendsto (fun ε ↦ u ε (x - t + ε)) (𝓝[>] 0) (𝓝 (f (x - t))) := by
    have hc := (hc1.continuousOn.comp
      (continuousOn_id.prodMk (continuousOn_const.add continuousOn_id) :
        ContinuousOn (fun ε ↦ (ε, x - t + ε)) (Icc 0 t))
      fun _ hε ↦ ⟨⟨hε.1, hε.2.trans_lt ht.2⟩, trivial⟩) 0 ⟨le_rfl, ht_pos.le⟩
    simpa [Function.comp_def, U, hf (x - t)] using hc.tendsto.mono_left hnhds_Icc
  have hlim_Q : Tendsto
      (fun ε ↦ ∫ y in (x - t + ε)..(x + t - ε), fderivWithin ℝ U S (ε, y) (1, 0))
      (𝓝[>] 0) (𝓝 (∫ y in (x - t)..(x + t), g y)) := by
    have hQ_cont : ContinuousOn
        (fun ε ↦ ∫ y in (x - t + ε)..(x + t - ε), fderivWithin ℝ U S (ε, y) (1, 0)) (Icc 0 t) :=
      intervalIntegral.continuousOn_integral_of_continuousOn
        (F := fun y ε ↦ fderivWithin ℝ U S (ε, y) (1, 0)) (A := x - t) (B := x + t)
        (hD_cont.comp (continuousOn_snd.prodMk continuousOn_fst)
          fun _ hp ↦ ⟨⟨hp.2.1, hp.2.2.trans_lt ht.2⟩, trivial⟩)
        (continuousOn_const.add continuousOn_id) (continuousOn_const.sub continuousOn_id)
        hmaps1 hmaps2
    simpa [U, S, ← fderivWithin_slab_zero_apply_one_zero h] using
      (hQ_cont 0 ⟨le_rfl, ht_pos.le⟩).tendsto.mono_left hnhds_Icc
  have hlim_nl : Tendsto
      (fun ε ↦ ∫ τ in ε..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2)
      (𝓝[>] 0)
      (𝓝 (∫ τ in (0 : ℝ)..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2)) := by
    have hnl_cont : ContinuousOn
        (fun ε ↦ ∫ τ in ε..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2) (Icc 0 t) :=
      intervalIntegral.continuousOn_integral_of_continuousOn
        (F := fun τ _ ↦ ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2)
        (A := 0) (B := t) (hG_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
        continuousOn_id continuousOn_const (fun _ h ↦ h) (fun _ _ ↦ ⟨ht_pos.le, le_rfl⟩)
    exact (hnl_cont 0 ⟨le_rfl, ht_pos.le⟩).tendsto.mono_left hnhds_Icc
  have hlim_rhs : Tendsto (fun ε ↦
      (1 / 2) * (u ε (x + t - ε) + u ε (x - t + ε)) +
        (1 / 2) * (∫ y in (x - t + ε)..(x + t - ε), fderivWithin ℝ U S (ε, y) (1, 0)) +
        (α / 2) * ∫ τ in ε..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (dAlembert f g t x +
        (α / 2) * ∫ τ in (0 : ℝ)..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2)) := by
    rw [show dAlembert f g t x = (1 / 2) * (f (x + t) + f (x - t)) +
        (1 / 2) * ∫ y in (x - t)..(x + t), g y by rw [dAlembert_def]; simp [smul_eq_mul]]
    exact (((hlim_u1.add hlim_u2).const_mul (1 / 2)).add (hlim_Q.const_mul (1 / 2))).add
      (hlim_nl.const_mul (α / 2))
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
    exact eq_dAlembert_add_duhamel_eps h ht_oo x hε)) hlim_rhs

/-- Normalized ($u_{tt} - u_{xx} = u_x^2$) inhomogeneous d'Alembert / Duhamel representation. -/
theorem eq_dAlembert_add_half_duhamel_of_normalized
    {T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore 1 1 T f g u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    u t x = dAlembert f g t x +
      (1 / 2) * ∫ τ in (0 : ℝ)..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2 :=
  eq_dAlembert_add_duhamel_of_isCosmologicalWaveSolBefore h ht x

end Duhamel

/-! ### 4. Nonlinear Finite Speed of Propagation -/

section FiniteSpeed

private lemma energy_eq_zero_on_cone {α T X t₀ : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α 1 T f g u)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (ht₀ : t₀ ∈ Ioo 0 T) {x₀ : ℝ} (hx₀ : t₀ + X < |x₀|) :
    ∀ t ∈ Icc 0 t₀,
      (1 / 2) * ∫ y in (x₀ - (t₀ - t))..(x₀ + (t₀ - t)),
        ((fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (t, y) (1, 0)) ^ 2 +
          (deriv (u t) y) ^ 2) = 0 := by
  rcases isCosmologicalWaveSolBefore_iff.1 h with ⟨hT, hc1, hc2, hf, _, _⟩
  set U := uncurry u
  set S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  set S₀ : Set (ℝ × ℝ) := Ioo 0 T ×ˢ univ
  have hS₀ : IsOpen S₀ := isOpen_Ioo.prod isOpen_univ
  let a : ℝ → ℝ := fun t ↦ x₀ - (t₀ - t)
  let b : ℝ → ℝ := fun t ↦ x₀ + (t₀ - t)
  let e : ℝ × ℝ → ℝ := fun p ↦ (fderivWithin ℝ U S p (1, 0)) ^ 2 + (deriv (u p.1) p.2) ^ 2
  let E : ℝ → ℝ := fun t ↦ (1 / 2) * ∫ y in a t..b t, e (t, y)
  have he_cont : ContinuousOn e S := by
    have hD : ContinuousOn (fun p ↦ fderivWithin ℝ U S p (1, 0)) S :=
      (hc1.continuousOn_fderivWithin (uniqueDiffOn_slab T) le_rfl).clm_apply continuousOn_const
    exact (hD.pow 2).add ((continuousOn_deriv_space_of_isCosmologicalWaveSolBefore h).pow 2)
  have hE_cont : ContinuousOn E (Icc 0 t₀) :=
    continuousOn_const.mul <| intervalIntegral.continuousOn_integral_of_continuousOn
      (A := x₀ - t₀) (B := x₀ + t₀) (t₁ := 0) (t₂ := t₀)
      (he_cont.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun _ hp ↦ ⟨⟨hp.2.1, hp.2.2.trans_lt ht₀.2⟩, trivial⟩)
      (continuousOn_const.sub (continuousOn_const.sub continuousOn_id))
      (continuousOn_const.add (continuousOn_const.sub continuousOn_id))
      (fun t ht ↦ ⟨by dsimp [a]; linarith [ht.1], by dsimp [a]; linarith [ht.2, ht₀.1]⟩)
      (fun t ht ↦ ⟨by dsimp [b]; linarith [ht.2, ht₀.1], by dsimp [b]; linarith [ht.1]⟩)
  have hE0 : E 0 = 0 := by
    dsimp [E, a, b]
    have hzero : ∀ y ∈ uIcc (x₀ - (t₀ - 0)) (x₀ + (t₀ - 0)), e (0, y) = 0 := by
      intro y hy
      rw [uIcc_of_le (by linarith [ht₀.1])] at hy
      have hy_abs : X < |y| := by
        have h1 : |y - x₀| ≤ t₀ := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h2 : |x₀| - |y| ≤ |x₀ - y| := abs_sub_abs_le_abs_sub x₀ y
        rw [abs_sub_comm] at h2; linarith
      have hgy : fderivWithin ℝ U S (0, y) (1, 0) = 0 := by
        rw [← fderivWithin_slab_zero_apply_one_zero h]; exact hg_supp y hy_abs.le
      have hfy_deriv : deriv (u 0) y = 0 := by
        rw [show u 0 = f from funext hf]
        have hnhds : f =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy_abs] with z hz
          exact hf_supp z (le_of_lt hz)
        rw [hnhds.deriv_eq, deriv_const]
      dsimp [e]; rw [hgy, hfy_deriv]; norm_num
    rw [integral_congr hzero, intervalIntegral.integral_zero, mul_zero]
  have hEn : ∀ t ∈ Icc 0 t₀, 0 ≤ E t := fun t ht ↦
    mul_nonneg (by norm_num) (integral_nonneg (by dsimp [a, b]; linarith [ht.2])
      fun _ _ ↦ by dsimp [e]; positivity)
  have hK_sub : Icc 0 t₀ ×ˢ Icc (x₀ - t₀) (x₀ + t₀) ⊆ S :=
    prod_mono (fun _ ht ↦ ⟨ht.1, ht.2.trans_lt ht₀.2⟩) (subset_univ _)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (((continuousOn_deriv_space_of_isCosmologicalWaveSolBefore h).const_mul α).mono hK_sub)
  set M : ℝ := max M₀ 0
  have hE_deriv : ∀ t ∈ Ioo 0 t₀, DifferentiableAt ℝ E t ∧ deriv E t ≤ M * E t := by
    intro t ht
    have ht₀' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans ht₀.2⟩
    let G : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ U p (1, 0)) ^ 2 + (fderiv ℝ U p (0, 1)) ^ 2
    have hD_c1 : ContDiffOn ℝ 1 (fderiv ℝ U) S₀ := hc2.fderiv_of_isOpen hS₀ (by norm_num)
    have hG_c1 : ContDiffOn ℝ 1 G S₀ :=
      ((hD_c1.clm_apply contDiffOn_const).pow 2).add ((hD_c1.clm_apply contDiffOn_const).pow 2)
    let G₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ G p (1, 0)
    have hG_deriv : ∀ p ∈ S₀, HasDerivAt (fun s ↦ G (s, p.2)) (G₁ p) p.1 := fun p hp ↦ by
      have hd := ((hG_c1.differentiableOn one_ne_zero p hp).differentiableAt
        (hS₀.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt p.1 (TauCeti.hasDerivAt_prodMk_left p.1 p.2)
      exact hd
    have hE_eq_S0 : E =ᶠ[𝓝 t] fun s ↦ (1 / 2) * ∫ y in a s..b s, G (s, y) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀'] with s hs
      refine congrArg ((1 / 2 : ℝ) * ·) (integral_congr fun y _ ↦ ?_)
      dsimp [e, G]
      rw [fderivWithin_slab_eq_fderiv_of_mem_Ioo h hs y,
        fderivWithin_slab_apply_zero_one h (Ioo_subset_Ico_self hs) y,
        fderivWithin_slab_eq_fderiv_of_mem_Ioo h hs y]
    set δ : ℝ := min t (t₀ - t) / 2
    have hmem : ∀ τ ∈ Icc (t - δ) (t + δ), ∀ y : ℝ, (τ, y) ∈ S₀ := fun τ hτ y ↦
      ⟨⟨by dsimp [δ] at hτ; linarith [hτ.1, ht.1, min_le_left t (t₀ - t)],
        by dsimp [δ] at hτ; linarith [hτ.2, ht.2, min_le_right t (t₀ - t), ht₀.2]⟩, trivial⟩
    have hI := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := fun y τ ↦ G (τ, y)) (Ft := fun y τ ↦ G₁ (τ, y)) (r := a) (s := b)
      (A := x₀ - t₀ - 1) (B := x₀ + t₀ + 1) (δ := δ)
      (by dsimp [δ]; linarith [ht.1, ht.2, lt_min ht.1 (sub_pos.2 ht.2)])
      (hG_c1.continuousOn.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun p hp ↦ hmem p.2 hp.2 p.1)
      (((hG_c1.continuousOn_fderiv_of_isOpen hS₀ le_rfl).clm_apply continuousOn_const).comp
        (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦ hmem p.2 hp.2 p.1)
      (fun y _ τ hτ ↦ hG_deriv (τ, y) (hmem τ hτ y))
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
          exact ⟨by dsimp [a]; linarith [hτ.1, hτ.2, ht₀.1],
            by dsimp [a]; linarith [hτ.1, hτ.2, ht₀.1]⟩)
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
          exact ⟨by dsimp [b]; linarith [hτ.1, hτ.2, ht₀.1],
            by dsimp [b]; linarith [hτ.1, hτ.2, ht₀.1]⟩)
      ((((hasDerivAt_const t t₀).sub (hasDerivAt_id t)).const_sub x₀).congr_deriv (by ring) :
        HasDerivAt a 1 t)
      ((((hasDerivAt_const t t₀).sub (hasDerivAt_id t)).const_add x₀).congr_deriv (by ring) :
        HasDerivAt b (-1) t)
    have hEd_at : HasDerivAt E
        ((1 / 2) * ((-1 * G (t, b t) - 1 * G (t, a t)) + ∫ y in a t..b t, G₁ (t, y))) t :=
      ((hI.const_mul (1 / 2)).congr_of_eventuallyEq hE_eq_S0).congr_deriv (by ring)
    refine ⟨hEd_at.differentiableAt, ?_⟩
    rw [hEd_at.deriv]
    let u_t : ℝ → ℝ := fun y ↦ fderiv ℝ U (t, y) (1, 0)
    let u_x : ℝ → ℝ := fun y ↦ fderiv ℝ U (t, y) (0, 1)
    let w' : ℝ → ℝ := fun y ↦
      2 * fderiv ℝ (fderiv ℝ U) (t, y) (0, 1) (1, 0) * u_x y +
        2 * u_t y * fderiv ℝ (fderiv ℝ U) (t, y) (0, 1) (0, 1)
    have hD_at : ∀ y : ℝ, DifferentiableAt ℝ (fderiv ℝ U) (t, y) := fun y ↦
      ((hc2.contDiffAt (hS₀.mem_nhds ⟨ht₀', trivial⟩)).fderiv_right (m := 1)
        le_rfl).differentiableAt one_ne_zero
    have hw_deriv : ∀ y : ℝ, HasDerivAt (fun z ↦ 2 * u_t z * u_x z) (w' y) y := fun y ↦ by
      convert ((TauCeti.hasDerivAt_fderiv_apply_snd (hD_at y) (1, 0)).const_mul 2).fun_mul
        (TauCeti.hasDerivAt_fderiv_apply_snd (hD_at y) (0, 1)) using 1
    have hux_eq : ∀ y, deriv (u t) y = u_x y := fun y ↦ by
      rw [fderivWithin_slab_apply_zero_one h (Ioo_subset_Ico_self ht₀') y,
        fderivWithin_slab_eq_fderiv_of_mem_Ioo h ht₀' y]
    have hG₁_eq : ∀ y : ℝ, G₁ (t, y) = 2 * α * u_t y * (u_x y) ^ 2 + w' y := fun y ↦ by
      have hGs_eq : HasDerivAt (fun s ↦ G (s, y))
          (2 * u_t y * fderiv ℝ (fderiv ℝ U) (t, y) (1, 0) (1, 0) +
            2 * u_x y * fderiv ℝ (fderiv ℝ U) (t, y) (1, 0) (0, 1)) t := by
        have hut_s := TauCeti.hasDerivAt_fderiv_apply_fst (hD_at y) (1, 0)
        have hux_s := TauCeti.hasDerivAt_fderiv_apply_fst (hD_at y) (0, 1)
        convert (hut_s.fun_mul hut_s).fun_add (hux_s.fun_mul hux_s) using 1
        · ext s; dsimp [G]; ring
        · ring
      rw [(hG_deriv (t, y) ⟨ht₀', trivial⟩).unique hGs_eq,
        (interior_second_partials_pde h ht₀' y).1, (interior_second_partials_pde h ht₀' y).2,
        hux_eq y]
      dsimp [w']; ring
    have hslice : Continuous (fun y ↦ fderiv ℝ U (t, y)) := continuousOn_univ.1 <|
      (hc2.continuousOn_fderiv_of_isOpen hS₀ (by norm_num)).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨ht₀', trivial⟩
    have hux_c : Continuous u_x := hslice.clm_apply continuous_const
    have hut_c : Continuous u_t := hslice.clm_apply continuous_const
    have hw'_cont : Continuous w' := by
      have hslice2 : Continuous (fun y ↦ fderiv ℝ (fderiv ℝ U) (t, y)) := continuousOn_univ.1 <|
        (hD_c1.continuousOn_fderiv_of_isOpen hS₀ le_rfl).comp
          (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨ht₀', trivial⟩
      exact ((continuous_const.mul ((hslice2.clm_apply continuous_const).clm_apply
          continuous_const)).mul hux_c).add
        ((continuous_const.mul hut_c).mul
          ((hslice2.clm_apply continuous_const).clm_apply continuous_const))
    have hnl_c : Continuous (fun y ↦ 2 * α * u_t y * (u_x y) ^ 2) :=
      (continuous_const.mul hut_c).mul (hux_c.pow 2)
    simp_rw [hG₁_eq]
    rw [integral_add (hnl_c.intervalIntegrable _ _) (hw'_cont.intervalIntegrable _ _)]
    have hFTC_prod : ∫ y in a t..b t, w' y =
        2 * u_t (b t) * u_x (b t) - 2 * u_t (a t) * u_x (a t) :=
      integral_eq_sub_of_hasDerivAt (fun y _ ↦ hw_deriv y) (hw'_cont.intervalIntegrable _ _)
    have hbd_le : (-1 * G (t, b t) - 1 * G (t, a t)) +
        (2 * u_t (b t) * u_x (b t) - 2 * u_t (a t) * u_x (a t)) ≤ 0 := by
      rw [show (-1 * G (t, b t) - 1 * G (t, a t)) +
            (2 * u_t (b t) * u_x (b t) - 2 * u_t (a t) * u_x (a t)) =
            -((u_t (b t) - u_x (b t)) ^ 2 + (u_t (a t) + u_x (a t)) ^ 2) by
          dsimp [G, u_t, u_x]; ring]
      linarith [sq_nonneg (u_t (b t) - u_x (b t)), sq_nonneg (u_t (a t) + u_x (a t))]
    have hnl_le : (1 / 2) * ∫ y in a t..b t, 2 * α * u_t y * (u_x y) ^ 2 ≤ M * E t := by
      have hab : a t ≤ b t := by dsimp [a, b]; linarith [ht.2]
      rw [show (1 / 2) * ∫ y in a t..b t, 2 * α * u_t y * (u_x y) ^ 2 =
            ∫ y in a t..b t, α * u_t y * (u_x y) ^ 2 by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; ring,
        show M * E t = ∫ y in a t..b t, M * ((1 / 2) * e (t, y)) by
          dsimp [E]; rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_const_mul]]
      refine integral_mono_on hab
        ((hnl_c.const_mul (1 / 2)).congr (fun y ↦ by ring) |>.intervalIntegrable _ _)
        (((he_cont.comp (f := fun y : ℝ ↦ (t, y)) (continuousOn_const.prodMk continuousOn_id)
          fun y _ ↦ ⟨Ioo_subset_Ico_self ht₀', trivial⟩).const_mul (1 / 2)).const_mul
          M |>.intervalIntegrable_of_Icc hab)
        fun y hy ↦ ?_
      have hyK : (t, y) ∈ Icc 0 t₀ ×ˢ Icc (x₀ - t₀) (x₀ + t₀) :=
        ⟨Ioo_subset_Icc_self ht, ⟨by dsimp [a] at hy; linarith [hy.1, ht.1],
          by dsimp [b] at hy; linarith [hy.2, ht.1]⟩⟩
      have he_eq : e (t, y) = (u_t y) ^ 2 + (u_x y) ^ 2 := by
        dsimp [e, u_t, u_x]; rw [fderivWithin_slab_eq_fderiv_of_mem_Ioo h ht₀' y, hux_eq y]
      have h1 : α * u_t y * (u_x y) ^ 2 ≤ |α * u_x y| * |u_t y * u_x y| := by
        calc α * u_t y * (u_x y) ^ 2 = (α * u_x y) * (u_t y * u_x y) := by ring
          _ ≤ |(α * u_x y) * (u_t y * u_x y)| := le_abs_self _
          _ = |α * u_x y| * |u_t y * u_x y| := abs_mul _ _
      have h2 : |u_t y * u_x y| ≤ (1 / 2) * ((u_t y) ^ 2 + (u_x y) ^ 2) := by
        rw [abs_mul]; nlinarith [sq_nonneg (|u_t y| - |u_x y|), sq_abs (u_t y), sq_abs (u_x y)]
      have h3 : |α * u_x y| ≤ M := by
        rw [← hux_eq y]
        exact ((Real.norm_eq_abs _).symm.trans_le (hM₀ (t, y) hyK)).trans (le_max_left _ _)
      rw [he_eq]
      exact h1.trans (mul_le_mul h3 h2 (abs_nonneg _) (le_max_right _ _))
    rw [hFTC_prod]; linarith
  exact TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont (fun t ht ↦ (hE_deriv t ht).1)
    hE0 hEn (fun t ht ↦ (hE_deriv t ht).2)

private lemma deriv_time_and_space_eq_zero_of_lt {α T X : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α 1 T f g u)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ} (hx : t + X < |x|) :
    fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0) = 0 ∧ deriv (u t) x = 0 := by
  set t₀ : ℝ := min ((t + T) / 2) ((t + |x| - X) / 2)
  have ht_lt_t₀ : t < t₀ := lt_min (by linarith [ht.2]) (by linarith)
  have ht₀_mem : t₀ ∈ Ioo 0 T := ⟨ht.1.trans_lt ht_lt_t₀,
    (min_le_left _ _).trans_lt (by linarith [ht.2])⟩
  have ht₀_cone : t₀ + X < |x| := by linarith [min_le_right ((t + T) / 2) ((t + |x| - X) / 2)]
  have hE := energy_eq_zero_on_cone h hf_supp hg_supp ht₀_mem ht₀_cone t ⟨ht.1, ht_lt_t₀.le⟩
  have ha_lt_b : x - (t₀ - t) < x + (t₀ - t) := by linarith
  have hc1 := (isCosmologicalWaveSolBefore_iff.1 h).2.1
  have hcont : ContinuousOn (fun y ↦
      (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (t, y) (1, 0)) ^ 2 + (deriv (u t) y) ^ 2)
      (Icc (x - (t₀ - t)) (x + (t₀ - t))) := by
    have hD : ContinuousOn (fun p ↦ fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) p (1, 0))
        (Ico 0 T ×ˢ univ) :=
      (hc1.continuousOn_fderivWithin (uniqueDiffOn_slab T) le_rfl).clm_apply continuousOn_const
    exact ((hD.comp (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨ht, trivial⟩).pow
      2).add (((continuousOn_deriv_space_of_isCosmologicalWaveSolBefore h).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨ht, trivial⟩).pow 2)
  have hsum_zero :
      (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) ^ 2 +
        (deriv (u t) x) ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) ^ 2 +
        (deriv (u t) x) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have hint_pos := intervalIntegral.integral_pos ha_lt_b hcont (fun _ _ ↦ by positivity)
      ⟨x, ⟨by linarith, by linarith⟩, hpos⟩
    linarith
  have ha := sq_nonneg (fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0))
  have hb := sq_nonneg (deriv (u t) x)
  exact ⟨sq_eq_zero_iff.1 (by linarith), sq_eq_zero_iff.1 (by linarith)⟩

/-- **Nonlinear finite speed of propagation.** If $u$ is a classical forward-time solution of
$\partial_t^2 u = \alpha (\partial_x u)^2 + \partial_x^2 u$ on $[0, T) \times \mathbb{R}$ whose
initial data $(f, g)$ vanish for $|x| \ge X$, then both $u(t, x) = 0$ and $\partial_x u(t, x) = 0$
for all $t \in [0, T)$ and $|x| \ge t + X$. -/
theorem eq_zero_and_deriv_eq_zero_of_isCosmologicalWaveSolBefore
    {α T X : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsCosmologicalWaveSolBefore α 1 T f g u)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ} (hx : t + X ≤ |x|) :
    u t x = 0 ∧ deriv (u t) x = 0 := by
  have hders : ∀ s ∈ Ico 0 T, ∀ y : ℝ, s + X ≤ |y| →
      fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, y) (1, 0) = 0 ∧ deriv (u s) y = 0 := by
    intro s hs y hy
    have hc1 := (isCosmologicalWaveSolBefore_iff.1 h).2.1
    have hD : Continuous (fun z ↦ fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, z) (1, 0)) :=
      continuousOn_univ.1 <|
        ((hc1.continuousOn_fderivWithin (uniqueDiffOn_slab T) le_rfl).clm_apply
          continuousOn_const).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ _ ↦ ⟨hs, trivial⟩
    have hux : Continuous (deriv (u s)) := continuousOn_univ.1 <|
      (continuousOn_deriv_space_of_isCosmologicalWaveSolBefore h).comp
        (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨hs, trivial⟩
    have hlim : ∀ {l : Filter ℝ} [NeBot l], l ≤ 𝓝 y → (∀ᶠ z in l, s + X < |z|) →
        fderivWithin ℝ (uncurry u) (Ico 0 T ×ˢ univ) (s, y) (1, 0) = 0 ∧ deriv (u s) y = 0 :=
      fun hl hgt ↦
        ⟨tendsto_nhds_unique ((hD.continuousAt.tendsto).mono_left hl)
          (tendsto_const_nhds.congr' (hgt.mono fun z hz ↦
            (deriv_time_and_space_eq_zero_of_lt h hf_supp hg_supp hs hz).1.symm)),
        tendsto_nhds_unique ((hux.continuousAt.tendsto).mono_left hl)
          (tendsto_const_nhds.congr' (hgt.mono fun z hz ↦
            (deriv_time_and_space_eq_zero_of_lt h hf_supp hg_supp hs hz).2.symm))⟩
    by_cases hy0 : 0 ≤ y
    · exact hlim (l := 𝓝[Ioi y] y) nhdsWithin_le_nhds (eventually_nhdsWithin_of_forall fun z hz ↦ by
        rw [abs_of_nonneg (hy0.trans hz.le)]; linarith [abs_of_nonneg hy0 ▸ hy, hz.out])
    · have hyn : y < 0 := not_le.1 hy0
      exact hlim (l := 𝓝[Iio y] y) nhdsWithin_le_nhds (eventually_nhdsWithin_of_forall fun z hz ↦ by
        rw [abs_of_neg (lt_trans hz hyn)]; linarith [abs_of_neg hyn ▸ hy, hz.out])
  refine ⟨?_, (hders t ht x hx).2⟩
  rcases isCosmologicalWaveSolBefore_iff.1 h with ⟨_, hc1, hc2, hf, _, _⟩
  have hS₀ : IsOpen (Ioo 0 T ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hu_t_cont : ContinuousOn (fun s ↦ u s x) (Icc 0 t) :=
    hc1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans_lt ht.2⟩, trivial⟩
  have hu_t_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r ↦ u r x) 0 s := by
    intro s hs
    have hs₀ : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hUs : DifferentiableAt ℝ (uncurry u) (s, x) :=
      (hc2.differentiableOn (by norm_num) (s, x) ⟨hs₀, trivial⟩).differentiableAt
        (hS₀.mem_nhds ⟨hs₀, trivial⟩)
    have hd := TauCeti.hasDerivAt_parameterCurve_uncurry hUs
    have hzero : fderiv ℝ (uncurry u) (s, x) (1, 0) = 0 := by
      rw [← fderivWithin_slab_eq_fderiv_of_mem_Ioo h hs₀ x]
      exact (hders s (Ioo_subset_Ico_self hs₀) x (by linarith [hs.2])).1
    rwa [hzero] at hd
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le ht.1 hu_t_cont hu_t_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero, hf x] at hFTC
  have hfx0 : f x = 0 := hf_supp x (by linarith [ht.1])
  linarith

end FiniteSpeed

/-! ### 5. Free Edge-Moment Identity and Characteristic Slice Lower Bound -/

section SliceBounds

/-- **Free edge-moment slice identity.** If $f$ and $g$ are continuous and supported in $[-X, X]$
with $0 < X_0 < X$, then for all $t \ge (X - X_0) / 2$,
$$\int_{t + X_0}^{t + X} \mathrm{dAlembert}\,f\,g\,t\,x\,\mathrm{d}x =
  \int_{X_0}^X \mathrm{edgeWaveMoment}\,f\,g\,X\,\xi\,\mathrm{d}\xi.$$ -/
theorem integral_dAlembert_eq_integral_edgeWaveMoment
    {X₀ X t : ℝ} {f g : ℝ → ℝ} (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (ht : (X - X₀) / 2 ≤ t) :
    ∫ x in (t + X₀)..(t + X), dAlembert f g t x = ∫ ξ in X₀..X, edgeWaveMoment f g X ξ := by
  have hcongr : EqOn (fun x ↦ dAlembert f g t x)
      (fun x ↦ (1 / 2) * f (x - t) + (1 / 2) * ∫ y in (x - t)..X, g y)
      (uIcc (t + X₀) (t + X)) := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hxt : X ≤ x + t := by linarith [hx.1]
    have hxt_pos : 0 < x + t := (hX₀.trans hX).trans_le hxt
    have hf_zero : f (x + t) = 0 := hf_supp (x + t) (by rwa [abs_of_pos hxt_pos])
    have hg_split : ∫ y in (x - t)..(x + t), g y = ∫ y in (x - t)..X, g y := by
      have hzero : ∫ y in X..(x + t), g y = 0 := by
        rw [integral_of_le hxt]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        exact hg_supp y (by rw [abs_of_pos ((hX₀.trans hX).trans hy.1)]; exact hy.1.le)
      rw [← integral_add_adjacent_intervals (hg_cont.intervalIntegrable (x - t) X)
        (hg_cont.intervalIntegrable X (x + t)), hzero, add_zero]
    dsimp only
    rw [dAlembert_def, hf_zero, zero_add, hg_split]
    simp only [smul_eq_mul]; norm_num
  have hP : Continuous (fun z ↦ ∫ y in (0 : ℝ)..z, g y) := continuous_iff_continuousAt.2 fun z ↦
    (hg_cont.integral_hasStrictDerivAt 0 z).hasDerivAt.continuousAt
  have hint_g : ∀ (γ : ℝ → ℝ) (_ : Continuous γ) (a b : ℝ),
      IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * ∫ y in γ x..X, g y) volume a b := by
    intro γ hγ a b
    rw [show (fun x ↦ (1 / 2 : ℝ) * ∫ y in γ x..X, g y) =
        fun x ↦ (1 / 2 : ℝ) * ((∫ y in (0 : ℝ)..X, g y) - ∫ y in (0 : ℝ)..γ x, g y) from
      funext fun x ↦ by rw [(integral_interval_sub_left (hg_cont.intervalIntegrable _ _)
        (hg_cont.intervalIntegrable _ _)).symm]]
    exact (continuous_const.mul (continuous_const.sub (hP.comp hγ))).intervalIntegrable a b
  have hint_f : ∀ (γ : ℝ → ℝ) (_ : Continuous γ) (a b : ℝ),
      IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * f (γ x)) volume a b := fun γ hγ a b ↦
    (continuous_const.mul (hf_cont.comp hγ)).intervalIntegrable a b
  rw [integral_congr hcongr,
    integral_add (hint_f (fun x ↦ x - t) (continuous_id.sub continuous_const) _ _)
      (hint_g (fun x ↦ x - t) (continuous_id.sub continuous_const) _ _),
    integral_comp_sub_right (fun ξ ↦ (1 / 2 : ℝ) * f ξ) t,
    integral_comp_sub_right (fun ξ ↦ (1 / 2 : ℝ) * ∫ y in ξ..X, g y) t,
    show t + X₀ - t = X₀ by ring, show t + X - t = X by ring,
    ← integral_add (hint_f (fun x ↦ x) continuous_id _ _) (hint_g (fun x ↦ x) continuous_id _ _)]
  exact integral_congr fun ξ _ ↦ (edgeWaveMoment_def f g X ξ).symm

/-- **Characteristic nonlinear slice lower bound.** For $0 < X_0 < X$, $t \ge 0$, and any $u$
whose spatial derivative $(\tau, \xi) \mapsto \partial_x u(\tau, \xi)$ is jointly continuous on
$[0, t] \times \mathbb{R}$,
$$\frac{1}{t + X} \int_0^t \int_{\tau + X_0}^{\tau + X} (t - \tau)(\xi - \tau - X_0)
  (\partial_x u(\tau, \xi))^2\,\mathrm{d}\xi\,\mathrm{d}\tau \le
  \mathrm{waveNonlinearSlice}\,u\,X_0\,X\,t.$$ -/
theorem le_waveNonlinearSlice
    {u : ℝ → ℝ → ℝ} {X₀ X t : ℝ} (hX₀ : 0 < X₀) (hX : X₀ < X) (ht : 0 ≤ t)
    (hcont : ContinuousOn (uncurry fun τ ξ ↦ deriv (u τ) ξ) (Icc 0 t ×ˢ univ)) :
    (1 / (t + X)) * ∫ τ in (0 : ℝ)..t, ∫ ξ in (τ + X₀)..(τ + X),
        (t - τ) * (ξ - τ - X₀) * (deriv (u τ) ξ) ^ 2 ≤
      waveNonlinearSlice u X₀ X t := by
  let w : ℝ → ℝ → ℝ := fun τ ξ ↦ (deriv (u τ) ξ) ^ 2
  have hw_cont : ContinuousOn (uncurry w) (Icc 0 t ×ˢ univ) := hcont.pow 2
  have hP_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..p.2, w p.1 ξ) (Icc 0 t ×ˢ univ) :=
    continuousOn_intervalIntegral_Icc w hw_cont
  let F : ℝ → ℝ → ℝ := fun x τ ↦ ∫ ξ in (x - t + τ)..(x + t - τ), w τ ξ
  have hF_cont : ContinuousOn F.uncurry (Icc (t + X₀) (t + X) ×ˢ Icc 0 t) := by
    have heq : EqOn F.uncurry (fun p : ℝ × ℝ ↦
        (∫ ξ in (0 : ℝ)..(p.1 + t - p.2), w p.2 ξ) - ∫ ξ in (0 : ℝ)..(p.1 - t + p.2), w p.2 ξ)
        (Icc (t + X₀) (t + X) ×ˢ Icc 0 t) := fun ⟨x, τ⟩ ⟨_, hτ⟩ ↦
      (integral_interval_sub_left
        ((continuousOn_univ.1 <| hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨hτ, trivial⟩).intervalIntegrable _ _)
        ((continuousOn_univ.1 <| hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ ↦ ⟨hτ, trivial⟩).intervalIntegrable _ _)).symm
    have hP1 : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..(p.1 + t - p.2), w p.2 ξ)
        (Icc (t + X₀) (t + X) ×ˢ Icc 0 t) :=
      hP_cont.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1 + t - p.2))
        (continuousOn_snd.prodMk ((continuousOn_fst.add continuousOn_const).sub continuousOn_snd))
        fun p hp ↦ ⟨hp.2, trivial⟩
    have hP2 : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..(p.1 - t + p.2), w p.2 ξ)
        (Icc (t + X₀) (t + X) ×ˢ Icc 0 t) :=
      hP_cont.comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1 - t + p.2))
        (continuousOn_snd.prodMk ((continuousOn_fst.sub continuousOn_const).add continuousOn_snd))
        fun p hp ↦ ⟨hp.2, trivial⟩
    exact (hP1.sub hP2).congr heq
  have hF_int : IntegrableOn F.uncurry (uIoc (t + X₀) (t + X) ×ˢ uIoc 0 t) := by
    rw [uIoc_of_le (by linarith), uIoc_of_le ht]
    exact (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [waveNonlinearSlice_def]
  change ∫ x in (t + X₀)..(t + X), ∫ τ in (0 : ℝ)..t, F x τ ≥ _
  rw [ge_iff_le, MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int]
  have hLHS_cont : ContinuousOn (fun τ ↦ (1 / (t + X)) *
      ∫ ξ in (τ + X₀)..(τ + X), (t - τ) * (ξ - τ - X₀) * w τ ξ) (Icc 0 t) :=
    continuousOn_const.mul <| intervalIntegral.continuousOn_integral_of_continuousOn
      (A := X₀) (B := t + X)
      (((continuousOn_const.sub continuousOn_snd).mul
        ((continuousOn_fst.sub continuousOn_snd).sub continuousOn_const)).mul
        (hw_cont.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, trivial⟩))
      (continuousOn_id.add continuousOn_const) (continuousOn_id.add continuousOn_const)
      (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, hX]⟩)
      (fun τ hτ ↦ ⟨by linarith [hτ.1, hX], by linarith [hτ.2]⟩)
  have hRHS_int : IntervalIntegrable (fun τ ↦ ∫ x in (t + X₀)..(t + X), F x τ) volume 0 t := by
    have hF_int' : Integrable F.uncurry
        ((volume.restrict (Ioc (t + X₀) (t + X))).prod (volume.restrict (Ioc 0 t))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      simpa [IntegrableOn, uIoc_of_le (by linarith : t + X₀ ≤ t + X), uIoc_of_le ht] using hF_int
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    simpa only [IntegrableOn, Function.uncurry_def,
      integral_of_le (by linarith : t + X₀ ≤ t + X)] using hF_int'.integral_prod_right
  rw [← intervalIntegral.integral_const_mul]
  refine integral_mono_on ht (hLHS_cont.intervalIntegrable_of_Icc ht) hRHS_int fun τ hτ ↦ ?_
  let Ix : Set ℝ := Ioc (t + X₀) (t + X)
  let Iξ : Set ℝ := Ioc (τ + X₀) (τ + X)
  let A : Set (ℝ × ℝ) := {p | p.1 - t + τ < p.2 ∧ p.2 ≤ p.1 + t - τ}
  let G : ℝ × ℝ → ℝ := A.indicator fun p ↦ w τ p.2
  have hwτ : Continuous (w τ) := continuousOn_univ.1 <|
    hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hτ, trivial⟩
  have hA : MeasurableSet A :=
    (measurableSet_lt ((measurable_fst.sub_const t).add_const τ) measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_fst.add_const t).sub_const τ))
  have hG_int : Integrable G ((volume.restrict Ix).prod (volume.restrict Iξ)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (((hwτ.comp continuous_snd).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator hA
  have hstep1 : ∫ x in Ix, ∫ ξ in Iξ, G (x, ξ) ≤ ∫ x in (t + X₀)..(t + X), F x τ := by
    rw [integral_of_le (by linarith)]
    refine setIntegral_mono_on hG_int.integral_prod_left
      ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hτ⟩).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun x _ ↦ ?_
    have heq_x : (fun ξ ↦ G (x, ξ)) = (Ioc (x - t + τ) (x + t - τ)).indicator (w τ) := by
      ext ξ
      by_cases h1 : x - t + τ < ξ <;> by_cases h2 : ξ ≤ x + t - τ <;>
        simp [G, A, indicator, h1, h2]
    rw [heq_x, setIntegral_indicator measurableSet_Ioc, show F x τ = ∫ ξ in Ioc (x - t + τ)
      (x + t - τ), w τ ξ by dsimp [F]; rw [integral_of_le (by linarith [hτ.2])]]
    exact setIntegral_mono_set (hwτ.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.2)
  have hstep2 : ∫ x in Ix, ∫ ξ in Iξ, G (x, ξ) = ∫ ξ in Iξ, ∫ x in Ix, G (x, ξ) :=
    MeasureTheory.integral_integral_swap hG_int
  have hstep3 : (1 / (t + X)) * ∫ ξ in (τ + X₀)..(τ + X), (t - τ) * (ξ - τ - X₀) * w τ ξ ≤
      ∫ ξ in Iξ, ∫ x in Ix, G (x, ξ) := by
    rw [← intervalIntegral.integral_const_mul, integral_of_le (by linarith)]
    have hLHSξ : Continuous (fun ξ ↦ (1 / (t + X)) * ((t - τ) * (ξ - τ - X₀) * w τ ξ)) :=
      continuous_const.mul ((continuous_const.mul
        ((continuous_id.sub continuous_const).sub continuous_const)).mul hwτ)
    refine setIntegral_mono_on (hLHSξ.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      hG_int.integral_prod_right measurableSet_Ioc fun ξ hξ ↦ ?_
    let L : ℝ := max (t + X₀) (ξ - t + τ)
    let U : ℝ := ξ + t - τ
    have hLU : L ≤ U := max_le (by linarith [hξ.1]) (by linarith [hτ.2])
    have hsub_J : Ioo L U ⊆ Ix := fun x hx ↦ ⟨(le_max_left _ _).trans_lt hx.1,
      hx.2.le.trans (by linarith [hξ.2])⟩
    have hG_int_x : IntegrableOn (fun x ↦ G (x, ξ)) Ix := by
      have hAx : MeasurableSet {x : ℝ | (x, ξ) ∈ A} :=
        hA.preimage (measurable_id.prodMk measurable_const)
      rw [show (fun x ↦ G (x, ξ)) = {x : ℝ | (x, ξ) ∈ A}.indicator (fun _ ↦ w τ ξ) by
        ext x; simp [G, indicator]]
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hAx
    have hmono_J : ∫ x in Ioo L U, G (x, ξ) ≤ ∫ x in Ix, G (x, ξ) :=
      setIntegral_mono_set hG_int_x (Eventually.of_forall fun x ↦
        indicator_nonneg (fun (p : ℝ × ℝ) _ ↦ sq_nonneg (deriv (u τ) p.2)) (x, ξ))
        (Eventually.of_forall fun _ hx ↦ hsub_J hx)
    have heq_J : ∫ x in Ioo L U, G (x, ξ) = (U - L) * w τ ξ := by
      have hconst : EqOn (fun x ↦ G (x, ξ)) (fun _ ↦ w τ ξ) (Ioo L U) := fun x hx ↦
        indicator_of_mem (show (x, ξ) ∈ A from
          ⟨by linarith [hx.2], by linarith [(le_max_right _ _).trans_lt hx.1]⟩) _
      rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const,
        Real.volume_real_Ioo_of_le hLU, smul_eq_mul]
    have hbound : (1 / (t + X)) * ((t - τ) * (ξ - τ - X₀)) ≤ U - L := by
      have htX : 0 < t + X := by linarith
      rw [le_sub_comm]; refine max_le ?_ ?_ <;>
        rw [le_sub_comm, one_div, inv_mul_eq_div, div_le_iff₀ htX]
      · nlinarith [hξ.1, hτ.1, hX₀, hX]
      · nlinarith [hξ.2, hτ.2, hX₀, ht]
    calc (1 / (t + X)) * ((t - τ) * (ξ - τ - X₀) * w τ ξ)
        = ((1 / (t + X)) * ((t - τ) * (ξ - τ - X₀))) * w τ ξ := by ring
      _ ≤ (U - L) * w τ ξ := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
      _ = ∫ x in Ioo L U, G (x, ξ) := heq_J.symm
      _ ≤ ∫ x in Ix, G (x, ξ) := hmono_J
  linarith

/-- Characteristic nonlinear slice lower bound specialized to classical forward-time solutions of
$\partial_t^2 u = \alpha (\partial_x u)^2 + \partial_x^2 u$ on $[0, T) \times \mathbb{R}$ for
$t \in [(X - X_0) / 2, T)$. -/
theorem le_waveNonlinearSlice_of_isCosmologicalWaveSolBefore
    {α T X₀ X t : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hsol : IsCosmologicalWaveSolBefore α 1 T f g u)
    (ht : t ∈ Ico ((X - X₀) / 2) T) :
    (1 / (t + X)) * ∫ τ in (0 : ℝ)..t, ∫ ξ in (τ + X₀)..(τ + X),
        (t - τ) * (ξ - τ - X₀) * (deriv (u τ) ξ) ^ 2 ≤
      waveNonlinearSlice u X₀ X t :=
  le_waveNonlinearSlice hX₀ hX (by linarith [ht.1])
    ((continuousOn_deriv_space_of_isCosmologicalWaveSolBefore hsol).mono
      (prod_mono (fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩) Subset.rfl))

end SliceBounds

end Papers.arxiv_2205_01055
