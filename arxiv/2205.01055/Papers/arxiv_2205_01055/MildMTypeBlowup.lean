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

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2205_01055.MTypeBlowup
public import Papers.arxiv_2205_01055.MildWaveDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2205_01055.WaveConeUniqueness

/-!
# M-Type Finite-Time Blowup for Mild $W^{1,\infty} \times L^\infty$ Wave Solutions

Extends finite-time M-type blowup and its global-nonexistence and $(1 / \sqrt{\beta})$-Lipschitz
cone-lifespan blowup consequences from classical $C^1/C^2$ solutions (`MTypeBlowup.lean`) to mild
$W^{1,\infty}(\mathbb{R}) \times L^\infty(\mathbb{R})$ Duhamel solutions
(`IsNormalizedMildWaveSolOn`, `IsMildCosmologicalWaveSolBefore`,
`IsMildGlobalCosmologicalWaveSol`, `IsMildConeLifespanWaveSol`).

## Main declarations

- **Mild slab regularity and amplitude rescaling**:
  `continuousOn_vel_of_isNormalizedMildWaveSolOn_slab`,
  `hasDerivAt_space_of_isNormalizedMildWaveSolOn_slab`,
  `deriv_space_eq_vel_of_isNormalizedMildWaveSolOn_slab`,
  `continuousOn_deriv_space_of_isNormalizedMildWaveSolOn_slab`,
  `hasDerivAt_initial_disp_of_isNormalizedMildWaveSolOn_slab`,
  `continuous_initial_disp_of_isNormalizedMildWaveSolOn_slab`,
  `continuousOn_sol_of_isNormalizedMildWaveSolOn_slab`,
  `isNormalizedMildWaveSolOn_one_mul`.
- **Locally integrable edge-moment identity and moving-slice functional**:
  `integral_dAlembert_eq_integral_edgeWaveMoment_of_locInt`,
  `hasDerivAt_mTypeFunctional_of_isNormalizedMild`,
  `edgeSliceIntegral_eq_eps_add_half_waveNonlinearSlice_of_isNormalizedMild`,
  `weighted_deriv_integral_eq_neg_mTypeFunctional_of_isNormalizedMild`,
  `quad_lower_bound_edgeSliceIntegral_of_isNormalizedMild`.
- **Normalized ($\alpha = \beta = 1$) mild M-type finite-time blowup**:
  `lifespan_lt_mTypeBlowupHorizon_of_isNormalizedMild`,
  `lifespan_le_mTypeBlowupHorizon_of_isNormalizedMild`,
  `not_isMildGlobalCosmologicalWaveSol_normalized_of_pos_edgeWaveMoment`,
  `exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol`,
  `exists_le_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol`.
- **General ($\alpha > 0, \beta > 0$) mild M-type blowup, finite speed, and Gaussian witness**:
  `lifespan_lt_mTypeBlowupHorizon_of_mild`,
  `lifespan_le_mTypeBlowupHorizon_of_mild`,
  `not_isMildGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment`,
  `exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general`,
  `exists_le_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general`,
  `eq_zero_outside_wave_cone_general_of_isMild`,
  `not_isMildGlobalCosmologicalWaveSol_compactGaussianBump`.

## Source correspondence

`main.tex` (`arXiv:2205.01055`):
- Theorem B.1 (`\label{thm:t1}`, Appendix B lines 736–783) and cone-lifespan blowup:
  `lifespan_lt_mTypeBlowupHorizon_of_isNormalizedMild`,
  `not_isMildGlobalCosmologicalWaveSol_normalized_of_pos_edgeWaveMoment`,
  `exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol`,
  `lifespan_lt_mTypeBlowupHorizon_of_mild`,
  `not_isMildGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment`,
  `exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general`.

## Formalization notes

The proof reuses the moving-slice functional `mTypeFunctional` and four-stage differential
inequality bootstrap (`BlowupBootstrap.lean`) directly on locally integrable mild Duhamel
representatives, matching the exact horizon `mTypeBlowupHorizon` from the classical proof.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set TauCeti TauCeti.PDE intervalIntegral
open scoped Topology

/-! ### 1. Regularity Extraction and Amplitude Rescaling on Mild Slabs -/

section MildRegularity

/-- For any normalized mild solution `(u, v)` on a slab `[0, T) × ℝ`, the spatial derivative
representative `v` is jointly continuous on `[0, T) × ℝ`. -/
theorem continuousOn_vel_of_isNormalizedMildWaveSolOn_slab {α T : ℝ} {f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsNormalizedMildWaveSolOn α (Ico 0 T ×ˢ univ) f g u v) :
    ContinuousOn (uncurry v) (Ico 0 T ×ˢ univ) := by
  rintro ⟨t, y₀⟩ ⟨ht, _⟩
  let t₁ : ℝ := (t + T) / 2
  let δ : ℝ := (T - t) / 2
  have hδ : 0 < δ := div_pos (sub_pos.2 ht.2) two_pos
  have ht₁ : t₁ ∈ Ico 0 T :=
    ⟨by dsimp [t₁]; linarith [ht.1, ht.2], by dsimp [t₁]; linarith [ht.2]⟩
  let U : Set (ℝ × ℝ) := {q | q.1 < t + δ / 2 ∧ |q.2 - y₀| < δ / 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  have hU_mem : (t, y₀) ∈ U := ⟨by linarith, by simp [hδ]⟩
  have hsub : U ∩ (Ico 0 T ×ˢ univ) ⊆ Wave1D.closedBackwardLightCone 1 t₁ y₀ := by
    rintro ⟨s, y⟩ ⟨⟨hs1, hy1⟩, ⟨hs0, _⟩, _⟩
    refine ⟨hs0, by dsimp [t₁, δ] at hs1 ⊢; linarith, ?_⟩
    rw [one_mul]
    dsimp [t₁, δ] at hs1 hy1 ⊢
    exact abs_le.2 ⟨by linarith [abs_lt.1 hy1], by linarith [abs_lt.1 hy1]⟩
  have hmem_cone : (t, y₀) ∈ Wave1D.closedBackwardLightCone 1 t₁ y₀ :=
    hsub ⟨hU_mem, ⟨ht, trivial⟩⟩
  have hnhds : Wave1D.closedBackwardLightCone 1 t₁ y₀ ∈ 𝓝[Ico 0 T ×ˢ univ] (t, y₀) :=
    mem_nhdsWithin.2 ⟨U, hU_open, hU_mem, fun _ hq ↦ hsub hq⟩
  exact ((hsol.2.2.1 (t₁, y₀) ⟨ht₁, trivial⟩) (t, y₀) hmem_cone).mono_of_mem_nhdsWithin hnhds

/-- For any normalized mild solution `(u, v)` on `[0, T) × ℝ` and `t ∈ [0, T)`, `u t` has
everywhere spatial derivative `v t x`. -/
theorem hasDerivAt_space_of_isNormalizedMildWaveSolOn_slab {α T : ℝ} {f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsNormalizedMildWaveSolOn α (Ico 0 T ×ˢ univ) f g u v)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    HasDerivAt (u t) (v t x) x := by
  have hv_cont : Continuous (v t) := continuousOn_univ.1 <|
    (continuousOn_vel_of_isNormalizedMildWaveSolOn_slab hsol).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨ht, trivial⟩
  have hftc : ∀ y : ℝ, u t y = u t 0 + ∫ ξ in (0 : ℝ)..y, v t ξ := fun y ↦ by
    rcases le_total 0 y with hy | hy
    · have h1 := hsol.2.2.2.2 t 0 y hy fun ⟨_, _⟩ ⟨ht', _⟩ ↦
        ⟨(mem_singleton_iff.1 ht') ▸ ht, trivial⟩
      linarith
    · have h1 := hsol.2.2.2.2 t y 0 hy fun ⟨_, _⟩ ⟨ht', _⟩ ↦
        ⟨(mem_singleton_iff.1 ht') ▸ ht, trivial⟩
      rw [intervalIntegral.integral_symm]
      linarith
  have hd : HasDerivAt (fun y ↦ u t 0 + ∫ ξ in (0 : ℝ)..y, v t ξ) (v t x) x :=
    (hv_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (u t 0)
  simpa only [← funext hftc] using hd

/-- On `[0, T) × ℝ`, `deriv (u t) x = v t x` everywhere for any normalized mild solution. -/
theorem deriv_space_eq_vel_of_isNormalizedMildWaveSolOn_slab {α T : ℝ} {f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsNormalizedMildWaveSolOn α (Ico 0 T ×ˢ univ) f g u v)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    deriv (u t) x = v t x :=
  (hasDerivAt_space_of_isNormalizedMildWaveSolOn_slab hsol ht x).deriv

/-- On `[0, T) × ℝ`, `(t, x) ↦ deriv (u t) x` is jointly continuous for any normalized mild
solution `(u, v)`. -/
theorem continuousOn_deriv_space_of_isNormalizedMildWaveSolOn_slab {α T : ℝ} {f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsNormalizedMildWaveSolOn α (Ico 0 T ×ˢ univ) f g u v) :
    ContinuousOn (uncurry fun t x ↦ deriv (u t) x) (Ico 0 T ×ˢ univ) :=
  (continuousOn_vel_of_isNormalizedMildWaveSolOn_slab hsol).congr
    fun p hp ↦ deriv_space_eq_vel_of_isNormalizedMildWaveSolOn_slab hsol hp.1 p.2

/-- For a normalized mild solution `(u, v)` on `[0, T) × ℝ` with `T > 0`, the initial
displacement `f` satisfies `HasDerivAt f (v 0 x) x` everywhere. -/
theorem hasDerivAt_initial_disp_of_isNormalizedMildWaveSolOn_slab {α T : ℝ} {f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hsol : IsNormalizedMildWaveSolOn α (Ico 0 T ×ˢ univ) f g u v) (x : ℝ) :
    HasDerivAt f (v 0 x) x := by
  have ht0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have huf : u 0 = f := funext fun y ↦ by
    have h0 := hsol.2.2.2.1 (0, y) ⟨ht0, trivial⟩
    simpa [dAlembert_time_zero] using h0
  rw [← huf]
  exact hasDerivAt_space_of_isNormalizedMildWaveSolOn_slab hsol ht0 x

/-- For a normalized mild solution `(u, v)` on `[0, T) × ℝ` with `T > 0`, `f` is continuous. -/
theorem continuous_initial_disp_of_isNormalizedMildWaveSolOn_slab {α T : ℝ} {f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hsol : IsNormalizedMildWaveSolOn α (Ico 0 T ×ˢ univ) f g u v) :
    Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦
    (hasDerivAt_initial_disp_of_isNormalizedMildWaveSolOn_slab hT hsol x).continuousAt

private lemma locallyIntegrable_intervalIntegrable {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (a b : ℝ) : IntervalIntegrable g volume a b :=
  intervalIntegrable_iff.2 ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private lemma locallyIntegrable_comp_mul_left {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    {s : ℝ} (hs : s ≠ 0) : LocallyIntegrable (fun x ↦ g (s * x)) volume := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro k hk
  rcases k.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  · let a : ℝ := sInf k - 1
    let b : ℝ := sSup k
    have hsub : k ⊆ Ioc a b := fun x hx ↦
      ⟨by linarith [csInf_le hk.bddBelow hx], le_csSup hk.bddAbove hx⟩
    have hg_int : IntervalIntegrable g volume (s * a) (s * b) :=
      locallyIntegrable_intervalIntegrable hg (s * a) (s * b)
    have hg_comp : IntervalIntegrable (fun x ↦ g (s * x)) volume a b := by
      simpa [mul_div_cancel_left₀ _ hs] using hg_int.comp_mul_left (c := s)
    have hab : a ≤ b := by
      rcases hne with ⟨x, hx⟩
      linarith [csInf_le hk.bddBelow hx, le_csSup hk.bddAbove hx]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg_comp).mono_set hsub

/-- For any normalized mild solution `(u, v)` on `[0, T) × ℝ` with locally integrable initial
velocity `g`, `u` is jointly continuous on `[0, T) × ℝ`. -/
theorem continuousOn_sol_of_isNormalizedMildWaveSolOn_slab {α T : ℝ} {f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (hg_loc : LocallyIntegrable g volume)
    (hsol : IsNormalizedMildWaveSolOn α (Ico 0 T ×ˢ univ) f g u v) :
    ContinuousOn (uncurry u) (Ico 0 T ×ˢ univ) := by
  rcases le_or_gt T 0 with hT_le | hT
  · rw [Ico_eq_empty (not_lt.2 hT_le), empty_prod]
    exact continuousOn_empty _
  · have hf_cont : Continuous f := continuous_initial_disp_of_isNormalizedMildWaveSolOn_slab hT hsol
    have hv_cont : ContinuousOn (uncurry v) (Ico 0 T ×ˢ univ) :=
      continuousOn_vel_of_isNormalizedMildWaveSolOn_slab hsol
    have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
      locallyIntegrable_intervalIntegrable hg_loc
    have hPg : Continuous (fun z ↦ ∫ y in (0 : ℝ)..z, g y) :=
      intervalIntegral.continuous_primitive hg_int 0
    have hdA_cont : Continuous (uncurry (dAlembert f g)) := by
      have heq : uncurry (dAlembert f g) = fun p : ℝ × ℝ ↦
          (1 / 2) * (f (p.2 + p.1) + f (p.2 - p.1)) +
            (1 / 2) * ((∫ y in (0 : ℝ)..(p.2 + p.1), g y) -
              ∫ y in (0 : ℝ)..(p.2 - p.1), g y) := by
        ext ⟨t, x⟩
        rw [uncurry_apply_pair, dAlembert_def,
          integral_interval_sub_left (hg_int _ _) (hg_int _ _)]
        simp only [smul_eq_mul]
        norm_num
      rw [heq]
      exact (continuous_const.mul ((hf_cont.comp (continuous_snd.add continuous_fst)).add
          (hf_cont.comp (continuous_snd.sub continuous_fst)))).add
        (continuous_const.mul ((hPg.comp (continuous_snd.add continuous_fst)).sub
          (hPg.comp (continuous_snd.sub continuous_fst))))
    rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
    let t₁ : ℝ := (t₀ + T) / 2
    have ht₁ : t₁ ∈ Ico 0 T :=
      ⟨by dsimp [t₁]; linarith [ht₀.1, ht₀.2], by dsimp [t₁]; linarith [ht₀.2]⟩
    have ht₀_lt : t₀ < t₁ := by dsimp [t₁]; linarith [ht₀.2]
    let wc : ℝ → ℝ → ℝ := fun s y ↦ (v (max 0 (min s t₁)) y) ^ 2
    have hwc_cont : Continuous (uncurry wc) := by
      have hmap : Continuous (fun p : ℝ × ℝ ↦ (max 0 (min p.1 t₁), p.2)) :=
        (continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd
      have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (max 0 (min p.1 t₁), p.2)) univ (Ico 0 T ×ˢ univ) :=
        fun p _ ↦ ⟨⟨le_max_left _ _, (max_le ht₁.1 (min_le_right _ _)).trans_lt ht₁.2⟩, trivial⟩
      exact continuousOn_univ.1 ((hv_cont.pow 2).comp hmap.continuousOn hmaps)
    let P : ℝ → ℝ → ℝ := fun s z ↦ ∫ y in (0 : ℝ)..z, wc s y
    have hP_cont : Continuous (uncurry P) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : ℝ × ℝ) y ↦ wc p.1 y)
        (hwc_cont.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd
    let F : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦ P s (p.2 + p.1 - s) - P s (p.2 - p.1 + s)
    have hF_cont : Continuous (uncurry F) :=
      (hP_cont.comp (continuous_snd.prodMk
        ((continuous_fst.snd.add continuous_fst.fst).sub continuous_snd))).sub
        (hP_cont.comp (continuous_snd.prodMk
          ((continuous_fst.snd.sub continuous_fst.fst).add continuous_snd)))
    have hI_cont : Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, F p s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF_cont continuous_fst
    have hG_cont : Continuous (fun p : ℝ × ℝ ↦
        uncurry (dAlembert f g) p + (α / 2) * ∫ s in (0 : ℝ)..p.1, F p s) :=
      hdA_cont.add (continuous_const.mul hI_cont)
    let V : Set (ℝ × ℝ) := (Ico 0 T ×ˢ univ) ∩ {p : ℝ × ℝ | p.1 < t₁}
    have hV_nhds : V ∈ 𝓝[Ico 0 T ×ˢ univ] (t₀, x₀) :=
      mem_nhdsWithin.2 ⟨{p : ℝ × ℝ | p.1 < t₁}, isOpen_lt continuous_fst continuous_const,
        ht₀_lt, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    have heq_on : ∀ p ∈ V, uncurry u p =
        (fun q : ℝ × ℝ ↦ uncurry (dAlembert f g) q + (α / 2) * ∫ s in (0 : ℝ)..q.1, F q s) p := by
      rintro ⟨t, x⟩ ⟨ht_mem, ht_lt⟩
      dsimp only
      rw [uncurry_apply_pair, uncurry_apply_pair, hsol.2.2.2.1 (t, x) ht_mem]
      dsimp only
      congr 2
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht_mem.1.1] at hs
      have hclamp : max 0 (min s t₁) = s := by
        rw [min_eq_left (hs.2.trans ht_lt.le), max_eq_right hs.1]
      have hwc_s : Continuous (wc s) :=
        hwc_cont.comp (continuous_const.prodMk continuous_id)
      have hF_eq : F (t, x) s = ∫ y in (x - t + s)..(x + t - s), wc s y := by
        dsimp [F, P]
        exact integral_interval_sub_left (hwc_s.intervalIntegrable _ _)
          (hwc_s.intervalIntegrable _ _)
      rw [hF_eq]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp [wc]
      rw [hclamp]
    have hev : uncurry u =ᶠ[𝓝[Ico 0 T ×ˢ univ] (t₀, x₀)]
        fun p : ℝ × ℝ ↦ uncurry (dAlembert f g) p + (α / 2) * ∫ s in (0 : ℝ)..p.1, F p s :=
      eventually_of_mem hV_nhds heq_on
    exact (hG_cont.continuousAt.continuousWithinAt).congr_of_eventuallyEq hev
      (heq_on (t₀, x₀) ⟨⟨ht₀, trivial⟩, ht₀_lt⟩)

/-- Amplitude rescaling of a normalized mild solution `IsNormalizedMildWaveSolOn c D f g u v` to
coupling constant `1` via `(t, x) ↦ c * u t x` and `(t, x) ↦ c * v t x`. -/
theorem isNormalizedMildWaveSolOn_one_mul (c : ℝ) {D : Set (ℝ × ℝ)} {f g : ℝ → ℝ}
    {u v : ℝ → ℝ → ℝ} (h : IsNormalizedMildWaveSolOn c D f g u v) :
    IsNormalizedMildWaveSolOn 1 D (fun x ↦ c * f x) (fun x ↦ c * g x)
      (fun t x ↦ c * u t x) (fun t x ↦ c * v t x) := by
  rcases h with ⟨hD, hcone, hcont, hduh, hftc⟩
  refine ⟨hD, hcone, fun p hp ↦ continuousOn_const.mul (hcont p hp), fun p hp ↦ ?_,
    fun t a b hab hs ↦ ?_⟩
  · dsimp only
    have hd := hduh p hp
    have hdA : dAlembert (fun x ↦ c * f x) (fun x ↦ c * g x) p.1 p.2 =
      c * dAlembert f g p.1 p.2 := by
      rw [dAlembert_def, dAlembert_def, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]
      ring
    have hnl : ∫ s in (0 : ℝ)..p.1, ∫ y in (p.2 - p.1 + s)..(p.2 + p.1 - s), (c * v s y) ^ 2 =
        c ^ 2 * ∫ s in (0 : ℝ)..p.1, ∫ y in (p.2 - p.1 + s)..(p.2 + p.1 - s), (v s y) ^ 2 := by
      have h1 : ∀ s, (∫ y in (p.2 - p.1 + s)..(p.2 + p.1 - s), (c * v s y) ^ 2) =
          c ^ 2 * ∫ y in (p.2 - p.1 + s)..(p.2 + p.1 - s), (v s y) ^ 2 := fun s ↦ by
        simp_rw [mul_pow, intervalIntegral.integral_const_mul]
      simp_rw [h1, intervalIntegral.integral_const_mul]
    rw [hd, hdA, hnl]
    ring
  · dsimp only
    rw [← mul_sub, hftc t a b hab hs, intervalIntegral.integral_const_mul]

end MildRegularity

/-! ### 2. Locally Integrable Edge-Moment Identity and Moving-Slice Functional -/

section MildMovingSlice

/-- **Free edge-moment slice identity for locally integrable velocity.** If $f$ is continuous, $g$
is locally integrable on $\mathbb{R}$, both vanish for $|x| \ge X$, and $0 < X_0 < X$, then for all
$t \ge (X - X_0) / 2$,
$$\int_{t + X_0}^{t + X} \mathrm{dAlembert}\,f\,g\,t\,x\,\mathrm{d}x =
  \int_{X_0}^X \mathrm{edgeWaveMoment}\,f\,g\,X\,\xi\,\mathrm{d}\xi.$$ -/
theorem integral_dAlembert_eq_integral_edgeWaveMoment_of_locInt
    {X₀ X t : ℝ} {f g : ℝ → ℝ} (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_cont : Continuous f) (hg_loc : LocallyIntegrable g volume)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (ht : (X - X₀) / 2 ≤ t) :
    ∫ x in (t + X₀)..(t + X), dAlembert f g t x = ∫ ξ in X₀..X, edgeWaveMoment f g X ξ := by
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    locallyIntegrable_intervalIntegrable hg_loc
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
      rw [← integral_add_adjacent_intervals (hg_int (x - t) X) (hg_int X (x + t)),
        hzero, add_zero]
    dsimp only
    rw [dAlembert_def, hf_zero, zero_add, hg_split]
    simp only [smul_eq_mul]
    norm_num
  have hP : Continuous (fun z ↦ ∫ y in (0 : ℝ)..z, g y) :=
    intervalIntegral.continuous_primitive hg_int 0
  have hint_g : ∀ (γ : ℝ → ℝ) (_ : Continuous γ) (a b : ℝ),
      IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * ∫ y in γ x..X, g y) volume a b := by
    intro γ hγ a b
    rw [show (fun x ↦ (1 / 2 : ℝ) * ∫ y in γ x..X, g y) =
        fun x ↦ (1 / 2 : ℝ) * ((∫ y in (0 : ℝ)..X, g y) - ∫ y in (0 : ℝ)..γ x, g y) from
      funext fun x ↦ by rw [(integral_interval_sub_left (hg_int _ _) (hg_int _ _)).symm]]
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

private lemma continuousOn_moving_intervalIntegral_mild {T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (uncurry F) (Ico 0 T ×ˢ univ)) {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    ContinuousOn (fun τ ↦ ∫ ξ in a τ..b τ, F τ ξ) (Ico 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let G : ↥(Ico 0 T) → ℝ → ℝ := fun τ ξ ↦ F τ.1 ξ
  have hG : Continuous (uncurry G) := by
    have hmap : Continuous (fun p : ↥(Ico 0 T) × ℝ ↦ (p.1.1, p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact hF.comp_continuous hmap fun p ↦ ⟨p.1.2, trivial⟩
  have h1 : Continuous (fun τ : ↥(Ico 0 T) ↦ ∫ ξ in (0 : ℝ)..b τ.1, G τ ξ) :=
    continuous_parametric_intervalIntegral_of_continuous hG (hb.comp continuous_subtype_val)
  have h2 : Continuous (fun τ : ↥(Ico 0 T) ↦ ∫ ξ in (0 : ℝ)..a τ.1, G τ ξ) :=
    continuous_parametric_intervalIntegral_of_continuous hG (ha.comp continuous_subtype_val)
  refine (h1.sub h2).congr fun τ ↦ ?_
  have hGτ : Continuous (G τ) := hG.comp (continuous_const.prodMk continuous_id)
  change (∫ ξ in (0 : ℝ)..b τ.1, G τ ξ) - (∫ ξ in (0 : ℝ)..a τ.1, G τ ξ) =
    ∫ ξ in a τ.1..b τ.1, G τ ξ
  exact integral_interval_sub_left (hGτ.intervalIntegrable (μ := volume) 0 (b τ.1))
    (hGτ.intervalIntegrable (μ := volume) 0 (a τ.1))

/-- First and second time derivatives of `mTypeFunctional u X₀ X` on `(0, T)` for any normalized
mild solution `(u, v)` with locally integrable initial velocity `g`. -/
theorem hasDerivAt_mTypeFunctional_of_isNormalizedMild
    {α T X₀ X : ℝ} {f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hg_loc : LocallyIntegrable g volume)
    (hsol : IsNormalizedMildWaveSolOn α (Ico 0 T ×ˢ univ) f g u v)
    (hX : X₀ < X) (hTX₁ : (X - X₀) / 2 < T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (mTypeFunctional u X₀ X)
        (∫ τ in ((X - X₀) / 2)..t, edgeSliceIntegral u X₀ X τ) t ∧
      HasDerivAt (fun r ↦ ∫ τ in ((X - X₀) / 2)..r, edgeSliceIntegral u X₀ X τ)
        (edgeSliceIntegral u X₀ X t) t := by
  let X₁ : ℝ := (X - X₀) / 2
  have hX₁_mem : X₁ ∈ Ioo 0 T := ⟨by dsimp [X₁]; linarith, hTX₁⟩
  let s : ℝ → ℝ := edgeSliceIntegral u X₀ X
  have hs_eq : s = fun τ ↦ ∫ ξ in (τ + X₀)..(τ + X), u τ ξ :=
    funext (edgeSliceIntegral_apply u X₀ X)
  have hs_cont : ContinuousOn s (Ico 0 T) := by
    rw [hs_eq]
    exact continuousOn_moving_intervalIntegral_mild
      (continuousOn_sol_of_isNormalizedMildWaveSolOn_slab hg_loc hsol)
      (continuous_id.add continuous_const) (continuous_id.add continuous_const)
  have huIcc_sub : ∀ r ∈ Ioo 0 T, uIcc X₁ r ⊆ Ico 0 T := fun r hr x hx ↦
    ⟨(le_min hX₁_mem.1.le hr.1.le).trans hx.1, hx.2.trans_lt (max_lt hX₁_mem.2 hr.2)⟩
  have hs_int : ∀ r ∈ Ioo 0 T, IntervalIntegrable s volume X₁ r := fun r hr ↦
    (hs_cont.mono (huIcc_sub r hr)).intervalIntegrable
  have hτs_cont : ContinuousOn (fun τ ↦ τ * s τ) (Ico 0 T) := continuousOn_id.mul hs_cont
  have hτs_int : ∀ r ∈ Ioo 0 T, IntervalIntegrable (fun τ ↦ τ * s τ) volume X₁ r := fun r hr ↦
    (hτs_cont.mono (huIcc_sub r hr)).intervalIntegrable
  have hs_at : ContinuousAt s t := hs_cont.continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hτs_at : ContinuousAt (fun τ ↦ τ * s τ) t := hτs_cont.continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hs_meas :=
    (hs_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t ht
  have hτs_meas :=
    (hτs_cont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t ht
  have hd_H' : HasDerivAt (fun r ↦ ∫ τ in X₁..r, s τ) (s t) t :=
    (integral_hasStrictDerivAt_right (hs_int t ht) hs_meas hs_at).hasDerivAt
  have hd_mom : HasDerivAt (fun r ↦ ∫ τ in X₁..r, τ * s τ) (t * s t) t :=
    (integral_hasStrictDerivAt_right (hτs_int t ht) hτs_meas hτs_at).hasDerivAt
  have heq : mTypeFunctional u X₀ X =ᶠ[𝓝 t]
      fun r ↦ r * (∫ τ in X₁..r, s τ) - ∫ τ in X₁..r, τ * s τ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    rw [mTypeFunctional_apply]
    change (∫ τ in X₁..r, (r - τ) * s τ) =
      r * (∫ τ in X₁..r, s τ) - ∫ τ in X₁..r, τ * s τ
    have hcongr : (fun τ ↦ (r - τ) * s τ) = fun τ ↦ r * s τ - τ * s τ := by
      ext τ; ring
    rw [hcongr, integral_sub ((hs_int r hr).const_mul r) (hτs_int r hr),
      intervalIntegral.integral_const_mul]
  have hd_H : HasDerivAt (mTypeFunctional u X₀ X) (∫ τ in X₁..t, s τ) t := by
    have hd_rhs := ((hasDerivAt_id' t).fun_mul hd_H').fun_sub hd_mom
    refine (hd_rhs.congr_of_eventuallyEq heq).congr_deriv ?_
    ring
  exact ⟨hd_H, hd_H'⟩

/-- Duhamel decomposition of `edgeSliceIntegral u X₀ X t` for a normalized mild solution of
$u_{tt} - u_{xx} = u_x^2$ on $[0, T) \times \mathbb{R}$ with compactly supported data and locally
integrable initial velocity $g$. -/
theorem edgeSliceIntegral_eq_eps_add_half_waveNonlinearSlice_of_isNormalizedMild
    {T X₀ X t : ℝ} {f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hsol : IsNormalizedMildWaveSolOn 1 (Ico 0 T ×ˢ univ) f g u v)
    (ht : t ∈ Ico ((X - X₀) / 2) T) :
    edgeSliceIntegral u X₀ X t =
      (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) + (1 / 2) * waveNonlinearSlice u X₀ X t := by
  have ht0 : t ∈ Ico 0 T := ⟨by linarith [ht.1], ht.2⟩
  have hT : 0 < T := ht0.1.trans_lt ht0.2
  have hf_cont : Continuous f := continuous_initial_disp_of_isNormalizedMildWaveSolOn_slab hT hsol
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    locallyIntegrable_intervalIntegrable hg_loc
  have hu_cont : Continuous (u t) := continuous_iff_continuousAt.2 fun x ↦
    (hasDerivAt_space_of_isNormalizedMildWaveSolOn_slab hsol ht0 x).continuousAt
  have hdA_cont : Continuous (dAlembert f g t) := by
    have hP : Continuous (fun z ↦ ∫ y in (0 : ℝ)..z, g y) :=
      intervalIntegral.continuous_primitive hg_int 0
    have hdA_eq : dAlembert f g t = fun x ↦ (1 / 2) * (f (x + t) + f (x - t)) +
        (1 / 2) * ((∫ y in (0 : ℝ)..(x + t), g y) - ∫ y in (0 : ℝ)..(x - t), g y) := by
      ext x
      rw [dAlembert_def, integral_interval_sub_left (hg_int _ _) (hg_int _ _)]
      simp only [smul_eq_mul]
      norm_num
    rw [hdA_eq]
    exact (continuous_const.mul ((hf_cont.comp (continuous_id.add continuous_const)).add
      (hf_cont.comp (continuous_id.sub continuous_const)))).add
      (continuous_const.mul ((hP.comp (continuous_id.add continuous_const)).sub
        (hP.comp (continuous_id.sub continuous_const))))
  let D : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..t, ∫ ξ in (x - t + τ)..(x + t - τ), (deriv (u τ) ξ) ^ 2
  have hduhamel : ∀ x, u t x = dAlembert f g t x + (1 / 2) * D x := fun x ↦ by
    have hd := hsol.2.2.2.1 (t, x) ⟨ht0, trivial⟩
    dsimp only at hd
    rw [hd]
    congr 2
    refine intervalIntegral.integral_congr fun τ hτ ↦ intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [uIcc_of_le ht0.1] at hτ
    have hτ_mem : τ ∈ Ico 0 T := ⟨hτ.1, hτ.2.trans_lt ht0.2⟩
    rw [deriv_space_eq_vel_of_isNormalizedMildWaveSolOn_slab hsol hτ_mem ξ]
  have hD_eq : (fun x ↦ (1 / 2) * D x) = fun x ↦ u t x - dAlembert f g t x := by
    ext x; linarith [hduhamel x]
  have hD_int : IntervalIntegrable (fun x ↦ (1 / 2) * D x) volume (t + X₀) (t + X) := by
    rw [hD_eq]; exact (hu_cont.sub hdA_cont).intervalIntegrable _ _
  rw [edgeSliceIntegral_def, show u t = fun x ↦ dAlembert f g t x + (1 / 2) * D x from
    funext hduhamel, integral_add (hdA_cont.intervalIntegrable _ _) hD_int,
    integral_dAlembert_eq_integral_edgeWaveMoment_of_locInt hX₀ hX hf_cont hg_loc hf_supp hg_supp
      ht.1,
    intervalIntegral.integral_const_mul, waveNonlinearSlice_def]

/-- Spatial integration by parts along the moving slice for a normalized mild solution `(u, v)`
on `[0, T) × ℝ` with compactly supported initial data. -/
theorem weighted_deriv_integral_eq_neg_mTypeFunctional_of_isNormalizedMild
    {α T X₀ X t : ℝ} {f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hsol : IsNormalizedMildWaveSolOn α (Ico 0 T ×ˢ univ) f g u v)
    (ht : t ∈ Ico ((X - X₀) / 2) T) :
    (∫ τ in ((X - X₀) / 2)..t, ∫ ξ in (τ + X₀)..(τ + X),
        (t - τ) * (ξ - τ - X₀) * deriv (u τ) ξ) =
      -mTypeFunctional u X₀ X t := by
  let X₁ : ℝ := (X - X₀) / 2
  have hX₁_pos : 0 < X₁ := by dsimp [X₁]; linarith
  have hux_cont := continuousOn_deriv_space_of_isNormalizedMildWaveSolOn_slab hsol
  have hinner : ∀ τ ∈ uIcc X₁ t,
      (∫ ξ in (τ + X₀)..(τ + X), (t - τ) * (ξ - τ - X₀) * deriv (u τ) ξ) =
        -((t - τ) * edgeSliceIntegral u X₀ X τ) := by
    intro τ hτ
    rw [uIcc_of_le ht.1] at hτ
    have hτ_mem : τ ∈ Ico 0 T := ⟨by linarith [hτ.1], hτ.2.trans_lt ht.2⟩
    have huτ_diff : ∀ ξ : ℝ, HasDerivAt (u τ) (deriv (u τ) ξ) ξ := fun ξ ↦ by
      rw [deriv_space_eq_vel_of_isNormalizedMildWaveSolOn_slab hsol hτ_mem ξ]
      exact hasDerivAt_space_of_isNormalizedMildWaveSolOn_slab hsol hτ_mem ξ
    have huτ_cont : Continuous (u τ) := continuous_iff_continuousAt.2
      fun ξ ↦ (huτ_diff ξ).continuousAt
    have huxτ_cont : Continuous (deriv (u τ)) := continuousOn_univ.1 <|
      hux_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨hτ_mem, trivial⟩
    let P : ℝ → ℝ := fun ξ ↦ (ξ - τ - X₀) * u τ ξ
    have hP_deriv : ∀ ξ ∈ uIcc (τ + X₀) (τ + X),
        HasDerivAt P (u τ ξ + (ξ - τ - X₀) * deriv (u τ) ξ) ξ := by
      intro ξ _
      have hd1 : HasDerivAt (fun y : ℝ ↦ y - τ - X₀) 1 ξ :=
        ((hasDerivAt_id' ξ).sub_const τ).sub_const X₀
      simpa [P, one_mul] using hd1.fun_mul (huτ_diff ξ)
    have hlin_c : Continuous (fun ξ ↦ (ξ - τ - X₀) * deriv (u τ) ξ) :=
      ((continuous_id.sub continuous_const).sub continuous_const).mul huxτ_cont
    have h_ftc : ∫ ξ in (τ + X₀)..(τ + X), (u τ ξ + (ξ - τ - X₀) * deriv (u τ) ξ) =
        P (τ + X) - P (τ + X₀) :=
      integral_eq_sub_of_hasDerivAt hP_deriv
        ((huτ_cont.add hlin_c).intervalIntegrable _ _)
    have hP_right : P (τ + X) = 0 := by
      have hτX_pos : 0 < τ + X := by linarith [hτ_mem.1]
      have hu_zero : u τ (τ + X) = 0 :=
        (eq_zero_of_isNormalizedMildWaveSolOn_outside_cone (p := (τ, τ + X)) hsol hf_supp hg_supp
          ⟨hτ_mem, trivial⟩ (by simp [abs_of_pos hτX_pos])).1
      simp [P, hu_zero]
    have hP_left : P (τ + X₀) = 0 := by simp [P]
    have h_sum_zero : (∫ ξ in (τ + X₀)..(τ + X), u τ ξ) +
        ∫ ξ in (τ + X₀)..(τ + X), (ξ - τ - X₀) * deriv (u τ) ξ = 0 := by
      rw [← integral_add (huτ_cont.intervalIntegrable _ _) (hlin_c.intervalIntegrable _ _),
        h_ftc, hP_right, hP_left, sub_self]
    have h_ibp : ∫ ξ in (τ + X₀)..(τ + X), (ξ - τ - X₀) * deriv (u τ) ξ =
        -edgeSliceIntegral u X₀ X τ := by
      rw [edgeSliceIntegral_def]; linarith
    have hfactor : (fun ξ ↦ (t - τ) * (ξ - τ - X₀) * deriv (u τ) ξ) =
        fun ξ ↦ (t - τ) * ((ξ - τ - X₀) * deriv (u τ) ξ) := by ext ξ; ring
    rw [hfactor, intervalIntegral.integral_const_mul, h_ibp]
    ring
  rw [integral_congr hinner, intervalIntegral.integral_neg, mTypeFunctional_def]

private lemma weight_double_integral_eq_mild {X₀ X t : ℝ} :
    (∫ τ in ((X - X₀) / 2)..t, ∫ ξ in (τ + X₀)..(τ + X), (t - τ) * (ξ - τ - X₀)) =
      ((X - X₀) / 2) ^ 2 * (t - (X - X₀) / 2) ^ 2 := by
  have hinner : ∀ τ : ℝ,
      (∫ ξ in (τ + X₀)..(τ + X), (t - τ) * (ξ - τ - X₀)) =
        (t - τ) * ((X - X₀) ^ 2 / 2) := by
    intro τ
    have hd : ∀ ξ ∈ uIcc (τ + X₀) (τ + X),
        HasDerivAt (fun y ↦ (t - τ) * ((y - τ - X₀) ^ 2 / 2))
          ((t - τ) * (ξ - τ - X₀)) ξ := by
      intro ξ _
      have hd1 : HasDerivAt (fun y : ℝ ↦ y - τ - X₀) 1 ξ :=
        ((hasDerivAt_id' ξ).sub_const τ).sub_const X₀
      convert ((hd1.pow 2).div_const 2).const_mul (t - τ) using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul ((continuous_id.sub continuous_const).sub
        continuous_const)).intervalIntegrable _ _)]
    ring
  simp_rw [hinner]
  have hd_out : ∀ τ ∈ uIcc ((X - X₀) / 2) t,
      HasDerivAt (fun s ↦ -((t - s) ^ 2 / 2) * ((X - X₀) ^ 2 / 2))
        ((t - τ) * ((X - X₀) ^ 2 / 2)) τ := by
    intro τ _
    have hd1 : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ := by
      simpa using (hasDerivAt_const τ t).fun_sub (hasDerivAt_id' τ)
    convert (((hd1.pow 2).div_const 2).neg).mul_const ((X - X₀) ^ 2 / 2) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hd_out
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)]
  ring

/-- Quadratic Cauchy–Schwarz lower bound on `edgeSliceIntegral u X₀ X t` for a normalized mild
solution `(u, v)` on `[0, T) × ℝ` with nonnegative `∫_{X₀}^X edgeWaveMoment f g X ξ`. -/
theorem quad_lower_bound_edgeSliceIntegral_of_isNormalizedMild
    {T X₀ X t : ℝ} {f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hε_nn : 0 ≤ ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hsol : IsNormalizedMildWaveSolOn 1 (Ico 0 T ×ˢ univ) f g u v)
    (ht : t ∈ Ioo ((X - X₀) / 2) T) :
    (mTypeFunctional u X₀ X t) ^ 2 /
        (2 * ((X - X₀) / 2) ^ 2 * (t - (X - X₀) / 2) ^ 2 * (t + X)) ≤
      edgeSliceIntegral u X₀ X t := by
  let X₁ : ℝ := (X - X₀) / 2
  have hX₁_pos : 0 < X₁ := by dsimp [X₁]; linarith
  have ht_gt : X₁ < t := ht.1
  have ht_Ico : t ∈ Ico X₁ T := ⟨ht_gt.le, ht.2⟩
  have hux_cont := continuousOn_deriv_space_of_isNormalizedMildWaveSolOn_slab hsol
  let φ : ℝ → ℝ → ℝ := fun τ ξ ↦ (t - τ) * (ξ - τ - X₀)
  have hφ_cont : ContinuousOn (uncurry φ) (Ico 0 T ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).mul
      ((continuousOn_snd.sub continuousOn_fst).sub continuousOn_const)
  have hQ_cont : ContinuousOn
      (fun τ ↦ ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2) (Ico 0 T) :=
    continuousOn_moving_intervalIntegral_mild (F := fun τ ξ ↦ φ τ ξ * (deriv (u τ) ξ) ^ 2)
      ((hφ_cont.mul (hux_cont.pow 2)).congr fun _ _ ↦ rfl)
      (continuous_id.add continuous_const) (continuous_id.add continuous_const)
  have hF_cont : ContinuousOn
      (fun τ ↦ ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * deriv (u τ) ξ) (Ico 0 T) :=
    continuousOn_moving_intervalIntegral_mild (F := fun τ ξ ↦ φ τ ξ * deriv (u τ) ξ)
      ((hφ_cont.mul hux_cont).congr fun _ _ ↦ rfl)
      (continuous_id.add continuous_const) (continuous_id.add continuous_const)
  have hJ_cont : ContinuousOn
      (fun τ ↦ ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ) (Ico 0 T) :=
    continuousOn_moving_intervalIntegral_mild hφ_cont
      (continuous_id.add continuous_const) (continuous_id.add continuous_const)
  let Q₁ : ℝ := ∫ τ in X₁..t, ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2
  let F₁ : ℝ := ∫ τ in X₁..t, ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * deriv (u τ) ξ
  let J₁ : ℝ := ∫ τ in X₁..t, ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ
  have hF₁_eq : F₁ = -mTypeFunctional u X₀ X t :=
    weighted_deriv_integral_eq_neg_mTypeFunctional_of_isNormalizedMild hX₀ hX hf_supp hg_supp hsol
      ht_Ico
  have hJ₁_eq : J₁ = X₁ ^ 2 * (t - X₁) ^ 2 := weight_double_integral_eq_mild
  have hJ₁_pos : 0 < J₁ := by
    rw [hJ₁_eq]; exact mul_pos (sq_pos_of_pos hX₁_pos) (sq_pos_of_pos (sub_pos.2 ht_gt))
  let μ : ℝ := -F₁ / J₁
  have hquad_nn : 0 ≤ Q₁ + 2 * μ * F₁ + μ ^ 2 * J₁ := by
    have hsub : Icc X₁ t ⊆ Ico 0 T := fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
    have hQ_int := (hQ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht_gt.le
    have hF_int := (hF_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht_gt.le
    have hJ_int := (hJ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht_gt.le
    have hlin : Q₁ + 2 * μ * F₁ + μ ^ 2 * J₁ =
        ∫ τ in X₁..t, ((∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2) +
          2 * μ * (∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * deriv (u τ) ξ) +
          μ ^ 2 * (∫ ξ in (τ + X₀)..(τ + X), φ τ ξ)) := by
      dsimp [Q₁, F₁, J₁]
      rw [integral_add (hQ_int.add (hF_int.const_mul (2 * μ))) (hJ_int.const_mul (μ ^ 2)),
        integral_add hQ_int (hF_int.const_mul (2 * μ)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hlin]
    refine integral_nonneg ht_gt.le fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Ico 0 T := ⟨by linarith [hτ.1], hτ.2.trans_lt ht.2⟩
    have huxτ : Continuous (deriv (u τ)) := continuousOn_univ.1 <|
      hux_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨hτ_mem, trivial⟩
    have hφτ : Continuous (φ τ) :=
      continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const)
    have h1 : IntervalIntegrable (fun ξ ↦ φ τ ξ * (deriv (u τ) ξ) ^ 2)
        volume (τ + X₀) (τ + X) :=
      ((hφτ.mul (huxτ.pow 2)).congr fun _ ↦ rfl).intervalIntegrable (μ := volume) (τ + X₀) (τ + X)
    have h2 : IntervalIntegrable (fun ξ ↦ φ τ ξ * deriv (u τ) ξ)
        volume (τ + X₀) (τ + X) :=
      ((hφτ.mul huxτ).congr fun _ ↦ rfl).intervalIntegrable (μ := volume) (τ + X₀) (τ + X)
    have h3 := hφτ.intervalIntegrable (μ := volume) (τ + X₀) (τ + X)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_add h1 (h2.const_mul (2 * μ)),
      ← integral_add (h1.add (h2.const_mul (2 * μ))) (h3.const_mul (μ ^ 2))]
    refine integral_nonneg (by linarith) fun ξ hξ ↦ ?_
    have hφ_nn : 0 ≤ φ τ ξ := mul_nonneg (by linarith [hτ.2]) (by linarith [hξ.1])
    have hsq_id : φ τ ξ * (deriv (u τ) ξ) ^ 2 + 2 * μ * (φ τ ξ * deriv (u τ) ξ) +
        μ ^ 2 * φ τ ξ = φ τ ξ * (deriv (u τ) ξ + μ) ^ 2 := by ring
    rw [hsq_id]
    exact mul_nonneg hφ_nn (sq_nonneg _)
  have hcs : (mTypeFunctional u X₀ X t) ^ 2 / J₁ ≤ Q₁ := by
    have hJ_ne : J₁ ≠ 0 := hJ₁_pos.ne'
    have hsimp : Q₁ + 2 * μ * F₁ + μ ^ 2 * J₁ = Q₁ - F₁ ^ 2 / J₁ := by
      dsimp [μ]; field_simp; ring
    have hF_sq : F₁ ^ 2 = (mTypeFunctional u X₀ X t) ^ 2 := by rw [hF₁_eq, neg_sq]
    rw [hsimp, hF_sq] at hquad_nn
    linarith
  have hQ₁_le_Q : Q₁ ≤ ∫ τ in (0 : ℝ)..t,
      ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2 := by
    have hsub0 : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have h0X₁ : 0 ≤ ∫ τ in (0 : ℝ)..X₁,
        ∫ ξ in (τ + X₀)..(τ + X), φ τ ξ * (deriv (u τ) ξ) ^ 2 := by
      refine integral_nonneg hX₁_pos.le fun τ hτ ↦ integral_nonneg (by linarith) fun ξ hξ ↦ ?_
      have hφ_nn : 0 ≤ φ τ ξ := mul_nonneg (by linarith [hτ.2, ht_gt]) (by linarith [hξ.1])
      exact mul_nonneg hφ_nn (sq_nonneg _)
    have hadj := integral_add_adjacent_intervals
      ((hQ_cont.mono (Icc_subset_Icc_right ht_gt.le |>.trans hsub0)).intervalIntegrable_of_Icc
        (μ := volume) hX₁_pos.le)
      ((hQ_cont.mono (Icc_subset_Icc_left hX₁_pos.le |>.trans hsub0)).intervalIntegrable_of_Icc
        (μ := volume) ht_gt.le)
    dsimp [Q₁]; linarith
  have hslice := le_waveNonlinearSlice hX₀ hX (by linarith [ht_gt])
    (hux_cont.mono (prod_mono (fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩) Subset.rfl))
  have htX_pos : 0 < t + X := by linarith [hX₀, hX, hX₁_pos, ht_gt]
  have hG1_lb : (1 / (t + X)) * ((mTypeFunctional u X₀ X t) ^ 2 / J₁) ≤
      waveNonlinearSlice u X₀ X t :=
    (mul_le_mul_of_nonneg_left (hcs.trans hQ₁_le_Q) (by positivity)).trans hslice
  have hdecomp := edgeSliceIntegral_eq_eps_add_half_waveNonlinearSlice_of_isNormalizedMild hX₀ hX
    hf_supp hg_supp hg_loc hsol ht_Ico
  have hlhs_eq : (mTypeFunctional u X₀ X t) ^ 2 / (2 * X₁ ^ 2 * (t - X₁) ^ 2 * (t + X)) =
      (1 / 2) * ((1 / (t + X)) * ((mTypeFunctional u X₀ X t) ^ 2 / J₁)) := by
    rw [hJ₁_eq]; field_simp
  rw [hlhs_eq, hdecomp]
  linarith

end MildMovingSlice

/-! ### 3. Normalized ($\alpha = \beta = 1$) Mild Finite-Time M-Type Blowup -/

section NormalizedMildMTypeBlowup

/-- **Normalized mild slab finite-time M-type blowup.** If $0 < X_0 < X$, $(f, g)$ vanish for
$|x| \ge X$, $g$ is locally integrable, and $\varepsilon = \int_{X_0}^X \mathrm{edgeWaveMoment}\,
f\,g\,X\,\xi\,\mathrm{d}\xi > 0$, then every normalized mild solution $(u, v)$ of
$u_{tt} - u_{xx} = u_x^2$ on $[0, T) \times \mathbb{R}$ satisfies
$T < \mathrm{mTypeBlowupHorizon}\,X_0\,X\,\varepsilon$. -/
theorem lifespan_lt_mTypeBlowupHorizon_of_isNormalizedMild
    {T X₀ X : ℝ} {f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hsol : IsNormalizedMildWaveSolOn 1 (Ico 0 T ×ˢ univ) f g u v) :
    T < mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) := by
  by_cases hTX₁ : (X - X₀) / 2 < T
  · have hX₁_pos : 0 < (X - X₀) / 2 := by linarith
    refine lt_mTypeBlowupHorizon_of_second_order_ineq hX₀ hX hε hTX₁
      (mTypeFunctional_at_start u X₀ X) (by simp)
      (fun t ht ↦ (hasDerivAt_mTypeFunctional_of_isNormalizedMild hg_loc hsol hX hTX₁
        ⟨hX₁_pos.trans_le ht.1, ht.2⟩).1)
      (fun t ht ↦ (hasDerivAt_mTypeFunctional_of_isNormalizedMild hg_loc hsol hX hTX₁
        ⟨hX₁_pos.trans_le ht.1, ht.2⟩).2)
      (fun t ht ↦ ?_)
      (fun t ht ↦ quad_lower_bound_edgeSliceIntegral_of_isNormalizedMild hX₀ hX hf_supp hg_supp
        hg_loc hε.le hsol ht)
    have hdecomp := edgeSliceIntegral_eq_eps_add_half_waveNonlinearSlice_of_isNormalizedMild hX₀ hX
      hf_supp hg_supp hg_loc hsol ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hux_cont := continuousOn_deriv_space_of_isNormalizedMildWaveSolOn_slab hsol
    have hslice := le_waveNonlinearSlice hX₀ hX ht0
      (hux_cont.mono (prod_mono (fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩) Subset.rfl))
    have hnn_lhs : 0 ≤ (1 / (t + X)) * ∫ τ in (0 : ℝ)..t, ∫ ξ in (τ + X₀)..(τ + X),
        (t - τ) * (ξ - τ - X₀) * (deriv (u τ) ξ) ^ 2 := by
      have htX_pos : 0 < t + X := by linarith
      refine mul_nonneg (by positivity) (integral_nonneg ht0 fun τ hτ ↦
        integral_nonneg (by linarith) fun ξ hξ ↦ ?_)
      exact mul_nonneg (mul_nonneg (by linarith [hτ.2]) (by linarith [hξ.1])) (sq_nonneg _)
    linarith
  · exact (not_lt.1 hTX₁).trans_lt (half_sub_lt_mTypeBlowupHorizon hX₀ hX hε)

/-- Non-strict lifespan upper bound corollary of
`lifespan_lt_mTypeBlowupHorizon_of_isNormalizedMild`. -/
theorem lifespan_le_mTypeBlowupHorizon_of_isNormalizedMild
    {T X₀ X : ℝ} {f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hsol : IsNormalizedMildWaveSolOn 1 (Ico 0 T ×ˢ univ) f g u v) :
    T ≤ mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) :=
  (lifespan_lt_mTypeBlowupHorizon_of_isNormalizedMild hX₀ hX hf_supp hg_supp hg_loc hε hsol).le

end NormalizedMildMTypeBlowup

/-! ### 4. General ($\alpha > 0, \beta > 0$) Mild M-Type Blowup, Cone Lifespans, and Witness -/

section GeneralMildMTypeBlowup

private lemma integral_edgeWaveMoment_rescaled_mild {α β Y₀ Y : ℝ} {f g : ℝ → ℝ} (hβ : 0 < β) :
    (∫ x in (Y₀ / Real.sqrt β)..(Y / Real.sqrt β),
        edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
          (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x) =
      (α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  have hpt : ∀ x : ℝ,
      edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
          (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x =
        (α / β) * generalEdgeWaveMoment β f g Y (Real.sqrt β * x) := by
    intro x
    rw [edgeWaveMoment_def, generalEdgeWaveMoment_def, intervalIntegral.integral_const_mul,
      integral_comp_mul_left (fun y ↦ g y) hs, mul_div_cancel₀ Y hs, smul_eq_mul]
    field_simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_mul_left (fun y ↦ generalEdgeWaveMoment β f g Y y) hs,
    mul_div_cancel₀ Y₀ hs, mul_div_cancel₀ Y hs, smul_eq_mul]
  ring

private lemma rescaled_support_of_supp_mild {β Y : ℝ} {h : ℝ → ℝ} (hβ : 0 < β)
    (hh : ∀ y, Y ≤ |y| → h y = 0) (α : ℝ) :
    ∀ x, Y / Real.sqrt β ≤ |x| → (α / β) * h (Real.sqrt β * x) = 0 := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  intro x hx
  have hy : Y ≤ |Real.sqrt β * x| := by
    rw [abs_mul, abs_of_pos hs_pos]
    exact (div_le_iff₀' hs_pos).1 hx
  rw [hh _ hy, mul_zero]

private lemma rescaled_locallyIntegrable_mild {α β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ}
    (hg_loc : LocallyIntegrable g volume) :
    LocallyIntegrable (fun x ↦ (α / β) * g (Real.sqrt β * x)) volume := by
  have hs : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  exact (locallyIntegrable_comp_mul_left hg_loc hs).smul (α / β)

/-- **Strict finite-time M-type blowup bound for mild slab solutions ($\alpha > 0, \beta > 0$).**
If $0 < Y_0 < Y$, $(f, g)$ vanish for $|y| \ge Y$, $g$ is locally integrable, and
$I = \int_{Y_0}^Y \mathrm{generalEdgeWaveMoment}\,\beta\,f\,g\,Y\,y\,\mathrm{d}y > 0$, then every
mild $W^{1,\infty} \times L^\infty$ slab solution `IsMildCosmologicalWaveSolBefore α β T f g u`
satisfies
$$T < \mathrm{mTypeBlowupHorizon}\,(Y_0 / \sqrt{\beta})\,(Y / \sqrt{\beta})\,
  \Bigl(\frac{\alpha}{\beta \sqrt{\beta}}\, I\Bigr).$$ -/
theorem lifespan_lt_mTypeBlowupHorizon_of_mild
    {α β T Y₀ Y : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
    (hsol : IsMildCosmologicalWaveSolBefore α β T f g u) :
    T < mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
      ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hX₀ : 0 < Y₀ / Real.sqrt β := div_pos hY₀ hs_pos
  have hX : Y₀ / Real.sqrt β < Y / Real.sqrt β := div_lt_div_of_pos_right hY hs_pos
  obtain ⟨vx', hvx'⟩ := isNormalizedMildWaveSolOn_of_isMildBefore hsol
  have hsol_norm := isNormalizedMildWaveSolOn_one_mul (α / β) hvx'
  have hε : 0 < ∫ x in (Y₀ / Real.sqrt β)..(Y / Real.sqrt β),
      edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
        (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x := by
    rw [integral_edgeWaveMoment_rescaled_mild hβ]; positivity
  have hlt := lifespan_lt_mTypeBlowupHorizon_of_isNormalizedMild hX₀ hX
    (rescaled_support_of_supp_mild hβ hf_supp α) (rescaled_support_of_supp_mild hβ hg_supp α)
    (rescaled_locallyIntegrable_mild hβ hg_loc) hε hsol_norm
  rwa [integral_edgeWaveMoment_rescaled_mild hβ] at hlt

/-- Non-strict lifespan upper bound corollary of `lifespan_lt_mTypeBlowupHorizon_of_mild`. -/
theorem lifespan_le_mTypeBlowupHorizon_of_mild
    {α β T Y₀ Y : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
    (hsol : IsMildCosmologicalWaveSolBefore α β T f g u) :
    T ≤ mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
      ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) :=
  (lifespan_lt_mTypeBlowupHorizon_of_mild hα hβ hY₀ hY hf_supp hg_supp hg_loc hI hsol).le

/-- **Non-existence of global mild solutions ($\alpha = \beta = 1$).** Under compact support in
$[-X, X]$, locally integrable initial velocity $g$, and positive integrated `edgeWaveMoment` on
$[X_0, X]$, no global mild $W^{1,\infty} \times L^\infty$ forward-time solution of
$u_{tt} - u_{xx} = u_x^2$ exists. -/
theorem not_isMildGlobalCosmologicalWaveSol_normalized_of_pos_edgeWaveMoment
    {X₀ X : ℝ} {f g : ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ) :
    ¬ ∃ u : ℝ → ℝ → ℝ, IsMildGlobalCosmologicalWaveSol 1 1 f g u := by
  rintro ⟨u, hu⟩
  let TStar := mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
  have hT_pos : 0 < TStar := mTypeBlowupHorizon_pos hX₀ hX hε
  have hI : 0 < ∫ ξ in X₀..X, generalEdgeWaveMoment 1 f g X ξ := by
    simpa only [generalEdgeWaveMoment_one] using hε
  have hlt := lifespan_lt_mTypeBlowupHorizon_of_mild one_pos one_pos hX₀ hX hf_supp hg_supp
    hg_loc hI (hu.toBefore hT_pos)
  simp only [Real.sqrt_one, div_one, mul_one, one_mul, generalEdgeWaveMoment_one] at hlt
  exact lt_irrefl TStar hlt

/-- **Non-existence of global mild solutions for all $\alpha > 0$ and $\beta > 0$.** Under
compact support in $[-Y, Y]$, locally integrable $g$, and positive integrated
`generalEdgeWaveMoment` on $[Y_0, Y]$, no global mild $W^{1,\infty} \times L^\infty$ forward-time
solution of $v_{tt} = \alpha v_y^2 + \beta v_{yy}$ exists. -/
theorem not_isMildGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment
    {α β Y₀ Y : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) :
    ¬ ∃ v : ℝ → ℝ → ℝ, IsMildGlobalCosmologicalWaveSol α β f g v := by
  rintro ⟨v, hv⟩
  let TStar := mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
    ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hT_pos : 0 < TStar := mTypeBlowupHorizon_pos (div_pos hY₀ hs_pos)
    (div_lt_div_of_pos_right hY hs_pos) (by positivity)
  exact lt_irrefl TStar (lifespan_lt_mTypeBlowupHorizon_of_mild hα hβ hY₀ hY hf_supp hg_supp hg_loc
    hI (hv.toBefore hT_pos))

/-- **Finite local blowup time for general mild cone-lifespan solutions ($\alpha > 0, \beta > 0$).**
Every mild cone-lifespan solution of $v_{tt} = \alpha v_y^2 + \beta v_{yy}$ on
`Wave1D.coneLifespanDomain T` with compactly supported data and positive integrated
`generalEdgeWaveMoment` has a point $y \in \mathbb{R}$ where $T(y)$ lies strictly below the
rescaled `mTypeBlowupHorizon`. -/
theorem exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general
    {α β Y₀ Y : ℝ} {T f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
    (hcone : IsMildConeLifespanWaveSol α β T f g v) :
    ∃ y : ℝ, T y < mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
      ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) := by
  by_contra! hge
  let TStar := mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
    ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hX₀ : 0 < Y₀ / Real.sqrt β := div_pos hY₀ hs_pos
  have hX : Y₀ / Real.sqrt β < Y / Real.sqrt β := div_lt_div_of_pos_right hY hs_pos
  obtain ⟨vx', hvx'⟩ := isNormalizedMildWaveSolOn_of_isMildCone hge hcone
  have hsol_norm := isNormalizedMildWaveSolOn_one_mul (α / β) hvx'
  have hε : 0 < ∫ x in (Y₀ / Real.sqrt β)..(Y / Real.sqrt β),
      edgeWaveMoment (fun x ↦ (α / β) * f (Real.sqrt β * x))
        (fun x ↦ (α / β) * g (Real.sqrt β * x)) (Y / Real.sqrt β) x := by
    rw [integral_edgeWaveMoment_rescaled_mild hβ]; positivity
  have hlt := lifespan_lt_mTypeBlowupHorizon_of_isNormalizedMild hX₀ hX
    (rescaled_support_of_supp_mild hβ hf_supp α) (rescaled_support_of_supp_mild hβ hg_supp α)
    (rescaled_locallyIntegrable_mild hβ hg_loc) hε hsol_norm
  rw [integral_edgeWaveMoment_rescaled_mild hβ] at hlt
  exact lt_irrefl TStar hlt

/-- Non-strict local blowup-time corollary of
`exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general`. -/
theorem exists_le_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general
    {α β Y₀ Y : ℝ} {T f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hY₀ : 0 < Y₀) (hY : Y₀ < Y)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hI : 0 < ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y)
    (hcone : IsMildConeLifespanWaveSol α β T f g v) :
    ∃ y : ℝ, T y ≤ mTypeBlowupHorizon (Y₀ / Real.sqrt β) (Y / Real.sqrt β)
      ((α / (β * Real.sqrt β)) * ∫ y in Y₀..Y, generalEdgeWaveMoment β f g Y y) :=
  let ⟨y, hy⟩ := exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general hα hβ hY₀ hY
    hf_supp hg_supp hg_loc hI hcone
  ⟨y, hy.le⟩

/-- **Finite local blowup time for normalized mild cone-lifespan solutions ($\alpha = \beta = 1$).**
Every mild cone-lifespan solution of $u_{tt} - u_{xx} = u_x^2$ on `Wave1D.coneLifespanDomain T`
with compactly supported data and positive integrated `edgeWaveMoment` has a point $x \in
\mathbb{R}$ where $T(x) < \mathrm{mTypeBlowupHorizon}\,X_0\,X\,\varepsilon$. -/
theorem exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol
    {X₀ X : ℝ} {T f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hcone : IsMildConeLifespanWaveSol 1 1 T f g u) :
    ∃ x : ℝ, T x < mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) := by
  have hI : 0 < ∫ ξ in X₀..X, generalEdgeWaveMoment 1 f g X ξ := by
    simpa only [generalEdgeWaveMoment_one] using hε
  obtain ⟨x, hx⟩ :=
    exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol_general one_pos one_pos
    hX₀ hX hf_supp hg_supp hg_loc hI hcone
  simp only [Real.sqrt_one, div_one, mul_one, one_mul, generalEdgeWaveMoment_one] at hx
  exact ⟨x, hx⟩

/-- Non-strict local blowup-time corollary of
`exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol`. -/
theorem exists_le_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol
    {X₀ X : ℝ} {T f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ < X)
    (hf_supp : ∀ x, X ≤ |x| → f x = 0) (hg_supp : ∀ x, X ≤ |x| → g x = 0)
    (hg_loc : LocallyIntegrable g volume)
    (hε : 0 < ∫ ξ in X₀..X, edgeWaveMoment f g X ξ)
    (hcone : IsMildConeLifespanWaveSol 1 1 T f g u) :
    ∃ x : ℝ, T x ≤ mTypeBlowupHorizon X₀ X (∫ ξ in X₀..X, edgeWaveMoment f g X ξ) :=
  let ⟨x, hx⟩ := exists_lt_mTypeBlowupHorizon_of_isMildConeLifespanWaveSol hX₀ hX hf_supp hg_supp
    hg_loc hε hcone
  ⟨x, hx.le⟩

/-- **Speed-$\sqrt{\beta}$ finite speed of propagation for mild slab solutions.** For any
$\alpha \in \mathbb{R}$, $\beta > 0$, and initial data $(f, g)$ supported in $[-Y, Y]$, every mild
slab solution `IsMildCosmologicalWaveSolBefore α β T f g v` vanishes whenever
$|y| \ge \sqrt{\beta}\, t + Y$. -/
theorem eq_zero_outside_wave_cone_general_of_isMild
    {α β T Y : ℝ} {f g : ℝ → ℝ} {v : ℝ → ℝ → ℝ} (hβ : 0 < β)
    (hsol : IsMildCosmologicalWaveSolBefore α β T f g v)
    (hf_supp : ∀ y, Y ≤ |y| → f y = 0) (hg_supp : ∀ y, Y ≤ |y| → g y = 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) {y : ℝ} (hy : Real.sqrt β * t + Y ≤ |y|) :
    v t y = 0 := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hs : Real.sqrt β ≠ 0 := hs_pos.ne'
  obtain ⟨vx', hvx'⟩ := isNormalizedMildWaveSolOn_of_isMildBefore hsol
  have hx : t + Y / Real.sqrt β ≤ |y / Real.sqrt β| := by
    rw [abs_div, abs_of_pos hs_pos]
    refine (le_div_iff₀' hs_pos).2 ?_
    calc Real.sqrt β * (t + Y / Real.sqrt β)
        = Real.sqrt β * t + Real.sqrt β * (Y / Real.sqrt β) := mul_add _ _ _
      _ = Real.sqrt β * t + Y := by rw [mul_div_cancel₀ Y hs]
      _ ≤ |y| := hy
  have hf_res : ∀ x, Y / Real.sqrt β ≤ |x| → f (Real.sqrt β * x) = 0 := fun x hx' ↦ by
    apply hf_supp
    rw [abs_mul, abs_of_pos hs_pos]
    exact (div_le_iff₀' hs_pos).1 hx'
  have hg_res : ∀ x, Y / Real.sqrt β ≤ |x| → g (Real.sqrt β * x) = 0 := fun x hx' ↦ by
    apply hg_supp
    rw [abs_mul, abs_of_pos hs_pos]
    exact (div_le_iff₀' hs_pos).1 hx'
  have hu_zero := (eq_zero_of_isNormalizedMildWaveSolOn_outside_cone hvx' hf_res hg_res
    (p := (t, y / Real.sqrt β)) ⟨ht, trivial⟩ hx).1
  simpa only [mul_div_cancel₀ y hs] using hu_zero

/-- **Concrete $C_c^\infty((-1, 1))$ mild M-type blowup witness for all $\alpha > 0$ and
$\beta > 0$.** For initial data `(0, compactGaussianBump)`, `generalEdgeWaveMoment` is nonnegative
on `(1/8, 1)` with strictly positive integral, and no global mild $W^{1,\infty} \times L^\infty$
solution `IsMildGlobalCosmologicalWaveSol α β 0 compactGaussianBump` exists. -/
theorem not_isMildGlobalCosmologicalWaveSol_compactGaussianBump
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ y ∈ Ioo (1 / 8 : ℝ) 1, 0 ≤ generalEdgeWaveMoment β 0 compactGaussianBump 1 y) ∧
      (0 < ∫ y in (1 / 8 : ℝ)..1, generalEdgeWaveMoment β 0 compactGaussianBump 1 y) ∧
      ¬ ∃ v : ℝ → ℝ → ℝ, IsMildGlobalCosmologicalWaveSol α β 0 compactGaussianBump v := by
  have hcl := not_isGlobalCosmologicalWaveSol_compactGaussianBump hα hβ
  have hg_loc : LocallyIntegrable compactGaussianBump volume :=
    contDiff_compactGaussianBump.continuous.locallyIntegrable
  exact ⟨hcl.1, hcl.2.1, not_isMildGlobalCosmologicalWaveSol_of_pos_generalEdgeWaveMoment hα hβ
    (by norm_num) (by norm_num) (fun _ _ ↦ rfl) compactGaussianBump_eq_zero_of_one_le_abs
    hg_loc hcl.2.1⟩

end GeneralMildMTypeBlowup

end Papers.arxiv_2205_01055

end

end
