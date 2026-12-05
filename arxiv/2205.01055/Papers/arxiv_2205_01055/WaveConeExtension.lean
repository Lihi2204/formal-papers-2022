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

public import Papers.arxiv_2205_01055.WaveConeDuhamel

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time-Shifted Duhamel Identity and Local Backward-Cone Slice Extension

Establishes the time-shifted inhomogeneous d'Alembert / Duhamel composition identity and
constructs local upward slice extensions of normalized mild wave solutions on backward light cones
without global boundedness hypotheses via `ContDiffBump` cutoffs
(`extends_isNormalizedMildWaveSolOn_cone_slice`, `main.tex`,
Appendix B lines 745–751).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Metric Set TauCeti.PDE intervalIntegral
open scoped ContDiff Topology

/-! ### Local Upward Slice Extension from a Backward Light Cone -/

section ConeSliceExtension

private def smoothCutoffBump (x₀ r R : ℝ) (hr : 0 < r) (hR : r < R) : ContDiffBump x₀ where
  rIn := (r + R) / 2
  rOut := R
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private lemma smoothCutoff_eventuallyEq_one {x₀ r R : ℝ} (hr : 0 < r) (hR : r < R) {y : ℝ}
    (hy : y ∈ Icc (x₀ - r) (x₀ + r)) :
    (smoothCutoffBump x₀ r R hr hR : ℝ → ℝ) =ᶠ[𝓝 y] 1 := by
  refine (smoothCutoffBump x₀ r R hr hR).eventuallyEq_one_of_mem_ball ?_
  rw [Metric.mem_ball, Real.dist_eq]
  change |y - x₀| < (r + R) / 2
  exact abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma smoothCutoff_eventuallyEq_zero {x₀ r R : ℝ} (hr : 0 < r) (hR : r < R) {y : ℝ}
    (hy : R < |y - x₀|) :
    (smoothCutoffBump x₀ r R hr hR : ℝ → ℝ) =ᶠ[𝓝 y] 0 := by
  have hopen : IsOpen {z : ℝ | R < |z - x₀|} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
  filter_upwards [hopen.mem_nhds hy] with z hz
  exact (smoothCutoffBump x₀ r R hr hR).zero_of_le_dist (by rw [Real.dist_eq]; exact hz.le)

private lemma continuous_bound_of_compact_zero_outside {x₀ R' : ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) (hzero : ∀ y, R' ≤ |y - x₀| → h y = 0) :
    ∃ M ≥ 0, ∀ y, |h y| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn h (Icc (x₀ - R') (x₀ + R')))
  refine ⟨max M₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : R' ≤ |y - x₀|
  · rw [hzero y hy, abs_zero]; exact le_max_right _ _
  · push Not at hy
    have hmem : y ∈ Icc (x₀ - R') (x₀ + R') := ⟨by linarith [(abs_lt.1 hy).1],
      by linarith [(abs_lt.1 hy).2]⟩
    exact ((Real.norm_eq_abs _).symm.trans_le (hM₀ y hmem)).trans (le_max_left _ _)

private lemma dAlembert_add_duhamel_timeShift {α t₁ τ x : ℝ} {f f' g u₁ vt₀ : ℝ → ℝ}
    {v₀ : ℝ → ℝ → ℝ} (ht₁ : 0 ≤ t₁) (hτ : 0 ≤ τ)
    (hf : ∀ z ∈ Icc (x - (t₁ + τ)) (x + (t₁ + τ)), HasDerivAt f (f' z) z)
    (hf' : ContinuousOn f' (Icc (x - (t₁ + τ)) (x + (t₁ + τ))))
    (hg : ContinuousOn g (Icc (x - (t₁ + τ)) (x + (t₁ + τ))))
    (hv₀ : ContinuousOn (uncurry v₀) (Wave1D.closedBackwardLightCone 1 (t₁ + τ) x ∩ {p | p.1 ≤ t₁}))
    (hu₁ : ∀ z ∈ Icc (x - τ) (x + τ),
      u₁ z = dAlembert f g t₁ z +
        (α / 2) * ∫ s in (0 : ℝ)..t₁, ∫ y in (z - t₁ + s)..(z + t₁ - s), (v₀ s y) ^ 2)
    (hvt₀ : ∀ z ∈ Icc (x - τ) (x + τ),
      vt₀ z = (1 / 2) * (f' (z + t₁) - f' (z - t₁) + g (z + t₁) + g (z - t₁)) +
        (α / 2) * ∫ s in (0 : ℝ)..t₁, ((v₀ s (z + t₁ - s)) ^ 2 + (v₀ s (z - t₁ + s)) ^ 2)) :
    dAlembert u₁ vt₀ τ x = dAlembert f g (t₁ + τ) x +
      (α / 2) * ∫ s in (0 : ℝ)..t₁, ∫ y in (x - (t₁ + τ) + s)..(x + (t₁ +
        τ) - s), (v₀ s y) ^ 2 := by
  let I : Set ℝ := Icc (x - (t₁ + τ)) (x + (t₁ + τ))
  let C := Wave1D.closedBackwardLightCone 1 (t₁ + τ) x ∩ {p | p.1 ≤ t₁}
  let w : ℝ → ℝ → ℝ := fun s y ↦ (v₀ s y) ^ 2
  have hw : ContinuousOn (uncurry w) C := hv₀.pow 2
  have hC_mem : ∀ s ∈ Icc 0 t₁, ∀ y ∈ Icc (x - (t₁ + τ) + s) (x + (t₁ + τ) - s), (s, y) ∈ C :=
    fun s hs y hy ↦ ⟨⟨hs.1, by linarith [hs.2], (by
      rw [one_mul]; exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩, hs.2⟩
  have hC_char : ∀ z ∈ Icc (x - τ) (x + τ), ∀ s ∈ Icc 0 t₁,
      (s, z + t₁ - s) ∈ C ∧ (s, z - t₁ + s) ∈ C := fun z hz s hs ↦
    ⟨hC_mem s hs _ ⟨by linarith [hz.1, hs.2], by linarith [hz.2, hs.2]⟩,
     hC_mem s hs _ ⟨by linarith [hz.1, hs.2], by linarith [hz.2, hs.2]⟩⟩
  have hlin : dAlembert (dAlembert f g t₁)
      (fun z ↦ (1 / 2) * (f' (z + t₁) - f' (z - t₁) + g (z + t₁) + g (z - t₁))) τ x =
      dAlembert f g (t₁ + τ) x := by
    have hg_int : ∀ a b, a ∈ I → b ∈ I → IntervalIntegrable g volume a b := fun a b ha hb ↦
      (hg.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hadd_c : ∀ c : ℝ, Continuous (fun z ↦ z + c) := fun _ ↦ continuous_id.add continuous_const
    have hf_shift : ∀ c : ℝ, x - τ + c ∈ I → x + τ + c ∈ I →
        ∫ z in (x - τ)..(x + τ), f' (z + c) = f (x + τ + c) - f (x - τ + c) := fun c ha hb ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        (fun z hz ↦ ((hf (z + c) ⟨by linarith [hz.1, ha.1], by linarith [hz.2, hb.2]⟩).comp z
          ((hasDerivAt_id z).add_const c)).continuousAt.continuousWithinAt)
        (fun z hz ↦ ((hf (z + c) ⟨by linarith [hz.1, ha.1], by linarith [hz.2, hb.2]⟩).comp z
          ((hasDerivAt_id z).add_const c)).congr_deriv (mul_one _))
        ((hf'.comp (hadd_c c).continuousOn fun z hz ↦
          ⟨by linarith [hz.1, ha.1], by linarith [hz.2, hb.2]⟩).intervalIntegrable_of_Icc
          (by linarith))
    have hif : ∀ c : ℝ, x - τ + c ∈ I → x + τ + c ∈ I →
        IntervalIntegrable (fun z ↦ f' (z + c)) volume (x - τ) (x + τ) := fun c ha hb ↦
      (hf'.comp (hadd_c c).continuousOn fun z hz ↦
        ⟨by linarith [hz.1, ha.1], by linarith [hz.2, hb.2]⟩).intervalIntegrable_of_Icc
        (by linarith)
    have hig : ∀ c : ℝ, x - τ + c ∈ I → x + τ + c ∈ I →
        IntervalIntegrable (fun z ↦ g (z + c)) volume (x - τ) (x + τ) := fun c ha hb ↦
      (hg.comp (hadd_c c).continuousOn fun z hz ↦
        ⟨by linarith [hz.1, ha.1], by linarith [hz.2, hb.2]⟩).intervalIntegrable_of_Icc
        (by linarith)
    have hp1 : x - τ + t₁ ∈ I := ⟨by linarith, by linarith⟩
    have hp2 : x + τ + t₁ ∈ I := ⟨by linarith, by linarith⟩
    have hm1 : x - τ + (-t₁) ∈ I := ⟨by linarith, by linarith⟩
    have hm2 : x + τ + (-t₁) ∈ I := ⟨by linarith, by linarith⟩
    have h1 := hf_shift t₁ hp1 hp2
    have h2 := hf_shift (-t₁) hm1 hm2
    simp only [← sub_eq_add_neg] at h2
    have hg1 := intervalIntegral.integral_comp_add_right g t₁ (a := x - τ) (b := x + τ)
    have hg2 := intervalIntegral.integral_comp_sub_right g t₁ (a := x - τ) (b := x + τ)
    have hlin_int : ∫ z in (x - τ)..(x + τ),
        ((1 / 2 : ℝ) * (f' (z + t₁) - f' (z - t₁) + g (z + t₁) + g (z - t₁))) =
        (1 / 2) * (((f (x + τ + t₁) - f (x - τ + t₁)) - (f (x + τ - t₁) - f (x - τ - t₁))) +
          (∫ y in (x - τ + t₁)..(x + τ + t₁), g y) +
          (∫ y in (x - τ - t₁)..(x + τ - t₁), g y)) := by
      have hi2 := hif (-t₁) hm1 hm2; have hig2 := hig (-t₁) hm1 hm2
      simp only [← sub_eq_add_neg] at hi2 hig2
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (((hif t₁ hp1 hp2).sub hi2).add (hig t₁ hp1 hp2)) hig2,
        intervalIntegral.integral_add ((hif t₁ hp1 hp2).sub hi2) (hig t₁ hp1 hp2),
        intervalIntegral.integral_sub (hif t₁ hp1 hp2) hi2, h1, h2, hg1, hg2]
    have hc1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int (x - τ - t₁) (x - τ + t₁) hm1 hp1) (hg_int (x - τ + t₁) (x + τ + t₁) hp1 hp2)
    have hc2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int (x - τ - t₁) (x + τ - t₁) hm1 hm2) (hg_int (x + τ - t₁) (x + τ + t₁) hm2 hp2)
    rw [dAlembert_def, dAlembert_def, dAlembert_def, dAlembert_def, hlin_int]
    simp only [smul_eq_mul, show (x + τ) + t₁ = x + (t₁ + τ) by ring,
      show (x - τ) - t₁ = x - (t₁ + τ) by ring] at hc1 hc2 ⊢
    linarith [hc1, hc2]
  let W₀ : ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..t₁, ∫ y in (z - t₁ + s)..(z + t₁ - s), w s y
  let Wt₀ : ℝ → ℝ := fun z ↦ ∫ s in (0 : ℝ)..t₁, (w s (z + t₁ - s) + w s (z - t₁ + s))
  let F : ℝ → ℝ → ℝ := fun z s ↦ w s (z + t₁ - s) + w s (z - t₁ + s)
  have hF_c : ContinuousOn (uncurry F) (Icc (x - τ) (x + τ) ×ˢ Icc 0 t₁) := by
    have hmap1 : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1 + t₁ - q.2)) :=
      continuous_snd.prodMk ((continuous_fst.add continuous_const).sub continuous_snd)
    have hmap2 : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1 - t₁ + q.2)) :=
      continuous_snd.prodMk ((continuous_fst.sub continuous_const).add continuous_snd)
    have hF1 : ContinuousOn (fun q : ℝ × ℝ ↦ w q.2 (q.1 + t₁ - q.2))
        (Icc (x - τ) (x + τ) ×ˢ Icc 0 t₁) :=
      hw.comp hmap1.continuousOn fun q hq ↦ (hC_char q.1 hq.1 q.2 hq.2).1
    have hF2 : ContinuousOn (fun q : ℝ × ℝ ↦ w q.2 (q.1 - t₁ + q.2))
        (Icc (x - τ) (x + τ) ×ˢ Icc 0 t₁) :=
      hw.comp hmap2.continuousOn fun q hq ↦ (hC_char q.1 hq.1 q.2 hq.2).2
    exact hF1.add hF2
  have hnl : (1 / 2) * (W₀ (x + τ) + W₀ (x - τ)) + (1 / 2) * ∫ z in (x - τ)..(x + τ), Wt₀ z =
      ∫ s in (0 : ℝ)..t₁, ∫ y in (x - (t₁ + τ) + s)..(x + (t₁ + τ) - s), w s y := by
    have hF_int : IntegrableOn (uncurry F) (uIoc (x - τ) (x + τ) ×ˢ uIoc 0 t₁) := by
      rw [uIoc_of_le (by linarith), uIoc_of_le ht₁]
      exact (hF_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hw_int : ∀ s ∈ Icc 0 t₁, ∀ a b, a ∈ Icc (x - (t₁ + τ) + s) (x + (t₁ + τ) - s) →
        b ∈ Icc (x - (t₁ + τ) + s) (x + (t₁ + τ) - s) → IntervalIntegrable (w s) volume a b :=
      fun s hs a b ha hb ↦ (hw.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
        hC_mem s hs y (uIcc_subset_Icc ha hb hy)).intervalIntegrable
    have hW_int : ∀ z ∈ Icc (x - τ) (x + τ),
        IntervalIntegrable (fun s ↦ ∫ y in (z - t₁ + s)..(z + t₁ - s), w s y) volume 0 t₁ := by
      intro z hz
      let wext : ℝ → ℝ → ℝ := fun y s ↦ w s (max (x - (t₁ + τ) + s) (min y (x + (t₁ + τ) - s)))
      have hwext_c : ContinuousOn (uncurry wext) (I ×ˢ Icc 0 t₁) := by
        have hmap : Continuous (fun q : ℝ × ℝ ↦
            (q.2, max (x - (t₁ + τ) + q.2) (min q.1 (x + (t₁ + τ) - q.2)))) :=
          continuous_snd.prodMk ((continuous_const.add continuous_snd).max
            (continuous_fst.min (continuous_const.sub continuous_snd)))
        exact hw.comp hmap.continuousOn fun q hq ↦
          hC_mem q.2 hq.2 _ ⟨le_max_left _ _, max_le (by linarith [hq.2.2]) (min_le_right _ _)⟩
      have ha_c : ContinuousOn (fun s ↦ z - t₁ + s) (Icc 0 t₁) :=
        (continuous_const.add continuous_id).continuousOn
      have hb_c : ContinuousOn (fun s ↦ z + t₁ - s) (Icc 0 t₁) :=
        (continuous_const.sub continuous_id).continuousOn
      have hint_c := intervalIntegral.continuousOn_integral_of_continuousOn hwext_c ha_c hb_c
        (fun s hs ↦ ⟨by linarith [hz.1, hs.1], by linarith [hz.2, hs.2]⟩)
        (fun s hs ↦ ⟨by linarith [hz.1, hs.2], by linarith [hz.2, hs.1]⟩)
      exact (hint_c.congr fun s hs ↦ intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le (by linarith [hs.2])] at hy
        dsimp only [wext]
        rw [min_eq_left (by linarith [hz.2, hy.2] : y ≤ x + (t₁ + τ) - s),
          max_eq_right (by linarith [hz.1, hy.1] : x - (t₁ + τ) + s ≤ y)]).intervalIntegrable_of_Icc
        ht₁
    have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hF_int
    have hswap_int : IntervalIntegrable (fun s ↦ ∫ z in (x - τ)..(x + τ), F z s) volume 0 t₁ :=
      (intervalIntegral.continuousOn_integral_of_continuousOn hF_c continuousOn_const
        continuousOn_const (fun _ _ ↦ ⟨le_rfl, by linarith⟩)
        (fun _ _ ↦ ⟨by linarith, le_rfl⟩)).intervalIntegrable_of_Icc ht₁
    have hW_sum : W₀ (x + τ) + W₀ (x - τ) =
        ∫ s in (0 : ℝ)..t₁, ((∫ y in (x + τ - t₁ + s)..(x + τ + t₁ - s), w s y) +
          ∫ y in (x - τ - t₁ + s)..(x - τ + t₁ - s), w s y) :=
      (intervalIntegral.integral_add (hW_int (x + τ) ⟨by linarith, le_rfl⟩)
        (hW_int (x - τ) ⟨le_rfl, by linarith⟩)).symm
    rw [hswap, hW_sum, ← mul_add, ← intervalIntegral.integral_add
      ((hW_int (x + τ) ⟨by linarith, le_rfl⟩).add (hW_int (x - τ) ⟨le_rfl, by linarith⟩)) hswap_int,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht₁] at hs
    have ha : x - (t₁ + τ) + s ∈ Icc (x - (t₁ + τ) + s) (x + (t₁ + τ) - s) :=
      ⟨le_rfl, by linarith [hs.2]⟩
    have hb : x - τ + t₁ - s ∈ Icc (x - (t₁ + τ) + s) (x + (t₁ + τ) - s) :=
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hc : x + τ - t₁ + s ∈ Icc (x - (t₁ + τ) + s) (x + (t₁ + τ) - s) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd : x + (t₁ + τ) - s ∈ Icc (x - (t₁ + τ) + s) (x + (t₁ + τ) - s) :=
      ⟨by linarith [hs.2], le_rfl⟩
    have hf1 : IntervalIntegrable (fun z ↦ w s (z + t₁ - s)) volume (x - τ) (x + τ) :=
      (hw.comp (continuous_const.prodMk ((continuous_id.add continuous_const).sub
        continuous_const) : Continuous fun z ↦ (s, z + t₁ - s)).continuousOn
        fun z hz ↦ hC_mem s hs _ ⟨by linarith [hz.1, hs.2],
          by linarith [hz.2, hs.1]⟩).intervalIntegrable_of_Icc (by linarith)
    have hf2 : IntervalIntegrable (fun z ↦ w s (z - t₁ + s)) volume (x - τ) (x + τ) :=
      (hw.comp (continuous_const.prodMk ((continuous_id.sub continuous_const).add
        continuous_const) : Continuous fun z ↦ (s, z - t₁ + s)).continuousOn
        fun z hz ↦ hC_mem s hs _ ⟨by linarith [hz.1, hs.1],
          by linarith [hz.2, hs.2]⟩).intervalIntegrable_of_Icc (by linarith)
    have hF_ev : ∫ z in (x - τ)..(x + τ), F z s =
        (∫ y in (x - τ + t₁ - s)..(x + τ + t₁ - s), w s y) +
          (∫ y in (x - τ - t₁ + s)..(x + τ - t₁ + s), w s y) := by
      rw [show (fun z ↦ F z s) = fun z ↦ w s (z + t₁ - s) + w s (z - t₁ + s) from rfl,
        intervalIntegral.integral_add hf1 hf2]
      simp only [show ∀ z, w s (z + t₁ - s) = w s (z + (t₁ - s)) by intro z; ring_nf,
        show ∀ z, w s (z - t₁ + s) = w s (z + (-t₁ + s)) by intro z; ring_nf,
        intervalIntegral.integral_comp_add_right (w s)]
      simp only [show x - τ + (t₁ - s) = x - τ + t₁ - s by ring,
        show x + τ + (t₁ - s) = x + τ + t₁ - s by ring,
        show x - τ + (-t₁ + s) = x - τ - t₁ + s by ring,
        show x + τ + (-t₁ + s) = x + τ - t₁ + s by ring]
    have hc1 := intervalIntegral.integral_add_adjacent_intervals
      (hw_int s hs _ _ ha hc) (hw_int s hs _ _ hc hd)
    have hc2 := intervalIntegral.integral_add_adjacent_intervals
      (hw_int s hs _ _ ha hb) (hw_int s hs _ _ hb hd)
    rw [hF_ev]; simp only [show x + τ + t₁ - s = x + (t₁ + τ) - s by ring,
      show x - τ - t₁ + s = x - (t₁ + τ) + s by ring] at hc1 hc2 ⊢
    linarith [hc1, hc2]
  have hlin_c : ContinuousOn (fun z ↦ (1 / 2 : ℝ) * (f' (z + t₁) - f' (z - t₁) + g (z + t₁) +
      g (z - t₁))) (Icc (x - τ) (x + τ)) := by
    have hadd_c : Continuous (fun z ↦ z + t₁) := continuous_id.add continuous_const
    have hsub_c : Continuous (fun z ↦ z - t₁) := continuous_id.sub continuous_const
    exact continuousOn_const.mul ((((hf'.comp hadd_c.continuousOn fun z hz ↦
      ⟨by linarith [hz.1], by linarith [hz.2]⟩).sub
      (hf'.comp hsub_c.continuousOn fun z hz ↦ ⟨by linarith [hz.1],
        by linarith [hz.2]⟩)).add
      (hg.comp hadd_c.continuousOn fun z hz ↦ ⟨by linarith [hz.1],
        by linarith [hz.2]⟩)).add
      (hg.comp hsub_c.continuousOn fun z hz ↦ ⟨by linarith [hz.1],
        by linarith [hz.2]⟩))
  have hWt_c : ContinuousOn Wt₀ (Icc (x - τ) (x + τ)) :=
    intervalIntegral.continuousOn_integral_of_continuousOn
      (hF_c.comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩ :
        ContinuousOn (uncurry fun s z ↦ F z s) (Icc 0 t₁ ×ˢ Icc (x - τ) (x + τ)))
      continuousOn_const continuousOn_const (fun _ _ ↦ ⟨le_rfl, ht₁⟩) (fun _ _ ↦ ⟨ht₁, le_rfl⟩)
  have hint_vt : ∫ z in (x - τ)..(x + τ), vt₀ z =
      (∫ z in (x - τ)..(x + τ), (1 / 2) * (f' (z + t₁) - f' (z - t₁) + g (z + t₁) +
        g (z - t₁))) + (α / 2) * ∫ z in (x - τ)..(x + τ), Wt₀ z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hlin_c.intervalIntegrable_of_Icc (by linarith))
      ((hWt_c.const_mul (α / 2)).intervalIntegrable_of_Icc (by linarith))]
    exact intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le (by linarith)] at hz; exact hvt₀ z hz
  rw [dAlembert_def]
  calc (2 : ℝ)⁻¹ • (u₁ (x + τ) + u₁ (x - τ)) + (2 : ℝ)⁻¹ • ∫ y in (x - τ)..(x + τ), vt₀ y
      = ((2 : ℝ)⁻¹ * (dAlembert f g t₁ (x + τ) + dAlembert f g t₁ (x - τ)) +
          (2 : ℝ)⁻¹ * ∫ z in (x - τ)..(x + τ),
            (1 / 2 : ℝ) * (f' (z + t₁) - f' (z - t₁) + g (z + t₁) + g (z - t₁))) +
        (α / 2) * ((1 / 2) * (W₀ (x + τ) + W₀ (x - τ)) +
          (1 / 2) * ∫ z in (x - τ)..(x + τ), Wt₀ z) := by
        rw [hu₁ (x + τ) ⟨by linarith, le_rfl⟩, hu₁ (x - τ) ⟨le_rfl, by linarith⟩, hint_vt]
        simp only [smul_eq_mul]; dsimp only [W₀, Wt₀, w]; ring
    _ = dAlembert f g (t₁ + τ) x +
          (α / 2) * ∫ s in (0 : ℝ)..t₁, ∫ y in (x - (t₁ + τ) + s)..(x + (t₁ + τ) - s),
            (v₀ s y) ^ 2 := by
        rw [dAlembert_def] at hlin; simp only [smul_eq_mul] at hlin
        dsimp only [W₀, Wt₀, w] at hnl
        rw [hlin, hnl]

private lemma cutoff_ball_continuous {x₀ r : ℝ} (hr : 0 < r) (χ : ℝ → ℝ)
    (hχ_c : Continuous χ) (hχ_zero : ∀ y, 3 * r / 4 < |y - x₀| → χ =ᶠ[𝓝 y] 0)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (x₀ - r) (x₀ + r))) :
    Continuous fun y ↦ if |y - x₀| < r then χ y * φ y else 0 :=
  continuous_iff_continuousAt.2 fun y ↦ by
    by_cases hy : |y - x₀| < r
    · have heq : (fun z ↦ if |z - x₀| < r then χ z * φ z else 0) =ᶠ[𝓝 y] fun z ↦ χ z * φ z := by
        filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs
          continuous_const).mem_nhds hy] with z hz
        dsimp only [Pi.sub_apply, id_eq] at hz
        simp [hz]
      have hy_oo : y ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith [(abs_lt.1 hy).1],
        by linarith [(abs_lt.1 hy).2]⟩
      exact (hχ_c.continuousAt.mul (hφ.continuousAt (Icc_mem_nhds hy_oo.1 hy_oo.2))).congr
        heq.symm
    · have h0 := hχ_zero y (by linarith [not_lt.1 hy])
      have heq : (fun z ↦ if |z - x₀| < r then χ z * φ z else 0) =ᶠ[𝓝 y] 0 := by
        filter_upwards [h0] with z hz; by_cases hzr : |z - x₀| < r <;> simp [hzr, hz]
      exact continuousAt_const.congr heq.symm

/-- **Cutoff local slice extension (`extends_isNormalizedMildWaveSolOn_cone_slice`)**:
given `0 ≤ t₁`, `0 < r`, locally $C^1 \times C^0$ initial data `(f, f', g)`, a normalized mild
solution `(u₀, v₀)` continuous up to `t₁` on
`Wave1D.closedBackwardLightCone 1 (t₁ + r) x₀ ∩ {p | p.1 ≤ t₁}`, and a time velocity `vt₀`
matching the Duhamel time derivative on `[x₀ - r, x₀ + r]`, `(u₀, v₀)` extends strictly upward
to a slice `(Ico 0 (t₁ + δ) ×ˢ univ) ∩ Wave1D.backwardLightCone 1 (t₁ + r / 2) x₀`
(`0 < δ < r / 2`) satisfying `IsNormalizedMildWaveSolOn`. -/
theorem extends_isNormalizedMildWaveSolOn_cone_slice {α t₁ r x₀ : ℝ}
    (ht₁ : 0 ≤ t₁) (hr : 0 < r) {f f' g : ℝ → ℝ}
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (hg : Continuous g)
    {u₀ v₀ : ℝ → ℝ → ℝ}
    (h₀ : IsNormalizedMildWaveSolOn α
      (Wave1D.closedBackwardLightCone 1 (t₁ + r) x₀ ∩ {p | p.1 ≤ t₁}) f g u₀ v₀)
    (hv₀_cont : ContinuousOn (uncurry v₀)
      (Wave1D.closedBackwardLightCone 1 (t₁ + r) x₀ ∩ {p | p.1 ≤ t₁}))
    {vt₀ : ℝ → ℝ}
    (hvt₀ : ∀ y ∈ Icc (x₀ - r) (x₀ + r),
      vt₀ y = (1 / 2) * (f' (y + t₁) - f' (y - t₁) + g (y + t₁) + g (y - t₁)) +
        (α / 2) * ∫ s in (0 : ℝ)..t₁,
          ((v₀ s (y + t₁ - s)) ^ 2 + (v₀ s (y - t₁ + s)) ^ 2)) :
    ∃ δ ∈ Ioo 0 (r / 2), ∃ u v : ℝ → ℝ → ℝ,
      IsNormalizedMildWaveSolOn α
        ((Ico 0 (t₁ + δ) ×ˢ univ) ∩ Wave1D.backwardLightCone 1 (t₁ + r / 2) x₀) f g u v ∧
      ∀ p ∈ Wave1D.closedBackwardLightCone 1 (t₁ + r / 2) x₀ ∩ {p | p.1 ≤ t₁},
        u p.1 p.2 = u₀ p.1 p.2 ∧ v p.1 p.2 = v₀ p.1 p.2 := by
  let K₁ : Set (ℝ × ℝ) := Wave1D.closedBackwardLightCone 1 (t₁ + r) x₀ ∩ {p | p.1 ≤ t₁}
  have hK₁_slice : ∀ y ∈ Icc (x₀ - r) (x₀ + r), (t₁, y) ∈ K₁ := fun y hy ↦
    ⟨⟨ht₁, by linarith, (by
      rw [one_mul, show t₁ + r - t₁ = r by ring]
      exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩, (le_rfl : (t₁, y).1 ≤ t₁)⟩
  have hv₀_slice : ContinuousOn (v₀ t₁) (Icc (x₀ - r) (x₀ + r)) :=
    hv₀_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ hK₁_slice z hz
  have hu₀_deriv : ∀ y ∈ Ioo (x₀ - r) (x₀ + r), HasDerivAt (u₀ t₁) (v₀ t₁ y) y := fun y hy ↦ by
    have hftc : ∀ z ∈ Ioo (x₀ - r) (x₀ + r),
        u₀ t₁ z = u₀ t₁ (x₀ - r) + ∫ w in (x₀ - r)..z, v₀ t₁ w := fun z hz ↦ by
      have hsub : {t₁} ×ˢ Icc (x₀ - r) z ⊆ K₁ := fun ⟨t', w⟩ ⟨ht', hw⟩ ↦ by
        rw [mem_singleton_iff] at ht'; subst ht'; exact hK₁_slice w ⟨hw.1, hw.2.trans hz.2.le⟩
      linarith [h₀.2.2.2.2 t₁ (x₀ - r) z (by linarith [hz.1]) hsub]
    have hP := (intervalIntegral.integral_hasStrictDerivAt_right
      ((hv₀_slice.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc
        (by linarith [hy.1]))
      ((hv₀_slice.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hv₀_slice.continuousAt (Icc_mem_nhds hy.1 hy.2))).hasDerivAt
    exact (hP.const_add (u₀ t₁ (x₀ - r))).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) hftc)
  have hu₀_slice : ContinuousOn (u₀ t₁) (Icc (x₀ - r) (x₀ + r)) := by
    have hftc : ∀ z ∈ Icc (x₀ - r) (x₀ + r),
        u₀ t₁ z = u₀ t₁ (x₀ - r) + ∫ w in (x₀ - r)..z, v₀ t₁ w := fun z hz ↦ by
      have hsub : {t₁} ×ˢ Icc (x₀ - r) z ⊆ K₁ := fun ⟨t', w⟩ ⟨ht', hw⟩ ↦ by
        rw [mem_singleton_iff] at ht'; subst ht'; exact hK₁_slice w ⟨hw.1, hw.2.trans hz.2⟩
      linarith [h₀.2.2.2.2 t₁ (x₀ - r) z hz.1 hsub]
    have hc_int : ContinuousOn (fun z ↦ ∫ w in (x₀ - r)..z, v₀ t₁ w) (Icc (x₀ - r) (x₀ + r)) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn
        (F := fun w _ ↦ v₀ t₁ w) (A := x₀ - r) (B := x₀ + r)
        (hv₀_slice.comp continuousOn_fst fun _ hq ↦ hq.1) (left_mem_Icc.2 (by linarith))
        (continuous_id : Continuous fun z : ℝ ↦ z).continuousOn (fun _ hq ↦ hq)
    have hu₀_sum : ContinuousOn (fun z ↦ u₀ t₁ (x₀ - r) + ∫ w in (x₀ - r)..z, v₀ t₁ w)
        (Icc (x₀ - r) (x₀ + r)) := continuousOn_const.add hc_int
    exact hu₀_sum.congr fun z hz ↦ hftc z hz
  have hvt₀_cont : ContinuousOn vt₀ (Icc (x₀ - r) (x₀ + r)) := by
    have hadd_c : Continuous (fun y ↦ y + t₁) := continuous_id.add continuous_const
    have hsub_c : Continuous (fun y ↦ y - t₁) := continuous_id.sub continuous_const
    have hlin : ContinuousOn (fun y ↦ (1 / 2 : ℝ) * (f' (y + t₁) - f' (y - t₁) + g (y + t₁) +
        g (y - t₁))) (Icc (x₀ - r) (x₀ + r)) :=
      (continuous_const.mul ((((hf'.comp hadd_c).sub (hf'.comp hsub_c)).add
        (hg.comp hadd_c)).add (hg.comp hsub_c))).continuousOn
    have hker_mem : ∀ y ∈ Icc (x₀ - r) (x₀ + r), ∀ s ∈ Icc 0 t₁,
        (s, y + t₁ - s) ∈ K₁ ∧ (s, y - t₁ + s) ∈ K₁ := fun y hy s hs ↦
      ⟨⟨⟨hs.1, by linarith [hs.2], (by
        rw [one_mul]; exact abs_le.2 ⟨by linarith [hy.1, hs.2], by linarith [hy.2, hs.2]⟩)⟩, hs.2⟩,
       ⟨⟨hs.1, by linarith [hs.2], (by
        rw [one_mul]; exact abs_le.2 ⟨by linarith [hy.1, hs.2], by linarith [hy.2, hs.2]⟩)⟩, hs.2⟩⟩
    have hker : ContinuousOn (fun q : ℝ × ℝ ↦ (v₀ q.2 (q.1 + t₁ - q.2)) ^ 2 +
        (v₀ q.2 (q.1 - t₁ + q.2)) ^ 2) (Icc (x₀ - r) (x₀ + r) ×ˢ Icc 0 t₁) := by
      have hmap1 : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1 + t₁ - q.2)) :=
        continuous_snd.prodMk ((continuous_fst.add continuous_const).sub continuous_snd)
      have hmap2 : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1 - t₁ + q.2)) :=
        continuous_snd.prodMk ((continuous_fst.sub continuous_const).add continuous_snd)
      have hker1_base : ContinuousOn (fun q : ℝ × ℝ ↦ v₀ q.2 (q.1 + t₁ - q.2))
          (Icc (x₀ - r) (x₀ + r) ×ˢ Icc 0 t₁) :=
        hv₀_cont.comp hmap1.continuousOn fun q hq ↦ (hker_mem q.1 hq.1 q.2 hq.2).1
      have hker2_base : ContinuousOn (fun q : ℝ × ℝ ↦ v₀ q.2 (q.1 - t₁ + q.2))
          (Icc (x₀ - r) (x₀ + r) ×ˢ Icc 0 t₁) :=
        hv₀_cont.comp hmap2.continuousOn fun q hq ↦ (hker_mem q.1 hq.1 q.2 hq.2).2
      exact (hker1_base.pow 2).add (hker2_base.pow 2)
    have hnl_int : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..t₁,
        ((v₀ s (y + t₁ - s)) ^ 2 + (v₀ s (y - t₁ + s)) ^ 2)) (Icc (x₀ - r) (x₀ + r)) :=
      intervalIntegral.continuousOn_integral_of_continuousOn
        (hker.comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩ :
          ContinuousOn (uncurry fun s y ↦ (v₀ s (y + t₁ - s)) ^ 2 + (v₀ s (y - t₁ + s)) ^ 2)
            (Icc 0 t₁ ×ˢ Icc (x₀ - r) (x₀ + r)))
        continuousOn_const continuousOn_const (fun _ _ ↦ ⟨le_rfl, ht₁⟩) (fun _ _ ↦ ⟨ht₁, le_rfl⟩)
    have hnl_c : ContinuousOn (fun y ↦ (α / 2) * ∫ s in (0 : ℝ)..t₁,
        ((v₀ s (y + t₁ - s)) ^ 2 + (v₀ s (y - t₁ + s)) ^ 2)) (Icc (x₀ - r) (x₀ + r)) :=
      (continuousOn_const : ContinuousOn (fun _ ↦ α / 2) _).mul hnl_int
    have hsum : ContinuousOn (fun y ↦
        (1 / 2 : ℝ) * (f' (y + t₁) - f' (y - t₁) + g (y + t₁) + g (y - t₁)) +
          (α / 2) * ∫ s in (0 : ℝ)..t₁,
            ((v₀ s (y + t₁ - s)) ^ 2 + (v₀ s (y - t₁ + s)) ^ 2)) (Icc (x₀ - r) (x₀ + r)) :=
      hlin.add hnl_c
    exact hsum.congr fun y hy ↦ hvt₀ y hy
  let χ := smoothCutoffBump x₀ (r / 2) (3 * r / 4) (by positivity) (by linarith)
  have hχ_c : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hχ0 : ∀ y, 3 * r / 4 < |y - x₀| → (χ : ℝ → ℝ) =ᶠ[𝓝 y] 0 := fun y hy ↦
    smoothCutoff_eventuallyEq_zero (x₀ := x₀) (r := r / 2) (R := 3 * r / 4) (by positivity)
      (by linarith) hy
  have hχ0' : ∀ y, 3 * r / 4 < |y - x₀| → (deriv (χ : ℝ → ℝ)) =ᶠ[𝓝 y] 0 := fun y hy ↦ by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).mem_nhds
      hy] with z hz
    exact (hχ0 z hz).deriv_eq.trans (hasDerivAt_const z (0 : ℝ)).deriv
  let fc : ℝ → ℝ := fun y ↦ if |y - x₀| < r then χ y * u₀ t₁ y else 0
  let fc' : ℝ → ℝ := fun y ↦ if |y - x₀| < r then
    deriv (χ : ℝ → ℝ) y * u₀ t₁ y + χ y * v₀ t₁ y else 0
  let gc : ℝ → ℝ := fun y ↦ if |y - x₀| < r then χ y * vt₀ y else 0
  have hfc_d : ∀ y, HasDerivAt fc (fc' y) y := fun y ↦ by
    by_cases hy : |y - x₀| < r
    · have heq : fc =ᶠ[𝓝 y] fun z ↦ χ z * u₀ t₁ z := by
        filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs
          continuous_const).mem_nhds hy] with z hz
        dsimp only [Pi.sub_apply, id_eq] at hz
        simp [fc, hz]
      have hd := ((hχ_c.differentiable (by simp) y).hasDerivAt).mul
        (hu₀_deriv y ⟨by linarith [(abs_lt.1 hy).1], by linarith [(abs_lt.1 hy).2]⟩)
      exact (hd.congr_of_eventuallyEq heq).congr_deriv (by simp [fc', hy])
    · have hfe : fc =ᶠ[𝓝 y] 0 := by
        filter_upwards [hχ0 y (by linarith [not_lt.1 hy])] with z hz; simp [fc, χ, hz]
      rw [show fc' y = 0 from by simp [fc', hy]]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hfe
  have hfc' : Continuous fc' :=
    (cutoff_ball_continuous hr (deriv (χ : ℝ → ℝ)) (contDiff_infty.mp hχ_c 1).continuous_deriv_one
      hχ0' hu₀_slice).add (cutoff_ball_continuous hr χ χ.continuous hχ0 hv₀_slice) |>.congr
      fun y ↦ by by_cases hy : |y - x₀| < r <;> simp [fc', hy]
  have hgc : Continuous gc := cutoff_ball_continuous hr χ χ.continuous hχ0 hvt₀_cont
  have hfc_loc : ∀ y ∈ Icc (x₀ - r / 2) (x₀ + r / 2),
      fc y = u₀ t₁ y ∧ fc' y = v₀ t₁ y ∧ gc y = vt₀ y := fun y hy ↦ by
    have hy_r : |y - x₀| < r := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 : (χ : ℝ → ℝ) =ᶠ[𝓝 y] 1 :=
      smoothCutoff_eventuallyEq_one (x₀ := x₀) (r := r / 2) (R := 3 * r / 4) (by positivity)
        (by linarith) hy
    have hd0 : deriv (χ : ℝ → ℝ) y = 0 := h1.deriv_eq.trans (hasDerivAt_const y (1 : ℝ)).deriv
    exact ⟨by simp [fc, hy_r, χ, h1.eq_of_nhds], by simp [fc', hy_r, χ, h1.eq_of_nhds, hd0],
      by simp [gc, hy_r, χ, h1.eq_of_nhds]⟩
  obtain ⟨A, _, hA⟩ :=
    continuous_bound_of_compact_zero_outside (x₀ := x₀) (R' := r) hfc' fun y hy ↦ by
      simp [fc', not_lt.2 hy]
  obtain ⟨B, _, hB⟩ :=
    continuous_bound_of_compact_zero_outside (x₀ := x₀) (R' := r) hgc fun y hy ↦ by
      simp [gc, not_lt.2 hy]
  obtain ⟨t_slab, ht_slab, u₁, v₁, hm₁, _⟩ :=
    exists_isNormalizedMildWaveSolOn_slab α hfc_d hfc' hgc hA hB
  have hv₁_zero : ∀ y, v₁ 0 y = fc' y := fun y ↦ by
    have hv₁c : Continuous (v₁ 0) := continuous_iff_continuousAt.2 fun z ↦ by
      have hcon : ContinuousOn (v₁ 0) (Icc (z - t_slab / 2) (z + t_slab / 2)) :=
        (hm₁.2.2.1 (t_slab / 2, z) ⟨⟨by positivity, by linarith⟩, trivial⟩).comp
          (continuousOn_const.prodMk continuousOn_id) fun w hw ↦
            ⟨le_rfl, by positivity, by
              dsimp only [id_eq]; rw [one_mul, sub_zero]
              exact abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
      exact hcon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have hu₁_0 : ∀ z, u₁ 0 z = fc z := fun z ↦ by
      simpa [dAlembert_time_zero] using hm₁.2.2.2.1 (0, z) ⟨⟨le_rfl, ht_slab⟩, trivial⟩
    have hint_eq : ∀ z, ∫ w in (0 : ℝ)..z, v₁ 0 w = ∫ w in (0 : ℝ)..z, fc' w := fun z ↦ by
      rcases le_total 0 z with hz | hz
      · have hftc1 := hm₁.2.2.2.2 0 0 z hz fun ⟨t', w⟩ ⟨ht', _⟩ ↦ by
          rw [mem_singleton_iff] at ht'; subst ht'; exact ⟨⟨le_rfl, ht_slab⟩, trivial⟩
        have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ hfc_d w)
          (hfc'.intervalIntegrable 0 z)
        rw [hu₁_0, hu₁_0] at hftc1; linarith
      · have hftc1 := hm₁.2.2.2.2 0 z 0 hz fun ⟨t', w⟩ ⟨ht', _⟩ ↦ by
          rw [mem_singleton_iff] at ht'; subst ht'; exact ⟨⟨le_rfl, ht_slab⟩, trivial⟩
        have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ hfc_d w)
          (hfc'.intervalIntegrable z 0)
        rw [hu₁_0, hu₁_0] at hftc1
        rw [intervalIntegral.integral_symm z 0, intervalIntegral.integral_symm z 0]; linarith
    exact (hv₁c.integral_hasStrictDerivAt 0 y).hasDerivAt.unique
      (((hfc'.integral_hasStrictDerivAt 0 y).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall hint_eq))
  set δ : ℝ := min t_slab (r / 4)
  let u : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ t₁ then u₀ t x else u₁ (t - t₁) x
  let v : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ t₁ then v₀ t x else v₁ (t - t₁) x
  let S_slice : Set (ℝ × ℝ) :=
    (Ico 0 (t₁ + δ) ×ˢ univ) ∩ Wave1D.backwardLightCone 1 (t₁ + r / 2) x₀
  have hS_cone : ∀ p ∈ S_slice, Wave1D.closedBackwardLightCone 1 p.1 p.2 ⊆ S_slice :=
    fun p hp q hq ↦ ⟨⟨⟨hq.1, hq.2.1.trans_lt hp.1.1.2⟩, trivial⟩,
      Wave1D.backwardLightCone_downward_closed hp.2 hq.1 hq.2.2⟩
  have hS_lo_sub : ∀ p ∈ S_slice,
      Wave1D.closedBackwardLightCone 1 p.1 p.2 ∩ {q | q.1 ≤ t₁} ⊆ K₁ := fun p hp q hq ↦ by
    have hq_cone := Wave1D.backwardLightCone_downward_closed hp.2 hq.1.1 hq.1.2.2
    have hqt : q.1 ≤ t₁ := hq.2
    exact ⟨⟨hq_cone.1, by linarith [hqt, hr], by
      have h1 := hq_cone.2; rw [one_mul] at h1 ⊢; linarith⟩, hq.2⟩
  have hv_cont : ∀ p ∈ S_slice,
      ContinuousOn (uncurry v) (Wave1D.closedBackwardLightCone 1 p.1 p.2) := by
    intro p hp
    rcases le_or_gt p.1 t₁ with hp_le | hp_gt
    · exact (hv₀_cont.mono (fun q hq ↦ hS_lo_sub p hp ⟨hq, hq.2.1.trans hp_le⟩)).congr
        fun q hq ↦ by dsimp only [uncurry]; simp [v, hq.2.1.trans hp_le]
    · let C := Wave1D.closedBackwardLightCone 1 p.1 p.2
      let C_lo := C ∩ {q | q.1 ≤ t₁}; let C_hi := C ∩ {q | t₁ ≤ q.1}
      have hlo_c : ContinuousOn (uncurry v) C_lo :=
        (hv₀_cont.mono (hS_lo_sub p hp)).congr fun q hq ↦ by
          have hqt : q.1 ≤ t₁ := hq.2; dsimp only [uncurry]; simp [v, hqt]
      have hhi_c : ContinuousOn (uncurry v) C_hi := by
        have hhi0 : ContinuousOn (fun q : ℝ × ℝ ↦ v₁ (q.1 - t₁) q.2) C_hi :=
          (hm₁.2.2.1 (p.1 - t₁, p.2) ⟨⟨sub_nonneg.2 hp_gt.le,
              by linarith [hp.1.1.2, min_le_left t_slab (r / 4)]⟩, trivial⟩).comp
            ((continuousOn_fst.sub continuousOn_const).prodMk continuousOn_snd)
            (fun q hq ↦ ⟨sub_nonneg.2 (hq.2 : t₁ ≤ q.1), sub_le_sub_right hq.1.2.1 t₁, by
              dsimp only [Pi.sub_apply]; linarith [hq.1.2.2]⟩)
        refine hhi0.congr fun q hq ↦ ?_
        have hq2 : t₁ ≤ q.1 := hq.2
        rcases eq_or_lt_of_le hq2 with hqt | hqt
        · have hq_cone := Wave1D.backwardLightCone_downward_closed hp.2 hq.1.1 hq.1.2.2
          have h2 : |q.2 - x₀| < r / 2 := by
            have h1 := hq_cone.2; rw [one_mul] at h1; linarith
          dsimp only [uncurry]; rw [← hqt]
          simp only [v, le_rfl, ↓reduceIte, sub_self, hv₁_zero]
          exact (hfc_loc q.2 ⟨by linarith [(abs_lt.1 h2).1],
            by linarith [(abs_lt.1 h2).2]⟩).2.1.symm
        · dsimp only [uncurry]; simp [v, not_le.2 hqt]
      change ContinuousOn (uncurry v) C
      rw [show C = C_lo ∪ C_hi from by
        ext q; simp only [C_lo, C_hi, mem_union, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun hq ↦ (le_total q.1 t₁).imp (fun h1 ↦ ⟨hq, h1⟩) (fun h1 ↦ ⟨hq, h1⟩),
          fun hq ↦ hq.elim And.left And.left⟩, continuousOn_iff_continuous_domRestrict]
      have heq_l : ContinuousOn ((C_lo ∪ C_hi).domRestrict (uncurry v)) {q | q.1.1 ≤ t₁} :=
        continuousOn_iff_continuous_domRestrict.2
          ((continuousOn_iff_continuous_domRestrict.1 hlo_c).comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
              fun q ↦ ⟨q.1.2.elim And.left And.left, q.2⟩))
      have heq_r : ContinuousOn ((C_lo ∪ C_hi).domRestrict (uncurry v)) {q | t₁ ≤ q.1.1} :=
        continuousOn_iff_continuous_domRestrict.2
          ((continuousOn_iff_continuous_domRestrict.1 hhi_c).comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
              fun q ↦ ⟨q.1.2.elim And.left And.left, q.2⟩))
      exact continuousOn_univ.1 <| (heq_l.union_of_isClosed heq_r
        ((isClosed_le continuous_fst continuous_const).preimage continuous_subtype_val)
        ((isClosed_le continuous_const continuous_fst).preimage continuous_subtype_val)).mono
        fun q _ ↦ le_total q.1.1 t₁
  refine ⟨δ, ⟨lt_min ht_slab (by positivity), (min_le_right _ _).trans_lt (by linarith)⟩,
    u, v, ⟨fun p hp ↦ ⟨hp.1.1.1, trivial⟩, hS_cone, hv_cont, ?_, ?_⟩,
    fun ⟨t, y⟩ ⟨_, hy⟩ ↦ by have ht : t ≤ t₁ := hy; simp [u, v, ht]⟩
  · rintro ⟨t, x⟩ hp
    rcases le_or_gt t t₁ with ht_le | ht_gt
    · have h0 := h₀.2.2.2.1 (t, x) ⟨⟨hp.2.1, by linarith [hp.2.2, hr],
        by have h1 := hp.2.2; rw [one_mul] at h1 ⊢; linarith⟩, ht_le⟩
      simp only [u, ht_le, ↓reduceIte]; rw [h0]; congr 2
      exact intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_congr fun y _ ↦
        by rw [uIcc_of_le hp.1.1.1] at hs; simp [v, hs.2.trans ht_le]
    · set τ : ℝ := t - t₁
      have hτ_pos : 0 < τ := sub_pos.2 ht_gt
      have ht_eq : t = t₁ + τ := by dsimp [τ]; ring
      have hu₁_duh := hm₁.2.2.2.1 (τ, x)
        ⟨⟨hτ_pos.le, by linarith [hp.1.1.2, min_le_left t_slab (r / 4)]⟩, trivial⟩
      dsimp only at hu₁_duh
      have hcone_r2 : τ + |x - x₀| < r / 2 := by linarith [hp.2.2, ht_eq]
      have hsub_r2 : ∀ z ∈ Icc (x - τ) (x + τ), z ∈ Icc (x₀ - r / 2) (x₀ + r / 2) := fun z hz ↦ by
        have := abs_sub_le z x x₀
        have hzx : |z - x| ≤ τ := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hlt : |z - x₀| < r / 2 := by linarith
        exact ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
      have hsub_K₁ : Wave1D.closedBackwardLightCone 1 (t₁ + τ) x ∩ {p | p.1 ≤ t₁} ⊆ K₁ :=
        fun ⟨s, y⟩ ⟨hs, hst⟩ ↦ ⟨⟨hs.1, by have hs1 : s ≤ t₁ := hst; linarith [hs1, hr], by
          have := abs_sub_le y x x₀; have h1 := hs.2.2; dsimp only at h1 ⊢
          rw [one_mul] at h1 ⊢; linarith⟩, hst⟩
      have hdA_fc : dAlembert fc gc τ x = dAlembert (u₀ t₁) vt₀ τ x := by
        rw [dAlembert_def, dAlembert_def, (hfc_loc _ (hsub_r2 _ ⟨by linarith, le_rfl⟩)).1,
          (hfc_loc _ (hsub_r2 _ ⟨le_rfl, by linarith⟩)).1]
        congr 2; exact intervalIntegral.integral_congr fun z hz ↦ by
          rw [uIcc_of_le (by linarith)] at hz; exact (hfc_loc z (hsub_r2 z hz)).2.2
      have hts := dAlembert_add_duhamel_timeShift (α := α) (f := f) (f' := f') (g := g)
        (u₁ := u₀ t₁) (vt₀ := vt₀) (v₀ := v₀) ht₁ hτ_pos.le (fun z _ ↦ hf_deriv z)
        hf'.continuousOn hg.continuousOn (hv₀_cont.mono hsub_K₁)
        (fun z hz ↦ h₀.2.2.2.1 (t₁, z) (hK₁_slice z (Icc_subset_Icc (by linarith) (by linarith)
          (hsub_r2 z hz))))
        (fun z hz ↦ hvt₀ z (Icc_subset_Icc (by linarith) (by linarith) (hsub_r2 z hz)))
      have hnl_hi : (∫ σ in (0 : ℝ)..τ, ∫ y in (x - τ + σ)..(x + τ - σ), (v₁ σ y) ^ 2) =
          ∫ s in t₁..t, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2 := by
        have hch := intervalIntegral.integral_comp_sub_right
          (fun σ ↦ ∫ y in (x - τ + σ)..(x + τ - σ), (v₁ σ y) ^ 2) t₁ (a := t₁) (b := t)
        rw [sub_self, show t - t₁ = τ from rfl] at hch
        rw [← hch, intervalIntegral.integral_of_le ht_gt.le,
          intervalIntegral.integral_of_le ht_gt.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hlo : x - τ + (s - t₁) = x - t + s := by rw [ht_eq]; ring
        have hhi : x + τ - (s - t₁) = x + t - s := by rw [ht_eq]; ring
        rw [hlo, hhi]
        exact intervalIntegral.integral_congr fun y _ ↦ by simp [v, not_le.2 hs.1]
      have hnl_lo : (∫ s in (0 : ℝ)..t₁, ∫ y in (x - t + s)..(x + t - s), (v₀ s y) ^ 2) =
          ∫ s in (0 : ℝ)..t₁, ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2 :=
        intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_congr fun y _ ↦ by
          rw [uIcc_of_le ht₁] at hs; simp [v, hs.2]
      have hker_c : ContinuousOn (fun s ↦ ∫ y in (x - t + s)..(x + t - s), (v s y) ^ 2)
          (Icc 0 t) := by
        have hFc : ContinuousOn (uncurry fun y s : ℝ ↦
              (v s (max (x - t + s) (min y (x + t - s)))) ^ 2)
            (Icc (x - t) (x + t) ×ˢ Icc 0 t) := by
          have hmap : Continuous (fun q : ℝ × ℝ ↦
              (q.2, max (x - t + q.2) (min q.1 (x + t - q.2)))) :=
            continuous_snd.prodMk ((continuous_const.add continuous_snd).max
              (continuous_fst.min (continuous_const.sub continuous_snd)))
          refine ((hv_cont (t, x) hp).pow 2).comp hmap.continuousOn fun q hq ↦ ?_
          refine ⟨hq.2.1, hq.2.2, ?_⟩
          dsimp only; rw [one_mul]
          have h_lo : x - t + q.2 ≤ max (x - t + q.2) (min q.1 (x + t - q.2)) := le_max_left _ _
          have h_hi : max (x - t + q.2) (min q.1 (x + t - q.2)) ≤ x + t - q.2 :=
            max_le (by linarith [hq.2.2]) (min_le_right _ _)
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have hc := intervalIntegral.continuousOn_integral_of_continuousOn
          (r := fun s ↦ x - t + s) (s := fun s ↦ x + t - s) hFc
          (continuous_const.add continuous_id).continuousOn
          (continuous_const.sub continuous_id).continuousOn
          (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        refine hc.congr fun s hs ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le (by linarith [hs.2])] at hy
        rw [min_eq_left hy.2, max_eq_right hy.1]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hker_c.mono (Icc_subset_Icc_right ht_gt.le)).intervalIntegrable_of_Icc ht₁)
        ((hker_c.mono (Icc_subset_Icc_left ht₁)).intervalIntegrable_of_Icc ht_gt.le)
      rw [show u t x = u₁ τ x from by simp [u, not_le.2 ht_gt, τ], hu₁_duh, hdA_fc, hts, ← ht_eq,
        hnl_lo, hnl_hi]
      dsimp only; rw [← hadd]; ring
  · intro t a b hab hsub
    rcases le_or_gt t t₁ with ht_le | ht_gt
    · have h0 := h₀.2.2.2.2 t a b hab fun q hq ↦
        hS_lo_sub q (hsub hq) ⟨⟨(hsub hq).1.1.1, le_rfl, by simp⟩,
          (mem_singleton_iff.1 hq.1.symm ▸ ht_le : q.1 ≤ t₁)⟩
      rw [show u t a = u₀ t a from by simp [u, ht_le],
        show u t b = u₀ t b from by simp [u, ht_le], h0]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp [v, ht_le]
    · have h1 := hm₁.2.2.2.2 (t - t₁) a b hab fun ⟨t', w⟩ ⟨ht', _⟩ ↦ by
        rw [mem_singleton_iff] at ht'; subst ht'
        have ht_mem : t < t₁ + δ := (@hsub (t, a) ⟨rfl, left_mem_Icc.2 hab⟩).1.1.2
        have hδ_le : δ ≤ t_slab := min_le_left t_slab (r / 4)
        exact ⟨⟨sub_nonneg.2 ht_gt.le, by linarith⟩, trivial⟩
      rw [show u t a = u₁ (t - t₁) a from by simp [u, not_le.2 ht_gt],
        show u t b = u₁ (t - t₁) b from by simp [u, not_le.2 ht_gt], h1]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp [v, not_le.2 ht_gt]

end ConeSliceExtension

end Papers.arxiv_2205_01055

end

end
