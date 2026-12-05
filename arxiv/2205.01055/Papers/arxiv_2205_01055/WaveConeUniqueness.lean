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

public import Papers.arxiv_2205_01055.MildWaveDefs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Backward Light-Cone Uniqueness and Finite Speed for Mild Wave Solutions

Proves uniqueness on backward light cones (`eq_of_isNormalizedMildWaveSolOn_cone`) and
vanishing outside the forward light cone of compactly supported data
(`eq_zero_of_isNormalizedMildWaveSolOn_outside_cone`) for normalized mild solutions
`IsNormalizedMildWaveSolOn` via Gronwall's inequality
(`main.tex`, Section 1 lines 308–317, Appendix B lines 745–751).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace intervalIntegral
open scoped Topology

/-! ### Backward-Cone Uniqueness and Finite Propagation Speed for Mild Solutions -/

section MildConeUniqueness

private lemma isCompact_closedBackwardLightCone (t₀ x₀ : ℝ) :
    IsCompact (Wave1D.closedBackwardLightCone 1 t₀ x₀) := by
  have heq : Wave1D.closedBackwardLightCone 1 t₀ x₀ =
      (Icc 0 t₀ ×ˢ Icc (x₀ - t₀) (x₀ + t₀)) ∩ {p | |p.2 - x₀| ≤ 1 * (t₀ - p.1)} := by
    ext ⟨t, x⟩; simp only [Wave1D.mem_closedBackwardLightCone_iff, mem_inter_iff, mem_prod,
      mem_Icc, mem_ofPred_eq]
    constructor
    · rintro ⟨ht0, htt0, hcone⟩
      have h1 := abs_le.1 (hcone.trans (by ring_nf; rfl))
      exact ⟨⟨⟨ht0, htt0⟩, ⟨by linarith [h1.1, ht0], by linarith [h1.2, ht0]⟩⟩, hcone⟩
    · rintro ⟨⟨⟨ht0, htt0⟩, _⟩, hcone⟩; exact ⟨ht0, htt0, hcone⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_snd.sub continuous_const).abs
      (continuous_const.mul (continuous_const.sub continuous_fst)))

/-- Backward-cone uniqueness for normalized mild solutions `IsNormalizedMildWaveSolOn`: any two
solutions sharing `(f, g)` agree in `u` everywhere on `closedBackwardLightCone 1 p.1 p.2`, and in
`v` on `closedBackwardLightCone 1 p.1 p.2` whenever `0 < p.1`. -/
theorem eq_of_isNormalizedMildWaveSolOn_cone {α : ℝ} {D : Set (ℝ × ℝ)}
    {f g : ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (h₁ : IsNormalizedMildWaveSolOn α D f g u₁ v₁) (h₂ : IsNormalizedMildWaveSolOn α D f g u₂ v₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    ∀ q ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2,
      u₁ q.1 q.2 = u₂ q.1 q.2 ∧ (0 < p.1 → v₁ q.1 q.2 = v₂ q.1 q.2) := by
  rcases h₁ with ⟨hD1, hD1_cone, h1_cont, h1_duh, h1_ftc⟩
  rcases h₂ with ⟨_, _, h2_cont, h2_duh, h2_ftc⟩
  have hp0 : 0 ≤ p.1 := (hD1 hp).1
  have hK : IsCompact (Wave1D.closedBackwardLightCone 1 p.1 p.2) :=
    isCompact_closedBackwardLightCone p.1 p.2
  have hc_sub : ContinuousOn (fun q : ℝ × ℝ ↦ v₁ q.1 q.2 - v₂ q.1 q.2)
      (Wave1D.closedBackwardLightCone 1 p.1 p.2) :=
    (h1_cont p hp).sub (h2_cont p hp)
  have hK_ne : (Wave1D.closedBackwardLightCone 1 p.1 p.2).Nonempty :=
    ⟨p, hp0, le_rfl, by simp⟩
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn
    ((h1_cont p hp).abs.fun_add (h2_cont p hp).abs)
  set R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hsum_bd : ∀ q ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2, |v₁ q.1 q.2 + v₂ q.1 q.2| ≤ R := by
    intro q hq
    have hq0 : |v₁ q.1 q.2| + |v₂ q.1 q.2| ≤ R₀ :=
      (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hR₀ q hq)
    exact ((abs_add_le (v₁ q.1 q.2) (v₂ q.1 q.2)).trans hq0).trans (le_max_left _ _)
  rcases eq_or_lt_of_le hp0 with hp_eq | hp_pos
  · intro q hq
    have hqt : q.1 = 0 ∧ q.2 = p.2 := by
      rcases hq with ⟨hq0, hqp, hqc⟩
      have hq1 : q.1 = 0 := le_antisymm (hqp.trans hp_eq.symm.le) hq0
      have hq2 : |q.2 - p.2| ≤ 0 := by linarith
      exact ⟨hq1, sub_eq_zero.1 (abs_nonpos_iff.1 hq2)⟩
    refine ⟨?_, fun h ↦ False.elim (by linarith)⟩
    have hd1 := h1_duh q (hD1_cone p hp hq)
    have hd2 := h2_duh q (hD1_cone p hp hq)
    rw [hd1, hd2, hqt.1, intervalIntegral.integral_same, mul_zero, add_zero]
    simp
  · let w : ℝ × ℝ → ℝ := fun q ↦ |v₁ q.1 q.2 - v₂ q.1 q.2|
    have hw_cont : ContinuousOn w (Wave1D.closedBackwardLightCone 1 p.1 p.2) := hc_sub.abs
    let M : ℝ → ℝ := fun s ↦ sSup ((fun z : ℝ ↦ w (s, p.2 + (p.1 - s) * z)) '' Icc (-1) 1)
    have hmem_cone : ∀ s ∈ Icc 0 p.1, ∀ z ∈ Icc (-1) 1,
        (s, p.2 + (p.1 - s) * z) ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2 := fun s hs z hz ↦ by
      refine ⟨hs.1, hs.2, ?_⟩
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2), one_mul]
      exact mul_le_of_le_one_right (sub_nonneg.2 hs.2) (abs_le.2 ⟨hz.1, hz.2⟩)
    have hM_nonneg : ∀ s ∈ Icc 0 p.1, 0 ≤ M s := fun s hs ↦ by
      have hcs := isCompact_Icc.image_of_continuousOn (hw_cont.comp
        (continuousOn_const.prodMk (continuousOn_const.add (continuousOn_const.mul
          continuousOn_id))) fun z hz ↦ hmem_cone s hs z hz)
      exact (abs_nonneg _).trans
        (le_csSup hcs.bddAbove ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)
    have hw_le_M : ∀ s ∈ Icc 0 p.1, ∀ y : ℝ, |y - p.2| ≤ p.1 - s →
        w (s, y) ≤ M s := fun s hs y hy ↦ by
      have hcs : IsCompact ((fun z : ℝ ↦ w (s, p.2 + (p.1 - s) * z)) '' Icc (-1) 1) :=
        isCompact_Icc.image_of_continuousOn (hw_cont.comp
          (continuousOn_const.prodMk (continuousOn_const.add (continuousOn_const.mul
            continuousOn_id))) fun z hz ↦ hmem_cone s hs z hz)
      rcases eq_or_lt_of_le hs.2 with rfl | hsp
      · have hy0 : y = p.2 := sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))
        subst hy0
        exact le_csSup hcs.bddAbove ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
      · set z : ℝ := (y - p.2) / (p.1 - s)
        have hz : z ∈ Icc (-1) 1 := abs_le.1 (by
          dsimp [z]; rw [abs_div, abs_of_pos (sub_pos.2 hsp)]
          exact div_le_one_of_le₀ hy (sub_nonneg.2 hs.2))
        exact le_csSup hcs.bddAbove ⟨z, hz, by dsimp [z]; rw [mul_div_cancel₀ _ (sub_pos.2 hsp).ne',
          add_sub_cancel]⟩
    have hM_cont : ContinuousOn M (Icc 0 p.1) := by
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      have hw_uc : UniformContinuousOn w (Wave1D.closedBackwardLightCone 1 p.1 p.2) :=
        hK.uniformContinuousOn_of_continuous hw_cont
      obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.1 hw_uc (ε / 2) (half_pos hε)
      refine ⟨min δ₀ (δ₀ / (1 + 1)), lt_min hδ₀ (by positivity), fun s' hs' hss' ↦ ?_⟩
      have hdist_pt : ∀ z ∈ Icc (-1 : ℝ) 1,
          dist (s', p.2 + (p.1 - s') * z) (s, p.2 + (p.1 - s) * z) < δ₀ := fun z hz ↦ by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        refine ⟨hss'.trans_le (min_le_left _ _), ?_⟩
        have h1 : (p.2 + (p.1 - s') * z) - (p.2 + (p.1 - s) * z) = -(s' - s) * z := by ring
        rw [h1, abs_mul, abs_neg]
        have hz1 : |z| ≤ 1 := abs_le.2 ⟨hz.1, hz.2⟩
        have hss1 : |s' - s| < δ₀ / 2 := hss'.trans_le ((min_le_right _ _).trans (by norm_num))
        calc |s' - s| * |z| ≤ |s' - s| * 1 := mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)
          _ = |s' - s| := mul_one _
          _ < δ₀ / 2 := hss1
          _ < δ₀ := half_lt_self hδ₀
      have hpt_le : ∀ z ∈ Icc (-1 : ℝ) 1,
          |w (s', p.2 + (p.1 - s') * z) - w (s, p.2 + (p.1 - s) * z)| < ε / 2 := fun z hz ↦
        Real.dist_eq _ _ ▸ huc _ (hmem_cone s' hs' z hz) _ (hmem_cone s hs z hz) (hdist_pt z hz)
      have hne_z : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
      have hbd1 : M s' ≤ M s + ε / 2 := by
        refine csSup_le (hne_z.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hm : w (s, p.2 + (p.1 - s) * z) ≤ M s := hw_le_M s hs _ (by
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2)]
          exact mul_le_of_le_one_right (sub_nonneg.2 hs.2) (abs_le.2 ⟨hz.1, hz.2⟩))
        linarith [(abs_lt.1 (hpt_le z hz)).2]
      have hbd2 : M s ≤ M s' + ε / 2 := by
        refine csSup_le (hne_z.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hm : w (s', p.2 + (p.1 - s') * z) ≤ M s' := hw_le_M s' hs' _ (by
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.2 hs'.2)]
          exact mul_le_of_le_one_right (sub_nonneg.2 hs'.2) (abs_le.2 ⟨hz.1, hz.2⟩))
        linarith [(abs_lt.1 (hpt_le z hz)).1]
      exact Real.dist_eq _ _ ▸ abs_lt.2 ⟨by linarith [hε], by linarith [hε]⟩
    have hM_gron : ∀ s ∈ Ico 0 p.1, M s ≤ 2 * |α| * R * ∫ r in (0 : ℝ)..s, M r := by
      intro s hs
      have hcs : IsCompact ((fun z : ℝ ↦ w (s, p.2 + (p.1 - s) * z)) '' Icc (-1) 1) :=
        isCompact_Icc.image_of_continuousOn (hw_cont.comp
          (continuousOn_const.prodMk (continuousOn_const.add (continuousOn_const.mul
            continuousOn_id))) fun z hz ↦ hmem_cone s (Ico_subset_Icc_self hs) z hz)
      obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀_max⟩ :=
        hcs.exists_isMaxOn ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ continuousOn_id
      have hM_eq : M s = w (s, p.2 + (p.1 - s) * z₀) :=
        le_antisymm (csSup_le ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ hz₀_max)
          (le_csSup hcs.bddAbove ⟨z₀, hz₀, rfl⟩)
      rw [hM_eq]
      set y₀ : ℝ := p.2 + (p.1 - s) * z₀
      have hy₀_cone : (s, y₀) ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2 :=
        hmem_cone s (Ico_subset_Icc_self hs) z₀ hz₀
      have h_int_est : ∀ a b : ℝ, a < b →
          {s} ×ˢ Icc a b ⊆ Wave1D.closedBackwardLightCone 1 p.1 p.2 →
          |∫ y in a..b, (v₁ s y - v₂ s y)| ≤
            (2 * |α| * R * ∫ r in (0 : ℝ)..s, M r) * (b - a) := by
        intro a b hab hsub
        have ha_mem := @hsub (s, a) ⟨rfl, left_mem_Icc.2 hab.le⟩
        have hb_mem := @hsub (s, b) ⟨rfl, right_mem_Icc.2 hab.le⟩
        have hv1_c : ContinuousOn (v₁ s) (Icc a b) :=
          (h1_cont p hp).comp (continuousOn_const.prodMk continuousOn_id)
            fun y hy ↦ @hsub (s, y) ⟨rfl, hy⟩
        have hv2_c : ContinuousOn (v₂ s) (Icc a b) :=
          (h2_cont p hp).comp (continuousOn_const.prodMk continuousOn_id)
            fun y hy ↦ @hsub (s, y) ⟨rfl, hy⟩
        rw [intervalIntegral.integral_sub (hv1_c.intervalIntegrable_of_Icc hab.le)
            (hv2_c.intervalIntegrable_of_Icc hab.le),
          ← h1_ftc s a b hab.le (hsub.trans (hD1_cone p hp)),
          ← h2_ftc s a b hab.le (hsub.trans (hD1_cone p hp))]
        have hda := h1_duh (s, a) (hD1_cone p hp ha_mem)
        have hdb := h1_duh (s, b) (hD1_cone p hp hb_mem)
        have h2a := h2_duh (s, a) (hD1_cone p hp ha_mem)
        have h2b := h2_duh (s, b) (hD1_cone p hp hb_mem)
        dsimp only at hda hdb h2a h2b
        have hdiff_eq : (u₁ s b - u₁ s a) - (u₂ s b - u₂ s a) =
            (α / 2) * ∫ r in (0 : ℝ)..s,
              ((∫ y in (b - s + r)..(b + s - r), (v₁ r y ^ 2 - v₂ r y ^ 2)) -
                ∫ y in (a - s + r)..(a + s - r), (v₁ r y ^ 2 - v₂ r y ^ 2)) := by
          have hi_ab : ∀ (vv : ℝ → ℝ → ℝ) (y₀ : ℝ), ContinuousOn (uncurry vv)
              (Wave1D.closedBackwardLightCone 1 p.1 p.2) →
              (s, y₀) ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2 →
              IntervalIntegrable (fun r ↦ ∫ y in (y₀ - s + r)..(y₀ + s - r), (vv r y) ^ 2)
                volume 0 s := fun vv y₀ hvc hy₀ ↦ by
            have hFc : ContinuousOn
                (uncurry fun y r : ℝ ↦
                  (vv r (max (y₀ - s + r) (min y (y₀ + s - r)))) ^ 2)
                (Icc (y₀ - s) (y₀ + s) ×ˢ Icc 0 s) := by
              have hcMap : Continuous (fun q : ℝ × ℝ ↦
                  (q.2, max (y₀ - s + q.2) (min q.1 (y₀ + s - q.2)))) :=
                continuous_snd.prodMk ((continuous_const.add continuous_snd).max
                  (continuous_fst.min (continuous_const.sub continuous_snd)))
              refine ((hvc.pow 2).comp hcMap.continuousOn fun q hq ↦ ?_)
              refine Wave1D.closedBackwardLightCone_downward_closed zero_lt_one hy₀ hq.2.1 ?_
              dsimp only
              rw [one_mul]
              have h_lo : y₀ - s + q.2 ≤ max (y₀ - s + q.2) (min q.1 (y₀ + s - q.2)) :=
                le_max_left _ _
              have h_hi : max (y₀ - s + q.2) (min q.1 (y₀ + s - q.2)) ≤ y₀ + s - q.2 :=
                max_le (by linarith [hq.2.2]) (min_le_right _ _)
              exact abs_le.2 ⟨by linarith, by linarith⟩
            have hint : IntervalIntegrable
                (fun r ↦ ∫ y in (y₀ - s + r)..(y₀ + s - r),
                  (vv r (max (y₀ - s + r) (min y (y₀ + s - r)))) ^ 2) volume 0 s :=
              (intervalIntegral.continuousOn_integral_of_continuousOn hFc
                (continuous_const.add continuous_id).continuousOn
                (continuous_const.sub continuous_id).continuousOn
                (fun r hr ↦ by
                  change y₀ - s + r ∈ Icc (y₀ - s) (y₀ + s)
                  exact ⟨by linarith [hr.1], by linarith [hr.2, hs.1]⟩)
                (fun r hr ↦ by
                  change y₀ + s - r ∈ Icc (y₀ - s) (y₀ + s)
                  exact ⟨by linarith [hr.2, hs.1],
                    by linarith [hr.1]⟩)).intervalIntegrable_of_Icc (μ := volume) hs.1
            refine (intervalIntegrable_congr fun r hr ↦ ?_).1 hint
            rw [uIoc_of_le hs.1] at hr
            refine intervalIntegral.integral_congr fun y hy ↦ ?_
            rw [uIcc_of_le (by linarith [hr.2])] at hy
            rw [min_eq_left hy.2, max_eq_right hy.1]
          have hsub_in' : ∀ (y₀ : ℝ) (hy₀ : (s, y₀) ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2),
              ∀ r ∈ Icc 0 s,
              (∫ y in (y₀ - s + r)..(y₀ + s - r), v₁ r y ^ 2) -
                (∫ y in (y₀ - s + r)..(y₀ + s - r), v₂ r y ^ 2) =
                ∫ y in (y₀ - s + r)..(y₀ + s - r), (v₁ r y ^ 2 - v₂ r y ^ 2) := fun y₀ hy₀ r hr ↦ by
            have hc1 : ContinuousOn (fun y ↦ v₁ r y ^ 2) (Icc (y₀ - s + r) (y₀ + s - r)) :=
              (h1_cont p hp).pow 2 |>.comp (continuousOn_const.prodMk continuousOn_id)
                fun y hy ↦ Wave1D.closedBackwardLightCone_downward_closed zero_lt_one hy₀ hr.1 <| by
                  dsimp only [id_eq]; rw [one_mul]; exact abs_le.2
                    ⟨by linarith [hy.1], by linarith [hy.2]⟩
            have hc2 : ContinuousOn (fun y ↦ v₂ r y ^ 2) (Icc (y₀ - s + r) (y₀ + s - r)) :=
              (h2_cont p hp).pow 2 |>.comp (continuousOn_const.prodMk continuousOn_id)
                fun y hy ↦ Wave1D.closedBackwardLightCone_downward_closed zero_lt_one hy₀ hr.1 <| by
                  dsimp only [id_eq]; rw [one_mul]; exact abs_le.2
                    ⟨by linarith [hy.1], by linarith [hy.2]⟩
            exact (intervalIntegral.integral_sub
              (hc1.intervalIntegrable_of_Icc (by linarith [hr.2]))
              (hc2.intervalIntegrable_of_Icc (by linarith [hr.2]))).symm
          have hsub_int : ∀ (y₀ : ℝ) (hy₀ : (s, y₀) ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2),
              IntervalIntegrable (fun r ↦
                ∫ y in (y₀ - s + r)..(y₀ + s - r), (v₁ r y ^ 2 - v₂ r y ^ 2)) volume 0 s :=
            fun y₀ hy₀ ↦
              (intervalIntegrable_congr fun r hr ↦ by
                rw [uIoc_of_le hs.1] at hr
                exact hsub_in' y₀ hy₀ r (Ioc_subset_Icc_self hr)).1
                ((hi_ab v₁ y₀ (h1_cont p hp) hy₀).sub (hi_ab v₂ y₀ (h2_cont p hp) hy₀))
          have hsub_top : ∀ (y₀ : ℝ) (hy₀ : (s, y₀) ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2),
              (∫ r in (0 : ℝ)..s, ∫ y in (y₀ - s + r)..(y₀ + s - r), v₁ r y ^ 2) -
              (∫ r in (0 : ℝ)..s, ∫ y in (y₀ - s + r)..(y₀ + s - r), v₂ r y ^ 2) =
              ∫ r in (0 : ℝ)..s, ∫ y in (y₀ - s + r)..(y₀ + s - r), (v₁ r y ^ 2 - v₂ r y ^ 2) :=
            fun y₀ hy₀ ↦ by
              rw [← intervalIntegral.integral_sub (hi_ab v₁ y₀ (h1_cont p hp) hy₀)
                (hi_ab v₂ y₀ (h2_cont p hp) hy₀)]
              refine intervalIntegral.integral_congr fun r hr ↦ ?_
              rw [uIcc_of_le hs.1] at hr
              exact hsub_in' y₀ hy₀ r hr
          rw [hdb, hda, h2b, h2a]
          have hrearr : ((dAlembert f g s b + (α / 2) * (∫ r in (0 : ℝ)..s,
                ∫ y in (b - s + r)..(b + s - r), v₁ r y ^ 2)) -
              (dAlembert f g s a + (α / 2) * (∫ r in (0 : ℝ)..s,
                ∫ y in (a - s + r)..(a + s - r), v₁ r y ^ 2))) -
              ((dAlembert f g s b + (α / 2) * (∫ r in (0 : ℝ)..s,
                ∫ y in (b - s + r)..(b + s - r), v₂ r y ^ 2)) -
              (dAlembert f g s a + (α / 2) * (∫ r in (0 : ℝ)..s,
                ∫ y in (a - s + r)..(a + s - r), v₂ r y ^ 2))) =
              (α / 2) * (((∫ r in (0 : ℝ)..s, ∫ y in (b - s + r)..(b + s - r), v₁ r y ^ 2) -
                  (∫ r in (0 : ℝ)..s, ∫ y in (b - s + r)..(b + s - r), v₂ r y ^ 2)) -
                ((∫ r in (0 : ℝ)..s, ∫ y in (a - s + r)..(a + s - r), v₁ r y ^ 2) -
                  (∫ r in (0 : ℝ)..s, ∫ y in (a - s + r)..(a + s - r), v₂ r y ^ 2))) := by ring
          rw [hrearr, hsub_top b hb_mem, hsub_top a ha_mem,
            ← intervalIntegral.integral_sub (hsub_int b hb_mem) (hsub_int a ha_mem)]
        rw [hdiff_eq, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), ← Real.norm_eq_abs]
        have h_outer : ‖∫ r in (0 : ℝ)..s,
            ((∫ y in (b - s + r)..(b + s - r), (v₁ r y ^ 2 - v₂ r y ^ 2)) -
              ∫ y in (a - s + r)..(a + s - r), (v₁ r y ^ 2 - v₂ r y ^ 2))‖ ≤
            ∫ r in (0 : ℝ)..s, 2 * R * M r * (b - a) := by
          have hC : ContinuousOn (fun r ↦ 2 * R * M r * (b - a)) (Icc 0 s) :=
            ((continuousOn_const.mul hM_cont).mul continuousOn_const).mono
              (Icc_subset_Icc le_rfl hs.2.le)
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1
            (Eventually.of_forall fun r hr ↦ ?_) (hC.intervalIntegrable_of_Icc hs.1)
          rw [Real.norm_eq_abs]
          have hr' : r ∈ Icc 0 p.1 := ⟨hr.1.le, hr.2.trans hs.2.le⟩
          let F : ℝ → ℝ := fun y ↦ v₁ r y ^ 2 - v₂ r y ^ 2
          have hFc : ContinuousOn F (Icc (a - s + r) (b + s - r)) :=
            ((h1_cont p hp).pow 2 |>.sub ((h2_cont p hp).pow 2)).comp
              (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ by
                have ha_cone : |a - p.2| ≤ p.1 - s := ha_mem.2.2.trans_eq (one_mul _)
                have hb_cone : |b - p.2| ≤ p.1 - s := hb_mem.2.2.trans_eq (one_mul _)
                refine ⟨hr.1.le, hr'.2, ?_⟩
                dsimp only [id_eq]; rw [one_mul]
                exact abs_le.2 ⟨by linarith [(abs_le.1 ha_cone).1, hy.1],
                  by linarith [(abs_le.1 hb_cone).2, hy.2]⟩
          have hsplit : (∫ y in (b - s + r)..(b + s - r), F y) -
              ∫ y in (a - s + r)..(a + s - r), F y =
              (∫ y in (a + s - r)..(b + s - r), F y) -
                ∫ y in (a - s + r)..(b - s + r), F y := by
            have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (a := a - s + r) (b := b - s + r) (c := b + s - r)
              (hFc.mono (Icc_subset_Icc le_rfl (by linarith [hr.2])) |>.intervalIntegrable_of_Icc
                (by linarith [hab]))
              (hFc.mono (Icc_subset_Icc (by linarith [hab]) le_rfl) |>.intervalIntegrable_of_Icc
                (by linarith [hr.2]))
            have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (a := a - s + r) (b := a + s - r) (c := b + s - r)
              (hFc.mono (Icc_subset_Icc le_rfl (by linarith [hab])) |>.intervalIntegrable_of_Icc
                (by linarith [hr.2]))
              (hFc.mono (Icc_subset_Icc (by linarith [hr.2]) le_rfl) |>.intervalIntegrable_of_Icc
                (by linarith [hab]))
            linarith
          have hbd_F : ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ → Icc u₁ u₂ ⊆ Icc (a - s + r) (b + s - r) →
              (∀ y ∈ Icc u₁ u₂, |y - p.2| ≤ p.1 - r) →
              ‖∫ y in u₁..u₂, F y‖ ≤ R * M r * (u₂ - u₁) := by
            intro u₁ u₂ hu hsub_u hy_cone
            refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R * M r) fun y hy ↦ by
              rw [uIoc_of_le hu] at hy; have hy' := Ioc_subset_Icc_self hy
              rw [Real.norm_eq_abs]; dsimp [F]; rw [sq_sub_sq, abs_mul]
              have hr_cone : (r, y) ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2 :=
                ⟨hr.1.le, hr'.2, by rw [one_mul]; exact hy_cone y hy'⟩
              have hS := hsum_bd (r, y) hr_cone
              have hD : |v₁ r y - v₂ r y| ≤ M r := hw_le_M r hr' y (hy_cone y hy')
              exact mul_le_mul hS hD (abs_nonneg _) hR_nn).trans_eq
              (by rw [abs_of_nonneg (sub_nonneg.2 hu), mul_comm])
          have hy_cone_right : ∀ y ∈ Icc (a + s - r) (b + s - r), |y - p.2| ≤ p.1 - r := by
            intro y hy
            have ha_cone : |a - p.2| ≤ p.1 - s := ha_mem.2.2.trans_eq (one_mul _)
            have hb_cone : |b - p.2| ≤ p.1 - s := hb_mem.2.2.trans_eq (one_mul _)
            exact abs_le.2 ⟨by linarith [(abs_le.1 ha_cone).1, hy.1, hr.2],
              by linarith [(abs_le.1 hb_cone).2, hy.2]⟩
          have hy_cone_left : ∀ y ∈ Icc (a - s + r) (b - s + r), |y - p.2| ≤ p.1 - r := by
            intro y hy
            have ha_cone : |a - p.2| ≤ p.1 - s := ha_mem.2.2.trans_eq (one_mul _)
            have hb_cone : |b - p.2| ≤ p.1 - s := hb_mem.2.2.trans_eq (one_mul _)
            exact abs_le.2 ⟨by linarith [(abs_le.1 ha_cone).1, hy.1],
              by linarith [(abs_le.1 hb_cone).2, hy.2, hr.2]⟩
          rw [hsplit, ← Real.norm_eq_abs]
          refine (norm_sub_le _ _).trans ?_
          have hb1 := hbd_F (a + s - r) (b + s - r) (by linarith)
            (Icc_subset_Icc (by linarith [hr.2]) le_rfl) hy_cone_right
          have hb2 := hbd_F (a - s + r) (b - s + r) (by linarith)
            (Icc_subset_Icc le_rfl (by linarith [hr.2])) hy_cone_left
          linarith
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at h_outer
        calc (|α| / 2) * ‖∫ r in (0 : ℝ)..s, _‖
            ≤ (|α| / 2) * (2 * R * (∫ r in (0 : ℝ)..s, M r) * (b - a)) := by gcongr
          _ = (|α| * R * ∫ r in (0 : ℝ)..s, M r) * (b - a) := by ring
          _ ≤ (2 * |α| * R * ∫ r in (0 : ℝ)..s, M r) * (b - a) := by
            have hI : 0 ≤ ∫ r in (0 : ℝ)..s, M r :=
              intervalIntegral.integral_nonneg hs.1 fun r hr ↦
                hM_nonneg r ⟨hr.1, hr.2.trans hs.2.le⟩
            have hnn : 0 ≤ (|α| * R * ∫ r in (0 : ℝ)..s, M r) * (b - a) := by positivity
            linarith
      have hC_pos : w (s, y₀) ≤ 2 * |α| * R * ∫ r in (0 : ℝ)..s, M r := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hvc_s : ContinuousOn (fun y ↦ v₁ s y - v₂ s y) (Icc (p.2 - (p.1 - s)) (p.2 +
            (p.1 - s))) :=
          hc_sub.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ by
            refine ⟨hs.1, hs.2.le, ?_⟩
            dsimp only [id_eq]; rw [one_mul]; exact abs_le.2 ⟨by linarith [hy.1],
              by linarith [hy.2]⟩
        have hy₀_Icc : y₀ ∈ Icc (p.2 - (p.1 - s)) (p.2 + (p.1 - s)) :=
          ⟨by linarith [(abs_le.1 (by simpa [one_mul] using hy₀_cone.2.2)).1],
           by linarith [(abs_le.1 (by simpa [one_mul] using hy₀_cone.2.2)).2]⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.1 hvc_s y₀ hy₀_Icc ε hε
        have h_lr : ∃ a b, a < b ∧ {s} ×ˢ Icc a b ⊆ Wave1D.closedBackwardLightCone 1 p.1 p.2 ∧
            ∀ y ∈ Icc a b, |(v₁ s y - v₂ s y) - (v₁ s y₀ - v₂ s y₀)| ≤ ε := by
          rcases lt_or_ge y₀ (p.2 + (p.1 - s)) with hlt | hge
          · set b₁ := min (p.2 + (p.1 - s)) (y₀ + δ / 2)
            refine ⟨y₀, b₁, lt_min hlt (by linarith), ?_, ?_⟩
            · rintro ⟨t', y⟩ ⟨ht', hy⟩
              dsimp only at ht' hy
              have ht_eq : t' = s := mem_singleton_iff.1 ht'
              rw [ht_eq]
              refine ⟨hs.1, hs.2.le, ?_⟩
              have hb1 : b₁ ≤ p.2 + (p.1 - s) := min_le_left _ _
              rw [one_mul]; exact abs_le.2 ⟨by linarith [hy₀_Icc.1, hy.1],
                by linarith [hy.2, hb1]⟩
            · intro y hy
              have hb1 : b₁ ≤ p.2 + (p.1 - s) := min_le_left _ _
              have hb2 : b₁ ≤ y₀ + δ / 2 := min_le_right _ _
              have hyd : dist y y₀ < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1)]; linarith [hy.2]
              exact (Real.dist_eq _ _ ▸
                hball y ⟨by linarith [hy₀_Icc.1, hy.1], by linarith [hy.2]⟩ hyd).le
          · have hlt : p.2 - (p.1 - s) < y₀ := by linarith [hs.2]
            set a₁ := max (p.2 - (p.1 - s)) (y₀ - δ / 2)
            refine ⟨a₁, y₀, max_lt hlt (by linarith), ?_, ?_⟩
            · rintro ⟨t', y⟩ ⟨ht', hy⟩
              dsimp only at ht' hy
              have ht_eq : t' = s := mem_singleton_iff.1 ht'
              rw [ht_eq]
              refine ⟨hs.1, hs.2.le, ?_⟩
              have ha1 : p.2 - (p.1 - s) ≤ a₁ := le_max_left _ _
              rw [one_mul]; exact abs_le.2 ⟨by linarith [hy.1, ha1],
                by linarith [hy₀_Icc.2, hy.2]⟩
            · intro y hy
              have ha1 : p.2 - (p.1 - s) ≤ a₁ := le_max_left _ _
              have ha2 : y₀ - δ / 2 ≤ a₁ := le_max_right _ _
              have hyd : dist y y₀ < δ := by
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hy.2), neg_sub]; linarith [hy.1]
              exact (Real.dist_eq _ _ ▸
                hball y ⟨by linarith [hy.1], by linarith [hy₀_Icc.2, hy.2]⟩ hyd).le
        rcases h_lr with ⟨a, b, hab, hsub, hnear⟩
        have havg := h_int_est a b hab hsub
        have hvc_ab : ContinuousOn (fun y ↦ v₁ s y - v₂ s y) (Icc a b) :=
          hc_sub.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ hsub ⟨rfl, hy⟩
        have hdiff_int : |∫ y in a..b, ((v₁ s y - v₂ s y) - (v₁ s y₀ - v₂ s y₀))| ≤
            ε * (b - a) := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
            rw [Real.norm_eq_abs]; exact hnear y (uIcc_of_le hab.le ▸ uIoc_subset_uIcc hy)).trans_eq
            (by rw [abs_of_pos (sub_pos.2 hab), mul_comm])
        have hconst_int : ∫ _ in a..b, (v₁ s y₀ - v₂ s y₀) = (b - a) * (v₁ s y₀ - v₂ s y₀) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        have hsub_int_ab : (∫ y in a..b, (v₁ s y - v₂ s y)) - (b - a) * (v₁ s y₀ - v₂ s y₀) =
            ∫ y in a..b, ((v₁ s y - v₂ s y) - (v₁ s y₀ - v₂ s y₀)) := by
          rw [← hconst_int, ← intervalIntegral.integral_sub
            (hvc_ab.intervalIntegrable_of_Icc hab.le) intervalIntegrable_const]
        have htri : w (s, y₀) * (b - a) ≤
            |∫ y in a..b, (v₁ s y - v₂ s y)| + ε * (b - a) := by
          dsimp [w]
          have h0 : |((b - a) * (v₁ s y₀ - v₂ s y₀))| = |(v₁ s y₀ - v₂ s y₀)| * (b - a) := by
            rw [abs_mul, abs_of_pos (sub_pos.2 hab), mul_comm]
          have h1 := abs_sub_abs_le_abs_sub ((b - a) * (v₁ s y₀ - v₂ s y₀))
            (∫ y in a..b, (v₁ s y - v₂ s y))
          rw [h0, abs_sub_comm ((b - a) * (v₁ s y₀ - v₂ s y₀)), hsub_int_ab] at h1
          linarith [h1]
        have hba_pos : 0 < b - a := sub_pos.2 hab
        nlinarith [htri, havg]
      exact hC_pos
    let E : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, M r
    have hE_cont : ContinuousOn E (Icc 0 p.1) :=
      (intervalIntegral.continuousOn_primitive_interval (hM_cont.integrableOn_Icc.mono_set
        (by rw [uIcc_of_le hp_pos.le]))).mono (by rw [uIcc_of_le hp_pos.le])
    have hE_d : ∀ s ∈ Ioo 0 p.1, HasDerivAt E (M s) s := fun s hs ↦
      (intervalIntegral.integral_hasStrictDerivAt_right
        ((hM_cont.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        ((hM_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hM_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))).hasDerivAt
    have hE0 : E 0 = 0 := intervalIntegral.integral_same
    have hEn : ∀ s ∈ Icc 0 p.1, 0 ≤ E s := fun s hs ↦
      intervalIntegral.integral_nonneg hs.1 fun r hr ↦ hM_nonneg r ⟨hr.1, hr.2.trans hs.2⟩
    have hE_gron := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
      (fun s hs ↦ (hE_d s hs).differentiableAt) hE0 hEn fun s hs ↦ by
        rw [(hE_d s hs).deriv]; exact hM_gron s (Ioo_subset_Ico_self hs)
    have hM_zero : ∀ s ∈ Icc 0 p.1, M s = 0 := by
      have h_oo : ∀ s ∈ Ioo 0 p.1, M s = 0 := fun s hs ↦ by
        have hIoo : E =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact hE_gron (Ioo_subset_Icc_self hr)
        have hd0 : HasDerivAt E 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hIoo
        exact (hE_d s hs).unique hd0
      intro s hs
      by_cases hs0 : s ∈ Ioo 0 p.1
      · exact h_oo s hs0
      · have hlim : Tendsto M (𝓝[Ioo 0 p.1] s) (𝓝 (M s)) :=
          (hM_cont s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
        have hne : (𝓝[Ioo 0 p.1] s).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hp_pos.ne]; exact hs)
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun r hr ↦ (h_oo r hr).symm))
    have hv_zero : ∀ q ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2, v₁ q.1 q.2 = v₂ q.1 q.2 := by
      intro ⟨s, y⟩ hq
      have h0 : w (s, y) ≤ 0 := (hw_le_M s ⟨hq.1, hq.2.1⟩ y (by simpa [one_mul] using
        hq.2.2)).trans_eq (hM_zero s ⟨hq.1, hq.2.1⟩)
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
    intro q hq
    refine ⟨?_, fun _ ↦ hv_zero q hq⟩
    rw [h1_duh q (hD1_cone p hp hq), h2_duh q (hD1_cone p hp hq)]
    congr 2; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hq.1] at hs
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith [hs.2])] at hy
    have hq_cone : (s, y) ∈ Wave1D.closedBackwardLightCone 1 p.1 p.2 :=
      Wave1D.closedBackwardLightCone_downward_closed zero_lt_one hq hs.1 (by
        rw [one_mul]; exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rw [hv_zero (s, y) hq_cone]

/-- Finite speed of propagation for normalized mild solutions `IsNormalizedMildWaveSolOn`: if
`f = g = 0` on `{y | X ≤ |y|}` and `p ∈ D` satisfies `p.1 + X ≤ |p.2|`, then `u p.1 p.2 = 0` (and
`v p.1 p.2 = 0` whenever `0 < p.1`). -/
theorem eq_zero_of_isNormalizedMildWaveSolOn_outside_cone {α : ℝ} {D : Set (ℝ × ℝ)}
    {X : ℝ} {f g : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsNormalizedMildWaveSolOn α D f g u v)
    (hf_supp : ∀ y, X ≤ |y| → f y = 0) (hg_supp : ∀ y, X ≤ |y| → g y = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hcone : p.1 + X ≤ |p.2|) :
    u p.1 p.2 = 0 ∧ (0 < p.1 → v p.1 p.2 = 0) := by
  let D₀ : Set (ℝ × ℝ) := Wave1D.closedBackwardLightCone 1 p.1 p.2
  have hp0 : 0 ≤ p.1 := (h.1 hp).1
  have hD₀_sub : D₀ ⊆ D := h.2.1 p hp
  have h₁ : IsNormalizedMildWaveSolOn α D₀ f g u v := by
    refine ⟨hD₀_sub.trans h.1, ?_, fun q hq ↦ (h.2.2.1 p hp).mono ?_,
      fun q hq ↦ h.2.2.2.1 q (hD₀_sub hq),
      fun t a b hab hsub ↦ h.2.2.2.2 t a b hab (hsub.trans hD₀_sub)⟩
    · intro q hq r hr
      exact Wave1D.closedBackwardLightCone_downward_closed zero_lt_one hq hr.1
        (by have h1 := hr.2.2; linarith)
    · intro r hr
      exact Wave1D.closedBackwardLightCone_downward_closed zero_lt_one hq hr.1 hr.2.2
  have h₀ : IsNormalizedMildWaveSolOn α D₀ f g (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    refine ⟨hD₀_sub.trans h.1, fun q hq r hr ↦ Wave1D.closedBackwardLightCone_downward_closed
      zero_lt_one hq hr.1 (by linarith [hr.2.2]), fun _ _ ↦ continuousOn_const,
      fun q hq ↦ ?_, fun t a b _ _ ↦ by simp⟩
    have hq_cone : q.1 + X ≤ |q.2| := by
      have h1 := abs_sub_abs_le_abs_sub p.2 q.2
      rw [abs_sub_comm] at h1
      have h2 : |q.2 - p.2| ≤ p.1 - q.1 := by simpa [one_mul] using hq.2.2
      linarith
    have h_abs : ∀ y ∈ uIcc (q.2 - q.1) (q.2 + q.1), X ≤ |y| := fun y hy ↦ by
      rw [uIcc_of_le (by linarith [hq.1])] at hy
      have h1 := abs_sub_abs_le_abs_sub q.2 y
      have h2 : |q.2 - y| ≤ q.1 := abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
      linarith
    have hf0 : dAlembert f g q.1 q.2 = 0 := by
      rw [dAlembert_def]
      have hf1 : f (q.2 + q.1) = 0 := hf_supp _ (h_abs _ right_mem_uIcc)
      have hf2 : f (q.2 - q.1) = 0 := hf_supp _ (h_abs _ left_mem_uIcc)
      have hg0 : ∫ y in (q.2 - q.1)..(q.2 + q.1), g y = 0 := by
        rw [← intervalIntegral.integral_zero (a := q.2 - q.1) (b := q.2 + q.1)]
        exact intervalIntegral.integral_congr fun y hy ↦ hg_supp y (h_abs y hy)
      rw [hf1, hf2, hg0]; simp
    simp [hf0]
  exact eq_of_isNormalizedMildWaveSolOn_cone h₁ h₀ ⟨hp0, le_rfl, by simp⟩ p ⟨hp0, le_rfl, by simp⟩

end MildConeUniqueness

end Papers.arxiv_2205_01055

end

end
