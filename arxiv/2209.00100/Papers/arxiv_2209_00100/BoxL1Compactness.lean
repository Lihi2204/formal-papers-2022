module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov

/-!
# Fr\'echet--Kolmogorov $L^1$ Precompactness on Space-Time Rectangles

Helper module providing strong $L^1((0, T) \times (-R, R))$ sequential precompactness for
uniformly bounded sequences of continuous functions on $[0, \infty) \times \mathbb{R}$ with
equicontinuous $L^1((0, T) \times (-R, R))$ temporal and spatial shifts, via
`TauCeti.isCompact_closure_of_comp_add_sub_of_unifTight`.

## Main declarations

- `exists_subseq_tendsto_L1_box`: strong $L^1((0, T) \times (-R, R))$ sequential precompactness
  under uniform $L^\infty$ bounds and uniform $L^1$-shift equicontinuity.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{sec:full}`, lines 463--491).

## Formalization notes

None.
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal Interval NNReal Topology

noncomputable section

/-- Strong $L^1((0, T) \times (-R, R))$ sequential precompactness for uniformly bounded sequences
of jointly continuous functions with equicontinuous $L^1$ temporal and spatial shifts. -/
theorem exists_subseq_tendsto_L1_box {T R M : ℝ} (hT : 0 < T) (hR : 0 < R) (hM : 0 ≤ M)
    (g : ℕ → ℝ → ℝ → ℝ)
    (hg_cont : ∀ n, ContinuousOn (Function.uncurry (g n)) (Ici 0 ×ˢ univ))
    (hg_bd : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (-R) R, |g n t x| ≤ M)
    (hg_trans_t : ∀ η > 0, ∃ δ₁ > 0, ∀ n, ∀ τ ∈ Icc (0 : ℝ) δ₁,
      (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |g n (t + τ) x - g n t x|) ≤ η)
    (hg_trans_x : ∀ η > 0, ∃ δ₂ > 0, ∀ n, ∀ h : ℝ, |h| ≤ δ₂ →
      (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |g n t (x + h) - g n t x|) ≤ η) :
    ∃ (g_lim : ℝ × ℝ → ℝ), IntegrableOn g_lim (Ioc 0 T ×ˢ Ioc (-R) R) volume ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ ∫ p in Ioc 0 T ×ˢ Ioc (-R) R, |g (φ n) p.1 p.2 - g_lim p|)
          atTop (𝓝 0) := by
  let B : Set (ℝ × ℝ) := Ioc 0 T ×ˢ Ioc (-R) R
  have hB_meas : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioc
  have hB_sub_Icc : B ⊆ Icc 0 T ×ˢ Icc (-R) R := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hB_vol : volume.real B = T * (2 * R) := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  let f : ℕ → ℝ × ℝ → ℝ := fun n p ↦ B.indicator (fun q ↦ g n q.1 q.2) p
  have hf_int : ∀ n, Integrable (f n) volume := fun n ↦ by
    have h_on : IntegrableOn (Function.uncurry (g n)) B volume :=
      ((hg_cont n).mono (prod_mono Icc_subset_Ici_self (subset_univ _))).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set hB_sub_Icc
    exact h_on.integrable_indicator hB_meas
  let F : ℕ → Lp ℝ 1 (volume : Measure (ℝ × ℝ)) := fun n ↦ (hf_int n).toL1 (f n)
  have hF_ae : ∀ n, (F n : ℝ × ℝ → ℝ) =ᵐ[volume] f n := fun n ↦ (hf_int n).coeFn_toL1
  let S : Set (Lp ℝ 1 (volume : Measure (ℝ × ℝ))) := Set.range F
  have hS_bdd : ∀ u ∈ S, eLpNorm u 1 volume ≤ ENNReal.ofReal (M * (T * (2 * R))) := by
    rintro u ⟨n, rfl⟩
    rw [eLpNorm_congr_ae (hF_ae n), eLpNorm_one_eq_lintegral_eNorm (hf_int n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hf_int n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : (∫ p, ‖f n p‖) ≤ ∫ p, B.indicator (fun _ ↦ M) p := by
      refine integral_mono (hf_int n).norm
        ((integrableOn_const (hs := ((measure_mono hB_sub_Icc).trans_lt
          (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne)).integrable_indicator
          hB_meas) fun p ↦ ?_
      dsimp only [f]
      by_cases hp : p ∈ B
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Real.norm_eq_abs]
        exact hg_bd n p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)
      · simp [hp]
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, hB_vol] at hm
    nlinarith
  have hS_trans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ u ∈ S, ∀ h : ℝ × ℝ, ‖h‖ < δ →
      eLpNorm (fun p ↦ u (p + h) - u p) 1 volume ≤ ε := by
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ le_top⟩
    · set η : ℝ := ε.toReal
      have hη : 0 < η := ENNReal.toReal_pos hε.ne' hε_top.ne
      obtain ⟨δ₁, hδ₁, htr_t⟩ := hg_trans_t (η / 8) (by positivity)
      obtain ⟨δ₂, hδ₂, htr_x⟩ := hg_trans_x (η / 8) (by positivity)
      let δ_sym : ℝ := η / (8 * (M + 1) * (4 * R + 2 * T + 1))
      have hδ_sym : 0 < δ_sym := by dsimp only [δ_sym]; positivity
      refine ⟨min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))),
        lt_min zero_lt_one
          (lt_min (lt_min hδ₁ hδ₂) (lt_min (half_pos hT) (lt_min (half_pos hR) hδ_sym))),
        ?_⟩
      rintro u ⟨n, rfl⟩ ⟨h₁, h₂⟩ hh
      rw [Prod.norm_def, max_lt_iff] at hh
      have hh₁_abs : |h₁| < min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))) := by
        simpa [Real.norm_eq_abs] using hh.1
      have hh₂_abs : |h₂| < min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))) := by
        simpa [Real.norm_eq_abs] using hh.2
      have _instHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
        rw [Measure.volume_eq_prod]
        infer_instance
      have hshift_ae : (fun p : ℝ × ℝ ↦ (F n : ℝ × ℝ → ℝ) (p + (h₁, h₂))) =ᵐ[volume]
          fun p ↦ f n (p + (h₁, h₂)) :=
        (measurePreserving_add_right volume (h₁, h₂)).quasiMeasurePreserving.ae_eq_comp
          (hF_ae n)
      have hsub_ae :
          (fun p : ℝ × ℝ ↦ (F n : ℝ × ℝ → ℝ) (p + (h₁, h₂)) - (F n : ℝ × ℝ → ℝ) p) =ᵐ[volume]
          fun p ↦ f n (p + (h₁, h₂)) - f n p :=
        hshift_ae.sub (hF_ae n)
      have hint_sub : Integrable (fun p : ℝ × ℝ ↦ f n (p + (h₁, h₂)) - f n p) volume :=
        (((measurePreserving_add_right volume (h₁, h₂)).integrable_comp_emb
          (Homeomorph.addRight (h₁, h₂)).measurableEmbedding).mpr (hf_int n)).sub (hf_int n)
      rw [eLpNorm_congr_ae hsub_ae,
        eLpNorm_one_eq_lintegral_eNorm hint_sub.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_sub]
      refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hε_top.ne)
      let B_shift : Set (ℝ × ℝ) := Ioc (-h₁) (T - h₁) ×ˢ Ioc (-R - h₂) (R - h₂)
      have hB_shift_eq : (fun p : ℝ × ℝ ↦ p + (h₁, h₂)) ⁻¹' B = B_shift := by
        ext ⟨t, x⟩
        simp only [mem_preimage, Prod.mk_add_mk, B, B_shift, mem_prod, mem_Ioc]
        constructor
        · rintro ⟨⟨ht1, ht2⟩, ⟨hx1, hx2⟩⟩
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rintro ⟨⟨ht1, ht2⟩, ⟨hx1, hx2⟩⟩
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      let S_edge : Set (ℝ × ℝ) :=
        ((Ioc 0 |h₁| ∪ Ioc (T - |h₁|) T) ×ˢ Ioc (-R) R) ∪
        (Ioc 0 T ×ˢ (Ioc (-R) (-R + |h₂|) ∪ Ioc (R - |h₂|) R)) ∪
        ((Ioc (-h₁) (-h₁ + |h₁|) ∪ Ioc (T - h₁ - |h₁|) (T - h₁)) ×ˢ Ioc (-R - h₂) (R - h₂)) ∪
        (Ioc (-h₁) (T - h₁) ×ˢ
          (Ioc (-R - h₂) (-R - h₂ + |h₂|) ∪ Ioc (R - h₂ - |h₂|) (R - h₂)))
      have hS_edge_meas : MeasurableSet S_edge := by
        dsimp only [S_edge]
        repeat' first | apply MeasurableSet.union | apply MeasurableSet.prod |
          exact measurableSet_Ioc
      have hS_edge_vol : volume.real S_edge ≤ 2 * (4 * R * |h₁| + 2 * T * |h₂|) := by
        have hbox_le : ∀ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ → a₂ ≤ b₂ →
            volume.real (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) = (b₁ - a₁) * (b₂ - a₂) :=
          fun a₁ b₁ a₂ b₂ h1 h2 ↦ by
            rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
              Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (sub_nonneg.mpr h1),
              ENNReal.toReal_ofReal (sub_nonneg.mpr h2)]
        have hv1 : volume.real ((Ioc 0 |h₁| ∪ Ioc (T - |h₁|) T) ×ˢ Ioc (-R) R) ≤
            4 * R * |h₁| := by
          rw [union_prod]
          refine (measureReal_union_le _ _).trans ?_
          rw [hbox_le 0 |h₁| (-R) R (abs_nonneg _) (by linarith),
            hbox_le (T - |h₁|) T (-R) R (by linarith [abs_nonneg h₁]) (by linarith)]
          linarith [show (|h₁| - 0) * (R - -R) + (T - (T - |h₁|)) * (R - -R) = 4 * R * |h₁| by ring]
        have hv2 : volume.real (Ioc 0 T ×ˢ (Ioc (-R) (-R + |h₂|) ∪ Ioc (R - |h₂|) R)) ≤
            2 * T * |h₂| := by
          rw [prod_union]
          refine (measureReal_union_le _ _).trans ?_
          rw [hbox_le 0 T (-R) (-R + |h₂|) hT.le (by linarith [abs_nonneg h₂]),
            hbox_le 0 T (R - |h₂|) R hT.le (by linarith [abs_nonneg h₂])]
          linarith [show (T - 0) * (-R + |h₂| - -R) + (T - 0) * (R - (R - |h₂|)) =
            2 * T * |h₂| by ring]
        have hv3 : volume.real
            ((Ioc (-h₁) (-h₁ + |h₁|) ∪ Ioc (T - h₁ - |h₁|) (T - h₁)) ×ˢ Ioc (-R - h₂) (R - h₂)) ≤
            4 * R * |h₁| := by
          rw [union_prod]
          refine (measureReal_union_le _ _).trans ?_
          rw [hbox_le (-h₁) (-h₁ + |h₁|) (-R - h₂) (R - h₂)
            (by linarith [abs_nonneg h₁]) (by linarith),
            hbox_le (T - h₁ - |h₁|) (T - h₁) (-R - h₂) (R - h₂)
              (by linarith [abs_nonneg h₁]) (by linarith)]
          linarith [show (-h₁ + |h₁| - -h₁) * (R - h₂ - (-R - h₂)) +
            (T - h₁ - (T - h₁ - |h₁|)) * (R - h₂ - (-R - h₂)) = 4 * R * |h₁| by ring]
        have hv4 : volume.real
            (Ioc (-h₁) (T - h₁) ×ˢ
              (Ioc (-R - h₂) (-R - h₂ + |h₂|) ∪ Ioc (R - h₂ - |h₂|) (R - h₂))) ≤
            2 * T * |h₂| := by
          rw [prod_union]
          refine (measureReal_union_le _ _).trans ?_
          rw [hbox_le (-h₁) (T - h₁) (-R - h₂) (-R - h₂ + |h₂|) (by linarith)
              (by linarith [abs_nonneg h₂]),
            hbox_le (-h₁) (T - h₁) (R - h₂ - |h₂|) (R - h₂) (by linarith)
              (by linarith [abs_nonneg h₂])]
          linarith [show (T - h₁ - -h₁) * (-R - h₂ + |h₂| - (-R - h₂)) +
            (T - h₁ - -h₁) * (R - h₂ - (R - h₂ - |h₂|)) = 2 * T * |h₂| by ring]
        dsimp only [S_edge]
        have hu1 := measureReal_union_le (μ := volume)
          (((Ioc 0 |h₁| ∪ Ioc (T - |h₁|) T) ×ˢ Ioc (-R) R) ∪
            (Ioc 0 T ×ˢ (Ioc (-R) (-R + |h₂|) ∪ Ioc (R - |h₂|) R)) ∪
            ((Ioc (-h₁) (-h₁ + |h₁|) ∪ Ioc (T - h₁ - |h₁|) (T - h₁)) ×ˢ Ioc (-R - h₂) (R - h₂)))
          (Ioc (-h₁) (T - h₁) ×ˢ
            (Ioc (-R - h₂) (-R - h₂ + |h₂|) ∪ Ioc (R - h₂ - |h₂|) (R - h₂)))
        have hu2 := measureReal_union_le (μ := volume)
          (((Ioc 0 |h₁| ∪ Ioc (T - |h₁|) T) ×ˢ Ioc (-R) R) ∪
            (Ioc 0 T ×ˢ (Ioc (-R) (-R + |h₂|) ∪ Ioc (R - |h₂|) R)))
          ((Ioc (-h₁) (-h₁ + |h₁|) ∪ Ioc (T - h₁ - |h₁|) (T - h₁)) ×ˢ Ioc (-R - h₂) (R - h₂))
        have hu3 := measureReal_union_le (μ := volume)
          ((Ioc 0 |h₁| ∪ Ioc (T - |h₁|) T) ×ˢ Ioc (-R) R)
          (Ioc 0 T ×ˢ (Ioc (-R) (-R + |h₂|) ∪ Ioc (R - |h₂|) R))
        linarith
      let B_int : Set (ℝ × ℝ) := B ∩ B_shift
      have hB_int_meas : MeasurableSet B_int :=
        hB_meas.inter (measurableSet_Ioc.prod measurableSet_Ioc)
      have hdom : ∀ p : ℝ × ℝ, ‖f n (p + (h₁, h₂)) - f n p‖ ≤
          B_int.indicator (fun q ↦ |g n (q.1 + h₁) (q.2 + h₂) - g n q.1 (q.2 + h₂)|) p +
          B.indicator (fun q ↦ |g n q.1 (q.2 + h₂) - g n q.1 q.2|) p +
          S_edge.indicator (fun _ ↦ 2 * M) p := fun p ↦ by
        rw [Real.norm_eq_abs]
        have hnn1 :
            0 ≤ B_int.indicator (fun q ↦ |g n (q.1 + h₁) (q.2 + h₂) - g n q.1 (q.2 + h₂)|) p :=
          Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
        have hnn2 : 0 ≤ B.indicator (fun q ↦ |g n q.1 (q.2 + h₂) - g n q.1 q.2|) p :=
          Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
        have hnn3 : 0 ≤ S_edge.indicator (fun _ ↦ 2 * M) p :=
          Set.indicator_nonneg (fun _ _ ↦ by positivity) _
        have hmem_edge_of_B_sdiff : ∀ q : ℝ × ℝ, q ∈ B → q ∉ B_shift → q ∈ S_edge := by
          rintro ⟨t, x⟩ ⟨htB, hxB⟩ hnot
          simp only [B_shift, mem_prod, mem_Ioc, not_and_or, not_lt, not_le] at hnot
          dsimp only [S_edge, mem_union, mem_prod, mem_Ioc]
          rcases hnot with (ht1 | ht2) | (hx1 | hx2)
          · left; left; left
            refine ⟨Or.inl ⟨htB.1, ?_⟩, hxB⟩
            linarith [neg_le_abs h₁]
          · left; left; left
            refine ⟨Or.inr ⟨?_, htB.2⟩, hxB⟩
            linarith [le_abs_self h₁]
          · left; left; right
            refine ⟨htB, Or.inl ⟨hxB.1, ?_⟩⟩
            linarith [neg_le_abs h₂]
          · left; left; right
            refine ⟨htB, Or.inr ⟨?_, hxB.2⟩⟩
            linarith [le_abs_self h₂]
        have hmem_edge_of_Bs_sdiff : ∀ q : ℝ × ℝ, q ∈ B_shift → q ∉ B → q ∈ S_edge := by
          rintro ⟨t, x⟩ ⟨htS, hxS⟩ hnot
          simp only [B, mem_prod, mem_Ioc, not_and_or, not_lt, not_le] at hnot
          have htS1 : -h₁ < t := htS.1
          have htS2 : t ≤ T - h₁ := htS.2
          have hxS1 : -R - h₂ < x := hxS.1
          have hxS2 : x ≤ R - h₂ := hxS.2
          dsimp only [S_edge, mem_union, mem_prod, mem_Ioc]
          rcases hnot with (ht1 | ht2) | (hx1 | hx2)
          · left; right
            refine ⟨Or.inl ⟨htS1, ?_⟩, ⟨hxS1, hxS2⟩⟩
            rw [abs_of_pos (by linarith : 0 < h₁)]
            linarith
          · left; right
            refine ⟨Or.inr ⟨?_, htS2⟩, ⟨hxS1, hxS2⟩⟩
            rw [abs_of_neg (by linarith : h₁ < 0)]
            linarith
          · right
            refine ⟨⟨htS1, htS2⟩, Or.inl ⟨hxS1, ?_⟩⟩
            rw [abs_of_pos (by linarith : 0 < h₂)]
            linarith
          · right
            refine ⟨⟨htS1, htS2⟩, Or.inr ⟨?_, hxS2⟩⟩
            rw [abs_of_neg (by linarith : h₂ < 0)]
            linarith
        by_cases hpB : p ∈ B
        · by_cases hpBs : p ∈ B_shift
          · have hp_int : p ∈ B_int := ⟨hpB, hpBs⟩
            have hp_add : p + (h₁, h₂) ∈ B := by
              change p ∈ (fun q : ℝ × ℝ ↦ q + (h₁, h₂)) ⁻¹' B
              rw [hB_shift_eq]
              exact hpBs
            dsimp only [f]
            rw [Set.indicator_of_mem hp_add, Set.indicator_of_mem hpB,
              Set.indicator_of_mem hp_int, Set.indicator_of_mem hpB]
            simp only [Prod.fst_add, Prod.snd_add]
            have htri := abs_sub_le (g n (p.1 + h₁) (p.2 + h₂)) (g n p.1 (p.2 + h₂)) (g n p.1 p.2)
            linarith
          · have hp_add : p + (h₁, h₂) ∉ B := by
              change p ∉ (fun q : ℝ × ℝ ↦ q + (h₁, h₂)) ⁻¹' B
              rw [hB_shift_eq]
              exact hpBs
            have hp_edge : p ∈ S_edge := hmem_edge_of_B_sdiff p hpB hpBs
            dsimp only [f]
            rw [Set.indicator_of_notMem hp_add, Set.indicator_of_mem hpB,
              Set.indicator_of_mem hp_edge, zero_sub, abs_neg]
            have hbd := hg_bd n p.1 (Ioc_subset_Icc_self hpB.1) p.2 (Ioc_subset_Icc_self hpB.2)
            linarith
        · by_cases hpBs : p ∈ B_shift
          · have hp_add : p + (h₁, h₂) ∈ B := by
              change p ∈ (fun q : ℝ × ℝ ↦ q + (h₁, h₂)) ⁻¹' B
              rw [hB_shift_eq]
              exact hpBs
            have hp_add' : p.1 + h₁ ∈ Ioc 0 T ∧ p.2 + h₂ ∈ Ioc (-R) R := hp_add
            have hp_edge : p ∈ S_edge := hmem_edge_of_Bs_sdiff p hpBs hpB
            dsimp only [f]
            rw [Set.indicator_of_mem hp_add, Set.indicator_of_notMem hpB,
              Set.indicator_of_mem hp_edge, sub_zero]
            simp only [Prod.fst_add, Prod.snd_add]
            have hbd := hg_bd n (p.1 + h₁) (Ioc_subset_Icc_self hp_add'.1) (p.2 + h₂)
              (Ioc_subset_Icc_self hp_add'.2)
            linarith
          · have hp_add : p + (h₁, h₂) ∉ B := by
              change p ∉ (fun q : ℝ × ℝ ↦ q + (h₁, h₂)) ⁻¹' B
              rw [hB_shift_eq]
              exact hpBs
            dsimp only [f]
            rw [Set.indicator_of_notMem hp_add, Set.indicator_of_notMem hpB, sub_self, abs_zero]
            linarith
      have hterm1_int : Integrable
          (B_int.indicator (fun q ↦ |g n (q.1 + h₁) (q.2 + h₂) - g n q.1 (q.2 + h₂)|)) volume := by
        let K_shift : Set (ℝ × ℝ) := Icc (-h₁) (T - h₁) ×ˢ Icc (-R - h₂) (R - h₂)
        have hc1 : ContinuousOn (fun q : ℝ × ℝ ↦ g n (q.1 + h₁) (q.2 + h₂)) K_shift :=
          (hg_cont n).comp
            ((continuous_fst.add continuous_const).prodMk
              (continuous_snd.add continuous_const)).continuousOn
            (s := K_shift) fun q hq ↦ by
              have hq1 : -h₁ ≤ q.1 := hq.1.1
              exact ⟨show 0 ≤ q.1 + h₁ by linarith, mem_univ _⟩
        have hc2 : ContinuousOn (fun q : ℝ × ℝ ↦ g n q.1 (q.2 + h₂))
            (Icc 0 T ×ˢ Icc (-R) R) :=
          (hg_cont n).comp
            (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
            (s := Icc 0 T ×ˢ Icc (-R) R) fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
        have hint1 : Integrable (B_int.indicator (fun q ↦ g n (q.1 + h₁) (q.2 + h₂))) volume :=
          ((hc1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (inter_subset_right.trans
              (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))).integrable_indicator
            hB_int_meas
        have hint2 : Integrable (B_int.indicator (fun q ↦ g n q.1 (q.2 + h₂))) volume :=
          ((hc2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (inter_subset_left.trans hB_sub_Icc)).integrable_indicator hB_int_meas
        have heq : B_int.indicator (fun q ↦ |g n (q.1 + h₁) (q.2 + h₂) - g n q.1 (q.2 + h₂)|) =
            fun q ↦ ‖(B_int.indicator (fun r ↦ g n (r.1 + h₁) (r.2 + h₂)) -
              B_int.indicator (fun r ↦ g n r.1 (r.2 + h₂))) q‖ := by
          ext q; by_cases hq : q ∈ B_int <;> simp [hq, Real.norm_eq_abs]
        rw [heq]
        exact (hint1.sub hint2).norm
      have hterm2_int : Integrable
          (B.indicator (fun q ↦ |g n q.1 (q.2 + h₂) - g n q.1 q.2|)) volume := by
        have hc : ContinuousOn (fun q : ℝ × ℝ ↦ |g n q.1 (q.2 + h₂) - g n q.1 q.2|)
            (Icc 0 T ×ˢ Icc (-R) R) := by
          have hc1 : ContinuousOn (fun q : ℝ × ℝ ↦ g n q.1 (q.2 + h₂))
              (Icc 0 T ×ˢ Icc (-R) R) :=
            (hg_cont n).comp
              (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
              (s := Icc 0 T ×ˢ Icc (-R) R) fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
          exact (hc1.sub ((hg_cont n).mono (prod_mono Icc_subset_Ici_self (subset_univ _)))).abs
        exact ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          hB_sub_Icc).integrable_indicator hB_meas
      have hterm3_int : Integrable (S_edge.indicator (fun _ ↦ 2 * M)) volume := by
        have hioc_fin : ∀ a₁ b₁ a₂ b₂ : ℝ, volume (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) < ∞ :=
          fun a₁ b₁ a₂ b₂ ↦
            (measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
              (isCompact_Icc.prod isCompact_Icc).measure_lt_top
        have hfin : volume S_edge < ∞ := by
          dsimp only [S_edge]
          rw [union_prod, prod_union, union_prod, prod_union]
          repeat' first
            | refine measure_union_lt_top ?_ ?_
            | exact hioc_fin _ _ _ _
        exact (integrableOn_const (hs := hfin.ne)).integrable_indicator hS_edge_meas
      have hint_le := integral_mono hint_sub.norm ((hterm1_int.add hterm2_int).add hterm3_int) hdom
      dsimp only [Pi.add_apply] at hint_le
      have hterm12_int : Integrable
          (fun q : ℝ × ℝ ↦
            (B_int.indicator (fun q ↦ |g n (q.1 + h₁) (q.2 + h₂) - g n q.1 (q.2 + h₂)|) q) +
              (B.indicator (fun q ↦ |g n q.1 (q.2 + h₂) - g n q.1 q.2|) q)) volume :=
        hterm1_int.add hterm2_int
      rw [integral_add hterm12_int hterm3_int,
        integral_add hterm1_int hterm2_int,
        integral_indicator hB_int_meas, integral_indicator hB_meas,
        integral_indicator hS_edge_meas, setIntegral_const, smul_eq_mul] at hint_le
      have hterm2_le : (∫ q in B, |g n q.1 (q.2 + h₂) - g n q.1 q.2|) ≤ η / 8 := by
        have h_on : IntegrableOn (fun q : ℝ × ℝ ↦ |g n q.1 (q.2 + h₂) - g n q.1 q.2|) B volume := by
          rw [← integrable_indicator_iff hB_meas]
          exact hterm2_int
        rw [Measure.volume_eq_prod, setIntegral_prod _ h_on]
        simp_rw [← intervalIntegral.integral_of_le hT.le,
          ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
        refine htr_x n h₂ ?_
        have h1 : |h₂| ≤ min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))) := hh₂_abs.le
        have h2 : min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))) ≤ δ₂ :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        linarith
      have hterm1_le :
          (∫ q in B_int, |g n (q.1 + h₁) (q.2 + h₂) - g n q.1 (q.2 + h₂)|) ≤ η / 8 := by
        let A_t : Set ℝ := Ioc 0 T ∩ Ioc (-h₁) (T - h₁)
        let A_x : Set ℝ := Ioc (-R) R ∩ Ioc (-R - h₂) (R - h₂)
        have hB_int_prod : B_int = A_t ×ˢ A_x := by
          ext ⟨t, x⟩
          simp only [B_int, B, B_shift, A_t, A_x, mem_inter_iff, mem_prod]
          tauto
        have h_on : IntegrableOn
            (fun q : ℝ × ℝ ↦ |g n (q.1 + h₁) (q.2 + h₂) - g n q.1 (q.2 + h₂)|)
            (A_t ×ˢ A_x) volume := by
          rw [← hB_int_prod, ← integrable_indicator_iff hB_int_meas]
          exact hterm1_int
        have h_on_prod : Integrable
            (fun q : ℝ × ℝ ↦ |g n (q.1 + h₁) (q.2 + h₂) - g n q.1 (q.2 + h₂)|)
            ((volume.restrict A_t).prod (volume.restrict A_x)) := by
          have h1 := h_on
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
          exact h1
        have hshift_set : ∀ (s : Set ℝ) (c : ℝ) (φ : ℝ → ℝ),
            MeasurableSet s → (∫ x in s, φ (x + c)) = ∫ y in (fun x ↦ x + c) '' s, φ y := by
          intro s c φ hs
          have himg : (fun x ↦ x + c) '' s = (fun y ↦ y - c) ⁻¹' s := by
            ext y
            exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨y - c, hy, sub_add_cancel y c⟩⟩
          have himg_meas : MeasurableSet ((fun x ↦ x + c) '' s) := by
            rw [himg]; exact hs.preimage (measurable_sub_const c)
          rw [← integral_indicator hs, ← integral_indicator himg_meas,
            ← integral_sub_right_eq_self _ c]
          congr 1 with y
          by_cases hy : y - c ∈ s <;> simp [himg, hy, sub_add_cancel]
        rw [hB_int_prod, Measure.volume_eq_prod, setIntegral_prod _ h_on]
        rcases le_or_gt 0 h₁ with hh₁_nn | hh₁_neg
        · have hsub_t : A_t ⊆ Ioc 0 T := inter_subset_left
          have hsub_x : (fun x ↦ x + h₂) '' A_x ⊆ Ioc (-R) R := by
            rintro _ ⟨x, hx, rfl⟩
            simp only [A_x, mem_inter_iff, mem_Ioc] at hx
            exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
          have hinner_le : ∀ t ∈ A_t,
              (∫ x in A_x, |g n (t + h₁) (x + h₂) - g n t (x + h₂)|) ≤
              ∫ y in Ioc (-R) R, |g n (t + h₁) y - g n t y| := fun t ht ↦ by
            have ht0 : 0 ≤ t := (inter_subset_left ht).1.le
            have ht1 : 0 ≤ t + h₁ := by linarith
            rw [hshift_set A_x h₂ (fun y ↦ |g n (t + h₁) y - g n t y|)
              (measurableSet_Ioc.inter measurableSet_Ioc)]
            exact setIntegral_mono_set
              ((((hg_cont n).comp (continuous_const.prodMk continuous_id).continuousOn
                (s := Icc (-R) R) fun _ _ ↦ ⟨ht1, mem_univ _⟩).sub
                ((hg_cont n).comp (continuous_const.prodMk continuous_id).continuousOn
                (s := Icc (-R) R) fun _ _ ↦ ⟨ht0, mem_univ _⟩)).abs.integrableOn_Icc.mono_set
                Ioc_subset_Icc_self)
              (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun y hy ↦ hsub_x hy)
          have houter_int : IntegrableOn (fun t ↦ ∫ y in Ioc (-R) R, |g n (t + h₁) y - g n t y|)
              (Ioc 0 T) volume := by
            have h_box_int : IntegrableOn
                (fun q : ℝ × ℝ ↦ |g n (q.1 + h₁) q.2 - g n q.1 q.2|)
                (Ioc 0 T ×ˢ Ioc (-R) R) volume :=
              ((((hg_cont n).comp
                ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
                (s := Icc 0 T ×ˢ Icc (-R) R) fun q hq ↦ by
                  simp only [mem_prod, mem_Icc] at hq
                  exact mem_prod.mpr ⟨mem_Ici.mpr (by dsimp; linarith), mem_univ _⟩).sub
                ((hg_cont n).mono
                  (prod_mono Icc_subset_Ici_self (subset_univ _)))).abs.integrableOn_compact
                (isCompact_Icc.prod isCompact_Icc)).mono_set hB_sub_Icc
            have h_box_prod : Integrable
                (fun q : ℝ × ℝ ↦ |g n (q.1 + h₁) q.2 - g n q.1 q.2|)
                ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
              simpa only [IntegrableOn, Measure.volume_eq_prod,
                Measure.prod_restrict] using h_box_int
            exact h_box_prod.integral_prod_left
          calc (∫ t in A_t, ∫ x in A_x, |g n (t + h₁) (x + h₂) - g n t (x + h₂)|)
              ≤ ∫ t in A_t, ∫ y in Ioc (-R) R, |g n (t + h₁) y - g n t y| :=
                setIntegral_mono_on h_on_prod.integral_prod_left (houter_int.mono_set hsub_t)
                  (measurableSet_Ioc.inter measurableSet_Ioc) hinner_le
            _ ≤ ∫ t in Ioc 0 T, ∫ y in Ioc (-R) R, |g n (t + h₁) y - g n t y| :=
                setIntegral_mono_set houter_int
                  (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
                  (Eventually.of_forall fun t ht ↦ hsub_t ht)
            _ = ∫ t in (0 : ℝ)..T, ∫ y in (-R)..R, |g n (t + h₁) y - g n t y| := by
                rw [intervalIntegral.integral_of_le hT.le]
                exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
                  (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm
            _ ≤ η / 8 := by
                refine htr_t n h₁ ⟨hh₁_nn, ?_⟩
                have h1 : |h₁| ≤ min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))) :=
                  hh₁_abs.le
                have h2 : min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))) ≤ δ₁ :=
                  (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
                rw [abs_of_nonneg hh₁_nn] at h1
                linarith
        · let τ : ℝ := -h₁
          have hτ_pos : 0 < τ := neg_pos.mpr hh₁_neg
          have hsub_x : (fun x ↦ x + h₂) '' A_x ⊆ Ioc (-R) R := by
            rintro _ ⟨x, hx, rfl⟩
            simp only [A_x, mem_inter_iff, mem_Ioc] at hx
            exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
          have hsub_t : (fun t ↦ t + h₁) '' A_t ⊆ Ioc 0 T := by
            rintro _ ⟨t, ht, rfl⟩
            simp only [A_t, mem_inter_iff, mem_Ioc] at ht
            exact ⟨by linarith [ht.2.1], by linarith [ht.1.2]⟩
          have hinner_le : ∀ t ∈ A_t,
              (∫ x in A_x, |g n (t + h₁) (x + h₂) - g n t (x + h₂)|) ≤
              ∫ y in Ioc (-R) R, |g n (t + h₁) y - g n t y| := fun t ht ↦ by
            have ht0 : 0 ≤ t := (inter_subset_left ht).1.le
            have ht1 : 0 ≤ t + h₁ := by
              have := (inter_subset_right ht).1; linarith
            rw [hshift_set A_x h₂ (fun y ↦ |g n (t + h₁) y - g n t y|)
              (measurableSet_Ioc.inter measurableSet_Ioc)]
            exact setIntegral_mono_set
              ((((hg_cont n).comp (continuous_const.prodMk continuous_id).continuousOn
                (s := Icc (-R) R) fun _ _ ↦ ⟨ht1, mem_univ _⟩).sub
                ((hg_cont n).comp (continuous_const.prodMk continuous_id).continuousOn
                (s := Icc (-R) R) fun _ _ ↦ ⟨ht0, mem_univ _⟩)).abs.integrableOn_Icc.mono_set
                Ioc_subset_Icc_self)
              (ae_of_all _ fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun y hy ↦ hsub_x hy)
          have houter_int : IntegrableOn
              (fun s ↦ ∫ y in Ioc (-R) R, |g n (s + τ) y - g n s y|) (Ioc 0 T) volume := by
            have h_box_int : IntegrableOn
                (fun q : ℝ × ℝ ↦ |g n (q.1 + τ) q.2 - g n q.1 q.2|)
                (Ioc 0 T ×ˢ Ioc (-R) R) volume :=
              ((((hg_cont n).comp
                ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
                (s := Icc 0 T ×ˢ Icc (-R) R) fun q hq ↦ by
                  simp only [mem_prod, mem_Icc] at hq
                  exact mem_prod.mpr ⟨mem_Ici.mpr (by dsimp; linarith), mem_univ _⟩).sub
                ((hg_cont n).mono
                  (prod_mono Icc_subset_Ici_self (subset_univ _)))).abs.integrableOn_compact
                (isCompact_Icc.prod isCompact_Icc)).mono_set hB_sub_Icc
            have h_box_prod : Integrable
                (fun q : ℝ × ℝ ↦ |g n (q.1 + τ) q.2 - g n q.1 q.2|)
                ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
              simpa only [IntegrableOn, Measure.volume_eq_prod,
                Measure.prod_restrict] using h_box_int
            exact h_box_prod.integral_prod_left
          have houter_At_int : IntegrableOn
              (fun t ↦ ∫ y in Ioc (-R) R, |g n (t + h₁) y - g n t y|) A_t volume := by
            have h_box_At : IntegrableOn
                (fun q : ℝ × ℝ ↦ |g n (q.1 + h₁) q.2 - g n q.1 q.2|)
                (A_t ×ˢ Ioc (-R) R) volume :=
              ((((hg_cont n).comp
                ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
                (s := Icc (-h₁) T ×ˢ Icc (-R) R) fun q hq ↦ by
                  simp only [mem_prod, mem_Icc] at hq
                  exact mem_prod.mpr ⟨mem_Ici.mpr (by dsimp; linarith), mem_univ _⟩).sub
                ((hg_cont n).comp (continuous_fst.prodMk continuous_snd).continuousOn
                (s := Icc (-h₁) T ×ˢ Icc (-R) R) fun q hq ↦ by
                  simp only [mem_prod, mem_Icc] at hq
                  exact mem_prod.mpr
                    ⟨mem_Ici.mpr (by dsimp; linarith), mem_univ _⟩)).abs.integrableOn_compact
                (isCompact_Icc.prod isCompact_Icc)).mono_set
                (prod_mono (fun t ht ↦ ⟨(inter_subset_right ht).1.le, (inter_subset_left ht).2⟩)
                  Ioc_subset_Icc_self)
            have h_box_At_prod : Integrable
                (fun q : ℝ × ℝ ↦ |g n (q.1 + h₁) q.2 - g n q.1 q.2|)
                ((volume.restrict A_t).prod (volume.restrict (Ioc (-R) R))) := by
              simpa only [IntegrableOn, Measure.volume_eq_prod,
                Measure.prod_restrict] using h_box_At
            exact h_box_At_prod.integral_prod_left
          have hshift_t : (∫ t in A_t, ∫ y in Ioc (-R) R, |g n (t + h₁) y - g n t y|) =
              ∫ s in (fun t ↦ t + h₁) '' A_t, ∫ y in Ioc (-R) R, |g n (s + τ) y - g n s y| := by
            have heq_f : (fun t ↦ ∫ y in Ioc (-R) R, |g n (t + h₁) y - g n t y|) =
                fun t ↦ ∫ y in Ioc (-R) R, |g n ((t + h₁) + τ) y - g n (t + h₁) y| := by
              ext t
              refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
              have ht_eq : (t + h₁) + τ = t := by dsimp only [τ]; ring
              rw [ht_eq, abs_sub_comm]
            rw [heq_f]
            exact hshift_set A_t h₁ (fun s ↦ ∫ y in Ioc (-R) R, |g n (s + τ) y - g n s y|)
              (measurableSet_Ioc.inter measurableSet_Ioc)
          calc (∫ t in A_t, ∫ x in A_x, |g n (t + h₁) (x + h₂) - g n t (x + h₂)|)
              ≤ ∫ t in A_t, ∫ y in Ioc (-R) R, |g n (t + h₁) y - g n t y| :=
                setIntegral_mono_on h_on_prod.integral_prod_left houter_At_int
                  (measurableSet_Ioc.inter measurableSet_Ioc) hinner_le
            _ = ∫ s in (fun t ↦ t + h₁) '' A_t, ∫ y in Ioc (-R) R, |g n (s + τ) y - g n s y| :=
                hshift_t
            _ ≤ ∫ s in Ioc 0 T, ∫ y in Ioc (-R) R, |g n (s + τ) y - g n s y| :=
                setIntegral_mono_set houter_int
                  (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
                  (Eventually.of_forall fun s hs ↦ hsub_t hs)
            _ = ∫ s in (0 : ℝ)..T, ∫ y in (-R)..R, |g n (s + τ) y - g n s y| := by
                rw [intervalIntegral.integral_of_le hT.le]
                exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
                  (intervalIntegral.integral_of_le (by linarith : -R ≤ R)).symm
            _ ≤ η / 8 := by
                refine htr_t n τ ⟨hτ_pos.le, ?_⟩
                have h1 : |h₁| ≤ min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))) :=
                  hh₁_abs.le
                have h2 : min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))) ≤ δ₁ :=
                  (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
                rw [abs_of_neg hh₁_neg] at h1
                linarith
      have hterm3_le : volume.real S_edge * (2 * M) ≤ η / 2 := by
        have hmin_s : min 1 (min (min δ₁ δ₂) (min (T / 2) (min (R / 2) δ_sym))) ≤ δ_sym :=
          (min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hh1_s : |h₁| ≤ δ_sym := hh₁_abs.le.trans hmin_s
        have hh2_s : |h₂| ≤ δ_sym := hh₂_abs.le.trans hmin_s
        have h1 : volume.real S_edge * (2 * M) ≤
            (2 * (4 * R * δ_sym + 2 * T * δ_sym)) * (2 * M) := by
          have hvol_s : volume.real S_edge ≤ 2 * (4 * R * δ_sym + 2 * T * δ_sym) := by
            nlinarith
          exact mul_le_mul_of_nonneg_right hvol_s (by positivity)
        have h2 : (2 * (4 * R * δ_sym + 2 * T * δ_sym)) * (2 * M) ≤ η / 2 := by
          dsimp only [δ_sym]
          have hden : 0 < 8 * (M + 1) * (4 * R + 2 * T + 1) := by positivity
          have hrew : 2 * (4 * R * (η / (8 * (M + 1) * (4 * R + 2 * T + 1))) +
              2 * T * (η / (8 * (M + 1) * (4 * R + 2 * T + 1)))) * (2 * M) =
              (4 * M * (4 * R + 2 * T) * η) / (8 * (M + 1) * (4 * R + 2 * T + 1)) := by ring
          rw [hrew, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          nlinarith
        linarith
      dsimp only [η] at hterm1_le hterm2_le hterm3_le
      linarith
  have hS_tight : UnifTight (fun i : S ↦ ⇑(i : Lp ℝ 1 (volume : Measure (ℝ × ℝ)))) 1 volume := by
    intro ε hε
    let K : Set (ℝ × ℝ) := Metric.closedBall ((0 : ℝ), (0 : ℝ)) (max T R)
    refine ⟨K, measure_closedBall_lt_top.ne, fun i ↦ ?_⟩
    obtain ⟨n, hn⟩ := i.2
    have hB_sub_K : B ⊆ K := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        max_le_iff]
      refine ⟨?_, ?_⟩
      · rw [abs_of_pos ht.1]; exact ht.2.trans (le_max_left _ _)
      · exact (abs_le.mpr ⟨hx.1.le, hx.2⟩).trans (le_max_right _ _)
    have hzero_ae : Kᶜ.indicator (⇑(i : Lp ℝ 1 (volume : Measure (ℝ × ℝ)))) =ᵐ[volume]
        fun _ ↦ (0 : ℝ) := by
      rw [← hn]
      filter_upwards [hF_ae n] with p hp
      by_cases hpK : p ∈ Kᶜ
      · rw [Set.indicator_of_mem hpK, hp]
        dsimp only [f]
        rw [Set.indicator_of_notMem fun hpB ↦ hpK (hB_sub_K hpB)]
      · rw [Set.indicator_of_notMem hpK]
    rw [eLpNorm_congr_ae hzero_ae, ← Pi.zero_def, eLpNorm_zero]
    exact hε.le
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hK : IsCompact (closure S) :=
    TauCeti.isCompact_closure_of_comp_add_sub_of_unifTight ENNReal.one_ne_top
      ENNReal.ofReal_ne_top hS_bdd hS_trans hS_tight
  obtain ⟨gL1, -, φ, hφ_mono, hφ_tendsto⟩ :=
    hK.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  refine ⟨⇑gL1, (L1.integrable_coeFn gL1).integrableOn, φ, hφ_mono, ?_⟩
  have hae : ∀ n,
      (fun p : ℝ × ℝ ↦
        ‖((F (φ n) - gL1 : Lp ℝ 1 (volume : Measure (ℝ × ℝ))) : ℝ × ℝ → ℝ) p‖) =ᵐ[volume]
      fun p ↦ B.indicator (fun q ↦ |g (φ n) q.1 q.2 - gL1 q|) p +
        Bᶜ.indicator (fun q ↦ |gL1 q|) p := fun n ↦ by
    filter_upwards [Lp.coeFn_sub (F (φ n)) gL1, hF_ae (φ n)] with p hx_sub hx_toL1
    rw [hx_sub, Pi.sub_apply, hx_toL1, Real.norm_eq_abs]
    dsimp only [f]
    by_cases hp : p ∈ B
    · simp [hp]
    · simp [hp]
  have hcomp_lim : Tendsto (fun n ↦ ∫ p, (B.indicator (fun q ↦ |g (φ n) q.1 q.2 - gL1 q|) p +
      Bᶜ.indicator (fun q ↦ |gL1 q|) p)) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.1 hφ_tendsto).congr fun n ↦ by
      rw [Function.comp_apply, dist_eq_norm, L1.norm_eq_integral_norm]
      exact integral_congr_ae (hae n)
  have hnonneg_split : ∀ n,
      (∫ p in B, |g (φ n) p.1 p.2 - gL1 p|) ≤
      ∫ p, (B.indicator (fun q ↦ |g (φ n) q.1 q.2 - gL1 q|) p +
        Bᶜ.indicator (fun q ↦ |gL1 q|) p) := fun n ↦ by
    have hi1 : Integrable (B.indicator (fun q ↦ |g (φ n) q.1 q.2 - gL1 q|)) volume := by
      have heq : B.indicator (fun q ↦ |g (φ n) q.1 q.2 - gL1 q|) =
          fun q ↦ |f (φ n) q - B.indicator gL1 q| := by
        ext q; by_cases hq : q ∈ B <;> simp [f, hq]
      rw [heq]
      exact ((hf_int (φ n)).sub ((L1.integrable_coeFn gL1).indicator hB_meas)).abs
    have hi2 : Integrable (Bᶜ.indicator (fun q ↦ |gL1 q|)) volume :=
      (L1.integrable_coeFn gL1).abs.indicator hB_meas.compl
    rw [integral_add hi1 hi2, integral_indicator hB_meas]
    exact le_add_of_nonneg_right (integral_nonneg (μ := volume) fun q ↦
      Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) q)
  exact squeeze_zero (fun _ ↦ setIntegral_nonneg hB_meas fun _ _ ↦ abs_nonneg _)
    hnonneg_split hcomp_lim

end

end Papers.arxiv_2209_00100
