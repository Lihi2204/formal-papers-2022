module

public import Papers.arxiv_2205_12200.NonlinearBounded

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steklov-Regularized `C⁰` Shift Continuity of Small Kawahara Solutions

Steklov-average integration-by-parts estimate establishing uniform `C⁰` shift continuity of the
unique small bounded Kawahara solution `boundedKawaharaSolution α hα φ hφ` purely in terms of
`sup_s |φ(s + r₁) - φ(s + r₂)|`, without requiring `C¹`-closeness of `φ'`. This enables the
unconditional proof of Theorem 1.4 (`main4`, quasi-periodic solutions) in `Massera.lean` under the
exact hypothesis `φ ∈ C¹_b(ℝ)` with `‖φ‖_{C¹_b(ℝ)} ≤ ε` and continuous torus hull `Φ ∈ C(ℝ^k, ℝ)`,
following Roberto de A. Capistrano-Filho and Isadora Maria de Jesus, *Massera's theorems for a
higher order dispersive system* (`arXiv:2205.12200v1`, *Acta Applicandae Mathematicae* 185, 5
(2023)), proved under standard Lean axioms.

## Main declarations

* `boundedKawaharaSolution_shift_uniform_of_sup_close`: uniform `C⁰` shift continuity controlling
  `‖boundedKawaharaSolution α hα φ hφ r₁ - boundedKawaharaSolution α hα φ hφ r₂‖_{H²(I)}` solely
  by `sup_s |φ(s + r₁) - φ(s + r₂)|`.

## Source correspondence

* Section 3.2, Theorem 1.4 (`main.tex` L214–216, L620–661): analytical input proving that the
  continuous torus hull of `u` is continuous on
  the torus without extra `C¹` regularity on the forcing profile `Φ`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2205_12200

private lemma exists_duhamelDom_cutoff {α : ℝ} (hα : |α| < 1) {M : ℝ} (hM : 0 ≤ M)
    {η : ℝ} (hη : 0 < η) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (∫ τ in Set.Ioo (0 : ℝ) a, duhamelDom α hα M τ) < η ∧
      (∫ τ in Set.Ioi b, duhamelDom α hα M τ) < η := by
  let dom : ℝ → ℝ := duhamelDom α hα M
  have hdom_int : IntegrableOn dom (Set.Ioi 0) volume := integrableOn_duhamelDom hα M
  have hdom_nn : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ dom τ := fun τ _ ↦ by
    have h1 := kawaharaDuhamelSmoothingConst_pos hα
    dsimp only [dom]; rw [duhamelDom_def]; positivity
  have hdom_g : Integrable (fun τ : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator dom τ) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hdom_int
  have ha_tend : Tendsto (fun n : ℕ ↦ ∫ τ in Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)), dom τ)
      atTop (𝓝 0) := by
    have hpt : ∀ᵐ τ ∂volume, Tendsto (fun n : ℕ ↦
        (Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator dom τ) atTop (𝓝 0) := by
      refine Filter.Eventually.of_forall fun τ ↦ ?_
      by_cases hτ : 0 < τ
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / τ)
        have hN' : 1 / ((N : ℝ) + 1) < τ := by
          have h1 : 1 < (N : ℝ) * τ := (div_lt_iff₀ hτ).mp hN
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        filter_upwards [Filter.Ici_mem_atTop N] with n hn
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        have hnot : τ ∉ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) :=
          fun h ↦ not_lt.mpr (hle.trans hN'.le) h.2
        exact (Set.indicator_of_notMem hnot dom).symm
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hnot : τ ∉ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) := fun h ↦ hτ h.1
        exact (Set.indicator_of_notMem hnot dom).symm
    have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun τ ↦ (Set.Ioi (0 : ℝ)).indicator dom τ)
      (fun n ↦ ((integrable_indicator_iff measurableSet_Ioo).mpr
        (hdom_int.mono_set Set.Ioo_subset_Ioi_self)).aestronglyMeasurable)
      hdom_g
      (fun n ↦ Filter.Eventually.of_forall fun τ ↦ by
        by_cases h : τ ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.1, Real.norm_eq_abs,
            abs_of_nonneg (hdom_nn τ h.1)]
        · rw [Set.indicator_of_notMem h, norm_zero]
          by_cases h0 : τ ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem h0]; exact hdom_nn τ h0
          · rw [Set.indicator_of_notMem h0])
      hpt
    simpa [MeasureTheory.integral_indicator measurableSet_Ioo] using hlim
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ha_tend) η hη
  let a : ℝ := 1 / ((N₁ : ℝ) + 1)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_small : ∫ τ in Set.Ioo (0 : ℝ) a, dom τ < η := by
    have h := hN₁ N₁ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
      hdom_nn τ hτ.1)] at h
    exact h
  have hb_tend : Tendsto (fun n : ℕ ↦ ∫ τ in Set.Ioi ((n : ℝ) + 2), dom τ) atTop (𝓝 0) := by
    have hpt : ∀ᵐ τ ∂volume, Tendsto (fun n : ℕ ↦
        (Set.Ioi ((n : ℝ) + 2)).indicator dom τ) atTop (𝓝 0) := by
      refine Filter.Eventually.of_forall fun τ ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt τ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.Ici_mem_atTop N] with n hn
      have hnot : τ ∉ Set.Ioi ((n : ℝ) + 2) := fun h ↦ by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simp at h; linarith
      exact (Set.indicator_of_notMem hnot dom).symm
    have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun τ ↦ (Set.Ioi (0 : ℝ)).indicator dom τ)
      (fun n ↦ ((integrable_indicator_iff measurableSet_Ioi).mpr
        (hdom_int.mono_set (Set.Ioi_subset_Ioi (by positivity)))).aestronglyMeasurable)
      hdom_g
      (fun n ↦ Filter.Eventually.of_forall fun τ ↦ by
        by_cases h : τ ∈ Set.Ioi ((n : ℝ) + 2)
        · have h0 : τ ∈ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi (by positivity) h
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h0, Real.norm_eq_abs,
            abs_of_nonneg (hdom_nn τ h0)]
        · rw [Set.indicator_of_notMem h, norm_zero]
          by_cases h0 : τ ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem h0]; exact hdom_nn τ h0
          · rw [Set.indicator_of_notMem h0])
      hpt
    simpa [MeasureTheory.integral_indicator measurableSet_Ioi] using hlim
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hb_tend) η hη
  let b : ℝ := (N₂ : ℝ) + 2
  have hab : a < b := by
    have ha1 : a ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N₁]) (by positivity)
    dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) N₂]
  have hb_small : ∫ τ in Set.Ioi b, dom τ < η := by
    have h := hN₂ N₂ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦
      hdom_nn τ (ha_pos.trans (hab.trans hτ)))] at h
    exact h
  exact ⟨a, b, ha_pos, hab, ha_small, hb_small⟩

private lemma exists_steklov_approx_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ → E}
    (hK_contOn : ContinuousOn K (Set.Ioi 0)) {a b εK : ℝ}
    (ha_pos : 0 < a) (hab : a < b) (hεK_pos : 0 < εK) :
    ∃ (h B : ℝ) (Kh : ℝ → E),
      0 < h ∧ h ≤ 1 / 2 ∧ 0 ≤ B ∧
      (∀ τ ∈ Set.Icc a (b + 1), ‖K τ‖ ≤ B) ∧
      (∀ τ ∈ Set.Icc a b, ‖Kh τ‖ ≤ B) ∧
      (∀ τ ∈ Set.Icc a b, ‖K τ - Kh τ‖ ≤ εK) ∧
      (∀ τ ∈ Set.Icc a b, HasDerivAt Kh ((1 / h) • (K (τ + h) - K τ)) τ) := by
  have hK_uc : UniformContinuousOn K (Set.Icc a (b + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous <|
      hK_contOn.mono fun τ hτ ↦ ha_pos.trans_le hτ.1
  obtain ⟨h₀, hh₀_pos, hh₀⟩ := Metric.uniformContinuousOn_iff.mp hK_uc εK hεK_pos
  let h : ℝ := min (1 / 2) (h₀ / 2)
  have hh_pos : 0 < h := lt_min (by norm_num) (half_pos hh₀_pos)
  have hh_le_half : h ≤ 1 / 2 := min_le_left _ _
  have hh_lt : h < h₀ := (min_le_right _ _).trans_lt (half_lt_self hh₀_pos)
  let Kh : ℝ → E := fun τ ↦ (1 / h) • ∫ u in τ..(τ + h), K u
  have hK_int : ∀ c d : ℝ, a / 2 ≤ c → c ≤ b + 1 → a / 2 ≤ d → d ≤ b + 1 →
      IntervalIntegrable K volume c d := fun c d hc1 hc2 hd1 hd2 ↦
    (hK_contOn.mono fun τ hτ ↦
      (half_pos ha_pos).trans_le
        (Set.uIcc_subset_Icc ⟨hc1, hc2⟩ ⟨hd1, hd2⟩ hτ).1).intervalIntegrable
  obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hK_contOn.mono fun τ hτ ↦ ha_pos.trans_le hτ.1 : ContinuousOn K (Set.Icc a (b + 1)))
  let B : ℝ := max MK 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hK_bd : ∀ τ ∈ Set.Icc a (b + 1), ‖K τ‖ ≤ B :=
    fun τ hτ ↦ (hMK τ hτ).trans (le_max_left _ _)
  refine ⟨h, B, Kh, hh_pos, hh_le_half, hB_nn, hK_bd, ?_, ?_, ?_⟩
  · intro τ hτ
    dsimp only [Kh]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hh_pos)]
    have hbd : ‖∫ u in τ..(τ + h), K u‖ ≤ B * |(τ + h) - τ| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
        rw [Set.uIoc_of_le (by linarith : τ ≤ τ + h)] at hu
        exact hK_bd u ⟨hτ.1.trans hu.1.le, by linarith [hu.2, hτ.2, hh_le_half]⟩
    rw [add_sub_cancel_left, abs_of_pos hh_pos] at hbd
    calc (1 / h) * ‖∫ u in τ..(τ + h), K u‖ ≤ (1 / h) * (B * h) :=
          mul_le_mul_of_nonneg_left hbd (one_div_pos.mpr hh_pos).le
      _ = B := by field_simp [hh_pos.ne']
  · intro τ hτ
    have hK_eq : K τ = (1 / h) • ∫ _u in τ..(τ + h), K τ := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_smul,
        one_div_mul_cancel hh_pos.ne', one_smul]
    rw [hK_eq, ← smul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hK_int τ (τ + h) (by linarith [hτ.1]) (by linarith [hτ.2])
        (by linarith [hτ.1]) (by linarith [hτ.2, hh_le_half])),
      norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hh_pos)]
    have hbd : ‖∫ u in τ..(τ + h), (K τ - K u)‖ ≤ εK * |(τ + h) - τ| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
        rw [Set.uIoc_of_le (by linarith : τ ≤ τ + h)] at hu
        have hτ_mem : τ ∈ Set.Icc a (b + 1) := ⟨hτ.1, by linarith [hτ.2]⟩
        have hu_mem : u ∈ Set.Icc a (b + 1) :=
          ⟨hτ.1.trans hu.1.le, by linarith [hu.2, hτ.2, hh_le_half]⟩
        have hdist : dist τ u < h₀ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.1])]
          linarith [hu.2, hh_lt]
        have hKdist : dist (K τ) (K u) < εK := hh₀ τ hτ_mem u hu_mem hdist
        rw [dist_eq_norm] at hKdist
        exact hKdist.le
    rw [add_sub_cancel_left, abs_of_pos hh_pos] at hbd
    calc (1 / h) * ‖∫ u in τ..(τ + h), (K τ - K u)‖
        ≤ (1 / h) * (εK * h) := mul_le_mul_of_nonneg_left hbd (one_div_pos.mpr hh_pos).le
      _ = εK := by field_simp [hh_pos.ne']
  · intro τ hτ
    have hKh_ev : Kh =ᶠ[𝓝 τ] fun x ↦ (1 / h) • ((∫ u in a..(x + h), K u) - ∫ u in a..x, K u) := by
      have hopen : IsOpen (Set.Ioo (a / 2) (b + 1 / 2)) := isOpen_Ioo
      have hmem : τ ∈ Set.Ioo (a / 2) (b + 1 / 2) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      filter_upwards [hopen.mem_nhds hmem] with x hx
      have h1 : IntervalIntegrable K volume a x :=
        hK_int a x (by linarith) (by linarith) hx.1.le (by linarith [hx.2])
      have h2 : IntervalIntegrable K volume x (x + h) :=
        hK_int x (x + h) hx.1.le (by linarith [hx.2])
          (by linarith [hx.1]) (by linarith [hx.2, hh_le_half])
      dsimp only [Kh]
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      rw [← hadj, add_sub_cancel_left]
    have hd1 : HasDerivAt (fun x ↦ ∫ u in a..x, K u) (K τ) τ := by
      have hcont_at : ContinuousAt K τ :=
        hK_contOn.continuousAt (isOpen_Ioi.mem_nhds (ha_pos.trans_le hτ.1))
      exact intervalIntegral.integral_hasDerivAt_right
        (hK_int a τ (by linarith) (by linarith) (by linarith [hτ.1]) (by linarith [hτ.2]))
        (hK_contOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi τ (ha_pos.trans_le hτ.1))
        hcont_at
    have hd2 : HasDerivAt (fun x ↦ ∫ u in a..(x + h), K u) (K (τ + h)) τ := by
      have hpos : 0 < τ + h := by linarith [hτ.1]
      have hcont_at : ContinuousAt K (τ + h) :=
        hK_contOn.continuousAt (isOpen_Ioi.mem_nhds hpos)
      have hbase : HasDerivAt (fun y ↦ ∫ u in a..y, K u) (K (τ + h)) (τ + h) :=
        intervalIntegral.integral_hasDerivAt_right
          (hK_int a (τ + h) (by linarith) (by linarith)
            (by linarith [hτ.1]) (by linarith [hτ.2, hh_le_half]))
          (hK_contOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi (τ + h) hpos)
          hcont_at
      exact hbase.comp_add_const τ h
    exact ((hd2.sub hd1).const_smul (1 / h)).congr_of_eventuallyEq hKh_ev

private lemma ibp_steklov_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K Kh : ℝ → E} {a b h B δ : ℝ}
    (ha_pos : 0 < a) (hab : a < b) (hh_pos : 0 < h) (hh_le_half : h ≤ 1 / 2)
    (_hB_nn : 0 ≤ B) (hδ_nn : 0 ≤ δ)
    (hK_contOn : ContinuousOn K (Set.Ioi 0))
    (hK_bd : ∀ τ ∈ Set.Icc a (b + 1), ‖K τ‖ ≤ B)
    (hKh_bd : ∀ τ ∈ Set.Icc a b, ‖Kh τ‖ ≤ B)
    (hKh_deriv : ∀ τ ∈ Set.Icc a b, HasDerivAt Kh ((1 / h) • (K (τ + h) - K τ)) τ)
    (ψ : ContDiffBoundedOne) (hψ_sup : ∀ s : ℝ, |ψ s| ≤ δ) (t : ℝ) :
    ‖∫ τ in a..b, (deriv ψ (t - τ)) • Kh τ‖ ≤ δ * (2 * B + (2 * B / h) * (b - a)) := by
  have hKh_cont : ContinuousOn Kh (Set.Icc a b) :=
    fun τ hτ ↦ (hKh_deriv τ hτ).continuousAt.continuousWithinAt
  have hdψ_cont : Continuous (fun τ : ℝ ↦ deriv ψ (t - τ)) :=
    ψ.continuous_deriv.comp (continuous_const.sub continuous_id)
  have hK_cont_ab : ContinuousOn K (Set.Icc a b) :=
    hK_contOn.mono fun τ hτ ↦ ha_pos.trans_le hτ.1
  have h2_int : IntervalIntegrable (fun τ ↦ (deriv ψ (t - τ)) • Kh τ) volume a b :=
    (hdψ_cont.continuousOn.smul hKh_cont).intervalIntegrable_of_Icc hab.le
  let P : ℝ → E := fun τ ↦ (-ψ (t - τ)) • Kh τ
  let P' : ℝ → E := fun τ ↦
    (deriv ψ (t - τ)) • Kh τ + (-ψ (t - τ)) • ((1 / h) • (K (τ + h) - K τ))
  have hP_deriv : ∀ τ ∈ Set.uIcc a b, HasDerivAt P (P' τ) τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le hab.le] at hτ
    have hψd : HasDerivAt (fun x : ℝ ↦ -ψ (t - x)) (deriv ψ (t - τ)) τ := by
      have hsub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) τ := by
        simpa using (hasDerivAt_id τ).const_sub t
      have hcomp : HasDerivAt (fun x : ℝ ↦ ψ (t - x)) (deriv ψ (t - τ) * (-1)) τ := by
        have hd := ψ.hasDerivAt (t - τ)
        rw [← ψ.deriv_eq_derivBCF] at hd
        exact hd.comp τ hsub
      simpa using hcomp.fun_neg
    convert hψd.smul (hKh_deriv τ hτ) using 1
    exact add_comm _ _
  have hrem_int : IntervalIntegrable
      (fun τ ↦ (-ψ (t - τ)) • ((1 / h) • (K (τ + h) - K τ))) volume a b := by
    have hcont1 : ContinuousOn (fun τ : ℝ ↦ -ψ (t - τ)) (Set.Icc a b) :=
      (ψ.continuous.comp (continuous_const.sub continuous_id)).neg.continuousOn
    have hcont2 : ContinuousOn (fun τ : ℝ ↦ (1 / h) • (K (τ + h) - K τ)) (Set.Icc a b) :=
      continuousOn_const.smul
        ((hK_contOn.comp (continuous_id.add continuous_const).continuousOn
          fun τ hτ ↦ show 0 < τ + h by linarith [hτ.1]).sub hK_cont_ab)
    exact (hcont1.smul hcont2).intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (h2_int.add hrem_int)
  rw [intervalIntegral.integral_add h2_int hrem_int] at hftc
  have heq_main : ∫ τ in a..b, (deriv ψ (t - τ)) • Kh τ =
      (P b - P a) - ∫ τ in a..b, (-ψ (t - τ)) • ((1 / h) • (K (τ + h) - K τ)) :=
    eq_sub_of_add_eq hftc
  rw [heq_main]
  have hPb : ‖P b‖ ≤ δ * B := by
    dsimp [P]; rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul (hψ_sup (t - b)) (hKh_bd b ⟨hab.le, le_rfl⟩) (norm_nonneg _) hδ_nn
  have hPa : ‖P a‖ ≤ δ * B := by
    dsimp [P]; rw [norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_mul (hψ_sup (t - a)) (hKh_bd a ⟨le_rfl, hab.le⟩) (norm_nonneg _) hδ_nn
  have hrem : ‖∫ τ in a..b, (-ψ (t - τ)) • ((1 / h) • (K (τ + h) - K τ))‖ ≤
      δ * ((2 * B / h) * (b - a)) := by
    have hbd : ‖∫ τ in a..b, (-ψ (t - τ)) • ((1 / h) • (K (τ + h) - K τ))‖ ≤
        (δ * (2 * B / h)) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [Set.uIoc_of_le hab.le] at hτ
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hh_pos)]
        have hdK : ‖K (τ + h) - K τ‖ ≤ 2 * B :=
          (norm_sub_le _ _).trans <| by
            have h1 := hK_bd (τ + h) ⟨by linarith [hτ.1], by linarith [hτ.2, hh_le_half]⟩
            have h2 := hK_bd τ ⟨hτ.1.le, by linarith [hτ.2]⟩
            linarith
        have h2 : (1 / h) * ‖K (τ + h) - K τ‖ ≤ 2 * B / h := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hdK hh_pos.le
        exact mul_le_mul (hψ_sup (t - τ)) h2 (by positivity) hδ_nn
    rw [abs_of_pos (sub_pos.mpr hab)] at hbd
    exact hbd.trans_eq (by ring)
  have hPba : ‖P b - P a‖ ≤ δ * B + δ * B := (norm_sub_le (P b) (P a)).trans (add_le_add hPb hPa)
  have hall := (norm_sub_le (P b - P a) _).trans (add_le_add hPba hrem)
  exact hall.trans_eq (by ring)

private lemma exists_sup_bound_duhamel_deriv_term {α : ℝ} (hα : |α| < 1) {M : ℝ} (hM : 0 ≤ M)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ψ : ContDiffBoundedOne), ‖ψ‖ ≤ M →
      (∀ s : ℝ, |ψ s| ≤ δ) →
      ∀ t : ℝ, ‖∫ τ in Set.Ioi (0 : ℝ),
        kawaharaSemigroupH2Fun α hα τ
          ((deriv ψ (t - τ)) • valueHkL 2 (kawaharaLiftHk α 2))‖ ≤ η := by
  let v : L2Space := valueHkL 2 (kawaharaLiftHk α 2)
  let K : ℝ → HkSpace 2 := fun τ ↦ kawaharaSemigroupH2Fun α hα τ v
  have hK_contOn : ContinuousOn K (Set.Ioi 0) :=
    (continuousOn_kawaharaSemigroupH2Fun hα).comp
      (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ ⟨hτ, trivial⟩
  let dom : ℝ → ℝ := duhamelDom α hα ((M + 1) * ‖v‖)
  have hdom_int : IntegrableOn dom (Set.Ioi 0) volume := integrableOn_duhamelDom hα _
  obtain ⟨a, b, ha_pos, hab, ha_small, hb_small⟩ :=
    exists_duhamelDom_cutoff hα (M := (M + 1) * ‖v‖) (by positivity) (η := η / 6) (by positivity)
  let εK : ℝ := η / (3 * (M + 1) * (b - a))
  have hεK_pos : 0 < εK := by dsimp [εK]; positivity
  obtain ⟨h, B, Kh, hh_pos, hh_le_half, hB_nn, hK_bd, hKh_bd, hKh_approx, hKh_deriv⟩ :=
    exists_steklov_approx_of_continuousOn hK_contOn ha_pos hab hεK_pos
  let C_ibp : ℝ := 2 * B + (2 * B / h) * (b - a) + 1
  have hC_ibp_pos : 0 < C_ibp := by dsimp [C_ibp]; positivity
  refine ⟨η / (3 * C_ibp), by positivity, fun ψ hψ_norm hψ_sup t ↦ ?_⟩
  let F : ℝ → HkSpace 2 := fun τ ↦ kawaharaSemigroupH2Fun α hα τ ((deriv ψ (t - τ)) • v)
  have hF_eq : ∀ τ ∈ Set.Ioi (0 : ℝ), F τ = (deriv ψ (t - τ)) • K τ := fun τ hτ ↦ by
    dsimp only [F, K]
    rw [kawaharaSemigroupH2Fun_of_pos hα hτ, kawaharaSemigroupH2Fun_of_pos hα hτ, map_smul]
  have hF_norm : ∀ τ ∈ Set.Ioi (0 : ℝ), ‖F τ‖ ≤ dom τ := fun τ hτ ↦ by
    dsimp only [F]
    rw [kawaharaSemigroupH2Fun_of_pos hα hτ]
    have h1 := norm_kawaharaSemigroupH2_le_exp_kernel hα hτ ((deriv ψ (t - τ)) • v)
    have hd_le : |deriv ψ (t - τ)| ≤ M + 1 :=
      ((ψ.abs_deriv_le_norm (t - τ)).trans hψ_norm).trans (by linarith)
    have hsm : ‖(deriv ψ (t - τ)) • v‖ ≤ (M + 1) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hd_le (norm_nonneg v)
    have hker_nn : 0 ≤ kawaharaDuhamelSmoothingConst α hα *
        (Real.exp (-(kawaharaDecayRate α hα / 2) * τ) *
          Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)) :=
      mul_nonneg (kawaharaDuhamelSmoothingConst_pos hα).le (by positivity)
    calc ‖kawaharaSemigroupH2 α hα τ hτ ((deriv ψ (t - τ)) • v)‖
        ≤ kawaharaDuhamelSmoothingConst α hα *
            (Real.exp (-(kawaharaDecayRate α hα / 2) * τ) *
              Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)) * ‖(deriv ψ (t - τ)) • v‖ := h1
      _ ≤ kawaharaDuhamelSmoothingConst α hα *
            (Real.exp (-(kawaharaDecayRate α hα / 2) * τ) *
              Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)) * ((M + 1) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hsm hker_nn
      _ = dom τ := by dsimp only [dom]; rw [duhamelDom_def]; ring
  have hF_contOn : ContinuousOn F (Set.Ioi 0) :=
    (continuousOn_kawaharaSemigroupH2Fun hα).comp
      (continuous_id.prodMk ((ψ.continuous_deriv.comp (continuous_const.sub continuous_id)).smul
        continuous_const)).continuousOn fun τ hτ ↦ ⟨hτ, trivial⟩
  have hF_int : IntegrableOn F (Set.Ioi 0) volume :=
    hdom_int.mono' (hF_contOn.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ; exact hF_norm τ hτ)
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), F τ =
      (∫ τ in Set.Ioc (0 : ℝ) a, F τ) + (∫ τ in Set.Ioc a b, F τ) +
        ∫ τ in Set.Ioi b, F τ := by
    have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a :=
      (Set.Ioc_union_Ioi_eq_Ioi ha_pos.le).symm
    have hd1 : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioi a) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
    have hu2 : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab.le).symm
    have hd2 : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
    rw [hu1, setIntegral_union hd1 measurableSet_Ioi
      (hF_int.mono_set Set.Ioc_subset_Ioi_self)
      (hF_int.mono_set (Set.Ioi_subset_Ioi ha_pos.le)),
      hu2, setIntegral_union hd2 measurableSet_Ioi
      (hF_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha_pos.le)))
      (hF_int.mono_set (Set.Ioi_subset_Ioi (ha_pos.trans hab).le)), add_assoc]
  have hpiece1 : ‖∫ τ in Set.Ioc (0 : ℝ) a, F τ‖ ≤ η / 6 := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact ((norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hF_int.mono_set Set.Ioo_subset_Ioi_self).norm
        (hdom_int.mono_set Set.Ioo_subset_Ioi_self) measurableSet_Ioo
        fun τ hτ ↦ hF_norm τ hτ.1)).trans ha_small.le
  have hpiece3 : ‖∫ τ in Set.Ioi b, F τ‖ ≤ η / 6 :=
    ((norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hF_int.mono_set (Set.Ioi_subset_Ioi (ha_pos.trans hab).le)).norm
        (hdom_int.mono_set (Set.Ioi_subset_Ioi (ha_pos.trans hab).le)) measurableSet_Ioi
        fun τ hτ ↦ hF_norm τ (ha_pos.trans (hab.trans hτ)))).trans hb_small.le
  have hpiece2 : ‖∫ τ in Set.Ioc a b, F τ‖ ≤ 2 * η / 3 := by
    rw [← intervalIntegral.integral_of_le hab.le]
    have hcongr : ∫ τ in a..b, F τ = ∫ τ in a..b, (deriv ψ (t - τ)) • K τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le hab.le] at hτ; exact hF_eq τ (ha_pos.trans_le hτ.1)
    rw [hcongr]
    have hKh_cont : ContinuousOn Kh (Set.Icc a b) :=
      fun τ hτ ↦ (hKh_deriv τ hτ).continuousAt.continuousWithinAt
    have hdψ_cont : Continuous (fun τ : ℝ ↦ deriv ψ (t - τ)) :=
      ψ.continuous_deriv.comp (continuous_const.sub continuous_id)
    have hK_cont_ab : ContinuousOn K (Set.Icc a b) :=
      hK_contOn.mono fun τ hτ ↦ ha_pos.trans_le hτ.1
    have h1_int : IntervalIntegrable (fun τ ↦ (deriv ψ (t - τ)) • (K τ - Kh τ)) volume a b :=
      (hdψ_cont.continuousOn.smul (hK_cont_ab.sub hKh_cont)).intervalIntegrable_of_Icc hab.le
    have h2_int : IntervalIntegrable (fun τ ↦ (deriv ψ (t - τ)) • Kh τ) volume a b :=
      (hdψ_cont.continuousOn.smul hKh_cont).intervalIntegrable_of_Icc hab.le
    have hdecomp : ∫ τ in a..b, (deriv ψ (t - τ)) • K τ =
        (∫ τ in a..b, (deriv ψ (t - τ)) • (K τ - Kh τ)) +
          ∫ τ in a..b, (deriv ψ (t - τ)) • Kh τ := by
      rw [← intervalIntegral.integral_add h1_int h2_int]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [smul_sub, sub_add_cancel]
    have herr : ‖∫ τ in a..b, (deriv ψ (t - τ)) • (K τ - Kh τ)‖ ≤ η / 3 := by
      have hbd : ‖∫ τ in a..b, (deriv ψ (t - τ)) • (K τ - Kh τ)‖ ≤ ((M + 1) * εK) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
          rw [Set.uIoc_of_le hab.le] at hτ
          rw [norm_smul, Real.norm_eq_abs]
          have hd_le : |deriv ψ (t - τ)| ≤ M + 1 :=
            ((ψ.abs_deriv_le_norm (t - τ)).trans hψ_norm).trans (by linarith)
          exact mul_le_mul hd_le (hKh_approx τ ⟨hτ.1.le, hτ.2⟩) (norm_nonneg _) (by linarith)
      rw [abs_of_pos (sub_pos.mpr hab)] at hbd
      refine hbd.trans_eq ?_
      dsimp [εK]; field_simp [((by linarith : (0 : ℝ) < M + 1)).ne', (sub_pos.mpr hab).ne']
    have hibp : ‖∫ τ in a..b, (deriv ψ (t - τ)) • Kh τ‖ ≤ η / 3 := by
      have h1 := ibp_steklov_bound ha_pos hab hh_pos hh_le_half hB_nn (by positivity)
        hK_contOn hK_bd hKh_bd hKh_deriv ψ hψ_sup t
      have hle_C : 2 * B + (2 * B / h) * (b - a) ≤ C_ibp := by dsimp [C_ibp]; linarith
      calc ‖∫ τ in a..b, (deriv ψ (t - τ)) • Kh τ‖
          ≤ (η / (3 * C_ibp)) * (2 * B + (2 * B / h) * (b - a)) := h1
        _ ≤ (η / (3 * C_ibp)) * C_ibp := mul_le_mul_of_nonneg_left hle_C (by positivity)
        _ = η / 3 := by field_simp [hC_ibp_pos.ne']
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by linarith)
  change ‖∫ τ in Set.Ioi (0 : ℝ), F τ‖ ≤ η
  rw [hsplit]
  have htri : ‖(∫ τ in Set.Ioc (0 : ℝ) a, F τ) + (∫ τ in Set.Ioc a b, F τ) +
      ∫ τ in Set.Ioi b, F τ‖ ≤
      ‖∫ τ in Set.Ioc (0 : ℝ) a, F τ‖ + ‖∫ τ in Set.Ioc a b, F τ‖ +
        ‖∫ τ in Set.Ioi b, F τ‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Uniform `C⁰` shift-continuity of the unique small bounded Kawahara solution: for any forcing
`φ` with `‖φ‖ ≤ kawaharaSmallForcingEps α hα`, uniform closeness of `φ(· + r₁)` and `φ(· + r₂)`
in `C_b(ℝ)` (without controlling `φ'`) uniformly controls
`‖boundedKawaharaSolution α hα φ hφ r₁ - boundedKawaharaSolution α hα φ hφ r₂‖_{H²(I)}`. -/
theorem boundedKawaharaSolution_shift_uniform_of_sup_close {α : ℝ} (hα : |α| < 1)
    (φ : ContDiffBoundedOne) (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r₁ r₂ : ℝ,
      (∀ s : ℝ, |φ (s + r₁) - φ (s + r₂)| < δ) →
      ‖boundedKawaharaSolution α hα φ hφ r₁ - boundedKawaharaSolution α hα φ hφ r₂‖ < η := by
  intro η hη
  have hK := duhamelKernelConst_pos hα
  have hε := kawaharaSmallForcingEps_pos hα
  have hY := liftedYBoundConst_pos hα
  have hAB := liftedCoeffConst_nonneg α
  let C_sup : ℝ :=
    3 * (duhamelKernelConst α hα * Real.sqrt 2 *
        (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) * liftedCoeffConst α +
      duhamelKernelConst α hα * (2 * ‖kawaharaLiftProdDerivHk α 2‖)) +
    ‖kawaharaLiftHk α 2‖ + 1
  have hC_sup_pos : 0 < C_sup := by dsimp [C_sup]; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_sup_bound_duhamel_deriv_term hα (M := 2) (by norm_num)
    (η := η / 12) (by positivity)
  let δ : ℝ := min δ₁ (η / (2 * C_sup))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  refine ⟨δ, hδ_pos, fun r₁ r₂ hclose ↦ ?_⟩
  let φ₁ := φ.shift r₁
  let φ₂ := φ.shift r₂
  have hφ₁ : ‖φ₁‖ ≤ kawaharaSmallForcingEps α hα := by simpa [φ₁, φ.norm_shift] using hφ
  have hφ₂ : ‖φ₂‖ ≤ kawaharaSmallForcingEps α hα := by simpa [φ₂, φ.norm_shift] using hφ
  let ψ := φ₁ - φ₂
  have hψ_norm : ‖ψ‖ ≤ 2 := by
    have h1 := hφ₁.trans (kawaharaSmallForcingEps_le_one hα)
    have h2 := hφ₂.trans (kawaharaSmallForcingEps_le_one hα)
    exact (norm_sub_le φ₁ φ₂).trans (by linarith)
  have hψ_sup : ∀ s : ℝ, |ψ s| ≤ δ := fun s ↦ by
    change |φ₁ s - φ₂ s| ≤ δ
    simpa [φ₁, φ₂, ContDiffBoundedOne.shift_apply] using (hclose s).le
  have hψ_sup₁ : ∀ s : ℝ, |ψ s| ≤ δ₁ := fun s ↦ (hψ_sup s).trans (min_le_left _ _)
  let y₁ := boundedLiftedSolution α hα φ₁ hφ₁
  let y₂ := boundedLiftedSolution α hα φ₂ hφ₂
  have hy₁_fix : y₁ = duhamelOp α hα φ₁ y₁ := boundedLiftedSolution_eq_duhamelOp hα hφ₁
  have hy₂_fix : y₂ = duhamelOp α hα φ₂ y₂ := boundedLiftedSolution_eq_duhamelOp hα hφ₂
  have hy₁_n : ‖y₁‖ ≤ liftedYBoundConst α hα * kawaharaSmallForcingEps α hα :=
    boundedLiftedSolution_norm_le hα hφ₁
  have hy₂_n : ‖y₂‖ ≤ liftedYBoundConst α hα * kawaharaSmallForcingEps α hα :=
    boundedLiftedSolution_norm_le hα hφ₂
  have hy₁_big : ‖y₁‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) *
      kawaharaSmallForcingEps α hα :=
    hy₁_n.trans (mul_le_mul_of_nonneg_right (liftedYBoundConst_le_big hα) hε.le)
  have hy₂_big : ‖y₂‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) *
      kawaharaSmallForcingEps α hα :=
    hy₂_n.trans (mul_le_mul_of_nonneg_right (liftedYBoundConst_le_big hα) hε.le)
  have hpart1 : ‖duhamelOp α hα φ₁ y₁ - duhamelOp α hα φ₁ y₂‖ ≤ (2 / 3 : ℝ) * ‖y₁ - y₂‖ :=
    norm_duhamelOp_sub_le_on_bigBall hα hε le_rfl hφ₁ hy₁_big hy₂_big
  let g_deriv : ℝ →ᵇ L2Space :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun s ↦ (deriv ψ s) • valueHkL 2 (kawaharaLiftHk α 2))
      (ψ.continuous_deriv.smul continuous_const)
      (‖ψ‖ * ‖valueHkL 2 (kawaharaLiftHk α 2)‖) fun s ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (ψ.abs_deriv_le_norm s) (norm_nonneg _)
  let g_sup : ℝ →ᵇ L2Space := (liftedRhsBCF α φ₁ y₂ - liftedRhsBCF α φ₂ y₂) - g_deriv
  have hg_sup_le : ‖g_sup‖ ≤
      (Real.sqrt 2 * (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) *
          liftedCoeffConst α + 2 * ‖kawaharaLiftProdDerivHk α 2‖) * δ := by
    have hC : 0 ≤ (Real.sqrt 2 * (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) *
        liftedCoeffConst α + 2 * ‖kawaharaLiftProdDerivHk α 2‖) * δ := by positivity
    rw [BoundedContinuousFunction.norm_le hC]
    intro s
    have hdψ : deriv ⇑ψ s = deriv φ₁ s - deriv φ₂ s := by
      rw [← ψ.derivBCF_apply, ← φ₁.derivBCF_apply, ← φ₂.derivBCF_apply]; rfl
    have heq : g_sup s =
        -advectTerm ((liftedCoeffA α φ₁ - liftedCoeffA α φ₂) s) (y₂ s) -
          reactTerm ((liftedCoeffB α φ₁ - liftedCoeffB α φ₂) s) (y₂ s) -
          valueHkL 2 ((ψ s * (φ₁ s + φ₂ s)) • kawaharaLiftProdDerivHk α 2) := by
      change (liftedRhsBCF α φ₁ y₂ - liftedRhsBCF α φ₂ y₂) s -
          (deriv ψ s) • valueHkL 2 (kawaharaLiftHk α 2) = _
      rw [sub_apply, liftedRhsBCF_apply, liftedRhsBCF_apply, liftedRhs_apply, liftedRhs_apply,
        sub_apply, sub_apply, advectTerm_sub_left, reactTerm_sub_left, liftedForcingF_apply,
        liftedForcingF_apply, hdψ]
      have hsq : ψ s * (φ₁ s + φ₂ s) = φ₁ s ^ 2 - φ₂ s ^ 2 := by
        change (φ₁ s - φ₂ s) * (φ₁ s + φ₂ s) = _; ring
      rw [hsq, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul,
        sub_smul, sub_smul]
      abel
    rw [heq]
    have htri : ‖-advectTerm ((liftedCoeffA α φ₁ - liftedCoeffA α φ₂) s) (y₂ s) -
          reactTerm ((liftedCoeffB α φ₁ - liftedCoeffB α φ₂) s) (y₂ s) -
          valueHkL 2 ((ψ s * (φ₁ s + φ₂ s)) • kawaharaLiftProdDerivHk α 2)‖ ≤
        ‖advectTerm ((liftedCoeffA α φ₁ - liftedCoeffA α φ₂) s) (y₂ s)‖ +
          ‖reactTerm ((liftedCoeffB α φ₁ - liftedCoeffB α φ₂) s) (y₂ s)‖ +
          ‖valueHkL 2 ((ψ s * (φ₁ s + φ₂ s)) • kawaharaLiftProdDerivHk α 2)‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_neg]
    have hy₂s : ‖y₂ s‖ ≤ liftedYBoundConst α hα * kawaharaSmallForcingEps α hα :=
      (y₂.norm_coe_le_norm s).trans hy₂_n
    have ha_s : ‖(liftedCoeffA α φ₁ - liftedCoeffA α φ₂) s‖ ≤ ‖kawaharaLiftHk α 2‖ * δ := by
      rw [← liftedCoeffA_sub, liftedCoeffA_apply, norm_smul, Real.norm_eq_abs, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_left (hψ_sup s) (norm_nonneg _)
    have hb_s : ‖(liftedCoeffB α φ₁ - liftedCoeffB α φ₂) s‖ ≤ ‖kawaharaLiftDerivHk α 2‖ * δ := by
      rw [← liftedCoeffB_sub, liftedCoeffB_apply, norm_smul, Real.norm_eq_abs, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_left (hψ_sup s) (norm_nonneg _)
    have h1 : ‖advectTerm ((liftedCoeffA α φ₁ - liftedCoeffA α φ₂) s) (y₂ s)‖ ≤
        Real.sqrt 2 * (‖kawaharaLiftHk α 2‖ * δ) *
          (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) := by
      refine (norm_advectTerm_le _ _).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul ha_s hy₂s (norm_nonneg _) (mul_nonneg (norm_nonneg _) hδ_pos.le))
        (Real.sqrt_nonneg 2)
    have h2 : ‖reactTerm ((liftedCoeffB α φ₁ - liftedCoeffB α φ₂) s) (y₂ s)‖ ≤
        Real.sqrt 2 * (‖kawaharaLiftDerivHk α 2‖ * δ) *
          (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) := by
      refine (norm_reactTerm_le _ _).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hb_s hy₂s (norm_nonneg _) (mul_nonneg (norm_nonneg _) hδ_pos.le))
        (Real.sqrt_nonneg 2)
    have h3 : ‖valueHkL 2 ((ψ s * (φ₁ s + φ₂ s)) • kawaharaLiftProdDerivHk α 2)‖ ≤
        2 * ‖kawaharaLiftProdDerivHk α 2‖ * δ := by
      refine (norm_valueHkL_apply_le 2 _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hsum : |φ₁ s + φ₂ s| ≤ 2 := by
        have h1' := (φ₁.abs_apply_le_norm s).trans (hφ₁.trans (kawaharaSmallForcingEps_le_one hα))
        have h2' := (φ₂.abs_apply_le_norm s).trans (hφ₂.trans (kawaharaSmallForcingEps_le_one hα))
        exact (abs_add_le _ _).trans (by linarith)
      have hprod : |ψ s| * |φ₁ s + φ₂ s| ≤ δ * 2 :=
        mul_le_mul (hψ_sup s) hsum (abs_nonneg _) hδ_pos.le
      calc |ψ s| * |φ₁ s + φ₂ s| * ‖kawaharaLiftProdDerivHk α 2‖
          ≤ (δ * 2) * ‖kawaharaLiftProdDerivHk α 2‖ :=
            mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        _ = 2 * ‖kawaharaLiftProdDerivHk α 2‖ * δ := by ring
    rw [liftedCoeffConst_def]
    linarith
  have hg_deriv_le : ‖duhamelIntegralBCF α hα g_deriv‖ ≤ η / 12 := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro t
    rw [duhamelIntegralBCF_apply, duhamelIntegral_def]
    exact hδ₁ ψ hψ_norm hψ_sup₁ t
  have hpart2 : ‖duhamelOp α hα φ₁ y₂ - duhamelOp α hα φ₂ y₂‖ ≤
      duhamelKernelConst α hα *
        ((Real.sqrt 2 * (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) *
            liftedCoeffConst α + 2 * ‖kawaharaLiftProdDerivHk α 2‖) * δ) + η / 12 := by
    have hdeq : duhamelOp α hα φ₁ y₂ - duhamelOp α hα φ₂ y₂ =
        duhamelIntegralBCF α hα g_sup + duhamelIntegralBCF α hα g_deriv := by
      rw [duhamelOp_def, duhamelOp_def, duhamelIntegralBCF_sub]
      have hsub := duhamelIntegralBCF_sub hα (liftedRhsBCF α φ₁ y₂ - liftedRhsBCF α φ₂ y₂) g_deriv
      change duhamelIntegralBCF α hα _ = duhamelIntegralBCF α hα _ + duhamelIntegralBCF α hα _
      exact eq_add_of_sub_eq hsub
    rw [hdeq]
    have h1 :=
      (norm_duhamelIntegralBCF_le hα g_sup).trans (mul_le_mul_of_nonneg_left hg_sup_le hK.le)
    exact (norm_add_le _ _).trans (add_le_add h1 hg_deriv_le)
  have hy_diff : ‖y₁ - y₂‖ ≤
      3 * (duhamelKernelConst α hα * Real.sqrt 2 *
          (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) * liftedCoeffConst α +
        duhamelKernelConst α hα * (2 * ‖kawaharaLiftProdDerivHk α 2‖)) * δ + η / 4 := by
    have hsplit : y₁ - y₂ =
        (duhamelOp α hα φ₁ y₁ - duhamelOp α hα φ₁ y₂) +
          (duhamelOp α hα φ₁ y₂ - duhamelOp α hα φ₂ y₂) := by
      conv_lhs => rw [hy₁_fix, hy₂_fix]
      abel
    have hnorm : ‖y₁ - y₂‖ ≤
        ‖duhamelOp α hα φ₁ y₁ - duhamelOp α hα φ₁ y₂‖ +
          ‖duhamelOp α hα φ₁ y₂ - duhamelOp α hα φ₂ y₂‖ := by
      rw [hsplit]; exact norm_add_le _ _
    linarith
  have hu_at : boundedKawaharaSolution α hα φ hφ r₁ - boundedKawaharaSolution α hα φ hφ r₂ =
      (y₁ 0 - y₂ 0) + (liftedCoeffA α φ₁ 0 - liftedCoeffA α φ₂ 0) := by
    have h1 : boundedKawaharaSolution α hα φ hφ r₁ = boundedKawaharaSolution α hα φ₁ hφ₁ 0 := by
      have h := congrArg (fun u : SolutionSpace ↦ u 0) (boundedKawaharaSolution_shift hα φ hφ r₁)
      rw [solutionShift_apply, zero_add] at h
      exact h
    have h2 : boundedKawaharaSolution α hα φ hφ r₂ = boundedKawaharaSolution α hα φ₂ hφ₂ 0 := by
      have h := congrArg (fun u : SolutionSpace ↦ u 0) (boundedKawaharaSolution_shift hα φ hφ r₂)
      rw [solutionShift_apply, zero_add] at h
      exact h
    rw [h1, h2, boundedKawaharaSolution_def, boundedKawaharaSolution_def, lowerFromHomogeneous_def,
      lowerFromHomogeneous_def, add_apply, add_apply]
    abel
  rw [hu_at]
  have hy0 : ‖y₁ 0 - y₂ 0‖ ≤ ‖y₁ - y₂‖ := by simpa [sub_apply] using (y₁ - y₂).norm_coe_le_norm 0
  have ha0 : ‖liftedCoeffA α φ₁ 0 - liftedCoeffA α φ₂ 0‖ ≤ ‖kawaharaLiftHk α 2‖ * δ := by
    rw [← sub_apply, ← liftedCoeffA_sub, liftedCoeffA_apply, norm_smul, Real.norm_eq_abs, abs_neg,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (hψ_sup 0) (norm_nonneg _)
  have hδ_le : δ ≤ η / (2 * C_sup) := min_le_right _ _
  have hCδ : C_sup * δ ≤ η / 2 := by
    calc C_sup * δ ≤ C_sup * (η / (2 * C_sup)) := mul_le_mul_of_nonneg_left hδ_le hC_sup_pos.le
      _ = η / 2 := by field_simp [hC_sup_pos.ne']
  have hsum_le : ‖(y₁ 0 - y₂ 0) + (liftedCoeffA α φ₁ 0 - liftedCoeffA α φ₂ 0)‖ ≤
      C_sup * δ + η / 4 := by
    have htri := norm_add_le (y₁ 0 - y₂ 0) (liftedCoeffA α φ₁ 0 - liftedCoeffA α φ₂ 0)
    dsimp [C_sup]
    linarith
  linarith

end Papers.arxiv_2205_12200
