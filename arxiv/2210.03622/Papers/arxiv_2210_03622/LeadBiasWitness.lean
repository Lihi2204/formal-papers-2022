/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Lambardi di San Miniato,
   "Bias-reduced estimation of mean absolute deviation around the median", arXiv:2210.03622
   (v1), https://arxiv.org/abs/2210.03622, DOI: https://doi.org/10.2139/ssrn.4308385. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2210_03622.BiasReduction
public import Papers.arxiv_2210_03622.Defs
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.Statistics.Estimation.QuantileRegression.MedianAsymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2210_03622.LaplaceMedianMoments
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Joint Non-Vacuity Witness for Leading Expectation Bias and Variance Equivalence

This module proves that the repaired uniform-integrability conditions in
`Papers.«arxiv-2210.03622».linearModel_eq_leadbias`,
`Papers.«arxiv-2210.03622».linearModel_biasReducedMad_expectation_bias_reduced`, and
`Papers.«arxiv-2210.03622».linearModel_tendsto_mul_variance_pluginMad` are jointly satisfied
alongside all standing linear median-regression assumptions on an explicit two-dimensional
$\mathrm{Laplace}(0, 1)$ model (`exists_linearModel_leadbias_witness`).
-/

public section

namespace Papers.arxiv_2210_03622

open scoped Real InnerProductSpace NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory PaperLib

/-! ### Uniform integrability from uniform second-moment bounds -/

private lemma unifIntegrable_one_of_sq_integral_bdd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (f n))
    {B : ℝ} (_hB_nonneg : 0 ≤ B) (hB : ∀ n, Integrable (fun ω ↦ f n ω ^ 2) P)
    (hB_le : ∀ n, ∫ ω, f n ω ^ 2 ∂P ≤ B) :
    UnifIntegrable f 1 P := by
  refine MeasureTheory.unifIntegrable_of le_rfl ENNReal.one_ne_top
    (fun n ↦ (hmeas n).aestronglyMeasurable) fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_top_or_lt_top ε with rfl | hlt
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hlt.ne, ENNReal.ofReal_toReal_le⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + 1) / δ)
  let C : ℝ≥0 := ⟨(N : ℝ) + 1, by positivity⟩
  have hC_eq : (C : ℝ) = (N : ℝ) + 1 := rfl
  have hC_pos : (0 : ℝ) < (C : ℝ) := by rw [hC_eq]; positivity
  refine ⟨C, fun n ↦ ?_⟩
  let s : Set Ω := {ω | C ≤ ‖f n ω‖₊}
  have hs_meas : AEStronglyMeasurable (s.indicator (f n)) P :=
    ((hmeas n).indicator
      (measurableSet_le measurable_const (hmeas n).nnNorm)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hs_meas]
  have hpt : ∀ ω, ‖s.indicator (f n) ω‖ₑ ≤ ENNReal.ofReal (f n ω ^ 2 / (C : ℝ)) := by
    intro ω
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC_le : (C : ℝ) ≤ |f n ω| := by
        simpa [s, Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hω
      rw [le_div_iff₀ hC_pos, ← sq_abs]
      nlinarith [abs_nonneg (f n ω)]
    · rw [Set.indicator_of_notMem hω, eNorm_zero]
      exact bot_le
  have hsq_int : Integrable (fun ω ↦ f n ω ^ 2 / (C : ℝ)) P := (hB n).div_const (C : ℝ)
  have hlint_eq : (∫⁻ ω, ENNReal.ofReal (f n ω ^ 2 / (C : ℝ)) ∂P) =
      ENNReal.ofReal (∫ ω, f n ω ^ 2 / (C : ℝ) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hsq_int
      (Eventually.of_forall fun ω ↦ div_nonneg (sq_nonneg _) hC_pos.le)).symm
  have hint_le : ∫ ω, f n ω ^ 2 / (C : ℝ) ∂P ≤ δ := by
    rw [integral_div]
    have h1 : (∫ ω, f n ω ^ 2 ∂P) / (C : ℝ) ≤ B / (C : ℝ) :=
      div_le_div_of_nonneg_right (hB_le n) hC_pos.le
    have h2 : B / (C : ℝ) ≤ δ := by
      rw [div_le_iff₀ hC_pos, hC_eq]
      have hmul := (div_lt_iff₀ hδ_pos).mp hN
      linarith
    exact h1.trans h2
  calc ∫⁻ ω, ‖s.indicator (f n) ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2 / (C : ℝ)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ ω, f n ω ^ 2 / (C : ℝ) ∂P) := hlint_eq
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hint_le
    _ ≤ ε := hδ_le

/-! ### Block-wise fourth-moment bounds for 1D Laplace median deviations -/

private lemma l1Median1D_block_and_score_moment_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ}
    (hε_meas : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hlaw : ∀ i, HasLaw (ε i) (TauCeti.Probability.laplaceMeasure 0 1) P)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ (c : ℝ) (s : Finset ℕ),
        let Y : ℕ → Ω → ℝ := fun i ω ↦ c + γ * ε i ω
        let D : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (|Y i ω - l1Median1D s Y ω| - |Y i ω - c|)
        Measurable D ∧ Integrable (fun ω ↦ D ω ^ 4) P ∧ ∫ ω, D ω ^ 4 ∂P ≤ B) ∧
      (∀ s : Finset ℕ,
        let X : ℕ → Ω → ℝ := fun i ω ↦ (1 / 2 : ℝ) - if ε i ω ≤ 0 then (1 : ℝ) else 0
        Measurable (fun ω ↦ ∑ i ∈ s, X i ω) ∧
          Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ 4) P ∧
          ∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂P ≤ B * (s.card : ℝ) ^ 2) := by
  obtain ⟨C_med, hC_med_nn, hMed8⟩ :=
    integral_laplace_median_pow_eight_le hε_meas hindep hlaw
  let X : ℕ → Ω → ℝ := fun i ω ↦ (1 / 2 : ℝ) - if ε i ω ≤ 0 then (1 : ℝ) else 0
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    measurable_const.sub (Measurable.ite (measurableSet_le (hε_meas i) measurable_const)
      measurable_const measurable_const)
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun _ u ↦ (1 / 2 : ℝ) - if u ≤ 0 then (1 : ℝ) else 0)
      (fun _ ↦ measurable_const.sub
        (Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const))
  have hX_bd : ∀ i ω, X i ω ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := fun i ω ↦ by
    simp only [X, Set.mem_Icc]; split_ifs <;> constructor <;> linarith
  have hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    have hset : MeasurableSet {ω | ε i ω ≤ 0} := measurableSet_le (hε_meas i) measurable_const
    have hind : (fun ω ↦ if ε i ω ≤ 0 then (1 : ℝ) else 0) =
        Set.indicator {ω | ε i ω ≤ 0} (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    have hint_ind : Integrable (fun ω ↦ if ε i ω ≤ 0 then (1 : ℝ) else 0) P := by
      rw [hind]; exact (integrable_const (1 : ℝ)).indicator hset
    have hpi : P.real {ω | ε i ω ≤ 0} = 1 / 2 := by
      simp only [Measure.real_def]
      rw [show {ω | ε i ω ≤ 0} = ε i ⁻¹' Set.Iic 0 from rfl,
        ← Measure.map_apply (hε_meas i) measurableSet_Iic, (hlaw i).map_eq]
      have hval := TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le
        (μ := 0) (b := 1) one_pos le_rfl
      simpa [Measure.real_def] using hval
    simp only [X]
    rw [integral_sub (integrable_const _) hint_ind, integral_const, smul_eq_mul, probReal_univ,
      one_mul, hind, integral_indicator_const _ hset, smul_eq_mul, mul_one, hpi, sub_self]
  let C_X : ℝ := 80640 * Real.exp (((‖(1 / 2 : ℝ) - (-1 / 2 : ℝ)‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 / 2)
  have hC_X_nn : 0 ≤ C_X := by positivity
  have hS8_all : ∀ s : Finset ℕ,
      Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ 8) P ∧
        ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P ≤ C_X * (s.card : ℝ) ^ 4 :=
    integral_sum_pow_eight_le_of_mem_Icc hX_meas hX_indep hX_bd hX_mean
  let B : ℝ := max ((2 * γ) ^ 4 * ((1 / 2 : ℝ) * C_med + (1 / 2 : ℝ) * C_X)) (1 + C_X)
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_right _ _)
  have hB_left : (2 * γ) ^ 4 * ((1 / 2 : ℝ) * C_med + (1 / 2 : ℝ) * C_X) ≤ B :=
    le_max_left _ _
  have hB_right : 1 + C_X ≤ B := le_max_right _ _
  refine ⟨B, hB_nn, ?_, ?_⟩
  · intro c s
    dsimp only
    let Y : ℕ → Ω → ℝ := fun i ω ↦ c + γ * ε i ω
    let D : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (|Y i ω - l1Median1D s Y ω| - |Y i ω - c|)
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
      measurable_const.add ((hε_meas i).const_mul γ)
    have ht_meas : Measurable (l1Median1D s Y) := measurable_l1Median1D s hY_meas
    have hD_meas : Measurable D := Finset.measurable_sum s fun i _ ↦
      (continuous_abs.measurable.comp ((hY_meas i).sub ht_meas)).sub
        (continuous_abs.measurable.comp ((hY_meas i).sub measurable_const))
    refine ⟨hD_meas, ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      exact ⟨integrable_zero _ _ _, hB_nn⟩
    · have hm_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
      let M : Ω → ℝ := fun ω ↦ (l1Median1D s Y ω - c) / γ
      have hM_meas : Measurable M := (ht_meas.sub measurable_const).div_const γ
      have hM_mem : ∀ ω, ∃ j ∈ s, M ω = ε j ω := fun ω ↦ by
        obtain ⟨j, hj, hEq⟩ := l1Median1D_mem s hs Y ω
        refine ⟨j, hj, ?_⟩
        simp only [M, hEq, Y]
        field_simp [hγ.ne']
        ring
      have hM_min : ∀ (ω : Ω) (u : ℝ), ∑ i ∈ s, |ε i ω - M ω| ≤ ∑ i ∈ s, |ε i ω - u| := by
        intro ω u
        have hmin := l1Median1D_min s Y ω (c + γ * u)
        have h1 : ∑ i ∈ s, |Y i ω - l1Median1D s Y ω| = γ * ∑ i ∈ s, |ε i ω - M ω| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub : Y i ω - l1Median1D s Y ω = γ * (ε i ω - M ω) := by
            simp only [Y, M]
            field_simp [hγ.ne']
            ring
          rw [hsub, abs_mul, abs_of_pos hγ]
        have h2 : ∑ i ∈ s, |Y i ω - (c + γ * u)| = γ * ∑ i ∈ s, |ε i ω - u| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub : Y i ω - (c + γ * u) = γ * (ε i ω - u) := by simp only [Y]; ring
          rw [hsub, abs_mul, abs_of_pos hγ]
        rw [h1, h2] at hmin
        exact le_of_mul_le_mul_left hmin hγ
      have hM_lt : ∀ ω, 2 * (s.filter (fun i ↦ ε i ω < M ω)).card ≤ s.card := fun ω ↦
        median_card_lt_le_half s (fun i ↦ ε i ω) (M ω) (hM_min ω)
      have hM_gt : ∀ ω, 2 * (s.filter (fun i ↦ M ω < ε i ω)).card ≤ s.card := fun ω ↦
        median_card_gt_le_half s (fun i ↦ ε i ω) (M ω) (hM_min ω)
      obtain ⟨hintM8, hM8_le⟩ := hMed8 s hs M hM_meas hM_mem hM_lt hM_gt
      obtain ⟨hintS8, hS8_le⟩ := hS8_all s
      have hpt : ∀ ω, D ω ^ 4 ≤
          (2 * γ) ^ 4 * ((1 / 2 : ℝ) * ((s.card : ℝ) ^ 4 * M ω ^ 8) +
            (1 / 2 : ℝ) * ((s.card : ℝ)⁻¹ ^ 4 * (∑ i ∈ s, X i ω) ^ 8)) := fun ω ↦ by
        have hD_eq : |D ω| = γ * |∑ i ∈ s, (|ε i ω - M ω| - |ε i ω|)| := by
          have hsum : D ω = γ * ∑ i ∈ s, (|ε i ω - M ω| - |ε i ω|) := by
            dsimp only [D]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h1 : Y i ω - l1Median1D s Y ω = γ * (ε i ω - M ω) := by
              simp only [Y, M]
              field_simp [hγ.ne']
              ring
            have h2 : Y i ω - c = γ * ε i ω := by simp only [Y]; ring
            rw [h1, h2, abs_mul, abs_mul, abs_of_pos hγ]
            ring
          rw [hsum, abs_mul, abs_of_pos hγ]
        have hkn := abs_sum_abs_sub_median_le s (fun i ↦ ε i ω) 0 (M ω) (hM_lt ω) (hM_gt ω)
        simp only [sub_zero] at hkn
        have habs_le : |D ω| ≤ 2 * γ * |M ω| * |∑ i ∈ s, X i ω| := by
          calc |D ω| = γ * |∑ i ∈ s, (|ε i ω - M ω| - |ε i ω|)| := hD_eq
            _ ≤ γ * (2 * |M ω| * |∑ i ∈ s, X i ω|) :=
                mul_le_mul_of_nonneg_left hkn hγ.le
            _ = 2 * γ * |M ω| * |∑ i ∈ s, X i ω| := by ring
        have hpow4 : D ω ^ 4 ≤ (2 * γ) ^ 4 * (M ω ^ 4 * (∑ i ∈ s, X i ω) ^ 4) := by
          have h1 : |D ω| ^ 4 ≤ (2 * γ * |M ω| * |∑ i ∈ s, X i ω|) ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_le 4
          have hD4 : D ω ^ 4 = |D ω| ^ 4 := by
            calc D ω ^ 4 = (D ω ^ 2) ^ 2 := by ring
              _ = (|D ω| ^ 2) ^ 2 := by rw [sq_abs]
              _ = |D ω| ^ 4 := by ring
          have hM4 : M ω ^ 4 = |M ω| ^ 4 := by
            calc M ω ^ 4 = (M ω ^ 2) ^ 2 := by ring
              _ = (|M ω| ^ 2) ^ 2 := by rw [sq_abs]
              _ = |M ω| ^ 4 := by ring
          have hS4 : (∑ i ∈ s, X i ω) ^ 4 = |∑ i ∈ s, X i ω| ^ 4 := by
            calc (∑ i ∈ s, X i ω) ^ 4 = ((∑ i ∈ s, X i ω) ^ 2) ^ 2 := by ring
              _ = (|∑ i ∈ s, X i ω| ^ 2) ^ 2 := by rw [sq_abs]
              _ = |∑ i ∈ s, X i ω| ^ 4 := by ring
          rw [hD4, hM4, hS4]
          calc |D ω| ^ 4 ≤ (2 * γ * |M ω| * |∑ i ∈ s, X i ω|) ^ 4 := h1
            _ = (2 * γ) ^ 4 * (|M ω| ^ 4 * |∑ i ∈ s, X i ω| ^ 4) := by ring
        have hamgm : M ω ^ 4 * (∑ i ∈ s, X i ω) ^ 4 ≤
            (1 / 2 : ℝ) * ((s.card : ℝ) ^ 4 * M ω ^ 8) +
              (1 / 2 : ℝ) * ((s.card : ℝ)⁻¹ ^ 4 * (∑ i ∈ s, X i ω) ^ 8) := by
          let u : ℝ := (s.card : ℝ) ^ 2 * M ω ^ 4
          let v : ℝ := (s.card : ℝ)⁻¹ ^ 2 * (∑ i ∈ s, X i ω) ^ 4
          have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg _
          have huv : u * v = M ω ^ 4 * (∑ i ∈ s, X i ω) ^ 4 := by
            dsimp only [u, v]
            field_simp [hm_pos.ne']
          have hu2 : u ^ 2 = (s.card : ℝ) ^ 4 * M ω ^ 8 := by dsimp only [u]; ring
          have hv2 : v ^ 2 = (s.card : ℝ)⁻¹ ^ 4 * (∑ i ∈ s, X i ω) ^ 8 := by dsimp only [v]; ring
          linarith
        calc D ω ^ 4 ≤ (2 * γ) ^ 4 * (M ω ^ 4 * (∑ i ∈ s, X i ω) ^ 4) := hpow4
          _ ≤ (2 * γ) ^ 4 * ((1 / 2 : ℝ) * ((s.card : ℝ) ^ 4 * M ω ^ 8) +
                (1 / 2 : ℝ) * ((s.card : ℝ)⁻¹ ^ 4 * (∑ i ∈ s, X i ω) ^ 8)) :=
              mul_le_mul_of_nonneg_left hamgm (by positivity)
      have hint_rhs : Integrable (fun ω ↦
          (2 * γ) ^ 4 * ((1 / 2 : ℝ) * ((s.card : ℝ) ^ 4 * M ω ^ 8) +
            (1 / 2 : ℝ) * ((s.card : ℝ)⁻¹ ^ 4 * (∑ i ∈ s, X i ω) ^ 8))) P :=
        (((hintM8.const_mul _).const_mul _).add
          ((hintS8.const_mul _).const_mul _)).const_mul _
      have hintD4 : Integrable (fun ω ↦ D ω ^ 4) P := by
        refine hint_rhs.mono' (hD_meas.pow_const 4).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        have h4 : 0 ≤ D ω ^ 4 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg h4]
        exact hpt ω
      refine ⟨hintD4, ?_⟩
      have hmono := integral_mono hintD4 hint_rhs hpt
      have hrhs : ∫ ω, (2 * γ) ^ 4 * ((1 / 2 : ℝ) * ((s.card : ℝ) ^ 4 * M ω ^ 8) +
            (1 / 2 : ℝ) * ((s.card : ℝ)⁻¹ ^ 4 * (∑ i ∈ s, X i ω) ^ 8)) ∂P =
          (2 * γ) ^ 4 * ((1 / 2 : ℝ) * ((s.card : ℝ) ^ 4 * ∫ ω, M ω ^ 8 ∂P) +
            (1 / 2 : ℝ) * ((s.card : ℝ)⁻¹ ^ 4 * ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P)) := by
        rw [integral_const_mul, integral_add
          ((hintM8.const_mul _).const_mul _) ((hintS8.const_mul _).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      have hterm2 : (s.card : ℝ)⁻¹ ^ 4 * ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P ≤ C_X := by
        calc (s.card : ℝ)⁻¹ ^ 4 * ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P
            ≤ (s.card : ℝ)⁻¹ ^ 4 * (C_X * (s.card : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_left hS8_le (by positivity)
          _ = C_X := by field_simp [hm_pos.ne']
      rw [hrhs] at hmono
      have hcomb : (2 * γ) ^ 4 * ((1 / 2 : ℝ) * ((s.card : ℝ) ^ 4 * ∫ ω, M ω ^ 8 ∂P) +
            (1 / 2 : ℝ) * ((s.card : ℝ)⁻¹ ^ 4 * ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P)) ≤
          (2 * γ) ^ 4 * ((1 / 2 : ℝ) * C_med + (1 / 2 : ℝ) * C_X) := by
        gcongr
      exact (hmono.trans hcomb).trans hB_left
  · intro s
    dsimp only
    have hS_meas : Measurable (fun ω ↦ ∑ i ∈ s, X i ω) :=
      Finset.measurable_sum s fun i _ ↦ hX_meas i
    refine ⟨hS_meas, ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero, Finset.card_empty, CharP.cast_eq_zero, mul_zero]
      exact ⟨integrable_zero _ _ _, le_rfl⟩
    · have hm_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
      obtain ⟨hintS8, hS8_le⟩ := hS8_all s
      have hpt : ∀ ω, (∑ i ∈ s, X i ω) ^ 4 ≤
          (s.card : ℝ) ^ 2 + (s.card : ℝ)⁻¹ ^ 2 * (∑ i ∈ s, X i ω) ^ 8 := fun ω ↦ by
        let t : ℝ := (∑ i ∈ s, X i ω) / Real.sqrt (s.card : ℝ)
        have ht4 : t ^ 4 ≤ 1 + t ^ 8 := by nlinarith [sq_nonneg (t ^ 4 - 1 / 2)]
        have hmul := mul_le_mul_of_nonneg_left ht4 (sq_nonneg (s.card : ℝ))
        have hsq : Real.sqrt (s.card : ℝ) ^ 2 = (s.card : ℝ) := Real.sq_sqrt hm_pos.le
        have hlhs : (s.card : ℝ) ^ 2 * t ^ 4 = (∑ i ∈ s, X i ω) ^ 4 := by
          dsimp only [t]
          rw [div_pow, show Real.sqrt (s.card : ℝ) ^ 4 = (Real.sqrt (s.card : ℝ) ^ 2) ^ 2 by ring,
            hsq]
          field_simp [hm_pos.ne']
        have hrhs : (s.card : ℝ) ^ 2 * (1 + t ^ 8) =
            (s.card : ℝ) ^ 2 + (s.card : ℝ)⁻¹ ^ 2 * (∑ i ∈ s, X i ω) ^ 8 := by
          dsimp only [t]
          rw [div_pow, show Real.sqrt (s.card : ℝ) ^ 8 = (Real.sqrt (s.card : ℝ) ^ 2) ^ 4 by ring,
            hsq]
          field_simp [hm_pos.ne']
        linarith
      have hint_rhs : Integrable (fun ω ↦
          (s.card : ℝ) ^ 2 + (s.card : ℝ)⁻¹ ^ 2 * (∑ i ∈ s, X i ω) ^ 8) P :=
        (integrable_const _).add (hintS8.const_mul _)
      have hintS4 : Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ 4) P := by
        refine hint_rhs.mono' (hS_meas.pow_const 4).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hpt ω
      refine ⟨hintS4, ?_⟩
      have hmono := integral_mono hintS4 hint_rhs hpt
      have hrhs : ∫ ω, ((s.card : ℝ) ^ 2 + (s.card : ℝ)⁻¹ ^ 2 * (∑ i ∈ s, X i ω) ^ 8) ∂P =
          (s.card : ℝ) ^ 2 + (s.card : ℝ)⁻¹ ^ 2 * ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P := by
        rw [integral_add (integrable_const _) (hintS8.const_mul _),
          integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
      have hterm2 : (s.card : ℝ)⁻¹ ^ 2 * ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P ≤
          C_X * (s.card : ℝ) ^ 2 := by
        calc (s.card : ℝ)⁻¹ ^ 2 * ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P
            ≤ (s.card : ℝ)⁻¹ ^ 2 * (C_X * (s.card : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_left hS8_le (by positivity)
          _ = C_X * (s.card : ℝ) ^ 2 := by field_simp [hm_pos.ne']
      rw [hrhs] at hmono
      calc ∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂P
          ≤ (s.card : ℝ) ^ 2 + (s.card : ℝ)⁻¹ ^ 2 * ∫ ω, (∑ i ∈ s, X i ω) ^ 8 ∂P := hmono
        _ ≤ (s.card : ℝ) ^ 2 + C_X * (s.card : ℝ) ^ 2 := add_le_add_right hterm2 _
        _ = (1 + C_X) * (s.card : ℝ) ^ 2 := by ring
        _ ≤ B * (s.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hB_right (sq_nonneg _)

/-! ### Derivative at zero of the standard Laplace CDF -/

private lemma hasDerivAt_laplace_cdf_zero :
    HasDerivAt (fun s : ℝ ↦ (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iic s))
      (1 / 2) 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have heq : (fun s : ℝ ↦ (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iic s)) =
      fun s ↦ if s ≤ 0 then Real.exp s / 2 else 1 - Real.exp (-s) / 2 := by
    ext s
    by_cases hs : s ≤ 0
    · simp only [hs, ↓reduceIte]
      simpa using TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le
        (μ := 0) (b := 1) one_pos hs
    · push Not at hs
      simp only [not_le_of_gt hs, ↓reduceIte]
      have hcompl : Set.Ioi s = (Set.Iic s)ᶜ := by ext x; simp
      have h1 : (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iic s) =
          1 - (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Ioi s) := by
        rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic]
        ring
      rw [h1, TauCeti.Probability.measureReal_Ioi_laplaceMeasure one_pos hs.le]
      simp
  rw [heq, hasDerivAt_iff_tendsto_slope]
  have hleft : Tendsto (fun s : ℝ ↦ (Real.exp s / 2 - 1 / 2) / s) (𝓝[<] 0) (𝓝 (1 / 2)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp s / 2) (1 / 2) 0 := by
      simpa using (Real.hasDerivAt_exp (0 : ℝ)).div_const 2
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ)
        (show Set.Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ hx ↦ ne_of_lt hx))
    refine h0.congr fun s ↦ ?_
    simp [slope_def_field]
  have hright : Tendsto (fun s : ℝ ↦ ((1 - Real.exp (-s) / 2) - 1 / 2) / s)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s) / 2) (1 / 2) 0 := by
      have hexp0 : HasDerivAt Real.exp 1 (-(0 : ℝ)) := by
        simpa using Real.hasDerivAt_exp (0 : ℝ)
      have h1 := (hexp0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).div_const 2
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
      convert h2 using 1
      · rfl
      · norm_num
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ)
        (show Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ hx ↦ ne_of_gt hx))
    refine h0.congr fun s ↦ ?_
    simp only [slope_def_field, neg_zero, Real.exp_zero]
    ring
  rw [show (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by rw [← Set.Iio_union_Ioi, nhdsWithin_union]]
  refine Tendsto.sup ?_ ?_
  · refine hleft.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp [slope_def_field, hs.le]
  · refine hright.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [slope_def_field, not_le_of_gt hs]

/-! ### Joint non-vacuity witness for leading bias and variance equivalence -/

/-- Non-degenerate joint-satisfiability witness on `Ω = ℕ → ℝ` with i.i.d. `Laplace(0, 1)` errors,
`p = 2`, `γ = 2 ≠ 1`, `β = (1, -1) ≠ 0`, `f0 = 1 / 2`, `v = 1`, `D₀ = I₂`, and an explicit
measurable global `ℓ₁`-minimizer `βHat` verifying both repaired Vitali uniform-integrability
hypotheses `hUI` (`linearModel_eq_leadbias`,
`linearModel_biasReducedMad_expectation_bias_reduced`) and `hUI_sq`
(`linearModel_tendsto_mul_variance_pluginMad`) as well as all three theorem conclusions. -/
theorem exists_linearModel_leadbias_witness :
    let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
    let _ : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (β : EuclideanSpace ℝ (Fin 2))
      (D₀ : Matrix (Fin 2) (Fin 2) ℝ) (γ f0 v : ℝ)
      (βHat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2)),
      0 < γ ∧ γ ≠ 1 ∧ β ≠ 0 ∧ 0 < f0 ∧ 0 < v ∧ D₀.PosDef ∧
      (∀ i, Measurable (ε i)) ∧
      iIndepFun ε P ∧
      (∀ i, IdentDistrib (ε i) (ε 0) P P) ∧
      P.real {ω | ε 0 ω ≤ 0} = 1 / 2 ∧
      Integrable (ε 0) P ∧
      (∫ ω, |ε 0 ω| ∂P = 1) ∧
      MemLp (fun ω ↦ |ε 0 ω|) 2 P ∧
      variance (fun ω ↦ |ε 0 ω|) P = v ∧
      HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0 ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
        atTop (𝓝 D₀) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η) ∧
      (∀ n, Measurable (βHat n)) ∧
      (∀ n ω b,
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
          ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|) ∧
      UnifIntegrable (fun n ω ↦
        ((pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
            oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) +
          γ * ((scaledScoreQuadForm n x ε D₀ γ f0 ω / (n : ℝ)) / (4 * f0))) /
            (n : ℝ) ^ (-1 : ℝ)) 1 P ∧
      UnifIntegrable (fun (n : ℕ) ω ↦
        (Real.sqrt (n : ℝ) *
          (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
            oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω)) ^ 2) 1 P ∧
      IsLittleOReal (-1) (fun n ↦
        (∫ ω, pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω ∂P) -
          (1 - biasCorrection 2 n f0) * γ) ∧
      IsLittleOReal (-1) (fun n ↦
        (∫ ω, biasReducedMad 2 n f0
          (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω) ∂P) - γ) ∧
      (Tendsto (fun n : ℕ ↦
          (n : ℝ) * variance (pluginMad n x
            (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n)) P) atTop (𝓝 (γ ^ 2 * v)) ∧
        Tendsto (fun n : ℕ ↦
          (n : ℝ) * variance (fun ω ↦
            pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω / γ) P)
          atTop (𝓝 v)) := by
  let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sqrt 2, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 2]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ if Even i then e0 else e1
  let β : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1]
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ⟪x i, β⟫_ℝ + 2 * ε i ω
  let t0 : ℕ → (ℕ → ℝ) → ℝ := fun n ↦ l1Median1D ((Finset.range n).filter Even) Y
  let t1 : ℕ → (ℕ → ℝ) → ℝ := fun n ↦ l1Median1D ((Finset.range n).filter fun i ↦ ¬ Even i) Y
  let βHat : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t0 n ω / Real.sqrt 2, t1 n ω / Real.sqrt 2]
  have hγ : (0 : ℝ) < 2 := by norm_num
  have hγ_ne : (2 : ℝ) ≠ 1 := by norm_num
  have hβ_ne : β ≠ 0 := by
    intro h
    have h0 : β 0 = 0 := by rw [h]; rfl
    simp [β] at h0
  have hf0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hv : (0 : ℝ) < 1 := by norm_num
  have hD₀_pos : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hε_meas : ∀ i, Measurable (ε i) := fun i ↦ measurable_pi_apply i
  have hindep : iIndepFun ε P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ i, HasLaw (ε i) μ P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i⟩
  have hident : ∀ i, IdentDistrib (ε i) (ε 0) P P := fun i ↦
    ⟨(hε_meas i).aemeasurable, (hε_meas 0).aemeasurable,
      (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
  have hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2 := by
    rw [Measure.real_def,
      show {ω : ℕ → ℝ | ε 0 ω ≤ 0} = ε 0 ⁻¹' Set.Iic 0 from rfl,
      ← Measure.map_apply (hε_meas 0) measurableSet_Iic, (hlaw 0).map_eq]
    exact laplace_mad_error_properties.1
  have hint0 : Integrable (ε 0) P := by
    have habs : Integrable (fun ω ↦ |ε 0 ω|) P := by
      have h1 : Integrable (fun y : ℝ ↦ |y|) (P.map (ε 0)) := by
        rw [(hlaw 0).map_eq]
        simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 1
      exact (integrable_map_measure continuous_abs.aestronglyMeasurable
        (hε_meas 0).aemeasurable).mp h1
    exact habs.mono' (hε_meas 0).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs])
  have hmean : ∫ ω, |ε 0 ω| ∂P = 1 := by
    have h1 : ∫ ω, |ε 0 ω| ∂P = ∫ y, |y| ∂(P.map (ε 0)) :=
      (integral_map (hε_meas 0).aemeasurable continuous_abs.aestronglyMeasurable).symm
    rw [h1, (hlaw 0).map_eq]
    exact laplace_mad_error_properties.2.1
  have hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P := by
    rw [memLp_two_iff_integrable_sq
      (by fun_prop : AEStronglyMeasurable (fun ω ↦ |ε 0 ω|) P)]
    have hint_μ : Integrable (fun y : ℝ ↦ |y| ^ 2) (P.map (ε 0)) := by
      rw [(hlaw 0).map_eq]
      simpa using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 2
    exact (integrable_map_measure hint_μ.aestronglyMeasurable
      (hε_meas 0).aemeasurable).mp hint_μ
  have hvar : variance (fun ω ↦ |ε 0 ω|) P = 1 := by
    have h1 : variance (fun ω ↦ |ε 0 ω|) P = variance (fun y : ℝ ↦ |y|) (P.map (ε 0)) :=
      (variance_map continuous_abs.aemeasurable (hε_meas 0).aemeasurable).symm
    rw [h1, (hlaw 0).map_eq]
    exact laplace_mad_error_properties.2.2.2
  have hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) (1 / 2) 0 := by
    have heq : (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) = fun s ↦ μ.real (Set.Iic s) := by
      ext s
      rw [Measure.real_def, Measure.real_def,
        show {ω : ℕ → ℝ | ε 0 ω ≤ s} = ε 0 ⁻¹' Set.Iic s from rfl,
        ← Measure.map_apply (hε_meas 0) measurableSet_Iic, (hlaw 0).map_eq]
    rw [heq]
    exact hasDerivAt_laplace_cdf_zero
  have hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    have hdiag0 : ∀ n : ℕ,
        ((∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 0 0) =
          (n : ℝ) + (if Odd n then 1 else 0) := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Matrix.add_apply, ih]
        by_cases hk : Even k
        · have hodd : Odd (k + 1) := hk.add_one
          have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
          simp [x, e0, hk, hodd, hnot, Matrix.vecMulVec_apply]; ring
        · have hev : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
          have hodd : Odd k := Nat.not_even_iff_odd.mp hk
          have hnot : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
          simp [x, e1, hk, hodd, hnot, Matrix.vecMulVec_apply]
    have hdiag1 : ∀ n : ℕ,
        ((∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 1 1) =
          (n : ℝ) - (if Odd n then 1 else 0) := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Matrix.add_apply, ih]
        by_cases hk : Even k
        · have hodd : Odd (k + 1) := hk.add_one
          have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
          simp [x, e0, hk, hodd, hnot, Matrix.vecMulVec_apply]
        · have hev : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
          have hodd : Odd k := Nat.not_even_iff_odd.mp hk
          have hnot : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
          simp [x, e1, hk, hodd, hnot, Matrix.vecMulVec_apply]; ring
    have hoff : ∀ n : ℕ, ∀ a' b' : Fin 2, a' ≠ b' →
        ((∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) a' b') = 0 := by
      intro n a' b' hab
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases a' <;> fin_cases b' <;> simp [x, e0, e1, Matrix.vecMulVec_apply] at hab ⊢ <;>
        split_ifs <;> simp
    have hinv_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    fin_cases a <;> fin_cases b
    · have hfn : ∀ᶠ n : ℕ in atTop,
          (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 0 0) =
            1 + (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Matrix.smul_apply, smul_eq_mul, hdiag0 n]
        field_simp [hn0]
      refine Tendsto.congr' (hfn.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun n : ℕ ↦ (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> simp [Nat.cast_nonneg]) hinv_zero
      simpa using tendsto_const_nhds.add h1
    · change Tendsto (fun n : ℕ ↦
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 0 1)
        atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1))
      simp only [Matrix.smul_apply, smul_eq_mul, hoff _ 0 1 (by decide), mul_zero,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact tendsto_const_nhds
    · change Tendsto (fun n : ℕ ↦
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 1 0)
        atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0))
      simp only [Matrix.smul_apply, smul_eq_mul, hoff _ 1 0 (by decide), mul_zero,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact tendsto_const_nhds
    · have hfn : ∀ᶠ n : ℕ in atTop,
          (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 1 1) =
            1 - (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Matrix.smul_apply, smul_eq_mul, hdiag1 n]
        field_simp [hn0]
      refine Tendsto.congr' (hfn.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun n : ℕ ↦ (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> simp [Nat.cast_nonneg]) hinv_zero
      simpa using tendsto_const_nhds.sub h1
  have hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η := by
    intro η hη
    have hnorm : ∀ i, ‖x i‖ = Real.sqrt 2 := fun i ↦ by
      have hsq : ‖x i‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [x, Fin.sum_univ_two, Real.norm_eq_abs]
        split_ifs <;> simp [e0, e1]
      nlinarith [norm_nonneg (x i), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg 2]
    have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul (Real.sqrt 2)
    filter_upwards [(tendsto_order.mp hlim).2 η hη] with n hn i _
    rw [hnorm i]
    exact hn.le
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    measurable_const.add ((hε_meas i).const_mul 2)
  have hβHat_meas : ∀ n, Measurable (βHat n) := fun n ↦ by
    have ht0 : Measurable (t0 n) := measurable_l1Median1D _ hY_meas
    have ht1 : Measurable (t1 n) := measurable_l1Median1D _ hY_meas
    have hvec : Measurable (fun ω ↦ ![t0 n ω / Real.sqrt 2, t1 n ω / Real.sqrt 2]) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      fin_cases j
      · exact ht0.div_const _
      · exact ht1.div_const _
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp hvec
  have hinner_even : ∀ i, Even i → ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪x i, v⟫_ℝ = Real.sqrt 2 * v 0 := by
    intro i hi v
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, e0, hi, dotProduct, Fin.sum_univ_two, mul_comm]
  have hinner_odd : ∀ i, ¬ Even i → ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪x i, v⟫_ℝ = Real.sqrt 2 * v 1 := by
    intro i hi v
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, e1, hi, dotProduct, Fin.sum_univ_two, mul_comm]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + 2 * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + 2 * ε i ω - ⟪x i, b⟫_ℝ| := by
    intro n ω b
    have hdecomp : ∀ v : EuclideanSpace ℝ (Fin 2),
        ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, v⟫_ℝ| =
          (∑ i ∈ (Finset.range n).filter Even, |Y i ω - Real.sqrt 2 * v 0|) +
            (∑ i ∈ (Finset.range n).filter (fun i ↦ ¬ Even i), |Y i ω - Real.sqrt 2 * v 1|) := by
      intro v
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) Even]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hinner_even i (Finset.mem_filter.mp hi).2 v]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hinner_odd i (Finset.mem_filter.mp hi).2 v]
    change ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
      ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, b⟫_ℝ|
    rw [hdecomp (βHat n ω), hdecomp b]
    have h0 : Real.sqrt 2 * (βHat n ω 0) = t0 n ω := by
      simp [βHat, mul_div_cancel₀ _ hsqrt2_ne]
    have h1 : Real.sqrt 2 * (βHat n ω 1) = t1 n ω := by
      simp [βHat, mul_div_cancel₀ _ hsqrt2_ne]
    rw [h0, h1]
    exact add_le_add (l1Median1D_min _ Y ω _) (l1Median1D_min _ Y ω _)
  obtain ⟨B, hB_nn, hBlock, hScore⟩ :=
    l1Median1D_block_and_score_moment_bounds hε_meas hindep hlaw hγ
  have hY0_even : ∀ i, Even i → Y i = fun ω ↦ Real.sqrt 2 + 2 * ε i ω := fun i hi ↦ by
    ext ω
    have hinner : ⟪x i, β⟫_ℝ = Real.sqrt 2 := by
      rw [hinner_even i hi β]
      simp [β]
    simp [Y, hinner]
  have hY0_odd : ∀ i, ¬ Even i → Y i = fun ω ↦ -Real.sqrt 2 + 2 * ε i ω := fun i hi ↦ by
    ext ω
    have hinner : ⟪x i, β⟫_ℝ = -Real.sqrt 2 := by
      rw [hinner_odd i hi β]
      simp [β]
    simp [Y, hinner]
  let D0 : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
    ∑ i ∈ (Finset.range n).filter Even,
      (|(Real.sqrt 2 + 2 * ε i ω) -
          l1Median1D ((Finset.range n).filter Even) (fun j ω' ↦ Real.sqrt 2 + 2 * ε j ω') ω| -
        |(Real.sqrt 2 + 2 * ε i ω) - Real.sqrt 2|)
  let D1 : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
    ∑ i ∈ (Finset.range n).filter (fun i ↦ ¬ Even i),
      (|(-Real.sqrt 2 + 2 * ε i ω) -
          l1Median1D ((Finset.range n).filter (fun i ↦ ¬ Even i))
            (fun j ω' ↦ -Real.sqrt 2 + 2 * ε j ω') ω| -
        |(-Real.sqrt 2 + 2 * ε i ω) - (-Real.sqrt 2)|)
  have hD0_bd : ∀ n, Measurable (D0 n) ∧ Integrable (fun ω ↦ D0 n ω ^ 4) P ∧
      ∫ ω, D0 n ω ^ 4 ∂P ≤ B := fun n ↦ hBlock (Real.sqrt 2) ((Finset.range n).filter Even)
  have hD1_bd : ∀ n, Measurable (D1 n) ∧ Integrable (fun ω ↦ D1 n ω ^ 4) P ∧
      ∫ ω, D1 n ω ^ 4 ∂P ≤ B := fun n ↦
    hBlock (-Real.sqrt 2) ((Finset.range n).filter fun i ↦ ¬ Even i)
  have hdiff_eq : ∀ (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → ℝ),
      pluginMad n x Y (βHat n) ω - oracleMad n x Y β ω =
        (n : ℝ)⁻¹ * (D0 n ω + D1 n ω) := by
    intro n _ ω
    rw [pluginMad_def, oracleMad_def, madCriterion_def, madCriterion_def, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not (Finset.range n) Even]
    congr 1
    · have ht0_eq : t0 n ω =
          l1Median1D ((Finset.range n).filter Even)
            (fun j ω' ↦ Real.sqrt 2 + 2 * ε j ω') ω :=
        l1Median1D_congr _ (fun j hj ↦ hY0_even j (Finset.mem_filter.mp hj).2) ω
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_ev : Even i := (Finset.mem_filter.mp hi).2
      have hinner_hat : ⟪x i, βHat n ω⟫_ℝ = t0 n ω := by
        rw [hinner_even i hi_ev (βHat n ω)]
        simp [βHat, mul_div_cancel₀ _ hsqrt2_ne]
      have hinner_true : ⟪x i, β⟫_ℝ = Real.sqrt 2 := by
        rw [hinner_even i hi_ev β]
        simp [β]
      rw [congrFun (hY0_even i hi_ev) ω, hinner_hat, hinner_true, ht0_eq]
    · have ht1_eq : t1 n ω =
          l1Median1D ((Finset.range n).filter (fun i ↦ ¬ Even i))
            (fun j ω' ↦ -Real.sqrt 2 + 2 * ε j ω') ω :=
        l1Median1D_congr _ (fun j hj ↦ hY0_odd j (Finset.mem_filter.mp hj).2) ω
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_odd : ¬ Even i := (Finset.mem_filter.mp hi).2
      have hinner_hat : ⟪x i, βHat n ω⟫_ℝ = t1 n ω := by
        rw [hinner_odd i hi_odd (βHat n ω)]
        simp [βHat, mul_div_cancel₀ _ hsqrt2_ne]
      have hinner_true : ⟪x i, β⟫_ℝ = -Real.sqrt 2 := by
        rw [hinner_odd i hi_odd β]
        simp [β]
      rw [congrFun (hY0_odd i hi_odd) ω, hinner_hat, hinner_true, ht1_eq]
  have hDsum4 : ∀ n, Integrable (fun ω ↦ (D0 n ω + D1 n ω) ^ 4) P ∧
      ∫ ω, (D0 n ω + D1 n ω) ^ 4 ∂P ≤ 16 * B := fun n ↦ by
    have hpt : ∀ ω, (D0 n ω + D1 n ω) ^ 4 ≤ 8 * (D0 n ω ^ 4 + D1 n ω ^ 4) := fun ω ↦ by
      have h1 : (D0 n ω + D1 n ω) ^ 2 ≤ 2 * (D0 n ω ^ 2 + D1 n ω ^ 2) := by
        nlinarith [sq_nonneg (D0 n ω - D1 n ω)]
      have h2 : (D0 n ω ^ 2 + D1 n ω ^ 2) ^ 2 ≤ 2 * (D0 n ω ^ 4 + D1 n ω ^ 4) := by
        nlinarith [sq_nonneg (D0 n ω ^ 2 - D1 n ω ^ 2)]
      calc (D0 n ω + D1 n ω) ^ 4
          = ((D0 n ω + D1 n ω) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (D0 n ω ^ 2 + D1 n ω ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = 4 * (D0 n ω ^ 2 + D1 n ω ^ 2) ^ 2 := by ring
        _ ≤ 4 * (2 * (D0 n ω ^ 4 + D1 n ω ^ 4)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 8 * (D0 n ω ^ 4 + D1 n ω ^ 4) := by ring
    have hint_rhs : Integrable (fun ω ↦ 8 * (D0 n ω ^ 4 + D1 n ω ^ 4)) P :=
      ((hD0_bd n).2.1.add (hD1_bd n).2.1).const_mul 8
    have hint4 : Integrable (fun ω ↦ (D0 n ω + D1 n ω) ^ 4) P := by
      refine hint_rhs.mono' (((hD0_bd n).1.add (hD1_bd n).1).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt ω
    refine ⟨hint4, ?_⟩
    have hmono := integral_mono hint4 hint_rhs hpt
    rw [integral_const_mul, integral_add (hD0_bd n).2.1 (hD1_bd n).2.1] at hmono
    linarith [(hD0_bd n).2.2, (hD1_bd n).2.2]
  have hQ_bd : ∀ n,
      Measurable (fun ω ↦
        scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω) ∧
      Integrable (fun ω ↦
        scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2) P ∧
      ∫ ω, scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2 ∂P ≤
        1024 * B := by
    intro n
    set Q : (ℕ → ℝ) → ℝ :=
      scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2)
    let L :=
      ((((1 / 2 : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹).toEuclideanLin.toContinuousLinearMap
    have hQ_meas : Measurable Q := by
      have hfun : Q = fun ω ↦ (4 * (1 / 2 : ℝ) / 2) *
          ⟪Statistics.medianScore n x ε ω, L (Statistics.medianScore n x ε ω)⟫_ℝ := by
        ext ω; dsimp only [Q]; rw [scaledScoreQuadForm_def]; rfl
      rw [hfun]
      exact measurable_const.mul
        ((continuous_id.inner L.continuous).measurable.comp
          (Statistics.measurable_medianScore n x hε_meas))
    refine ⟨hQ_meas, ?_⟩
    have hinv_eq : (((1 / 2 : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      norm_num
    have hQ_norm : ∀ ω, Q ω = 4 * ‖Statistics.medianScore n x ε ω‖ ^ 2 := fun ω ↦ by
      simp only [Q, scaledScoreQuadForm_def, hinv_eq]
      have hlin : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
          (Statistics.medianScore n x ε ω) = (4 : ℝ) • Statistics.medianScore n x ε ω := by
        ext j
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
        fin_cases j <;> simp [Fin.sum_univ_two]
      rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hQ0 : ∀ ω, Q ω = 0 := fun ω ↦ by
        rw [hQ_norm ω, Statistics.medianScore_def]
        simp
      have hQ0_sq : (fun ω ↦ Q ω ^ 2) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        rw [hQ0 ω]; norm_num
      rw [hQ0_sq, integral_zero]
      exact ⟨integrable_zero _ _ _, by positivity⟩
    · have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      let s0 := (Finset.range n).filter Even
      let s1 := (Finset.range n).filter (fun i ↦ ¬ Even i)
      obtain ⟨_, hintS0_4, hS0_4_le⟩ := hScore s0
      obtain ⟨_, hintS1_4, hS1_4_le⟩ := hScore s1
      let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ (1 / 2 : ℝ) - if ε i ω ≤ 0 then (1 : ℝ) else 0
      have hQ_le : ∀ ω, Q ω ^ 2 ≤
          512 * (n : ℝ)⁻¹ ^ 2 * ((∑ i ∈ s0, X i ω) ^ 4 + (∑ i ∈ s1, X i ω) ^ 4) := fun ω ↦ by
        have hW_eq : Statistics.medianScore n x ε ω =
            (Real.sqrt (n : ℝ))⁻¹ •
              ((∑ i ∈ s0, X i ω) • e0 + (∑ i ∈ s1, X i ω) • e1) := by
          rw [Statistics.medianScore_def]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) Even]
          congr 1
          · rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [x, (Finset.mem_filter.mp hi).2, X]
          · rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [x, (Finset.mem_filter.mp hi).2, X]
        have he0_sq : ‖e0‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [e0, Fin.sum_univ_two]
        have he1_sq : ‖e1‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [e1, Fin.sum_univ_two]
        have hsum_sq : ‖(∑ i ∈ s0, X i ω) • e0 + (∑ i ∈ s1, X i ω) • e1‖ ^ 2 ≤
            4 * ((∑ i ∈ s0, X i ω) ^ 2 + (∑ i ∈ s1, X i ω) ^ 2) := by
          have htri : ‖(∑ i ∈ s0, X i ω) • e0 + (∑ i ∈ s1, X i ω) • e1‖ ^ 2 ≤
              2 * (‖(∑ i ∈ s0, X i ω) • e0‖ ^ 2 + ‖(∑ i ∈ s1, X i ω) • e1‖ ^ 2) := by
            have hn1 := norm_add_le ((∑ i ∈ s0, X i ω) • e0) ((∑ i ∈ s1, X i ω) • e1)
            have hn2 : (‖(∑ i ∈ s0, X i ω) • e0‖ + ‖(∑ i ∈ s1, X i ω) • e1‖) ^ 2 ≤
                2 * (‖(∑ i ∈ s0, X i ω) • e0‖ ^ 2 + ‖(∑ i ∈ s1, X i ω) • e1‖ ^ 2) := by
              nlinarith [sq_nonneg (‖(∑ i ∈ s0, X i ω) • e0‖ - ‖(∑ i ∈ s1, X i ω) • e1‖)]
            exact (pow_le_pow_left₀ (norm_nonneg _) hn1 2).trans hn2
          rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs, he0_sq, he1_sq] at htri
          linarith
        have hW_sq : ‖Statistics.medianScore n x ε ω‖ ^ 2 ≤
            4 * (n : ℝ)⁻¹ * ((∑ i ∈ s0, X i ω) ^ 2 + (∑ i ∈ s1, X i ω) ^ 2) := by
          rw [hW_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt hn_r_pos.le]
          calc (n : ℝ)⁻¹ * ‖(∑ i ∈ s0, X i ω) • e0 + (∑ i ∈ s1, X i ω) • e1‖ ^ 2
              ≤ (n : ℝ)⁻¹ * (4 * ((∑ i ∈ s0, X i ω) ^ 2 + (∑ i ∈ s1, X i ω) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hsum_sq (by positivity)
            _ = 4 * (n : ℝ)⁻¹ * ((∑ i ∈ s0, X i ω) ^ 2 + (∑ i ∈ s1, X i ω) ^ 2) := by ring
        have hQ_nn : 0 ≤ Q ω := by rw [hQ_norm ω]; positivity
        have hQ_le1 : Q ω ≤ 16 * (n : ℝ)⁻¹ * ((∑ i ∈ s0, X i ω) ^ 2 + (∑ i ∈ s1, X i ω) ^ 2) := by
          rw [hQ_norm ω]; linarith
        have hsq2 : ((∑ i ∈ s0, X i ω) ^ 2 + (∑ i ∈ s1, X i ω) ^ 2) ^ 2 ≤
            2 * ((∑ i ∈ s0, X i ω) ^ 4 + (∑ i ∈ s1, X i ω) ^ 4) := by
          nlinarith [sq_nonneg ((∑ i ∈ s0, X i ω) ^ 2 - (∑ i ∈ s1, X i ω) ^ 2)]
        calc Q ω ^ 2
            ≤ (16 * (n : ℝ)⁻¹ * ((∑ i ∈ s0, X i ω) ^ 2 + (∑ i ∈ s1, X i ω) ^ 2)) ^ 2 :=
                pow_le_pow_left₀ hQ_nn hQ_le1 2
          _ = 256 * (n : ℝ)⁻¹ ^ 2 * ((∑ i ∈ s0, X i ω) ^ 2 + (∑ i ∈ s1, X i ω) ^ 2) ^ 2 := by
                ring
          _ ≤ 256 * (n : ℝ)⁻¹ ^ 2 * (2 * ((∑ i ∈ s0, X i ω) ^ 4 + (∑ i ∈ s1, X i ω) ^ 4)) :=
                mul_le_mul_of_nonneg_left hsq2 (by positivity)
          _ = 512 * (n : ℝ)⁻¹ ^ 2 * ((∑ i ∈ s0, X i ω) ^ 4 + (∑ i ∈ s1, X i ω) ^ 4) := by
                ring
      have hint_rhs : Integrable (fun ω ↦
          512 * (n : ℝ)⁻¹ ^ 2 * ((∑ i ∈ s0, X i ω) ^ 4 + (∑ i ∈ s1, X i ω) ^ 4)) P :=
        (hintS0_4.add hintS1_4).const_mul _
      have hintQ2 : Integrable (fun ω ↦ Q ω ^ 2) P := by
        refine hint_rhs.mono' (hQ_meas.pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hQ_le ω
      refine ⟨hintQ2, ?_⟩
      have hmono := integral_mono hintQ2 hint_rhs hQ_le
      rw [integral_const_mul, integral_add hintS0_4 hintS1_4] at hmono
      have hc0 : (s0.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_filter_le (Finset.range n) Even).trans_eq
          (Finset.card_range n)
      have hc1 : (s1.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_filter_le (Finset.range n) (fun i ↦ ¬ Even i)).trans_eq
          (Finset.card_range n)
      have hsum_le : ∫ ω, (∑ i ∈ s0, X i ω) ^ 4 ∂P + ∫ ω, (∑ i ∈ s1, X i ω) ^ 4 ∂P ≤
          2 * B * (n : ℝ) ^ 2 := by
        have h0 : ∫ ω, (∑ i ∈ s0, X i ω) ^ 4 ∂P ≤ B * (n : ℝ) ^ 2 :=
          hS0_4_le.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc0 2) hB_nn)
        have h1 : ∫ ω, (∑ i ∈ s1, X i ω) ^ 4 ∂P ≤ B * (n : ℝ) ^ 2 :=
          hS1_4_le.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc1 2) hB_nn)
        linarith
      calc ∫ ω, Q ω ^ 2 ∂P
          ≤ 512 * (n : ℝ)⁻¹ ^ 2 *
              (∫ ω, (∑ i ∈ s0, X i ω) ^ 4 ∂P + ∫ ω, (∑ i ∈ s1, X i ω) ^ 4 ∂P) := hmono
        _ ≤ 512 * (n : ℝ)⁻¹ ^ 2 * (2 * B * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1024 * B := by field_simp [hn_r_pos.ne']; ring
  have hUI : UnifIntegrable (fun n ω ↦
      ((pluginMad n x Y (βHat n) ω - oracleMad n x Y β ω) +
        2 * ((scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω / (n : ℝ)) /
          (4 * (1 / 2 : ℝ)))) / (n : ℝ) ^ (-1 : ℝ)) 1 P := by
    let f : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
      ((pluginMad n x Y (βHat n) ω - oracleMad n x Y β ω) +
        2 * ((scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω / (n : ℝ)) /
          (4 * (1 / 2 : ℝ)))) / (n : ℝ) ^ (-1 : ℝ)
    change UnifIntegrable f 1 P
    have hf_meas : ∀ n, Measurable (f n) := fun n ↦ by
      have h1 : Measurable (pluginMad n x Y (βHat n)) := by
        have hfun : pluginMad n x Y (βHat n) = fun ω ↦
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, βHat n ω⟫_ℝ| := by
          ext ω; rw [pluginMad_def, madCriterion_def]
        rw [hfun]
        exact (Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp
          ((hY_meas i).sub ((continuous_const.inner continuous_id).measurable.comp
            (hβHat_meas n)))).const_mul _
      have h2 : Measurable (oracleMad n x Y β) := by
        have hfun : oracleMad n x Y β = fun ω ↦
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, β⟫_ℝ| := by
          ext ω; rw [oracleMad_def, madCriterion_def]
        rw [hfun]
        exact (Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp
          ((hY_meas i).sub measurable_const)).const_mul _
      exact (((h1.sub h2).add ((((hQ_bd n).1.div_const _).div_const _).const_mul _)).div_const _)
    refine unifIntegrable_one_of_sq_integral_bdd hf_meas
      (by positivity : (0 : ℝ) ≤ 2 * (1 + 16 * B) + 2 * (1024 * B)) (fun n ↦ ?_) (fun n ↦ ?_)
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hf0_eq : ∀ ω, f 0 ω ^ 2 = 0 := fun ω ↦ by
          simp only [f, CharP.cast_eq_zero, Real.rpow_neg_one, inv_zero, div_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        simp_rw [hf0_eq]
        exact integrable_zero _ _ _
      · have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hpt : ∀ ω, f n ω ^ 2 ≤
            2 * (1 + (D0 n ω + D1 n ω) ^ 4) +
              2 * scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2 := by
          intro ω
          have hf_eq : f n ω = (D0 n ω + D1 n ω) +
              scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω := by
            dsimp only [f]
            rw [hdiff_eq n hn_pos ω, Real.rpow_neg_one]
            field_simp [hn_r_pos.ne']
            ring
          have hsq2 : f n ω ^ 2 ≤ 2 * (D0 n ω + D1 n ω) ^ 2 +
              2 * scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2 := by
            rw [hf_eq]
            nlinarith [sq_nonneg ((D0 n ω + D1 n ω) -
              scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω)]
          have h24 : (D0 n ω + D1 n ω) ^ 2 ≤ 1 + (D0 n ω + D1 n ω) ^ 4 := by
            nlinarith [sq_nonneg ((D0 n ω + D1 n ω) ^ 2 - 1 / 2)]
          linarith
        have hint_rhs : Integrable (fun ω ↦
            2 * (1 + (D0 n ω + D1 n ω) ^ 4) +
              2 * scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2) P :=
          (((integrable_const 1).add (hDsum4 n).1).const_mul 2).add ((hQ_bd n).2.1.const_mul 2)
        refine hint_rhs.mono' ((hf_meas n).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt ω
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hf0_eq : ∀ ω, f 0 ω ^ 2 = 0 := fun ω ↦ by
          simp only [f, CharP.cast_eq_zero, Real.rpow_neg_one, inv_zero, div_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        simp_rw [hf0_eq, integral_zero]
        positivity
      · have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hpt : ∀ ω, f n ω ^ 2 ≤
            2 * (1 + (D0 n ω + D1 n ω) ^ 4) +
              2 * scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2 := by
          intro ω
          have hf_eq : f n ω = (D0 n ω + D1 n ω) +
              scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω := by
            dsimp only [f]
            rw [hdiff_eq n hn_pos ω, Real.rpow_neg_one]
            field_simp [hn_r_pos.ne']
            ring
          have hsq2 : f n ω ^ 2 ≤ 2 * (D0 n ω + D1 n ω) ^ 2 +
              2 * scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2 := by
            rw [hf_eq]
            nlinarith [sq_nonneg ((D0 n ω + D1 n ω) -
              scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω)]
          have h24 : (D0 n ω + D1 n ω) ^ 2 ≤ 1 + (D0 n ω + D1 n ω) ^ 4 := by
            nlinarith [sq_nonneg ((D0 n ω + D1 n ω) ^ 2 - 1 / 2)]
          linarith
        have hint_rhs : Integrable (fun ω ↦
            2 * (1 + (D0 n ω + D1 n ω) ^ 4) +
              2 * scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2) P :=
          (((integrable_const 1).add (hDsum4 n).1).const_mul 2).add ((hQ_bd n).2.1.const_mul 2)
        have hint_lhs : Integrable (fun ω ↦ f n ω ^ 2) P := by
          refine hint_rhs.mono' ((hf_meas n).pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hpt ω
        have hmono := integral_mono hint_lhs hint_rhs hpt
        have hrhs : ∫ ω, (2 * (1 + (D0 n ω + D1 n ω) ^ 4) +
              2 * scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2) ∂P =
            2 * (1 + ∫ ω, (D0 n ω + D1 n ω) ^ 4 ∂P) +
              2 * ∫ ω,
                scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2 ∂P := by
          have hi1 : Integrable (fun ω ↦ 2 * (1 + (D0 n ω + D1 n ω) ^ 4)) P :=
            ((integrable_const (1 : ℝ)).add (hDsum4 n).1).const_mul 2
          have hi2 : Integrable (fun ω ↦
              2 * scaledScoreQuadForm n x ε (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 2) ω ^ 2) P :=
            (hQ_bd n).2.1.const_mul 2
          rw [integral_add hi1 hi2, integral_const_mul,
            integral_add (integrable_const (1 : ℝ)) (hDsum4 n).1,
            integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
        rw [hrhs] at hmono
        linarith [(hDsum4 n).2, (hQ_bd n).2.2]
  have hUI_sq : UnifIntegrable (fun (n : ℕ) ω ↦
      (Real.sqrt (n : ℝ) *
        (pluginMad n x Y (βHat n) ω - oracleMad n x Y β ω)) ^ 2) 1 P := by
    let g : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
      (Real.sqrt (n : ℝ) * (pluginMad n x Y (βHat n) ω - oracleMad n x Y β ω)) ^ 2
    change UnifIntegrable g 1 P
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦ by
      have h1 : Measurable (pluginMad n x Y (βHat n)) := by
        have hfun : pluginMad n x Y (βHat n) = fun ω ↦
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, βHat n ω⟫_ℝ| := by
          ext ω; rw [pluginMad_def, madCriterion_def]
        rw [hfun]
        exact (Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp
          ((hY_meas i).sub ((continuous_const.inner continuous_id).measurable.comp
            (hβHat_meas n)))).const_mul _
      have h2 : Measurable (oracleMad n x Y β) := by
        have hfun : oracleMad n x Y β = fun ω ↦
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |Y i ω - ⟪x i, β⟫_ℝ| := by
          ext ω; rw [oracleMad_def, madCriterion_def]
        rw [hfun]
        exact (Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp
          ((hY_meas i).sub measurable_const)).const_mul _
      exact ((h1.sub h2).const_mul _).pow_const 2
    refine unifIntegrable_one_of_sq_integral_bdd hg_meas
      (by positivity : (0 : ℝ) ≤ 16 * B) (fun n ↦ ?_) (fun n ↦ ?_)
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hg0_eq : ∀ ω, g 0 ω ^ 2 = 0 := fun ω ↦ by
          simp only [g, CharP.cast_eq_zero, Real.sqrt_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
        simp_rw [hg0_eq]
        exact integrable_zero _ _ _
      · have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hpt : ∀ ω, g n ω ^ 2 ≤ (D0 n ω + D1 n ω) ^ 4 := fun ω ↦ by
          have hg_eq : g n ω ^ 2 = (n : ℝ)⁻¹ ^ 2 * (D0 n ω + D1 n ω) ^ 4 := by
            dsimp only [g]
            rw [hdiff_eq n hn_pos ω]
            have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_r_pos.le
            calc ((Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * (D0 n ω + D1 n ω))) ^ 2) ^ 2
                = (Real.sqrt (n : ℝ) ^ 2) ^ 2 * (n : ℝ)⁻¹ ^ 4 * (D0 n ω + D1 n ω) ^ 4 := by ring
              _ = (n : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 4 * (D0 n ω + D1 n ω) ^ 4 := by rw [hsq]
              _ = (n : ℝ)⁻¹ ^ 2 * (D0 n ω + D1 n ω) ^ 4 := by field_simp [hn_r_pos.ne']
          have hinv_le1 : (n : ℝ)⁻¹ ^ 2 ≤ 1 := by
            have h1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
            nlinarith [inv_nonneg.mpr hn_r_pos.le]
          rw [hg_eq]
          exact mul_le_of_le_one_left (by positivity) hinv_le1
        refine (hDsum4 n).1.mono' ((hg_meas n).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt ω
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hg0_eq : ∀ ω, g 0 ω ^ 2 = 0 := fun ω ↦ by
          simp only [g, CharP.cast_eq_zero, Real.sqrt_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
        simp_rw [hg0_eq, integral_zero]
        positivity
      · have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hpt : ∀ ω, g n ω ^ 2 ≤ (D0 n ω + D1 n ω) ^ 4 := fun ω ↦ by
          have hg_eq : g n ω ^ 2 = (n : ℝ)⁻¹ ^ 2 * (D0 n ω + D1 n ω) ^ 4 := by
            dsimp only [g]
            rw [hdiff_eq n hn_pos ω]
            have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_r_pos.le
            calc ((Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * (D0 n ω + D1 n ω))) ^ 2) ^ 2
                = (Real.sqrt (n : ℝ) ^ 2) ^ 2 * (n : ℝ)⁻¹ ^ 4 * (D0 n ω + D1 n ω) ^ 4 := by ring
              _ = (n : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 4 * (D0 n ω + D1 n ω) ^ 4 := by rw [hsq]
              _ = (n : ℝ)⁻¹ ^ 2 * (D0 n ω + D1 n ω) ^ 4 := by field_simp [hn_r_pos.ne']
          have hinv_le1 : (n : ℝ)⁻¹ ^ 2 ≤ 1 := by
            have h1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
            nlinarith [inv_nonneg.mpr hn_r_pos.le]
          rw [hg_eq]
          exact mul_le_of_le_one_left (by positivity) hinv_le1
        have hint_lhs : Integrable (fun ω ↦ g n ω ^ 2) P := by
          refine (hDsum4 n).1.mono' ((hg_meas n).pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hpt ω
        exact (integral_mono hint_lhs (hDsum4 n).1 hpt).trans (hDsum4 n).2
  have hlead : IsLittleOReal (-1) (fun n ↦
      (∫ ω, pluginMad n x Y (βHat n) ω ∂P) - (1 - biasCorrection 2 n (1 / 2)) * 2) :=
    linearModel_eq_leadbias hγ hf0 hD₀_pos hε_meas hindep hident hmed hint0 hmean hf0_deriv
      hD₀ hNoether hβHat_meas hmin hUI
  have hred : IsLittleOReal (-1) (fun n ↦
      (∫ ω, biasReducedMad 2 n (1 / 2) (pluginMad n x Y (βHat n) ω) ∂P) - 2) :=
    linearModel_biasReducedMad_expectation_bias_reduced hγ hf0 hD₀_pos hε_meas hindep hident
      hmed hint0 hmean hf0_deriv hD₀ hNoether hβHat_meas hmin hUI
  have hvar_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * variance (pluginMad n x Y (βHat n)) P)
        atTop (𝓝 ((2 : ℝ) ^ 2 * 1)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * variance (fun ω ↦ pluginMad n x Y (βHat n) ω / 2) P)
        atTop (𝓝 (1 : ℝ)) :=
    linearModel_tendsto_mul_variance_pluginMad hγ hf0 hD₀_pos hε_meas hindep hident hmed hint0
      hmean hmem2 hvar hf0_deriv hD₀ hNoether hβHat_meas hmin hUI_sq
  exact ⟨x, β, (1 : Matrix (Fin 2) (Fin 2) ℝ), 2, 1 / 2, 1, βHat,
    hγ, hγ_ne, hβ_ne, hf0, hv, hD₀_pos, hε_meas, hindep, hident, hmed, hint0, hmean,
    hmem2, hvar, hf0_deriv, hD₀, hNoether, hβHat_meas, hmin, hUI, hUI_sq, hlead, hred, hvar_lim⟩

end Papers.arxiv_2210_03622
