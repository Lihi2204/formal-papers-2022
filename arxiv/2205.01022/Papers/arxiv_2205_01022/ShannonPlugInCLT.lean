module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Zhang, Jingyi Shi, "Asymptotic
   Normality for Plug-in Estimators of Generalized Shannon's Entropy", arXiv:2205.01022 (v1),
   https://arxiv.org/abs/2205.01022, DOI: https://doi.org/10.3390/e24050683. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01022.Empirical
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Central Limit Theorem and Variance Consistency for Plug-in Shannon Entropy

This module proves Lemma 1 of Zhang & Shi (`arXiv:2205.01022v1`, originally due to Zhang & Zhang
2012 and Grabchak & Zhang 2018) unconditionally under standard Lean axioms:
- `lemma_hhat_clt`: `√n (Ĥ_n - H) → N(0, σ²)` in distribution via a KL-Bregman L1 comparison to
  the i.i.d. empirical average of `-ln p_{Z_i}`;
- `pluginShannonVar_tendsto_inProb`: `σ̂_n² → σ²` in probability via a monotone-vs-log tail bound;
- `lemma_hhat_studentized`: `√n (Ĥ_n - H) / σ̂_n → N(0, 1)` in distribution when `σ² > 0`.
-/

namespace Papers.arxiv_2205_01022

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

public section

variable {Ω Ω' : Type*}

/-! ### Moment and Law Helpers for `PMF ℕ` -/

private lemma lintegral_pmf_nat (p : PMF ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ k, g k ∂p.toMeasure = ∑' k : ℕ, p k * g k := by
  have hunion : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := Set.iUnion_of_singleton ℕ
  calc ∫⁻ k, g k ∂p.toMeasure
      = ∫⁻ k in (⋃ n : ℕ, ({n} : Set ℕ)), g k ∂p.toMeasure := by
        rw [hunion, Measure.restrict_univ]
    _ = ∑' n : ℕ, ∫⁻ k in ({n} : Set ℕ), g k ∂p.toMeasure :=
        lintegral_iUnion (fun n ↦ MeasurableSet.singleton n)
          (fun i j hij ↦ Set.disjoint_singleton.mpr hij) g
    _ = ∑' n : ℕ, p n * g n := by
        congr 1; ext n
        rw [lintegral_singleton, PMF.toMeasure_apply_singleton p n (MeasurableSet.singleton n),
          mul_comm]

private lemma integrable_pmf_nat (p : PMF ℕ) {f : ℕ → ℝ}
    (hf : Summable (fun k : ℕ ↦ prob p k * |f k|)) :
    Integrable f p.toMeasure := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_pmf_nat]
  have hterm : ∀ k : ℕ, p k * ‖f k‖ₑ = ENNReal.ofReal (prob p k * |f k|) := fun k ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (prob_nonneg p k), prob_def,
      ENNReal.ofReal_toReal (p.apply_ne_top k)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (prob_nonneg p k) (abs_nonneg _)) hf]
  exact ENNReal.ofReal_lt_top

private lemma integral_comp_hasLaw_pmf_nat [MeasurableSpace Ω] {P : Measure Ω}
    {p : PMF ℕ} {Y : Ω → ℕ} (hY : HasLaw Y p.toMeasure P) {f : ℕ → ℝ}
    (hf : Summable (fun k : ℕ ↦ prob p k * |f k|)) :
    ∫ ω, f (Y ω) ∂P = ∑' k : ℕ, prob p k * f k := by
  have hmap := integral_map hY.aemeasurable (measurable_of_countable f).aestronglyMeasurable
  rw [hY.map_eq] at hmap
  rw [← hmap, PMF.integral_eq_tsum p f (integrable_pmf_nat p hf)]
  simp only [smul_eq_mul, prob_def]

private lemma summable_prob_mul_abs_log {p : PMF ℕ}
    (hsq : Summable (fun k : ℕ ↦ prob p k * |Real.log (prob p k)| ^ 2)) :
    Summable (fun k : ℕ ↦ prob p k * |Real.log (prob p k)|) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (prob_nonneg p k) (abs_nonneg _))
    (fun k ↦ ?_) ((summable_prob p).add hsq)
  have h1 : |Real.log (prob p k)| ≤ 1 + |Real.log (prob p k)| ^ 2 := by
    nlinarith [sq_nonneg (|Real.log (prob p k)| - 1)]
  calc prob p k * |Real.log (prob p k)|
      ≤ prob p k * (1 + |Real.log (prob p k)| ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (prob_nonneg p k)
    _ = prob p k + prob p k * |Real.log (prob p k)| ^ 2 := by ring

private lemma summable_prob_mul_log {p : PMF ℕ}
    (hsq : Summable (fun k : ℕ ↦ prob p k * |Real.log (prob p k)| ^ 2)) :
    Summable (fun k : ℕ ↦ prob p k * Real.log (prob p k)) :=
  (summable_prob_mul_abs_log hsq).of_norm_bounded fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prob_nonneg p k)]

private lemma summable_prob_mul_log_sq {p : PMF ℕ}
    (hsq : Summable (fun k : ℕ ↦ prob p k * |Real.log (prob p k)| ^ 2)) :
    Summable (fun k : ℕ ↦ prob p k * (Real.log (prob p k)) ^ 2) := by
  simpa only [sq_abs] using hsq

private def obsSupport (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : Finset ℕ :=
  (Finset.range n).image (fun i ↦ Z i ω)

private lemma empProb_eq_zero_of_notMem_obsSupport (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) {k : ℕ}
    (hk : k ∉ obsSupport Z n ω) : empProb Z n ω k = 0 := by
  rw [empProb_def, sampleCount_def]
  have hempty : (Finset.range n).filter (fun i ↦ Z i ω = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi hEq
    exact hk (Finset.mem_image.mpr ⟨i, hi, hEq⟩)
  simp [hempty]

private lemma tsum_eq_sum_obsSupport (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    ∑' k : ℕ, f (empProb Z n ω k) = ∑ k ∈ obsSupport Z n ω, f (empProb Z n ω k) :=
  tsum_eq_sum fun _ hk ↦ by rw [empProb_eq_zero_of_notMem_obsSupport Z n ω hk, hf0]

private lemma card_obsSupport_le (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    (obsSupport Z n ω).card ≤ n := by
  simpa [obsSupport] using Finset.card_image_le (f := fun i ↦ Z i ω) (s := Finset.range n)

private lemma empProb_eq_fin_card (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) (k : ℕ) :
    empProb Z n ω k =
      ((Finset.univ.filter fun i : Fin n ↦ Z i ω = k).card : ℝ) / (n : ℝ) := by
  rw [empProb_def, sampleCount_def]
  congr 1
  exact_mod_cast Finset.card_bij
    (fun i hi ↦ (⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ : Fin n))
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h)
    (fun (j : Fin n) hj ↦ ⟨j.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩)

private lemma sum_range_comp_eq_obsSupport (n : ℕ) (Z : ℕ → Ω → ℕ) (ω : Ω) (g : ℕ → ℝ) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Z i ω) =
      ∑ k ∈ obsSupport Z n ω, empProb Z n ω k * g k := by
  have hfib : ∑ i ∈ Finset.range n, g (Z i ω) =
      ∑ k ∈ obsSupport Z n ω, ∑ i ∈ (Finset.range n).filter (fun i ↦ Z i ω = k), g (Z i ω) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.range n) (t := obsSupport Z n ω)
      (g := fun i ↦ Z i ω) (fun i hi ↦ Finset.mem_image.mpr ⟨i, hi, rfl⟩) (fun i ↦ g (Z i ω))
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ i ∈ (Finset.range n).filter (fun i ↦ Z i ω = k), g (Z i ω) =
      (sampleCount Z n ω k : ℝ) * g k := by
    rw [sampleCount_def]
    calc ∑ i ∈ (Finset.range n).filter (fun i ↦ Z i ω = k), g (Z i ω)
        = ∑ _i ∈ (Finset.range n).filter (fun i ↦ Z i ω = k), g k :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = (((Finset.range n).filter (fun i ↦ Z i ω = k)).card : ℝ) * g k := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, empProb_def, div_eq_inv_mul]
  ring

/-! ### KL-Bregman Comparison for Plug-in Shannon Entropy -/

private noncomputable def klBregman (y x : ℝ) : ℝ :=
  if x = 0 then 0 else y * Real.log (y / x) - (y - x)

private lemma klBregman_nonneg {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) : 0 ≤ klBregman y x := by
  unfold klBregman
  split_ifs with hx0
  · exact le_rfl
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rcases eq_or_lt_of_le hy with rfl | hypos
    · simp [hxpos.le]
    · have hlog : Real.log (x / y) ≤ x / y - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hxpos hypos)
      have hlog_eq : Real.log (y / x) = -Real.log (x / y) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_eq]
      have hmul : y * Real.log (x / y) ≤ y * (x / y - 1) :=
        mul_le_mul_of_nonneg_left hlog hypos.le
      have hsimp : y * (x / y - 1) = x - y := by field_simp [hypos.ne']
      linarith

private lemma klBregman_le_sq_div {y x : ℝ} (hy : 0 ≤ y) (hx : 0 < x) :
    klBregman y x ≤ (y - x) ^ 2 / x := by
  unfold klBregman
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne']
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp only [zero_div, Real.log_zero, mul_zero, zero_sub, neg_neg]
    field_simp [hx.ne']
    exact le_rfl
  · have hlog : Real.log (y / x) ≤ y / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hypos hx)
    have hmul : y * Real.log (y / x) ≤ y * (y / x - 1) :=
      mul_le_mul_of_nonneg_left hlog hypos.le
    have hsimp : y * (y / x - 1) - (y - x) = (y - x) ^ 2 / x := by
      field_simp [hx.ne']
    linarith

private lemma klBregman_le_neg_mul_log {y x : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx : 0 < x) :
    klBregman y x ≤ -y * Real.log x - y + x := by
  unfold klBregman
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne']
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simp
  · rw [Real.log_div hypos.ne' hx.ne']
    have hlog_nonpos : Real.log y ≤ 0 := Real.log_nonpos hy0 hy1
    have hprod : y * Real.log y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy0 hlog_nonpos
    linarith

private lemma tsum_klBregman_eq {p : PMF ℕ} {Z : ℕ → Ω → ℕ} {n : ℕ} (hn : 0 < n) {ω : Ω}
    (hzero : ∀ k, prob p k = 0 → empProb Z n ω k = 0) :
    ∑' k : ℕ, klBregman (empProb Z n ω k) (prob p k) =
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (-Real.log (prob p (Z i ω)))) -
        pluginShannonEntropy Z n ω := by
  have hmem_pos : ∀ k ∈ obsSupport Z n ω, 0 < empProb Z n ω k := fun k hk ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    rw [empProb_def, sampleCount_def]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩))
      (Nat.cast_pos.mpr hn)
  let f : ℕ → ℝ := fun k ↦
    if k ∈ obsSupport Z n ω then empProb Z n ω k * Real.log (empProb Z n ω k / prob p k) else 0
  have hterm : ∀ k : ℕ,
      klBregman (empProb Z n ω k) (prob p k) = f k - (empProb Z n ω k - prob p k) := fun k ↦ by
    unfold klBregman
    by_cases hpk : prob p k = 0
    · have hy0 : empProb Z n ω k = 0 := hzero k hpk
      have hnotmem : k ∉ obsSupport Z n ω := fun hmem ↦ (hmem_pos k hmem).ne' hy0
      simp only [hpk, ↓reduceIte, f, ite_eq_right_iff.mpr fun h ↦ absurd h hnotmem, hy0, sub_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpk]
      by_cases hmem : k ∈ obsSupport Z n ω
      · simp only [f, hmem, ↓reduceIte]
      · have hy0 : empProb Z n ω k = 0 := empProb_eq_zero_of_notMem_obsSupport Z n ω hmem
        simp only [f, ite_eq_right_iff.mpr fun h ↦ absurd h hmem, hy0, zero_div, Real.log_zero,
          mul_zero]
  have hf_sum : Summable f :=
    summable_of_ne_finset_zero (s := obsSupport Z n ω) fun k hk ↦ by
      simp only [f, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  have hemp_sum : Summable (fun k : ℕ ↦ empProb Z n ω k) :=
    summable_of_ne_finset_zero (s := obsSupport Z n ω) fun k hk ↦
      empProb_eq_zero_of_notMem_obsSupport Z n ω hk
  have hdiff_sum : Summable (fun k : ℕ ↦ empProb Z n ω k - prob p k) :=
    hemp_sum.sub (summable_prob p)
  simp_rw [hterm]
  rw [hf_sum.tsum_sub hdiff_sum, hemp_sum.tsum_sub (summable_prob p),
    tsum_empProb Z hn ω, tsum_prob p, sub_self, sub_zero]
  rw [tsum_eq_sum (s := obsSupport Z n ω) fun k hk ↦ by
    simp only [f, ite_eq_right_iff.mpr fun h ↦ absurd h hk]]
  rw [sum_range_comp_eq_obsSupport n Z ω (fun k ↦ -Real.log (prob p k)),
    pluginShannonEntropy_def, tsum_eq_sum_obsSupport Real.negMulLog Real.negMulLog_zero Z n ω,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hypos : 0 < empProb Z n ω k := hmem_pos k hk
  have hxne : prob p k ≠ 0 := fun hpk ↦ hypos.ne' (hzero k hpk)
  simp only [f, hk, ↓reduceIte, Real.log_div hypos.ne' hxne, Real.negMulLog]
  ring

private lemma integrable_klBregman [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : PMF ℕ} {Z : ℕ → Ω → ℕ} (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P) (n k : ℕ) :
    Integrable (fun ω ↦ klBregman (empProb Z n ω k) (prob p k)) P := by
  rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
  · have h0 : (fun ω ↦ klBregman (empProb Z n ω k) (prob p k)) = fun _ ↦ 0 := funext fun ω ↦ by
      simp [klBregman, ← hk0]
    rw [h0]
    exact integrable_const 0
  · have hmeas : AEMeasurable (fun ω ↦ klBregman (empProb Z n ω k) (prob p k)) P :=
      aemeasurable_of_factors_through_tuple (fun i ↦ (hlaw i).aemeasurable) n
        (F := fun x ↦ klBregman (((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ) /
          (n : ℝ)) (prob p k))
        fun ω ↦ by rw [empProb_eq_fin_card]
    refine Integrable.of_bound hmeas.aestronglyMeasurable (1 / prob p k) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (klBregman_nonneg (empProb_nonneg Z n ω k) hkpos.le)]
    calc klBregman (empProb Z n ω k) (prob p k)
        ≤ (empProb Z n ω k - prob p k) ^ 2 / prob p k :=
          klBregman_le_sq_div (empProb_nonneg Z n ω k) hkpos
      _ ≤ 1 / prob p k := by
          gcongr
          have h1 : |empProb Z n ω k - prob p k| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [empProb_nonneg Z n ω k, empProb_le_one Z n ω k,
              prob_nonneg p k, prob_le_one p k]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2

private lemma integral_klBregman_le_inv [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : PMF ℕ} {Z : ℕ → Ω → ℕ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P ≤ 1 / (n : ℝ) := by
  rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
  · have h0 : ∀ ω, klBregman (empProb Z n ω k) (prob p k) = 0 := fun ω ↦ by
      simp [klBregman, ← hk0]
    simp_rw [h0]
    rw [integral_zero]
    positivity
  · have hint_b : Integrable (fun ω ↦ klBregman (empProb Z n ω k) (prob p k)) P :=
      integrable_klBregman hlaw n k
    have hint_sq : Integrable (fun ω ↦ (empProb Z n ω k - prob p k) ^ 2 / prob p k) P :=
      Integrable.of_bound
        ((((aemeasurable_empProb (fun i ↦ (hlaw i).aemeasurable) n k).sub
          aemeasurable_const).pow_const 2).div_const (prob p k)).aestronglyMeasurable
        (1 / prob p k) (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hkpos.le)]
          gcongr
          have h1 : |empProb Z n ω k - prob p k| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [empProb_nonneg Z n ω k, empProb_le_one Z n ω k,
              prob_nonneg p k, prob_le_one p k]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2)
    calc ∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P
        ≤ ∫ ω, (empProb Z n ω k - prob p k) ^ 2 / prob p k ∂P :=
          integral_mono hint_b hint_sq fun ω ↦ klBregman_le_sq_div (empProb_nonneg Z n ω k) hkpos
      _ = (∫ ω, (empProb Z n ω k - prob p k) ^ 2 ∂P) / prob p k := integral_div _ _
      _ = (prob p k * (1 - prob p k) / (n : ℝ)) / prob p k := by
          rw [integral_sq_empProb_sub hindep hlaw hn k]
      _ = (1 - prob p k) / (n : ℝ) := by field_simp [hkpos.ne']
      _ ≤ 1 / (n : ℝ) := by
          gcongr
          linarith [prob_nonneg p k]

private lemma integral_klBregman_le_negMulLog [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : PMF ℕ} {Z : ℕ → Ω → ℕ}
    (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P ≤ Real.negMulLog (prob p k) := by
  rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
  · have h0 : ∀ ω, klBregman (empProb Z n ω k) (prob p k) = 0 := fun ω ↦ by
      simp [klBregman, ← hk0]
    simp_rw [h0]
    rw [integral_zero, ← hk0, Real.negMulLog_zero]
  · have hint_b : Integrable (fun ω ↦ klBregman (empProb Z n ω k) (prob p k)) P :=
      integrable_klBregman hlaw n k
    have hint_p : Integrable (fun ω ↦ empProb Z n ω k) P :=
      Integrable.of_bound
        (aemeasurable_empProb (fun i ↦ (hlaw i).aemeasurable) n k).aestronglyMeasurable
        1 (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (empProb_nonneg Z n ω k)]
          exact empProb_le_one Z n ω k)
    have hint_rhs :
        Integrable (fun ω ↦ (-Real.log (prob p k) - 1) * empProb Z n ω k + prob p k) P :=
      (hint_p.const_mul _).add (integrable_const _)
    calc ∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P
        ≤ ∫ ω, ((-Real.log (prob p k) - 1) * empProb Z n ω k + prob p k) ∂P :=
          integral_mono hint_b hint_rhs fun ω ↦ by
            have h := klBregman_le_neg_mul_log (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k)
              hkpos
            linarith
      _ = (-Real.log (prob p k) - 1) * (∫ ω, empProb Z n ω k ∂P) + prob p k := by
          rw [integral_add (hint_p.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ = Real.negMulLog (prob p k) := by
          rw [integral_empProb hlaw hn k, Real.negMulLog]
          ring

private lemma tsum_nat_eq_sum_range_add_tail {f : ℕ → ℝ} (hf : Summable f) (N : ℕ) :
    ∑' k : ℕ, f k = (∑ k ∈ Finset.range N, f k) + ∑' k : {k : ℕ // N ≤ k}, f k.1 := by
  have hsplit := hf.sum_add_tsum_compl (s := Finset.range N)
  rw [← hsplit]
  congr 1
  let e : ↥((↑(Finset.range N) : Set ℕ)ᶜ) ≃ {k : ℕ // N ≤ k} :=
    { toFun := fun k ↦ ⟨k.1, Nat.le_of_not_lt (mt Finset.mem_range.mpr k.2)⟩
      invFun := fun k ↦ ⟨k.1, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Equiv.tsum_eq e (fun k ↦ f k.1)

/-- Central Limit Theorem for the plug-in Shannon entropy estimator:
`√n (Ĥ_n - H) → N(0, σ²)` in distribution under the finite second logarithmic moment and
truncation tail conditions. -/
theorem lemma_hhat_clt [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : PMF ℕ} {Z : ℕ → Ω → ℕ} {W : Ω' → ℝ}
    (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    (hsq : Summable (fun k : ℕ ↦ prob p k * |Real.log (prob p k)| ^ 2))
    (htail : ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      Tendsto (fun n ↦ (K n : ℝ) / √(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun (n : ℕ) ↦ √(n : ℝ) * ∑' k : {k : ℕ // K n ≤ k}, prob p k * Real.log (prob p k))
        atTop (𝓝 0))
    (hW : HasLaw W (gaussianReal 0 (shannonVar p).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p))
      atTop W (fun _ ↦ P) P' := by
  obtain ⟨K, _, hK_div, hK_tail⟩ := htail
  let g : ℕ → ℝ := fun k ↦ -Real.log (prob p k)
  let X : ℕ → Ω → ℝ := fun i ω ↦ g (Z i ω)
  have hg_meas : Measurable g := measurable_of_countable g
  have hX_indep : iIndepFun X P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ by
    have hZ : IdentDistrib (Z i) (Z 0) P P :=
      ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable,
        (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
    exact hZ.comp hg_meas
  have hsum_g1 : Summable (fun k ↦ prob p k * |g k|) := by
    simpa only [g, abs_neg] using summable_prob_mul_abs_log hsq
  have hsum_g2 : Summable (fun k ↦ prob p k * |(g k) ^ 2|) := by
    have heq : (fun k ↦ prob p k * |(g k) ^ 2|) =
        fun k ↦ prob p k * |Real.log (prob p k)| ^ 2 := by
      ext k
      simp only [g, neg_sq, sq_abs, abs_of_nonneg (sq_nonneg (Real.log (prob p k)))]
    rw [heq]
    exact hsq
  have hX_memLp : MemLp (X 0) 2 P := by
    have hmem_pmf : MemLp g 2 p.toMeasure :=
      (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr (integrable_pmf_nat p hsum_g2)
    rw [← (hlaw 0).map_eq] at hmem_pmf
    exact (memLp_map_measure_iff hg_meas.aestronglyMeasurable (hlaw 0).aemeasurable).mp hmem_pmf
  have hX_mean : P[X 0] = shannonEntropy p := by
    rw [integral_comp_hasLaw_pmf_nat (hlaw 0) hsum_g1, shannonEntropy_def]
    congr 1; ext k; simp [g, Real.negMulLog]
  have hX_sq : P[(X 0) ^ 2] = ∑' k : ℕ, prob p k * (Real.log (prob p k)) ^ 2 := by
    have h := integral_comp_hasLaw_pmf_nat (hlaw 0) hsum_g2
    simpa only [Pi.pow_apply, X, g, neg_sq] using h
  have hX_var : Var[X 0; P] = shannonVar p := by
    rw [variance_eq_sub hX_memLp, hX_sq, hX_mean, shannonVar_def, shannonEntropy_def]
    have hneg : ∑' k : ℕ, Real.negMulLog (prob p k) =
        -(∑' k : ℕ, prob p k * Real.log (prob p k)) := by
      simp_rw [Real.negMulLog, neg_mul]
      rw [tsum_neg]
    rw [hneg, neg_sq]
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p))
      atTop W (fun _ ↦ P) P' := by
    have h := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
      (X := X) (Y := W) (hX_var ▸ hW) hX_memLp hX_indep hX_ident
    simpa only [hX_mean] using h
  have hY_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ √(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p)) P := fun n ↦
    ((aemeasurable_pluginShannonEntropy (fun i ↦ (hlaw i).aemeasurable) n).sub
      aemeasurable_const).const_mul _
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt hY_meas ?_
  intro ε hε
  have hsum_negMulLog : Summable (fun k : ℕ ↦ Real.negMulLog (prob p k)) := by
    simpa only [Real.negMulLog, neg_mul] using (summable_prob_mul_log hsq).neg
  -- Bound the L1 distance by `K n / √n - √n * ∑_{k ≥ K n} p_k log p_k → 0`.
  have hL1_le : ∀ n : ℕ, 0 < n →
      ∫ ω, |√(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p) -
        (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p)| ∂P ≤
        (K n : ℝ) / √(n : ℝ) -
          √(n : ℝ) * ∑' k : {k : ℕ // K n ≤ k}, prob p k * Real.log (prob p k) := by
    intro n hn
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsqrt_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hae_eq : (fun ω ↦ |√(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p) -
        (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p)|) =ᵐ[P]
        fun ω ↦ √(n : ℝ) * ∑' k : ℕ, klBregman (empProb Z n ω k) (prob p k) := by
      filter_upwards [ae_empProb_eq_zero_of_prob_eq_zero hlaw] with ω hω
      have hkl := tsum_klBregman_eq hn (hω n)
      have hkl_nonneg : 0 ≤ ∑' k : ℕ, klBregman (empProb Z n ω k) (prob p k) :=
        tsum_nonneg fun k ↦ klBregman_nonneg (empProb_nonneg Z n ω k) (prob_nonneg p k)
      have hdiff : √(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p) -
          (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p) =
          -(√(n : ℝ) * ∑' k : ℕ, klBregman (empProb Z n ω k) (prob p k)) := by
        rw [hkl]
        have hlin : (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p) =
            √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω - shannonEntropy p) := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hsqrt_pos.ne', hn0]
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [hlin]
        dsimp only [X, g]
        ring
      rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hsqrt_pos.le hkl_nonneg)]
    rw [integral_congr_ae hae_eq, integral_const_mul]
    have hsum_int : Summable (fun k : ℕ ↦ ∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P) :=
      Summable.of_nonneg_of_le
        (fun k ↦ integral_nonneg fun ω ↦
          klBregman_nonneg (empProb_nonneg Z n ω k) (prob_nonneg p k))
        (fun k ↦ integral_klBregman_le_negMulLog hlaw hn k)
        hsum_negMulLog
    have hint_tsum : ∫ ω, (∑' k : ℕ, klBregman (empProb Z n ω k) (prob p k)) ∂P =
        ∑' k : ℕ, ∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P := by
      refine MeasureTheory.integral_tsum
        (fun k ↦ (integrable_klBregman hlaw n k).aestronglyMeasurable) ?_
      have hlint : ∀ k : ℕ, ∫⁻ ω, ‖klBregman (empProb Z n ω k) (prob p k)‖ₑ ∂P =
          ENNReal.ofReal (∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P) := fun k ↦ by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_klBregman hlaw n k)]
        congr 1
        refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (klBregman_nonneg (empProb_nonneg Z n ω k)
          (prob_nonneg p k))]
      simp_rw [hlint]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ integral_nonneg fun ω ↦
          klBregman_nonneg (empProb_nonneg Z n ω k) (prob_nonneg p k))
        hsum_int]
      exact ENNReal.ofReal_ne_top
    rw [hint_tsum, tsum_nat_eq_sum_range_add_tail hsum_int (K n)]
    have hhead : ∑ k ∈ Finset.range (K n), ∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P ≤
        (K n : ℝ) / (n : ℝ) := by
      calc ∑ k ∈ Finset.range (K n), ∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P
          ≤ ∑ _k ∈ Finset.range (K n), (1 / (n : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ integral_klBregman_le_inv hindep hlaw hn k
        _ = (K n : ℝ) / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    have htail_le : ∑' k : {k : ℕ // K n ≤ k},
        ∫ ω, klBregman (empProb Z n ω k.1) (prob p k.1) ∂P ≤
        -(∑' k : {k : ℕ // K n ≤ k}, prob p k.1 * Real.log (prob p k.1)) := by
      have hs1 : Summable (fun k : {k : ℕ // K n ≤ k} ↦
          ∫ ω, klBregman (empProb Z n ω k.1) (prob p k.1) ∂P) :=
        hsum_int.subtype _
      have hs2 : Summable (fun k : {k : ℕ // K n ≤ k} ↦ Real.negMulLog (prob p k.1)) :=
        hsum_negMulLog.subtype _
      calc ∑' k : {k : ℕ // K n ≤ k}, ∫ ω, klBregman (empProb Z n ω k.1) (prob p k.1) ∂P
          ≤ ∑' k : {k : ℕ // K n ≤ k}, Real.negMulLog (prob p k.1) :=
            hs1.tsum_le_tsum (fun k ↦ integral_klBregman_le_negMulLog hlaw hn k.1) hs2
        _ = -(∑' k : {k : ℕ // K n ≤ k}, prob p k.1 * Real.log (prob p k.1)) := by
            simp_rw [Real.negMulLog, neg_mul]
            rw [tsum_neg]
    have hmul_head : √(n : ℝ) * ((K n : ℝ) / (n : ℝ)) = (K n : ℝ) / √(n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hsqrt_pos.ne', hn0]
      nlinarith [hsqrt_sq]
    calc √(n : ℝ) *
          ((∑ k ∈ Finset.range (K n), ∫ ω, klBregman (empProb Z n ω k) (prob p k) ∂P) +
            ∑' k : {k : ℕ // K n ≤ k}, ∫ ω, klBregman (empProb Z n ω k.1) (prob p k.1) ∂P)
        ≤ √(n : ℝ) * ((K n : ℝ) / (n : ℝ) +
            (-(∑' k : {k : ℕ // K n ≤ k}, prob p k.1 * Real.log (prob p k.1)))) := by
          gcongr
      _ = (K n : ℝ) / √(n : ℝ) -
            √(n : ℝ) * ∑' k : {k : ℕ // K n ≤ k}, prob p k.1 * Real.log (prob p k.1) := by
          rw [mul_add, hmul_head]; ring
  -- Apply Markov's inequality and squeeze to 0.
  have hupper_tendsto : Tendsto
      (fun (n : ℕ) ↦ ε⁻¹ * ((K n : ℝ) / √(n : ℝ) -
        √(n : ℝ) * ∑' k : {k : ℕ // K n ≤ k}, prob p k.1 * Real.log (prob p k.1)))
      atTop (𝓝 0) := by
    simpa using (hK_div.sub hK_tail).const_mul ε⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hX_int : ∀ i, Integrable (X i) P := fun i ↦
    ((hX_ident i).memLp_iff.mpr hX_memLp).integrable one_le_two
  have hint_diff : Integrable
      (fun ω ↦ |√(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p) -
        (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p)|) P := by
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
      integrable_finsetSum (Finset.range n) fun i _ ↦ hX_int i
    have h1 : Integrable
        (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p)) P :=
      (hsum_int.sub (integrable_const _)).const_mul _
    have h2 : Integrable
        (fun ω ↦ √(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p)) P := by
      refine Integrable.of_bound (hY_meas n).aestronglyMeasurable
        (√(n : ℝ) * (2 * (n : ℝ) + shannonEntropy p)) (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      have hH_nonneg : 0 ≤ pluginShannonEntropy Z n ω := by
        rw [pluginShannonEntropy_def]
        exact tsum_nonneg fun k ↦ Real.negMulLog_nonneg (empProb_nonneg Z n ω k)
          (empProb_le_one Z n ω k)
      have hH_le : pluginShannonEntropy Z n ω ≤ 2 * (n : ℝ) := by
        rw [pluginShannonEntropy_def,
          tsum_eq_sum_obsSupport Real.negMulLog Real.negMulLog_zero Z n ω]
        calc ∑ k ∈ obsSupport Z n ω, Real.negMulLog (empProb Z n ω k)
            ≤ ∑ _k ∈ obsSupport Z n ω, (2 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hle := negMulLog_le_two_mul_sqrt (empProb_nonneg Z n ω k)
                (empProb_le_one Z n ω k)
              have hsq1 : √(empProb Z n ω k) ≤ 1 := Real.sqrt_le_one.mpr (empProb_le_one Z n ω k)
              linarith
          _ = ((obsSupport Z n ω).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * 2 := by
              gcongr
              exact_mod_cast card_obsSupport_le Z n ω
          _ = 2 * (n : ℝ) := by ring
      rw [abs_le]
      constructor <;> linarith [shannonEntropy_nonneg p]
    exact (h2.sub h1).abs
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun _ ↦ abs_nonneg _) hint_diff ε
  have hdist_eq : {ω | ε ≤ dist (√(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p))
      ((√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p))} =
      {ω | ε ≤ |√(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p) -
        (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p)|} := by
    ext ω; simp [Real.dist_eq]
  rw [hdist_eq]
  calc P.real {ω | ε ≤ |√(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p) -
          (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p)|}
      ≤ ε⁻¹ * ∫ ω, |√(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p) -
          (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * shannonEntropy p)| ∂P := by
        rw [inv_mul_eq_div, le_div_iff₀' hε]
        exact hmarkov
    _ ≤ ε⁻¹ * ((K n : ℝ) / √(n : ℝ) -
          √(n : ℝ) * ∑' k : {k : ℕ // K n ≤ k}, prob p k.1 * Real.log (prob p k.1)) :=
        mul_le_mul_of_nonneg_left (hL1_le n (Nat.pos_of_ne_zero (by omega))) (inv_nonneg.mpr hε.le)

/-! ### Elementary Monotone-vs-Log Tail Bounds and Variance Consistency -/

private lemma negMulLog_tail_bound {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ Real.exp (-1))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.negMulLog q ≤ Real.negMulLog p + q * (-Real.log p) := by
  have hp_le1 : p ≤ 1 := hp1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlogp_neg : Real.log p ≤ -1 := by
    have := Real.log_le_log hp0 hp1
    rwa [Real.log_exp] at this
  rcases le_or_gt q p with hqp | hpq
  · rcases eq_or_lt_of_le hq0 with rfl | hqpos
    · simp [Real.negMulLog_nonneg hp0.le hp_le1]
    · have hmono : MonotoneOn Real.negMulLog (Set.Icc q p) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc q p)
          Real.continuous_negMulLog.continuousOn ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          have hxpos : 0 < x := lt_trans hqpos hx.1
          have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
          have hneg := ((hasDerivAt_id x).fun_mul hlog).fun_neg
          have hfun : (fun i : ℝ ↦ -(id i * Real.log i)) = Real.negMulLog := by
            ext t; simp [Real.negMulLog]
          rw [hfun] at hneg
          exact hneg.differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxpos : 0 < x := lt_trans hqpos hx.1
          have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
          have hneg := ((hasDerivAt_id x).fun_mul hlog).fun_neg
          have hfun : (fun i : ℝ ↦ -(id i * Real.log i)) = Real.negMulLog := by
            ext t; simp [Real.negMulLog]
          rw [hfun] at hneg
          rw [hneg.deriv]
          have hxlog : Real.log x ≤ -1 := (Real.log_le_log hxpos hx.2.le).trans hlogp_neg
          have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
          dsimp only [id]
          linarith
      have hle := hmono ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
      have hnonneg : 0 ≤ q * (-Real.log p) := mul_nonneg hq0 (by linarith)
      linarith
  · have hlog_le : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq.le
    have h1 : Real.negMulLog q ≤ q * (-Real.log p) := by
      rw [Real.negMulLog]
      have := mul_le_mul_of_nonneg_left hlog_le hq0
      linarith
    have h2 : 0 ≤ Real.negMulLog p := Real.negMulLog_nonneg hp0.le hp_le1
    linarith

private lemma mul_sq_log_tail_bound {p q : ℝ} (hp0 : 0 < p) (hp2 : p ≤ Real.exp (-2))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q * (Real.log q) ^ 2 ≤ p * (Real.log p) ^ 2 + q * (Real.log p) ^ 2 := by
  have hlogp_le : Real.log p ≤ -2 := by
    have := Real.log_le_log hp0 hp2
    rwa [Real.log_exp] at this
  rcases le_or_gt q p with hqp | hpq
  · rcases eq_or_lt_of_le hq0 with rfl | hqpos
    · simp only [zero_mul, add_zero]
      positivity
    · let f : ℝ → ℝ := fun x ↦ x * (Real.log x) ^ 2
      have hf_deriv : ∀ x : ℝ, 0 < x →
          HasDerivAt f (Real.log x * (Real.log x + 2)) x := fun x hxpos ↦ by
        have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
        have hlogsq : HasDerivAt (fun t ↦ (Real.log t) ^ 2) (2 * Real.log x * x⁻¹) x := by
          simpa [pow_one] using hlog.fun_pow 2
        have hmul := (hasDerivAt_id x).fun_mul hlogsq
        refine hmul.congr_deriv ?_
        dsimp only [id]
        field_simp [hxpos.ne']
      have hmono : MonotoneOn f (Set.Icc q p) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc q p) ?_ ?_ ?_
        · intro x hx
          exact (hf_deriv x (lt_of_lt_of_le hqpos hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hf_deriv x (lt_trans hqpos hx.1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxpos : 0 < x := lt_trans hqpos hx.1
          rw [(hf_deriv x hxpos).deriv]
          have hxlog : Real.log x ≤ -2 := (Real.log_le_log hxpos hx.2.le).trans hlogp_le
          nlinarith
      have hle := hmono ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
      dsimp only [f] at hle
      have hnonneg : 0 ≤ q * (Real.log p) ^ 2 := mul_nonneg hq0 (sq_nonneg _)
      linarith
  · have hlog_le : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq.le
    have hlogq_nonpos : Real.log q ≤ 0 := Real.log_nonpos hq0 hq1
    have hsq_le : (Real.log q) ^ 2 ≤ (Real.log p) ^ 2 := by nlinarith
    have h1 : q * (Real.log q) ^ 2 ≤ q * (Real.log p) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le hq0
    have h2 : 0 ≤ p * (Real.log p) ^ 2 := mul_nonneg hp0.le (sq_nonneg _)
    linarith

private lemma continuousOn_mul_sq_log :
    ContinuousOn (fun x : ℝ ↦ x * (Real.log x) ^ 2) (Set.Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 ((ε / 16) ^ 2), by positivity, fun y hy hdist ↦ ?_⟩
    simp only [Real.dist_eq, sub_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at hdist ⊢
    rw [abs_of_nonneg (mul_nonneg hy.1 (sq_nonneg _))]
    have hbound : y * (Real.log y) ^ 2 ≤ 16 * √y := by
      simpa [sq_abs] using mul_sq_abs_log_le_sixteen_mul_sqrt hy.1 hy.2
    have hylt : y < (ε / 16) ^ 2 := by
      rw [abs_of_nonneg hy.1] at hdist
      exact lt_of_lt_of_le hdist (min_le_right _ _)
    have hsqrt_lt : √y < ε / 16 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hylt
    linarith
  · have hcont : ContinuousAt (fun t : ℝ ↦ t * (Real.log t) ^ 2) x :=
      continuousAt_id.mul ((Real.continuousAt_log hxpos.ne').pow 2)
    exact hcont.continuousWithinAt

private lemma tendsto_integral_abs_tsum_empProb_sub [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : PMF ℕ} {Z : ℕ → Ω → ℕ}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    {φ ψ : ℝ → ℝ} {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hφ0 : φ 0 = 0)
    (hφ_nonneg : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ φ x)
    (hφ_le : ∀ x, 0 ≤ x → x ≤ 1 → φ x ≤ M)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 1))
    (hφ_tail : ∀ x y, 0 < x → x ≤ c → 0 ≤ y → y ≤ 1 → φ y ≤ φ x + y * ψ x)
    (hψ_nonneg : ∀ x, 0 < x → x ≤ c → 0 ≤ ψ x)
    (hsum_φ : Summable (fun k : ℕ ↦ φ (prob p k)))
    (hsum_ψ : Summable (fun k : ℕ ↦ prob p k * ψ (prob p k))) :
    Tendsto (fun n ↦ ∫ ω, |(∑' k : ℕ, φ (empProb Z n ω k)) - ∑' k : ℕ, φ (prob p k)| ∂P)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose a cutoff `N` where `prob p k ≤ c` and both tails are `< ε / 6`.
  have hp_zero : Tendsto (prob p) atTop (𝓝 0) := (summable_prob p).tendsto_atTop_zero
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hp_zero) c hc
  have htail_φ : Tendsto (fun N ↦ ∑' k : {k : ℕ // N ≤ k}, φ (prob p k.1)) atTop (𝓝 0) := by
    have hsub : (fun N ↦ ∑' k : {k : ℕ // N ≤ k}, φ (prob p k.1)) =
        fun N ↦ (∑' k : ℕ, φ (prob p k)) - ∑ k ∈ Finset.range N, φ (prob p k) := funext fun N ↦ by
      linarith [tsum_nat_eq_sum_range_add_tail hsum_φ N]
    rw [hsub]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, φ (prob p k))).sub hsum_φ.hasSum.tendsto_sum_nat
  have htail_ψ : Tendsto (fun N ↦ ∑' k : {k : ℕ // N ≤ k}, prob p k.1 * ψ (prob p k.1))
      atTop (𝓝 0) := by
    have hsub : (fun N ↦ ∑' k : {k : ℕ // N ≤ k}, prob p k.1 * ψ (prob p k.1)) =
        fun N ↦ (∑' k : ℕ, prob p k * ψ (prob p k)) -
          ∑ k ∈ Finset.range N, prob p k * ψ (prob p k) := funext fun N ↦ by
      linarith [tsum_nat_eq_sum_range_add_tail hsum_ψ N]
    rw [hsub]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, prob p k * ψ (prob p k))).sub
        hsum_ψ.hasSum.tendsto_sum_nat
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htail_φ) (ε / 6) (by positivity)
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp htail_ψ) (ε / 6) (by positivity)
  let N : ℕ := max N₁ (max N₂ N₃)
  have hp_le_c : ∀ k, N ≤ k → prob p k ≤ c := fun k hk ↦ by
    have h1 := hN₁ k (le_trans (le_max_left _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg p k)] at h1
    exact h1.le
  have htail_φ_lt : ∑' k : {k : ℕ // N ≤ k}, φ (prob p k.1) < ε / 6 := by
    have h1 := hN₂ N (le_trans (le_max_left _ _) (le_max_right _ _))
    have hnonneg : 0 ≤ ∑' k : {k : ℕ // N ≤ k}, φ (prob p k.1) :=
      tsum_nonneg fun k ↦ hφ_nonneg _ (prob_nonneg p k.1) (prob_le_one p k.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    exact h1
  have htail_ψ_lt : ∑' k : {k : ℕ // N ≤ k},
      (if prob p k.1 = 0 then (0 : ℝ) else prob p k.1 * ψ (prob p k.1)) < ε / 6 := by
    have heq : (fun k : {k : ℕ // N ≤ k} ↦
        if prob p k.1 = 0 then (0 : ℝ) else prob p k.1 * ψ (prob p k.1)) =
        fun k : {k : ℕ // N ≤ k} ↦ prob p k.1 * ψ (prob p k.1) := by
      ext k; split_ifs with hk0
      · simp [hk0]
      · rfl
    rw [heq]
    have h1 := hN₃ N (le_trans (le_max_right _ _) (le_max_right _ _))
    have hnonneg : 0 ≤ ∑' k : {k : ℕ // N ≤ k}, prob p k.1 * ψ (prob p k.1) := by
      refine tsum_nonneg fun k ↦ ?_
      rcases eq_or_lt_of_le (prob_nonneg p k.1) with hk0 | hkpos
      · simp [← hk0]
      · exact mul_nonneg hkpos.le (hψ_nonneg _ hkpos (hp_le_c k.1 k.2))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    exact h1
  -- For each head index `k < N`, get a continuity modulus `δ k > 0`.
  let η : ℝ := ε / (4 * ((N : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hδ_ex : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, |y - prob p k| < δ → |φ y - φ (prob p k)| < η := fun k ↦ by
    have hcont := hφ_cont (prob p k) ⟨prob_nonneg p k, prob_le_one p k⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont
    obtain ⟨δ, hδpos, hδ⟩ := hcont η hη
    exact ⟨δ, hδpos, fun y hy hlt ↦ hδ hy (by simpa [Real.dist_eq] using hlt)⟩
  choose δ hδ_pos hδ_spec using hδ_ex
  let C_head : ℝ := ∑ k ∈ Finset.range N, 2 * M / (δ k) ^ 2
  have hC_nonneg : 0 ≤ C_head :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg zero_le_two hM) (sq_nonneg _)
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (4 * C_head / ε)
  refine ⟨max 1 N₄, fun n hn ↦ ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hn)
  have hmeas_sum : AEMeasurable (fun ω ↦ ∑' k : ℕ, φ (empProb Z n ω k)) P :=
    aemeasurable_of_factors_through_tuple (fun i ↦ (hlaw i).aemeasurable) n
      (F := fun x ↦ ∑' k : ℕ,
        φ (((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ) / (n : ℝ)))
      fun ω ↦ by simp_rw [empProb_eq_fin_card]
  have hint_lhs : Integrable
      (fun ω ↦ |(∑' k : ℕ, φ (empProb Z n ω k)) - ∑' k : ℕ, φ (prob p k)|) P := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp_aemeasurable
        (hmeas_sum.sub aemeasurable_const)).aestronglyMeasurable
      ((n : ℝ) * M + |∑' k : ℕ, φ (prob p k)|) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h1 : 0 ≤ ∑' k : ℕ, φ (empProb Z n ω k) :=
      tsum_nonneg fun k ↦ hφ_nonneg _ (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k)
    have h2 : ∑' k : ℕ, φ (empProb Z n ω k) ≤ (n : ℝ) * M := by
      rw [tsum_eq_sum_obsSupport φ hφ0 Z n ω]
      calc ∑ k ∈ obsSupport Z n ω, φ (empProb Z n ω k)
          ≤ ∑ _k ∈ obsSupport Z n ω, M :=
            Finset.sum_le_sum fun k _ ↦ hφ_le _ (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k)
        _ = ((obsSupport Z n ω).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * M := by
            gcongr
            exact_mod_cast card_obsSupport_le Z n ω
    have htri := abs_sub (∑' k : ℕ, φ (empProb Z n ω k)) (∑' k : ℕ, φ (prob p k))
    rw [abs_of_nonneg h1] at htri
    linarith
  let ψ' : ℕ → ℝ := fun k ↦ if prob p k = 0 then 0 else ψ (prob p k)
  let tail_pop : ℝ := ∑' k : {k : ℕ // N ≤ k}, φ (prob p k.1)
  let R : Ω → ℝ := fun ω ↦
    (∑ k ∈ Finset.range N, (η + (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2)) +
      (∑' k : {k : ℕ // N ≤ k}, empProb Z n ω k.1 * ψ' k.1) + 2 * tail_pop
  have hae_le : ∀ᵐ ω ∂P,
      |(∑' k : ℕ, φ (empProb Z n ω k)) - ∑' k : ℕ, φ (prob p k)| ≤ R ω := by
    filter_upwards [ae_empProb_eq_zero_of_prob_eq_zero hlaw] with ω hω
    have hsum_emp : Summable (fun k : ℕ ↦ φ (empProb Z n ω k)) :=
      summable_of_ne_finset_zero (s := obsSupport Z n ω) fun k hk ↦ by
        rw [empProb_eq_zero_of_notMem_obsSupport Z n ω hk, hφ0]
    rw [tsum_nat_eq_sum_range_add_tail hsum_emp N, tsum_nat_eq_sum_range_add_tail hsum_φ N]
    have hhead_pt : ∀ k ∈ Finset.range N,
        |φ (empProb Z n ω k) - φ (prob p k)| ≤
          η + (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2 := fun k _ ↦ by
      by_cases hlt : |empProb Z n ω k - prob p k| < δ k
      · have h1 := hδ_spec k (empProb Z n ω k)
          ⟨empProb_nonneg Z n ω k, empProb_le_one Z n ω k⟩ hlt
        have h2 : 0 ≤ (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2 :=
          mul_nonneg (div_nonneg (mul_nonneg zero_le_two hM) (sq_nonneg _)) (sq_nonneg _)
        linarith
      · push Not at hlt
        have hsq1 : 1 ≤ (empProb Z n ω k - prob p k) ^ 2 / (δ k) ^ 2 := by
          rw [one_le_div (sq_pos_of_pos (hδ_pos k))]
          simpa [sq_abs] using pow_le_pow_left₀ (hδ_pos k).le hlt 2
        have h2M : |φ (empProb Z n ω k) - φ (prob p k)| ≤ 2 * M := by
          rw [abs_le]
          constructor <;> linarith [hφ_nonneg _ (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k),
            hφ_le _ (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k),
            hφ_nonneg _ (prob_nonneg p k) (prob_le_one p k),
            hφ_le _ (prob_nonneg p k) (prob_le_one p k)]
        have h3 : 2 * M ≤ (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq1 (mul_nonneg zero_le_two hM)
          linarith [show (2 * M) * ((empProb Z n ω k - prob p k) ^ 2 / (δ k) ^ 2) =
            (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2 by ring]
        linarith
    have htail_pt : ∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1) ≤
        tail_pop + ∑' k : {k : ℕ // N ≤ k}, empProb Z n ω k.1 * ψ' k.1 := by
      have hs_emp : Summable (fun k : {k : ℕ // N ≤ k} ↦ φ (empProb Z n ω k.1)) :=
        hsum_emp.subtype _
      have hs_pop : Summable (fun k : {k : ℕ // N ≤ k} ↦ φ (prob p k.1)) := hsum_φ.subtype _
      have hs_psi : Summable (fun k : {k : ℕ // N ≤ k} ↦ empProb Z n ω k.1 * ψ' k.1) := by
        have hs_all : Summable (fun k : ℕ ↦ empProb Z n ω k * ψ' k) :=
          summable_of_ne_finset_zero (s := obsSupport Z n ω) fun k hk ↦ by
            rw [empProb_eq_zero_of_notMem_obsSupport Z n ω hk, zero_mul]
        exact hs_all.subtype _
      rw [← hs_pop.tsum_add hs_psi]
      refine hs_emp.tsum_le_tsum (fun k ↦ ?_) (hs_pop.add hs_psi)
      rcases eq_or_lt_of_le (prob_nonneg p k.1) with hk0 | hkpos
      · have hy0 : empProb Z n ω k.1 = 0 := hω n k.1 hk0.symm
        simp [hy0, ← hk0, hφ0, ψ']
      · simp only [ψ', ite_eq_right_iff.mpr fun h ↦ absurd h hkpos.ne']
        exact hφ_tail (prob p k.1) (empProb Z n ω k.1) hkpos (hp_le_c k.1 k.2)
          (empProb_nonneg Z n ω k.1) (empProb_le_one Z n ω k.1)
    have ht1 : 0 ≤ ∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1) :=
      tsum_nonneg fun k ↦ hφ_nonneg _ (empProb_nonneg Z n ω k.1) (empProb_le_one Z n ω k.1)
    have ht2 : 0 ≤ tail_pop :=
      tsum_nonneg fun k ↦ hφ_nonneg _ (prob_nonneg p k.1) (prob_le_one p k.1)
    have hsplit : |(∑ k ∈ Finset.range N, φ (empProb Z n ω k)) +
          (∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1)) -
          ((∑ k ∈ Finset.range N, φ (prob p k)) + tail_pop)| ≤
        (∑ k ∈ Finset.range N, |φ (empProb Z n ω k) - φ (prob p k)|) +
          (∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1)) + tail_pop := by
      have hre : (∑ k ∈ Finset.range N, φ (empProb Z n ω k)) +
            (∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1)) -
            ((∑ k ∈ Finset.range N, φ (prob p k)) + tail_pop) =
          (∑ k ∈ Finset.range N, (φ (empProb Z n ω k) - φ (prob p k))) +
            ((∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1)) - tail_pop) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hre]
      calc |(∑ k ∈ Finset.range N, (φ (empProb Z n ω k) - φ (prob p k))) +
              ((∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1)) - tail_pop)|
          ≤ |∑ k ∈ Finset.range N, (φ (empProb Z n ω k) - φ (prob p k))| +
              |(∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1)) - tail_pop| :=
            abs_add_le _ _
        _ ≤ (∑ k ∈ Finset.range N, |φ (empProb Z n ω k) - φ (prob p k)|) +
              ((∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1)) + tail_pop) := by
            gcongr
            · exact Finset.abs_sum_le_sum_abs _ _
            · rw [abs_le]; constructor <;> linarith
        _ = (∑ k ∈ Finset.range N, |φ (empProb Z n ω k) - φ (prob p k)|) +
              (∑' k : {k : ℕ // N ≤ k}, φ (empProb Z n ω k.1)) + tail_pop := by ring
    dsimp only [R]
    linarith [Finset.sum_le_sum hhead_pt, htail_pt, hsplit]
  -- Integrate `R`.
  have hint_head_term : ∀ k : ℕ, Integrable
      (fun ω ↦ η + (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2) P := fun k ↦ by
    refine (integrable_const η).add ((Integrable.of_bound
      (((aemeasurable_empProb (fun i ↦ (hlaw i).aemeasurable) n k).sub
        aemeasurable_const).pow_const 2).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |empProb Z n ω k - prob p k| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [empProb_nonneg Z n ω k, empProb_le_one Z n ω k,
              prob_nonneg p k, prob_le_one p k]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2)).const_mul _)
  have hint_tail_term : ∀ k : {k : ℕ // N ≤ k},
      Integrable (fun ω ↦ empProb Z n ω k.1 * ψ' k.1) P := fun k ↦
    (Integrable.of_bound
      (aemeasurable_empProb (fun i ↦ (hlaw i).aemeasurable) n k.1).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (empProb_nonneg Z n ω k.1)]
        exact empProb_le_one Z n ω k.1)).mul_const _
  have hψ'_nonneg : ∀ k : {k : ℕ // N ≤ k}, 0 ≤ ψ' k.1 := fun k ↦ by
    dsimp only [ψ']
    split_ifs with hk0
    · exact le_rfl
    · exact hψ_nonneg _ (lt_of_le_of_ne (prob_nonneg p k.1) (Ne.symm hk0)) (hp_le_c k.1 k.2)
  have hsum_tail_int : Summable
      (fun k : {k : ℕ // N ≤ k} ↦ ∫ ω, empProb Z n ω k.1 * ψ' k.1 ∂P) := by
    have heq : (fun k : {k : ℕ // N ≤ k} ↦ ∫ ω, empProb Z n ω k.1 * ψ' k.1 ∂P) =
        fun k : {k : ℕ // N ≤ k} ↦ prob p k.1 * ψ (prob p k.1) := by
      ext k
      rw [integral_mul_const, integral_empProb hlaw hn1 k.1]
      dsimp only [ψ']
      split_ifs with hk0
      · simp [hk0]
      · rfl
    rw [heq]
    exact hsum_ψ.subtype _
  have htail_lint_ne_top :
      ∑' k : {k : ℕ // N ≤ k}, ∫⁻ ω, ‖empProb Z n ω k.1 * ψ' k.1‖ₑ ∂P ≠ ⊤ := by
    have hlint : ∀ k : {k : ℕ // N ≤ k},
        ∫⁻ ω, ‖empProb Z n ω k.1 * ψ' k.1‖ₑ ∂P =
          ENNReal.ofReal (∫ ω, empProb Z n ω k.1 * ψ' k.1 ∂P) := fun k ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_tail_term k)]
      congr 1
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (empProb_nonneg Z n ω k.1) (hψ'_nonneg k))]
    simp_rw [hlint]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ integral_nonneg fun ω ↦ mul_nonneg (empProb_nonneg Z n ω k.1) (hψ'_nonneg k))
      hsum_tail_int]
    exact ENNReal.ofReal_ne_top
  have hint_tail_sum : Integrable
      (fun ω ↦ ∑' k : {k : ℕ // N ≤ k}, empProb Z n ω k.1 * ψ' k.1) P := by
    have hmeas_tail : AEMeasurable
        (fun ω ↦ ∑' k : {k : ℕ // N ≤ k}, empProb Z n ω k.1 * ψ' k.1) P :=
      aemeasurable_of_factors_through_tuple (fun i ↦ (hlaw i).aemeasurable) n
        (F := fun x ↦ ∑' k : {k : ℕ // N ≤ k},
          (((Finset.univ.filter fun i : Fin n ↦ x i = k.1).card : ℝ) / (n : ℝ)) * ψ' k.1)
        fun ω ↦ by simp_rw [empProb_eq_fin_card]
    refine ⟨hmeas_tail.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have henorm : ∀ ω, ‖∑' k : {k : ℕ // N ≤ k}, empProb Z n ω k.1 * ψ' k.1‖ₑ =
        ∑' k : {k : ℕ // N ≤ k}, ‖empProb Z n ω k.1 * ψ' k.1‖ₑ := fun ω ↦ by
      have hs_all : Summable (fun k : ℕ ↦ empProb Z n ω k * ψ' k) :=
        summable_of_ne_finset_zero (s := obsSupport Z n ω) fun k hk ↦ by
          rw [empProb_eq_zero_of_notMem_obsSupport Z n ω hk, zero_mul]
      have hnn : ∀ k : {k : ℕ // N ≤ k}, 0 ≤ empProb Z n ω k.1 * ψ' k.1 := fun k ↦
        mul_nonneg (empProb_nonneg Z n ω k.1) (hψ'_nonneg k)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg hnn),
        ENNReal.ofReal_tsum_of_nonneg hnn (hs_all.subtype _)]
      congr 1; ext k
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn k)]
    simp_rw [henorm]
    rw [lintegral_tsum fun k ↦ (hint_tail_term k).aestronglyMeasurable.eNorm]
    exact lt_top_iff_ne_top.mpr htail_lint_ne_top
  have hint_head_sum : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range N,
        (η + (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2)) P :=
    integrable_finsetSum (Finset.range N) fun k _ ↦ hint_head_term k
  have hint_ht : Integrable
      (fun ω ↦ (∑ k ∈ Finset.range N,
          (η + (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2)) +
        ∑' k : {k : ℕ // N ≤ k}, empProb Z n ω k.1 * ψ' k.1) P :=
    hint_head_sum.add hint_tail_sum
  have hint_R : Integrable R P := hint_ht.add (integrable_const _)
  have hint_R_eval : ∫ ω, R ω ∂P ≤ (3 / 4 : ℝ) * ε + C_head / (n : ℝ) := by
    dsimp only [R]
    rw [integral_add hint_ht (integrable_const _),
      integral_add hint_head_sum hint_tail_sum,
      integral_finsetSum (Finset.range N) fun k _ ↦ hint_head_term k,
      MeasureTheory.integral_tsum (fun k ↦ (hint_tail_term k).aestronglyMeasurable)
        htail_lint_ne_top,
      integral_const, probReal_univ, one_smul]
    have hhead_le : ∑ k ∈ Finset.range N,
        ∫ ω, (η + (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2) ∂P ≤
        (N : ℝ) * η + C_head / (n : ℝ) := by
      have hterm_le : ∀ k ∈ Finset.range N,
          ∫ ω, (η + (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2) ∂P ≤
            η + (2 * M / (δ k) ^ 2) / (n : ℝ) := fun k _ ↦ by
        have hint_sq : Integrable (fun ω ↦ (empProb Z n ω k - prob p k) ^ 2) P :=
          Integrable.of_bound
            (((aemeasurable_empProb (fun i ↦ (hlaw i).aemeasurable) n k).sub
              aemeasurable_const).pow_const 2).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have h1 : |empProb Z n ω k - prob p k| ≤ 1 := by
                  rw [abs_le]
                  constructor <;> linarith [empProb_nonneg Z n ω k, empProb_le_one Z n ω k,
                    prob_nonneg p k, prob_le_one p k]
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2)
        rw [integral_add (integrable_const η) (hint_sq.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_sq_empProb_sub hindep hlaw hn1 k]
        have hle1 : prob p k * (1 - prob p k) ≤ 1 := by
          nlinarith [prob_nonneg p k, prob_le_one p k]
        have hdiv_le : prob p k * (1 - prob p k) / (n : ℝ) ≤ (n : ℝ)⁻¹ := by
          simpa [one_div] using div_le_div_of_nonneg_right hle1 (Nat.cast_nonneg n)
        have hmul_le : (2 * M / (δ k) ^ 2) * (prob p k * (1 - prob p k) / (n : ℝ)) ≤
            (2 * M / (δ k) ^ 2) / (n : ℝ) := by
          rw [div_eq_mul_inv (2 * M / (δ k) ^ 2)]
          exact mul_le_mul_of_nonneg_left hdiv_le
            (div_nonneg (mul_nonneg zero_le_two hM) (sq_nonneg _))
        linarith
      calc ∑ k ∈ Finset.range N,
            ∫ ω, (η + (2 * M / (δ k) ^ 2) * (empProb Z n ω k - prob p k) ^ 2) ∂P
          ≤ ∑ k ∈ Finset.range N, (η + (2 * M / (δ k) ^ 2) / (n : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = (N : ℝ) * η + C_head / (n : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.sum_div]
    have htail_eval : ∑' k : {k : ℕ // N ≤ k}, ∫ ω, empProb Z n ω k.1 * ψ' k.1 ∂P < ε / 6 := by
      have heq : (fun k : {k : ℕ // N ≤ k} ↦ ∫ ω, empProb Z n ω k.1 * ψ' k.1 ∂P) =
          fun k : {k : ℕ // N ≤ k} ↦
            if prob p k.1 = 0 then (0 : ℝ) else prob p k.1 * ψ (prob p k.1) := by
        ext k
        rw [integral_mul_const, integral_empProb hlaw hn1 k.1]
        dsimp only [ψ']
        split_ifs with hk0
        · simp [hk0]
        · rfl
      rw [heq]
      exact htail_ψ_lt
    have hNη : (N : ℝ) * η < ε / 4 := by
      dsimp only [η]
      have hpos : (0 : ℝ) < 4 * ((N : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    linarith [hhead_le, htail_eval, htail_φ_lt, hNη]
  have hC_lt : C_head / (n : ℝ) < ε / 4 := by
    have hn_gt : 4 * C_head / ε < (n : ℝ) :=
      lt_of_lt_of_le hN₄ (by exact_mod_cast le_trans (le_max_right _ _) hn)
    rw [div_lt_iff₀ hε] at hn_gt
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hn1) (by norm_num : (0 : ℝ) < 4)]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hmono := integral_mono_ae hint_lhs hint_R hae_le
  linarith

private lemma tendsto_inProb_of_tendsto_integral_abs [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {c : ℝ}
    (hint : ∀ n, Integrable (fun ω ↦ |Y n ω - c|) P)
    (hL1 : Tendsto (fun n ↦ ∫ ω, |Y n ω - c| ∂P) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |Y n ω - c|}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hL1.const_mul ε⁻¹) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ abs_nonneg _) (hint n) ε
  rw [inv_mul_eq_div, le_div_iff₀' hε]
  exact hmarkov

/-- Consistency in probability of the plug-in Shannon variance estimator `σ̂_n² → σ²`. -/
theorem pluginShannonVar_tendsto_inProb [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : PMF ℕ} {Z : ℕ → Ω → ℕ}
    (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    (hsq : Summable (fun k : ℕ ↦ prob p k * |Real.log (prob p k)| ^ 2)) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |pluginShannonVar Z n ω - shannonVar p|})
      atTop (𝓝 0) := by
  have hsum_negMulLog : Summable (fun k : ℕ ↦ Real.negMulLog (prob p k)) := by
    simpa only [Real.negMulLog, neg_mul] using (summable_prob_mul_log hsq).neg
  have hsum_logsq : Summable (fun k : ℕ ↦ prob p k * (Real.log (prob p k)) ^ 2) :=
    summable_prob_mul_log_sq hsq
  have hL1_H : Tendsto
      (fun n ↦ ∫ ω, |(∑' k : ℕ, Real.negMulLog (empProb Z n ω k)) -
        ∑' k : ℕ, Real.negMulLog (prob p k)| ∂P) atTop (𝓝 0) := by
    refine tendsto_integral_abs_tsum_empProb_sub hindep hlaw
      (φ := Real.negMulLog) (ψ := fun x ↦ -Real.log x) (M := 2) (c := Real.exp (-1))
      (by norm_num) (Real.exp_pos _) Real.negMulLog_zero
      (fun x hx0 hx1 ↦ Real.negMulLog_nonneg hx0 hx1)
      (fun x hx0 hx1 ↦ by
        have h1 := negMulLog_le_two_mul_sqrt hx0 hx1
        have h2 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
        linarith)
      Real.continuous_negMulLog.continuousOn
      (fun x y hx0 hx1 hy0 hy1 ↦ negMulLog_tail_bound hx0 hx1 hy0 hy1)
      (fun x hx0 hx1 ↦ by
        have hlog : Real.log x ≤ -1 := by
          simpa [Real.log_exp] using Real.log_le_log hx0 hx1
        linarith)
      hsum_negMulLog
      (by simpa only [Real.negMulLog, neg_mul, mul_neg] using hsum_negMulLog)
  have hL1_S2 : Tendsto
      (fun n ↦ ∫ ω, |(∑' k : ℕ, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2) -
        ∑' k : ℕ, prob p k * (Real.log (prob p k)) ^ 2| ∂P) atTop (𝓝 0) := by
    refine tendsto_integral_abs_tsum_empProb_sub hindep hlaw
      (φ := fun x ↦ x * (Real.log x) ^ 2) (ψ := fun x ↦ (Real.log x) ^ 2)
      (M := 16) (c := Real.exp (-2)) (by norm_num) (Real.exp_pos _) (by simp)
      (fun x hx0 _ ↦ mul_nonneg hx0 (sq_nonneg _))
      (fun x hx0 hx1 ↦ by
        have h1 : x * (Real.log x) ^ 2 ≤ 16 * √x := by
          simpa [sq_abs] using mul_sq_abs_log_le_sixteen_mul_sqrt hx0 hx1
        have h2 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
        linarith)
      continuousOn_mul_sq_log
      (fun x y hx0 hx2 hy0 hy1 ↦ mul_sq_log_tail_bound hx0 hx2 hy0 hy1)
      (fun _ _ _ ↦ sq_nonneg _)
      hsum_logsq hsum_logsq
  have hP_H : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ ≤ |(∑' k : ℕ, Real.negMulLog (empProb Z n ω k)) -
        ∑' k : ℕ, Real.negMulLog (prob p k)|}) atTop (𝓝 0) := by
    refine tendsto_inProb_of_tendsto_integral_abs (fun n ↦ ?_) hL1_H
    have heq_fun : (fun ω ↦ |(∑' k : ℕ, Real.negMulLog (empProb Z n ω k)) -
        ∑' k : ℕ, Real.negMulLog (prob p k)|) =
        fun ω ↦ |pluginShannonEntropy Z n ω - shannonEntropy p| := by
      ext ω; rw [pluginShannonEntropy_def, shannonEntropy_def]
    rw [heq_fun]
    refine Integrable.of_bound
      (continuous_abs.measurable.comp_aemeasurable
        ((aemeasurable_pluginShannonEntropy (fun i ↦ (hlaw i).aemeasurable) n).sub
          aemeasurable_const)).aestronglyMeasurable
      (2 * (n : ℝ) + shannonEntropy p) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h0 : 0 ≤ pluginShannonEntropy Z n ω := by
      rw [pluginShannonEntropy_def]
      exact tsum_nonneg fun k ↦ Real.negMulLog_nonneg (empProb_nonneg Z n ω k)
        (empProb_le_one Z n ω k)
    have hle : pluginShannonEntropy Z n ω ≤ 2 * (n : ℝ) := by
      rw [pluginShannonEntropy_def,
        tsum_eq_sum_obsSupport Real.negMulLog Real.negMulLog_zero Z n ω]
      calc ∑ k ∈ obsSupport Z n ω, Real.negMulLog (empProb Z n ω k)
          ≤ ∑ _k ∈ obsSupport Z n ω, (2 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            have h1 := negMulLog_le_two_mul_sqrt (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k)
            have h2 : √(empProb Z n ω k) ≤ 1 := Real.sqrt_le_one.mpr (empProb_le_one Z n ω k)
            linarith
        _ = ((obsSupport Z n ω).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * 2 := by
            gcongr
            exact_mod_cast card_obsSupport_le Z n ω
        _ = 2 * (n : ℝ) := by ring
    rw [abs_le]
    constructor <;> linarith [shannonEntropy_nonneg p]
  have hP_S2 : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | δ ≤ |(∑' k : ℕ, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2) -
        ∑' k : ℕ, prob p k * (Real.log (prob p k)) ^ 2|}) atTop (𝓝 0) := by
    refine tendsto_inProb_of_tendsto_integral_abs (fun n ↦ ?_) hL1_S2
    have hmeas : AEMeasurable
        (fun ω ↦ ∑' k : ℕ, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2) P :=
      aemeasurable_of_factors_through_tuple (fun i ↦ (hlaw i).aemeasurable) n
        (F := fun x ↦ ∑' k : ℕ,
          (((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ) / (n : ℝ)) *
            (Real.log (((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ) / (n : ℝ))) ^ 2)
        fun ω ↦ by simp_rw [empProb_eq_fin_card]
    refine Integrable.of_bound
      (continuous_abs.measurable.comp_aemeasurable
        (hmeas.sub aemeasurable_const)).aestronglyMeasurable
      (16 * (n : ℝ) + ∑' k : ℕ, prob p k * (Real.log (prob p k)) ^ 2) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h0 : 0 ≤ ∑' k : ℕ, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2 :=
      tsum_nonneg fun k ↦ mul_nonneg (empProb_nonneg Z n ω k) (sq_nonneg _)
    have hpop0 : 0 ≤ ∑' k : ℕ, prob p k * (Real.log (prob p k)) ^ 2 :=
      tsum_nonneg fun k ↦ mul_nonneg (prob_nonneg p k) (sq_nonneg _)
    have hle : ∑' k : ℕ, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2 ≤ 16 * (n : ℝ) := by
      rw [tsum_eq_sum_obsSupport (fun x ↦ x * (Real.log x) ^ 2) (by simp) Z n ω]
      calc ∑ k ∈ obsSupport Z n ω, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2
          ≤ ∑ _k ∈ obsSupport Z n ω, (16 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            have h1 : empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2 ≤
                16 * √(empProb Z n ω k) := by
              simpa [sq_abs] using
                mul_sq_abs_log_le_sixteen_mul_sqrt (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k)
            have h2 : √(empProb Z n ω k) ≤ 1 := Real.sqrt_le_one.mpr (empProb_le_one Z n ω k)
            linarith
        _ = ((obsSupport Z n ω).card : ℝ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * 16 := by
            gcongr
            exact_mod_cast card_obsSupport_le Z n ω
        _ = 16 * (n : ℝ) := by ring
    rw [abs_le]
    constructor <;> linarith
  -- Combine `S2_hat → S2` and `H_hat → H` to get `S2_hat - H_hat^2 → S2 - H^2`.
  intro ε hε
  let H : ℝ := shannonEntropy p
  let δ : ℝ := min 1 (ε / (2 * (2 * H + 1)))
  have hδ : 0 < δ := by
    have hH0 : 0 ≤ H := shannonEntropy_nonneg p
    positivity
  have hsum_ten : Tendsto (fun n ↦
      P.real {ω | ε / 2 ≤ |(∑' k : ℕ, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2) -
        ∑' k : ℕ, prob p k * (Real.log (prob p k)) ^ 2|} +
      P.real {ω | δ ≤ |(∑' k : ℕ, Real.negMulLog (empProb Z n ω k)) -
        ∑' k : ℕ, Real.negMulLog (prob p k)|}) atTop (𝓝 0) := by
    simpa using (hP_S2 (ε / 2) (by positivity)).add (hP_H δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_ten
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  have hsub : {ω | ε ≤ |pluginShannonVar Z n ω - shannonVar p|} ⊆
      {ω | ε / 2 ≤ |(∑' k : ℕ, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2) -
        ∑' k : ℕ, prob p k * (Real.log (prob p k)) ^ 2|} ∪
      {ω | δ ≤ |(∑' k : ℕ, Real.negMulLog (empProb Z n ω k)) -
        ∑' k : ℕ, Real.negMulLog (prob p k)|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hsq_emp : (∑' k : ℕ, empProb Z n ω k * Real.log (empProb Z n ω k)) ^ 2 =
        (∑' k : ℕ, Real.negMulLog (empProb Z n ω k)) ^ 2 := by
      have : ∑' k : ℕ, Real.negMulLog (empProb Z n ω k) =
          -(∑' k : ℕ, empProb Z n ω k * Real.log (empProb Z n ω k)) := by
        simp_rw [Real.negMulLog, neg_mul]; rw [tsum_neg]
      rw [this, neg_sq]
    have hsq_pop : (∑' k : ℕ, prob p k * Real.log (prob p k)) ^ 2 =
        (∑' k : ℕ, Real.negMulLog (prob p k)) ^ 2 := by
      have : ∑' k : ℕ, Real.negMulLog (prob p k) =
          -(∑' k : ℕ, prob p k * Real.log (prob p k)) := by
        simp_rw [Real.negMulLog, neg_mul]; rw [tsum_neg]
      rw [this, neg_sq]
    have hH_sq_lt : |(∑' k : ℕ, Real.negMulLog (empProb Z n ω k)) ^ 2 -
        (∑' k : ℕ, Real.negMulLog (prob p k)) ^ 2| < ε / 2 := by
      let a := ∑' k : ℕ, Real.negMulLog (empProb Z n ω k)
      let b := ∑' k : ℕ, Real.negMulLog (prob p k)
      have hb_eq : b = H := (shannonEntropy_def p).symm
      have hfac : |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by
        rw [← abs_mul]; congr 1; ring
      have hsum_le : |a + b| ≤ 2 * H + 1 := by
        have hlt1 : |a - b| < 1 := lt_of_lt_of_le h2 (min_le_left _ _)
        have hb0 : 0 ≤ b := hb_eq ▸ shannonEntropy_nonneg p
        have htri : |a + b| = |(a - b) + 2 * b| := by congr 1; ring
        have habs2b : |2 * b| = 2 * b := abs_of_nonneg (mul_nonneg zero_le_two hb0)
        rw [htri]
        calc |(a - b) + 2 * b| ≤ |a - b| + |2 * b| := abs_add_le _ _
          _ = |a - b| + 2 * b := by rw [habs2b]
          _ ≤ 1 + 2 * H := by linarith [hlt1, hb_eq]
          _ = 2 * H + 1 := by ring
      have h2_le : |a - b| < ε / (2 * (2 * H + 1)) := lt_of_lt_of_le h2 (min_le_right _ _)
      have hpos : 0 < 2 * H + 1 := by linarith [shannonEntropy_nonneg p]
      rw [hfac]
      calc |a - b| * |a + b|
          ≤ |a - b| * (2 * H + 1) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
        _ < (ε / (2 * (2 * H + 1))) * (2 * H + 1) := mul_lt_mul_of_pos_right h2_le hpos
        _ = ε / 2 := by field_simp [hpos.ne']
    have hvar_diff : |pluginShannonVar Z n ω - shannonVar p| < ε := by
      rw [pluginShannonVar_def, shannonVar_def, hsq_emp, hsq_pop]
      let s2e := ∑' k : ℕ, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2
      let s2p := ∑' k : ℕ, prob p k * (Real.log (prob p k)) ^ 2
      let he := (∑' k : ℕ, Real.negMulLog (empProb Z n ω k)) ^ 2
      let hp := (∑' k : ℕ, Real.negMulLog (prob p k)) ^ 2
      have htri : |(s2e - he) - (s2p - hp)| ≤ |s2e - s2p| + |he - hp| := by
        have heq : (s2e - he) - (s2p - hp) = (s2e - s2p) - (he - hp) := by ring
        rw [heq]
        exact abs_sub (s2e - s2p) (he - hp)
      linarith
    exact not_lt_of_ge hω hvar_diff
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma abs_sqrt_sub_le_div_sqrt {a b : ℝ} (hb : 0 < b) :
    |√a - √b| ≤ |a - b| / √b := by
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  rcases le_or_gt 0 a with ha | ha
  · have hmul : |√a - √b| * (√a + √b) = |a - b| := by
      rw [← abs_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg a) hsb), ← abs_mul]
      congr 1
      have : (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 := by ring
      rw [this, Real.sq_sqrt ha, Real.sq_sqrt hb.le]
    rw [le_div_iff₀ hsb]
    calc |√a - √b| * √b ≤ |√a - √b| * (√a + √b) := by
          gcongr; linarith [Real.sqrt_nonneg a]
      _ = |a - b| := hmul
  · rw [Real.sqrt_eq_zero_of_nonpos ha.le, zero_sub, abs_neg, abs_of_pos hsb, le_div_iff₀ hsb,
      Real.mul_self_sqrt hb.le, abs_of_neg (by linarith)]
    linarith

/-- Studentized Central Limit Theorem for the plug-in Shannon entropy estimator: when `σ² > 0`,
`√n ((Ĥ_n - H) / σ̂_n) → N(0, 1)` in distribution. -/
theorem lemma_hhat_studentized [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : PMF ℕ} {Z : ℕ → Ω → ℕ} {W : Ω' → ℝ}
    (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    (hsq : Summable (fun k : ℕ ↦ prob p k * |Real.log (prob p k)| ^ 2))
    (htail : ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      Tendsto (fun n ↦ (K n : ℝ) / √(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun (n : ℕ) ↦ √(n : ℝ) * ∑' k : {k : ℕ // K n ≤ k}, prob p k * Real.log (prob p k))
        atTop (𝓝 0))
    (hvar : 0 < shannonVar p)
    (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginShannonEntropy Z n ω - shannonEntropy p) /
        √(pluginShannonVar Z n ω)))
      atTop W (fun _ ↦ P) P' := by
  let c : ℝ := √(shannonVar p)
  have hc : 0 < c := Real.sqrt_pos.mpr hvar
  have hcsq : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = (shannonVar p).toNNReal := by
    ext
    simp [c, Real.sq_sqrt hvar.le, Real.coe_toNNReal _ hvar.le]
  let P₀ : Measure ℝ := gaussianReal 0 (shannonVar p).toNNReal
  have hId_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (shannonVar p).toNNReal) P₀ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) P₀ :=
    lemma_hhat_clt hindep hlaw hsq htail hId_law
  have hs_meas : ∀ n, AEMeasurable (fun ω ↦ √(pluginShannonVar Z n ω)) P := fun n ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      (aemeasurable_pluginShannonVar (fun i ↦ (hlaw i).aemeasurable) n)
  have hs_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |√(pluginShannonVar Z n ω) - c|}) atTop (𝓝 0) := by
    intro ε hε
    have hvar_ten := pluginShannonVar_tendsto_inProb hindep hlaw hsq (ε * c) (mul_pos hε hc)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar_ten
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hle := abs_sqrt_sub_le_div_sqrt (a := pluginShannonVar Z n ω) hvar
    rw [le_div_iff₀ hc] at hle
    exact (mul_le_mul_of_nonneg_right hω hc.le).trans hle
  have hdiv := ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std
    hc hclt (hcsq.symm ▸ hId_law) hW hs_meas hs_prob
  have hfun : (fun (n : ℕ) ω ↦ (√(n : ℝ) * (pluginShannonEntropy Z n ω - shannonEntropy p)) /
      √(pluginShannonVar Z n ω)) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * ((pluginShannonEntropy Z n ω - shannonEntropy p) /
        √(pluginShannonVar Z n ω)) := by
    ext n ω; ring
  rwa [hfun] at hdiv

end

end Papers.arxiv_2205_01022
