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

public import Papers.arxiv_2205_01022.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance

/-!
# Empirical Proportions and Plug-in Estimators (Definition 3)

This module formalizes Definition 3 of Zhang & Shi (`arXiv:2205.01022v1`) together with
measurability, finite-support reduction, expectation, and L2 concentration lemmas for the
empirical distribution `empProb`, plug-in Shannon entropy (`pluginShannonEntropy`,
`pluginShannonVar`), and plug-in GSE (`pluginGse`, `pluginGseVar`, `paperPluginGseVar`).
-/

namespace Papers.arxiv_2205_01022

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

public section

variable {α Ω : Type*}

/-- Sample count `Y_k = ∑_{i=0}^{n-1} 1[Z_i = k]` in category `k` (Definition 3). -/
def sampleCount [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) (k : α) : ℕ :=
  ((Finset.range n).filter fun i ↦ Z i ω = k).card

lemma sampleCount_def [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) (k : α) :
    sampleCount Z n ω k = ((Finset.range n).filter fun i ↦ Z i ω = k).card := by rfl

/-- Sample proportion `p̂_k = Y_k / n` (Definition 3). -/
noncomputable def empProb [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) (k : α) : ℝ :=
  (sampleCount Z n ω k : ℝ) / (n : ℝ)

lemma empProb_def [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) (k : α) :
    empProb Z n ω k = (sampleCount Z n ω k : ℝ) / (n : ℝ) := by rfl

lemma empProb_nonneg [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) (k : α) :
    0 ≤ empProb Z n ω k := by
  rw [empProb_def]; positivity

lemma empProb_le_one [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) (k : α) :
    empProb Z n ω k ≤ 1 := by
  rw [empProb_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- Finite support finset of observed letters in `Z 0 ω, ..., Z (n-1) ω`. -/
def empSupport [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) : Finset α :=
  (Finset.range n).image (fun i ↦ Z i ω)

lemma empProb_eq_zero_of_notMem [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) {k : α}
    (hk : k ∉ empSupport Z n ω) : empProb Z n ω k = 0 := by
  rw [empProb_def, sampleCount_def]
  have hempty : (Finset.range n).filter (fun i ↦ Z i ω = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi hEq
    exact hk (Finset.mem_image.mpr ⟨i, hi, hEq⟩)
  simp [hempty]

lemma tsum_eq_sum_empSupport [DecidableEq α] (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    ∑' k : α, f (empProb Z n ω k) = ∑ k ∈ empSupport Z n ω, f (empProb Z n ω k) :=
  tsum_eq_sum fun _ hk ↦ by rw [empProb_eq_zero_of_notMem Z n ω hk, hf0]

lemma sum_empProb_empSupport [DecidableEq α] (Z : ℕ → Ω → α) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    ∑ k ∈ empSupport Z n ω, empProb Z n ω k = 1 := by
  simp_rw [empProb_def, ← Finset.sum_div, sampleCount_def]
  have hcard : ∑ k ∈ empSupport Z n ω,
      (((Finset.range n).filter fun i ↦ Z i ω = k).card : ℝ) = (n : ℝ) := by
    norm_cast
    rw [← Finset.card_biUnion]
    · have hunion : (empSupport Z n ω).biUnion (fun k ↦ (Finset.range n).filter
          fun i ↦ Z i ω = k) = Finset.range n := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, empSupport, Finset.mem_image]
        exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨Z i ω, ⟨i, hi, rfl⟩, hi, rfl⟩⟩
      rw [hunion, Finset.card_range]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      exact hne (hi₁.2.symm.trans hi₂.2)
  rw [hcard, div_self (Nat.cast_ne_zero.mpr hn.ne')]

lemma tsum_empProb [DecidableEq α] (Z : ℕ → Ω → α) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    ∑' k, empProb Z n ω k = 1 := by
  have h := tsum_eq_sum_empSupport (fun x ↦ x) rfl Z n ω
  rw [h, sum_empProb_empSupport Z hn ω]

lemma empProb_eq_avg_indicator [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) (k : α) :
    empProb Z n ω k = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if Z i ω = k then (1 : ℝ) else 0 := by
  rw [empProb_def, sampleCount_def, div_eq_inv_mul, Finset.sum_boole]

/-- Empirical `m`-fold collision sum `Ŝ_m = ∑' k, p̂_k^m`. -/
noncomputable def empCollisionSum [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) : ℝ :=
  ∑' k, (empProb Z n ω k) ^ m

lemma empCollisionSum_def [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) :
    empCollisionSum Z m n ω = ∑' k, (empProb Z n ω k) ^ m := by rfl

lemma empCollisionSum_pos [DecidableEq α] (Z : ℕ → Ω → α) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 0 < n) (ω : Ω) : 0 < empCollisionSum Z m n ω := by
  rw [empCollisionSum_def,
    tsum_eq_sum_empSupport (fun x : ℝ ↦ x ^ m) (zero_pow (by omega)) Z n ω]
  have hk0 : Z 0 ω ∈ empSupport Z n ω :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
  have hpos : 0 < empProb Z n ω (Z 0 ω) := by
    rw [empProb_def]
    apply div_pos _ (Nat.cast_pos.mpr hn)
    rw [sampleCount_def]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hn, rfl⟩⟩)
  exact lt_of_lt_of_le (pow_pos hpos m)
    (Finset.single_le_sum (fun k _ ↦ pow_nonneg (empProb_nonneg Z n ω k) m) hk0)

lemma empCollisionSum_le_one [DecidableEq α] (Z : ℕ → Ω → α) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 0 < n) (ω : Ω) : empCollisionSum Z m n ω ≤ 1 := by
  rw [empCollisionSum_def,
    tsum_eq_sum_empSupport (fun x : ℝ ↦ x ^ m) (zero_pow (by omega)) Z n ω,
    ← sum_empProb_empSupport Z hn ω]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc (empProb Z n ω k) ^ m ≤ (empProb Z n ω k) ^ 1 :=
        pow_le_pow_of_le_one (empProb_nonneg Z n ω k) (empProb_le_one Z n ω k) hm
    _ = empProb Z n ω k := pow_one _

/-- Empirical CDOTC probabilities `p̂_{m,k} = p̂_k^m / ∑' i, p̂_i^m` (Definition 3). -/
noncomputable def empCdotcProb [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) (k : α) : ℝ :=
  (empProb Z n ω k) ^ m / empCollisionSum Z m n ω

lemma empCdotcProb_def [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) (k : α) :
    empCdotcProb Z m n ω k = (empProb Z n ω k) ^ m / empCollisionSum Z m n ω := by rfl

lemma empCdotcProb_nonneg [DecidableEq α] (Z : ℕ → Ω → α) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 0 < n) (ω : Ω) (k : α) : 0 ≤ empCdotcProb Z m n ω k :=
  div_nonneg (pow_nonneg (empProb_nonneg Z n ω k) m) (empCollisionSum_pos Z hm hn ω).le

lemma empCdotcProb_le_one [DecidableEq α] (Z : ℕ → Ω → α) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 0 < n) (ω : Ω) (k : α) : empCdotcProb Z m n ω k ≤ 1 := by
  rw [empCdotcProb_def, div_le_one (empCollisionSum_pos Z hm hn ω),
    empCollisionSum_def,
    tsum_eq_sum_empSupport (fun x : ℝ ↦ x ^ m) (zero_pow (by omega)) Z n ω]
  by_cases hk : k ∈ empSupport Z n ω
  · exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (empProb_nonneg Z n ω i) m) hk
  · rw [empProb_eq_zero_of_notMem Z n ω hk, zero_pow (by omega)]
    exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (empProb_nonneg Z n ω i) m

/-- Plug-in estimator `Ĥ_n = - ∑' k, p̂_k ln p̂_k` of Shannon's entropy (Lemma 1). -/
noncomputable def pluginShannonEntropy [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  ∑' k, Real.negMulLog (empProb Z n ω k)

lemma pluginShannonEntropy_def [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    pluginShannonEntropy Z n ω = ∑' k, Real.negMulLog (empProb Z n ω k) := by rfl

/-- Plug-in variance estimator `σ̂_n² = ∑' k, p̂_k (ln p̂_k)² - (∑' k, p̂_k ln p̂_k)²` (Lemma 1). -/
noncomputable def pluginShannonVar [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  (∑' k, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2) -
    (∑' k, empProb Z n ω k * Real.log (empProb Z n ω k)) ^ 2

lemma pluginShannonVar_def [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    pluginShannonVar Z n ω =
      (∑' k, empProb Z n ω k * (Real.log (empProb Z n ω k)) ^ 2) -
        (∑' k, empProb Z n ω k * Real.log (empProb Z n ω k)) ^ 2 := by rfl

/-- Plug-in estimator `Ĥ_m(Z) = - ∑' k, p̂_{m,k} ln p̂_{m,k}` of GSE (Definition 3). -/
noncomputable def pluginGse [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) : ℝ :=
  ∑' k, Real.negMulLog (empCdotcProb Z m n ω k)

lemma pluginGse_def [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) :
    pluginGse Z m n ω = ∑' k, Real.negMulLog (empCdotcProb Z m n ω k) := by rfl

/-- Repaired plug-in variance estimator `σ̂_m²` for GSE:
`∑' k, (m² / p̂_k) * (p̂_{m,k} ln p̂_{m,k} + p̂_{m,k} Ĥ_m)²`. -/
noncomputable def pluginGseVar [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) : ℝ :=
  ∑' k, ((m : ℝ) ^ 2 / empProb Z n ω k) *
    (empCdotcProb Z m n ω k * Real.log (empCdotcProb Z m n ω k) +
      empCdotcProb Z m n ω k * pluginGse Z m n ω) ^ 2

lemma pluginGseVar_def [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) :
    pluginGseVar Z m n ω = ∑' k, ((m : ℝ) ^ 2 / empProb Z n ω k) *
      (empCdotcProb Z m n ω k * Real.log (empCdotcProb Z m n ω k) +
        empCdotcProb Z m n ω k * pluginGse Z m n ω) ^ 2 := by rfl

/-- Literal compiled plug-in variance formula in Corollary 1, Corollary 2, and Lemma 4 of
`asymptoticGSE.tex`: `∑' k, [(m² / p̂_k) * (p̂_{m,k} ln p̂_{m,k} + p̂_{m,k} Ĥ_m)]²`. -/
noncomputable def paperPluginGseVar [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) : ℝ :=
  ∑' k, (((m : ℝ) ^ 2 / empProb Z n ω k) *
    (empCdotcProb Z m n ω k * Real.log (empCdotcProb Z m n ω k) +
      empCdotcProb Z m n ω k * pluginGse Z m n ω)) ^ 2

lemma paperPluginGseVar_def [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) :
    paperPluginGseVar Z m n ω = ∑' k, (((m : ℝ) ^ 2 / empProb Z n ω k) *
      (empCdotcProb Z m n ω k * Real.log (empCdotcProb Z m n ω k) +
        empCdotcProb Z m n ω k * pluginGse Z m n ω)) ^ 2 := by rfl

lemma pluginGseVar_nonneg [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) :
    0 ≤ pluginGseVar Z m n ω := by
  rw [pluginGseVar_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (div_nonneg (sq_nonneg _) (empProb_nonneg Z n ω k))
    (sq_nonneg _)

lemma paperPluginGseVar_nonneg [DecidableEq α] (Z : ℕ → Ω → α) (m n : ℕ) (ω : Ω) :
    0 ≤ paperPluginGseVar Z m n ω := by
  rw [paperPluginGseVar_def]
  exact tsum_nonneg fun _ ↦ sq_nonneg _

lemma pluginGse_eq_log_sub [DecidableEq α] (Z : ℕ → Ω → α) {m n : ℕ} (hm : 1 ≤ m)
    (hn : 0 < n) (ω : Ω) :
    pluginGse Z m n ω = Real.log (empCollisionSum Z m n ω) -
      (m : ℝ) / empCollisionSum Z m n ω *
        ∑' k, (empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) := by
  have hm0 : m ≠ 0 := by omega
  have hS : 0 < empCollisionSum Z m n ω := empCollisionSum_pos Z hm hn ω
  have hsum_c : ∑ k ∈ empSupport Z n ω, empCdotcProb Z m n ω k = 1 := by
    simp_rw [empCdotcProb_def, ← Finset.sum_div]
    rw [← tsum_eq_sum_empSupport (fun x : ℝ ↦ x ^ m) (zero_pow hm0) Z n ω,
      ← empCollisionSum_def, div_self hS.ne']
  have h1 : pluginGse Z m n ω =
      ∑ k ∈ empSupport Z n ω, Real.negMulLog (empCdotcProb Z m n ω k) := by
    rw [pluginGse_def]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [empCdotcProb_def, empProb_eq_zero_of_notMem Z n ω hk, zero_pow hm0, zero_div,
      Real.negMulLog_zero]
  have h2 : ∑' k, (empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) =
      ∑ k ∈ empSupport Z n ω, (empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) :=
    tsum_eq_sum_empSupport (fun x : ℝ ↦ x ^ m * Real.log x)
      (by rw [zero_pow hm0, zero_mul]) Z n ω
  rw [h1, h2]
  have hterm : ∀ k ∈ empSupport Z n ω, Real.negMulLog (empCdotcProb Z m n ω k) =
      empCdotcProb Z m n ω k * Real.log (empCollisionSum Z m n ω) -
        ((m : ℝ) / empCollisionSum Z m n ω) *
          ((empProb Z n ω k) ^ m * Real.log (empProb Z n ω k)) := by
    intro k _
    rcases eq_or_lt_of_le (empProb_nonneg Z n ω k) with hk0 | hkpos
    · rw [empCdotcProb_def, ← hk0, zero_pow hm0, zero_div, Real.negMulLog_zero]
      ring
    · rw [Real.negMulLog, empCdotcProb_def, Real.log_div (pow_pos hkpos m).ne' hS.ne',
        Real.log_pow]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_c, one_mul,
    ← Finset.mul_sum]

/-! ### Measurability and L2 Concentration of Empirical Proportions -/

lemma aemeasurable_of_factors_through_tuple [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω}
    {Z : ℕ → Ω → α} (hZ : ∀ i, AEMeasurable (Z i) P)
    (n : ℕ) {f : Ω → ℝ} {F : (Fin n → α) → ℝ}
    (hF : ∀ ω, f ω = F (fun i : Fin n ↦ Z i ω)) :
    AEMeasurable f P := by
  have htuple : AEMeasurable (fun ω (i : Fin n) ↦ Z i ω) P :=
    AEMeasurable.of_eval fun i ↦ hZ i
  have hmeasF : Measurable F := measurable_of_countable F
  have hcomp : AEMeasurable (F ∘ fun ω (i : Fin n) ↦ Z i ω) P :=
    hmeasF.comp_aemeasurable htuple
  exact hcomp.congr (ae_of_all P fun ω ↦ (hF ω).symm)

private def tupleCount [DecidableEq α] {n : ℕ} (x : Fin n → α) (k : α) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = k).card

private lemma sampleCount_eq_tupleCount [DecidableEq α] (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) (k : α) :
    sampleCount Z n ω k = tupleCount (fun i : Fin n ↦ Z i ω) k := by
  rw [sampleCount_def, tupleCount]
  refine Finset.card_bij
    (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun i₁ _ i₂ _ h ↦ by simpa using congrArg Fin.val h)
    (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩)

lemma aemeasurable_empProb [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω}
    {Z : ℕ → Ω → α} (hZ : ∀ i, AEMeasurable (Z i) P) (n : ℕ) (k : α) :
    AEMeasurable (fun ω ↦ empProb Z n ω k) P :=
  aemeasurable_of_factors_through_tuple hZ n
    (F := fun x ↦ (tupleCount x k : ℝ) / (n : ℝ))
    fun ω ↦ by rw [empProb_def, sampleCount_eq_tupleCount]

lemma aemeasurable_pluginShannonEntropy [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω}
    {Z : ℕ → Ω → α} (hZ : ∀ i, AEMeasurable (Z i) P) (n : ℕ) :
    AEMeasurable (pluginShannonEntropy Z n) P :=
  aemeasurable_of_factors_through_tuple hZ n
    (F := fun x ↦ ∑' k : α, Real.negMulLog ((tupleCount x k : ℝ) / (n : ℝ)))
    fun ω ↦ by
      simp only [pluginShannonEntropy_def, empProb_def, sampleCount_eq_tupleCount]

lemma aemeasurable_pluginShannonVar [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω}
    {Z : ℕ → Ω → α} (hZ : ∀ i, AEMeasurable (Z i) P) (n : ℕ) :
    AEMeasurable (pluginShannonVar Z n) P :=
  aemeasurable_of_factors_through_tuple hZ n
    (F := fun x ↦ (∑' k : α, ((tupleCount x k : ℝ) / (n : ℝ)) *
        (Real.log ((tupleCount x k : ℝ) / (n : ℝ))) ^ 2) -
      (∑' k : α, ((tupleCount x k : ℝ) / (n : ℝ)) *
        Real.log ((tupleCount x k : ℝ) / (n : ℝ))) ^ 2)
    fun ω ↦ by
      simp only [pluginShannonVar_def, empProb_def, sampleCount_eq_tupleCount]

lemma aemeasurable_pluginGse [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω}
    {Z : ℕ → Ω → α} (hZ : ∀ i, AEMeasurable (Z i) P) (m n : ℕ) :
    AEMeasurable (pluginGse Z m n) P :=
  aemeasurable_of_factors_through_tuple hZ n
    (F := fun x ↦ ∑' k : α, Real.negMulLog
      (((tupleCount x k : ℝ) / (n : ℝ)) ^ m /
        ∑' i : α, ((tupleCount x i : ℝ) / (n : ℝ)) ^ m))
    fun ω ↦ by
      simp only [pluginGse_def, empCdotcProb_def, empCollisionSum_def, empProb_def,
        sampleCount_eq_tupleCount]

lemma aemeasurable_pluginGseVar [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω}
    {Z : ℕ → Ω → α} (hZ : ∀ i, AEMeasurable (Z i) P) (m n : ℕ) :
    AEMeasurable (pluginGseVar Z m n) P :=
  aemeasurable_of_factors_through_tuple hZ n
    (F := fun x ↦
      let pHat := fun k : α ↦ (tupleCount x k : ℝ) / (n : ℝ)
      let sHat := ∑' i : α, (pHat i) ^ m
      let pm := fun k : α ↦ (pHat k) ^ m / sHat
      let hHat := ∑' i : α, Real.negMulLog (pm i)
      ∑' k : α, ((m : ℝ) ^ 2 / pHat k) * (pm k * Real.log (pm k) + pm k * hHat) ^ 2)
    fun ω ↦ by
      simp only [pluginGseVar_def, pluginGse_def, empCdotcProb_def, empCollisionSum_def,
        empProb_def, sampleCount_eq_tupleCount]

lemma aemeasurable_paperPluginGseVar [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω}
    {Z : ℕ → Ω → α} (hZ : ∀ i, AEMeasurable (Z i) P) (m n : ℕ) :
    AEMeasurable (paperPluginGseVar Z m n) P :=
  aemeasurable_of_factors_through_tuple hZ n
    (F := fun x ↦
      let pHat := fun k : α ↦ (tupleCount x k : ℝ) / (n : ℝ)
      let sHat := ∑' i : α, (pHat i) ^ m
      let pm := fun k : α ↦ (pHat k) ^ m / sHat
      let hHat := ∑' i : α, Real.negMulLog (pm i)
      ∑' k : α, (((m : ℝ) ^ 2 / pHat k) * (pm k * Real.log (pm k) + pm k * hHat)) ^ 2)
    fun ω ↦ by
      simp only [paperPluginGseVar_def, pluginGse_def, empCdotcProb_def, empCollisionSum_def,
        empProb_def, sampleCount_eq_tupleCount]

private lemma measurable_eq_indicator [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (k : α) :
    Measurable (fun a : α ↦ if a = k then (1 : ℝ) else 0) := by
  have hind : (fun a : α ↦ if a = k then (1 : ℝ) else 0) =
      Set.indicator {k} (fun _ ↦ (1 : ℝ)) := by
    ext a; simp [Set.indicator]
  rw [hind]
  exact measurable_const.indicator MeasurableSet.of_discrete

private lemma integrable_finset_sum_real {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expectation of the indicator `1[Z_i = k]` under `HasLaw (Z i) p.toMeasure P`. -/
lemma integral_indicator_eq_prob [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure Ω} {p : PMF α} {Y : Ω → α}
    (hY : HasLaw Y p.toMeasure P) (k : α) :
    ∫ ω, (if Y ω = k then (1 : ℝ) else 0) ∂P = prob p k := by
  have hmeas : Measurable (fun a : α ↦ if a = k then (1 : ℝ) else 0) :=
    measurable_eq_indicator k
  have hmap := integral_map hY.aemeasurable hmeas.aestronglyMeasurable
  rw [hY.map_eq] at hmap
  rw [← hmap]
  have hind : (fun a : α ↦ if a = k then (1 : ℝ) else 0) =
      Set.indicator {k} (fun _ ↦ (1 : ℝ)) := by
    ext a; simp [Set.indicator]
  rw [hind, integral_indicator_const _ (MeasurableSet.singleton k), smul_eq_mul, mul_one,
    Measure.real, PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k), prob_def]

/-- Expectation of `empProb Z n · k` is `prob p k` for `n ≥ 1`. -/
lemma integral_empProb [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {p : PMF α}
    {Z : ℕ → Ω → α} (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P) {n : ℕ} (hn : 0 < n) (k : α) :
    ∫ ω, empProb Z n ω k ∂P = prob p k := by
  simp_rw [empProb_eq_avg_indicator]
  rw [integral_const_mul, integral_finset_sum_real]
  · simp_rw [integral_indicator_eq_prob (hlaw _)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ).mpr hn.ne')]
  · intro i _
    refine Integrable.of_bound
      ((measurable_eq_indicator k).comp_aemeasurable (hlaw i).aemeasurable).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ ?_)
    split_ifs <;> norm_num

/-- Exact mean-squared error of `empProb Z n · k`:
`∫ ω, (p̂_k - p_k)² ∂P = p_k (1 - p_k) / n`. -/
lemma integral_sq_empProb_sub [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {p : PMF α}
    {Z : ℕ → Ω → α} (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    {n : ℕ} (hn : 0 < n) (k : α) :
    ∫ ω, (empProb Z n ω k - prob p k) ^ 2 ∂P = prob p k * (1 - prob p k) / (n : ℝ) := by
  let f : α → ℝ := fun a ↦ (if a = k then (1 : ℝ) else 0) - prob p k
  have hf_meas : Measurable f := (measurable_eq_indicator k).sub measurable_const
  have hX_memLp : ∀ i, MemLp (fun ω ↦ f (Z i ω)) 2 P := fun i ↦
    MemLp.of_bound (hf_meas.comp_aemeasurable (hlaw i).aemeasurable).aestronglyMeasurable 2
      (ae_of_all P fun ω ↦ by
        simp only [f, Real.norm_eq_abs]
        have h0 := prob_nonneg p k
        have h1 := prob_le_one p k
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith)
  have hX_mean : ∀ i, ∫ ω, f (Z i ω) ∂P = 0 := fun i ↦ by
    have hint : Integrable (fun ω ↦ if Z i ω = k then (1 : ℝ) else 0) P :=
      Integrable.of_bound
        ((measurable_eq_indicator k).comp_aemeasurable (hlaw i).aemeasurable).aestronglyMeasurable
        1 (ae_of_all P fun ω ↦ by split_ifs <;> norm_num)
    simp only [f]
    rw [integral_sub hint (integrable_const _), integral_indicator_eq_prob (hlaw i),
      integral_const, probReal_univ, one_smul, sub_self]
  have hX_sq : ∀ i, ∫ ω, (f (Z i ω)) ^ 2 ∂P = prob p k * (1 - prob p k) := fun i ↦ by
    have hsq_eq : (fun ω ↦ (f (Z i ω)) ^ 2) =
        fun ω ↦ (1 - 2 * prob p k) * (if Z i ω = k then (1 : ℝ) else 0) + (prob p k) ^ 2 := by
      ext ω; simp only [f]; split_ifs <;> ring
    have hint : Integrable (fun ω ↦ if Z i ω = k then (1 : ℝ) else 0) P :=
      Integrable.of_bound
        ((measurable_eq_indicator k).comp_aemeasurable (hlaw i).aemeasurable).aestronglyMeasurable
        1 (ae_of_all P fun ω ↦ by split_ifs <;> norm_num)
    rw [hsq_eq, integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_eq_prob (hlaw i), integral_const, probReal_univ, one_smul]
    ring
  have hX_indep : iIndepFun (fun i ω ↦ f (Z i ω)) P :=
    hindep.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiff : ∀ ω, empProb Z n ω k - prob p k =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (Z i ω) := fun ω ↦ by
    rw [empProb_eq_avg_indicator]
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hn0]
  simp_rw [hdiff, mul_pow]
  rw [integral_const_mul]
  have hvar_sum : ∫ ω, (∑ i ∈ Finset.range n, f (Z i ω)) ^ 2 ∂P =
      ∑ i ∈ Finset.range n, ∫ ω, (f (Z i ω)) ^ 2 ∂P := by
    have h1 : Var[∑ i ∈ Finset.range n, (fun ω ↦ f (Z i ω)); P] =
        ∑ i ∈ Finset.range n, Var[fun ω ↦ f (Z i ω); P] :=
      IndepFun.variance_sum (fun i _ ↦ hX_memLp i) (fun i _ j _ hij ↦ hX_indep.indepFun hij)
    have hsum_mean : ∫ ω, (∑ i ∈ Finset.range n, f (Z i ω)) ∂P = 0 := by
      rw [integral_finset_sum_real _ fun i _ ↦ (hX_memLp i).integrable one_le_two]
      simp [hX_mean]
    have hfun_eq : (∑ i ∈ Finset.range n, fun ω ↦ f (Z i ω)) =
        fun ω ↦ ∑ i ∈ Finset.range n, f (Z i ω) := by
      ext ω; simp
    have hvar_lhs : Var[∑ i ∈ Finset.range n, (fun ω ↦ f (Z i ω)); P] =
        ∫ ω, (∑ i ∈ Finset.range n, f (Z i ω)) ^ 2 ∂P := by
      rw [hfun_eq, variance_eq_integral (Finset.aemeasurable_fun_sum _ fun i _ ↦
        (hX_memLp i).aestronglyMeasurable.aemeasurable), hsum_mean]
      simp
    have hvar_rhs : ∀ i, Var[fun ω ↦ f (Z i ω); P] = ∫ ω, (f (Z i ω)) ^ 2 ∂P := fun i ↦ by
      rw [variance_eq_integral (hX_memLp i).aestronglyMeasurable.aemeasurable, hX_mean i]
      simp
    simpa only [hvar_lhs, hvar_rhs] using h1
  rw [hvar_sum]
  simp_rw [hX_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn0]

/-- Total expected L2 error of the empirical distribution:
`∫ ω, ∑' k, (p̂_k - p_k)² ∂P = (1 - S_2(p)) / n ≤ 1 / n`. -/
lemma integral_tsum_sq_empProb_sub_le [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : PMF α} {Z : ℕ → Ω → α} (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (∑' k, (empProb Z n ω k - prob p k) ^ 2) ∂P ≤ 1 / (n : ℝ) := by
  have hterm_int : ∀ k, Integrable (fun ω ↦ (empProb Z n ω k - prob p k) ^ 2) P := fun k ↦
    Integrable.of_bound
      (((aemeasurable_empProb (fun i ↦ (hlaw i).aemeasurable) n k).sub
        aemeasurable_const).pow_const 2).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |empProb Z n ω k - prob p k| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [empProb_nonneg Z n ω k, empProb_le_one Z n ω k,
              prob_nonneg p k, prob_le_one p k]
          have hsq : |empProb Z n ω k - prob p k| ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          simpa [sq_abs] using hsq)
  have hsum_norm : Summable (fun k ↦ ∫ ω, ‖(empProb Z n ω k - prob p k) ^ 2‖ ∂P) := by
    have heq : (fun k ↦ ∫ ω, ‖(empProb Z n ω k - prob p k) ^ 2‖ ∂P) =
        fun k ↦ prob p k * (1 - prob p k) / (n : ℝ) := by
      ext k
      have hnorm : ∀ ω, ‖(empProb Z n ω k - prob p k) ^ 2‖ =
          (empProb Z n ω k - prob p k) ^ 2 := fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp_rw [hnorm]
      exact integral_sq_empProb_sub hindep hlaw hn k
    rw [heq]
    refine Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (mul_nonneg (prob_nonneg p k) (sub_nonneg.mpr (prob_le_one p k)))
        (Nat.cast_nonneg n))
      (fun k ↦ div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (prob_nonneg p k) (by linarith [prob_nonneg p k]))
        (Nat.cast_nonneg n))
      ((summable_prob p).div_const (n : ℝ))
  rw [MeasureTheory.integral_tsum (fun k ↦ (hterm_int k).aestronglyMeasurable)
    (by
      have hlint : ∀ k, ∫⁻ ω, ‖(empProb Z n ω k - prob p k) ^ 2‖ₑ ∂P =
          ENNReal.ofReal (∫ ω, ‖(empProb Z n ω k - prob p k) ^ 2‖ ∂P) := fun k ↦
        (ofReal_integral_norm_eq_lintegral_eNorm (hterm_int k)).symm
      simp_rw [hlint]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hsum_norm]
      exact ENNReal.ofReal_ne_top)]
  simp_rw [integral_sq_empProb_sub hindep hlaw hn]
  have hsum_lhs : Summable (fun k ↦ prob p k * (1 - prob p k) / (n : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (mul_nonneg (prob_nonneg p k) (sub_nonneg.mpr (prob_le_one p k)))
        (Nat.cast_nonneg n))
      (fun k ↦ div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (prob_nonneg p k) (by linarith [prob_nonneg p k]))
        (Nat.cast_nonneg n))
      ((summable_prob p).div_const (n : ℝ))
  calc ∑' k, prob p k * (1 - prob p k) / (n : ℝ)
      ≤ ∑' k, prob p k / (n : ℝ) :=
        hsum_lhs.tsum_le_tsum (fun k ↦ div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (prob_nonneg p k) (by linarith [prob_nonneg p k]))
          (Nat.cast_nonneg n)) ((summable_prob p).div_const (n : ℝ))
    _ = (∑' k, prob p k) / (n : ℝ) := tsum_div_const
    _ = 1 / (n : ℝ) := by rw [tsum_prob p]

/-- Almost surely, `prob p k = 0` implies `empProb Z n ω k = 0` for all `k` and `n`. -/
lemma ae_empProb_eq_zero_of_prob_eq_zero [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure Ω} {p : PMF α}
    {Z : ℕ → Ω → α} (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P) :
    ∀ᵐ ω ∂P, ∀ n k, prob p k = 0 → empProb Z n ω k = 0 := by
  have h1 : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ p.support := fun i ↦ by
    have hcompl : P {ω | Z i ω ∉ p.support} = 0 := by
      have hmeas : MeasurableSet (p.supportᶜ) := MeasurableSet.of_discrete
      have hpre : {ω | Z i ω ∉ p.support} = Z i ⁻¹' p.supportᶜ := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable hmeas,
        (hlaw i).map_eq, PMF.toMeasure_apply_eq_zero_iff p hmeas]
      exact disjoint_compl_right
    exact ae_iff.mpr hcompl
  filter_upwards [ae_all_iff.mpr h1] with ω hω n k hk
  rw [empProb_eq_avg_indicator]
  have hzero : ∀ i ∈ Finset.range n, (if Z i ω = k then (1 : ℝ) else 0) = 0 := fun i _ ↦ by
    rw [ite_eq_right]
    intro heq
    have hmem : k ∈ p.support := heq ▸ hω i
    exact False.elim ((PMF.mem_support_iff p k).mp hmem ((prob_eq_zero_iff p k).mp hk))
  simp [Finset.sum_eq_zero hzero]

end

end Papers.arxiv_2205_01022
