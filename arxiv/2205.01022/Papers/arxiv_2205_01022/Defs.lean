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

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Core Definitions for Generalized Shannon's Entropy

This module formalizes the population-level objects of Zhang & Shi (`arXiv:2205.01022v1`):
- Shannon's entropy (`shannonEntropy`, equation (1)) and its asymptotic variance (`shannonVar`,
  Lemma 1);
- Conditional Distribution of Total Collision (CDOTC, `cdotcProb` and `cdotc`, Definition 1);
- Generalized Shannon's Entropy (GSE, `gse`, Definition 2);
- The true asymptotic variance (`gseVar`) and the paper's literal bracketed variance formula
  (`paperGseVar`, used for formal counterexamples in `README.md#formalization-notes`);
- Influence function (`gseInfluence`), positivity characterization (`gseVar_pos_iff`), and strict
  separation between `gseVar` and `paperGseVar`.
-/

namespace Papers.arxiv_2205_01022

open Filter Topology
open scoped ENNReal NNReal BigOperators

public section

variable {α : Type*}

/-- Real-valued probability mass `p_k = (p k).toReal` of a discrete distribution `p : PMF α`. -/
noncomputable def prob (p : PMF α) (k : α) : ℝ :=
  (p k).toReal

lemma prob_def (p : PMF α) (k : α) : prob p k = (p k).toReal := by rfl

@[simp]
lemma prob_nonneg (p : PMF α) (k : α) : 0 ≤ prob p k :=
  ENNReal.toReal_nonneg

lemma prob_le_one (p : PMF α) (k : α) : prob p k ≤ 1 := by
  rw [prob_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one k)

lemma hasSum_prob (p : PMF α) : HasSum (prob p) 1 := by
  have hsum := ENNReal.hasSum_toReal (f := p) (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun k ↦ p.apply_ne_top k), p.tsum_coe, ENNReal.toReal_one] at hsum
  exact hsum

lemma summable_prob (p : PMF α) : Summable (prob p) :=
  (hasSum_prob p).summable

@[simp]
lemma tsum_prob (p : PMF α) : ∑' k, prob p k = 1 :=
  (hasSum_prob p).tsum_eq

lemma prob_eq_zero_iff (p : PMF α) (k : α) : prob p k = 0 ↔ p k = 0 := by
  rw [prob_def, ENNReal.toReal_eq_zero_iff]
  simp [p.apply_ne_top k]

lemma prob_pos_iff (p : PMF α) (k : α) : 0 < prob p k ↔ k ∈ p.support := by
  rw [lt_iff_le_and_ne, and_iff_right (prob_nonneg p k), ne_comm, ne_eq, prob_eq_zero_iff,
    ← ne_eq, PMF.mem_support_iff]

lemma exists_prob_pos (p : PMF α) : ∃ k, 0 < prob p k := by
  obtain ⟨k, hk⟩ := p.support_nonempty
  exact ⟨k, (prob_pos_iff p k).mpr hk⟩

/-- Shannon's entropy `H(p) = - ∑' k, p_k ln p_k` (equation (1) of `asymptoticGSE.tex`). -/
noncomputable def shannonEntropy (p : PMF α) : ℝ :=
  ∑' k, Real.negMulLog (prob p k)

lemma shannonEntropy_def (p : PMF α) :
    shannonEntropy p = ∑' k, Real.negMulLog (prob p k) := by rfl

lemma shannonEntropy_nonneg (p : PMF α) : 0 ≤ shannonEntropy p := by
  rw [shannonEntropy_def]
  exact tsum_nonneg fun k ↦ Real.negMulLog_nonneg (prob_nonneg p k) (prob_le_one p k)

/-- Asymptotic variance `σ² = ∑' k, p_k (ln p_k)² - (∑' k, p_k ln p_k)²` in Lemma 1. -/
noncomputable def shannonVar (p : PMF α) : ℝ :=
  (∑' k, prob p k * (Real.log (prob p k)) ^ 2) - (∑' k, prob p k * Real.log (prob p k)) ^ 2

lemma shannonVar_def (p : PMF α) :
    shannonVar p =
      (∑' k, prob p k * (Real.log (prob p k)) ^ 2) -
        (∑' k, prob p k * Real.log (prob p k)) ^ 2 := by rfl

/-- Total `m`-fold collision probability `S_m(p) = ∑' k, p_k^m`. -/
noncomputable def collisionSum (p : PMF α) (m : ℕ) : ℝ :=
  ∑' k, (prob p k) ^ m

lemma collisionSum_def (p : PMF α) (m : ℕ) :
    collisionSum p m = ∑' k, (prob p k) ^ m := by rfl

lemma summable_prob_pow (p : PMF α) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k ↦ (prob p k) ^ m) := by
  refine Summable.of_nonneg_of_le (fun k ↦ pow_nonneg (prob_nonneg p k) m) (fun k ↦ ?_)
    (summable_prob p)
  calc (prob p k) ^ m ≤ (prob p k) ^ 1 :=
        pow_le_pow_of_le_one (prob_nonneg p k) (prob_le_one p k) hm
    _ = prob p k := pow_one _

lemma collisionSum_pos (p : PMF α) {m : ℕ} (hm : 1 ≤ m) : 0 < collisionSum p m := by
  obtain ⟨k₀, hk₀⟩ := exists_prob_pos p
  rw [collisionSum_def]
  exact lt_of_lt_of_le (pow_pos hk₀ m)
    ((summable_prob_pow p hm).le_tsum k₀ fun k _ ↦ pow_nonneg (prob_nonneg p k) m)

lemma collisionSum_le_one (p : PMF α) {m : ℕ} (hm : 1 ≤ m) : collisionSum p m ≤ 1 := by
  rw [collisionSum_def, ← tsum_prob p]
  refine (summable_prob_pow p hm).tsum_le_tsum (fun k ↦ ?_) (summable_prob p)
  calc (prob p k) ^ m ≤ (prob p k) ^ 1 :=
        pow_le_pow_of_le_one (prob_nonneg p k) (prob_le_one p k) hm
    _ = prob p k := pow_one _

/-- Conditional Distribution of Total Collision (CDOTC) probability masses
`p_{m,k} = p_k^m / ∑' i, p_i^m` (Definition 1 of `asymptoticGSE.tex`). -/
noncomputable def cdotcProb (p : PMF α) (m : ℕ) (k : α) : ℝ :=
  (prob p k) ^ m / collisionSum p m

lemma cdotcProb_def (p : PMF α) (m : ℕ) (k : α) :
    cdotcProb p m k = (prob p k) ^ m / collisionSum p m := by rfl

lemma cdotcProb_nonneg (p : PMF α) {m : ℕ} (hm : 1 ≤ m) (k : α) : 0 ≤ cdotcProb p m k :=
  div_nonneg (pow_nonneg (prob_nonneg p k) m) (collisionSum_pos p hm).le

lemma cdotcProb_le_one (p : PMF α) {m : ℕ} (hm : 1 ≤ m) (k : α) : cdotcProb p m k ≤ 1 := by
  rw [cdotcProb_def, div_le_one (collisionSum_pos p hm)]
  exact (summable_prob_pow p hm).le_tsum k fun i _ ↦ pow_nonneg (prob_nonneg p i) m

lemma hasSum_cdotcProb (p : PMF α) {m : ℕ} (hm : 1 ≤ m) : HasSum (cdotcProb p m) 1 := by
  have hS : collisionSum p m ≠ 0 := (collisionSum_pos p hm).ne'
  have h := (summable_prob_pow p hm).hasSum.div_const (collisionSum p m)
  rw [← collisionSum_def, div_self hS] at h
  exact h

lemma summable_cdotcProb (p : PMF α) {m : ℕ} (hm : 1 ≤ m) : Summable (cdotcProb p m) :=
  (hasSum_cdotcProb p hm).summable

@[simp]
lemma tsum_cdotcProb (p : PMF α) {m : ℕ} (hm : 1 ≤ m) : ∑' k, cdotcProb p m k = 1 :=
  (hasSum_cdotcProb p hm).tsum_eq

lemma cdotcProb_eq_zero_iff (p : PMF α) {m : ℕ} (hm : 1 ≤ m) (k : α) :
    cdotcProb p m k = 0 ↔ prob p k = 0 := by
  rw [cdotcProb_def, div_eq_zero_iff, or_iff_left (collisionSum_pos p hm).ne',
    pow_eq_zero_iff (by omega)]

lemma cdotcProb_pos_iff (p : PMF α) {m : ℕ} (hm : 1 ≤ m) (k : α) :
    0 < cdotcProb p m k ↔ 0 < prob p k := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, and_iff_right (cdotcProb_nonneg p hm k),
    and_iff_right (prob_nonneg p k), ne_comm, ne_comm (a := (0 : ℝ)), ne_eq, ne_eq,
    cdotcProb_eq_zero_iff p hm k]

/-- The `m`-th order Conditional Distribution of Total Collision (CDOTC) as a `PMF α`
(Definition 1 of `asymptoticGSE.tex`). -/
noncomputable def cdotc (p : PMF α) (m : ℕ) (hm : 1 ≤ m) : PMF α :=
  ⟨fun k ↦ ENNReal.ofReal (cdotcProb p m k), by
    rw [HasSum]
    have hcont : Tendsto (fun s : Finset α ↦ ENNReal.ofReal (∑ k ∈ s, cdotcProb p m k))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp (hasSum_cdotcProb p hm)
    rw [ENNReal.ofReal_one] at hcont
    exact hcont.congr fun s ↦ ENNReal.ofReal_sum_of_nonneg fun k _ ↦ cdotcProb_nonneg p hm k⟩

@[simp]
lemma cdotc_apply (p : PMF α) {m : ℕ} (hm : 1 ≤ m) (k : α) :
    cdotc p m hm k = ENNReal.ofReal (cdotcProb p m k) := by rfl

@[simp]
lemma prob_cdotc (p : PMF α) {m : ℕ} (hm : 1 ≤ m) (k : α) :
    prob (cdotc p m hm) k = cdotcProb p m k := by
  rw [prob_def, cdotc_apply, ENNReal.toReal_ofReal (cdotcProb_nonneg p hm k)]

/-- Generalized Shannon's Entropy (GSE) of order `m`:
`H_m(p) = - ∑' k, p_{m,k} ln p_{m,k}` (Definition 2 of `asymptoticGSE.tex`). -/
noncomputable def gse (p : PMF α) (m : ℕ) : ℝ :=
  ∑' k, Real.negMulLog (cdotcProb p m k)

lemma gse_def (p : PMF α) (m : ℕ) :
    gse p m = ∑' k, Real.negMulLog (cdotcProb p m k) := by rfl

lemma gse_eq_shannonEntropy_cdotc (p : PMF α) {m : ℕ} (hm : 1 ≤ m) :
    gse p m = shannonEntropy (cdotc p m hm) := by
  simp only [gse_def, shannonEntropy_def, prob_cdotc]

lemma gse_nonneg (p : PMF α) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ gse p m := by
  rw [gse_eq_shannonEntropy_cdotc p hm]
  exact shannonEntropy_nonneg _

/-- Elementary bound: for `x ∈ [0, 1]`, `Real.negMulLog x ≤ 2 * √x`. -/
lemma negMulLog_le_two_mul_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.negMulLog x ≤ 2 * √x := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · rw [Real.negMulLog, neg_mul]
    have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr hxpos
    have hlog : Real.log (√x)⁻¹ ≤ (√x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
    have hlog_eq : -Real.log x = 2 * Real.log (√x)⁻¹ := by
      rw [Real.log_inv, Real.log_sqrt hx0]
      ring
    calc -(x * Real.log x) = x * (-Real.log x) := by ring
      _ = x * (2 * Real.log (√x)⁻¹) := by rw [hlog_eq]
      _ ≤ x * (2 * ((√x)⁻¹ - 1)) := by gcongr
      _ = 2 * √x - 2 * x := by
            have hsq : √x * √x = x := Real.mul_self_sqrt hx0
            field_simp [hsqrt_pos.ne']
            linarith [hsq]
      _ ≤ 2 * √x := by linarith

/-- Elementary bound: for `x ∈ [0, 1]`, `x * |Real.log x| ^ 2 ≤ 16 * √x`. -/
lemma mul_sq_abs_log_le_sixteen_mul_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * |Real.log x| ^ 2 ≤ 16 * √x := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
    rw [abs_of_nonpos hlog_nonpos, neg_sq]
    have h4pos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hxpos _
    have hlog_le : Real.log ((x ^ ((1 : ℝ) / 4))⁻¹) ≤ (x ^ ((1 : ℝ) / 4))⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr h4pos)]
    have hlog_eq : -Real.log x = 4 * Real.log ((x ^ ((1 : ℝ) / 4))⁻¹) := by
      rw [Real.log_inv, Real.log_rpow hxpos]
      ring
    have hneg_nonneg : 0 ≤ -Real.log x := neg_nonneg.mpr hlog_nonpos
    have hbound : -Real.log x ≤ 4 * (x ^ ((1 : ℝ) / 4))⁻¹ := by linarith
    have hsq : (-Real.log x) ^ 2 ≤ (4 * (x ^ ((1 : ℝ) / 4))⁻¹) ^ 2 :=
      pow_le_pow_left₀ hneg_nonneg hbound 2
    have hpow : x * ((x ^ ((1 : ℝ) / 4))⁻¹) ^ 2 = √x := by
      have hsq4 : (x ^ ((1 : ℝ) / 4)) ^ 2 = √x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, Real.sqrt_eq_rpow]
        norm_num
      calc x * ((x ^ ((1 : ℝ) / 4))⁻¹) ^ 2
          = (√x * √x) * (√x)⁻¹ := by rw [inv_pow, hsq4, Real.mul_self_sqrt hx0]
        _ = √x := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hxpos).ne' (√x)
    calc x * (Real.log x) ^ 2 = x * (-Real.log x) ^ 2 := by ring
      _ ≤ x * (4 * (x ^ ((1 : ℝ) / 4))⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hx0
      _ = 16 * (x * ((x ^ ((1 : ℝ) / 4))⁻¹) ^ 2) := by ring
      _ = 16 * √x := by rw [hpow]

lemma sqrt_cdotcProb_le (p : PMF α) {m : ℕ} (hm : 2 ≤ m) (k : α) :
    √(cdotcProb p m k) ≤ prob p k / √(collisionSum p m) := by
  have hS : 0 < collisionSum p m := collisionSum_pos p (by omega)
  rw [cdotcProb_def, Real.sqrt_div (pow_nonneg (prob_nonneg p k) m)]
  gcongr
  rw [Real.sqrt_le_left (prob_nonneg p k)]
  exact pow_le_pow_of_le_one (prob_nonneg p k) (prob_le_one p k) hm

lemma summable_cdotc_negMulLog (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun k ↦ Real.negMulLog (cdotcProb p m k)) := by
  have hm1 : 1 ≤ m := by omega
  refine Summable.of_nonneg_of_le
    (fun k ↦ Real.negMulLog_nonneg (cdotcProb_nonneg p hm1 k) (cdotcProb_le_one p hm1 k))
    (fun k ↦ (negMulLog_le_two_mul_sqrt (cdotcProb_nonneg p hm1 k)
      (cdotcProb_le_one p hm1 k)).trans
      (mul_le_mul_of_nonneg_left (sqrt_cdotcProb_le p hm k) zero_le_two))
    (((summable_prob p).div_const (√(collisionSum p m))).mul_left 2)

lemma summable_prob_pow_mul_log (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun k ↦ (prob p k) ^ m * Real.log (prob p k)) := by
  have hbound : ∀ k, |(prob p k) ^ m * Real.log (prob p k)| ≤ 2 * prob p k := by
    intro k
    rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
    · simp [← hk0, show m ≠ 0 by omega]
    · have hk1 : prob p k ≤ 1 := prob_le_one p k
      have hlog : Real.log (prob p k) ≤ 0 := Real.log_nonpos hkpos.le hk1
      rw [abs_mul, abs_of_nonneg (pow_nonneg hkpos.le m), abs_of_nonpos hlog]
      have hpow : (prob p k) ^ m ≤ (prob p k) ^ 2 :=
        pow_le_pow_of_le_one hkpos.le hk1 hm
      have h1 : prob p k * (-Real.log (prob p k)) ≤ 2 * √(prob p k) := by
        simpa [Real.negMulLog, neg_mul] using negMulLog_le_two_mul_sqrt hkpos.le hk1
      calc (prob p k) ^ m * (-Real.log (prob p k))
          ≤ (prob p k) ^ 2 * (-Real.log (prob p k)) :=
            mul_le_mul_of_nonneg_right hpow (neg_nonneg.mpr hlog)
        _ = prob p k * (prob p k * (-Real.log (prob p k))) := by ring
        _ ≤ prob p k * (2 * √(prob p k)) :=
            mul_le_mul_of_nonneg_left h1 hkpos.le
        _ ≤ prob p k * (2 * 1) := by
            gcongr
            exact Real.sqrt_le_one.mpr hk1
        _ = 2 * prob p k := by ring
  exact Summable.of_norm_bounded ((summable_prob p).mul_left 2) fun k ↦ by
    simpa [Real.norm_eq_abs] using hbound k

/-- Algebraic decomposition of GSE:
`H_m(p) = ln S_m(p) - (m / S_m(p)) * ∑' k, p_k^m ln p_k`. -/
lemma gse_eq_log_collisionSum_sub (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    gse p m = Real.log (collisionSum p m) -
      (m : ℝ) / collisionSum p m * ∑' k, (prob p k) ^ m * Real.log (prob p k) := by
  have hm1 : 1 ≤ m := by omega
  have hS : 0 < collisionSum p m := collisionSum_pos p hm1
  have hterm : ∀ k, Real.negMulLog (cdotcProb p m k) =
      cdotcProb p m k * Real.log (collisionSum p m) -
        ((m : ℝ) / collisionSum p m) * ((prob p k) ^ m * Real.log (prob p k)) := by
    intro k
    rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
    · have hc0 : cdotcProb p m k = 0 := (cdotcProb_eq_zero_iff p hm1 k).mpr hk0.symm
      simp [hc0, ← hk0, show m ≠ 0 by omega]
    · rw [Real.negMulLog, cdotcProb_def, Real.log_div (pow_pos hkpos m).ne' hS.ne',
        Real.log_pow]
      ring
  rw [gse_def]
  simp_rw [hterm]
  rw [Summable.tsum_sub ((summable_cdotcProb p hm1).mul_right _)
    ((summable_prob_pow_mul_log p hm).mul_left _),
    tsum_mul_right, tsum_cdotcProb p hm1, one_mul, tsum_mul_left]

/-- Repaired asymptotic variance `σ_m²` of `√n (Ĥ_m - H_m)`:
`σ_m² = ∑' k, (m² / p_k) * (p_{m,k} ln p_{m,k} + p_{m,k} H_m)²`.
This repairs the bracket placement in Theorem 1 / Lemma 3 of `asymptoticGSE.tex`. -/
noncomputable def gseVar (p : PMF α) (m : ℕ) : ℝ :=
  ∑' k, ((m : ℝ) ^ 2 / prob p k) *
    (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m) ^ 2

lemma gseVar_def (p : PMF α) (m : ℕ) :
    gseVar p m = ∑' k, ((m : ℝ) ^ 2 / prob p k) *
      (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m) ^ 2 := by rfl

/-- Literal compiled variance formula in Theorem 1 / Lemma 3 of `asymptoticGSE.tex`:
`∑' k, [(m² / p_k) * (p_{m,k} ln p_{m,k} + p_{m,k} H_m)]²`. -/
noncomputable def paperGseVar (p : PMF α) (m : ℕ) : ℝ :=
  ∑' k, (((m : ℝ) ^ 2 / prob p k) *
    (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m)) ^ 2

lemma paperGseVar_def (p : PMF α) (m : ℕ) :
    paperGseVar p m = ∑' k, (((m : ℝ) ^ 2 / prob p k) *
      (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m)) ^ 2 := by rfl

/-- The influence function `g_k = -(m / S_m) * p_k^{m-1} * (ln p_{m,k} + H_m)` for GSE. -/
noncomputable def gseInfluence (p : PMF α) (m : ℕ) (k : α) : ℝ :=
  if prob p k = 0 then 0
  else -((m : ℝ) / prob p k) *
    (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m)

lemma gseInfluence_eq (p : PMF α) {m : ℕ} (hm : 2 ≤ m) (k : α) :
    gseInfluence p m k =
      -((m : ℝ) / collisionSum p m) * (prob p k) ^ (m - 1) *
        (Real.log (cdotcProb p m k) + gse p m) := by
  unfold gseInfluence
  split_ifs with hk
  · rw [hk, zero_pow (by omega)]
    simp
  · rw [cdotcProb_def]
    have hpow : (prob p k) ^ m = prob p k * (prob p k) ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ n => simp [pow_succ']
    rw [hpow]
    field_simp [hk]

lemma gseVar_term_eq (p : PMF α) (m : ℕ) (k : α) :
    ((m : ℝ) ^ 2 / prob p k) *
      (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m) ^ 2 =
      prob p k * (gseInfluence p m k) ^ 2 := by
  unfold gseInfluence
  split_ifs with hk
  · simp [hk]
  · field_simp [hk]

lemma gseInfluence_bounded (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |gseInfluence p m k| ≤ C := by
  have hm1 : 1 ≤ m := by omega
  have hS : 0 < collisionSum p m := collisionSum_pos p hm1
  have hgse0 : 0 ≤ gse p m := gse_nonneg p hm1
  refine ⟨((m : ℝ) / collisionSum p m) * ((m : ℝ) * 2 + |Real.log (collisionSum p m)| + gse p m),
    by positivity, fun k ↦ ?_⟩
  rw [gseInfluence_eq p hm k]
  rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
  · simp only [← hk0, zero_pow (show m - 1 ≠ 0 by omega), mul_zero, zero_mul, abs_zero]
    positivity
  · have hk1 : prob p k ≤ 1 := prob_le_one p k
    have hpow1 : (prob p k) ^ (m - 1) ≤ prob p k := by
      calc (prob p k) ^ (m - 1) ≤ (prob p k) ^ 1 :=
            pow_le_pow_of_le_one hkpos.le hk1 (by omega)
        _ = prob p k := pow_one _
    have hpow_le1 : (prob p k) ^ (m - 1) ≤ 1 := hpow1.trans hk1
    have hlog_eq : Real.log (cdotcProb p m k) =
        (m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m) := by
      rw [cdotcProb_def, Real.log_div (pow_pos hkpos m).ne' hS.ne', Real.log_pow]
    have hneglog : prob p k * (-Real.log (prob p k)) ≤ 2 := by
      have h1 := negMulLog_le_two_mul_sqrt hkpos.le hk1
      rw [Real.negMulLog, neg_mul] at h1
      have h2 : √(prob p k) ≤ 1 := Real.sqrt_le_one.mpr hk1
      linarith
    have hlog_neg : Real.log (prob p k) ≤ 0 := Real.log_nonpos hkpos.le hk1
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) hS),
      abs_of_nonneg (pow_nonneg hkpos.le (m - 1)), hlog_eq, mul_assoc]
    gcongr
    have htri : |(m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m) + gse p m| ≤
        (m : ℝ) * (-Real.log (prob p k)) + |Real.log (collisionSum p m)| + gse p m := by
      calc |(m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m) + gse p m|
          ≤ |(m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m)| + |gse p m| :=
            abs_add_le _ _
        _ ≤ |(m : ℝ) * Real.log (prob p k)| + |-Real.log (collisionSum p m)| + |gse p m| := by
            gcongr
            simpa [sub_eq_add_neg] using
              abs_add_le ((m : ℝ) * Real.log (prob p k)) (-Real.log (collisionSum p m))
        _ = (m : ℝ) * (-Real.log (prob p k)) + |Real.log (collisionSum p m)| + gse p m := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonpos hlog_neg,
              abs_neg, abs_of_nonneg hgse0]
    have hsum_nonneg : 0 ≤ |Real.log (collisionSum p m)| + gse p m := by positivity
    calc (prob p k) ^ (m - 1) *
          |(m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m) + gse p m|
        ≤ (prob p k) ^ (m - 1) *
            ((m : ℝ) * (-Real.log (prob p k)) + |Real.log (collisionSum p m)| + gse p m) :=
          mul_le_mul_of_nonneg_left htri (pow_nonneg hkpos.le (m - 1))
      _ = (m : ℝ) * ((prob p k) ^ (m - 1) * (-Real.log (prob p k))) +
            (prob p k) ^ (m - 1) * (|Real.log (collisionSum p m)| + gse p m) := by ring
      _ ≤ (m : ℝ) * (prob p k * (-Real.log (prob p k))) +
            1 * (|Real.log (collisionSum p m)| + gse p m) := by
          gcongr
          exact neg_nonneg.mpr hlog_neg
      _ ≤ (m : ℝ) * 2 + (|Real.log (collisionSum p m)| + gse p m) := by
          gcongr
          linarith
      _ = (m : ℝ) * 2 + |Real.log (collisionSum p m)| + gse p m := by ring

lemma summable_gseVar_term (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun k ↦ ((m : ℝ) ^ 2 / prob p k) *
      (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m) ^ 2) := by
  obtain ⟨C, _, hC⟩ := gseInfluence_bounded p hm
  simp_rw [gseVar_term_eq]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (prob_nonneg p k) (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left
      (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC k) 2) (prob_nonneg p k))
    ((summable_prob p).mul_right (C ^ 2))

lemma summable_paperGseVar_term (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun k ↦ (((m : ℝ) ^ 2 / prob p k) *
      (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m)) ^ 2) := by
  have hm1 : 1 ≤ m := by omega
  have hS : 0 < collisionSum p m := collisionSum_pos p hm1
  have hgse0 : 0 ≤ gse p m := gse_nonneg p hm1
  have hterm : ∀ k, (((m : ℝ) ^ 2 / prob p k) *
      (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m)) ^ 2 =
      (m : ℝ) ^ 2 * (gseInfluence p m k) ^ 2 := by
    intro k
    unfold gseInfluence
    split_ifs with hk
    · simp [hk]
    · field_simp [hk]
  simp_rw [hterm]
  let M₁ : ℝ := ((m : ℝ) / collisionSum p m) *
    ((m : ℝ) * 2 + |Real.log (collisionSum p m)| + gse p m)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun k ↦ ?_)
    ((summable_prob p).mul_left ((m : ℝ) ^ 2 * M₁ ^ 2))
  rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hkpos
  · have hg0 : gseInfluence p m k = 0 := by simp [gseInfluence, ← hk0]
    simp [hg0, ← hk0]
  · have hk1 : prob p k ≤ 1 := prob_le_one p k
    have hpow_le : (prob p k) ^ (m - 1) ≤ prob p k := by
      calc (prob p k) ^ (m - 1) ≤ (prob p k) ^ 1 :=
            pow_le_pow_of_le_one hkpos.le hk1 (by omega)
        _ = prob p k := pow_one _
    have hlog_eq : Real.log (cdotcProb p m k) =
        (m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m) := by
      rw [cdotcProb_def, Real.log_div (pow_pos hkpos m).ne' hS.ne', Real.log_pow]
    have hneg : prob p k * (-Real.log (prob p k)) ≤ 2 * √(prob p k) := by
      simpa [Real.negMulLog, neg_mul] using negMulLog_le_two_mul_sqrt hkpos.le hk1
    have hlog_neg : Real.log (prob p k) ≤ 0 := Real.log_nonpos hkpos.le hk1
    have hsqrt_le : prob p k ≤ √(prob p k) := by
      calc prob p k = √(prob p k) * √(prob p k) := (Real.mul_self_sqrt hkpos.le).symm
        _ ≤ √(prob p k) * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hk1)
              (Real.sqrt_nonneg _)
        _ = √(prob p k) := mul_one _
    have hsum_nonneg : 0 ≤ |Real.log (collisionSum p m)| + gse p m := by positivity
    have hg_sqrt : |gseInfluence p m k| ≤ M₁ * √(prob p k) := by
      rw [gseInfluence_eq p hm k, abs_mul, abs_mul, abs_neg,
        abs_of_pos (div_pos (by positivity) hS),
        abs_of_nonneg (pow_nonneg hkpos.le (m - 1)), hlog_eq]
      have htri : |(m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m) + gse p m| ≤
          (m : ℝ) * (-Real.log (prob p k)) + |Real.log (collisionSum p m)| + gse p m := by
        calc |(m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m) + gse p m|
            ≤ |(m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m)| + |gse p m| :=
              abs_add_le _ _
          _ ≤ |(m : ℝ) * Real.log (prob p k)| + |-Real.log (collisionSum p m)| + |gse p m| := by
              gcongr
              simpa [sub_eq_add_neg] using
                abs_add_le ((m : ℝ) * Real.log (prob p k)) (-Real.log (collisionSum p m))
          _ = (m : ℝ) * (-Real.log (prob p k)) + |Real.log (collisionSum p m)| + gse p m := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonpos hlog_neg,
                abs_neg, abs_of_nonneg hgse0]
      calc ((m : ℝ) / collisionSum p m) * (prob p k) ^ (m - 1) *
            |(m : ℝ) * Real.log (prob p k) - Real.log (collisionSum p m) + gse p m|
          ≤ ((m : ℝ) / collisionSum p m) * ((prob p k) ^ (m - 1) *
              ((m : ℝ) * (-Real.log (prob p k)) + |Real.log (collisionSum p m)| + gse p m)) := by
            rw [mul_assoc]; gcongr
        _ = ((m : ℝ) / collisionSum p m) *
              ((m : ℝ) * ((prob p k) ^ (m - 1) * (-Real.log (prob p k))) +
                (prob p k) ^ (m - 1) * (|Real.log (collisionSum p m)| + gse p m)) := by ring
        _ ≤ ((m : ℝ) / collisionSum p m) *
              ((m : ℝ) * (prob p k * (-Real.log (prob p k))) +
                √(prob p k) * (|Real.log (collisionSum p m)| + gse p m)) := by
            gcongr
            · exact neg_nonneg.mpr hlog_neg
            · exact hpow_le.trans hsqrt_le
        _ ≤ ((m : ℝ) / collisionSum p m) *
              ((m : ℝ) * (2 * √(prob p k)) +
                √(prob p k) * (|Real.log (collisionSum p m)| + gse p m)) := by
            gcongr
        _ = M₁ * √(prob p k) := by dsimp [M₁]; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hg_sqrt 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hkpos.le] at hsq
    calc (m : ℝ) ^ 2 * (gseInfluence p m k) ^ 2
        ≤ (m : ℝ) ^ 2 * (M₁ ^ 2 * prob p k) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (m : ℝ) ^ 2 * M₁ ^ 2 * prob p k := by ring

lemma gseVar_nonneg (p : PMF α) (m : ℕ) : 0 ≤ gseVar p m := by
  rw [gseVar_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (div_nonneg (sq_nonneg _) (prob_nonneg p k)) (sq_nonneg _)

lemma paperGseVar_nonneg (p : PMF α) (m : ℕ) : 0 ≤ paperGseVar p m := by
  rw [paperGseVar_def]
  exact tsum_nonneg fun _ ↦ sq_nonneg _

lemma gseVar_eq_tsum_influence_sq (p : PMF α) (m : ℕ) :
    gseVar p m = ∑' k, prob p k * (gseInfluence p m k) ^ 2 := by
  rw [gseVar_def]
  congr 1; ext k; exact gseVar_term_eq p m k

lemma tsum_prob_mul_gseInfluence (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    ∑' k, prob p k * gseInfluence p m k = 0 := by
  have hm1 : 1 ≤ m := by omega
  have hterm : ∀ k, prob p k * gseInfluence p m k =
      (m : ℝ) * Real.negMulLog (cdotcProb p m k) - (m : ℝ) * gse p m * cdotcProb p m k := by
    intro k
    unfold gseInfluence
    split_ifs with hk
    · have hc0 : cdotcProb p m k = 0 := (cdotcProb_eq_zero_iff p hm1 k).mpr hk
      simp [hk, hc0]
    · rw [Real.negMulLog]
      field_simp [hk]
      ring
  simp_rw [hterm]
  rw [Summable.tsum_sub ((summable_cdotc_negMulLog p hm).mul_left _)
    ((summable_cdotcProb p hm1).mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_cdotcProb p hm1, mul_one, ← gse_def, sub_self]

/-- Characterization of positive asymptotic variance: for `m ≥ 2`, `gseVar p m > 0` if and only if
`p` is not uniform on its support (i.e., there exist two distinct positive probability masses). -/
theorem gseVar_pos_iff (p : PMF α) {m : ℕ} (hm : 2 ≤ m) :
    0 < gseVar p m ↔ ∃ j k, 0 < prob p j ∧ 0 < prob p k ∧ prob p j ≠ prob p k := by
  have hm1 : 1 ≤ m := by omega
  have hS : 0 < collisionSum p m := collisionSum_pos p hm1
  constructor
  · intro hpos
    by_contra h
    push Not at h
    obtain ⟨k₀, hk₀⟩ := exists_prob_pos p
    have hconst : ∀ k, 0 < prob p k → cdotcProb p m k = cdotcProb p m k₀ := by
      intro k hk
      rw [cdotcProb_def, cdotcProb_def, h k k₀ hk hk₀]
    have hgse : gse p m = -Real.log (cdotcProb p m k₀) := by
      rw [gse_def]
      have hterm : ∀ k, Real.negMulLog (cdotcProb p m k) =
          (-Real.log (cdotcProb p m k₀)) * cdotcProb p m k := by
        intro k
        rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hk
        · have hc0 : cdotcProb p m k = 0 := (cdotcProb_eq_zero_iff p hm1 k).mpr hk0.symm
          simp [hc0]
        · rw [Real.negMulLog, hconst k hk]; ring
      simp_rw [hterm]
      rw [tsum_mul_left, tsum_cdotcProb p hm1, mul_one]
    have hzero : gseVar p m = 0 := by
      rw [gseVar_def]
      have hterm0 : ∀ k, ((m : ℝ) ^ 2 / prob p k) *
          (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m) ^ 2 = 0 := by
        intro k
        rcases eq_or_lt_of_le (prob_nonneg p k) with hk0 | hk
        · simp [← hk0]
        · rw [hconst k hk, hgse]; ring
      simp [hterm0]
    linarith
  · rintro ⟨j, k, hj, hk, hne⟩
    have hcne : cdotcProb p m j ≠ cdotcProb p m k := by
      intro heq
      rw [cdotcProb_def, cdotcProb_def, div_left_inj₀ hS.ne'] at heq
      have hinj := pow_left_inj₀ hj.le hk.le (show m ≠ 0 by omega)
      exact hne (hinj.mp heq)
    have hlogne : Real.log (cdotcProb p m j) ≠ Real.log (cdotcProb p m k) := by
      intro heq
      exact hcne ((Real.log_injOn_pos ((cdotcProb_pos_iff p hm1 j).mpr hj)
        ((cdotcProb_pos_iff p hm1 k).mpr hk)) heq)
    have hex : ∃ i, 0 < prob p i ∧ Real.log (cdotcProb p m i) + gse p m ≠ 0 := by
      by_cases h1 : Real.log (cdotcProb p m j) + gse p m = 0
      · refine ⟨k, hk, fun h2 ↦ hlogne ?_⟩
        linarith
      · exact ⟨j, hj, h1⟩
    obtain ⟨i, hi, hne0⟩ := hex
    have hterm_pos : 0 < ((m : ℝ) ^ 2 / prob p i) *
        (cdotcProb p m i * Real.log (cdotcProb p m i) + cdotcProb p m i * gse p m) ^ 2 := by
      have hci : 0 < cdotcProb p m i := (cdotcProb_pos_iff p hm1 i).mpr hi
      have hfac : cdotcProb p m i * Real.log (cdotcProb p m i) + cdotcProb p m i * gse p m =
          cdotcProb p m i * (Real.log (cdotcProb p m i) + gse p m) := by ring
      rw [hfac]
      exact mul_pos (div_pos (by positivity) hi) (sq_pos_of_ne_zero (mul_ne_zero hci.ne' hne0))
    rw [gseVar_def]
    exact lt_of_lt_of_le hterm_pos ((summable_gseVar_term p hm).le_tsum i fun r _ ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (prob_nonneg p r)) (sq_nonneg _))

/-- Any probability distribution with infinite support automatically has `0 < gseVar p m` for
all `m ≥ 2`. -/
theorem gseVar_pos_of_infinite_support (p : PMF α) {m : ℕ} (hm : 2 ≤ m)
    (hinf : p.support.Infinite) : 0 < gseVar p m := by
  rw [gseVar_pos_iff p hm]
  obtain ⟨j, hj⟩ := exists_prob_pos p
  by_contra hall
  push Not at hall
  have hsub : p.support ⊆ {k | prob p j ≤ prob p k} := fun k hk ↦ by
    rw [Set.mem_ofPred_eq, hall k j ((prob_pos_iff p k).mpr hk) hj]
  have hfin : {k | prob p j ≤ prob p k}.Finite := by
    have hten := (summable_prob p).tendsto_cofinite_zero
    have hev : ∀ᶠ k in Filter.cofinite, prob p k < prob p j :=
      hten.eventually (gt_mem_nhds hj)
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun k hk ↦ not_lt.mpr hk
  exact hinf (hfin.subset hsub)

/-- Whenever `gseVar p m > 0` and `m ≥ 2`, the paper's literal bracketed variance formula
`paperGseVar p m` strictly exceeds `4 * gseVar p m` (hence `paperGseVar p m ≠ gseVar p m`). -/
theorem four_mul_gseVar_lt_paperGseVar (p : PMF α) {m : ℕ} (hm : 2 ≤ m)
    (hpos : 0 < gseVar p m) : 4 * gseVar p m < paperGseVar p m := by
  classical
  have hlt1 : ∀ k, prob p k < 1 := by
    intro k
    by_contra h
    push Not at h
    have hk1 : prob p k = 1 := le_antisymm (prob_le_one p k) h
    have hother : ∀ j, j ≠ k → prob p j = 0 := by
      intro j hjk
      by_contra hne
      have hjpos : 0 < prob p j := lt_of_le_of_ne (prob_nonneg p j) (Ne.symm hne)
      have hsum := (summable_prob p).sum_le_tsum ({k, j} : Finset α)
        (fun i _ ↦ prob_nonneg p i)
      rw [tsum_prob p, Finset.sum_pair hjk.symm, hk1] at hsum
      linarith
    obtain ⟨j₁, j₂, hj₁, hj₂, hne⟩ := (gseVar_pos_iff p hm).mp hpos
    have eq1 : j₁ = k := by by_contra hc; linarith [hother j₁ hc]
    have eq2 : j₂ = k := by by_contra hc; linarith [hother j₂ hc]
    exact hne (by rw [eq1, eq2])
  have hratio : ∀ k, 4 * (prob p k * (gseInfluence p m k) ^ 2) ≤
      (m : ℝ) ^ 2 * (gseInfluence p m k) ^ 2 := by
    intro k
    have hm4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have h1 : 4 * prob p k ≤ (m : ℝ) ^ 2 := by
      nlinarith [prob_le_one p k, prob_nonneg p k]
    nlinarith [sq_nonneg (gseInfluence p m k)]
  have hex : ∃ k, 4 * (prob p k * (gseInfluence p m k) ^ 2) <
      (m : ℝ) ^ 2 * (gseInfluence p m k) ^ 2 := by
    by_contra hall
    push Not at hall
    have hzero : gseVar p m = 0 := by
      rw [gseVar_eq_tsum_influence_sq]
      have hterm0 : ∀ k, prob p k * (gseInfluence p m k) ^ 2 = 0 := fun k ↦ by
        have hk := hall k
        have hm4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
        have hstrict : 4 * prob p k < (m : ℝ) ^ 2 := by
          nlinarith [hlt1 k, prob_nonneg p k]
        have hg0 : (gseInfluence p m k) ^ 2 = 0 := by
          by_contra hne
          have hsqpos : 0 < (gseInfluence p m k) ^ 2 :=
            lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
          nlinarith
        simp [hg0]
      simp [hterm0]
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  have hpaper_eq : paperGseVar p m = ∑' k, (m : ℝ) ^ 2 * (gseInfluence p m k) ^ 2 := by
    rw [paperGseVar_def]
    congr 1; ext k
    unfold gseInfluence
    split_ifs with hk
    · simp [hk]
    · field_simp [hk]
  have hsum1 : Summable (fun k ↦ 4 * (prob p k * (gseInfluence p m k) ^ 2)) := by
    have h := summable_gseVar_term p hm
    simp_rw [gseVar_term_eq] at h
    exact h.mul_left 4
  have hsum2 : Summable (fun k ↦ (m : ℝ) ^ 2 * (gseInfluence p m k) ^ 2) := by
    have h := summable_paperGseVar_term p hm
    have heq : (fun k ↦ (((m : ℝ) ^ 2 / prob p k) *
        (cdotcProb p m k * Real.log (cdotcProb p m k) + cdotcProb p m k * gse p m)) ^ 2) =
        (fun k ↦ (m : ℝ) ^ 2 * (gseInfluence p m k) ^ 2) := by
      ext k; unfold gseInfluence; split_ifs with hk
      · simp [hk]
      · field_simp [hk]
    rwa [heq] at h
  rw [gseVar_eq_tsum_influence_sq, hpaper_eq, ← tsum_mul_left]
  exact hsum1.tsum_lt_tsum (i := k₀) hratio hk₀ hsum2

end

end Papers.arxiv_2205_01022
