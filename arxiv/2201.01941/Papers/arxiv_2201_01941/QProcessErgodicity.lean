module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import «Papers».arxiv_2201_01941.LocalReturnLimits
public import «Papers».arxiv_2201_01941.LambdaInvariance
public import «Papers».arxiv_2201_01941.QProcessKolmogorov

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Classification and Positive/Null Recurrence of the Markov Q-Process

This module formalizes the opening of Section 4.2 (`main.tex` lines 1270–1311, Eq. (4.16) and
Theorem 15) of Azam A. Imomov's paper *"On conditioned limit structure of the Markov Branching
Process without finite second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.01941».hasMQPLogCondition_iff_hasXLogXCondition_of_isSubcriticalMBP`,
  `Papers.«arxiv-2201.01941».eq_4_16_supercritical_counterexample`: equivalence of Eq. (4.16)
  and Eq. (2.12) in the subcritical regime ($q = 1$) and supercritical separation counterexample.
- `Papers.«arxiv-2201.01941».mqpTransitionProb_one_one_pos`,
  `Papers.«arxiv-2201.01941».isMQPInvariantMeasure_const_mul_nat_mul_pow_mul_mbpRatioLimit`,
  `Papers.«arxiv-2201.01941».continuousOn_mbpPGF_space`,
  `Papers.«arxiv-2201.01941».continuousOn_mqpReducedInfinitesimalPGF`,
  `Papers.«arxiv-2201.01941».continuousOn_mbpInfinitesimalPGF_mul_extinctionProb`,
  `Papers.«arxiv-2201.01941».continuousOn_inv_mbpInfinitesimalPGF`,
  `Papers.«arxiv-2201.01941».tendsto_mbpInfinitesimalPGF_div_sub`,
  `Papers.«arxiv-2201.01941».tendsto_mbpInfinitesimalPGF_mul_extinctionProb_div`,
  `Papers.«arxiv-2201.01941».tendsto_mbpScaledPGF_pow_pred`: shared continuity, limit, and
  invariant-measure helper theorems for the MQP limit theorems.
- `Papers.«arxiv-2201.01941».mqpTransitionProb_one_one_eq_exp_integral`,
  `Papers.«arxiv-2201.01941».integrableOn_mqpReduced_div_mbpScaled_of_hasMQPLogCondition`,
  `Papers.«arxiv-2201.01941».theorem15_positive`, `Papers.«arxiv-2201.01941».theorem15_null`:
  Theorem 15 positive-recurrence and null-recurrence classification of the MQP.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 4.2:
  - Eq. (4.16) (`lines 1270–1277`):
    `hasMQPLogCondition_iff_hasXLogXCondition_of_isSubcriticalMBP`,
    `eq_4_16_supercritical_counterexample`.
  - Theorem 15 (`lines 1280–1311`): `mqpTransitionProb_one_one_eq_exp_integral`,
    `integrableOn_mqpReduced_div_mbpScaled_of_hasMQPLogCondition`, `theorem15_positive`,
    `theorem15_null`.

## Formalization notes

- Section 4.2 (`main.tex` lines 1270–1277) states that Eq. (2.12) is equivalent to
  Eq. (4.16) when $\beta < 1$. While equivalence holds for subcritical MBPs ($a < 0$, $q = 1$,
  `hasMQPLogCondition_iff_hasXLogXCondition_of_isSubcriticalMBP`), when $a > 0$ ($q < 1$)
  Eq. (4.16) holds strictly more generally than Eq. (2.12)
  (`eq_4_16_supercritical_counterexample`; see `README.md#formalization-notes` §8).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Eq. (4.16) subcritical equivalence and supercritical separation -/

section LogConditionEquivalence

/-- In the subcritical regime ($a < 0$, so $q = 1$), the MQP logarithmic moment condition (4.16)
$\sum_{j=1}^\infty \lambda_j \ln j < \infty$ is equivalent to the MBP $x \log x$ condition (2.12)
$\sum_{j=0}^\infty a_j j \ln j < \infty$. -/
theorem hasMQPLogCondition_iff_hasXLogXCondition_of_isSubcriticalMBP {a : ℕ → ℝ}
    (hsub : IsSubcriticalMBP a) :
    HasMQPLogCondition a ↔ HasXLogXCondition a := by
  have hq1 : mbpExtinctionProb a = 1 :=
    (mbpExtinctionProb_eq_one_iff hsub.hasFiniteBranchingMean).mpr hsub.branchingMean_lt_zero.le
  rw [hasMQPLogCondition_iff_summable_scaled, hasXLogXCondition_iff, hq1]
  exact summable_congr fun j ↦ by simp

private lemma summable_one_div_add_three_mul_log_sq :
    Summable (fun n : ℕ ↦ 1 / (((n + 3 : ℝ)) * (Real.log (n + 3)) ^ 2)) := by
  let f : ℕ → ℝ := fun n ↦ 1 / (((n + 3 : ℝ)) * (Real.log (n + 3)) ^ 2)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]
    have hlog : 0 < Real.log ((n : ℝ) + 3) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 3))
    positivity
  have hf_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := fun m n _ hmn ↦ by
    dsimp only [f]
    have hm1 : (1 : ℝ) < (m : ℝ) + 3 := by exact_mod_cast (by omega : 1 < m + 3)
    have hmn_r : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by exact_mod_cast Nat.add_le_add_right hmn 3
    have hlog_pos : 0 < Real.log ((m : ℝ) + 3) := Real.log_pos hm1
    exact one_div_le_one_div_of_le (mul_pos (by linarith) (sq_pos_of_pos hlog_pos))
      (mul_le_mul hmn_r (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by linarith) hmn_r) 2)
        (sq_nonneg _) (by linarith))
  rw [← summable_condensed_iff_of_nonneg hf_nn hf_anti, ← summable_nat_add_iff 1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbase : Summable (fun k : ℕ ↦ (1 / (Real.log 2) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hbase
  dsimp only [f]
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hlog_ge : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 3) := by
    rw [← Real.log_pow]; refine Real.log_le_log (by positivity) ?_; push_cast; linarith
  have hden_ge : (2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
      (((2 ^ (k + 1) : ℕ) : ℝ) + 3) * (Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 3)) ^ 2 :=
    mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (mul_nonneg (by positivity) hlog2.le) hlog_ge 2) (sq_nonneg _)
      (by positivity)
  refine (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (mul_pos h2pow_pos (sq_pos_of_pos (mul_pos (by positivity) hlog2)))
      hden_ge) h2pow_pos.le).trans_eq ?_
  field_simp [h2pow_pos.ne', hlog2.ne', (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]

private lemma not_summable_one_div_add_three_mul_log :
    ¬ Summable (fun n : ℕ ↦ 1 / (((n + 3 : ℝ)) * Real.log (n + 3))) := by
  let g : ℕ → ℝ := fun n ↦ 1 / (((n + 3 : ℝ)) * Real.log (n + 3))
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    dsimp only [g]
    have hlog : 0 < Real.log ((n : ℝ) + 3) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 3))
    positivity
  have hg_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → g n ≤ g m := fun m n _ hmn ↦ by
    dsimp only [g]
    have hm1 : (1 : ℝ) < (m : ℝ) + 3 := by exact_mod_cast (by omega : 1 < m + 3)
    have hmn_r : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by exact_mod_cast Nat.add_le_add_right hmn 3
    have hlog_pos : 0 < Real.log ((m : ℝ) + 3) := Real.log_pos hm1
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hlog_pos)
      (mul_le_mul hmn_r (Real.log_le_log (by linarith) hmn_r) hlog_pos.le (by linarith))
  intro hsum
  have hcond := (summable_nat_add_iff 1).mpr
    ((summable_condensed_iff_of_nonneg hg_nn hg_anti).mpr hsum)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hharm : Summable (fun k : ℕ ↦ (1 / (4 * Real.log 2)) * (1 / ((k + 3 : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hcond
    dsimp only [g]
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hadd_le : ((2 ^ (k + 1) : ℕ) : ℝ) + 3 ≤ 4 * (2 : ℝ) ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      exact_mod_cast (by omega : 2 ^ (k + 1) + 3 ≤ 4 * 2 ^ (k + 1))
    have hlog_le : Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 3) ≤ ((k + 3 : ℕ) : ℝ) * Real.log 2 := by
      have hpow_eq : (4 : ℝ) * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 3) := by
        rw [pow_add]; norm_num; ring
      calc Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 3)
          ≤ Real.log ((4 : ℝ) * (2 : ℝ) ^ (k + 1)) := Real.log_le_log (by positivity) hadd_le
        _ = ((k + 3 : ℕ) : ℝ) * Real.log 2 := by rw [hpow_eq, Real.log_pow]
    have h2_ge1 : (1 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hlog_pos : 0 < Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 3) := Real.log_pos (by linarith)
    have hden_le : (((2 ^ (k + 1) : ℕ) : ℝ) + 3) * Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + 3) ≤
        4 * (2 : ℝ) ^ (k + 1) * (((k + 3 : ℕ) : ℝ) * Real.log 2) :=
      mul_le_mul hadd_le hlog_le hlog_pos.le (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (mul_pos (by positivity) hlog_pos) hden_le) h2pow_pos.le)
    field_simp [h2pow_pos.ne', hlog2.ne', (by positivity : ((k + 3 : ℕ) : ℝ) ≠ 0)]
    exact le_rfl
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 3).mp
    ((hharm.mul_left (4 * Real.log 2)).congr fun k ↦ by field_simp [hlog2.ne']))

/-- Supercritical separation counterexample for Eq. (4.16) vs. Eq. (2.12): for
$a_0 = 1$, $a_2 = 4$, $a_{n+3} = ((n+3) \ln(n+3))^{-2}$, and $a_1 = -(a_0 + a_2 + \sum a_{n+3})$,
the MBP is supercritical with finite branching mean ($a \ge 3 > 0$), so $q < 1$, the MQP is
restrictive and satisfies Eq. (4.16), yet Eq. (2.12) fails. -/
theorem eq_4_16_supercritical_counterexample :
    let tail : ℕ → ℝ := fun n ↦ 1 / (((n + 3 : ℝ) ^ 2) * (Real.log (n + 3)) ^ 2)
    let a : ℕ → ℝ := fun j ↦ match j with
      | 0 => 1
      | 1 => -(1 + 4 + ∑' n : ℕ, tail n)
      | 2 => 4
      | n + 3 => tail n
    IsSupercriticalMBP a ∧ IsRestrictiveMQP a ∧ HasMQPLogCondition a ∧
      ¬ HasXLogXCondition a := by
  intro tail a
  have htail_nn : ∀ n : ℕ, 0 ≤ tail n := fun n ↦ by
    dsimp only [tail]
    have hlog : 0 < Real.log ((n : ℝ) + 3) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 3))
    positivity
  have htail_sum : Summable tail := by
    refine Summable.of_nonneg_of_le htail_nn (fun n ↦ ?_) summable_one_div_add_three_mul_log_sq
    dsimp only [tail]
    have hn1 : (1 : ℝ) < (n : ℝ) + 3 := by exact_mod_cast (by omega : 1 < n + 3)
    exact one_div_le_one_div_of_le (mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos hn1)))
      (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  have ha_sum : Summable a := (summable_nat_add_iff 3).mp htail_sum
  have ha_tsum : ∑' j : ℕ, a j = 0 := by
    rw [← ha_sum.sum_add_tsum_nat_add 3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a]; ring
  have har : IsMarkovBranchingRates a := by
    refine ⟨by norm_num [a], fun j hj ↦ ?_, ha_sum, ha_tsum, ?_⟩
    · rcases j with _ | _ | _ | n
      · norm_num [a]
      · exact absurd rfl hj
      · norm_num [a]
      · exact htail_nn n
    · have htail_tsum_nn : 0 ≤ ∑' n : ℕ, tail n := tsum_nonneg htail_nn
      simp only [a]; linarith
  have hmul_tail : Summable (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) * tail n) := by
    refine summable_one_div_add_three_mul_log_sq.congr fun n ↦ ?_
    dsimp only [tail]
    have hn_ne : (n : ℝ) + 3 ≠ 0 := by positivity
    push_cast; field_simp [hn_ne]
  have ha_mean : HasFiniteBranchingMean a := ⟨har, (summable_nat_add_iff 3).mp hmul_tail⟩
  have hmean_pos : 0 < branchingMean a := by
    rw [branchingMean_def, ← ha_mean.summable_mul.sum_add_tsum_nat_add 3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a]
    have hdiff_nn : 0 ≤ ∑' n : ℕ, (((n + 3 : ℕ) : ℝ) - 1) * tail n :=
      tsum_nonneg fun n ↦ mul_nonneg (by push_cast; linarith) (htail_nn n)
    have htsum_eq : (∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * tail n) - (∑' n : ℕ, tail n) =
        ∑' n : ℕ, (((n + 3 : ℕ) : ℝ) - 1) * tail n := by
      rw [← hmul_tail.tsum_sub htail_sum]
      exact tsum_congr fun n ↦ by ring
    norm_num at *; linarith
  have hsup : IsSupercriticalMBP a := ⟨ha_mean, hmean_pos⟩
  have hnc : ¬ IsCriticalMBP a := fun hc ↦ hmean_pos.ne' hc.branchingMean_eq_zero
  refine ⟨hsup, (isRestrictiveMQP_iff_not_isCriticalMBP ha_mean).mpr hnc,
    hasMQPLogCondition_of_isSupercriticalMBP hsup, fun hx ↦ ?_⟩
  rw [hasXLogXCondition_iff, ← summable_nat_add_iff 3] at hx
  refine not_summable_one_div_add_three_mul_log (hx.congr fun n ↦ ?_)
  dsimp only [a, tail]
  have hn_ne : (n : ℝ) + 3 ≠ 0 := by positivity
  have hlog_ne : Real.log ((n : ℝ) + 3) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 3))).ne'
  push_cast; field_simp [hn_ne, hlog_ne]

end LogConditionEquivalence

/-! ### 2. Shared helpers for MQP invariant measures, continuity, and limits -/

section SharedHelpers

/-- Strict positivity $\mathcal{Q}_{11}(t) > 0$ for all $t \ge 0$. -/
theorem mqpTransitionProb_one_one_pos {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t : ℝ} (ht : 0 ≤ t) : 0 < mqpTransitionProb a 1 1 t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [mqpTransitionProb_zero_time a le_rfl 1]
  · exact mqpTransitionProb_pos ha le_rfl le_rfl ht_pos

/-- Scaled $j q^{j - 1} \mu_j$ defines an invariant measure for the MQP. -/
theorem isMQPInvariantMeasure_const_mul_nat_mul_pow_mul_mbpRatioLimit {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {c : ℝ} (hc : 0 ≤ c) :
    IsMQPInvariantMeasure a
      (fun j : ℕ ↦ if j = 0 then 0 else c * (j : ℝ) * mbpExtinctionProb a ^ (j - 1) *
        mbpRatioLimit a j) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hβ0 : 0 < mbpDecayBase a := mbpDecayBase_pos a
  rw [isMQPInvariantMeasure_iff]
  refine ⟨by simp, fun j hj ↦ ?_, fun t ht j hj ↦ ?_⟩
  · have hj0 : j ≠ 0 := by omega
    simp only [hj0, ↓reduceIte]
    exact mul_nonneg (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg j)) (pow_nonneg hq0.le _))
      (mbpRatioLimit_nonneg ha j)
  · obtain ⟨hsum_μ, heq_μ⟩ := theorem5_invariant_eq ha ht hj
    let factor : ℝ := c * (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * mbpDecayBase a ^ (-t)
    have hcongr : (fun i : ℕ ↦
        (if i = 0 then 0 else c * (i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a i) *
          mqpTransitionProb a i j t) =
        fun i : ℕ ↦ factor * (mbpRatioLimit a i * mbpTransitionProb a i j t) := by
      ext i
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast hi0
        have hβt_ne : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos hβ0 t).ne'
        have hq_pow : mbpExtinctionProb a ^ (i - 1) *
            mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) = mbpExtinctionProb a ^ (j - 1) := by
          rw [← zpow_natCast, ← zpow_add₀ hq0.ne', ← zpow_natCast]; congr 1; omega
        simp only [hi0, ↓reduceIte]
        rw [mqpTransitionProb_of_pos a hi1 hj t]
        dsimp only [factor]; rw [Real.rpow_neg hβ0.le]
        calc c * (i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a i *
              ((j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) /
                ((i : ℝ) * mbpDecayBase a ^ t) * mbpTransitionProb a i j t)
            = c * (j : ℝ) *
                (mbpExtinctionProb a ^ (i - 1) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ))) *
                (mbpDecayBase a ^ t)⁻¹ * (mbpRatioLimit a i * mbpTransitionProb a i j t) := by
              field_simp [hi_ne, hβt_ne]
          _ = c * (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * (mbpDecayBase a ^ t)⁻¹ *
                (mbpRatioLimit a i * mbpTransitionProb a i j t) := by rw [hq_pow]
    rw [hcongr]
    refine ⟨hsum_μ.mul_left factor, ?_⟩
    rw [tsum_mul_left, ← heq_μ]
    have hj0 : j ≠ 0 := by omega
    simp only [hj0, ↓reduceIte]
    dsimp only [factor]
    rw [← mul_assoc, mul_assoc (c * (j : ℝ) * mbpExtinctionProb a ^ (j - 1)),
      Real.rpow_neg hβ0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hβ0 t).ne', mul_one]

/-- Spatial continuity of $s \mapsto F(t; s)$ on $[0, b]$ for $b < 1$. -/
theorem continuousOn_mbpPGF_space {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (t : ℝ) {s : ℝ} (hs1 : s < 1) : ContinuousOn (mbpPGF a t) (Icc 0 s) := by
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure ha t
  exact ((TauCeti.Probability.analyticOnNhd_pgf (mbpSingleMeasure a t)).continuousOn.mono
    fun u (hu : u ∈ Icc 0 s) ↦ ⟨by linarith [hu.1], hu.2.trans_lt hs1⟩).congr
    fun u _ ↦ mbpPGF_def a t u

/-- Continuity of the reduced MQP infinitesimal generator $h(s)$ on $[-1, 1]$. -/
theorem continuousOn_mqpReducedInfinitesimalPGF {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) :
    ContinuousOn (mqpReducedInfinitesimalPGF a) (Icc (-1 : ℝ) 1) := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  have hq1 := mbpExtinctionProb_le_one har
  have h1 : ContinuousOn (fun x : ℝ ↦ mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * x))
      (Icc (-1 : ℝ) 1) :=
    (continuousOn_mbpInfinitesimalPGFDeriv ha).comp (continuousOn_const.mul continuousOn_id)
      fun x (hx : x ∈ Icc (-1 : ℝ) 1) ↦
        ⟨by change -1 ≤ mbpExtinctionProb a * x; nlinarith [hq0, hq1, hx.1, hx.2],
         by change mbpExtinctionProb a * x ≤ 1; nlinarith [hq0, hq1, hx.1, hx.2]⟩
  exact (h1.sub continuousOn_const).congr fun x _ ↦ mqpReducedInfinitesimalPGF_def a x

/-- Continuity of $x \mapsto f(qx)$ on $[0, s]$ for $s \le 1$. -/
theorem continuousOn_mbpInfinitesimalPGF_mul_extinctionProb {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {s : ℝ} (hs1 : s ≤ 1) :
    ContinuousOn (fun x : ℝ ↦ mbpInfinitesimalPGF a (mbpExtinctionProb a * x)) (Icc 0 s) := by
  have hq0 := mbpExtinctionProb_pos ha
  have hq1 := mbpExtinctionProb_le_one ha
  exact (continuousOn_mbpInfinitesimalPGF ha).comp (continuousOn_const.mul continuousOn_id)
    fun x (hx : x ∈ Icc 0 s) ↦
      ⟨by change -1 ≤ mbpExtinctionProb a * x; nlinarith [hq0, hx.1],
       by change mbpExtinctionProb a * x ≤ 1; nlinarith [hq0, hq1, hx.2, hs1]⟩

/-- Continuity of $u \mapsto 1 / f(u)$ on the nonempty interval $[0, b]$ for $0 \le b < q$. -/
theorem continuousOn_inv_mbpInfinitesimalPGF {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {b : ℝ} (hb0 : 0 ≤ b) (hb : b < mbpExtinctionProb a) :
    (Icc (0 : ℝ) b).Nonempty ∧
      ContinuousOn (fun u : ℝ ↦ 1 / mbpInfinitesimalPGF a u) (Icc 0 b) :=
  ⟨nonempty_Icc.mpr hb0, continuousOn_const.div ((continuousOn_mbpInfinitesimalPGF ha).mono
    fun u (hu : u ∈ Icc 0 b) ↦
      ⟨by linarith [hu.1], (hu.2.trans_lt hb).le.trans (mbpExtinctionProb_le_one ha)⟩)
    fun u (hu : u ∈ Icc 0 b) ↦
      (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb ha hu.1 (hu.2.trans_lt hb)).ne'⟩

private lemma continuousOn_mqpReduced_div_mbpScaled {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {s : ℝ} (hs1 : s < 1) :
    ContinuousOn
      (fun x : ℝ ↦ mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x)
      (Icc 0 s) :=
  ((continuousOn_mqpReducedInfinitesimalPGF ha).mono
    fun x (hx : x ∈ Icc 0 s) ↦ ⟨by linarith [hx.1], hx.2.trans hs1.le⟩).div
    ((continuousOn_mbpScaledInfinitesimalPGF ha.isMarkovBranchingRates).mono
      fun x (hx : x ∈ Icc 0 s) ↦ ⟨by linarith [hx.1], hx.2.trans hs1.le⟩)
    fun x (hx : x ∈ Icc 0 s) ↦
      (mbpScaledInfinitesimalPGF_pos ha.isMarkovBranchingRates ⟨hx.1, hx.2.trans_lt hs1⟩).ne'

/-- Slope limit $f(u)/(u - q) \to f'(q)$ as $u \to q$ within $[-1, 1] \setminus \{q\}$. -/
theorem tendsto_mbpInfinitesimalPGF_div_sub {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    Tendsto (fun u : ℝ ↦ mbpInfinitesimalPGF a u / (u - mbpExtinctionProb a))
      (𝓝[Icc (-1 : ℝ) 1 \ {mbpExtinctionProb a}] (mbpExtinctionProb a))
      (𝓝 (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a))) := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  have hq1 := mbpExtinctionProb_le_one har
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_mbpInfinitesimalPGF_Icc ha ⟨by linarith, hq1⟩)
  refine hd.congr' (eventually_mem_nhdsWithin.mono fun u _ ↦ ?_)
  change slope (mbpInfinitesimalPGF a) (mbpExtinctionProb a) u =
    mbpInfinitesimalPGF a u / (u - mbpExtinctionProb a)
  rw [slope_def_field, mbpInfinitesimalPGF_mbpExtinctionProb har, sub_zero]

/-- Left limit $f(qs)/(q(1 - s)) \to |\ln \beta|$ as $s \uparrow 1$. -/
theorem tendsto_mbpInfinitesimalPGF_mul_extinctionProb_div {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a) :
    Tendsto (fun s : ℝ ↦
        mbpInfinitesimalPGF a (mbpExtinctionProb a * s) / (mbpExtinctionProb a * (1 - s)))
      (𝓝[<] 1) (𝓝 |Real.log (mbpDecayBase a)|) := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  have hq1 := mbpExtinctionProb_le_one har
  have hlogβ_neg : Real.log (mbpDecayBase a) < 0 :=
    Real.log_neg (mbpDecayBase_pos a) ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)
  have hq_cont : Tendsto (fun s : ℝ ↦ mbpExtinctionProb a * s)
      (𝓝[<] 1) (𝓝 (mbpExtinctionProb a)) := by
    simpa using ((continuous_const_mul (mbpExtinctionProb a)).tendsto (1 : ℝ)).mono_left
      nhdsWithin_le_nhds
  have hq_w : Tendsto (fun s : ℝ ↦ mbpExtinctionProb a * s) (𝓝[<] 1)
      (𝓝[Icc (-1 : ℝ) 1 \ {mbpExtinctionProb a}] (mbpExtinctionProb a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_cont
      (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦
        ⟨⟨by nlinarith [hq0, hs.1], (mul_lt_of_lt_one_right hq0 hs.2).le.trans hq1⟩,
          (mul_lt_of_lt_one_right hq0 hs.2).ne⟩)
  have h := ((tendsto_mbpInfinitesimalPGF_div_sub ha).comp hq_w).neg
  have hval : -mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) = |Real.log (mbpDecayBase a)| := by
    rw [abs_of_neg hlogβ_neg, mbpDecayBase_def, Real.log_exp]
  rw [hval] at h
  refine h.congr' (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show mbpExtinctionProb a * s - mbpExtinctionProb a =
    -(mbpExtinctionProb a * (1 - s)) by ring, div_neg, neg_neg]

/-- Long-time convergence $\widehat{F}(t; s)^{i - 1} \to 1$ as $t \to +\infty$. -/
theorem tendsto_mbpScaledPGF_pow_pred {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ ↦ (mbpScaledPGF a t s) ^ (i - 1)) atTop (𝓝 1) := by
  have har := ha.isMarkovBranchingRates
  have hq0 := mbpExtinctionProb_pos har
  have h1 : Tendsto (fun t : ℝ ↦ mbpScaledPGF a t s) atTop (𝓝 1) := by
    have h := (tendsto_mbpPGF_atTop ha (mul_nonneg hq0.le hs0)
      ((mul_lt_of_lt_one_right hq0 hs1).trans_le (mbpExtinctionProb_le_one har))).div_const
      (mbpExtinctionProb a)
    simp_rw [← mbpScaledPGF_apply, div_self hq0.ne'] at h
    exact h
  simpa using h1.pow (i - 1)

end SharedHelpers

/-! ### 3. Theorem 15: Positive and Null Recurrence Classification -/

section TheoremFifteen

/-- Exponential integral representation of $\mathcal{Q}_{11}(t)$: for all $t \ge 0$,
$\mathcal{Q}_{11}(t) = \exp(\int_0^t h(\widehat{F}(\tau; 0))\,d\tau)$. -/
theorem mqpTransitionProb_one_one_eq_exp_integral {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {t : ℝ} (ht : 0 ≤ t) :
    mqpTransitionProb a 1 1 t =
      Real.exp (∫ τ in (0 : ℝ)..t, mqpReducedInfinitesimalPGF a (mbpScaledPGF a τ 0)) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hd := (hasDerivAt_mbpPGF_right ha ht le_rfl zero_lt_one hq0.ne).unique
    (hasDerivAt_mbpPGF_right_eq_exp ha ht le_rfl zero_lt_one hq0.ne)
  rw [mbpInfinitesimalPGF_zero] at hd
  rw [mqpTransitionProb_of_pos a le_rfl le_rfl t, mbpTransitionProb_one_one_eq ha ht, hd]
  simp only [Nat.cast_one, sub_self, zpow_zero, mul_one, one_mul]
  rw [mbpDecayBase_def, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, one_div,
    ← Real.exp_neg, ← Real.exp_add]
  congr 1
  have hcf : ContinuousOn (fun τ : ℝ ↦
      mbpInfinitesimalPGFDeriv a (mbpPGF a τ 0)) (Icc 0 t) :=
    (continuousOn_mbpInfinitesimalPGFDeriv ha).comp
      ((continuousOn_mbpPGF_Ici har (by norm_num)).mono fun _ hτ ↦ hτ.1)
      fun τ _ ↦ abs_le.mp (abs_mbpPGF_le_one har τ (by norm_num))
  have hconst : mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) * t =
      ∫ _τ in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [hconst, ← sub_eq_neg_add,
    ← intervalIntegral.integral_sub (hcf.intervalIntegrable_of_Icc ht) intervalIntegrable_const]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ _ ↦ ?_)
  rw [mqpReducedInfinitesimalPGF_def, mbpScaledPGF_apply, mul_zero, mul_div_cancel₀ _ hq0.ne']

private lemma integral_mqpReduced_div_mbpScaled_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∫ y in (0 : ℝ)..x, mqpReducedInfinitesimalPGF a y / mbpScaledInfinitesimalPGF a y) =
      Real.log (mbpInfinitesimalPGF a (mbpExtinctionProb a * x) / (a 0 * (1 - x))) +
        ∫ u in (0 : ℝ)..(mbpExtinctionProb a * x),
          (1 / (u - mbpExtinctionProb a) -
            mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u) := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  have hqx_ltq : q * x < q := mul_lt_of_lt_one_right hq0 hx1
  have hint_g_all : IntervalIntegrable
      (fun u : ℝ ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u)
      volume 0 (q * x) := by
    have hcont : ContinuousOn
        (fun u : ℝ ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u)
        (Icc 0 (q * x)) :=
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
          fun u (hu : u ∈ Icc 0 (q * x)) ↦
        sub_ne_zero.mpr (hu.2.trans_lt hqx_ltq).ne).sub
        (continuousOn_const.div ((continuousOn_mbpInfinitesimalPGF har).mono
          fun u (hu : u ∈ Icc 0 (q * x)) ↦
            ⟨by linarith [hu.1], (hu.2.trans_lt hqx_ltq).le.trans hq1⟩)
          fun u (hu : u ∈ Icc 0 (q * x)) ↦
            (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1 (hu.2.trans_lt hqx_ltq)).ne')
    exact hcont.intervalIntegrable_of_Icc (mul_nonneg hq0.le hx0)
  let G : ℝ → ℝ := fun y ↦
    Real.log (mbpInfinitesimalPGF a (q * y) / (a 0 * (1 - y))) +
      ∫ u in (0 : ℝ)..(q * y),
        (1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u)
  have hG0 : G 0 = 0 := by
    simp [G, mbpInfinitesimalPGF_zero, div_self har.a_zero_pos.ne']
  have hcont_G : ContinuousOn G (Icc 0 x) := by
    have h1 := ((continuousOn_mbpInfinitesimalPGF_mul_extinctionProb har hx1.le).div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun y (hy : y ∈ Icc 0 x) ↦
        mul_ne_zero har.a_zero_pos.ne' (sub_pos.mpr (hy.2.trans_lt hx1)).ne').log
      fun y (hy : y ∈ Icc 0 x) ↦ div_ne_zero
        (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har (mul_nonneg hq0.le hy.1)
          (mul_lt_of_lt_one_right hq0 (hy.2.trans_lt hx1))).ne'
        (mul_ne_zero har.a_zero_pos.ne' (sub_pos.mpr (hy.2.trans_lt hx1)).ne')
    have hprim_u : ContinuousOn
        (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w,
          (1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u))
        (Icc 0 (q * x)) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' hint_g_all
        (left_mem_uIcc (a := (0 : ℝ)) (b := q * x))
      rwa [uIcc_of_le (mul_nonneg hq0.le hx0)] at hp
    exact h1.add (hprim_u.comp (continuousOn_const.mul continuousOn_id)
      fun y (hy : y ∈ Icc 0 x) ↦ ⟨mul_nonneg hq0.le hy.1, mul_le_mul_of_nonneg_left hy.2 hq0.le⟩)
  have hderiv_G : ∀ y ∈ Ioo (0 : ℝ) x,
      HasDerivAt G (mqpReducedInfinitesimalPGF a y / mbpScaledInfinitesimalPGF a y) y :=
    fun y hy ↦ by
      have hy1 : y < 1 := hy.2.trans hx1
      have hqy_ltq : q * y < q := mul_lt_of_lt_one_right hq0 hy1
      have hqy_nn : 0 ≤ q * y := mul_nonneg hq0.le hy.1.le
      have hfqy_pos : 0 < mbpInfinitesimalPGF a (q * y) :=
        mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hqy_nn hqy_ltq
      have h1my_pos : 0 < 1 - y := sub_pos.mpr hy1
      have hd_qy : HasDerivAt (fun z : ℝ ↦ q * z) q y := by
        simpa using (hasDerivAt_id' y).const_mul q
      have hd_f : HasDerivAt (fun z : ℝ ↦ mbpInfinitesimalPGF a (q * z))
          (mbpInfinitesimalPGFDeriv a (q * y) * q) y :=
        HasDerivAt.comp (h₂ := mbpInfinitesimalPGF a) y
          (hasDerivAt_mbpInfinitesimalPGF har (abs_lt.mpr ⟨by linarith, hqy_ltq.trans_le hq1⟩))
          hd_qy
      have hd_den : HasDerivAt (fun z : ℝ ↦ a 0 * (1 - z)) (-a 0) y :=
        (((hasDerivAt_id' y).const_sub (1 : ℝ)).const_mul (a 0)).congr_deriv (by ring)
      have hd_quot := (hd_f.div hd_den (mul_ne_zero har.a_zero_pos.ne' h1my_pos.ne')).log
        (div_pos hfqy_pos (mul_pos har.a_zero_pos h1my_pos)).ne'
      let U : Set ℝ := (Ioo (-1 : ℝ) 1 ∩ mbpInfinitesimalPGF a ⁻¹' ({0}ᶜ : Set ℝ)) ∩ {q}ᶜ
      have hU_open : IsOpen U :=
        (((continuousOn_mbpInfinitesimalPGF har).mono Ioo_subset_Icc_self).isOpen_inter_preimage
          isOpen_Ioo (isOpen_compl_singleton (x := (0 : ℝ)))).inter isOpen_compl_singleton
      have hsub_U : Ico (0 : ℝ) q ⊆ U := fun u hu ↦
        ⟨⟨⟨by linarith [hu.1], hu.2.trans_le hq1⟩,
          (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1 hu.2).ne'⟩, hu.2.ne⟩
      have hcont_U : ContinuousOn
          (fun u : ℝ ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u) U :=
        (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun _ (hu : _ ∈ U) ↦
          sub_ne_zero.mpr hu.2).sub
          (continuousOn_const.div ((continuousOn_mbpInfinitesimalPGF har).mono
            fun _ (hu : _ ∈ U) ↦ ⟨hu.1.1.1.le, hu.1.1.2.le⟩) fun _ (hu : _ ∈ U) ↦ hu.1.2)
      have huIcc_qy : uIcc (0 : ℝ) (q * y) ⊆ U := by
        rw [uIcc_of_le hqy_nn]; exact fun u hu ↦ hsub_U ⟨hu.1, hu.2.trans_lt hqy_ltq⟩
      have hqy_U : q * y ∈ U := hsub_U ⟨hqy_nn, hqy_ltq⟩
      have hd_prim_u : HasDerivAt
          (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w,
            (1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u))
          (1 / (q * y - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a (q * y))
          (q * y) :=
        intervalIntegral.integral_hasDerivAt_right (hcont_U.mono huIcc_qy).intervalIntegrable
          (hcont_U.stronglyMeasurableAtFilter hU_open _ hqy_U)
          (hcont_U.continuousAt (hU_open.mem_nhds hqy_U))
      refine (hd_quot.add (HasDerivAt.comp y hd_prim_u hd_qy)).congr_deriv ?_
      simp only [Pi.div_apply]
      rw [mqpReducedInfinitesimalPGF_def, mbpScaledInfinitesimalPGF_apply]
      dsimp only [q] at hfqy_pos ⊢
      rw [show mbpExtinctionProb a * y - mbpExtinctionProb a =
        -(mbpExtinctionProb a * (1 - y)) by ring]
      field_simp [hq0.ne', har.a_zero_pos.ne', h1my_pos.ne', hfqy_pos.ne']
      have h_cancel : mbpExtinctionProb a *
          (-(mbpInfinitesimalPGF a (mbpExtinctionProb a * y) / mbpExtinctionProb a) -
            (1 - y) * mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)) =
          -mbpInfinitesimalPGF a (mbpExtinctionProb a * y) -
            mbpExtinctionProb a * (1 - y) * mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) := by
        rw [mul_sub, mul_neg, mul_div_cancel₀ _ hq0.ne']; ring
      rw [h_cancel]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 hcont_G hderiv_G
    ((continuousOn_mqpReduced_div_mbpScaled ha hx1).intervalIntegrable_of_Icc hx0), hG0, sub_zero]

/-- Under `HasFiniteBranchingMean a`, `IsRestrictiveMQP a`, and `HasMQPLogCondition a`,
$x \mapsto h(x) / \widehat{f}(x)$ is integrable on $(0, 1)$ and
$\exp(\int_0^1 \frac{h(x)}{\widehat{f}(x)}\,dx) = \frac{|\ln \beta|}{a_0} \mathcal{A}(0)$. -/
theorem integrableOn_mqpReduced_div_mbpScaled_of_hasMQPLogCondition {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) (hres : IsRestrictiveMQP a)
    (hlog : HasMQPLogCondition a) :
    IntegrableOn (fun x : ℝ ↦ mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x)
      (Ioo (0 : ℝ) 1) volume ∧
    Real.exp (∫ x in (0 : ℝ)..1,
      mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x) =
      |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0 := by
  have har := ha.isMarkovBranchingRates
  have hnc : ¬ IsCriticalMBP a := (isRestrictiveMQP_iff_not_isCriticalMBP ha).mp hres
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hlogβ_neg : Real.log (mbpDecayBase a) < 0 :=
    Real.log_neg (mbpDecayBase_pos a) ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)
  let g : ℝ → ℝ := fun u ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u
  have hg_int : IntegrableOn g (Ioo 0 q) volume :=
    (integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition ha hnc).mpr hlog
  have hprim_cont : ContinuousOn (fun w : ℝ ↦ ∫ u in (0 : ℝ)..w, g u) (Icc 0 q) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hg_int ⟨le_rfl, hq0.le⟩
  have h_lim_int : Tendsto (fun x : ℝ ↦
      ∫ y in (0 : ℝ)..x, mqpReducedInfinitesimalPGF a y / mbpScaledInfinitesimalPGF a y)
      (𝓝[<] 1) (𝓝 (Real.log (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0))) := by
    have hquot_lim : Tendsto (fun x : ℝ ↦ mbpInfinitesimalPGF a (q * x) / (a 0 * (1 - x)))
        (𝓝[<] 1) (𝓝 (q * |Real.log (mbpDecayBase a)| / a 0)) := by
      have h1 := (tendsto_mbpInfinitesimalPGF_mul_extinctionProb_div ha hnc).const_mul (q / a 0)
      have hval : q / a 0 * |Real.log (mbpDecayBase a)| =
          q * |Real.log (mbpDecayBase a)| / a 0 := by ring
      rw [hval] at h1
      refine h1.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦ ?_)
      have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      change q / a 0 * (mbpInfinitesimalPGF a (q * x) / (q * (1 - x))) =
        mbpInfinitesimalPGF a (q * x) / (a 0 * (1 - x))
      field_simp [hq0.ne', har.a_zero_pos.ne', h1x]
    have hquot_pos : 0 < q * |Real.log (mbpDecayBase a)| / a 0 :=
      div_pos (mul_pos hq0 (abs_pos.mpr hlogβ_neg.ne)) har.a_zero_pos
    have hqx_Icc : Tendsto (fun x : ℝ ↦ q * x) (𝓝[<] 1) (𝓝[Icc 0 q] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((continuous_const_mul q).tendsto 1).mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦
          ⟨mul_nonneg hq0.le hx.1.le, (mul_lt_of_lt_one_right hq0 hx.2).le⟩)
    have hsum_lim := ((Real.continuousAt_log hquot_pos.ne').tendsto.comp hquot_lim).add
      ((hprim_cont q ⟨hq0.le, le_rfl⟩).tendsto.comp hqx_Icc)
    have htarget : Real.log (q * |Real.log (mbpDecayBase a)| / a 0) + (∫ u in (0 : ℝ)..q, g u) =
        Real.log (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0) := by
      calc Real.log (q * |Real.log (mbpDecayBase a)| / a 0) + (∫ u in (0 : ℝ)..q, g u)
          = Real.log (q * |Real.log (mbpDecayBase a)| / a 0) +
              Real.log (Real.exp (∫ u in (0 : ℝ)..q, g u)) := by rw [Real.log_exp]
        _ = Real.log (|Real.log (mbpDecayBase a)| / a 0 *
              (q * Real.exp (∫ u in (0 : ℝ)..q, g u))) := by
            rw [← Real.log_mul hquot_pos.ne' (Real.exp_pos _).ne']; congr 1; ring
        _ = Real.log (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0) := by
            rw [mbpAsymptoticFactor_def, sub_zero]
    rw [htarget] at hsum_lim
    exact hsum_lim.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦
      (integral_mqpReduced_div_mbpScaled_eq ha hx.1.le hx.2).symm)
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp only [b]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact ⟨by linarith [one_div_le_one_div_of_le two_pos hn2],
      by linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
  have hb_lim : Tendsto b atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  let L₀ : ℝ := Real.log (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0)
  have hseq_lim : Tendsto (fun n : ℕ ↦
      -(∫ y in (0 : ℝ)..(b n), mqpReducedInfinitesimalPGF a y / mbpScaledInfinitesimalPGF a y))
      atTop (𝓝 (-L₀)) :=
    (h_lim_int.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
      (Eventually.of_forall fun n ↦ (hb_mem n).2))).neg
  have hfi : ∀ n : ℕ, IntegrableOn
      (fun x : ℝ ↦ mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x)
      (Ioc 0 (b n)) volume := fun n ↦
    (continuousOn_mqpReduced_div_mbpScaled ha (hb_mem n).2).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have h_nonpos : ∀ x ∈ Ioo (0 : ℝ) 1,
      mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x ≤ 0 := fun x hx ↦ by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (mbpScaledInfinitesimalPGF_pos har ⟨hx.1.le, hx.2⟩).le
    rw [mqpReducedInfinitesimalPGF_def, sub_nonpos]
    exact (strictMonoOn_mbpInfinitesimalPGFDeriv_Icc ha).monotoneOn
      ⟨mul_nonneg hq0.le hx.1.le, (mul_le_of_le_one_right hq0.le hx.2.le).trans
        (mbpExtinctionProb_le_one har)⟩
      ⟨hq0.le, mbpExtinctionProb_le_one har⟩ (mul_le_of_le_one_right hq0.le hx.2.le)
  have hint_Ioo : IntegrableOn
      (fun x : ℝ ↦ mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x)
      (Ioo 0 1) volume := by
    refine (integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := -L₀ + 1) hfi hb_lim ?_)
      |>.mono_set Ioo_subset_Ioc_self
    filter_upwards [hseq_lim.eventually (ge_mem_nhds (lt_add_one (-L₀)))] with n hn
    have hnorm_eq : (∫ x in Ioc (0 : ℝ) (b n),
        ‖mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x‖) =
        -(∫ x in (0 : ℝ)..(b n),
          mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x) := by
      rw [intervalIntegral.integral_of_le (hb_mem n).1.le, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (h_nonpos x ⟨hx.1, hx.2.trans_lt (hb_mem n).2⟩)]
    rwa [hnorm_eq]
  refine ⟨hint_Ioo, ?_⟩
  have hprim_full :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hint_Ioo ⟨le_rfl, zero_le_one⟩
  have h1_within : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
  rw [tendsto_nhds_unique ((hprim_full 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h1_within) h_lim_int,
    Real.exp_log (mul_pos (div_pos (abs_pos.mpr hlogβ_neg.ne) har.a_zero_pos)
      (mbpAsymptoticFactor_zero_pos ha hnc hlog).2)]

/-- Theorem 15(i): if the MQP is restrictive ($\beta < 1$) and satisfies condition (4.16)
($\sum_{j=1}^\infty \lambda_j \ln j < \infty$), then $\int_0^1 \frac{h(x)}{\widehat{f}(x)}\,dx$
converges with positive exponential, every $u_j > 0$, and $\mathcal{Q}_{ij}(t) \to u_j > 0$ as
$t \to +\infty$ for all $i, j \ge 1$ (positive recurrence). -/
theorem theorem15_positive {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hres : IsRestrictiveMQP a) (hlog : HasMQPLogCondition a) :
    IntegrableOn (fun x : ℝ ↦ mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x)
      (Ioo (0 : ℝ) 1) volume ∧
    0 < Real.exp (∫ x in (0 : ℝ)..1,
      mqpReducedInfinitesimalPGF a x / mbpScaledInfinitesimalPGF a x) ∧
    (∀ j ≥ 1, 0 < mqpStationaryDist a j) ∧
    (∀ i ≥ 1, ∀ j ≥ 1,
      Tendsto (fun t : ℝ ↦ mqpTransitionProb a i j t) atTop (𝓝 (mqpStationaryDist a j))) ∧
    (∀ i ≥ 1, ∃ c > 0, Tendsto (fun t : ℝ ↦ mqpTransitionProb a i i t) atTop (𝓝 c)) := by
  have har := ha.isMarkovBranchingRates
  have hnc : ¬ IsCriticalMBP a := (isRestrictiveMQP_iff_not_isCriticalMBP ha).mp hres
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hlogβ_neg : Real.log (mbpDecayBase a) < 0 :=
    Real.log_neg (mbpDecayBase_pos a) ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)
  have hA0_pos : 0 < mbpAsymptoticFactor a 0 := (mbpAsymptoticFactor_zero_pos ha hnc hlog).2
  obtain ⟨hint_Ioo, _⟩ :=
    integrableOn_mqpReduced_div_mbpScaled_of_hasMQPLogCondition ha hres hlog
  have hu_pos : ∀ j ≥ 1, 0 < mqpStationaryDist a j := fun j hj ↦ by
    have hj0 : j ≠ 0 := by omega
    rw [mqpStationaryDist_def]; simp only [hj0, ↓reduceIte]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (pow_pos hq0 _))
      (mbpRatioLimit_pos ha hj)) (div_pos (abs_pos.mpr hlogβ_neg.ne) har.a_zero_pos)) hA0_pos
  have hlim_ij : ∀ i ≥ 1, ∀ j ≥ 1,
      Tendsto (fun t : ℝ ↦ mqpTransitionProb a i j t) atTop (𝓝 (mqpStationaryDist a j)) :=
    fun i hi j hj ↦ by
      have hP11 := (theorem1 ha hnc).1.symm.tendsto_nhds
        (tendsto_const_nhds.mul (tendsto_mbpAsymptoticFactorTime ha hnc hlog le_rfl zero_lt_one))
      let c : ℝ := (j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) / (i : ℝ)
      have hprod := ((tendsto_mbpTransitionProb_div_one_one ha hi hj).const_mul c).mul hP11
      have htarget : c * ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a j) *
          (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0) =
          mqpStationaryDist a j := by
        have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
        have hj0 : j ≠ 0 := by omega
        have hq_pow : mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) *
            mbpExtinctionProb a ^ (i - 1) = mbpExtinctionProb a ^ (j - 1) := by
          rw [← zpow_natCast, ← zpow_add₀ hq0.ne', ← zpow_natCast]; congr 1; omega
        rw [mqpStationaryDist_def]; simp only [hj0, ↓reduceIte]
        dsimp only [c]
        calc (j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) / (i : ℝ) *
              ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a j) *
              (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0)
            = (j : ℝ) * (mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) *
                mbpExtinctionProb a ^ (i - 1)) * mbpRatioLimit a j *
                (|Real.log (mbpDecayBase a)| / a 0) * mbpAsymptoticFactor a 0 := by
              field_simp [hi0]
          _ = (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * mbpRatioLimit a j *
                (|Real.log (mbpDecayBase a)| / a 0) * mbpAsymptoticFactor a 0 := by rw [hq_pow]
      rw [htarget] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hp11_ne : mbpTransitionProb a 1 1 t ≠ 0 := (mbpTransitionProb_pos ha le_rfl 1 ht).ne'
      have hβt_ne : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
      have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
      rw [mqpTransitionProb_of_pos a hi hj t, Real.rpow_neg (mbpDecayBase_pos a).le t]
      dsimp only [c]
      field_simp [hi0, hp11_ne, hβt_ne]
  exact ⟨hint_Ioo, Real.exp_pos _, hu_pos, hlim_ij,
    fun i hi ↦ ⟨mqpStationaryDist a i, hu_pos i hi, hlim_ij i hi i hi⟩⟩

/-- Theorem 15(ii): if the MQP is explosive ($\beta = 1$), then $\mathcal{Q}_{ij}(t) \to 0$ as
$t \to +\infty$ for all $i, j \ge 1$ (null recurrence). -/
theorem theorem15_null {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hexp : IsExplosiveMQP a) :
    ∀ i ≥ 1, ∀ j ≥ 1, Tendsto (fun t : ℝ ↦ mqpTransitionProb a i j t) atTop (𝓝 0) := by
  have har := ha.isMarkovBranchingRates
  have hβ1 : mbpDecayBase a = 1 := (isExplosiveMQP_iff a).mp hexp
  have hcrit : IsCriticalMBP a := (isExplosiveMQP_iff_isCriticalMBP ha).mp hexp
  have hq1 : mbpExtinctionProb a = 1 :=
    (mbpExtinctionProb_eq_one_iff ha).mpr hcrit.branchingMean_eq_zero.le
  have hP11_lim : Tendsto (fun t : ℝ ↦ mbpTransitionProb a 1 1 t) atTop (𝓝 0) := by
    have hF_w : Tendsto (fun t : ℝ ↦ mbpPGF a t 0) atTop (𝓝[Icc (-1 : ℝ) 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hq1 ▸ tendsto_mbpPGF_atTop ha le_rfl zero_lt_one)
        (Eventually.of_forall fun t ↦ ⟨by linarith [mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩],
          mbpPGF_le_one har t ⟨le_rfl, zero_le_one⟩⟩)
    have hf_lim : Tendsto (fun t : ℝ ↦ mbpInfinitesimalPGF a (mbpPGF a t 0) / a 0)
        atTop (𝓝 0) := by
      have h := (((continuousOn_mbpInfinitesimalPGF har 1 (by norm_num)).tendsto).comp
        hF_w).div_const (a 0)
      rwa [mbpInfinitesimalPGF_one har, zero_div] at h
    refine hf_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (mbpTransitionProb_one_one_eq ha ht).symm
  intro i hi j hj
  have hprod := ((tendsto_mbpTransitionProb_div_one_one ha hi hj).const_mul ((j : ℝ) / (i : ℝ))).mul
    hP11_lim
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hp11_ne : mbpTransitionProb a 1 1 t ≠ 0 := (mbpTransitionProb_pos ha le_rfl 1 ht).ne'
  rw [mqpTransitionProb_of_pos a hi hj t, hq1, hβ1, one_zpow, Real.one_rpow, mul_one, mul_one]
  field_simp [hi0, hp11_ne]

end TheoremFifteen

end Papers.arxiv_2201_01941
