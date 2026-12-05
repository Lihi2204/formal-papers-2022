module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Lacmou Zeutouo, Vianney Kengne
   Tchendji, Jean Frederic Myoupo, "Four-splitting based coarse-grained multicomputer parallel
   algorithm for the optimal binary search tree problem", arXiv:2207.06083,
   https://arxiv.org/abs/2207.06083, DOI: https://doi.org/10.1080/17445760.2022.2102168.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06083.Complexity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Theorem 4.1's worst-case `O(n² / √p)` execution-time claim

Constructs an explicit family of strictly positive OBST probability distributions `(advP n, advQ n)`
(`n ≥ 2`) proving that Algorithm 3 of Zeutouo, Kengne Tchendji, and Myoupo (`arXiv:2207.06083`,
Section 4.4, `main.tex:420–433`) performs at least `n (n + 1) / 2 - 1 = Ω(n²)` parallel Knuth
comparisons independently of the processor count `p` and fragmentation count `k`.

* For every `n ≥ 2`, `optRoot (advP n, advQ n) 0 j = 1` (`1 ≤ j ≤ n`) and
  `optRoot (advP n, advQ n) 1 j = j` (`2 ≤ j ≤ n`), so every cell `(0, j)` (`2 ≤ j ≤ n`) scans
  a Knuth window of exact length `j`.
* By `row_zero_block_unique_on_diag`, at most one block per diagonal intersects row `0`, and each
  block is evaluated sequentially by a single processor. Hence the parallel execution time is at
  least `∑_{j=2}^n j = n (n + 1) / 2 - 1 = Ω(n²)`, matching the `2 n²` upper bound
  `parallelKnuthTime_le_two_mul_sq` and refuting Theorem 4.1's claimed `O(n² / √p)` worst-case
  execution time (`theorem41_worstCase_executionTime_refuted`).
* Furthermore, the single corner block owning `(0, n)` takes `Ω(n² / (2^k √p))` Knuth comparisons,
  refuting the intermediate per-subblock `O(n² / (4^(l+1) p))` bound at `main.tex:433`
  (`line433_subblock_bound_refuted`).
* Includes `joint_nonvacuity_witness` inhabiting all hypotheses of Algorithm 3 correctness,
  communication bounds, the uniform `O(n² / √p)` positive regime, and the adversarial `Ω(n²)`
  regime on the intended-domain parameters `n = 31, p = 6, k = 2`.

## Main definitions

* `Papers.«arxiv-2207.06083».advP`, `Papers.«arxiv-2207.06083».advQ`: strictly positive OBST
  probability family with super-quadratic geometric key weights.

## Main results

* `Papers.«arxiv-2207.06083».adv_isStrictOBSTProbDist`: `(advP n, advQ n)` is a valid strictly
  positive OBST probability distribution for every `n`.
* `Papers.«arxiv-2207.06083».knuthCellWork_adv_row_zero`: every row-0 cell `(0, j)` (`2 ≤ j ≤ n`)
  has exact Knuth window length `j`.
* `Papers.«arxiv-2207.06083».parallelKnuthTime_adv_ge`: `n (n + 1) / 2 - 1 ≤ parallelKnuthTime`
  for all `n ≥ 2, p ≥ 1, k ≥ 0`.
* `Papers.arxiv_2207_06083.theorem41_worstCase_executionTime_refuted`: disproof of
  Theorem 4.1's claimed `O(n² / √p)` worst-case execution time.
* `Papers.«arxiv-2207.06083».line433_subblock_bound_refuted`: disproof of the per-subblock
  `O(n² / (4^(l+1) p))` step (`main.tex:433`).
* `Papers.«arxiv-2207.06083».joint_nonvacuity_witness`: intended-domain non-vacuity witness at
  `n = 31, p = 6, k = 2`.
-/

public section

namespace Papers.arxiv_2207_06083

open Finset
open Cslib.Algorithms.Lean.OptimalBST

/-- Super-quadratic base `B(n) = 4(n + 1)²` for the adversarial OBST probability distribution. -/
noncomputable def advBase (n : ℕ) : ℝ :=
  ((4 * (n + 1) ^ 2 : ℕ) : ℝ)

/-- Unnormalized adversarial access weights: `p₁ = B(n)^{n + 2}` and `p_k = B(n)^k`
(`2 ≤ k ≤ n`). -/
noncomputable def advRawP (n k : ℕ) : ℝ :=
  if k = 1 then (advBase n) ^ (n + 2)
  else if 2 ≤ k ∧ k ≤ n then (advBase n) ^ k
  else 0

/-- Unnormalized adversarial dummy-key weights: `q_g = 1` for `0 ≤ g ≤ n`. -/
noncomputable def advRawQ (n g : ℕ) : ℝ :=
  if g ≤ n then 1 else 0

/-- Normalization constant `Z(n) = ∑_{k=1}^n advRawP n k + ∑_{g=0}^n advRawQ n g`. -/
noncomputable def advTotal (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, advRawP n k + ∑ g ∈ Icc 0 n, advRawQ n g

/-- Normalized strictly positive adversarial access probabilities (`∑ p + ∑ q = 1`). -/
noncomputable def advP (n k : ℕ) : ℝ :=
  advRawP n k / advTotal n

/-- Normalized strictly positive adversarial failure probabilities (`∑ p + ∑ q = 1`). -/
noncomputable def advQ (n g : ℕ) : ℝ :=
  advRawQ n g / advTotal n

private theorem advBase_ge_four (n : ℕ) : (4 : ℝ) ≤ advBase n := by
  unfold advBase
  have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  have : 4 ≤ 4 * (n + 1) ^ 2 := by omega
  exact_mod_cast this

private theorem advBase_pos (n : ℕ) : 0 < advBase n := by
  linarith [advBase_ge_four n]

private theorem advRawP_nonneg (n k : ℕ) : 0 ≤ advRawP n k := by
  unfold advRawP
  split_ifs
  · exact pow_nonneg (advBase_pos n).le _
  · exact pow_nonneg (advBase_pos n).le _
  · exact le_rfl

private theorem advRawQ_nonneg (n g : ℕ) : 0 ≤ advRawQ n g := by
  unfold advRawQ
  split_ifs <;> norm_num

theorem advTotal_pos (n : ℕ) : 0 < advTotal n := by
  unfold advTotal
  have hp : 0 ≤ ∑ k ∈ Icc 1 n, advRawP n k := sum_nonneg fun k _ ↦ advRawP_nonneg n k
  have hq : 1 ≤ ∑ g ∈ Icc 0 n, advRawQ n g := by
    have hmem : (0 : ℕ) ∈ Icc 0 n := mem_Icc.2 ⟨le_rfl, Nat.zero_le n⟩
    have h0 : advRawQ n 0 = 1 := by simp [advRawQ]
    calc (1 : ℝ) = advRawQ n 0 := h0.symm
      _ ≤ ∑ g ∈ Icc 0 n, advRawQ n g :=
        single_le_sum (fun g _ ↦ advRawQ_nonneg n g) hmem
  linarith

/-- `(advP n, advQ n)` is a strictly positive OBST probability distribution for every `n`. -/
theorem adv_isStrictOBSTProbDist (n : ℕ) : IsStrictOBSTProbDist n (advP n) (advQ n) := by
  have hZ : 0 < advTotal n := advTotal_pos n
  rw [isStrictOBSTProbDist_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases mem_Icc.1 hi with ⟨h1, h2⟩
    unfold advP advRawP
    apply div_pos _ hZ
    split_ifs
    · exact pow_pos (advBase_pos n) _
    · exact pow_pos (advBase_pos n) _
    · omega
  · intro i hi
    rcases mem_Icc.1 hi with ⟨_, h2⟩
    unfold advQ advRawQ
    simp only [h2, ↓reduceIte]
    exact div_pos one_pos hZ
  · unfold advP advQ
    simp only [← sum_div, ← add_div]
    exact div_self hZ.ne'

private theorem optCostAux_smul_real {c : ℝ} (hc : 0 < c) (w : ℕ → ℕ → ℝ) :
    ∀ f i j, optCostAux (fun a b ↦ w a b / c) f i j = optCostAux w f i j / c
  | 0, _, _ => by simp [optCostAux]
  | f + 1, i, j => by
    simp only [optCostAux]
    split_ifs with h
    · have hinf : (Ioc i j).inf' (nonempty_Ioc.2 h)
          (fun k ↦ optCostAux (fun a b ↦ w a b / c) f i (k - 1) +
            optCostAux (fun a b ↦ w a b / c) f k j) =
          ((Ioc i j).inf' (nonempty_Ioc.2 h)
            (fun k ↦ optCostAux w f i (k - 1) + optCostAux w f k j)) / c := by
        apply le_antisymm
        · obtain ⟨k, hk, hkeq⟩ := exists_mem_eq_inf' (nonempty_Ioc.2 h)
            (fun k ↦ optCostAux w f i (k - 1) + optCostAux w f k j)
          rw [hkeq, add_div, ← optCostAux_smul_real hc w f i (k - 1),
            ← optCostAux_smul_real hc w f k j]
          exact inf'_le _ hk
        · refine le_inf' _ _ fun k hk ↦ ?_
          rw [optCostAux_smul_real hc w f i (k - 1), optCostAux_smul_real hc w f k j, ← add_div]
          exact div_le_div_of_nonneg_right (inf'_le _ hk) hc.le
      rw [hinf, ← add_div]
    · simp

private theorem optRoot_div_const {c : ℝ} (hc : 0 < c) (w : ℕ → ℕ → ℝ) (i j : ℕ) :
    optRoot (fun a b ↦ w a b / c) i j = optRoot w i j := by
  have hsc : ∀ k, splitCost (fun a b ↦ w a b / c) i j k = splitCost w i j k / c := fun k ↦ by
    unfold splitCost optCost
    rw [optCostAux_smul_real hc w, optCostAux_smul_real hc w, add_div]
  unfold optRoot
  congr 1
  ext k
  simp only [mem_filter, hsc, div_le_div_iff_of_pos_right hc]

private theorem optCost_nonneg_of_nonneg {w : ℕ → ℕ → ℝ} (hw : ∀ a b, 0 ≤ w a b) :
    ∀ f i j, 0 ≤ optCostAux w f i j
  | 0, _, _ => le_rfl
  | f + 1, i, j => by
    simp only [optCostAux]
    split_ifs with h
    · have hinf : 0 ≤ (Ioc i j).inf' (nonempty_Ioc.2 h)
          (fun k ↦ optCostAux w f i (k - 1) + optCostAux w f k j) :=
        le_inf' _ _ fun k _ ↦ add_nonneg (optCost_nonneg_of_nonneg hw f i (k - 1))
          (optCost_nonneg_of_nonneg hw f k j)
      exact add_nonneg (hw i j) hinf
    · exact le_rfl

private theorem weight_le_optCost {w : ℕ → ℕ → ℝ} (hw : ∀ a b, 0 ≤ w a b) {i j : ℕ}
    (hij : i < j) : w i j ≤ optCost w i j := by
  rw [optCost_eq_optRoot w hij]
  have h1 : 0 ≤ splitCost w i j (optRoot w i j) :=
    add_nonneg (optCost_nonneg_of_nonneg hw _ _ _) (optCost_nonneg_of_nonneg hw _ _ _)
  linarith

/-- For `(advRawP n, advRawQ n)`, key `1` is the unique optimal root of `(0, j]` for all
`1 ≤ j ≤ n`. -/
theorem optRoot_advRaw_zero (n : ℕ) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) :
    optRoot (obstWeight (advRawP n) (advRawQ n)) 0 j = 1 := by
  set w := obstWeight (advRawP n) (advRawQ n)
  have hw_nn : ∀ a b, 0 ≤ w a b := fun a b ↦
    add_nonneg (sum_nonneg fun k _ ↦ advRawP_nonneg n k)
      (sum_nonneg fun g _ ↦ advRawQ_nonneg n g)
  have hmono : MonotoneOnIntervals w :=
    monotoneOnIntervals_knuthWeight (advRawP_nonneg n) (advRawQ_nonneg n)
  have hstrict : ∀ k ∈ Ioc 0 j, k ≠ 1 → splitCost w 0 j 1 < splitCost w 0 j k := by
    intro k hk hne
    rw [mem_Ioc] at hk
    have hk2 : 2 ≤ k := by omega
    have hupper : splitCost w 0 j 1 < (advBase n) ^ (n + 2) := by
      rw [splitCost, Nat.sub_self, optCost_of_le w le_rfl, zero_add]
      have hle1 : optCost w 1 j ≤ (j - 1) • w 1 j :=
        optCost_le_nsmul fun a b h1' _ h3' ↦ hmono h1' (by omega) h3'
      have hB1 : (1 : ℝ) ≤ advBase n := by linarith [advBase_ge_four n]
      have hw1j : w 1 j ≤ 2 * (n : ℝ) * (advBase n) ^ n := by
        dsimp only [w]; rw [obstWeight_eq_sum]
        have hp_le : ∑ r ∈ Ioc 1 j, advRawP n r ≤ (n : ℝ) * (advBase n) ^ n := by
          calc ∑ r ∈ Ioc 1 j, advRawP n r
              ≤ ∑ _r ∈ Ioc 1 j, (advBase n) ^ n := by
                refine sum_le_sum fun r hr ↦ ?_
                rw [mem_Ioc] at hr
                unfold advRawP
                have hr1 : r ≠ 1 := by omega
                have hr2 : 2 ≤ r ∧ r ≤ n := ⟨by omega, by omega⟩
                simp only [hr1, ↓reduceIte, hr2, and_self]
                exact pow_le_pow_right₀ hB1 (by omega)
            _ = ((Ioc 1 j).card : ℝ) * (advBase n) ^ n := by simp
            _ ≤ (n : ℝ) * (advBase n) ^ n := by
                gcongr
                have : (Ioc 1 j).card ≤ n := by simp; omega
                exact_mod_cast this
        have hq_le : ∑ g ∈ Icc 1 j, advRawQ n g ≤ (n : ℝ) * (advBase n) ^ n := by
          have hpow1 : (1 : ℝ) ≤ (advBase n) ^ n := one_le_pow₀ hB1
          calc ∑ g ∈ Icc 1 j, advRawQ n g
              ≤ ∑ _g ∈ Icc 1 j, (1 : ℝ) :=
                sum_le_sum fun g _ ↦ by unfold advRawQ; split_ifs <;> norm_num
            _ = ((Icc 1 j).card : ℝ) := by simp
            _ ≤ (n : ℝ) := by
                have : (Icc 1 j).card ≤ n := by simp; omega
                exact_mod_cast this
            _ ≤ (n : ℝ) * (advBase n) ^ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hsmul : ((j - 1) • w 1 j : ℝ) ≤ (n : ℝ) * w 1 j := by
        rw [nsmul_eq_mul]
        have : ((j - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j - 1 ≤ n by omega)
        exact mul_le_mul_of_nonneg_right this (hw_nn 1 j)
      have hB_gt : 2 * (n : ℝ) ^ 2 < advBase n := by
        unfold advBase
        have : 2 * n ^ 2 < 4 * (n + 1) ^ 2 := by nlinarith
        exact_mod_cast this
      have hB_sq : advBase n ≤ (advBase n) ^ 2 := by nlinarith [advBase_ge_four n]
      have hpow_pos : (0 : ℝ) < (advBase n) ^ n := pow_pos (advBase_pos n) n
      calc optCost w 1 j ≤ (j - 1) • w 1 j := hle1
        _ ≤ (n : ℝ) * w 1 j := hsmul
        _ ≤ (n : ℝ) * (2 * (n : ℝ) * (advBase n) ^ n) :=
            mul_le_mul_of_nonneg_left hw1j (Nat.cast_nonneg n)
        _ = (2 * (n : ℝ) ^ 2) * (advBase n) ^ n := by ring
        _ < (advBase n) ^ 2 * (advBase n) ^ n :=
            mul_lt_mul_of_pos_right (lt_of_lt_of_le hB_gt hB_sq) hpow_pos
        _ = (advBase n) ^ (n + 2) := by ring
    have hlower : (advBase n) ^ (n + 2) ≤ splitCost w 0 j k := by
      have hmem1 : (1 : ℕ) ∈ Ioc 0 (k - 1) := mem_Ioc.2 ⟨by omega, by omega⟩
      have hw0 : (advBase n) ^ (n + 2) ≤ w 0 (k - 1) := by
        have hp1 : advRawP n 1 = (advBase n) ^ (n + 2) := by simp [advRawP]
        have hsum1 : advRawP n 1 ≤ ∑ r ∈ Ioc 0 (k - 1), advRawP n r :=
          single_le_sum (fun r _ ↦ advRawP_nonneg n r) hmem1
        have hqnn : 0 ≤ ∑ g ∈ Icc 0 (k - 1), advRawQ n g :=
          sum_nonneg fun g _ ↦ advRawQ_nonneg n g
        dsimp only [w]; rw [obstWeight_eq_sum]
        linarith
      have hc1 : w 0 (k - 1) ≤ optCost w 0 (k - 1) := weight_le_optCost hw_nn (by omega)
      have hc2 : 0 ≤ optCost w k j := optCost_nonneg_of_nonneg hw_nn _ _ _
      unfold splitCost
      linarith
    linarith
  have hmem := optRoot_mem w (show 0 < j by omega)
  by_contra hne
  have hlt := hstrict (optRoot w 0 j) hmem hne
  have hle := splitCost_optRoot_le w (mem_Ioc.2 ⟨Nat.zero_lt_one, h1⟩)
  linarith

/-- For `(advRawP n, advRawQ n)`, key `j` is the unique optimal root of `(1, j]` for all
`2 ≤ j ≤ n`. -/
theorem optRoot_advRaw_one (n : ℕ) {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ n) :
    optRoot (obstWeight (advRawP n) (advRawQ n)) 1 j = j := by
  set w := obstWeight (advRawP n) (advRawQ n)
  have hw_nn : ∀ a b, 0 ≤ w a b := fun a b ↦
    add_nonneg (sum_nonneg fun k _ ↦ advRawP_nonneg n k)
      (sum_nonneg fun g _ ↦ advRawQ_nonneg n g)
  have hmono : MonotoneOnIntervals w :=
    monotoneOnIntervals_knuthWeight (advRawP_nonneg n) (advRawQ_nonneg n)
  have hstrict : ∀ k ∈ Ioc 1 j, k ≠ j → splitCost w 1 j j < splitCost w 1 j k := by
    intro k hk hne
    rw [mem_Ioc] at hk
    have hkj : k < j := by omega
    have hupper : splitCost w 1 j j < (advBase n) ^ j := by
      rw [splitCost, optCost_of_le w le_rfl, add_zero]
      have hle1 : optCost w 1 (j - 1) ≤ (j - 1 - 1) • w 1 (j - 1) :=
        optCost_le_nsmul fun a b h1' _ h3' ↦ hmono h1' (by omega) h3'
      have hB1 : (1 : ℝ) ≤ advBase n := by linarith [advBase_ge_four n]
      have hw1 : w 1 (j - 1) ≤ 2 * (n : ℝ) * (advBase n) ^ (j - 1) := by
        dsimp only [w]; rw [obstWeight_eq_sum]
        have hp_le : ∑ r ∈ Ioc 1 (j - 1), advRawP n r ≤ (n : ℝ) * (advBase n) ^ (j - 1) := by
          calc ∑ r ∈ Ioc 1 (j - 1), advRawP n r
              ≤ ∑ _r ∈ Ioc 1 (j - 1), (advBase n) ^ (j - 1) := by
                refine sum_le_sum fun r hr ↦ ?_
                rw [mem_Ioc] at hr
                unfold advRawP
                have hr1 : r ≠ 1 := by omega
                have hr2 : 2 ≤ r ∧ r ≤ n := ⟨by omega, by omega⟩
                simp only [hr1, ↓reduceIte, hr2, and_self]
                exact pow_le_pow_right₀ hB1 hr.2
            _ = ((Ioc 1 (j - 1)).card : ℝ) * (advBase n) ^ (j - 1) := by simp
            _ ≤ (n : ℝ) * (advBase n) ^ (j - 1) := by
                gcongr
                have : (Ioc 1 (j - 1)).card ≤ n := by simp; omega
                exact_mod_cast this
        have hq_le : ∑ g ∈ Icc 1 (j - 1), advRawQ n g ≤ (n : ℝ) * (advBase n) ^ (j - 1) := by
          have hpow1 : (1 : ℝ) ≤ (advBase n) ^ (j - 1) := one_le_pow₀ hB1
          calc ∑ g ∈ Icc 1 (j - 1), advRawQ n g
              ≤ ∑ _g ∈ Icc 1 (j - 1), (1 : ℝ) :=
                sum_le_sum fun g _ ↦ by unfold advRawQ; split_ifs <;> norm_num
            _ = ((Icc 1 (j - 1)).card : ℝ) := by simp
            _ ≤ (n : ℝ) := by
                have : (Icc 1 (j - 1)).card ≤ n := by simp; omega
                exact_mod_cast this
            _ ≤ (n : ℝ) * (advBase n) ^ (j - 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hsmul : ((j - 1 - 1) • w 1 (j - 1) : ℝ) ≤ (n : ℝ) * w 1 (j - 1) := by
        rw [nsmul_eq_mul]
        have : ((j - 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show j - 1 - 1 ≤ n by omega)
        exact mul_le_mul_of_nonneg_right this (hw_nn 1 (j - 1))
      have hB_gt : 2 * (n : ℝ) ^ 2 < advBase n := by
        unfold advBase
        have : 2 * n ^ 2 < 4 * (n + 1) ^ 2 := by nlinarith
        exact_mod_cast this
      have hpow_pos : (0 : ℝ) < (advBase n) ^ (j - 1) := pow_pos (advBase_pos n) (j - 1)
      have hpow_eq : advBase n * (advBase n) ^ (j - 1) = (advBase n) ^ j := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc optCost w 1 (j - 1) ≤ (j - 1 - 1) • w 1 (j - 1) := hle1
        _ ≤ (n : ℝ) * w 1 (j - 1) := hsmul
        _ ≤ (n : ℝ) * (2 * (n : ℝ) * (advBase n) ^ (j - 1)) :=
            mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg n)
        _ = (2 * (n : ℝ) ^ 2) * (advBase n) ^ (j - 1) := by ring
        _ < advBase n * (advBase n) ^ (j - 1) := mul_lt_mul_of_pos_right hB_gt hpow_pos
        _ = (advBase n) ^ j := hpow_eq
    have hlower : (advBase n) ^ j ≤ splitCost w 1 j k := by
      have hmemj : j ∈ Ioc k j := mem_Ioc.2 ⟨hkj, le_rfl⟩
      have hwk : (advBase n) ^ j ≤ w k j := by
        have hpj : advRawP n j = (advBase n) ^ j := by
          unfold advRawP
          have hj1 : j ≠ 1 := by omega
          have hj2 : 2 ≤ j ∧ j ≤ n := ⟨h2, hj⟩
          simp [hj1, hj2]
        have hsumj : advRawP n j ≤ ∑ r ∈ Ioc k j, advRawP n r :=
          single_le_sum (fun r _ ↦ advRawP_nonneg n r) hmemj
        have hqnn : 0 ≤ ∑ g ∈ Icc k j, advRawQ n g :=
          sum_nonneg fun g _ ↦ advRawQ_nonneg n g
        dsimp only [w]; rw [obstWeight_eq_sum]
        linarith
      have hc1 : w k j ≤ optCost w k j := weight_le_optCost hw_nn hkj
      have hc2 : 0 ≤ optCost w 1 (k - 1) := optCost_nonneg_of_nonneg hw_nn _ _ _
      unfold splitCost
      linarith
    linarith
  have hmem := optRoot_mem w (show 1 < j by omega)
  by_contra hne
  have hlt := hstrict (optRoot w 1 j) hmem hne
  have hle := splitCost_optRoot_le w (i := 1) (j := j) (mem_Ioc.2 ⟨by omega, le_rfl⟩)
  linarith

/-- For the normalized adversarial distribution `(advP n, advQ n)`, every cell `(0, j)`
(`2 ≤ j ≤ n`) in row `0` scans a Knuth window of exact length `j`. -/
theorem knuthCellWork_adv_row_zero (n : ℕ) {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ n) :
    knuthCellWork (obstWeight (advP n) (advQ n)) 0 j = j := by
  have hw_eq : obstWeight (advP n) (advQ n) =
      fun a b ↦ obstWeight (advRawP n) (advRawQ n) a b / advTotal n := by
    funext a b
    rw [obstWeight_eq_sum, obstWeight_eq_sum]
    unfold advP advQ
    simp only [← sum_div, ← add_div]
  rw [knuthCellWork_of_succ_lt _ (show 0 + 1 < j by omega), hw_eq,
    optRoot_div_const (advTotal_pos n), optRoot_div_const (advTotal_pos n),
    optRoot_advRaw_one n h2 hj, optRoot_advRaw_zero n (by omega) (by omega)]
  omega

private theorem sum_Icc_two_eq (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Icc 2 n, j = n * (n + 1) / 2 - 1 := by
  have h1 : (∑ j ∈ range (n + 1), j) = n * (n + 1) / 2 := by
    rw [Finset.sum_range_id]
    simp [Nat.mul_comm]
  have h2 : ∑ j ∈ range (n + 1), j = 1 + ∑ j ∈ Icc 2 n, j := by
    have hsplit : range (n + 1) = {0, 1} ∪ Icc 2 n := by
      ext x; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Icc]; omega
    rw [hsplit, sum_union (by simp [Finset.disjoint_left]), sum_pair (by omega), zero_add]
  omega

/-- **Row-0 sequential lower bound**: for EVERY `n ≥ 2`, `p ≥ 1`, `k ≥ 0`, Algorithm 3 performs at
least `n (n + 1) / 2 - 1` sequential Knuth comparisons on the strictly positive OBST probability
distribution `(advP n, advQ n)` (independent of `p` and `k`). -/
theorem parallelKnuthTime_adv_ge {n p k : ℕ} (hn : 2 ≤ n) (hp : 0 < p) :
    n * (n + 1) / 2 - 1 ≤
      parallelKnuthTime (obstWeight (advP n) (advQ n)) n p k hp := by
  set w := obstWeight (advP n) (advQ n)
  rw [← sum_Icc_two_eq n hn]
  have hmap : ∀ j ∈ Icc 2 n, (ownerBlock n p k 0 j).diag p k ∈ range (totalDiagonals p k) := by
    intro j hj
    rw [mem_Icc] at hj
    rw [mem_range]
    exact PartBlock.diag_lt_totalDiagonals hp (ownerBlock_isValid n hp (Nat.zero_le j) hj.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine sum_le_parallelKnuthTime w n p k hp _ fun d hd ↦ ?_
  rw [mem_range] at hd
  set S_d := (Icc 2 n).filter fun j ↦ (ownerBlock n p k 0 j).diag p k = d
  by_cases hne : S_d.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hj₀_mem := mem_filter.1 hj₀
    have hj₀_Icc := mem_Icc.1 hj₀_mem.1
    set b := ownerBlock n p k 0 j₀
    have hbv : b.IsValid p k := ownerBlock_isValid n hp (Nat.zero_le j₀) hj₀_Icc.2
    have hbc₀ : b.ContainsCell n p 0 j₀ := ownerBlock_containsCell n hp (Nat.zero_le j₀) hj₀_Icc.2
    have hb_in : b ∈ blocksOnDiag p k d := (mem_blocksOnDiag_iff hp hd b).2 ⟨hbv, hj₀_mem.2⟩
    have hall : ∀ j ∈ S_d, j ∈ Ico (b.colStart n p) (b.colEnd n p) := by
      intro j hj
      have hjm := mem_filter.1 hj
      have hj_Icc := mem_Icc.1 hjm.1
      have hbj_v := ownerBlock_isValid n (k := k) hp (Nat.zero_le j) hj_Icc.2
      have hbj_c := ownerBlock_containsCell n (k := k) hp (Nat.zero_le j) hj_Icc.2
      have heq : ownerBlock n p k 0 j = b :=
        row_zero_block_unique_on_diag n hp hbj_v hbv (hjm.2.trans hj₀_mem.2.symm) hbj_c hbc₀
      rw [heq] at hbj_c
      obtain ⟨_, _, hcs, hce⟩ := PartBlock.containsCell_iff.1 hbj_c
      exact mem_Ico.2 ⟨hcs, hce⟩
    obtain ⟨hr0, hr1, _, _⟩ := PartBlock.containsCell_iff.1 hbc₀
    have hrow0 : (0 : ℕ) ∈ Ico (b.rowStart n p) (b.rowEnd n p) := mem_Ico.2 ⟨hr0, hr1⟩
    calc ∑ j ∈ S_d, j
        = ∑ j ∈ S_d, if 0 < j then knuthCellWork w 0 j else 0 := by
          refine sum_congr rfl fun j hj ↦ ?_
          have hj_Icc := mem_Icc.1 (mem_filter.1 hj).1
          simp only [show 0 < j by omega, ↓reduceIte]
          exact (knuthCellWork_adv_row_zero n hj_Icc.1 hj_Icc.2).symm
      _ ≤ ∑ j ∈ Ico (b.colStart n p) (b.colEnd n p),
            if 0 < j then knuthCellWork w 0 j else 0 :=
          sum_le_sum_of_subset hall
      _ ≤ blockKnuthWork w n p b := sum_row_le_blockKnuthWork w n p 0 hrow0
      _ ≤ diagParallelWork w n p k hp d :=
          blockKnuthWork_le_diagParallelWork w n p k hp d hb_in
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, sum_empty]
    exact Nat.zero_le _

/-- **Refutation of Theorem 4.1's worst-case `O(n² / √p)` execution-time claim
(`main.tex:420–422`)**: for every fragmentation count `k`, there is NO constant `C` (nor
thresholds `N₀, P₀`) such that Algorithm 3 runs in at most `C · n² / √p` parallel Knuth
comparisons across all strictly positive OBST probability distributions, even when restricting
to full-block dimensions `2^k f(p) ∣ (n + 1)`. -/
theorem theorem41_worstCase_executionTime_refuted (k : ℕ) :
    ¬ ∃ (C : ℝ) (N₀ P₀ : ℕ), ∀ (n p : ℕ) (hp : 0 < p),
      N₀ ≤ n → P₀ ≤ p → 2 ^ k * fParam p ∣ n + 1 →
      ∀ (pW qW : ℕ → ℝ), IsStrictOBSTProbDist n pW qW →
        (parallelKnuthTime (obstWeight pW qW) n p k hp : ℝ) ≤
          C * (n : ℝ) ^ 2 / Real.sqrt (p : ℝ) := by
  rintro ⟨C, N₀, P₀, hbound⟩
  let C' : ℕ := Nat.ceil (max C 1)
  let p : ℕ := max (max P₀ 1) ((4 * C' + 1) ^ 2)
  have hp_pos : 0 < p := by omega
  have hp_P₀ : P₀ ≤ p := by omega
  have hp_sq : (4 * C' + 1) ^ 2 ≤ p := le_max_right _ _
  let q_mul : ℕ := N₀ + 2
  have hq_ge : 2 ≤ q_mul := by dsimp only [q_mul]; omega
  have hq_N₀ : N₀ + 2 ≤ q_mul := le_rfl
  let n : ℕ := q_mul * (2 ^ k * fParam p) - 1
  have hS : 2 ≤ fParam p := two_le_fParam hp_pos
  have hunit_pos : 2 ≤ 2 ^ k * fParam p := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  have hn_add : n + 1 = q_mul * (2 ^ k * fParam p) := by
    dsimp only [n]
    have : 1 ≤ q_mul * (2 ^ k * fParam p) := by nlinarith
    omega
  have hn_ge2 : 2 ≤ n := by
    have : 4 ≤ q_mul * (2 ^ k * fParam p) := by nlinarith
    omega
  have hn_N₀ : N₀ ≤ n := by
    have : N₀ + 2 ≤ q_mul * (2 ^ k * fParam p) := by nlinarith
    omega
  have hdvd : 2 ^ k * fParam p ∣ n + 1 := ⟨q_mul, by rw [hn_add, mul_comm]⟩
  have hup := hbound n p hp_pos hn_N₀ hp_P₀ hdvd (advP n) (advQ n) (adv_isStrictOBSTProbDist n)
  have hlo_nat := parallelKnuthTime_adv_ge (k := k) hn_ge2 hp_pos
  have hlo_quad : n ^ 2 ≤ 4 * (n * (n + 1) / 2 - 1) := by
    have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
      have heven : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
      exact Nat.mul_div_cancel' heven
    have hpos_half : 1 ≤ n * (n + 1) / 2 := by nlinarith
    have hsub : 4 * (n * (n + 1) / 2 - 1) + 4 = 2 * (n * (n + 1)) := by omega
    nlinarith
  have hlo_R : (n : ℝ) ^ 2 / 4 ≤
      (parallelKnuthTime (obstWeight (advP n) (advQ n)) n p k hp_pos : ℝ) := by
    have h1 : ((n ^ 2 : ℕ) : ℝ) ≤ ((4 * (n * (n + 1) / 2 - 1) : ℕ) : ℝ) := by
      exact_mod_cast hlo_quad
    have h2 : ((n * (n + 1) / 2 - 1 : ℕ) : ℝ) ≤
        (parallelKnuthTime (obstWeight (advP n) (advQ n)) n p k hp_pos : ℝ) := by
      exact_mod_cast hlo_nat
    push_cast at h1
    linarith
  have hsqrt_ge : (4 * (C' : ℝ) + 1) ≤ Real.sqrt (p : ℝ) := by
    have hleR : ((4 * C' + 1 : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp_sq
    have hsq := Real.le_sqrt_of_sq_le hleR
    push_cast at hsq
    exact hsq
  have hC_le : C ≤ (C' : ℝ) := (le_max_left C 1).trans (Nat.le_ceil _)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp_pos)
  have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    positivity
  have hcomb : (n : ℝ) ^ 2 / 4 ≤ C * (n : ℝ) ^ 2 / Real.sqrt (p : ℝ) := hlo_R.trans hup
  have hmul : (n : ℝ) ^ 2 * Real.sqrt (p : ℝ) ≤ 4 * C * (n : ℝ) ^ 2 := by
    have h1 := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 4) hsqrt_pos).1 hcomb
    linarith
  have hcancel : Real.sqrt (p : ℝ) ≤ 4 * C := by nlinarith
  linarith

/-- **Refutation of the per-subblock step at `main.tex:433`**: for every `k`, there is NO constant
`C` such that the corner block owning `(0, n)` runs in `≤ C · n² / (4^(k + 1) · p)` Knuth
comparisons across all strictly positive OBST probability distributions (even under full-block
divisibility `2^k f(p) ∣ (n + 1)`). -/
theorem line433_subblock_bound_refuted (k : ℕ) :
    ¬ ∃ (C : ℝ) (N₀ P₀ : ℕ), ∀ (n p : ℕ), 0 < p →
      N₀ ≤ n → P₀ ≤ p → 2 ^ k * fParam p ∣ n + 1 →
      ∀ (pW qW : ℕ → ℝ), IsStrictOBSTProbDist n pW qW →
        (blockKnuthWork (obstWeight pW qW) n p (ownerBlock n p k 0 n) : ℝ) ≤
          C * (n : ℝ) ^ 2 / ((4 : ℝ) ^ (k + 1) * (p : ℝ)) := by
  rintro ⟨C, N₀, P₀, hbound⟩
  let C' : ℕ := Nat.ceil (max C 1)
  let p : ℕ := max (max P₀ 1) ((12 * C' + 1) ^ 2)
  have hp_pos : 0 < p := by omega
  have hp_P₀ : P₀ ≤ p := by omega
  have hp_sq : (12 * C' + 1) ^ 2 ≤ p := le_max_right _ _
  let q_mul : ℕ := N₀ + 2
  have hq_ge : 2 ≤ q_mul := by dsimp only [q_mul]; omega
  have hq_N₀ : N₀ + 2 ≤ q_mul := le_rfl
  let n : ℕ := q_mul * (2 ^ k * fParam p) - 1
  have hS : 2 ≤ fParam p := two_le_fParam hp_pos
  have hunit_pos : 2 ≤ 2 ^ k * fParam p := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  have hn_add : n + 1 = q_mul * (2 ^ k * fParam p) := by
    dsimp only [n]
    have : 1 ≤ q_mul * (2 ^ k * fParam p) := by nlinarith
    omega
  have hn_ge2 : 2 ≤ n := by
    have : 4 ≤ q_mul * (2 ^ k * fParam p) := by nlinarith
    omega
  have hn_N₀ : N₀ ≤ n := by
    have : N₀ + 2 ≤ q_mul * (2 ^ k * fParam p) := by nlinarith
    omega
  have hdvd : 2 ^ k * fParam p ∣ n + 1 := ⟨q_mul, by rw [hn_add, mul_comm]⟩
  have hup := hbound n p hp_pos hn_N₀ hp_P₀ hdvd (advP n) (advQ n) (adv_isStrictOBSTProbDist n)
  set b := ownerBlock n p k 0 n
  have hbv : b.IsValid p k := ownerBlock_isValid n hp_pos (Nat.zero_le n) le_rfl
  have hbc : b.ContainsCell n p 0 n := ownerBlock_containsCell n hp_pos (Nat.zero_le n) le_rfl
  have hlev_le : b.level ≤ k := PartBlock.level_le_k hbv
  have hdvd_b : 2 ^ b.level * fParam p ∣ n + 1 :=
    dvd_trans (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hlev_le) (fParam p)) hdvd
  have hcol_end : b.colEnd n p = n + 1 := b.colEnd_eq_top_of_containsCell_n hbc
  have hwidth : b.colEnd n p - b.colStart n p = thetaLevel n p b.level :=
    b.colEnd_sub_colStart_eq_of_dvd hp_pos hbc le_rfl hdvd_b
  have hth_ge : q_mul ≤ thetaLevel n p b.level := by
    rw [thetaLevel_eq_div_of_dvd n hp_pos b.level hdvd_b]
    have hpow : 2 ^ b.level * fParam p ≤ 2 ^ k * fParam p :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hlev_le)
    have hpos : 0 < 2 ^ b.level * fParam p :=
      Nat.mul_pos (Nat.two_pow_pos b.level) (by omega)
    exact (Nat.le_div_iff_mul_le hpos).2 (by rw [hn_add]; exact Nat.mul_le_mul_left q_mul hpow)
  have hth_le_half : 2 * thetaLevel n p b.level ≤ n + 1 := by
    rw [thetaLevel_eq_div_of_dvd n hp_pos b.level hdvd_b]
    have h2 : 2 ≤ 2 ^ b.level * fParam p := by
      have : 1 ≤ 2 ^ b.level := Nat.one_le_two_pow; nlinarith
    have hmul : (2 ^ b.level * fParam p) * ((n + 1) / (2 ^ b.level * fParam p)) = n + 1 :=
      Nat.mul_div_cancel' hdvd_b
    nlinarith
  have hcs_ge2 : 2 ≤ b.colStart n p := by
    have : 4 ≤ n + 1 := by omega
    omega
  have hwork_ge : q_mul * ((n + 1) / 2) ≤ blockKnuthWork (obstWeight (advP n) (advQ n)) n p b := by
    obtain ⟨hr0, hr1, _, _⟩ := PartBlock.containsCell_iff.1 hbc
    have hrow0 : (0 : ℕ) ∈ Ico (b.rowStart n p) (b.rowEnd n p) := mem_Ico.2 ⟨hr0, hr1⟩
    calc q_mul * ((n + 1) / 2)
        ≤ (b.colEnd n p - b.colStart n p) * ((n + 1) / 2) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _j ∈ Ico (b.colStart n p) (b.colEnd n p), (n + 1) / 2 := by simp
      _ ≤ ∑ j ∈ Ico (b.colStart n p) (b.colEnd n p),
            if 0 < j then knuthCellWork (obstWeight (advP n) (advQ n)) 0 j else 0 := by
          refine sum_le_sum fun j hj ↦ ?_
          rw [mem_Ico] at hj
          have hj2 : 2 ≤ j := by omega
          have hjn : j ≤ n := by omega
          simp only [show 0 < j by omega, ↓reduceIte, knuthCellWork_adv_row_zero n hj2 hjn]
          omega
      _ ≤ blockKnuthWork (obstWeight (advP n) (advQ n)) n p b :=
          sum_row_le_blockKnuthWork (obstWeight (advP n) (advQ n)) n p 0 hrow0
  have hR_lo : ((n : ℝ) ^ 2) / (4 * (2 : ℝ) ^ k * (fParam p : ℝ)) ≤
      (blockKnuthWork (obstWeight (advP n) (advQ n)) n p b : ℝ) := by
    have h1 : n ^ 2 ≤ 4 * (2 ^ k * fParam p) * (q_mul * ((n + 1) / 2)) := by
      have hhalf : n ≤ 2 * ((n + 1) / 2) := by omega
      calc n ^ 2 ≤ n * (n + 1) := by nlinarith
        _ ≤ (2 * ((n + 1) / 2)) * (q_mul * (2 ^ k * fParam p)) := by
            rw [← hn_add]; exact Nat.mul_le_mul hhalf le_rfl
        _ = 2 * (2 ^ k * fParam p) * (q_mul * ((n + 1) / 2)) := by ring
        _ ≤ 4 * (2 ^ k * fParam p) * (q_mul * ((n + 1) / 2)) := by nlinarith
    have h1R : (n : ℝ) ^ 2 ≤
        (4 * (2 : ℝ) ^ k * (fParam p : ℝ)) *
          (blockKnuthWork (obstWeight (advP n) (advQ n)) n p b : ℝ) := by
      have hle' : n ^ 2 ≤ 4 * (2 ^ k * fParam p) *
          blockKnuthWork (obstWeight (advP n) (advQ n)) n p b :=
        h1.trans (Nat.mul_le_mul_left _ hwork_ge)
      have hcast : ((n ^ 2 : ℕ) : ℝ) ≤
          ((4 * (2 ^ k * fParam p) *
            blockKnuthWork (obstWeight (advP n) (advQ n)) n p b : ℕ) : ℝ) := by
        exact_mod_cast hle'
      push_cast at hcast
      linarith
    have hden_pos : (0 : ℝ) < 4 * (2 : ℝ) ^ k * (fParam p : ℝ) := by
      have : (0 : ℝ) < (fParam p : ℝ) := by exact_mod_cast (show 0 < fParam p by omega)
      positivity
    exact (div_le_iff₀ hden_pos).2 (by linarith)
  have hcomb := hR_lo.trans hup
  have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    positivity
  have hden1 : (0 : ℝ) < 4 * (2 : ℝ) ^ k * (fParam p : ℝ) := by
    have : (0 : ℝ) < (fParam p : ℝ) := by exact_mod_cast (show 0 < fParam p by omega)
    positivity
  have hden2 : (0 : ℝ) < (4 : ℝ) ^ (k + 1) * (p : ℝ) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    positivity
  have hcross : (4 : ℝ) ^ (k + 1) * (p : ℝ) ≤ C * (4 * (2 : ℝ) ^ k * (fParam p : ℝ)) := by
    have h1 := (div_le_div_iff₀ hden1 hden2).1 hcomb
    nlinarith
  have h4k : (4 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  rw [h4k] at hcross
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h2k_pos : (0 : ℝ) < 4 * (2 : ℝ) ^ k := by positivity
  have hp_le : (p : ℝ) ≤ C * (fParam p : ℝ) := by
    have h1 : (2 : ℝ) ^ k * (p : ℝ) ≤ C * (fParam p : ℝ) := by nlinarith
    have h2 : (p : ℝ) ≤ (2 : ℝ) ^ k * (p : ℝ) := by
      have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; nlinarith
    linarith
  have hf3 := fParam_le_three_sqrt hp_pos
  have hC_le : C ≤ (C' : ℝ) := (le_max_left C 1).trans (Nat.le_ceil _)
  have hC'_nn : (0 : ℝ) ≤ (C' : ℝ) := Nat.cast_nonneg C'
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp_pos)
  have hsqrt_sq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hC_f : C * (fParam p : ℝ) ≤ 3 * (C' : ℝ) * Real.sqrt (p : ℝ) := by
    have hf_nn : (0 : ℝ) ≤ (fParam p : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsqrt_le : Real.sqrt (p : ℝ) ≤ 3 * (C' : ℝ) := by nlinarith
  have hsqrt_ge : (12 * (C' : ℝ) + 1) ≤ Real.sqrt (p : ℝ) := by
    have hleR : ((12 * C' + 1 : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp_sq
    have hsq := Real.le_sqrt_of_sq_le hleR
    push_cast at hsq
    exact hsq
  linarith

/-- **Joint non-vacuity witness on intended-domain parameters (`n = 31, p = 6, k = 2`, matching
Figure 5 and Section 4.3)**: exhibits concrete strictly positive OBST probability distributions
inhabiting all hypotheses of Algorithm 3 correctness, communication-round bounds, and both the
uniform `O(n² / √p)` positive regime and the adversarial `Ω(n²)` refutation regime. -/
theorem joint_nonvacuity_witness :
    let n := 31
    let p := 6
    let k := 2
    IsStrictOBSTProbDist n (uniformP n) (uniformQ n) ∧
    IsStrictOBSTProbDist n (advP n) (advQ n) ∧
    (fourSplittingCGM (obstWeight (uniformP n) (uniformQ n)) n p k).IsOptimal
      (obstWeight (uniformP n) (uniformQ n)) n ∧
    (commRoundsExact p k : ℝ) ≤ 24 * (k : ℝ) * Real.sqrt (p : ℝ) ∧
    (parallelKnuthTime (obstWeight (uniformP n) (uniformQ n)) n p k (by omega) : ℝ) ≤
      36 * ((n + 1 : ℕ) : ℝ) ^ 2 / Real.sqrt (p : ℝ) ∧
    n * (n + 1) / 2 - 1 ≤
      parallelKnuthTime (obstWeight (advP n) (advQ n)) n p k (by omega) := by
  have hf6 : fParam 6 = 4 := fParam_figure5_values.2.2.2.1
  have hgran : 2 ^ 2 * fParam 6 ≤ 31 + 1 := by rw [hf6]; omega
  exact ⟨uniform_isStrictOBSTProbDist 31, adv_isStrictOBSTProbDist 31,
    isOptimal_fourSplittingCGM (uniformP_nonneg 31) (uniformQ_nonneg 31) 31 (by omega),
    commRoundsExact_le (by omega) (by omega),
    parallelKnuthTime_uniform_le (by omega) (by omega) hgran,
    parallelKnuthTime_adv_ge (by omega) (by omega)⟩

end Papers.arxiv_2207_06083
