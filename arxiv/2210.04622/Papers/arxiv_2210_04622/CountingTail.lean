module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2210_04622.Basic

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Series Tail and Prime-Counting Error Bounds for SP Asymptotics (Section 1)

This module provides the auxiliary series tail evaluations and prime-counting error estimates used
to establish the Square-Prime counting asymptotic in `Papers.arxiv_2210_04622.Counting`.

## Main declarations

- `summable_one_div_sq_from`, `tsum_one_div_sq_from_two`, `tsum_one_div_sq_from_one`: shifted
  $\zeta(2)$ tails $\sum_{a \ge L} 1/a^2$.
- `sum_Icc_tail_one_div_sq_le`, `summable_log_div_sq`, `primeCounting_le_self`: telescoping tail
  and summation bounds.
- `abs_sum_primeCounting_div_sq_sub_le_small`, `abs_sum_primeCounting_div_sq_pnt_err`,
  `abs_sum_primeCounting_div_sq_log_err`, `abs_sum_primeCounting_div_sq_tail_err`: component
  bounds for the scaled prime-counting sum
  $\sum_{L \le a \le \sqrt{x/(2c)}} \pi(\lfloor x/(ca^2)\rfloor)$.

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 1 (line 38).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped Topology

namespace Papers.arxiv_2210_04622

/-! ### 1. Series Tail and Log-Squared Decay Helpers -/

/-- Summability of the truncated reciprocal-square tail `∑_{a ≥ L} 1 / a^2`. -/
lemma summable_one_div_sq_from (L : ℕ) :
    Summable (fun a : ℕ ↦ if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) :=
  hasSum_zeta_two.summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])

/-- Exact evaluation `∑_{a ≥ 2} 1 / a^2 = π^2 / 6 - 1`. -/
lemma tsum_one_div_sq_from_two :
    (∑' a : ℕ, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) = Real.pi ^ 2 / 6 - 1 := by
  have hs := hasSum_zeta_two.summable
  have hs_if := summable_one_div_sq_from 2
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq] at hsplit
  have h01 : ∑ a ∈ Finset.range 2, (1 : ℝ) / (a : ℝ) ^ 2 = 1 := by
    simp [Finset.sum_range_succ]
  have hsplit_if := hs_if.sum_add_tsum_nat_add 2
  have h01_if : (∑ a ∈ Finset.range 2, if 2 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) = 0 := by
    simp [Finset.sum_range_succ]
  have htail_eq :
      (∑' k : ℕ, if 2 ≤ k + 2 then (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 else 0) =
        ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 :=
    tsum_congr fun k ↦ by simp
  rw [h01_if, zero_add, htail_eq] at hsplit_if
  linarith

/-- Exact evaluation `∑_{a ≥ 1} 1 / a^2 = π^2 / 6`. -/
lemma tsum_one_div_sq_from_one :
    (∑' a : ℕ, if 1 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) = Real.pi ^ 2 / 6 := by
  have hs := hasSum_zeta_two.summable
  have hs_if := summable_one_div_sq_from 1
  have hsplit := hs.sum_add_tsum_nat_add 1
  rw [hasSum_zeta_two.tsum_eq] at hsplit
  have h0 : ∑ a ∈ Finset.range 1, (1 : ℝ) / (a : ℝ) ^ 2 = 0 := by simp
  have hsplit_if := hs_if.sum_add_tsum_nat_add 1
  have h0_if : (∑ a ∈ Finset.range 1, if 1 ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) = 0 := by simp
  have htail_eq :
      (∑' k : ℕ, if 1 ≤ k + 1 then (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) =
        ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
    tsum_congr fun k ↦ by simp
  rw [h0_if, zero_add, htail_eq] at hsplit_if
  linarith

/-- Telescoping upper bound `∑_{M + 1 ≤ a ≤ N} 1 / a^2 ≤ 1 / M` for `1 ≤ M`. -/
lemma sum_Icc_tail_one_div_sq_le {M N : ℕ} (hM : 1 ≤ M) :
    (∑ a ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (a : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  by_cases hMN : N < M + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hle : M + 1 ≤ N := by omega
    have hstep : ∀ a ∈ Finset.Icc (M + 1) N,
        (1 : ℝ) / (a : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have ha1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
      have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      rw [hcast] at ha1
      rw [hcast, div_sub_div _ _ ha1.ne' ha0.ne', one_mul, mul_one, sub_sub_cancel]
      exact one_div_le_one_div_of_le (mul_pos ha1 ha0) (by nlinarith)
    calc ∑ a ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (a : ℝ) ^ 2
        ≤ ∑ a ∈ Finset.Icc (M + 1) N, (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = ∑ k ∈ Finset.range (N - M),
            (1 / ((M + k : ℕ) : ℝ) - 1 / ((M + (k + 1) : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun a _ ↦ a - (M + 1)) ?_ ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
          · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨M + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro a ha; rw [Finset.mem_Icc] at ha
            congr 2 <;> [congr 1; congr 1] <;> omega
      _ = 1 / (M : ℝ) - 1 / ((M + (N - M) : ℕ) : ℝ) := by
          simpa using Finset.sum_range_sub' (fun k ↦ 1 / ((M + k : ℕ) : ℝ)) (N - M)
      _ ≤ 1 / (M : ℝ) := by
          have : (0 : ℝ) ≤ 1 / ((M + (N - M) : ℕ) : ℝ) := by positivity
          linarith

private lemma abs_sum_Icc_one_div_sq_sub_tsum_le {L M : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M) :
    |(∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2) -
        (∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0)| ≤ 1 / (M : ℝ) := by
  have hs := summable_one_div_sq_from L
  have hM1 : 1 ≤ M := hL.trans hLM
  have hle_tsum : ∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 ≤
      ∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0 := by
    have hsum_eq : ∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 =
        ∑ a ∈ Finset.Icc L M, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0 :=
      Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_Icc] at ha; split_ifs <;> [rfl; omega]
    rw [hsum_eq]
    exact hs.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
  have hge : ∀ K : ℕ, M + 1 ≤ K →
      (∑ a ∈ Finset.range (K + 1), if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) -
        (∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
    intro K hK
    have hsplit :
        Finset.range (K + 1) = Finset.range L ∪ Finset.Icc L M ∪ Finset.Icc (M + 1) K := by
      ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hd1 : Disjoint (Finset.range L) (Finset.Icc L M) :=
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    have hd2 : Disjoint (Finset.range L ∪ Finset.Icc L M) (Finset.Icc (M + 1) K) :=
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have hz : (∑ a ∈ Finset.range L, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [Finset.mem_range] at ha; simp [show ¬ L ≤ a by omega]
    have hmid : (∑ a ∈ Finset.Icc L M, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) =
        ∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_Icc] at ha; split_ifs <;> [rfl; omega]
    have htail : (∑ a ∈ Finset.Icc (M + 1) K, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) =
        ∑ a ∈ Finset.Icc (M + 1) K, (1 : ℝ) / (a : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_Icc] at ha; split_ifs <;> [rfl; omega]
    rw [hz, zero_add, hmid, htail]
    linarith [sum_Icc_tail_one_div_sq_le (M := M) (N := K) hM1]
  have ht := (hs.hasSum.tendsto_sum_nat.sub_const
    (∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2)).comp (tendsto_add_atTop_nat 1)
  have hdiff : (∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) -
      ∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (M + 1)] with K hK
    simpa [Function.comp_apply] using hge K hK
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_tsum)]
  exact hdiff

/-- Summability of the weighted series `∑_{a : ℕ} log a / a^2`. -/
lemma summable_log_div_sq :
    Summable (fun a : ℕ ↦ Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
  have hs := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  refine hs.of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_)
  · by_cases ha : a = 0
    · simp [ha]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))) (by positivity)
  · by_cases ha : a = 0
    · simp [ha]
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
      have hlog : Real.log (a : ℝ) ≤ 2 * Real.sqrt (a : ℝ) := by
        have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha_pos)
        rw [Real.log_sqrt ha_pos.le] at hsq
        linarith
      have hrpow : Real.sqrt (a : ℝ) * (a : ℝ) ^ (3 / 2 : ℝ) = (a : ℝ) ^ (2 : ℕ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha_pos]
        norm_num
      calc Real.log (a : ℝ) / (a : ℝ) ^ (2 : ℕ)
          ≤ (2 * Real.sqrt (a : ℝ)) / (a : ℝ) ^ (2 : ℕ) := by gcongr
        _ = 2 * ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hrpow]
            have hne1 : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
            have hne2 : (a : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
            field_simp

/-- Elementary upper bound `π(n) ≤ n` on the prime-counting function. -/
lemma primeCounting_le_self (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE n ⊆ Finset.Icc 1 n := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.one_le, hp.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

/-! ### 2. Component Error Estimates for Scaled Prime-Counting Sums -/

/-- Bounded-range `O(x / (log x)^2)` estimate for the scaled prime-counting sum on `[2, X₁)`. -/
lemma abs_sum_primeCounting_div_sq_sub_le_small (L : ℕ) (hL : 1 ≤ L) (c : ℝ) (hc : 1 ≤ c)
    (X₁ : ℝ) (hX₁ : 2 ≤ X₁) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x → x < X₁ →
      |∑ a ∈ Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊,
          (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) -
        ((∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) / c) * (x / Real.log x)| ≤
        B * (x / (Real.log x) ^ 2) := by
  set σL : ℝ := ∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0
  have hσL_nn : 0 ≤ σL := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  set B : ℝ := (X₁ * (L + X₁ + 1) + σL * X₁ / Real.log 2) * (Real.log X₁) ^ 2 / 2 + 1
  have hlogX1_pos : 0 < Real.log X₁ := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB_pos : 0 < B := by
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    positivity
  refine ⟨B, hB_pos, fun x hx hbig ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hN_le : ⌊Real.sqrt (x / (2 * c))⌋₊ ≤ ⌊X₁⌋₊ := by
    refine Nat.floor_mono ?_
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have hdiv : x / (2 * c) ≤ x := _root_.div_le_self hx_pos.le (by linarith)
    have hX1_sq : X₁ ≤ X₁ ^ 2 := by
      calc X₁ = X₁ * 1 := (mul_one X₁).symm
        _ ≤ X₁ * X₁ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = X₁ ^ 2 := (sq X₁).symm
    linarith
  have hterm_le : ∀ a ∈ Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊,
      (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) ≤ X₁ := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (hL.trans ha.1)
    have hpi : (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) ≤
        (⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) := by exact_mod_cast primeCounting_le_self _
    have hfl : (⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) ≤ x / (c * (a : ℝ) ^ 2) :=
      Nat.floor_le (div_nonneg hx_pos.le (mul_nonneg (by linarith) (sq_nonneg _)))
    have h1ca : 1 ≤ c * (a : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ ha1)
    exact (hpi.trans hfl).trans ((_root_.div_le_self hx_pos.le h1ca).trans hbig.le)
  have hc1 :
      (Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊).card ≤ ⌊Real.sqrt (x / (2 * c))⌋₊ + 1 := by
    simp only [Nat.card_Icc]; omega
  have hN_leR : (⌊Real.sqrt (x / (2 * c))⌋₊ : ℝ) ≤ (⌊X₁⌋₊ : ℝ) := Nat.cast_le.mpr hN_le
  have hc2 : (⌊Real.sqrt (x / (2 * c))⌋₊ : ℝ) ≤ X₁ := hN_leR.trans (Nat.floor_le (by linarith))
  have hc1R :
      ((Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊).card : ℝ) ≤
        (⌊Real.sqrt (x / (2 * c))⌋₊ : ℝ) + 1 := by
    exact_mod_cast hc1
  have hcard_le : ((Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊).card : ℝ) ≤ (L : ℝ) + X₁ + 1 := by
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith
  have hsum_le : ∑ a ∈ Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊,
      (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) ≤ X₁ * (L + X₁ + 1) := by
    calc ∑ a ∈ Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊,
            (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ)
        ≤ ∑ _a ∈ Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊, X₁ := Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊).card : ℝ) * X₁ := by simp
      _ ≤ ((L : ℝ) + X₁ + 1) * X₁ := mul_le_mul_of_nonneg_right hcard_le (by linarith)
      _ = X₁ * (L + X₁ + 1) := by ring
  have hsum_nn : 0 ≤ ∑ a ∈ Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊,
      (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hsub_le : (σL / c) * (x / Real.log x) ≤ σL * X₁ / Real.log 2 := by
    have h1 : σL / c ≤ σL := _root_.div_le_self hσL_nn hc
    have h2 : x / Real.log x ≤ X₁ / Real.log 2 := by
      have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
      exact div_le_div₀ (by linarith) hbig.le hlog2_pos hlog2_le
    calc (σL / c) * (x / Real.log x)
        ≤ σL * (X₁ / Real.log 2) := mul_le_mul h1 h2 (by positivity) hσL_nn
      _ = σL * X₁ / Real.log 2 := by ring
  have habs_bd : |∑ a ∈ Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊,
        (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) -
      (σL / c) * (x / Real.log x)| ≤ X₁ * (L + X₁ + 1) + σL * X₁ / Real.log 2 := by
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (σL / c) * (x / Real.log x) by positivity]
  have hlogx_le : Real.log x ≤ Real.log X₁ := Real.log_le_log hx_pos hbig.le
  have hlog_sq_le : (Real.log x) ^ 2 ≤ (Real.log X₁) ^ 2 :=
    pow_le_pow_left₀ hlogx_pos.le hlogx_le 2
  have hx_div_ge : 2 / (Real.log X₁) ^ 2 ≤ x / (Real.log x) ^ 2 :=
    div_le_div₀ (by positivity) hx (pow_pos hlogx_pos 2) hlog_sq_le
  calc |∑ a ∈ Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊, _ - (σL / c) * (x / Real.log x)|
      ≤ X₁ * (L + X₁ + 1) + σL * X₁ / Real.log 2 := habs_bd
    _ = (B - 1) * (2 / (Real.log X₁) ^ 2) := by
        dsimp only [B]
        field_simp [hlogX1_pos.ne']
        ring
    _ ≤ B * (2 / (Real.log X₁) ^ 2) := by gcongr; linarith
    _ ≤ B * (x / (Real.log x) ^ 2) := mul_le_mul_of_nonneg_left hx_div_ge hB_pos.le

/-- Prime Number Theorem approximation error over the main range `L ≤ a ≤ M` in the scaled
prime-counting sum. -/
lemma abs_sum_primeCounting_div_sq_pnt_err {L M : ℕ} {x c C₀ σL : ℝ}
    (hx_pos : 0 < x) (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hlogx_pos : 0 < Real.log x)
    (hPNT : ∀ y : ℝ, 2 ≤ y →
      |(Nat.primeCounting ⌊y⌋₊ : ℝ) - y / Real.log y| ≤ C₀ * y / (Real.log y) ^ 2)
    (hsum_L_le : ∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 ≤ σL)
    (h_range : ∀ a ∈ Finset.Icc L M,
      (1 / 4 : ℝ) * Real.log x ≤ Real.log (x / (c * (a : ℝ) ^ 2)) ∧
        2 ≤ x / (c * (a : ℝ) ^ 2)) :
    |∑ a ∈ Finset.Icc L M,
        ((Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) -
          (x / (c * (a : ℝ) ^ 2)) / Real.log (x / (c * (a : ℝ) ^ 2)))| ≤
      (16 * C₀ * σL / c) * (x / (Real.log x) ^ 2) := by
  have hterm : ∀ a ∈ Finset.Icc L M,
      |(Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) -
        (x / (c * (a : ℝ) ^ 2)) / Real.log (x / (c * (a : ℝ) ^ 2))| ≤
        (16 * C₀ / c * (x / (Real.log x) ^ 2)) * ((1 : ℝ) / (a : ℝ) ^ 2) := by
    intro a ha
    rcases h_range a ha with ⟨hlogy_ge, hy_ge2⟩
    have hpnt := hPNT (x / (c * (a : ℝ) ^ 2)) hy_ge2
    calc |((⌊x / (c * (a : ℝ) ^ 2)⌋₊.primeCounting : ℝ) -
            (x / (c * (a : ℝ) ^ 2)) / Real.log (x / (c * (a : ℝ) ^ 2)))|
        ≤ C₀ * (x / (c * (a : ℝ) ^ 2)) / (Real.log (x / (c * (a : ℝ) ^ 2))) ^ 2 := hpnt
      _ ≤ C₀ * (x / (c * (a : ℝ) ^ 2)) / ((1 / 4 : ℝ) * Real.log x) ^ 2 := by gcongr
      _ = (16 * C₀ / c * (x / (Real.log x) ^ 2)) * ((1 : ℝ) / (a : ℝ) ^ 2) := by ring
  calc |∑ a ∈ Finset.Icc L M, _|
      ≤ ∑ a ∈ Finset.Icc L M, |((Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) - _)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.Icc L M,
          (16 * C₀ / c * (x / (Real.log x) ^ 2)) * ((1 : ℝ) / (a : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (16 * C₀ / c * (x / (Real.log x) ^ 2)) * ∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (16 * C₀ / c * (x / (Real.log x) ^ 2)) * σL :=
        mul_le_mul_of_nonneg_left hsum_L_le (by positivity)
    _ = (16 * C₀ * σL / c) * (x / (Real.log x) ^ 2) := by ring

/-- Logarithmic denominator replacement error between `1 / log (x / (c * a^2))` and `1 / log x`
over `L ≤ a ≤ M`. -/
lemma abs_sum_primeCounting_div_sq_log_err {L M : ℕ} {x c Klog σL : ℝ}
    (hx_pos : 0 < x) (hc : 1 ≤ c) (hlogx_pos : 0 < Real.log x)
    (hsum_L_le : ∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 ≤ σL)
    (hK_bd : ∑ a ∈ Finset.Icc L M, Real.log (a : ℝ) / (a : ℝ) ^ 2 ≤ Klog)
    (h_range : ∀ a ∈ Finset.Icc L M,
      (0 : ℝ) < (a : ℝ) ∧ (1 : ℝ) ≤ (a : ℝ) ∧
        (1 / 4 : ℝ) * Real.log x ≤ Real.log (x / (c * (a : ℝ) ^ 2)) ∧
        0 < Real.log (x / (c * (a : ℝ) ^ 2))) :
    |∑ a ∈ Finset.Icc L M,
        ((x / (c * (a : ℝ) ^ 2)) / Real.log (x / (c * (a : ℝ) ^ 2)) -
          (x / (c * (a : ℝ) ^ 2)) / Real.log x)| ≤
      ((8 * Real.log c * σL + 16 * Klog) / c) * (x / (Real.log x) ^ 2) := by
  have hc_pos : 0 < c := by linarith
  have hterm : ∀ a ∈ Finset.Icc L M,
      |(x / (c * (a : ℝ) ^ 2)) / Real.log (x / (c * (a : ℝ) ^ 2)) -
         (x / (c * (a : ℝ) ^ 2)) / Real.log x| ≤
        (8 * Real.log c / c) * (x / (Real.log x) ^ 2) * ((1 : ℝ) / (a : ℝ) ^ 2) +
        (16 / c) * (x / (Real.log x) ^ 2) * (Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
    intro a ha
    rcases h_range a ha with ⟨ha_pos, ha1, hlogy_ge, hlogy_pos⟩
    have hca_ne : c * (a : ℝ) ^ 2 ≠ 0 := (mul_pos hc_pos (sq_pos_of_pos ha_pos)).ne'
    have hlog_eq : Real.log x - Real.log (x / (c * (a : ℝ) ^ 2)) =
        Real.log c + 2 * Real.log (a : ℝ) := by
      rw [Real.log_div hx_pos.ne' hca_ne,
        Real.log_mul hc_pos.ne' (sq_pos_of_pos ha_pos).ne', Real.log_pow]
      push_cast; ring
    have hdiff_eq : (x / (c * (a : ℝ) ^ 2)) / Real.log (x / (c * (a : ℝ) ^ 2)) -
        (x / (c * (a : ℝ) ^ 2)) / Real.log x =
        (x / (c * (a : ℝ) ^ 2)) * (Real.log c + 2 * Real.log (a : ℝ)) /
          (Real.log (x / (c * (a : ℝ) ^ 2)) * Real.log x) := by
      rw [← hlog_eq]
      field_simp [hlogy_pos.ne', hlogx_pos.ne']
    have hnum_nn : 0 ≤ Real.log c + 2 * Real.log (a : ℝ) :=
      add_nonneg (Real.log_nonneg hc) (mul_nonneg zero_le_two (Real.log_nonneg ha1))
    rw [hdiff_eq, abs_of_nonneg (by positivity)]
    calc (x / (c * (a : ℝ) ^ 2)) * (Real.log c + 2 * Real.log (a : ℝ)) /
          (Real.log (x / (c * (a : ℝ) ^ 2)) * Real.log x)
        ≤ (x / (c * (a : ℝ) ^ 2)) * (Real.log c + 2 * Real.log (a : ℝ)) /
            (((1 / 4 : ℝ) * Real.log x) * Real.log x) := by gcongr
      _ = (4 * Real.log c / c) * (x / (Real.log x) ^ 2) * ((1 : ℝ) / (a : ℝ) ^ 2) +
            (8 / c) * (x / (Real.log x) ^ 2) * (Real.log (a : ℝ) / (a : ℝ) ^ 2) := by ring
      _ ≤ (8 * Real.log c / c) * (x / (Real.log x) ^ 2) * ((1 : ℝ) / (a : ℝ) ^ 2) +
            (16 / c) * (x / (Real.log x) ^ 2) * (Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
          have hlc := Real.log_nonneg hc
          have hla := Real.log_nonneg ha1
          gcongr <;> linarith
  calc |∑ a ∈ Finset.Icc L M, _|
      ≤ ∑ a ∈ Finset.Icc L M,
          |((x / (c * (a : ℝ) ^ 2)) / Real.log (x / (c * (a : ℝ) ^ 2)) - _)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.Icc L M,
          ((8 * Real.log c / c) * (x / (Real.log x) ^ 2) * ((1 : ℝ) / (a : ℝ) ^ 2) +
            (16 / c) * (x / (Real.log x) ^ 2) * (Real.log (a : ℝ) / (a : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (8 * Real.log c / c) * (x / (Real.log x) ^ 2) *
          (∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2) +
        (16 / c) * (x / (Real.log x) ^ 2) *
          (∑ a ∈ Finset.Icc L M, Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (8 * Real.log c / c) * (x / (Real.log x) ^ 2) * σL +
          (16 / c) * (x / (Real.log x) ^ 2) * Klog := by
        have := Real.log_nonneg hc
        gcongr
    _ = ((8 * Real.log c * σL + 16 * Klog) / c) * (x / (Real.log x) ^ 2) := by ring

/-- Combined upper-tail bound for `a > M` in both the prime-counting sum and the reciprocal-square
series truncation. -/
lemma abs_sum_primeCounting_div_sq_tail_err {L M N : ℕ} {x c : ℝ}
    (hL : 1 ≤ L) (hLM : L ≤ M) (hx_pos : 0 < x) (hc : 0 < c)
    (hlogx_ge1 : 1 ≤ Real.log x) (hdec : (Real.log x) ^ 2 / x ^ (1 / 4 : ℝ) ≤ 1)
    (hM_inv : 1 / (M : ℝ) ≤ 2 / (x / c) ^ (1 / 4 : ℝ)) :
    |∑ a ∈ Finset.Icc (M + 1) N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ)| +
      |((∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 -
          (∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0)) / c) * (x / Real.log x)| ≤
      (4 / c ^ (3 / 4 : ℝ)) * (x / (Real.log x) ^ 2) := by
  have hlogx_pos : 0 < Real.log x := by linarith
  have hxc_pos : 0 < x / c := _root_.div_pos hx_pos hc
  have hM1 : 1 ≤ M := hL.trans hLM
  have hq_id : (x / c) * ((x / c) ^ (1 / 4 : ℝ))⁻¹ = (x / c) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_neg hxc_pos.le]
    calc (x / c) * (x / c) ^ (-(1 / 4 : ℝ))
        = (x / c) ^ (1 : ℝ) * (x / c) ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = (x / c) ^ ((1 : ℝ) + -(1 / 4 : ℝ)) := (Real.rpow_add hxc_pos _ _).symm
      _ = (x / c) ^ (3 / 4 : ℝ) := by norm_num
  have hx34_bd : (2 / c ^ (3 / 4 : ℝ)) * (x ^ (3 / 4 : ℝ)) ≤
      (2 / c ^ (3 / 4 : ℝ)) * (x / (Real.log x) ^ 2) := by
    gcongr
    have hx_rpow : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have h1 : (Real.log x) ^ 2 ≤ x ^ (1 / 4 : ℝ) := (div_le_one (by positivity)).mp hdec
    rw [le_div_iff₀ (pow_pos hlogx_pos 2)]
    calc x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2
        ≤ x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by gcongr
      _ = x := hx_rpow
  have hB3 : |∑ a ∈ Finset.Icc (M + 1) N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ)| ≤
      (2 / c ^ (3 / 4 : ℝ)) * (x / (Real.log x) ^ 2) := by
    have hnn : 0 ≤ ∑ a ∈ Finset.Icc (M + 1) N,
        (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [abs_of_nonneg hnn]
    calc ∑ a ∈ Finset.Icc (M + 1) N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ)
        ≤ ∑ a ∈ Finset.Icc (M + 1) N, (x / c) * ((1 : ℝ) / (a : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_pos : (0 : ℝ) < (a : ℝ) := by
            rw [Finset.mem_Icc] at ha; exact_mod_cast (by omega : 0 < a)
          have hpi : (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) ≤
              (⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) := by exact_mod_cast primeCounting_le_self _
          have hfl : (⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) ≤ x / (c * (a : ℝ) ^ 2) :=
            Nat.floor_le (div_nonneg hx_pos.le (mul_nonneg hc.le (sq_nonneg _)))
          exact (hpi.trans hfl).trans_eq (by ring)
      _ = (x / c) * ∑ a ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (a : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (x / c) * (2 / (x / c) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left ((sum_Icc_tail_one_div_sq_le hM1).trans hM_inv) (by positivity)
      _ = 2 * ((x / c) ^ (3 / 4 : ℝ)) := by
          calc (x / c) * (2 / (x / c) ^ (1 / 4 : ℝ))
              = 2 * ((x / c) * ((x / c) ^ (1 / 4 : ℝ))⁻¹) := by ring
            _ = 2 * ((x / c) ^ (3 / 4 : ℝ)) := by rw [hq_id]
      _ = (2 / c ^ (3 / 4 : ℝ)) * (x ^ (3 / 4 : ℝ)) := by
          rw [Real.div_rpow hx_pos.le hc.le]; ring
      _ ≤ (2 / c ^ (3 / 4 : ℝ)) * (x / (Real.log x) ^ 2) := hx34_bd
  have hB4 : |((∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 -
      (∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0)) / c) * (x / Real.log x)| ≤
      (2 / c ^ (3 / 4 : ℝ)) * (x / (Real.log x) ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos hc, abs_of_nonneg (by positivity : 0 ≤ x / Real.log x)]
    have h1 : |∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 -
        (∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0)| ≤ 2 / (x / c) ^ (1 / 4 : ℝ) :=
      (abs_sum_Icc_one_div_sq_sub_tsum_le hL hLM).trans hM_inv
    calc |∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 -
            (∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0)| / c * (x / Real.log x)
        ≤ ((2 / (x / c) ^ (1 / 4 : ℝ)) / c) * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hc.le)
            (_root_.div_pos hx_pos hlogx_pos).le
      _ = (2 * (x / c) ^ (3 / 4 : ℝ)) / Real.log x := by
          calc ((2 / (x / c) ^ (1 / 4 : ℝ)) / c) * (x / Real.log x)
              = (2 * ((x / c) * ((x / c) ^ (1 / 4 : ℝ))⁻¹)) / Real.log x := by ring
            _ = (2 * (x / c) ^ (3 / 4 : ℝ)) / Real.log x := by rw [hq_id]
      _ ≤ 2 * (x / c) ^ (3 / 4 : ℝ) := _root_.div_le_self (by positivity) hlogx_ge1
      _ = (2 / c ^ (3 / 4 : ℝ)) * (x ^ (3 / 4 : ℝ)) := by
          rw [Real.div_rpow hx_pos.le hc.le]; ring
      _ ≤ (2 / c ^ (3 / 4 : ℝ)) * (x / (Real.log x) ^ 2) := hx34_bd
  have hadd := _root_.add_le_add hB3 hB4
  refine hadd.trans_eq ?_
  ring

end Papers.arxiv_2210_04622
