module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v1), https://arxiv.org/abs/2209.13423v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_13423.KnownSchedule
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Known Contention Resolution (`SloFI`): High-Probability Analysis and Derandomization

This module completes Section 2 and proves Theorem 1.1 together with its channel utilization
lower bound from De Marco,
Kowalski, and Stachowiak (`arXiv:2209.13423v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_13423.slofiErrorParam`: error parameter `P = k^{-3} * (N * k^2 * T)^{-k}`.
* `Papers.arxiv_2209_13423.slofi_not_goodSegment_joint_prob_le`,
  `Papers.arxiv_2209_13423.slofi_not_goodSegment_condProb_le_exp`,
  `Papers.arxiv_2209_13423.slofi_not_goodSegment_condProb_le`: conditional bad-segment
  probability bound.
* `Papers.arxiv_2209_13423.slofi_station_last_phase_failure_prob_le`,
  `Papers.arxiv_2209_13423.slofi_not_goodPrefix_prob_le_sum`,
  `Papers.arxiv_2209_13423.slofi_block_failure_prob_le_exp`,
  `Papers.arxiv_2209_13423.slofi_block_failure_prob_lt`: single-station last-phase failure bound
  and fixed-block failure probability bound.
* `Papers.arxiv_2209_13423.slofi_random_failure_prob_le_exp`,
  `Papers.arxiv_2209_13423.slofi_random_latency_prob_gt`: randomized high-probability latency
  guarantee for Protocol `SloFI`.
* `Papers.arxiv_2209_13423.exists_slofi_schedule_known_contention_ack_of_const`,
  `Papers.arxiv_2209_13423.exists_slofi_schedule_known_contention_ack`,
  `Papers.arxiv_2209_13423.exists_slofi_schedule_channelUtilization_ge`: deterministic existence
  of a `SloFI` schedule achieving `O(k log k log N)` maximum latency and
  `Ω(1 / (log k log N))` channel utilization in the acknowledgment setting.

## Source correspondence

* `\label{lemma:neg}`: `slofi_not_goodSegment_joint_prob_le`,
  `slofi_not_goodSegment_condProb_le_exp`, `slofi_not_goodSegment_condProb_le`.
* `\label{l:known-random}`: `slofi_station_last_phase_failure_prob_le`,
  `slofi_not_goodPrefix_prob_le_sum`, `slofi_block_failure_prob_le_exp`,
  `slofi_block_failure_prob_lt`.
* `\label{t:known-random}`: `slofi_random_failure_prob_le_exp`, `slofi_random_latency_prob_gt`.
* `\label{t:upper-known}`: `exists_slofi_schedule_known_contention_ack_of_const`,
  `exists_slofi_schedule_known_contention_ack`, `exists_slofi_schedule_channelUtilization_ge`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Error parameter and elementary analytic bounds -/

/-- Error threshold `P = k^{-3} * (N * k^2 * T)^{-k}` used in the analysis of Protocol `SloFI`. -/
noncomputable def slofiErrorParam (N k T : ℕ) : ℝ :=
  ((k : ℝ) ^ 3 * ((N : ℝ) * (k : ℝ) ^ 2 * (T : ℝ)) ^ k)⁻¹

theorem slofiErrorParam_def (N k T : ℕ) :
    slofiErrorParam N k T = ((k : ℝ) ^ 3 * ((N : ℝ) * (k : ℝ) ^ 2 * (T : ℝ)) ^ k)⁻¹ := by rfl

/-- Nonnegativity of `slofiErrorParam`. -/
theorem slofiErrorParam_nonneg (N k T : ℕ) : 0 ≤ slofiErrorParam N k T := by
  rw [slofiErrorParam_def]; positivity

/-- Positivity of `slofiErrorParam N k T` when `1 ≤ N`, `1 ≤ k`, and `1 ≤ T`. -/
theorem slofiErrorParam_pos {N k T : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hT : 1 ≤ T) :
    0 < slofiErrorParam N k T := by
  rw [slofiErrorParam_def]
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hT' : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  positivity

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact hexp

private lemma pow_31_div_32_le_exp (T : ℕ) :
    (31 / 32 : ℝ) ^ T ≤ Real.exp (-(T : ℝ) / 64) := by
  have h1 : (31 / 32 : ℝ) ≤ Real.exp (-1 / 32) := by
    linarith [Real.add_one_le_exp (-1 / 32 : ℝ)]
  calc
    (31 / 32 : ℝ) ^ T ≤ (Real.exp (-1 / 32)) ^ T :=
      pow_le_pow_left₀ (by norm_num) h1 T
    _ = Real.exp (-(T : ℝ) / 32) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(T : ℝ) / 64) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) T])

private lemma nat_clog_two_le_self (k : ℕ) : Nat.clog 2 k ≤ k := by
  refine (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr ?_
  exact le_of_lt (Nat.lt_two_pow_self (n := k))

private lemma slofiNumPhases_le_three_mul {k : ℕ} (hk : 1 ≤ k) :
    slofiNumPhases k ≤ 3 * k := by
  rw [slofiNumPhases_def, slofiMaxPhase_def]
  have hle := nat_clog_two_le_self k
  omega

private lemma two_mul_succ_add_two_le_pow : ∀ n : ℕ, 4 ≤ n → 2 * (n + 1) + 2 ≤ 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | n + 5, _ => by
    have ih := two_mul_succ_add_two_le_pow (n + 4) (by omega)
    rw [pow_succ']
    omega

private lemma slofi_k_add_segments_lt_sq {k : ℕ} (hk : 11 ≤ k) :
    k + k * slofiNumPhases k < k ^ 2 := by
  have hinner : 2 * Nat.clog 2 k + 2 < k := by
    by_cases h4 : Nat.clog 2 k ≤ 4
    · omega
    · set m := Nat.clog 2 k
      have hm5 : 5 ≤ m := by omega
      have hpow_lt : 2 ^ (m - 1) < k := by
        by_contra hge
        push Not at hge
        have hle : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
        omega
      have hbound := two_mul_succ_add_two_le_pow (m - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hbound
      omega
  rw [slofiNumPhases_def, slofiMaxPhase_def, sq]
  calc
    k + k * (2 * Nat.clog 2 k + 1) = k * (2 * Nat.clog 2 k + 2) := by ring
    _ < k * k := Nat.mul_lt_mul_of_pos_left hinner (by omega)

private lemma slofiNumPhases_le_ten_mul_log {k : ℕ} (hk : 2 ≤ k) :
    (slofiNumPhases k : ℝ) ≤ 10 * Real.log (k : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  set m := Nat.clog 2 k
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    have hle : k ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (by omega)
    omega
  have hpow_lt : (2 : ℝ) ^ (m - 1) < (k : ℝ) := by
    have hnat : 2 ^ (m - 1) < k := by
      by_contra hge
      push Not at hge
      have hle : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
      omega
    exact_mod_cast hnat
  have hlog_pow : Real.log ((2 : ℝ) ^ (m - 1)) < Real.log (k : ℝ) :=
    Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_pow] at hlog_pow
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm1
  rw [hm_cast] at hlog_pow
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hm_half : ((m : ℝ) - 1) * (1 / 2 : ℝ) ≤ ((m : ℝ) - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left half_le_log_two hm_nn
  rw [slofiNumPhases_def, slofiMaxPhase_def]
  push_cast
  linarith

private lemma choose_le_pow_self (N k : ℕ) : N.choose k ≤ N ^ k := by
  have h1 : N.choose k ≤ N.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  exact h1.trans (Nat.descFactorial_le_pow N k)

private lemma log_T_le_eight_log_N_add {N k T : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hT : 1 ≤ T) :
    Real.log (T : ℝ) ≤ 8 * Real.log (N : ℝ) + (T : ℝ) / (128 * (k : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h128k_pos : (0 : ℝ) < 128 * (k : ℝ) := by positivity
  have hsplit : (T : ℝ) = (128 * (k : ℝ)) * ((T : ℝ) / (128 * (k : ℝ))) := by
    field_simp [h128k_pos.ne']
  have hlog_split :
      Real.log (T : ℝ) = Real.log (128 * (k : ℝ)) + Real.log ((T : ℝ) / (128 * (k : ℝ))) := by
    conv_lhs => rw [hsplit]
    exact Real.log_mul h128k_pos.ne' (div_pos hT_pos h128k_pos).ne'
  have h128_le : (128 * (k : ℝ)) ≤ (N : ℝ) ^ 8 := by
    have h2_7 : (128 : ℕ) ≤ N ^ 7 := by
      calc (128 : ℕ) = 2 ^ 7 := by norm_num
        _ ≤ N ^ 7 := Nat.pow_le_pow_left hN 7
    have hnat : 128 * k ≤ N ^ 8 := by
      calc 128 * k ≤ N ^ 7 * N := Nat.mul_le_mul h2_7 hkN
        _ = N ^ 8 := by ring
    exact_mod_cast hnat
  have hlog1 : Real.log (128 * (k : ℝ)) ≤ 8 * Real.log (N : ℝ) := by
    calc Real.log (128 * (k : ℝ))
        ≤ Real.log ((N : ℝ) ^ 8) := Real.log_le_log h128k_pos h128_le
      _ = 8 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog2 : Real.log ((T : ℝ) / (128 * (k : ℝ))) ≤ (T : ℝ) / (128 * (k : ℝ)) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hT_pos h128k_pos)
    linarith
  linarith

private lemma sixteen_mul_le_of_log_lower {N k T : ℕ} (hN : 2 ≤ N)
    {a : ℝ} (ha : 32 ≤ a) (hT : a * (k : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ)) :
    16 * k ≤ T := by
  have hlogN : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hreal : (16 * k : ℝ) ≤ (T : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : (32 : ℝ) * (k : ℝ) * (1 / 2 : ℝ) ≤ a * (k : ℝ) * Real.log (N : ℝ) := by
      calc (32 : ℝ) * (k : ℝ) * (1 / 2 : ℝ)
          ≤ a * (k : ℝ) * (1 / 2 : ℝ) := by nlinarith
        _ ≤ a * (k : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left hlogN (by positivity)
    linarith
  exact_mod_cast hreal

private lemma ceil_mul_log_ge {N k T : ℕ} {a c : ℝ} (hN : 2 ≤ N) (hac : a ≤ c)
    (hT_eq : T = Nat.ceil (c * (k : ℝ) * Real.log (N : ℝ))) :
    a * (k : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ) := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  rw [hT_eq]
  have h1 : a * (k : ℝ) * Real.log (N : ℝ) ≤ c * (k : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hac (Nat.cast_nonneg k)) hlogN
  exact h1.trans (Nat.le_ceil _)

/-- Exponential domination `exp (-T / 64) ≤ slofiErrorParam N k T` once `T ≥ 1792 * k * log N`. -/
theorem slofi_exp_le_slofiErrorParam {N k T : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hT : 1792 * (k : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ)) :
    Real.exp (-(T : ℝ) / 64) ≤ slofiErrorParam N k T := by
  have h16 : 16 * k ≤ T := sixteen_mul_le_of_log_lower hN (by norm_num) hT
  have hT1 : 1 ≤ T := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast hkN)
  have hlogT := log_T_le_eight_log_N_add hN hk1 hkN hT1
  have hk_logT : (k : ℝ) * Real.log (T : ℝ) ≤ 8 * (k : ℝ) * Real.log (N : ℝ) + (T : ℝ) / 128 := by
    have hmul := mul_le_mul_of_nonneg_left hlogT hk_pos.le
    have hsimp : (k : ℝ) * ((T : ℝ) / (128 * (k : ℝ))) = (T : ℝ) / 128 := by
      field_simp [hk_pos.ne']
    linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h3logk : 3 * Real.log (k : ℝ) ≤ 3 * (k : ℝ) * Real.log (N : ℝ) := by
    have h1 : Real.log (k : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := le_mul_of_one_le_left hlogk_nn hk_ge1
    have h2 : (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlogk_le hk_pos.le
    linarith
  have h2klogk : 2 * (k : ℝ) * Real.log (k : ℝ) ≤ 2 * (k : ℝ) * Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogk_le hk_pos.le
    linarith
  set D : ℝ := (k : ℝ) ^ 3 * ((N : ℝ) * (k : ℝ) ^ 2 * (T : ℝ)) ^ k
  have hD_pos : 0 < D := by positivity
  have hlogD : Real.log D ≤ (T : ℝ) / 64 := by
    have hlogD_eq : Real.log D =
        3 * Real.log (k : ℝ) +
          (k : ℝ) * (Real.log (N : ℝ) + 2 * Real.log (k : ℝ) + Real.log (T : ℝ)) := by
      dsimp [D]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) hT_pos.ne', Real.log_mul hN_pos.ne' (by positivity),
        Real.log_pow]
      push_cast; ring
    rw [hlogD_eq]
    linarith
  have hD_le : D ≤ Real.exp ((T : ℝ) / 64) := by
    rw [← Real.exp_log hD_pos]
    exact Real.exp_le_exp.mpr hlogD
  rw [slofiErrorParam_def]
  have hneg : Real.exp (-(T : ℝ) / 64) = (Real.exp ((T : ℝ) / 64))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg]
  exact inv_anti₀ hD_pos hD_le

private lemma slofi_derand_product_lt_one {N k T : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hT : 2500 * (k : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ)) :
    (4 * (N : ℝ) * (k : ℝ) ^ 2 * (T : ℝ)) ^ k *
        (4 * (k : ℝ) ^ 3 * Real.exp (-(T : ℝ) / 64)) < 1 := by
  have h16 : 16 * k ≤ T := sixteen_mul_le_of_log_lower hN (by norm_num) hT
  have hT1 : 1 ≤ T := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
    linarith
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast hkN)
  have hlog4_le : Real.log (4 : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have h2N : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    push_cast; linarith
  have hlogT := log_T_le_eight_log_N_add hN hk1 hkN hT1
  have hk_logT : (k : ℝ) * Real.log (T : ℝ) ≤ 8 * (k : ℝ) * Real.log (N : ℝ) + (T : ℝ) / 128 := by
    have hmul := mul_le_mul_of_nonneg_left hlogT hk_pos.le
    have hsimp : (k : ℝ) * ((T : ℝ) / (128 * (k : ℝ))) = (T : ℝ) / 128 := by
      field_simp [hk_pos.ne']
    linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h3logk : 3 * Real.log (k : ℝ) ≤ 3 * (k : ℝ) * Real.log (N : ℝ) := by
    have h1 : Real.log (k : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) := le_mul_of_one_le_left hlogk_nn hk_ge1
    have h2 : (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlogk_le hk_pos.le
    linarith
  have h2klogk : 2 * (k : ℝ) * Real.log (k : ℝ) ≤ 2 * (k : ℝ) * Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlogk_le hk_pos.le
    linarith
  have hlog4_k : Real.log (4 : ℝ) ≤ 2 * (k : ℝ) * Real.log (N : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ (k : ℝ) * Real.log (N : ℝ) :=
      le_mul_of_one_le_left hlogN_pos.le hk_ge1
    linarith
  have hk_log4 : (k : ℝ) * Real.log (4 : ℝ) ≤ 2 * (k : ℝ) * Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog4_le hk_pos.le
    linarith
  set M : ℝ := 4 * (k : ℝ) ^ 3 * (4 * (N : ℝ) * (k : ℝ) ^ 2 * (T : ℝ)) ^ k
  have hM_pos : 0 < M := by positivity
  have hlogM_lt : Real.log M < (T : ℝ) / 64 := by
    have hlogM_eq : Real.log M =
        Real.log (4 : ℝ) + 3 * Real.log (k : ℝ) +
          (k : ℝ) * (Real.log (4 : ℝ) + Real.log (N : ℝ) +
            2 * Real.log (k : ℝ) + Real.log (T : ℝ)) := by
      dsimp [M]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) hT_pos.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hN_pos.ne', Real.log_pow]
      push_cast; ring
    have hklogN_pos : 0 < (k : ℝ) * Real.log (N : ℝ) := mul_pos hk_pos hlogN_pos
    rw [hlogM_eq]
    linarith
  have hM_lt : M < Real.exp ((T : ℝ) / 64) := by
    rw [← Real.exp_log hM_pos]
    exact Real.exp_lt_exp.mpr hlogM_lt
  have hmul_eq :
      (4 * (N : ℝ) * (k : ℝ) ^ 2 * (T : ℝ)) ^ k *
          (4 * (k : ℝ) ^ 3 * Real.exp (-(T : ℝ) / 64)) =
        M * (Real.exp ((T : ℝ) / 64))⁻¹ := by
    have hneg : Real.exp (-(T : ℝ) / 64) = (Real.exp ((T : ℝ) / 64))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]; dsimp [M]; ring
  rw [hmul_eq, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  exact hM_lt

/-! ### Conditional bad-segment probability bound -/

/-- Joint probability bound for a bad segment following a good prefix in Protocol `SloFI`:
`Pr(G_ℓ ∧ ¬ 𝒜_ℓ) ≤ exp (-T / 64) * Pr(G_ℓ)` whenever `1 ≤ k`, `16 * k ≤ T`, `W.active.card ≤ k`,
`b₀` starts a block, and `1 ≤ ℓ`. -/
theorem slofi_not_goodSegment_joint_prob_le {N k T b₀ ℓ : ℕ} {W : WakeUpPattern N}
    (hb₀ : b₀ = 0 ∨ b₀ - 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hcard : W.active.card ≤ k) (hk : 1 ≤ k) (hT : 16 * k ≤ T) (hℓ : 1 ≤ ℓ) :
    slofiProb (fun ω ↦ slofiGoodPrefix W k T b₀ ℓ ω ∧ ¬ slofiGoodSegment W k T b₀ ℓ ω) ≤
      Real.exp (-(T : ℝ) / 64) * slofiProb (slofiGoodPrefix W k T b₀ ℓ) := by
  classical
  have hT1 : 1 ≤ T := by omega
  let t : ℕ → ℕ := fun s ↦ b₀ + (ℓ - 1) * T + s
  let A : ℕ → SlofiArray N k T → Prop := fun s ω ↦
    1 / 2 ≤ slofiSigma (slofiSchedule ω) W k T (t s) ∧
      slofiSigma (slofiSchedule ω) W k T (t s) ≤ 2
  let E : ℕ → SlofiArray N k T → Prop := fun s ω ↦
    ∃ v, succeedsAtAck (slofiSchedule ω) W v (t s)
  have ht_mem : ∀ s < T, t s ∈ blockSegment b₀ T ℓ := by
    intro s hs
    rw [mem_blockSegment_iff]
    dsimp [t]
    have hmul : (ℓ - 1) * T + T = ℓ * T := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hℓ]
    omega
  have hstep := prodProb_adapted_le_succ_le_exp
    (p := slofiCoordProb N k T)
    (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c)
    (slofiCoordTime W)
    (M := T) (L₀ := T) (k := k) (p₀ := 1 / 8)
    (by norm_num) (by norm_num)
    (by
      have hT_real : (16 * k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      linarith)
    (G₀ := slofiGoodPrefix W k T b₀ ℓ)
    t A E
    (fun s _ ↦ by dsimp [t]; omega)
    (fun _ ↦ by
      simpa [t] using dependsBefore_slofiGoodPrefix (k := k) (T := T) W b₀ ℓ)
    (fun s _ ↦ by
      rw [dependsBefore_iff]; intro ω₁ ω₂ hlt
      have hσ := (dependsBefore_iff _ _ _).mp
        (dependsBefore_slofiSigma_slofiSchedule (k := k) (T := T) W (t s)) hlt
      exact decide_eq_decide.mpr (by dsimp [A]; rw [hσ]))
    (fun s _ ↦ dependsLe_exists_succeedsAtAck_slofiSchedule W (t s))
    (fun s _ ω hAs ↦ slofi_total_round_success_prob_ge_one_eighth hAs.1 hAs.2)
  have hexp_eq : -(1 / 8 : ℝ) * (T : ℝ) / 8 = -(T : ℝ) / 64 := by ring
  rw [hexp_eq] at hstep
  rw [slofiProb_def, slofiProb_def]
  refine (prodProb_mono (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c)
    fun ω hω ↦ ?_).trans hstep
  rcases hω with ⟨hpref, hnotgood⟩
  refine ⟨hpref, ?_, ?_⟩
  · have hfilt : (Finset.range T).filter (fun s ↦ A s ω) = Finset.range T := by
      rw [Finset.filter_eq_self]
      intro s hs
      have hmem := ht_mem s (Finset.mem_range.mp hs)
      have hle2 : slofiSigma (slofiSchedule ω) W k T (t s) ≤ 2 :=
        slofiSigma_le_two_of_slofiGoodPrefix hb₀ hcard hk hT1 hℓ hpref hmem
      have hge_half : 1 / 2 ≤ slofiSigma (slofiSchedule ω) W k T (t s) := by
        by_contra hlt
        push Not at hlt
        exact hnotgood ((slofiGoodSegment_iff W k T b₀ ℓ ω).mpr ⟨t s, hmem, hlt⟩)
      exact ⟨hge_half, hle2⟩
    rw [hfilt, Finset.card_range]
  · have hinj : Function.Injective t := fun s₁ s₂ h ↦ by dsimp [t] at h; omega
    calc ((Finset.range T).filter fun s ↦ A s ω ∧ E s ω).card
        = (((Finset.range T).filter fun s ↦ A s ω ∧ E s ω).image t).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((blockSegment b₀ T ℓ).filter
            fun r ↦ ∃ v, succeedsAtAck (slofiSchedule ω) W v r).card := by
          refine Finset.card_le_card fun r hr ↦ ?_
          rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
          rcases Finset.mem_filter.mp hs with ⟨hsT, _, hEs⟩
          exact Finset.mem_filter.mpr ⟨ht_mem s (Finset.mem_range.mp hsT), hEs⟩
      _ ≤ W.active.card := card_filter_exists_succeedsAtAck_le (slofiSchedule ω) W _
      _ ≤ k := hcard

/-- Conditional probability bound `Pr(¬ 𝒜_ℓ | ⋂_{i < ℓ} 𝒜_i) ≤ exp (-T / 64)` for any segment
`ℓ ≥ 1` of a block starting at `b₀`. -/
theorem slofi_not_goodSegment_condProb_le_exp {N k T b₀ ℓ : ℕ} {W : WakeUpPattern N}
    (hb₀ : b₀ = 0 ∨ b₀ - 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hcard : W.active.card ≤ k) (hk : 1 ≤ k) (hT : 16 * k ≤ T) (hℓ : 1 ≤ ℓ) :
    slofiCondProb (fun ω ↦ ¬ slofiGoodSegment W k T b₀ ℓ ω) (slofiGoodPrefix W k T b₀ ℓ) ≤
      Real.exp (-(T : ℝ) / 64) := by
  have hjoint := slofi_not_goodSegment_joint_prob_le hb₀ hcard hk hT hℓ
  rw [slofiProb_def, slofiProb_def] at hjoint
  rw [slofiCondProb_def]
  exact condProdProb_le_of_mul_le
    (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c)
    (Real.exp_nonneg _) hjoint

/-- Conditional bad-segment probability bound: for `2 ≤ N`, `1 ≤ k ≤ N`,
`2048 ≤ c`, and `T = ⌈c * k * log N⌉₊`, every segment `ℓ ≥ 1` of any block starting at `b₀`
satisfies `Pr(¬ 𝒜_ℓ | ⋂_{i < ℓ} 𝒜_i) ≤ slofiErrorParam N k T`. -/
theorem slofi_not_goodSegment_condProb_le {N k T b₀ ℓ : ℕ} {c : ℝ} {W : WakeUpPattern N}
    (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hc : 2048 ≤ c)
    (hT_eq : T = Nat.ceil (c * (k : ℝ) * Real.log (N : ℝ)))
    (hb₀ : b₀ = 0 ∨ b₀ - 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hcard : W.active.card ≤ k) (hℓ : 1 ≤ ℓ) :
    slofiCondProb (fun ω ↦ ¬ slofiGoodSegment W k T b₀ ℓ ω) (slofiGoodPrefix W k T b₀ ℓ) ≤
      slofiErrorParam N k T := by
  have hT_ge : 1792 * (k : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ) :=
    ceil_mul_log_ge hN (by linarith) hT_eq
  have h16 : 16 * k ≤ T := sixteen_mul_le_of_log_lower hN (by norm_num) hT_ge
  exact (slofi_not_goodSegment_condProb_le_exp hb₀ hcard hk1 h16 hℓ).trans
    (slofi_exp_le_slofiErrorParam hN hk1 hkN hT_ge)

/-! ### Single-station last-phase failure and block failure bounds -/

/-- If station `v ∈ W.active` has its entire meaningful execution window contained in the first `h`
segments `[b₀, b₀ + h * T)` of a block starting at `b₀`, then the probability that all `h` segments
are good (`slofiGoodPrefix W k T b₀ (h + 1)`) while `v` fails to succeed within `slofiDuration k T`
is at most `(31 / 32) ^ T`. -/
theorem slofi_station_last_phase_failure_prob_le {N k T b₀ h : ℕ} {W : WakeUpPattern N} {v : Fin N}
    (hb₀ : b₀ = 0 ∨ b₀ - 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hcard : W.active.card ≤ k) (hk : 1 ≤ k) (hT : 1 ≤ T) (hv : v ∈ W.active)
    (hwin : stationMeaningfulRounds W (slofiDuration k T) v ⊆ Finset.Ico b₀ (b₀ + h * T)) :
    slofiProb (fun ω ↦ slofiGoodPrefix W k T b₀ (h + 1) ω ∧
        ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) ≤
      (31 / 32 : ℝ) ^ T := by
  classical
  let t : ℕ → ℕ := fun s ↦ W.wakeTime v + slofiMaxPhase k * T + s
  let A : ℕ → SlofiArray N k T → Prop := fun s ω ↦
    v ∈ activeStationsAck (slofiSchedule ω) W (t s) ∧
      slofiSigma (slofiSchedule ω) W k T (t s) ≤ 2
  let E : ℕ → SlofiArray N k T → Prop := fun s ω ↦
    succeedsAtAck (slofiSchedule ω) W v (t s)
  have ht_lr : ∀ s, W.localRound v (t s) = slofiMaxPhase k * T + s + 1 := fun s ↦ by
    dsimp [t]; rw [add_assoc, WakeUpPattern.localRound_add]
  have ht_dur : ∀ s < T, W.localRound v (t s) ≤ slofiDuration k T := by
    intro s hs
    rw [ht_lr s, slofiDuration_def, slofiNumPhases_def, Nat.add_mul, one_mul]
    omega
  have hstep := prodProb_adapted_zero_succ_le_pow
    (p := slofiCoordProb N k T)
    (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c)
    (slofiCoordTime W)
    (M := T) (L₀ := T) (q₀ := 1 / 32)
    (by norm_num) (by norm_num)
    (G₀ := fun _ ↦ True)
    t A E
    (fun s _ ↦ by dsimp [t]; omega)
    (fun _ ↦ dependsBefore_const _ _ _)
    (fun s _ ↦ by
      rw [dependsBefore_iff]; intro ω₁ ω₂ hlt
      have hact := (dependsBefore_iff _ _ _).mp
        (dependsBefore_activeStationsAck_slofiSchedule (k := k) (T := T) W (t s)) hlt
      have hσ := (dependsBefore_iff _ _ _).mp
        (dependsBefore_slofiSigma_slofiSchedule (k := k) (T := T) W (t s)) hlt
      exact decide_eq_decide.mpr (by dsimp [A]; rw [hact, hσ]))
    (fun s _ ↦ dependsLe_succeedsAtAck_slofiSchedule W v (t s))
    (fun s hs ω hAs ↦ le_of_lt (slofi_last_phase_round_success_prob_gt_inv_32
      hAs.1 hAs.2 hk hT (by rw [ht_lr s]; omega) (ht_dur s hs)))
  rw [prodProb_true, mul_one] at hstep
  have h31 : (1 - 1 / 32 : ℝ) = 31 / 32 := by norm_num
  rw [h31] at hstep
  rw [slofiProb_def]
  refine (prodProb_mono (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c)
    fun ω hω ↦ ?_).trans hstep
  rcases hω with ⟨hpref, hfail⟩
  refine ⟨trivial, ?_, ?_⟩
  · have hfilt : (Finset.range T).filter (fun s ↦ A s ω) = Finset.range T := by
      rw [Finset.filter_eq_self]
      intro s hs
      have hsT : s < T := Finset.mem_range.mp hs
      have ht_win : t s ∈ stationMeaningfulRounds W (slofiDuration k T) v := by
        rw [mem_stationMeaningfulRounds_iff_localRound_le]
        exact ⟨by dsimp [t]; omega, ht_dur s hsT⟩
      have ht_ico : t s ∈ Finset.Ico b₀ (b₀ + h * T) := hwin ht_win
      rw [Finset.mem_Ico] at ht_ico
      set ℓ := (t s - b₀) / T + 1
      have hℓ_le : ℓ ≤ h := by
        have hlt : (t s - b₀) / T < h := (Nat.div_lt_iff_lt_mul hT).mpr (by omega)
        omega
      have ht_seg : t s ∈ blockSegment b₀ T ℓ := by
        rw [mem_blockSegment_iff]
        have hdiv := Nat.div_add_mod (t s - b₀) T
        have hmod := Nat.mod_lt (t s - b₀) hT
        have hsub : (ℓ - 1) * T = T * ((t s - b₀) / T) := by dsimp [ℓ]; ring
        have hmul : ℓ * T = T * ((t s - b₀) / T) + T := by dsimp [ℓ]; ring
        omega
      have hpref_ℓ : slofiGoodPrefix W k T b₀ ℓ ω :=
        (slofiGoodPrefix_iff W k T b₀ ℓ ω).mpr fun i hi ↦
          (slofiGoodPrefix_iff W k T b₀ (h + 1) ω).mp hpref i
            (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, by
              have := (Finset.mem_Ico.mp hi).2; omega⟩)
      have hℓ1 : 1 ≤ ℓ := Nat.succ_pos _
      have hσ_le : slofiSigma (slofiSchedule ω) W k T (t s) ≤ 2 :=
        slofiSigma_le_two_of_slofiGoodPrefix hb₀ hcard hk hT hℓ1 hpref_ℓ ht_seg
      have hv_act : v ∈ activeStationsAck (slofiSchedule ω) W (t s) := by
        rw [mem_activeStationsAck_iff, isActiveAck_iff]
        refine ⟨hv, by dsimp [t]; omega, fun hmem ↦ hfail ?_⟩
        rcases (mem_succeededBeforeAck_iff _ _ _ _).mp hmem with ⟨t', ht', hs'⟩
        have hwt' : W.wakeTime v ≤ t' :=
          ((transmitsAck_iff _ _ _ _).mp ((succeedsAtAck_iff _ _ _ _).mp hs').1).1.2.1
        have hlr' : W.localRound v t' ≤ slofiDuration k T := by
          have hlr_ts := ht_dur s hsT
          rw [WakeUpPattern.localRound_def] at hlr_ts ⊢; omega
        exact (succeedsWithinAck_iff _ _ _ _).mpr ⟨t', hwt', hlr', hs'⟩
      exact ⟨hv_act, hσ_le⟩
    rw [hfilt, Finset.card_range]
  · intro s hs _ hsucc
    exact hfail ((succeedsWithinAck_iff _ _ _ _).mpr ⟨t s, by dsimp [t]; omega, ht_dur s hs, hsucc⟩)

/-- Telescoping union bound for the complement of `slofiGoodPrefix W k T b₀ (h + 1)`. -/
theorem slofi_not_goodPrefix_prob_le_sum {N k T b₀ h : ℕ} (W : WakeUpPattern N) :
    slofiProb (fun ω ↦ ¬ slofiGoodPrefix W k T b₀ (h + 1) ω) ≤
      ∑ ℓ ∈ Finset.Icc 1 h,
        slofiProb (fun ω ↦ slofiGoodPrefix W k T b₀ ℓ ω ∧ ¬ slofiGoodSegment W k T b₀ ℓ ω) := by
  classical
  have hmono :
      slofiProb (fun ω ↦ ¬ slofiGoodPrefix W k T b₀ (h + 1) ω) ≤
        prodProb (slofiCoordProb N k T)
          (fun ω ↦ ∃ ℓ ∈ Finset.Icc 1 h,
            slofiGoodPrefix W k T b₀ ℓ ω ∧ ¬ slofiGoodSegment W k T b₀ ℓ ω) := by
    rw [slofiProb_def]
    refine prodProb_mono (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c)
      fun ω hnot ↦ ?_
    rw [slofiGoodPrefix_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨i₀, hi₀, hnot₀⟩
    let S := (Finset.Icc 1 h).filter fun i ↦ ¬ slofiGoodSegment W k T b₀ i ω
    have hne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi₀).1, by
        have := (Finset.mem_Ico.mp hi₀).2; omega⟩, hnot₀⟩⟩
    let ℓ := S.min' hne
    have hℓS : ℓ ∈ S := Finset.min'_mem S hne
    rcases Finset.mem_filter.mp hℓS with ⟨hℓ_Icc, hℓ_not⟩
    refine ⟨ℓ, hℓ_Icc, ?_, hℓ_not⟩
    rw [slofiGoodPrefix_iff]
    intro j hj
    rw [Finset.mem_Ico] at hj
    by_contra hj_not
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hj.1, by have := (Finset.mem_Icc.mp hℓ_Icc).2; omega⟩, hj_not⟩
    have hle : ℓ ≤ j := Finset.min'_le S j hjS
    omega
  refine hmono.trans ?_
  calc prodProb (slofiCoordProb N k T)
        (fun ω ↦ ∃ ℓ ∈ Finset.Icc 1 h,
          slofiGoodPrefix W k T b₀ ℓ ω ∧ ¬ slofiGoodSegment W k T b₀ ℓ ω)
      ≤ ∑ ℓ ∈ Finset.Icc 1 h, prodProb (slofiCoordProb N k T)
          (fun ω ↦ slofiGoodPrefix W k T b₀ ℓ ω ∧ ¬ slofiGoodSegment W k T b₀ ℓ ω) :=
        prodProb_exists_finset_le (fun c ↦ slofiCoordProb_nonneg c)
          (fun c ↦ slofiCoordProb_le_one c) (Finset.Icc 1 h) _
    _ = ∑ ℓ ∈ Finset.Icc 1 h,
          slofiProb (fun ω ↦ slofiGoodPrefix W k T b₀ ℓ ω ∧ ¬ slofiGoodSegment W k T b₀ ℓ ω) := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [slofiProb_def]

/-- General all-`k` block failure bound: for any maximal block `[b₀, b₁]` covered by `h` segments
of length `T`, the probability that some station waking up in `[b₀, b₁]` fails to succeed within
`slofiDuration k T` is at most `(k + h) * exp (-T / 64)`. -/
theorem slofi_block_failure_prob_le_exp {N k T b₀ b₁ h : ℕ} {W : WakeUpPattern N}
    (hb₀ : b₀ = 0 ∨ b₀ - 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hb₁ : b₁ + 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hbb : b₀ ≤ b₁) (hlen : b₁ - b₀ + 1 ≤ h * T)
    (hcard : W.active.card ≤ k) (hk : 1 ≤ k) (hT : 16 * k ≤ T) :
    slofiProb (fun ω : SlofiArray N k T ↦
        ∃ v ∈ W.active.filter (fun v ↦ b₀ ≤ W.wakeTime v ∧ W.wakeTime v ≤ b₁),
          ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) ≤
      ((k : ℝ) + (h : ℝ)) * Real.exp (-(T : ℝ) / 64) := by
  classical
  have hT1 : 1 ≤ T := by omega
  let V_B := W.active.filter fun v ↦ b₀ ≤ W.wakeTime v ∧ W.wakeTime v ≤ b₁
  have hstep1 :
      slofiProb (fun ω : SlofiArray N k T ↦ ∃ v ∈ V_B,
          ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) ≤
        prodProb (slofiCoordProb N k T)
          (fun ω ↦ (∃ v ∈ V_B, slofiGoodPrefix W k T b₀ (h + 1) ω ∧
            ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) ∨
            ¬ slofiGoodPrefix W k T b₀ (h + 1) ω) := by
    rw [slofiProb_def]
    refine prodProb_mono (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c)
      fun ω ⟨v, hv, hfail⟩ ↦ ?_
    by_cases hpref : slofiGoodPrefix W k T b₀ (h + 1) ω
    · exact Or.inl ⟨v, hv, hpref, hfail⟩
    · exact Or.inr hpref
  have hstep2 := hstep1.trans
    (prodProb_or_le (instE := inferInstance) (instF := inferInstance)
      (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c) _ _)
  have hpart1 :
      prodProb (slofiCoordProb N k T)
        (fun ω ↦ ∃ v ∈ V_B, slofiGoodPrefix W k T b₀ (h + 1) ω ∧
          ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) ≤
        (k : ℝ) * Real.exp (-(T : ℝ) / 64) := by
    have hsum_le :
        (∑ v ∈ V_B, prodProb (slofiCoordProb N k T)
          (fun ω ↦ slofiGoodPrefix W k T b₀ (h + 1) ω ∧
            ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T))) ≤
          ∑ _v ∈ V_B, Real.exp (-(T : ℝ) / 64) := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rcases Finset.mem_filter.mp hv with ⟨hvA, ha, hb⟩
      have hwin : stationMeaningfulRounds W (slofiDuration k T) v ⊆ Finset.Ico b₀ (b₀ + h * T) :=
        (slofi_stationMeaningfulRounds_subset_Icc hvA ha hb hb₁).trans fun t ht ↦ by
          rw [Finset.mem_Icc] at ht; rw [Finset.mem_Ico]; omega
      have hbd := slofi_station_last_phase_failure_prob_le hb₀ hcard hk hT1 hvA hwin
      rw [slofiProb_def] at hbd
      exact ((prodProb_congr _ fun _ ↦ Iff.rfl).le.trans hbd).trans (pow_31_div_32_le_exp T)
    have hcard_VB : (V_B.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hcard
    calc prodProb (slofiCoordProb N k T)
          (fun ω ↦ ∃ v ∈ V_B, slofiGoodPrefix W k T b₀ (h + 1) ω ∧
            ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T))
        ≤ ∑ v ∈ V_B, prodProb (slofiCoordProb N k T)
            (fun ω ↦ slofiGoodPrefix W k T b₀ (h + 1) ω ∧
              ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) :=
          prodProb_exists_finset_le (fun c ↦ slofiCoordProb_nonneg c)
            (fun c ↦ slofiCoordProb_le_one c) V_B _
      _ ≤ ∑ _v ∈ V_B, Real.exp (-(T : ℝ) / 64) := hsum_le
      _ = (V_B.card : ℝ) * Real.exp (-(T : ℝ) / 64) := by simp
      _ ≤ (k : ℝ) * Real.exp (-(T : ℝ) / 64) :=
          mul_le_mul_of_nonneg_right hcard_VB (Real.exp_nonneg _)
  have hpart2 :
      prodProb (slofiCoordProb N k T) (fun ω ↦ ¬ slofiGoodPrefix W k T b₀ (h + 1) ω) ≤
        (h : ℝ) * Real.exp (-(T : ℝ) / 64) := by
    have htel := slofi_not_goodPrefix_prob_le_sum (k := k) (T := T) (b₀ := b₀) (h := h) W
    rw [slofiProb_def] at htel
    have hterm :
        (∑ ℓ ∈ Finset.Icc 1 h,
          slofiProb (fun ω ↦ slofiGoodPrefix W k T b₀ ℓ ω ∧ ¬ slofiGoodSegment W k T b₀ ℓ ω)) ≤
          ∑ _ℓ ∈ Finset.Icc 1 h, Real.exp (-(T : ℝ) / 64) := by
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hjoint := slofi_not_goodSegment_joint_prob_le hb₀ hcard hk hT hℓ1
      have hle1 : slofiProb (slofiGoodPrefix W k T b₀ ℓ) ≤ 1 := by
        rw [slofiProb_def]
        exact prodProb_le_one (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c) _
      calc _ ≤ Real.exp (-(T : ℝ) / 64) * slofiProb (slofiGoodPrefix W k T b₀ ℓ) := hjoint
        _ ≤ Real.exp (-(T : ℝ) / 64) * 1 :=
            mul_le_mul_of_nonneg_left hle1 (Real.exp_nonneg _)
        _ = Real.exp (-(T : ℝ) / 64) := mul_one _
    calc _ ≤ _ := (prodProb_congr _ fun _ ↦ Iff.rfl).le.trans htel
      _ ≤ ∑ _ℓ ∈ Finset.Icc 1 h, Real.exp (-(T : ℝ) / 64) := hterm
      _ = ((Finset.Icc 1 h).card : ℝ) * Real.exp (-(T : ℝ) / 64) := by simp
      _ = (h : ℝ) * Real.exp (-(T : ℝ) / 64) := by simp [Nat.card_Icc]
  have hcombine := hstep2.trans (add_le_add hpart1 hpart2)
  linarith

/-- Fixed-block failure probability bound: for `2 ≤ N`, `11 ≤ k ≤ N`,
`2048 ≤ c`, and `T = ⌈c * k * log N⌉₊`, the probability that some station active in a maximal
block `[b₀, b₁]` of length at most `k * slofiDuration k T` fails to transmit successfully within
`slofiDuration k T` is strictly smaller than `k^2 * slofiErrorParam N k T`. -/
theorem slofi_block_failure_prob_lt {N k T b₀ b₁ : ℕ} {c : ℝ} {W : WakeUpPattern N}
    (hN : 2 ≤ N) (hk11 : 11 ≤ k) (hkN : k ≤ N) (hc : 2048 ≤ c)
    (hT_eq : T = Nat.ceil (c * (k : ℝ) * Real.log (N : ℝ)))
    (hb₀ : b₀ = 0 ∨ b₀ - 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hb₁ : b₁ + 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hbb : b₀ ≤ b₁) (hlen : b₁ - b₀ + 1 ≤ k * slofiDuration k T)
    (hcard : W.active.card ≤ k) :
    slofiProb (fun ω : SlofiArray N k T ↦
        ∃ v ∈ W.active.filter (fun v ↦ b₀ ≤ W.wakeTime v ∧ W.wakeTime v ≤ b₁),
          ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) <
      (k : ℝ) ^ 2 * slofiErrorParam N k T := by
  have hk1 : 1 ≤ k := by omega
  have hT_ge : 1792 * (k : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ) :=
    ceil_mul_log_ge hN (by linarith) hT_eq
  have h16 : 16 * k ≤ T := sixteen_mul_le_of_log_lower hN (by norm_num) hT_ge
  have hT1 : 1 ≤ T := by omega
  have hlen' : b₁ - b₀ + 1 ≤ (k * slofiNumPhases k) * T := by
    rwa [slofiDuration_def, ← mul_assoc] at hlen
  have hblk := slofi_block_failure_prob_le_exp hb₀ hb₁ hbb hlen' hcard hk1 h16
  have hexp := slofi_exp_le_slofiErrorParam hN hk1 hkN hT_ge
  have hP_pos : 0 < slofiErrorParam N k T := slofiErrorParam_pos (by omega) hk1 hT1
  have hlt_coeff : (k : ℝ) + ((k * slofiNumPhases k : ℕ) : ℝ) < (k : ℝ) ^ 2 := by
    exact_mod_cast slofi_k_add_segments_lt_sq hk11
  calc _ ≤ ((k : ℝ) + ((k * slofiNumPhases k : ℕ) : ℝ)) * Real.exp (-(T : ℝ) / 64) := hblk
    _ ≤ ((k : ℝ) + ((k * slofiNumPhases k : ℕ) : ℝ)) * slofiErrorParam N k T :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ < (k : ℝ) ^ 2 * slofiErrorParam N k T :=
        mul_lt_mul_of_pos_right hlt_coeff hP_pos

/-! ### Randomized latency guarantee -/

private lemma slofi_not_resolvesWithinAck_prob_le_block_sum {N k T : ℕ} {W : WakeUpPattern N}
    {B : Finset (ℕ × ℕ)} (hT1 : 1 ≤ T)
    (hB_union : B.biUnion (fun p ↦ Finset.Icc p.1 p.2) = meaningfulRounds W (slofiDuration k T)) :
    slofiProb (fun ω : SlofiArray N k T ↦
        ¬ resolvesWithinAck (slofiSchedule ω) W (slofiDuration k T)) ≤
      ∑ p ∈ B, slofiProb (fun ω : SlofiArray N k T ↦
        ∃ v ∈ W.active.filter (fun v ↦ p.1 ≤ W.wakeTime v ∧ W.wakeTime v ≤ p.2),
          ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) := by
  classical
  have hsub :
      slofiProb (fun ω : SlofiArray N k T ↦
          ¬ resolvesWithinAck (slofiSchedule ω) W (slofiDuration k T)) ≤
        prodProb (slofiCoordProb N k T)
          (fun ω ↦ ∃ p ∈ B,
            ∃ v ∈ W.active.filter (fun v ↦ p.1 ≤ W.wakeTime v ∧ W.wakeTime v ≤ p.2),
              ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) := by
    rw [slofiProb_def]
    refine prodProb_mono (fun c ↦ slofiCoordProb_nonneg c) (fun c ↦ slofiCoordProb_le_one c)
      fun ω hnot ↦ ?_
    rw [resolvesWithinAck_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨v, hv, hfail⟩
    have hwt_mem : W.wakeTime v ∈ meaningfulRounds W (slofiDuration k T) := by
      refine stationMeaningfulRounds_subset_meaningfulRounds W _ hv ?_
      rw [mem_stationMeaningfulRounds_iff]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right (slofiDuration_pos k hT1)⟩
    rw [← hB_union, Finset.mem_biUnion] at hwt_mem
    rcases hwt_mem with ⟨p, hpB, hp_Icc⟩
    rw [Finset.mem_Icc] at hp_Icc
    exact ⟨p, hpB, v, Finset.mem_filter.mpr ⟨hv, hp_Icc⟩, hfail⟩
  refine hsub.trans ?_
  calc prodProb (slofiCoordProb N k T)
        (fun ω ↦ ∃ p ∈ B,
          ∃ v ∈ W.active.filter (fun v ↦ p.1 ≤ W.wakeTime v ∧ W.wakeTime v ≤ p.2),
            ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T))
      ≤ ∑ p ∈ B, prodProb (slofiCoordProb N k T)
          (fun ω ↦ ∃ v ∈ W.active.filter (fun v ↦ p.1 ≤ W.wakeTime v ∧ W.wakeTime v ≤ p.2),
            ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) :=
        prodProb_exists_finset_le (fun c ↦ slofiCoordProb_nonneg c)
          (fun c ↦ slofiCoordProb_le_one c) B _
    _ = ∑ p ∈ B, slofiProb (fun ω : SlofiArray N k T ↦
          ∃ v ∈ W.active.filter (fun v ↦ p.1 ≤ W.wakeTime v ∧ W.wakeTime v ≤ p.2),
            ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [slofiProb_def]

/-- General all-`k` randomized failure probability bound for Protocol `SloFI`: for any wake-up
pattern `W` with `W.active.card ≤ k`, `1 ≤ k`, and `16 * k ≤ T`,
`Pr(¬ resolvesWithinAck (slofiSchedule ω) W (slofiDuration k T)) ≤ 4 * k^3 * exp (-T / 64)`. -/
theorem slofi_random_failure_prob_le_exp {N k T : ℕ} {W : WakeUpPattern N}
    (hcard : W.active.card ≤ k) (hk : 1 ≤ k) (hT : 16 * k ≤ T) :
    slofiProb (fun ω : SlofiArray N k T ↦
        ¬ resolvesWithinAck (slofiSchedule ω) W (slofiDuration k T)) ≤
      4 * (k : ℝ) ^ 3 * Real.exp (-(T : ℝ) / 64) := by
  have hT1 : 1 ≤ T := by omega
  rcases slofi_exists_block_partition W k T hcard with ⟨B, hB_card, hB_props, _, hB_union⟩
  have hunion := slofi_not_resolvesWithinAck_prob_le_block_sum hT1 hB_union
  have hsum :
      (∑ p ∈ B, slofiProb (fun ω : SlofiArray N k T ↦
        ∃ v ∈ W.active.filter (fun v ↦ p.1 ≤ W.wakeTime v ∧ W.wakeTime v ≤ p.2),
          ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T))) ≤
        ∑ _p ∈ B, ((k : ℝ) + ((k * slofiNumPhases k : ℕ) : ℝ)) * Real.exp (-(T : ℝ) / 64) := by
    refine Finset.sum_le_sum fun p hpB ↦ ?_
    rcases hB_props p hpB with ⟨h1, h2, h3, h4⟩
    have hlen' : p.2 - p.1 + 1 ≤ (k * slofiNumPhases k) * T := by
      rwa [slofiDuration_def, ← mul_assoc] at h2
    exact slofi_block_failure_prob_le_exp h3 h4 h1 hlen' hcard hk hT
  have hB_card_real : (B.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hB_card
  have hcoeff : (k : ℝ) + ((k * slofiNumPhases k : ℕ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
    have hnat : k + k * slofiNumPhases k ≤ 4 * k ^ 2 := by
      have hph := slofiNumPhases_le_three_mul hk
      have h1 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right k hk
      have h2 : k * slofiNumPhases k ≤ k * (3 * k) := Nat.mul_le_mul_left k hph
      have h3 : k * (3 * k) = 3 * k ^ 2 := by ring
      omega
    exact_mod_cast hnat
  calc _ ≤ _ := hunion
    _ ≤ ∑ _p ∈ B, ((k : ℝ) + ((k * slofiNumPhases k : ℕ) : ℝ)) * Real.exp (-(T : ℝ) / 64) := hsum
    _ = (B.card : ℝ) * (((k : ℝ) + ((k * slofiNumPhases k : ℕ) : ℝ)) * Real.exp (-(T : ℝ) / 64)) :=
        by simp
    _ ≤ (k : ℝ) * (((k : ℝ) + ((k * slofiNumPhases k : ℕ) : ℝ)) * Real.exp (-(T : ℝ) / 64)) :=
        mul_le_mul_of_nonneg_right hB_card_real (by positivity)
    _ ≤ (k : ℝ) * ((4 * (k : ℝ) ^ 2) * Real.exp (-(T : ℝ) / 64)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _))
          (Nat.cast_nonneg k)
    _ = 4 * (k : ℝ) ^ 3 * Real.exp (-(T : ℝ) / 64) := by ring

/-- Randomized latency guarantee: for `2 ≤ N`, `11 ≤ k ≤ N`,
`2048 ≤ c`, and `T = ⌈c * k * log N⌉₊`, Protocol `SloFI` with a random schedule resolves any
wake-up pattern `W` of at most `k` active stations within `slofiDuration k T` rounds with
probability strictly larger than `1 - k^3 * slofiErrorParam N k T`. -/
theorem slofi_random_latency_prob_gt {N k T : ℕ} {c : ℝ} {W : WakeUpPattern N}
    (hN : 2 ≤ N) (hk11 : 11 ≤ k) (hkN : k ≤ N) (hc : 2048 ≤ c)
    (hT_eq : T = Nat.ceil (c * (k : ℝ) * Real.log (N : ℝ)))
    (hcard : W.active.card ≤ k) :
    1 - (k : ℝ) ^ 3 * slofiErrorParam N k T <
      slofiProb (fun ω : SlofiArray N k T ↦
        resolvesWithinAck (slofiSchedule ω) W (slofiDuration k T)) := by
  have hk1 : 1 ≤ k := by omega
  have hT_ge : 1792 * (k : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ) :=
    ceil_mul_log_ge hN (by linarith) hT_eq
  have h16 : 16 * k ≤ T := sixteen_mul_le_of_log_lower hN (by norm_num) hT_ge
  have hT1 : 1 ≤ T := by omega
  rcases slofi_exists_block_partition W k T hcard with ⟨B, hB_card, hB_props, _, hB_union⟩
  have hfail_lt :
      slofiProb (fun ω : SlofiArray N k T ↦
          ¬ resolvesWithinAck (slofiSchedule ω) W (slofiDuration k T)) <
        (k : ℝ) ^ 3 * slofiErrorParam N k T := by
    have hunion := slofi_not_resolvesWithinAck_prob_le_block_sum hT1 hB_union
    by_cases hBne : B.Nonempty
    · have hsum_lt :
          (∑ p ∈ B, slofiProb (fun ω : SlofiArray N k T ↦
            ∃ v ∈ W.active.filter (fun v ↦ p.1 ≤ W.wakeTime v ∧ W.wakeTime v ≤ p.2),
              ¬ succeedsWithinAck (slofiSchedule ω) W v (slofiDuration k T))) <
            ∑ _p ∈ B, (k : ℝ) ^ 2 * slofiErrorParam N k T := by
        refine Finset.sum_lt_sum_of_nonempty hBne fun p hpB ↦ ?_
        rcases hB_props p hpB with ⟨h1, h2, h3, h4⟩
        exact slofi_block_failure_prob_lt hN hk11 hkN hc hT_eq h3 h4 h1 h2 hcard
      have hB_le : (B.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hB_card
      calc _ ≤ _ := hunion
        _ < ∑ _p ∈ B, (k : ℝ) ^ 2 * slofiErrorParam N k T := hsum_lt
        _ = (B.card : ℝ) * ((k : ℝ) ^ 2 * slofiErrorParam N k T) := by simp
        _ ≤ (k : ℝ) * ((k : ℝ) ^ 2 * slofiErrorParam N k T) :=
            mul_le_mul_of_nonneg_right hB_le
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 2) (slofiErrorParam_nonneg N k T))
        _ = (k : ℝ) ^ 3 * slofiErrorParam N k T := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      rw [hBne, Finset.sum_empty] at hunion
      have hP_pos : 0 < slofiErrorParam N k T := slofiErrorParam_pos (by omega) hk1 hT1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      exact hunion.trans_lt (by positivity)
  have hnot_eq :
      slofiProb (fun ω : SlofiArray N k T ↦
          ¬ resolvesWithinAck (slofiSchedule ω) W (slofiDuration k T)) =
        1 - slofiProb (fun ω : SlofiArray N k T ↦
          resolvesWithinAck (slofiSchedule ω) W (slofiDuration k T)) := by
    rw [slofiProb_def, slofiProb_def]
    exact prodProb_not (slofiCoordProb N k T) _
  linarith

/-! ### Derandomization, deterministic latency bound, and channel utilization -/

/-- Explicit asymptotic upper bound on `slofiDuration k T` when
`T = ⌈c * k * log N⌉₊` (`2 ≤ N`, `2 ≤ k`, `2 ≤ c`). -/
theorem slofiDuration_le_mul_log {N k T : ℕ} {c : ℝ}
    (hN : 2 ≤ N) (hk : 2 ≤ k) (hc : 2 ≤ c)
    (hT_eq : T = Nat.ceil (c * (k : ℝ) * Real.log (N : ℝ))) :
    (slofiDuration k T : ℝ) ≤ (20 * c) * (k : ℝ) * Real.log (k : ℝ) * Real.log (N : ℝ) := by
  have hlogN : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcklog_ge1 : (1 : ℝ) ≤ c * (k : ℝ) * Real.log (N : ℝ) := by
    have h1 : (2 : ℝ) * (2 : ℝ) * (1 / 2 : ℝ) ≤ c * (k : ℝ) * Real.log (N : ℝ) := by
      have hc2 : (2 : ℝ) * (2 : ℝ) ≤ c * (k : ℝ) := by nlinarith
      exact (mul_le_mul_of_nonneg_right hc2 (by norm_num)).trans
        (mul_le_mul_of_nonneg_left hlogN (by positivity))
    linarith
  have hT_le : (T : ℝ) ≤ 2 * c * (k : ℝ) * Real.log (N : ℝ) := by
    rw [hT_eq]
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ c * (k : ℝ) * Real.log (N : ℝ))
    linarith
  have hph := slofiNumPhases_le_ten_mul_log hk
  rw [slofiDuration_def, Nat.cast_mul]
  calc (slofiNumPhases k : ℝ) * (T : ℝ)
      ≤ (10 * Real.log (k : ℝ)) * (2 * c * (k : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul hph hT_le (Nat.cast_nonneg T) (by
          have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
          positivity)
    _ = (20 * c) * (k : ℝ) * Real.log (k : ℝ) * Real.log (N : ℝ) := by ring

/-- Parameterized deterministic existence theorem for Protocol `SloFI`: for any constant
`c ≥ 2500`, `2 ≤ N`, and `1 ≤ k ≤ N`, with `T = ⌈c * k * log N⌉₊`, there exists a deterministic
schedule array `R : SlofiArray N k T` such that `slofiSchedule R` solves contention resolution for
at most `k` stations within latency `slofiDuration k T` in the acknowledgment setting. -/
theorem exists_slofi_schedule_known_contention_ack_of_const {N k : ℕ} {c : ℝ}
    (hc : 2500 ≤ c) (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    let T := Nat.ceil (c * (k : ℝ) * Real.log (N : ℝ))
    ∃ R : SlofiArray N k T,
      IsContentionResolutionAck (slofiSchedule R) k (slofiDuration k T) := by
  classical
  intro T
  have hT_ge : 2500 * (k : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ) :=
    ceil_mul_log_ge hN hc (rfl : T = _)
  have h16 : 16 * k ≤ T := sixteen_mul_le_of_log_lower hN (by norm_num) hT_ge
  have hT1 : 1 ≤ T := by omega
  let D := slofiDuration k T
  have hD_pos : 0 < D := slofiDuration_pos k hT1
  let M := k * D
  let C := canonicalWakeUpPatterns N k M
  have hcard_C : (C.card : ℝ) ≤ (4 * (N : ℝ) * (k : ℝ) ^ 2 * (T : ℝ)) ^ k := by
    have hnat1 : C.card ≤ N.choose k * (M + 1) ^ k := card_canonicalWakeUpPatterns_le hkN
    have hnat2 : N.choose k ≤ N ^ k := choose_le_pow_self N k
    have hM_le : M + 1 ≤ 4 * k ^ 2 * T := by
      have hph := slofiNumPhases_le_three_mul hk1
      have hD_le : D ≤ 3 * k * T := by
        dsimp [D]; rw [slofiDuration_def]; exact Nat.mul_le_mul_right T hph
      have hM_le' : M ≤ 3 * k ^ 2 * T := by
        calc M = k * D := rfl
          _ ≤ k * (3 * k * T) := Nat.mul_le_mul_left k hD_le
          _ = 3 * k ^ 2 * T := by ring
      have hk2T : 1 ≤ k ^ 2 * T := by
        have hk2 : 1 ≤ k ^ 2 := by rw [sq]; exact Nat.mul_pos hk1 hk1
        exact Nat.mul_pos hk2 hT1
      have h4eq : 4 * k ^ 2 * T = 3 * k ^ 2 * T + k ^ 2 * T := by ring
      omega
    have hnat : C.card ≤ (4 * N * k ^ 2 * T) ^ k := by
      calc C.card ≤ N.choose k * (M + 1) ^ k := hnat1
        _ ≤ N ^ k * (4 * k ^ 2 * T) ^ k :=
            Nat.mul_le_mul hnat2 (Nat.pow_le_pow_left hM_le k)
        _ = (4 * N * k ^ 2 * T) ^ k := by rw [← mul_pow]; ring_nf
    exact_mod_cast hnat
  have hbad_lt :
      prodProb (slofiCoordProb N k T)
        (fun ω ↦ ¬ ∀ W ∈ C, resolvesWithinAck (slofiSchedule ω) W D) < 1 := by
    have hrew :
        prodProb (slofiCoordProb N k T)
          (fun ω ↦ ¬ ∀ W ∈ C, resolvesWithinAck (slofiSchedule ω) W D) =
          prodProb (slofiCoordProb N k T)
            (fun ω ↦ ∃ W ∈ C, ¬ resolvesWithinAck (slofiSchedule ω) W D) :=
      prodProb_congr _ fun ω ↦ by push Not; rfl
    rw [hrew]
    calc prodProb (slofiCoordProb N k T)
          (fun ω ↦ ∃ W ∈ C, ¬ resolvesWithinAck (slofiSchedule ω) W D)
        ≤ ∑ W ∈ C, prodProb (slofiCoordProb N k T)
            (fun ω ↦ ¬ resolvesWithinAck (slofiSchedule ω) W D) :=
          prodProb_exists_finset_le (fun x ↦ slofiCoordProb_nonneg x)
            (fun x ↦ slofiCoordProb_le_one x) C _
      _ ≤ ∑ _W ∈ C, 4 * (k : ℝ) ^ 3 * Real.exp (-(T : ℝ) / 64) := by
          refine Finset.sum_le_sum fun W hW ↦ ?_
          have hWk : W.active.card ≤ k := ((mem_canonicalWakeUpPatterns_iff W).mp hW).1
          have hbd := slofi_random_failure_prob_le_exp hWk hk1 h16
          rw [slofiProb_def] at hbd
          exact (prodProb_congr _ fun _ ↦ Iff.rfl).le.trans hbd
      _ = (C.card : ℝ) * (4 * (k : ℝ) ^ 3 * Real.exp (-(T : ℝ) / 64)) := by simp
      _ ≤ (4 * (N : ℝ) * (k : ℝ) ^ 2 * (T : ℝ)) ^ k *
            (4 * (k : ℝ) ^ 3 * Real.exp (-(T : ℝ) / 64)) :=
          mul_le_mul_of_nonneg_right hcard_C (by positivity)
      _ < 1 := slofi_derand_product_lt_one hN hk1 hkN hT_ge
  rcases exists_of_prodProb_lt_one (slofiCoordProb N k T)
    (fun ω ↦ ∀ W ∈ C, resolvesWithinAck (slofiSchedule ω) W D) hbad_lt with ⟨R, hR⟩
  refine ⟨R, (isContentionResolutionAck_iff _ _ _).mpr fun W hWk ↦ ?_⟩
  have hM_gt : (k - 1) * D < M := by
    dsimp [M]
    have h1 : (k - 1) * D + D = k * D := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
    omega
  rcases exists_mem_canonicalWakeUpPatterns_equiv W hWk hM_gt with ⟨W', hW'C, hact, hequiv⟩
  rw [resolvesWithinAck_iff]
  intro v hv
  have hv' : v ∈ W'.active := hact.symm ▸ hv
  have hsucc' : succeedsWithinAck (slofiSchedule R) W' v D :=
    (resolvesWithinAck_iff _ _ _).mp (hR W' hW'C) v hv'
  exact (hequiv (slofiSchedule R) (hasDuration_slofiSchedule R) v hv D).2.mp hsucc'

/-- Deterministic contention resolution for known contention size:
there exist universal constants `c, C > 0` such that for all `2 ≤ N` and `1 ≤ k ≤ N`, with
`T = ⌈c * k * log N⌉₊`, there is a deterministic `SloFI` schedule `slofiSchedule R` resolving any
wake-up pattern of at most `k` active stations within `slofiDuration k T` rounds in the
acknowledgment setting, where `slofiDuration k T ≤ C * k * log k * log N` for `2 ≤ k`. -/
theorem exists_slofi_schedule_known_contention_ack :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N k : ℕ, 2 ≤ N → 1 ≤ k → k ≤ N →
        let T := Nat.ceil (c * (k : ℝ) * Real.log (N : ℝ))
        ∃ R : SlofiArray N k T,
          IsContentionResolutionAck (slofiSchedule R) k (slofiDuration k T) ∧
            (2 ≤ k →
              (slofiDuration k T : ℝ) ≤ C * (k : ℝ) * Real.log (k : ℝ) * Real.log (N : ℝ)) := by
  refine ⟨4096, 81920, by norm_num, by norm_num, fun N k hN hk1 hkN ↦ ?_⟩
  intro T
  rcases exists_slofi_schedule_known_contention_ack_of_const (c := 4096) (by norm_num) hN hk1 hkN
    with ⟨R, hR⟩
  refine ⟨R, hR, fun hk2 ↦ ?_⟩
  have hdur := slofiDuration_le_mul_log (c := 4096) hN hk2 (by norm_num) (rfl : T = _)
  linarith

/-- Channel utilization lower bound for known contention size:
there exist universal constants `c, c_util > 0` such that for all `2 ≤ N` and `2 ≤ k ≤ N`, with
`T = ⌈c * k * log N⌉₊`, there is a deterministic `SloFI` schedule solving contention resolution
within `slofiDuration k T` rounds in the acknowledgment setting and achieving channel utilization
at least `c_util / (log k * log N)`. -/
theorem exists_slofi_schedule_channelUtilization_ge :
    ∃ c c_util : ℝ, 0 < c ∧ 0 < c_util ∧
      ∀ N k : ℕ, 2 ≤ N → 2 ≤ k → k ≤ N →
        let T := Nat.ceil (c * (k : ℝ) * Real.log (N : ℝ))
        ∃ R : SlofiArray N k T,
          IsContentionResolutionAck (slofiSchedule R) k (slofiDuration k T) ∧
            c_util / (Real.log (k : ℝ) * Real.log (N : ℝ)) ≤
              channelUtilization k (slofiDuration k T) := by
  refine ⟨4096, (81920 : ℝ)⁻¹, by norm_num, by norm_num, fun N k hN hk2 hkN ↦ ?_⟩
  intro T
  have hk1 : 1 ≤ k := by omega
  rcases exists_slofi_schedule_known_contention_ack_of_const (c := 4096) (by norm_num) hN hk1 hkN
    with ⟨R, hR⟩
  refine ⟨R, hR, ?_⟩
  have hlogN : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hlogk : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk2))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hT_ge : 2500 * (k : ℝ) * Real.log (N : ℝ) ≤ (T : ℝ) := by
    have h1 : 2500 * (k : ℝ) * Real.log (N : ℝ) ≤ 4096 * (k : ℝ) * Real.log (N : ℝ) := by
      nlinarith
    exact h1.trans (Nat.le_ceil _)
  have h16 : 16 * k ≤ T := sixteen_mul_le_of_log_lower hN (by norm_num) hT_ge
  have hD_pos_nat : 0 < slofiDuration k T := slofiDuration_pos k (by omega)
  have hD_pos : (0 : ℝ) < (slofiDuration k T : ℝ) := by exact_mod_cast hD_pos_nat
  have hdur : (slofiDuration k T : ℝ) ≤ 81920 * (k : ℝ) * Real.log (k : ℝ) * Real.log (N : ℝ) := by
    have h := slofiDuration_le_mul_log (c := 4096) hN hk2 (by norm_num) (rfl : T = _)
    linarith
  rw [channelUtilization_of_ne_zero k hD_pos_nat.ne']
  have hdenom_pos : 0 < Real.log (k : ℝ) * Real.log (N : ℝ) := by nlinarith
  rw [div_le_div_iff₀ hdenom_pos hD_pos]
  have hmul := mul_le_mul_of_nonneg_left hdur (by norm_num : (0 : ℝ) ≤ (81920 : ℝ)⁻¹)
  have hsimp : (81920 : ℝ)⁻¹ * (81920 * (k : ℝ) * Real.log (k : ℝ) * Real.log (N : ℝ)) =
      (k : ℝ) * (Real.log (k : ℝ) * Real.log (N : ℝ)) := by ring
  linarith

end Papers.arxiv_2209_13423
end
