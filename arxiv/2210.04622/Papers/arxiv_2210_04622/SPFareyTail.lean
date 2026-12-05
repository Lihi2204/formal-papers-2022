module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_04622.SPFarey

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Möbius Tail Bounds for `SPFarey(x)` (Section 3)

This module proves under standard Lean axioms the uniform tail bound for the Möbius sum
$\sum_{d > D} |\mu(d)|\, SP_d(x)^2$ used to establish the sharp asymptotic density of
`spFareyCard` in `Papers.arxiv_2210_04622.SPFareyAsymptotic`:

- `exists_tail_bound_spDivCount_sq`: for every $\varepsilon > 0$, there exists $D \ge 1$ such that
  eventually
  $$\frac{1}{(x / \log x)^2} \sum_{D < d \le x} |\mu(d)|\, SP_d(x)^2 < \varepsilon.$$

## Main declarations

- `exists_tail_bound_spDivCount_sq`

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 3 (lines 66–71).

## Formalization Notes

See `Papers/arxiv_2210_04622/SPFareyAsymptotic.lean` for the sharp limit and refutation of lines
67–70 of `main.tex`.
-/

public section

open Asymptotics Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2210_04622

/-! ### 1. Arithmetic and Harmonic Helpers -/

private lemma two_pow_card_primeFactors_le (d : ℕ) (hd : 0 < d) :
    2 ^ d.primeFactors.card ≤ d := by
  calc 2 ^ d.primeFactors.card
      = ∏ _p ∈ d.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p :=
        Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)

private lemma sum_Icc_one_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlog_step :
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hle := Real.log_le_sub_one_of_pos
        (div_pos hk_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1))
      rw [Real.log_div hk_pos.ne' (by positivity)] at hle
      have heq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp; ring
      rw [heq] at hle
      push_cast
      linarith
    linarith

/-! ### 2. Uniform Tail Bounds on `∑_{d > D} |μ(d)| spDivCount(x, d)^2` -/

private noncomputable def spSqDivCnt (x : ℝ) (d : ℕ) : ℕ :=
  ((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card

private noncomputable def spBadDivCnt (x : ℝ) (d : ℕ) : ℕ :=
  ((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s) \
    (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card

private lemma tendsto_bad_tail_ratio :
    Tendsto (fun x : ℝ ↦
        2 * (Real.log x / Real.log 2) ^ 2 * (Real.log x + 1) * (Real.log x) ^ 2 / x)
      atTop (𝓝 0) := by
  have hl : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ (1 / 6 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h5 : (fun x : ℝ ↦ (Real.log x) ^ 5) =o[atTop] fun x : ℝ ↦ x ^ (5 / 6 : ℝ) := by
    have hp := (((hl.mul hl).mul (hl.mul hl)).mul hl)
    refine hp.congr' ?_ ?_
    · filter_upwards with x; ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [← Real.rpow_add hx]
      norm_num
  have h4 : (fun x : ℝ ↦ (Real.log x) ^ 4) =o[atTop] fun x : ℝ ↦ x ^ (5 / 6 : ℝ) := by
    have hconst : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (1 / 6 : ℝ) :=
      isLittleO_const_left.mpr (Or.inr
        (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6))))
    have hp := ((hl.mul hl).mul (hl.mul hl)).mul hconst
    refine hp.congr' ?_ ?_
    · filter_upwards with x; ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [← Real.rpow_add hx]
      norm_num
  have h5x : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 5 / x) atTop (𝓝 0) := by
    have hx1 : (fun x : ℝ ↦ (Real.log x) ^ 5) =o[atTop] fun x : ℝ ↦ x :=
      h5.trans_isBigO (IsBigO.of_bound 1 (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
          abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_nonneg (by linarith)]
        exact Real.rpow_le_self_of_one_le hx (by norm_num)))
    exact hx1.tendsto_div_nhds_zero
  have h4x : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 4 / x) atTop (𝓝 0) := by
    have hx1 : (fun x : ℝ ↦ (Real.log x) ^ 4) =o[atTop] fun x : ℝ ↦ x :=
      h4.trans_isBigO (IsBigO.of_bound 1 (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
          abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_nonneg (by linarith)]
        exact Real.rpow_le_self_of_one_le hx (by norm_num)))
    exact hx1.tendsto_div_nhds_zero
  have hsum := ((h5x.add h4x).const_mul (2 / (Real.log 2) ^ 2))
  rw [add_zero, mul_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards with x
  ring

private lemma spBadDivCnt_tail_le {D : ℕ} {x : ℝ} (hx : 2 ≤ x) :
    (∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) /
        (x / Real.log x) ^ 2 ≤
      2 * (Real.log x / Real.log 2) ^ 2 * (Real.log x + 1) * (Real.log x) ^ 2 / x := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm_bad : ∀ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
      (if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) ≤
        2 * (Real.log x / Real.log 2) ^ 2 * x * ((1 : ℝ) / (d : ℝ)) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    split_ifs with hsq
    · have hd_pos : 0 < d := hd.1.trans' (by omega)
      have hdx : (d : ℝ) ≤ x := (Nat.cast_le.mpr hd.2).trans (Nat.floor_le hx_pos.le)
      have hpow : (2 : ℝ) ^ d.primeFactors.card ≤ x := by
        have h1 : (2 ^ d.primeFactors.card : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast two_pow_card_primeFactors_le d hd_pos
        exact h1.trans hdx
      have hcard_log : (d.primeFactors.card : ℝ) ≤ Real.log x / Real.log 2 := by
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlog
        exact (le_div_iff₀ hlog2_pos).mpr hlog
      have hbad := spBadDivCount_le hx_pos.le hsq
      have hbad_le :
          (spBadDivCnt x d : ℝ) ≤ (Real.log x / Real.log 2) * Real.sqrt (x / (d : ℝ)) :=
        hbad.trans (mul_le_mul_of_nonneg_right hcard_log (Real.sqrt_nonneg _))
      have hsq_le : (spBadDivCnt x d : ℝ) ^ 2 ≤
          (Real.log x / Real.log 2) ^ 2 * (x / (d : ℝ)) := by
        calc (spBadDivCnt x d : ℝ) ^ 2
            ≤ ((Real.log x / Real.log 2) * Real.sqrt (x / (d : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hbad_le 2
          _ = (Real.log x / Real.log 2) ^ 2 * (Real.sqrt (x / (d : ℝ))) ^ 2 := by ring
          _ = (Real.log x / Real.log 2) ^ 2 * (x / (d : ℝ)) := by
              rw [Real.sq_sqrt (div_nonneg hx_pos.le (Nat.cast_nonneg _))]
      calc 2 * (spBadDivCnt x d : ℝ) ^ 2
          ≤ 2 * ((Real.log x / Real.log 2) ^ 2 * (x / (d : ℝ))) := by gcongr
        _ = 2 * (Real.log x / Real.log 2) ^ 2 * x * ((1 : ℝ) / (d : ℝ)) := by ring
    · positivity
  have h1x : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsum_inv : ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, (1 : ℝ) / (d : ℝ) ≤ Real.log x + 1 := by
    have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast h1x
    calc ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_left (by omega)) fun _ _ _ ↦ by positivity
      _ ≤ Real.log (⌊x⌋₊ : ℝ) + 1 := sum_Icc_one_div_le _ h1x
      _ ≤ Real.log x + 1 := by
          gcongr
          exact Nat.floor_le hx_pos.le
  have hsum_le :
      (∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) ≤
        2 * (Real.log x / Real.log 2) ^ 2 * x * (Real.log x + 1) := by
    calc ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, _
        ≤ ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
            2 * (Real.log x / Real.log 2) ^ 2 * x * ((1 : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum hterm_bad
      _ = 2 * (Real.log x / Real.log 2) ^ 2 * x *
            ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, (1 : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (Real.log x / Real.log 2) ^ 2 * x * (Real.log x + 1) := by gcongr
  calc (∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
          if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) /
        (x / Real.log x) ^ 2
      ≤ (2 * (Real.log x / Real.log 2) ^ 2 * x * (Real.log x + 1)) / (x / Real.log x) ^ 2 :=
        div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    _ = 2 * (Real.log x / Real.log 2) ^ 2 * (Real.log x + 1) * (Real.log x) ^ 2 / x := by
        field_simp [hx_pos.ne', hlogx_pos.ne']

private lemma spSqDivCnt_small_tail_le {D : ℕ} (hD1 : 1 ≤ D) {K₀ x : ℝ} (hK₀ : 0 < K₀)
    (hpi_le : ∀ y : ℝ, 2 ≤ y → (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ K₀ * (y / Real.log y))
    (hx : Real.exp 16 ≤ x) (hcmp_x : 2 * x ^ (7 / 8 : ℝ) ≤ x / Real.log x)
    (hM1 : 1 ≤ ⌊x ^ (1 / 8 : ℝ)⌋₊)
    (hM_inv : 1 / (⌊x ^ (1 / 8 : ℝ)⌋₊ : ℝ) ≤ 2 / x ^ (1 / 8 : ℝ)) :
    (∑ d ∈ Finset.Icc (D + 1) (min ⌊x ^ (1 / 8 : ℝ)⌋₊ ⌊x⌋₊),
        if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) / (x / Real.log x) ^ 2 ≤
      2 * (4 * K₀ + 1) ^ 2 / (D : ℝ) := by
  let M : ℕ := ⌊x ^ (1 / 8 : ℝ)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hlogx16 : 16 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hden_pos : 0 < x / Real.log x := div_pos hx_pos hlogx_pos
  have hterm_sq : ∀ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊),
      (if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) ≤
        2 * (4 * K₀ + 1) ^ 2 * (x / Real.log x) ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 4) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    split_ifs with hsq
    · have hd2 : 2 ≤ d := by omega
      have hdM : d ≤ M := le_trans hd.2 (min_le_left _ _)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hsq_eq := spSqDivFinset_eq_sum hx_pos.le hsq hd2
      set Kmax : ℕ := ⌊Real.sqrt (x / (2 * (d : ℝ) ^ 2))⌋₊
      have hpart1 :
          ∑ k ∈ Finset.Icc 1 (min M Kmax),
              (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ) ≤
            (4 * K₀ / (d : ℝ) ^ 2) * (x / Real.log x) := by
        have hterm_k : ∀ k ∈ Finset.Icc 1 (min M Kmax),
            (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ) ≤
              (2 * K₀ / (d : ℝ) ^ 2) * (x / Real.log x) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
          have hkM : k ≤ M := le_trans hk.2 (min_le_left _ _)
          have hdR_le : (d : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
            (Nat.cast_le.mpr hdM).trans (Nat.floor_le (by positivity))
          have hkR_le : (k : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
            (Nat.cast_le.mpr hkM).trans (Nat.floor_le (by positivity))
          have hdk_sq : (d : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ Real.sqrt x := by
            have hdk : (d : ℝ) * (k : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
              calc (d : ℝ) * (k : ℝ) ≤ x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := by gcongr
                _ = x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
            calc (d : ℝ) ^ 2 * (k : ℝ) ^ 2 = ((d : ℝ) * (k : ℝ)) ^ 2 := by ring
              _ ≤ (x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hdk 2
              _ = Real.sqrt x := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
                  congr 1; norm_num
          have hy_ge : Real.sqrt x ≤ x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
            rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hd_pos) (sq_pos_of_pos hk_pos))]
            calc Real.sqrt x * ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)
                ≤ Real.sqrt x * Real.sqrt x := by gcongr
              _ = x := Real.mul_self_sqrt hx_pos.le
          have hy_pos : 0 < x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) := by positivity
          have hlogy_ge :
              (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)) := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hy_ge
            rwa [Real.log_sqrt hx_pos.le, ← one_div_mul_eq_div] at h1
          have hlogy_pos : 0 < Real.log (x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)) := by linarith
          have hy_ge2 : 2 ≤ x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
            have h1 : Real.exp 8 ≤ x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) := by
              rw [← Real.log_le_log_iff (Real.exp_pos 8) hy_pos, Real.log_exp]
              linarith
            linarith [Real.add_one_le_exp 8]
          calc (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ)
              ≤ K₀ * ((x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)) /
                  Real.log (x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2))) := hpi_le _ hy_ge2
            _ ≤ K₀ * ((x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)) / ((1 / 2 : ℝ) * Real.log x)) := by
                gcongr
            _ = (2 * K₀ / (d : ℝ) ^ 2) * (x / Real.log x) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
                ring
        have hsum_k : ∑ k ∈ Finset.Icc 1 (min M Kmax), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
          have hs1 := summable_one_div_sq_from 1
          have hle_pi :
              ∑ k ∈ Finset.Icc 1 (min M Kmax), (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
            rw [← tsum_one_div_sq_from_one]
            calc ∑ k ∈ Finset.Icc 1 (min M Kmax), (1 : ℝ) / (k : ℝ) ^ 2
                = ∑ k ∈ Finset.Icc 1 (min M Kmax),
                    if 1 ≤ k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 :=
                  Finset.sum_congr rfl fun k hk ↦ by
                    rw [Finset.mem_Icc] at hk; split_ifs <;> [rfl; omega]
              _ ≤ _ := hs1.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
          have := Real.pi_lt_d4
          have := Real.pi_pos
          nlinarith
        calc ∑ k ∈ Finset.Icc 1 (min M Kmax),
                (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ)
            ≤ ∑ k ∈ Finset.Icc 1 (min M Kmax),
                (2 * K₀ / (d : ℝ) ^ 2) * (x / Real.log x) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
              Finset.sum_le_sum hterm_k
          _ = (2 * K₀ / (d : ℝ) ^ 2) * (x / Real.log x) *
                ∑ k ∈ Finset.Icc 1 (min M Kmax), (1 : ℝ) / (k : ℝ) ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * K₀ / (d : ℝ) ^ 2) * (x / Real.log x) * 2 := by gcongr
          _ = (4 * K₀ / (d : ℝ) ^ 2) * (x / Real.log x) := by ring
      have hpart2 :
          ∑ k ∈ Finset.Icc (M + 1) Kmax,
              (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ) ≤
            ((1 : ℝ) / (d : ℝ) ^ 2) * (x / Real.log x) := by
        calc ∑ k ∈ Finset.Icc (M + 1) Kmax,
                (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ)
            ≤ ∑ k ∈ Finset.Icc (M + 1) Kmax, (x / (d : ℝ) ^ 2) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hpi : (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ) ≤
                  (⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ) := by
                exact_mod_cast primeCounting_le_self _
              have hfl : (⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ) ≤
                  x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) := Nat.floor_le (by positivity)
              exact (hpi.trans hfl).trans_eq (by ring)
          _ = (x / (d : ℝ) ^ 2) * ∑ k ∈ Finset.Icc (M + 1) Kmax, (1 : ℝ) / (k : ℝ) ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (x / (d : ℝ) ^ 2) * (2 / x ^ (1 / 8 : ℝ)) := by
              gcongr
              exact (sum_Icc_tail_one_div_sq_le hM1).trans hM_inv
          _ = (1 / (d : ℝ) ^ 2) * (2 * x ^ (7 / 8 : ℝ)) := by
              have hsplit_x : x * (x ^ (1 / 8 : ℝ))⁻¹ = x ^ (7 / 8 : ℝ) := by
                rw [← Real.rpow_neg hx_pos.le]
                calc x * x ^ (-(1 / 8 : ℝ))
                    = x ^ (1 : ℝ) * x ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_one]
                  _ = x ^ ((1 : ℝ) + -(1 / 8 : ℝ)) := (Real.rpow_add hx_pos _ _).symm
                  _ = x ^ (7 / 8 : ℝ) := by norm_num
              calc (x / (d : ℝ) ^ 2) * (2 / x ^ (1 / 8 : ℝ))
                  = (1 / (d : ℝ) ^ 2) * (2 * (x * (x ^ (1 / 8 : ℝ))⁻¹)) := by ring
                _ = (1 / (d : ℝ) ^ 2) * (2 * x ^ (7 / 8 : ℝ)) := by rw [hsplit_x]
          _ ≤ (1 / (d : ℝ) ^ 2) * (x / Real.log x) := by gcongr
      have hk_split :
          Finset.Icc 1 Kmax = Finset.Icc 1 (min M Kmax) ∪ Finset.Icc (M + 1) Kmax := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hk_disj : Disjoint (Finset.Icc 1 (min M Kmax)) (Finset.Icc (M + 1) Kmax) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          simp only [Finset.mem_Icc] at h1 h2; omega
      have hsq_le : (spSqDivCnt x d : ℝ) ≤ ((4 * K₀ + 1) / (d : ℝ) ^ 2) * (x / Real.log x) := by
        dsimp only [spSqDivCnt]
        rw [hsq_eq, hk_split, Finset.sum_union hk_disj]
        calc ∑ k ∈ Finset.Icc 1 (min M Kmax),
                (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ) +
              ∑ k ∈ Finset.Icc (M + 1) Kmax,
                (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ)
            ≤ (4 * K₀ / (d : ℝ) ^ 2) * (x / Real.log x) +
              ((1 : ℝ) / (d : ℝ) ^ 2) * (x / Real.log x) := add_le_add hpart1 hpart2
          _ = ((4 * K₀ + 1) / (d : ℝ) ^ 2) * (x / Real.log x) := by ring
      calc 2 * (spSqDivCnt x d : ℝ) ^ 2
          ≤ 2 * (((4 * K₀ + 1) / (d : ℝ) ^ 2) * (x / Real.log x)) ^ 2 := by gcongr
        _ = 2 * (4 * K₀ + 1) ^ 2 * (x / Real.log x) ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 4) := by ring
    · positivity
  have hsum_d4 : ∑ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊), (1 : ℝ) / (d : ℝ) ^ 4 ≤ 1 / (D : ℝ) := by
    have hterm_le : ∀ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊),
        (1 : ℝ) / (d : ℝ) ^ 4 ≤ (1 : ℝ) / (d : ℝ) ^ 2 := fun d hd ↦ by
      rw [Finset.mem_Icc] at hd
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      gcongr
      nlinarith
    exact (Finset.sum_le_sum hterm_le).trans (sum_Icc_tail_one_div_sq_le hD1)
  have hsum_le :
      ∑ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊),
          (if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) ≤
        2 * (4 * K₀ + 1) ^ 2 * (x / Real.log x) ^ 2 * (1 / (D : ℝ)) := by
    calc ∑ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊), _
        ≤ ∑ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊),
            2 * (4 * K₀ + 1) ^ 2 * (x / Real.log x) ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 4) :=
          Finset.sum_le_sum hterm_sq
      _ = 2 * (4 * K₀ + 1) ^ 2 * (x / Real.log x) ^ 2 *
            ∑ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊), (1 : ℝ) / (d : ℝ) ^ 4 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (4 * K₀ + 1) ^ 2 * (x / Real.log x) ^ 2 * (1 / (D : ℝ)) := by gcongr
  calc (∑ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊),
          if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) / (x / Real.log x) ^ 2
      ≤ (2 * (4 * K₀ + 1) ^ 2 * (x / Real.log x) ^ 2 * (1 / (D : ℝ))) /
          (x / Real.log x) ^ 2 :=
        div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    _ = 2 * (4 * K₀ + 1) ^ 2 / (D : ℝ) := by field_simp [hden_pos.ne']

private lemma spSqDivCnt_large_tail_le {D : ℕ} {x : ℝ} (hx : Real.exp 16 ≤ x)
    (hM1 : 1 ≤ ⌊x ^ (1 / 8 : ℝ)⌋₊)
    (hM_inv : 1 / (⌊x ^ (1 / 8 : ℝ)⌋₊ : ℝ) ≤ 2 / x ^ (1 / 8 : ℝ)) :
    (∑ d ∈ Finset.Icc (max (D + 1) (⌊x ^ (1 / 8 : ℝ)⌋₊ + 1)) ⌊x⌋₊,
        if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) / (x / Real.log x) ^ 2 ≤
      4 * (Real.log x) ^ 2 / x ^ (3 / 8 : ℝ) := by
  let M : ℕ := ⌊x ^ (1 / 8 : ℝ)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hlogx16 : 16 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hterm_lg : ∀ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊,
      (if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) ≤
        2 * x ^ (7 / 4 : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    split_ifs with hsq
    · have hd_M : M + 1 ≤ d := le_trans (le_max_right _ _) hd.1
      have hd_pos : 0 < d := by omega
      have hd_gt : x ^ (1 / 8 : ℝ) < (d : ℝ) := by
        have h1 : x ^ (1 / 8 : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (M : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_M
        linarith
      have hsub_mult : (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s) ⊆
          (Finset.Icc 1 (⌊x⌋₊ / d ^ 2)).image (fun m ↦ d ^ 2 * m) := by
        intro s hs
        rw [Finset.mem_filter, mem_spLEFinset] at hs
        rcases hs.2 with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ by
          subst h; simp at hs
        have hm_div : m ≤ ⌊x⌋₊ / d ^ 2 := (Nat.le_div_iff_mul_le (pow_pos hd_pos 2)).mpr (by
          simpa [mul_comm] using hs.1.1)
        exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_div⟩, rfl⟩
      have hsq_cnt : (spSqDivCnt x d : ℝ) ≤ x / (d : ℝ) ^ 2 := by
        have hc1 : spSqDivCnt x d ≤ ⌊x⌋₊ / d ^ 2 := by
          calc spSqDivCnt x d
              ≤ ((Finset.Icc 1 (⌊x⌋₊ / d ^ 2)).image (fun m ↦ d ^ 2 * m)).card :=
                Finset.card_le_card hsub_mult
            _ ≤ (Finset.Icc 1 (⌊x⌋₊ / d ^ 2)).card := Finset.card_image_le
            _ = ⌊x⌋₊ / d ^ 2 := by simp
        have hcR : (spSqDivCnt x d : ℝ) ≤ ((⌊x⌋₊ / d ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc1
        have hdiv : ((⌊x⌋₊ / d ^ 2 : ℕ) : ℝ) ≤ x / (d : ℝ) ^ 2 := by
          have h1 : ((⌊x⌋₊ / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ (d ^ 2)
          rw [le_div_iff₀ (by positivity)]
          exact h1.trans (Nat.floor_le hx_pos.le)
        exact hcR.trans hdiv
      have hx14 : x ^ (1 / 4 : ℝ) ≤ (d : ℝ) ^ 2 := by
        calc x ^ (1 / 4 : ℝ) = (x ^ (1 / 8 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num
          _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd_gt.le 2
      have hx74 : x ^ 2 / (d : ℝ) ^ 2 ≤ x ^ (7 / 4 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        calc x ^ 2 = x ^ (7 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add hx_pos]; norm_num
          _ ≤ x ^ (7 / 4 : ℝ) * (d : ℝ) ^ 2 := by gcongr
      calc 2 * (spSqDivCnt x d : ℝ) ^ 2
          ≤ 2 * (x / (d : ℝ) ^ 2) ^ 2 := by gcongr
        _ = 2 * (x ^ 2 / (d : ℝ) ^ 2) * ((1 : ℝ) / (d : ℝ) ^ 2) := by ring
        _ ≤ 2 * x ^ (7 / 4 : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by gcongr
    · positivity
  have hsum_tail_d2 : ∑ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊, (1 : ℝ) / (d : ℝ) ^ 2 ≤
      2 / x ^ (1 / 8 : ℝ) := by
    have hsub : Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊ ⊆ Finset.Icc (M + 1) ⌊x⌋₊ :=
      Finset.Icc_subset_Icc_left (le_max_right _ _)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      ((sum_Icc_tail_one_div_sq_le hM1).trans hM_inv)
  have hsum_le :
      ∑ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊,
          (if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) ≤
        4 * x ^ (13 / 8 : ℝ) := by
    have hx138 : x ^ (7 / 4 : ℝ) * (x ^ (1 / 8 : ℝ))⁻¹ = x ^ (13 / 8 : ℝ) := by
      rw [← Real.rpow_neg hx_pos.le]
      calc x ^ (7 / 4 : ℝ) * x ^ (-(1 / 8 : ℝ))
          = x ^ ((7 / 4 : ℝ) + -(1 / 8 : ℝ)) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ (13 / 8 : ℝ) := by norm_num
    calc ∑ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊, _
        ≤ ∑ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊,
            2 * x ^ (7 / 4 : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := Finset.sum_le_sum hterm_lg
      _ = 2 * x ^ (7 / 4 : ℝ) *
            ∑ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊, (1 : ℝ) / (d : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * x ^ (7 / 4 : ℝ) * (2 / x ^ (1 / 8 : ℝ)) := by gcongr
      _ = 4 * (x ^ (7 / 4 : ℝ) * (x ^ (1 / 8 : ℝ))⁻¹) := by ring
      _ = 4 * x ^ (13 / 8 : ℝ) := by rw [hx138]
  have hx_split : x ^ (13 / 8 : ℝ) / x ^ 2 = (x ^ (3 / 8 : ℝ))⁻¹ := by
    have h1 : x ^ 2 = x ^ (13 / 8 : ℝ) * x ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [h1, div_mul_cancel_left₀ (by positivity)]
  calc (∑ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊,
          if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) / (x / Real.log x) ^ 2
      ≤ (4 * x ^ (13 / 8 : ℝ)) / (x / Real.log x) ^ 2 :=
        div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
    _ = 4 * (Real.log x) ^ 2 * (x ^ (13 / 8 : ℝ) / x ^ 2) := by
        field_simp [hx_pos.ne', hlogx_pos.ne']
    _ = 4 * (Real.log x) ^ 2 / x ^ (3 / 8 : ℝ) := by rw [hx_split]; ring

/-- Uniform tail bound for the Möbius sum of squared SP-divisibility counts:
for every `ε > 0`, there exists `D ≥ 1` such that eventually
`(∑_{d = D + 1}^{⌊x⌋₊} |μ(d)| * spDivCount(x, d)^2) / (x / log x)^2 < ε`. -/
theorem exists_tail_bound_spDivCount_sq {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ x : ℝ in atTop,
      (∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, |(μ d : ℝ)| * (spDivCount x d : ℝ) ^ 2) /
        (x / Real.log x) ^ 2 < ε := by
  obtain ⟨C₀, hC₀_pos, hPNT⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  set K₀ : ℝ := 1 + C₀ / Real.log 2
  have hK₀_pos : 0 < K₀ := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hpi_le : ∀ y : ℝ, 2 ≤ y → (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ K₀ * (y / Real.log y) := by
    intro y hy
    have h1 := (abs_le.mp (hPNT y hy)).2
    have hlog2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
    have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog2
    have h2 : C₀ * y / (Real.log y) ^ 2 ≤ (C₀ / Real.log 2) * (y / Real.log y) := by
      have hmul : C₀ * y / (Real.log y) ^ 2 = (C₀ / Real.log y) * (y / Real.log y) := by ring
      rw [hmul]
      gcongr
    have h3 : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ y / Real.log y + C₀ * y / (Real.log y) ^ 2 := by
      linarith
    calc (Nat.primeCounting ⌊y⌋₊ : ℝ)
        ≤ y / Real.log y + (C₀ / Real.log 2) * (y / Real.log y) := by linarith
      _ = K₀ * (y / Real.log y) := by dsimp only [K₀]; ring
  obtain ⟨D, hD1, hDbd⟩ : ∃ D : ℕ, 1 ≤ D ∧ 2 * (4 * K₀ + 1) ^ 2 / (D : ℝ) < ε / 3 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (6 * (4 * K₀ + 1) ^ 2 / ε)
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have hD_pos : (0 : ℝ) < ((max 1 N : ℕ) : ℝ) := by positivity
    have hN' : 6 * (4 * K₀ + 1) ^ 2 / ε < ((max 1 N : ℕ) : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_right 1 N))
    rw [div_lt_div_iff₀ hD_pos (by positivity)]
    have h1 := (div_lt_iff₀ hε).mp hN'
    linarith
  refine ⟨D, hD1, ?_⟩
  have hlarge_lim : Tendsto (fun x : ℝ ↦ 4 * (Real.log x) ^ 2 / x ^ (3 / 8 : ℝ)) atTop (𝓝 0) := by
    have hl : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ (3 / 16 : ℝ) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h2 : (fun x : ℝ ↦ (Real.log x) ^ 2) =o[atTop] fun x : ℝ ↦ x ^ (3 / 8 : ℝ) := by
      refine (hl.mul hl).congr' ?_ ?_
      · filter_upwards with x; ring
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [← Real.rpow_add hx]; norm_num
    simpa [mul_div_assoc] using h2.tendsto_div_nhds_zero.const_mul 4
  have htail_cmp : Tendsto (fun x : ℝ ↦ 2 * Real.log x / x ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have hl := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)
    simpa [mul_div_assoc] using hl.tendsto_div_nhds_zero.const_mul 2
  have hev_bad : ∀ᶠ x : ℝ in atTop,
      2 * (Real.log x / Real.log 2) ^ 2 * (Real.log x + 1) * (Real.log x) ^ 2 / x < ε / 3 :=
    (tendsto_order.1 tendsto_bad_tail_ratio).2 (ε / 3) (by positivity)
  have hev_large : ∀ᶠ x : ℝ in atTop, 4 * (Real.log x) ^ 2 / x ^ (3 / 8 : ℝ) < ε / 3 :=
    (tendsto_order.1 hlarge_lim).2 (ε / 3) (by positivity)
  have hev_cmp : ∀ᶠ x : ℝ in atTop, 2 * Real.log x / x ^ (1 / 8 : ℝ) ≤ 1 := by
    filter_upwards [(tendsto_order.1 htail_cmp).2 1 zero_lt_one] with x hx
    exact hx.le
  filter_upwards [eventually_ge_atTop (Real.exp 16), hev_bad, hev_large, hev_cmp] with
    x hx hbad_bd hlarge_bd hcmp_bd
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hlogx16 : 16 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp 16]
  set M : ℕ := ⌊x ^ (1 / 8 : ℝ)⌋₊
  have hq_ge2 : (2 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
    have h1 : Real.exp 2 ≤ x ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.add_one_le_exp 2]
  have hM2 : 2 ≤ M := Nat.le_floor hq_ge2
  have hM1 : 1 ≤ M := by omega
  have hM_ge_half : (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ (1 / 8 : ℝ))
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hM_inv : 1 / (M : ℝ) ≤ 2 / x ^ (1 / 8 : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hM1) (by positivity)]
    nlinarith
  have hcmp_x : 2 * x ^ (7 / 8 : ℝ) ≤ x / Real.log x := by
    have hx_split : x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have h1 : 2 * Real.log x ≤ x ^ (1 / 8 : ℝ) :=
      (div_le_one (by positivity : 0 < x ^ (1 / 8 : ℝ))).mp hcmp_bd
    rw [le_div_iff₀ hlogx_pos]
    calc (2 * x ^ (7 / 8 : ℝ)) * Real.log x
        = x ^ (7 / 8 : ℝ) * (2 * Real.log x) := by ring
      _ ≤ x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := by gcongr
      _ = x := hx_split
  have hsplit_term : ∀ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
      |(μ d : ℝ)| * (spDivCount x d : ℝ) ^ 2 ≤
        (if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) +
          (if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) := by
    intro d _
    by_cases hsq : Squarefree d
    · simp only [hsq, ite_true]
      have hsub : (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s) ⊆
          (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s) := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, dvd_trans (dvd_pow_self d (by decide)) hs.2⟩
      have hsum_card : (spDivCount x d : ℝ) = (spSqDivCnt x d : ℝ) + (spBadDivCnt x d : ℝ) := by
        have h1 : spDivCount x d = spSqDivCnt x d + spBadDivCnt x d := by
          rw [spDivCount_def, spSqDivCnt, spBadDivCnt, add_comm,
            Finset.card_sdiff_add_card_eq_card hsub]
        exact_mod_cast h1
      have hmoeb : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hsq_le :
          (spDivCount x d : ℝ) ^ 2 ≤
            2 * (spBadDivCnt x d : ℝ) ^ 2 + 2 * (spSqDivCnt x d : ℝ) ^ 2 := by
        rw [hsum_card]
        nlinarith [sq_nonneg ((spBadDivCnt x d : ℝ) - (spSqDivCnt x d : ℝ))]
      exact (mul_le_of_le_one_left (sq_nonneg _) hmoeb).trans hsq_le
    · simp only [hsq, ite_false, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq,
        Int.cast_zero, abs_zero, zero_mul, add_zero, le_rfl]
  have hIcc_split : Finset.Icc (D + 1) ⌊x⌋₊ =
      (Finset.Icc (D + 1) (min M ⌊x⌋₊)) ∪ (Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hIcc_disj : Disjoint (Finset.Icc (D + 1) (min M ⌊x⌋₊))
      (Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊) :=
    Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2
      omega
  have htot :
      ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, |(μ d : ℝ)| * (spDivCount x d : ℝ) ^ 2 ≤
        (∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
          if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) +
        (∑ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊),
          if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) +
        (∑ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊,
          if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) := by
    calc ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, |(μ d : ℝ)| * (spDivCount x d : ℝ) ^ 2
        ≤ ∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
            ((if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) +
              (if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0)) :=
          Finset.sum_le_sum hsplit_term
      _ = (∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
              if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) +
            (∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
              if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) :=
          Finset.sum_add_distrib
      _ = _ := by
          nth_rw 2 [hIcc_split]
          rw [Finset.sum_union hIcc_disj]
          ring
  have hbad_sum_bd := (spBadDivCnt_tail_le (D := D) hx2).trans_lt hbad_bd
  have hsq_small_bd :=
    (spSqDivCnt_small_tail_le hD1 hK₀_pos hpi_le hx hcmp_x hM1 hM_inv).trans_lt hDbd
  have hsq_large_bd := (spSqDivCnt_large_tail_le (D := D) hx hM1 hM_inv).trans_lt hlarge_bd
  calc (∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊, |(μ d : ℝ)| * (spDivCount x d : ℝ) ^ 2) /
        (x / Real.log x) ^ 2
      ≤ ((∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
            if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) +
          (∑ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊),
            if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) +
          (∑ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊,
            if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0)) / (x / Real.log x) ^ 2 :=
        div_le_div_of_nonneg_right htot (sq_nonneg _)
    _ = (∑ d ∈ Finset.Icc (D + 1) ⌊x⌋₊,
            if Squarefree d then 2 * (spBadDivCnt x d : ℝ) ^ 2 else 0) / (x / Real.log x) ^ 2 +
          (∑ d ∈ Finset.Icc (D + 1) (min M ⌊x⌋₊),
            if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) / (x / Real.log x) ^ 2 +
          (∑ d ∈ Finset.Icc (max (D + 1) (M + 1)) ⌊x⌋₊,
            if Squarefree d then 2 * (spSqDivCnt x d : ℝ) ^ 2 else 0) / (x / Real.log x) ^ 2 := by
        simp only [add_div]
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hbad_sum_bd hsq_small_bd) hsq_large_bd
    _ = ε := by ring

end Papers.arxiv_2210_04622
