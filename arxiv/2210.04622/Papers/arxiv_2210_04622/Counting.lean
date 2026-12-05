module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2210_04622.CountingTail

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Distribution of SP Numbers and Comparison with Primes (Section 1)

This module formalizes in Lean 4 (under standard Lean axioms) the SP-counting asymptotics and
comparison with the prime-counting function cited in Section 1 of
`main.tex` (arXiv:2210.04622):

- **Generalized scaled prime-counting sum** (`exists_abs_sum_primeCounting_div_sq_sub_le`):
  asymptotic formula for $\sum_{L \le a \le \sqrt{x/(2c)}} \pi(\lfloor x / (c a^2) \rfloor)$
  with $O(x / (\log x)^2)$ error.
- **Main SP counting asymptotics** (`spCountLE_sub_asymptotic_isBigO`,
  `spCountLT_sub_asymptotic_isBigO`, `spCountLT_eq_zeta_two_sub_one_asymptotic`,
  `tendsto_spCountLE_div_div_log`, `tendsto_spCountLT_div_div_log`):
  $$SP(x) = (\zeta(2) - 1)\frac{x}{\log x} + O\!\left(\frac{x}{(\log x)^2}\right).$$
- **Comparison with primes** (`pi_sq_div_six_sub_one_lt_one`,
  `spCountLT_eventually_lt_primeCounting`): $SP(n) < \pi(n)$ for all sufficiently large $n$.

## Main declarations

- `exists_abs_sum_primeCounting_div_sq_sub_le`
- `spCountLE_sub_asymptotic_isBigO`, `spCountLT_sub_asymptotic_isBigO`
- `spCountLT_eq_zeta_two_sub_one_asymptotic`
- `tendsto_spCountLE_div_div_log`, `tendsto_spCountLT_div_div_log`
- `pi_sq_div_six_sub_one_lt_one`, `spCountLT_eventually_lt_primeCounting`

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 1 (line 38).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped Topology

namespace Papers.arxiv_2210_04622

/-- For fixed `L ≥ 1` and `c ≥ 1`, the scaled prime-counting sum
`∑_{L ≤ a ≤ √(x/(2c))} π(⌊x / (c a^2)⌋₊)` equals `(∑_{a ≥ L} 1/a^2) / c * (x / log x) +
O(x / (log x)^2)`. -/
theorem exists_abs_sum_primeCounting_div_sq_sub_le (L : ℕ) (hL : 1 ≤ L) (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ a ∈ Finset.Icc L ⌊Real.sqrt (x / (2 * c))⌋₊,
          (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) -
        ((∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0) / c) * (x / Real.log x)| ≤
        C * (x / (Real.log x) ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hPNT⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  set σL : ℝ := ∑' a : ℕ, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0
  set Klog : ℝ := ∑' a : ℕ, Real.log (a : ℝ) / (a : ℝ) ^ 2
  have hσL_nn : 0 ≤ σL := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hKlog_nn : 0 ≤ Klog := tsum_nonneg fun a ↦ by
    by_cases ha : a = 0
    · simp [ha]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))) (by positivity)
  have hdecay : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hl : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ (1 / 8 : ℝ) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hmul : (fun x : ℝ ↦ (Real.log x) ^ 2) =o[atTop] fun x : ℝ ↦ x ^ (1 / 4 : ℝ) := by
      refine (hl.mul hl).congr' ?_ ?_
      · filter_upwards with x; ring
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [← Real.rpow_add hx]; norm_num
    exact hmul.tendsto_div_nhds_zero
  obtain ⟨X₀, hX₀_ge⟩ := eventually_atTop.mp ((tendsto_order.1 hdecay).2 1 zero_lt_one)
  obtain ⟨X₁, hX₁_ge2, hX₀_X₁, he16_X₁, hL4_X₁⟩ :
      ∃ X₁ : ℝ, 2 ≤ X₁ ∧ X₀ ≤ X₁ ∧ Real.exp 16 * c ^ 4 ≤ X₁ ∧
        Real.exp 4 * (L : ℝ) ^ 4 * c ≤ X₁ := by
    refine ⟨max (max X₀ (Real.exp 16 * c ^ 4)) (Real.exp 4 * (L : ℝ) ^ 4 * c), ?_,
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
    have h1 : Real.exp 16 * c ^ 4 ≤
        max (max X₀ (Real.exp 16 * c ^ 4)) (Real.exp 4 * (L : ℝ) ^ 4 * c) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : (2 : ℝ) ≤ Real.exp 16 * 1 ^ 4 := by
      have := Real.add_one_le_exp 16; nlinarith
    have h3 : Real.exp 16 * 1 ^ 4 ≤ Real.exp 16 * c ^ 4 := by gcongr
    linarith
  set C₁ : ℝ := 16 * C₀ * σL / c + (8 * Real.log c * σL + 16 * Klog) / c + 4 / c ^ (3 / 4 : ℝ)
  have hC₁_pos : 0 < C₁ := by
    have h1 : 0 < 16 * C₀ * σL / c := by
      have hpos_term : 0 < (1 : ℝ) / (L : ℝ) ^ 2 := by positivity
      have hσL_pos : 0 < σL := by
        have hlt := (summable_one_div_sq_from L).le_tsum L fun _ _ ↦ by split_ifs <;> positivity
        simp only [le_refl, ite_true] at hlt
        exact lt_of_lt_of_le hpos_term hlt
      positivity
    have h2 : 0 ≤ (8 * Real.log c * σL + 16 * Klog) / c := by
      have := Real.log_nonneg hc
      positivity
    have h3 : 0 < 4 / c ^ (3 / 4 : ℝ) := by positivity
    linarith
  obtain ⟨Bsmall, hBsmall_pos, hBsmall_bd⟩ :=
    abs_sum_primeCounting_div_sq_sub_le_small L hL c hc X₁ hX₁_ge2
  refine ⟨max C₁ Bsmall, by positivity, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : X₁ ≤ x
  · have hx_pos : 0 < x := by linarith
    have hc_pos : 0 < c := by linarith
    have hX₀_le : X₀ ≤ x := hX₀_X₁.trans hbig
    have hdec : (Real.log x) ^ 2 / x ^ (1 / 4 : ℝ) ≤ 1 := (hX₀_ge x hX₀_le).le
    have hx_e16c4 : Real.exp 16 * c ^ 4 ≤ x := he16_X₁.trans hbig
    have hx_L4c : Real.exp 4 * (L : ℝ) ^ 4 * c ≤ x := hL4_X₁.trans hbig
    have hlogx16 : 16 ≤ Real.log x := by
      have hc4 : 1 ≤ c ^ 4 := one_le_pow₀ hc
      have he16 : Real.exp 16 ≤ x := by nlinarith [Real.exp_pos 16]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) he16
    have hxc_ge_e16 : Real.exp 16 ≤ x / c := by
      rw [le_div_iff₀ hc_pos]
      have hc3 : 1 ≤ c ^ 3 := one_le_pow₀ hc
      nlinarith [Real.exp_pos 16]
    have hxc_pos : 0 < x / c := by positivity
    set q : ℝ := (x / c) ^ (1 / 4 : ℝ)
    have hq_pos : 0 < q := by positivity
    have hq_ge_L : (L : ℝ) ≤ q := by
      have hL4 : (L : ℝ) ^ 4 ≤ x / c := by
        rw [le_div_iff₀ hc_pos]
        have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
        nlinarith [pow_pos (by positivity : (0 : ℝ) < L) 4]
      rw [show (L : ℝ) = ((L : ℝ) ^ 4) ^ (1 / 4 : ℝ) from by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg L)]
        norm_num]
      exact Real.rpow_le_rpow (by positivity) hL4 (by norm_num)
    set M : ℕ := ⌊q⌋₊
    set N : ℕ := ⌊Real.sqrt (x / (2 * c))⌋₊
    have hLM : L ≤ M := Nat.le_floor hq_ge_L
    have hM1 : 1 ≤ M := hL.trans hLM
    have hM_ge_half : (1 / 2 : ℝ) * q ≤ (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one q
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      linarith
    have hM_inv : 1 / (M : ℝ) ≤ 2 / q := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < M)) hq_pos]
      nlinarith
    have hMN : M ≤ N := by
      refine Nat.floor_mono ?_
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hsq : q ^ 2 = Real.sqrt (x / c) := by
        rw [show q = (x / c) ^ (1 / 4 : ℝ) from rfl, ← Real.rpow_natCast,
          ← Real.rpow_mul hxc_pos.le, Real.sqrt_eq_rpow]
        congr 1; norm_num
      rw [hsq]
      have hxc4 : 4 ≤ x / c := by linarith [Real.add_one_le_exp 16]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by
        have hdiv : x / (2 * c) = (x / c) / 2 := by ring
        rw [hdiv]
        nlinarith⟩
    have hsplit : ∑ a ∈ Finset.Icc L N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) =
        (∑ a ∈ Finset.Icc L M, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ)) +
        (∑ a ∈ Finset.Icc (M + 1) N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ)) := by
      have hIcc : Finset.Icc L N = Finset.Icc L M ∪ Finset.Icc (M + 1) N := by
        ext a; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc L M) (Finset.Icc (M + 1) N) :=
        Finset.disjoint_left.mpr fun a h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega
      rw [hIcc, Finset.sum_union hdisj]
    have hsum_L_le : ∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 ≤ σL := by
      have hs := summable_one_div_sq_from L
      calc ∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2
          = ∑ a ∈ Finset.Icc L M, if L ≤ a then (1 : ℝ) / (a : ℝ) ^ 2 else 0 :=
            Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_Icc] at ha; split_ifs <;> [rfl; omega]
        _ ≤ σL := hs.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
    have hK_bd : ∑ a ∈ Finset.Icc L M, Real.log (a : ℝ) / (a : ℝ) ^ 2 ≤ Klog :=
      summable_log_div_sq.sum_le_tsum _ fun a _ ↦ by
        by_cases ha : a = 0
        · simp [ha]
        · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))) (by positivity)
    have h_range : ∀ a ∈ Finset.Icc L M,
        (0 : ℝ) < (a : ℝ) ∧ (1 : ℝ) ≤ (a : ℝ) ∧
          (1 / 4 : ℝ) * Real.log x ≤ Real.log (x / (c * (a : ℝ) ^ 2)) ∧
          0 < Real.log (x / (c * (a : ℝ) ^ 2)) ∧ 2 ≤ x / (c * (a : ℝ) ^ 2) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have ha_le : (a : ℝ) ≤ q := (Nat.cast_le.mpr ha.2).trans (Nat.floor_le hq_pos.le)
      have ha_sq_le : (a : ℝ) ^ 2 ≤ Real.sqrt (x / c) := by
        calc (a : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le 2
          _ = Real.sqrt (x / c) := by
              rw [show q = (x / c) ^ (1 / 4 : ℝ) from rfl, ← Real.rpow_natCast,
                ← Real.rpow_mul hxc_pos.le, Real.sqrt_eq_rpow]
              congr 1; norm_num
      have hy_ge_sqrt : Real.sqrt (x / c) ≤ x / (c * (a : ℝ) ^ 2) := by
        rw [show x / (c * (a : ℝ) ^ 2) = (x / c) / (a : ℝ) ^ 2 by ring,
          le_div_iff₀ (sq_pos_of_pos ha_pos)]
        calc Real.sqrt (x / c) * (a : ℝ) ^ 2
            ≤ Real.sqrt (x / c) * Real.sqrt (x / c) :=
              mul_le_mul_of_nonneg_left ha_sq_le (Real.sqrt_nonneg _)
          _ = x / c := Real.mul_self_sqrt hxc_pos.le
      have hy_pos : 0 < x / (c * (a : ℝ) ^ 2) :=
        _root_.div_pos hx_pos (mul_pos hc_pos (sq_pos_of_pos ha_pos))
      have hlogy_ge : (1 / 4 : ℝ) * Real.log x ≤ Real.log (x / (c * (a : ℝ) ^ 2)) := by
        have h1 : Real.log (Real.sqrt (x / c)) ≤ Real.log (x / (c * (a : ℝ) ^ 2)) :=
          Real.log_le_log (Real.sqrt_pos.mpr hxc_pos) hy_ge_sqrt
        rw [Real.log_sqrt hxc_pos.le, ← one_div_mul_eq_div] at h1
        have hlogc_le : Real.log c ≤ (1 / 4 : ℝ) * Real.log x := by
          have hc4_le : c ^ 4 ≤ x := by
            have he16 : 1 ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
            nlinarith [pow_pos hc_pos 4]
          have h2 : 4 * Real.log c ≤ Real.log x := by
            simpa [Real.log_pow] using Real.log_le_log (by positivity) hc4_le
          linarith
        have hlogxc_ge : (3 / 4 : ℝ) * Real.log x ≤ Real.log (x / c) := by
          rw [Real.log_div hx_pos.ne' hc_pos.ne']
          linarith
        linarith
      have hlogy_pos : 0 < Real.log (x / (c * (a : ℝ) ^ 2)) := by linarith
      have hy_ge2 : 2 ≤ x / (c * (a : ℝ) ^ 2) := by
        have h1 : Real.exp 4 ≤ x / (c * (a : ℝ) ^ 2) := by
          rw [← Real.log_le_log_iff (Real.exp_pos 4) hy_pos, Real.log_exp]
          linarith
        linarith [Real.add_one_le_exp 4]
      exact ⟨ha_pos, ha1, hlogy_ge, hlogy_pos, hy_ge2⟩
    have hB1 := abs_sum_primeCounting_div_sq_pnt_err hx_pos hc_pos hC₀_pos.le hlogx_pos hPNT
      hsum_L_le fun a ha ↦ ⟨(h_range a ha).2.2.1, (h_range a ha).2.2.2.2⟩
    have hB2 := abs_sum_primeCounting_div_sq_log_err hx_pos hc hlogx_pos hsum_L_le hK_bd
      fun a ha ↦ ⟨(h_range a ha).1, (h_range a ha).2.1, (h_range a ha).2.2.1,
        (h_range a ha).2.2.2.1⟩
    have hB34 := abs_sum_primeCounting_div_sq_tail_err (N := N) hL hLM hx_pos hc_pos
      (le_trans (by norm_num) hlogx16) hdec hM_inv
    have hmain_id :
        (∑ a ∈ Finset.Icc L N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ)) -
          (σL / c) * (x / Real.log x) =
          (∑ a ∈ Finset.Icc L M,
            ((Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) -
              (x / (c * (a : ℝ) ^ 2)) / Real.log (x / (c * (a : ℝ) ^ 2)))) +
          (∑ a ∈ Finset.Icc L M,
            ((x / (c * (a : ℝ) ^ 2)) / Real.log (x / (c * (a : ℝ) ^ 2)) -
              (x / (c * (a : ℝ) ^ 2)) / Real.log x)) +
          ((∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 - σL) / c) * (x / Real.log x) +
          (∑ a ∈ Finset.Icc (M + 1) N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ)) := by
      rw [hsplit]
      have hrew : ∑ a ∈ Finset.Icc L M, (x / (c * (a : ℝ) ^ 2)) / Real.log x =
          ((∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2) / c) * (x / Real.log x) := by
        rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        ring
      have hrew2 :
          ((∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 - σL) / c) * (x / Real.log x) =
            ((∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2) / c) * (x / Real.log x) -
              (σL / c) * (x / Real.log x) := by
        ring
      simp only [Finset.sum_sub_distrib]
      rw [hrew, hrew2]
      ring
    have htri4 : ∀ u v w z : ℝ, |u + v + w + z| ≤ |u| + |v| + |w| + |z| := fun u v w z ↦ by
      linarith [abs_add_le (u + v + w) z, abs_add_le (u + v) w, abs_add_le u v]
    have hB34' :
        |∑ a ∈ Finset.Icc (M + 1) N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ)| +
          |((∑ a ∈ Finset.Icc L M, (1 : ℝ) / (a : ℝ) ^ 2 - σL) / c) * (x / Real.log x)| ≤
          (4 / c ^ (3 / 4 : ℝ)) * (x / (Real.log x) ^ 2) := hB34
    have hsum_err :
        |∑ a ∈ Finset.Icc L N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) -
            (σL / c) * (x / Real.log x)| ≤
          (16 * C₀ * σL / c) * (x / (Real.log x) ^ 2) +
            ((8 * Real.log c * σL + 16 * Klog) / c) * (x / (Real.log x) ^ 2) +
            (4 / c ^ (3 / 4 : ℝ)) * (x / (Real.log x) ^ 2) := by
      rw [hmain_id]
      refine (htri4 _ _ _ _).trans ?_
      linarith [hB1, hB2, hB34']
    calc |∑ a ∈ Finset.Icc L N, (Nat.primeCounting ⌊x / (c * (a : ℝ) ^ 2)⌋₊ : ℝ) -
            (σL / c) * (x / Real.log x)|
        ≤ C₁ * (x / (Real.log x) ^ 2) := by
          refine hsum_err.trans_eq ?_
          dsimp only [C₁]; ring
      _ ≤ max C₁ Bsmall * (x / (Real.log x) ^ 2) := by gcongr; exact le_max_left _ _
  · push Not at hbig
    exact (hBsmall_bd x hx hbig).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ Bsmall) (by positivity))

/-! ### SP Counting Asymptotics and Prime Comparison -/

/-- Inclusive SP counting asymptotic:
`spCountLE x = (π^2 / 6 - 1) * (x / log x) + O(x / (log x)^2)`. -/
theorem spCountLE_sub_asymptotic_isBigO :
    (fun x : ℝ ↦ (spCountLE x : ℝ) - (Real.pi ^ 2 / 6 - 1) * (x / Real.log x))
      =O[atTop] fun x : ℝ ↦ x / (Real.log x) ^ 2 := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_abs_sum_primeCounting_div_sq_sub_le 2 (by decide) 1 le_rfl
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have heq := hbd x hx
  simp only [mul_one, div_one, one_mul, tsum_one_div_sq_from_two,
    ← spCountLE_eq_sum_primeCounting] at heq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x / (Real.log x) ^ 2)]
  exact heq

/-- Strict SP counting asymptotic:
`spCountLT x = (π^2 / 6 - 1) * (x / log x) + O(x / (log x)^2)`. -/
theorem spCountLT_sub_asymptotic_isBigO :
    (fun x : ℝ ↦ (spCountLT x : ℝ) - (Real.pi ^ 2 / 6 - 1) * (x / Real.log x))
      =O[atTop] fun x : ℝ ↦ x / (Real.log x) ^ 2 := by
  have hdiff : (fun x : ℝ ↦ (spCountLT x : ℝ) - (spCountLE x : ℝ))
      =O[atTop] fun x : ℝ ↦ x / (Real.log x) ^ 2 := by
    refine IsBigO.of_bound 1 ?_
    have hdecay : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      have h := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      refine (h.mul h).congr' ?_ ?_ |>.tendsto_div_nhds_zero
      · filter_upwards with x; ring
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [← Real.rpow_add hx]; norm_num
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (tendsto_order.1 hdecay).2 1 zero_lt_one] with x hx hdec
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hle1 : (spCountLT x : ℝ) ≤ (spCountLE x : ℝ) := by exact_mod_cast spCountLT_le_spCountLE x
    have hle2 : (spCountLE x : ℝ) ≤ (spCountLT x : ℝ) + 1 := by
      exact_mod_cast spCountLE_le_spCountLT_add_one x
    have habs : |(spCountLT x : ℝ) - (spCountLE x : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h1_le : 1 ≤ x / (Real.log x) ^ 2 :=
      (one_le_div (pow_pos hlogx_pos 2)).mpr ((div_le_one hx_pos).mp hdec.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ x / (Real.log x) ^ 2)]
    exact habs.trans h1_le
  exact (hdiff.add spCountLE_sub_asymptotic_isBigO).congr_left fun x ↦ by ring

/-- Expression of `spCountLT_sub_asymptotic_isBigO` using `(riemannZeta 2).re - 1`. -/
theorem spCountLT_eq_zeta_two_sub_one_asymptotic :
    (fun x : ℝ ↦ (spCountLT x : ℝ) - ((riemannZeta 2).re - 1) * (x / Real.log x))
      =O[atTop] fun x : ℝ ↦ x / (Real.log x) ^ 2 := by
  have hz : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]
    norm_cast
  simpa [hz] using spCountLT_sub_asymptotic_isBigO

private lemma tendsto_div_div_log_of_isBigO {f : ℝ → ℝ} {L : ℝ}
    (hf : (fun x : ℝ ↦ f x - L * (x / Real.log x)) =O[atTop] fun x : ℝ ↦ x / (Real.log x) ^ 2) :
    Tendsto (fun x : ℝ ↦ f x / (x / Real.log x)) atTop (𝓝 L) := by
  have hinv : Tendsto (fun x : ℝ ↦ (x / (Real.log x) ^ 2) * (x / Real.log x)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.log x) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    field_simp [hx_pos.ne', hlogx_pos.ne']
  have herr := (hf.mul (isBigO_refl (fun x : ℝ ↦ (x / Real.log x)⁻¹) atTop)).trans_tendsto hinv
  have h1 := herr.add_const L
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [← div_eq_mul_inv]
  field_simp [hx_pos.ne', hlogx_pos.ne']
  ring

/-- Ratio limit `spCountLE x / (x / log x) → π^2 / 6 - 1`. -/
theorem tendsto_spCountLE_div_div_log :
    Tendsto (fun x : ℝ ↦ (spCountLE x : ℝ) / (x / Real.log x)) atTop
      (𝓝 (Real.pi ^ 2 / 6 - 1)) :=
  tendsto_div_div_log_of_isBigO spCountLE_sub_asymptotic_isBigO

/-- Ratio limit `spCountLT x / (x / log x) → π^2 / 6 - 1`. -/
theorem tendsto_spCountLT_div_div_log :
    Tendsto (fun x : ℝ ↦ (spCountLT x : ℝ) / (x / Real.log x)) atTop
      (𝓝 (Real.pi ^ 2 / 6 - 1)) :=
  tendsto_div_div_log_of_isBigO spCountLT_sub_asymptotic_isBigO

/-- The SP leading density constant `π^2 / 6 - 1` is strictly less than `1`. -/
theorem pi_sq_div_six_sub_one_lt_one : Real.pi ^ 2 / 6 - 1 < 1 := by
  have h0 := Real.pi_pos
  have h1 := Real.pi_lt_d4
  nlinarith

/-- For all sufficiently large `n : ℕ`, `SP(n) < π(n)`. -/
theorem spCountLT_eventually_lt_primeCounting :
    ∀ᶠ n : ℕ in atTop, spCountLT (n : ℝ) < Nat.primeCounting n := by
  obtain ⟨C, _, hPNT⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  have hpi_lim : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop
      (𝓝 1) := by
    have herr : (fun x : ℝ ↦ ((Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x) / (x / Real.log x))
        =O[atTop] fun x : ℝ ↦ 1 / Real.log x := by
      refine IsBigO.of_bound C ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hden_pos : 0 < x / Real.log x := _root_.div_pos hx_pos hlogx_pos
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos,
        abs_of_nonneg (by positivity : 0 ≤ 1 / Real.log x)]
      calc |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| / (x / Real.log x)
          ≤ (C * x / (Real.log x) ^ 2) / (x / Real.log x) := by
            gcongr; exact hPNT x hx
        _ = C * (1 / Real.log x) := by field_simp [hx_pos.ne', hlogx_pos.ne']
    have h0 := herr.trans_tendsto
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop)
    have h1 := h0.add_const 1
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    field_simp [hx_pos.ne', hlogx_pos.ne']
    ring
  have hdiff := hpi_lim.sub tendsto_spCountLT_div_div_log
  have hpos : 0 < 1 - (Real.pi ^ 2 / 6 - 1) := by linarith [pi_sq_div_six_sub_one_lt_one]
  have hev := (tendsto_order.1 hdiff).1 0 hpos
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev,
    eventually_ge_atTop 2] with n hn hn2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hdiv_pos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
    _root_.div_pos (by linarith : (0 : ℝ) < (n : ℝ))
      (Real.log_pos (by linarith : (1 : ℝ) < (n : ℝ)))
  rw [Nat.floor_natCast] at hn
  have hlt : (spCountLT (n : ℝ) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) <
      (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) := by linarith
  have hlt' : (spCountLT (n : ℝ) : ℝ) < (Nat.primeCounting n : ℝ) :=
    (div_lt_div_iff_of_pos_right hdiv_pos).mp hlt
  exact_mod_cast hlt'

end Papers.arxiv_2210_04622
