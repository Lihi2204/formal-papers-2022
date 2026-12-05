/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Murakami, Yohei Tachiya, "Linear
   independence of certain numbers in the base-$b$ number system", arXiv:2205.15601,
   https://arxiv.org/abs/2205.15601. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Data.Finset.Interval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2205_15601.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quantitative Base-$b$ Isolated-Digit Vanishing and $\mathbb{Q}$-Linear Independence

This module establishes the quantitative base-$b$ isolated-digit vanishing principle for integer
linear combinations of lacunary series and denominator-clearing reductions from integer linear
relations to $\mathbb{Q}$-linear independence over adjoined unit vectors.

## Main declarations

* `Papers.arxiv_2205_15601.vanishing_coeff_sum_at_isolated_exp`: quantitative base-$b$
  isolated-digit vanishing lemma for finite integer combinations of lacunary series.
* `Papers.arxiv_2205_15601.linearIndependent_option_one_of_int`: denominator-clearing reduction
  of `LinearIndependent ℚ` for a family adjoined with `1 : ℝ` to integer linear relations.
* `Papers.arxiv_2205_15601.linearIndepOn_insert_one_of_linearIndependent`: transfer of
  `LinearIndependent ℚ` on `Option ι` (with `none ↦ 1`) to `LinearIndepOn ℚ id` on
  `insert 1 (Set.range v)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_15601

private lemma summable_and_tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ p ∈ s, Summable (f p)) :
    Summable (fun n ↦ ∑ p ∈ s, f p n) ∧
      (∑ p ∈ s, ∑' n, f p n) = ∑' n, ∑ p ∈ s, f p n := by
  classical
  induction s using Finset.induction with
  | empty => simp [summable_zero]
  | @insert q t hqt ih =>
    have hqt_sum : ∀ p ∈ t, Summable (f p) := fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)
    obtain ⟨hsum_t, htsum_t⟩ := ih hqt_sum
    have hq : Summable (f q) := hf q (Finset.mem_insert_self q t)
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_insert hqt] using hq.add hsum_t
    · simp_rw [Finset.sum_insert hqt]
      rw [htsum_t, hq.tsum_add hsum_t]

/-- **Quantitative base-$b$ isolated-digit vanishing lemma**: if an integer linear combination of
bounded base-$b$ lacunary series vanishes and every sparse digit function vanishes on the
punctured window `[M₀ - (N - 1), M₀ + (N - 1)] \ {M₀}` for `1 ≤ N ≤ M₀` satisfying
`2 * ∑ p ∈ s, (c p).natAbs * C p < b ^ N`, then the combined digit at `M₀` vanishes. -/
theorem vanishing_coeff_sum_at_isolated_exp {ι : Type*} (s : Finset ι) (b : ℕ)
    (hb : 2 ≤ b) (S : ι → Set ℕ) (a : ι → ℕ → ℤ) (C : ι → ℕ) (idx : ι → ℕ × ℕ)
    (hidx₁ : ∀ p ∈ s, 1 ≤ (idx p).1) (hidx₂ : ∀ p ∈ s, 1 ≤ (idx p).2)
    (ha : ∀ p ∈ s, ∀ k ∈ S p, |a p k| ≤ (C p : ℤ)) (c₀ : ℤ) (c : ι → ℤ)
    (hrel :
      (c₀ : ℝ) + ∑ p ∈ s, (c p : ℝ) *
        lacunaryBaseSeries b (S p) (a p) (idx p).1 (idx p).2 = 0)
    {M₀ N : ℕ} (hN_pos : 1 ≤ N) (hNM : N ≤ M₀)
    (hN_large : 2 * (∑ p ∈ s, (c p).natAbs * C p) < b ^ N)
    (hisol : ∀ p ∈ s, ∀ u ∈ Finset.Ico 1 N,
      lacunaryDigit (S p) (a p) (idx p).1 (idx p).2 (M₀ - u) = 0 ∧
        lacunaryDigit (S p) (a p) (idx p).1 (idx p).2 (M₀ + u) = 0) :
    ∑ p ∈ s, c p * lacunaryDigit (S p) (a p) (idx p).1 (idx p).2 M₀ = 0 := by
  let d : ι → ℕ → ℤ := fun p n ↦ lacunaryDigit (S p) (a p) (idx p).1 (idx p).2 n
  let e : ℕ → ℤ := fun n ↦ ∑ p ∈ s, c p * d p n
  let B : ℕ := ∑ p ∈ s, (c p).natAbs * C p
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hinv_nn : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hb_pos.le
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb_gt
  have he_bound : ∀ n : ℕ, (|e n| : ℝ) ≤ (B : ℝ) := by
    intro n
    have hZ : |e n| ≤ (B : ℤ) := by
      calc |e n|
          ≤ ∑ p ∈ s, |c p * d p n| := Finset.abs_sum_le_sum_abs _ s
        _ = ∑ p ∈ s, |c p| * |d p n| := by
            refine Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
        _ ≤ ∑ p ∈ s, ((c p).natAbs : ℤ) * (C p : ℤ) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hd : |d p n| ≤ (C p : ℤ) := abs_lacunaryDigit_le (ha p hp)
            have hc_eq : |c p| = ((c p).natAbs : ℤ) := Int.abs_eq_natAbs _
            rw [hc_eq]
            exact mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)
        _ = (B : ℤ) := by simp [B]
    exact_mod_cast hZ
  have he_isol_left : ∀ u ∈ Finset.Ico 1 N, e (M₀ - u) = 0 := by
    intro u hu
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hd0 : d p (M₀ - u) = 0 := (hisol p hp u hu).1
    rw [hd0, mul_zero]
  have he_isol_right : ∀ u ∈ Finset.Ico 1 N, e (M₀ + u) = 0 := by
    intro u hu
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hd0 : d p (M₀ + u) = 0 := (hisol p hp u hu).2
    rw [hd0, mul_zero]
  have hsum_p : ∀ p ∈ s, Summable fun n : ℕ ↦ (c p : ℝ) * ((d p n : ℝ) / (b : ℝ) ^ n) :=
    fun p hp ↦ (summable_lacunaryDigit_div_pow hb (ha p hp)).mul_left (c p : ℝ)
  obtain ⟨hsum_cp, htsum_cp⟩ := summable_and_tsum_finset_sum s
    (fun p n ↦ (c p : ℝ) * ((d p n : ℝ) / (b : ℝ) ^ n)) hsum_p
  have hterm_eq : ∀ n : ℕ,
      (∑ p ∈ s, (c p : ℝ) * ((d p n : ℝ) / (b : ℝ) ^ n)) = (e n : ℝ) / (b : ℝ) ^ n := by
    intro n
    push_cast [e]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [div_eq_mul_inv, mul_assoc]
  have hsum_e : Summable fun n : ℕ ↦ (e n : ℝ) / (b : ℝ) ^ n :=
    hsum_cp.congr hterm_eq
  have htsum_rel : (c₀ : ℝ) + ∑' n : ℕ, (e n : ℝ) / (b : ℝ) ^ n = 0 := by
    have h1 :
        ∑ p ∈ s, (c p : ℝ) * lacunaryBaseSeries b (S p) (a p) (idx p).1 (idx p).2 =
          ∑ p ∈ s, ∑' n : ℕ, (c p : ℝ) * ((d p n : ℝ) / (b : ℝ) ^ n) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [lacunaryBaseSeries_eq_tsum_lacunaryDigit b (S p) (a p) (hidx₁ p hp) (hidx₂ p hp),
        ← tsum_mul_left]
    have h2 :
        (∑ p ∈ s, ∑' n : ℕ, (c p : ℝ) * ((d p n : ℝ) / (b : ℝ) ^ n)) =
          ∑' n : ℕ, (e n : ℝ) / (b : ℝ) ^ n := by
      rw [htsum_cp]
      exact tsum_congr hterm_eq
    linarith [hrel, h1, h2]
  have hsplit := hsum_e.sum_add_tsum_nat_add (M₀ + N)
  have hprefix :
      ∑ n ∈ Finset.range (M₀ + N), (e n : ℝ) / (b : ℝ) ^ n =
        (∑ n ∈ Finset.range (M₀ - N + 1), (e n : ℝ) / (b : ℝ) ^ n) +
          (e M₀ : ℝ) / (b : ℝ) ^ M₀ := by
    have hle1 : M₀ - N + 1 ≤ M₀ := by omega
    have hle2 : M₀ ≤ M₀ + N := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hle2, ← Finset.sum_range_add_sum_Ico _ hle1]
    have hIco1 : ∑ n ∈ Finset.Ico (M₀ - N + 1) M₀, (e n : ℝ) / (b : ℝ) ^ n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      have hu : M₀ - n ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hn_eq : M₀ - (M₀ - n) = n := by omega
      have hen : e n = 0 := by rw [← hn_eq]; exact he_isol_left (M₀ - n) hu
      simp [hen]
    have hIco2 : ∑ n ∈ Finset.Ico M₀ (M₀ + N), (e n : ℝ) / (b : ℝ) ^ n =
        (e M₀ : ℝ) / (b : ℝ) ^ M₀ := by
      have hM_lt : M₀ < M₀ + N := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hM_lt]
      have htail0 : ∑ n ∈ Finset.Ico (M₀ + 1) (M₀ + N), (e n : ℝ) / (b : ℝ) ^ n = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [Finset.mem_Ico] at hn
        have hu : n - M₀ ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hn_eq : M₀ + (n - M₀) = n := by omega
        have hen : e n = 0 := by rw [← hn_eq]; exact he_isol_right (n - M₀) hu
        simp [hen]
      rw [htail0, add_zero]
    rw [hIco1, add_zero, hIco2]
  let P_int : ℤ :=
    c₀ * (b : ℤ) ^ (M₀ - N) + ∑ n ∈ Finset.range (M₀ - N + 1), e n * (b : ℤ) ^ (M₀ - N - n)
  have hP_real :
      (P_int : ℝ) =
        (b : ℝ) ^ (M₀ - N) *
          ((c₀ : ℝ) + ∑ n ∈ Finset.range (M₀ - N + 1), (e n : ℝ) / (b : ℝ) ^ n) := by
    push_cast [P_int]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : n ≤ M₀ - N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hpow_add : (b : ℝ) ^ (M₀ - N) = (b : ℝ) ^ (M₀ - N - n) * (b : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hn_le]
      have hbn_ne : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n hb_pos.ne'
      rw [hpow_add]
      field_simp [hbn_ne]
  have hsplit_eq :
      (c₀ : ℝ) + ∑ n ∈ Finset.range (M₀ - N + 1), (e n : ℝ) / (b : ℝ) ^ n +
        ((e M₀ : ℝ) / (b : ℝ) ^ M₀ +
          ∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + (M₀ + N))) = 0 := by
    linarith [htsum_rel, hsplit, hprefix]
  have hP_neg :
      (P_int : ℝ) =
        -((e M₀ : ℝ) / (b : ℝ) ^ N +
          ∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N)) := by
    have hsum_shift :
        Summable fun k : ℕ ↦ (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + (M₀ + N)) :=
      hsum_e.comp_injective fun _ _ h ↦ by omega
    have hmul_tail :
        (b : ℝ) ^ (M₀ - N) *
            ∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + (M₀ + N)) =
          ∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N) := by
      rw [← hsum_shift.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hexp : M₀ - N + (k + 2 * N) = k + (M₀ + N) := by omega
      have hpow : (b : ℝ) ^ (k + (M₀ + N)) =
          (b : ℝ) ^ (M₀ - N) * (b : ℝ) ^ (k + 2 * N) := by
        rw [← pow_add, hexp]
      have hbm_ne : (b : ℝ) ^ (M₀ - N) ≠ 0 := pow_ne_zero _ hb_pos.ne'
      rw [hpow]
      field_simp [hbm_ne]
    have hpowM : (b : ℝ) ^ M₀ = (b : ℝ) ^ (M₀ - N) * (b : ℝ) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hNM]
    have hbm_ne : (b : ℝ) ^ (M₀ - N) ≠ 0 := pow_ne_zero _ hb_pos.ne'
    have hmulM :
        (b : ℝ) ^ (M₀ - N) * ((e M₀ : ℝ) / (b : ℝ) ^ M₀) = (e M₀ : ℝ) / (b : ℝ) ^ N := by
      rw [hpowM]
      field_simp [hbm_ne]
    have hzero :
        (b : ℝ) ^ (M₀ - N) *
            ((c₀ : ℝ) + ∑ n ∈ Finset.range (M₀ - N + 1), (e n : ℝ) / (b : ℝ) ^ n +
              ((e M₀ : ℝ) / (b : ℝ) ^ M₀ +
                ∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + (M₀ + N)))) = 0 := by
      rw [hsplit_eq, mul_zero]
    linarith [hP_real, hzero, hmulM, hmul_tail]
  have hgeom_two : (∑' k : ℕ, ((b : ℝ)⁻¹) ^ k) ≤ 2 := by
    rw [tsum_geometric_of_lt_one hinv_nn hinv_lt]
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hinv_le : (b : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ hb_pos zero_lt_two]
      exact hb2
    have hsub : (2 : ℝ)⁻¹ ≤ 1 - (b : ℝ)⁻¹ := by linarith
    rw [inv_le_comm₀ (by positivity) zero_lt_two]
    exact hsub
  have htail_bound : ∀ m : ℕ, ∀ f : ℕ → ℤ, (∀ k : ℕ, (|f k| : ℝ) ≤ (B : ℝ)) →
      |∑' k : ℕ, (f k : ℝ) / (b : ℝ) ^ (k + m)| ≤ 2 * (B : ℝ) / (b : ℝ) ^ m := by
    intro m f hf
    have hsum_f : Summable fun k : ℕ ↦ ‖(f k : ℝ) / (b : ℝ) ^ (k + m)‖ := by
      have hdom : Summable fun k : ℕ ↦ ((B : ℝ) / (b : ℝ) ^ m) * ((b : ℝ)⁻¹) ^ k :=
        (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left _
      refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hb_pos.le _), pow_add]
      calc (|f k| : ℝ) / ((b : ℝ) ^ k * (b : ℝ) ^ m)
          ≤ (B : ℝ) / ((b : ℝ) ^ k * (b : ℝ) ^ m) :=
            div_le_div_of_nonneg_right (hf k) (by positivity)
        _ = ((B : ℝ) / (b : ℝ) ^ m) * ((b : ℝ)⁻¹) ^ k := by
            rw [div_eq_mul_inv, inv_pow, ← div_eq_mul_inv]
            ring
    have hbound1 :
        |∑' k : ℕ, (f k : ℝ) / (b : ℝ) ^ (k + m)| ≤
          ∑' k : ℕ, ((B : ℝ) / (b : ℝ) ^ m) * ((b : ℝ)⁻¹) ^ k := by
      calc |∑' k : ℕ, (f k : ℝ) / (b : ℝ) ^ (k + m)|
          ≤ ∑' k : ℕ, |(f k : ℝ) / (b : ℝ) ^ (k + m)| :=
            norm_tsum_le_tsum_norm hsum_f
        _ ≤ ∑' k : ℕ, ((B : ℝ) / (b : ℝ) ^ m) * ((b : ℝ)⁻¹) ^ k := by
            refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_f
              ((summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left _)
            rw [abs_div, abs_of_nonneg (pow_nonneg hb_pos.le _), pow_add]
            calc (|f k| : ℝ) / ((b : ℝ) ^ k * (b : ℝ) ^ m)
                ≤ (B : ℝ) / ((b : ℝ) ^ k * (b : ℝ) ^ m) :=
                  div_le_div_of_nonneg_right (hf k) (by positivity)
              _ = ((B : ℝ) / (b : ℝ) ^ m) * ((b : ℝ)⁻¹) ^ k := by
                  rw [div_eq_mul_inv, inv_pow, ← div_eq_mul_inv]
                  ring
    calc |∑' k : ℕ, (f k : ℝ) / (b : ℝ) ^ (k + m)|
        ≤ ((B : ℝ) / (b : ℝ) ^ m) * ∑' k : ℕ, ((b : ℝ)⁻¹) ^ k := by
          simpa [tsum_mul_left] using hbound1
      _ ≤ ((B : ℝ) / (b : ℝ) ^ m) * 2 :=
          mul_le_mul_of_nonneg_left hgeom_two (by positivity)
      _ = 2 * (B : ℝ) / (b : ℝ) ^ m := by ring
  have hlt1 : 2 * (B : ℝ) / (b : ℝ) ^ N < 1 := by
    have hbN_pos : (0 : ℝ) < (b : ℝ) ^ N := pow_pos hb_pos N
    have hlt_real : 2 * (B : ℝ) < (b : ℝ) ^ N := by exact_mod_cast hN_large
    rwa [div_lt_one hbN_pos]
  have hP_zero : P_int = 0 := by
    have hbN_ge2 : (2 : ℝ) ≤ (b : ℝ) ^ N := by
      have h1 : 2 ≤ b ^ N := hb.trans (Nat.le_self_pow (by omega : N ≠ 0) b)
      exact_mod_cast h1
    have htail1 :
        |∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N)| ≤
          (B : ℝ) / (b : ℝ) ^ N := by
      have h1 := htail_bound (2 * N) (fun k ↦ e (k + (M₀ + N))) fun k ↦ he_bound _
      have h2 : 2 * (B : ℝ) / (b : ℝ) ^ (2 * N) ≤ (B : ℝ) / (b : ℝ) ^ N := by
        rw [show 2 * N = N + N by ring, pow_add]
        have hBN_nn : 0 ≤ (B : ℝ) / (b : ℝ) ^ N := by positivity
        calc 2 * (B : ℝ) / ((b : ℝ) ^ N * (b : ℝ) ^ N)
            = ((B : ℝ) / (b : ℝ) ^ N) * (2 / (b : ℝ) ^ N) := by ring
          _ ≤ ((B : ℝ) / (b : ℝ) ^ N) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ hBN_nn
              exact (div_le_one (by positivity)).mpr hbN_ge2
          _ = (B : ℝ) / (b : ℝ) ^ N := mul_one _
      exact h1.trans h2
    have hterm0 : |(e M₀ : ℝ) / (b : ℝ) ^ N| ≤ (B : ℝ) / (b : ℝ) ^ N := by
      rw [abs_div, abs_of_nonneg (pow_nonneg hb_pos.le N)]
      exact div_le_div_of_nonneg_right (he_bound M₀) (pow_nonneg hb_pos.le N)
    have hP_lt : |(P_int : ℝ)| < 1 := by
      rw [hP_neg, abs_neg]
      calc |(e M₀ : ℝ) / (b : ℝ) ^ N +
              ∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N)|
          ≤ |(e M₀ : ℝ) / (b : ℝ) ^ N| +
              |∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N)| := abs_add_le _ _
        _ ≤ (B : ℝ) / (b : ℝ) ^ N + (B : ℝ) / (b : ℝ) ^ N := add_le_add hterm0 htail1
        _ = 2 * (B : ℝ) / (b : ℝ) ^ N := by ring
        _ < 1 := hlt1
    have hlt_Z : |P_int| < 1 := by
      exact_mod_cast (by simpa [Int.cast_abs] using hP_lt : ((|P_int| : ℤ) : ℝ) < (1 : ℝ))
    rcases abs_lt.mp hlt_Z with ⟨_, _⟩
    omega
  have heM_eq : (e M₀ : ℝ) = -(b : ℝ) ^ N *
      ∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N) := by
    have hzero : (e M₀ : ℝ) / (b : ℝ) ^ N +
        ∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N) = 0 := by
      have hP0' : (P_int : ℝ) = 0 := by exact_mod_cast hP_zero
      linarith [hP_neg, hP0']
    have hbN_ne : (b : ℝ) ^ N ≠ 0 := pow_ne_zero N hb_pos.ne'
    have hdiv : (e M₀ : ℝ) / (b : ℝ) ^ N =
        -∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N) :=
      eq_neg_of_add_eq_zero_left hzero
    calc (e M₀ : ℝ) = (b : ℝ) ^ N * ((e M₀ : ℝ) / (b : ℝ) ^ N) := by
          field_simp [hbN_ne]
      _ = -(b : ℝ) ^ N * ∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N) := by
          rw [hdiv]
          ring
  have heM_lt : |(e M₀ : ℝ)| < 1 := by
    have htail2 := htail_bound (2 * N) (fun k ↦ e (k + (M₀ + N))) fun k ↦ he_bound _
    have hbN_nn : 0 ≤ (b : ℝ) ^ N := pow_nonneg hb_pos.le N
    have hbN_ne : (b : ℝ) ^ N ≠ 0 := pow_ne_zero N hb_pos.ne'
    calc |(e M₀ : ℝ)|
        = (b : ℝ) ^ N * |∑' k : ℕ, (e (k + (M₀ + N)) : ℝ) / (b : ℝ) ^ (k + 2 * N)| := by
          rw [heM_eq, abs_mul, abs_neg, abs_of_nonneg hbN_nn]
      _ ≤ (b : ℝ) ^ N * (2 * (B : ℝ) / (b : ℝ) ^ (2 * N)) :=
          mul_le_mul_of_nonneg_left htail2 hbN_nn
      _ = 2 * (B : ℝ) / (b : ℝ) ^ N := by
          rw [show 2 * N = N + N by ring, pow_add]
          field_simp [hbN_ne]
      _ < 1 := hlt1
  have heM_ltZ : |e M₀| < 1 := by
    exact_mod_cast (by simpa [Int.cast_abs] using heM_lt : ((|e M₀| : ℤ) : ℝ) < (1 : ℝ))
  rcases abs_lt.mp heM_ltZ with ⟨_, _⟩
  have he0 : e M₀ = 0 := by omega
  exact he0

/-- Reduction of `LinearIndependent ℚ` for a family adjoined with `1 : ℝ` to vanishing of
coefficients in arbitrary finite integer linear relations. -/
theorem linearIndependent_option_one_of_int {ι : Type*} (v : ι → ℝ)
    (h : ∀ (t : Finset ι) (c₀ : ℤ) (c : ι → ℤ),
      (c₀ : ℝ) + ∑ p ∈ t, (c p : ℝ) * v p = 0 → ∀ p ∈ t, c p = 0) :
    LinearIndependent ℚ (Option.elim · (1 : ℝ) v) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg x hx
  let D : ℕ := ∏ y ∈ s, (g y).den
  have hD_pos : 0 < D := Finset.prod_pos fun y _ ↦ (g y).den_nz.bot_lt
  have hD_neQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hmul_eq : ∀ y ∈ s,
      ((g y).num * ((D / (g y).den : ℕ) : ℤ) : ℚ) = (D : ℚ) * g y := by
    intro y hy
    let q : ℕ := D / (g y).den
    have hden_ne : ((g y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g y).den_nz
    have hdvd : (g y).den ∣ D := Finset.dvd_prod_of_mem _ hy
    have hD_split : ((g y).den : ℚ) * (q : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hnum_eq : ((g y).num : ℚ) = g y * ((g y).den : ℚ) := by
      calc ((g y).num : ℚ)
          = (((g y).num : ℚ) / ((g y).den : ℚ)) * ((g y).den : ℚ) :=
            (div_mul_cancel₀ _ hden_ne).symm
        _ = g y * ((g y).den : ℚ) := by rw [Rat.num_div_den (g y)]
    calc ((g y).num * (q : ℤ) : ℚ)
        = ((g y).num : ℚ) * (q : ℚ) := by push_cast; ring
      _ = (g y * ((g y).den : ℚ)) * (q : ℚ) := by rw [hnum_eq]
      _ = g y * (D : ℚ) := by rw [mul_assoc, hD_split]
      _ = (D : ℚ) * g y := mul_comm _ _
  let c' : Option ι → ℤ := fun y ↦ (g y).num * ((D / (g y).den : ℕ) : ℤ)
  have hc'_real : ∀ y ∈ s, (c' y : ℝ) = (D : ℝ) * (g y : ℝ) := by
    intro y hy
    have hq := congr_arg (fun z : ℚ ↦ (z : ℝ)) (hmul_eq y hy)
    simpa [c'] using hq
  let c₀ : ℤ := if none ∈ s then c' none else 0
  let c : ι → ℤ := fun p ↦ if some p ∈ s then c' (some p) else 0
  let t : Finset ι := s.preimage some (Option.some_injective ι).injOn
  have ht_image : t.image some = s.erase none := by
    ext y
    cases y with
    | none => simp [t]
    | some p => simp [t, Finset.mem_preimage]
  have hsum_t :
      ∑ p ∈ t, (c p : ℝ) * v p = ∑ y ∈ s.erase none, (c' y : ℝ) * Option.elim y 1 v := by
    rw [← ht_image, Finset.sum_image (fun p _ q _ hpq ↦ Option.some_injective ι hpq)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hps : some p ∈ s := Finset.mem_preimage.mp hp
    simp [c, hps]
  have hsplit_s : (c₀ : ℝ) + ∑ p ∈ t, (c p : ℝ) * v p =
      ∑ y ∈ s, (c' y : ℝ) * Option.elim y (1 : ℝ) v := by
    rw [hsum_t]
    by_cases hnone : none ∈ s
    · simp only [c₀, hnone, ↓reduceIte]
      have hadd := Finset.add_sum_erase s (fun y ↦ (c' y : ℝ) * y.elim (1 : ℝ) v) hnone
      simpa using hadd
    · simp [c₀, hnone]
  have hrel : (c₀ : ℝ) + ∑ p ∈ t, (c p : ℝ) * v p = 0 := by
    rw [hsplit_s]
    calc ∑ y ∈ s, (c' y : ℝ) * Option.elim y (1 : ℝ) v
        = ∑ y ∈ s, (D : ℝ) * (g y • Option.elim y (1 : ℝ) v) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [hc'_real y hy, Rat.smul_def, mul_assoc]
      _ = (D : ℝ) * ∑ y ∈ s, g y • Option.elim y (1 : ℝ) v := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hg, mul_zero]
  have hc_zero := h t c₀ c hrel
  have hc'_zero : ∀ y ∈ s, c' y = 0 := by
    intro y hy
    cases y with
    | none =>
      have hnone : none ∈ s := hy
      have hc₀R : (c₀ : ℝ) = 0 := by
        have hsum0 : ∑ p ∈ t, (c p : ℝ) * v p = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by simp [hc_zero p hp]
        linarith [hrel, hsum0]
      have hc₀Z : c₀ = 0 := Int.cast_eq_zero.mp hc₀R
      simpa [c₀, hnone] using hc₀Z
    | some p =>
      have hp_t : p ∈ t := Finset.mem_preimage.mpr hy
      simpa [c, hy] using hc_zero p hp_t
  have hDq_eq : (D : ℚ) * g x = 0 := by
    rw [← hmul_eq x hx]
    exact_mod_cast hc'_zero x hx
  exact (mul_eq_zero.mp hDq_eq).resolve_left hD_neQ

/-- Transferring `LinearIndependent ℚ` on `Option ι` (with `none ↦ 1`) to `LinearIndepOn ℚ id` on
`insert 1 (Set.range v)`. -/
theorem linearIndepOn_insert_one_of_linearIndependent {ι : Type*} (v : ι → ℝ)
    (hv : LinearIndependent ℚ (Option.elim · (1 : ℝ) v)) :
    LinearIndepOn ℚ id (insert (1 : ℝ) (Set.range v)) := by
  refine hv.linearIndepOn_id' ?_
  ext x
  simp [Option.exists, eq_comm]

end Papers.arxiv_2205_15601

end
