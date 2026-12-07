/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Eshan Chattopadhyay, Jesse
   Goodman, Xin Li, and João Ribeiro, "Low-Degree Polynomials Extract From Local Sources",
   lipics-icalp-2022-10, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.10. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Parameter Bounds for the Entropy Lower Bound (Section 5, Theorem 3)

Elementary binomial bounds, the hockey-stick identity, and real/logarithmic bounds showing that
the `k`-step low-weight Chevalley-Warning construction in `LowerBound.lean` maintains `n' ≥ n / 2`
free coordinates and total basis Hamming weight `≤ d * n / 4`.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Finset

/-- Constant `C` used in `theorem_3_main` and `theorem_1_2_repaired`. -/
@[expose] noncomputable def lbC : ℝ := 1 / 10000

/-- Constant `c` used in `theorem_3_main` and `theorem_1_2_repaired`. -/
@[expose] noncomputable def lbc : ℝ := 1 / 200

/-- Target subspace dimension in `theorem_3_main`. -/
@[expose] noncomputable def lbDim (n r d : ℕ) : ℕ :=
  Nat.ceil (lbC * (r : ℝ) * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r))

/-- Upper bound on cumulative degree at step `m` for a degree-`r` polynomial. -/
@[expose] def lbDegSum (m r : ℕ) : ℕ :=
  ∑ t ∈ Finset.range r, (r - t) * Nat.choose m t

/-- Upper bound on nonlinear degree at step `m` for a degree-`r` polynomial. -/
@[expose] def lbNonlinDegSum (m r : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (r - 1), (r - t) * Nat.choose m t

theorem lbC_eq : lbC = 1 / 10000 := rfl

theorem lbc_eq : lbc = 1 / 200 := rfl

theorem lbDegSum_eq (m r : ℕ) :
    lbDegSum m r = ∑ t ∈ Finset.range r, (r - t) * Nat.choose m t := rfl

theorem lbNonlinDegSum_eq (m r : ℕ) :
    lbNonlinDegSum m r = ∑ t ∈ Finset.range (r - 1), (r - t) * Nat.choose m t := rfl

theorem hockey_stick_sum_choose (k t : ℕ) :
    ∑ m ∈ Finset.range k, Nat.choose m t = Nat.choose k (t + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem two_pow_sub_one_le_factorial (j : ℕ) (hj : 1 ≤ j) :
    2 ^ (j - 1) ≤ Nat.factorial j := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp
    | succ j =>
      have ih' := ih (by omega)
      rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) ih'

theorem one_add_inv_pow_le_three (u : ℕ) (hu : 1 ≤ u) :
    (1 + 1 / (u : ℝ)) ^ u ≤ 3 := by
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu
  rw [add_comm (1 : ℝ) (1 / (u : ℝ)), add_pow]
  have hsum_term (j : ℕ) (hj : j ∈ Finset.range (u + 1)) :
      (1 / (u : ℝ)) ^ j * (1 : ℝ) ^ (u - j) * Nat.choose u j ≤
        if j = 0 then 1 else (1 / 2 : ℝ) ^ (j - 1) := by
    have _ := hj
    cases j with
    | zero => simp
    | succ j =>
      simp only [one_pow, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hdesc : Nat.choose u (j + 1) * Nat.factorial (j + 1) ≤ u ^ (j + 1) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow u (j + 1)
      have h2f : 2 ^ j ≤ Nat.factorial (j + 1) := by
        simpa using two_pow_sub_one_le_factorial (j + 1) (by omega)
      have h2u : (Nat.choose u (j + 1) : ℝ) * (2 : ℝ) ^ j ≤ (u : ℝ) ^ (j + 1) := by
        exact_mod_cast (Nat.mul_le_mul_left _ h2f).trans hdesc
      have hu_pow_pos : (0 : ℝ) < (u : ℝ) ^ (j + 1) := by positivity
      have h2_pow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      calc
        (1 / (u : ℝ)) ^ (j + 1) * (Nat.choose u (j + 1) : ℝ)
          = (Nat.choose u (j + 1) : ℝ) / (u : ℝ) ^ (j + 1) := by
            rw [one_div, inv_pow, inv_mul_eq_div]
        _ ≤ 1 / (2 : ℝ) ^ j := by
          rw [div_le_div_iff₀ hu_pow_pos h2_pow_pos, one_mul]
          exact h2u
        _ = (1 / 2 : ℝ) ^ j := by rw [one_div, div_pow, one_pow, ← one_div]
  refine (Finset.sum_le_sum hsum_term).trans ?_
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  have hgeom : ∀ m : ℕ, ∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ x ≤ 2 - (1 / 2 : ℝ) ^ m * 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, pow_succ']
      linarith
  have hm := hgeom u
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ u * 2 := by positivity
  linarith

theorem pow_self_le_three_pow_mul_factorial (t : ℕ) :
    (t : ℝ) ^ t ≤ (3 : ℝ) ^ t * (Nat.factorial t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    cases t with
    | zero => simp
    | succ t =>
      let m := t + 1
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hstep := one_add_inv_pow_le_three m hm1
      have hid : ((m + 1 : ℕ) : ℝ) ^ m = (m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m := by
        rw [← mul_pow, Nat.cast_add, Nat.cast_one]
        congr 1
        field_simp [hm_pos.ne']
      calc
        ((m + 1 : ℕ) : ℝ) ^ (m + 1)
          = ((m + 1 : ℕ) : ℝ) * ((m : ℝ) ^ m * (1 + 1 / (m : ℝ)) ^ m) := by
            rw [pow_succ', hid]
        _ ≤ ((m + 1 : ℕ) : ℝ) * (((3 : ℝ) ^ m * (Nat.factorial m : ℝ)) * 3) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul ih hstep (by positivity) (by positivity)) (by positivity)
        _ = (3 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) := by
            dsimp only [m]
            rw [Nat.factorial_succ (t + 1), Nat.cast_mul, pow_succ']
            ring

theorem choose_le_three_mul_div_pow (m t : ℕ) (ht : 1 ≤ t) :
    (Nat.choose m t : ℝ) ≤ (3 * (m : ℝ) / t) ^ t := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hdesc : Nat.choose m t * Nat.factorial t ≤ m ^ t := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m t
  have hdescR : (Nat.choose m t : ℝ) * (Nat.factorial t : ℝ) ≤ (m : ℝ) ^ t := by
    exact_mod_cast hdesc
  have h3fac := pow_self_le_three_pow_mul_factorial t
  have hpow : (Nat.choose m t : ℝ) * (t : ℝ) ^ t ≤ (3 : ℝ) ^ t * (m : ℝ) ^ t := by
    calc
      (Nat.choose m t : ℝ) * (t : ℝ) ^ t
        ≤ (Nat.choose m t : ℝ) * ((3 : ℝ) ^ t * (Nat.factorial t : ℝ)) :=
          mul_le_mul_of_nonneg_left h3fac (by positivity)
      _ = (3 : ℝ) ^ t * ((Nat.choose m t : ℝ) * (Nat.factorial t : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ t * (m : ℝ) ^ t := mul_le_mul_of_nonneg_left hdescR (by positivity)
  rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
  exact hpow

theorem three_mul_div_pow_step {K u : ℕ} (hu : 1 ≤ u) (hKu : u + 1 ≤ K) :
    (3 * (K : ℝ) / u) ^ u ≤ (3 * (K : ℝ) / (u + 1)) ^ (u + 1) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 1 ≤ K)
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu
  have hstep := one_add_inv_pow_le_three u hu
  have h1 : (1 + 1 / (u : ℝ)) ^ u * ((u : ℝ) + 1) ≤ 3 * (K : ℝ) := by
    have hu1K : (u : ℝ) + 1 ≤ K := by exact_mod_cast hKu
    nlinarith [mul_le_mul hstep hu1K (by positivity) (by norm_num)]
  have hden : (0 : ℝ) < ((u : ℝ) + 1) ^ (u + 1) := by positivity
  have heq_lhs : (3 * (K : ℝ) / u) ^ u =
      ((3 * (K : ℝ)) ^ u * ((1 + 1 / (u : ℝ)) ^ u * ((u : ℝ) + 1))) / ((u : ℝ) + 1) ^ (u + 1) := by
    have h1u : (1 + 1 / (u : ℝ)) ^ u = ((u : ℝ) + 1) ^ u / (u : ℝ) ^ u := by
      rw [← div_pow]
      congr 1
      field_simp [hu_pos.ne']
    rw [h1u, div_pow, pow_succ' ((u : ℝ) + 1) u]
    field_simp [hu_pos.ne', hden.ne']
  rw [heq_lhs, div_pow, div_le_div_iff_of_pos_right hden, pow_succ' (3 * (K : ℝ)) u]
  nlinarith [show (0 : ℝ) ≤ (3 * (K : ℝ)) ^ u by positivity]

theorem three_mul_div_pow_le_of_le {K u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hvK : v ≤ K) :
    (3 * (K : ℝ) / u) ^ u ≤ (3 * (K : ℝ) / v) ^ v := by
  induction v, huv using Nat.le_induction with
  | base => exact le_rfl
  | succ w huw ih =>
    refine (ih (by omega)).trans ?_
    have hstep := three_mul_div_pow_step (hu.trans huw) hvK
    simpa only [Nat.cast_add, Nat.cast_one] using hstep

private lemma real_le_two_pow_quarter {u : ℝ} (hu : 20 ≤ u) :
    u ≤ (2 : ℝ) ^ (u / 4) := by
  have hm_nat : ∀ m : ℕ, 5 ≤ m → 4 * (m + 1) ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ']
      omega
  let m : ℕ := Nat.floor (u / 4)
  have hm5 : 5 ≤ m := Nat.le_floor (by linarith)
  have hu_lt : u < 4 * ((m : ℝ) + 1) := by
    have hlt := Nat.lt_floor_add_one (u / 4)
    linarith
  have hmR : 4 * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by exact_mod_cast hm_nat m hm5
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (u / 4) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
  exact hu_lt.le.trans (hmR.trans hpow)

private lemma four_cube_mul_ratio_le (r : ℕ) (hr : 2 ≤ r) :
    (4 : ℝ) * (r : ℝ) ^ 3 * (6 * lbC) ^ r ≤ 1 / 16 := by
  have hbase : (4 : ℝ) * (2 : ℝ) ^ 3 * (6 * lbC) ^ 2 ≤ 1 / 16 := by
    norm_num [lbC]
  suffices hmono : ∀ t : ℕ, 2 ≤ t →
      (4 : ℝ) * (t : ℝ) ^ 3 * (6 * lbC) ^ t ≤ (4 : ℝ) * (2 : ℝ) ^ 3 * (6 * lbC) ^ 2 by
    exact (hmono r hr).trans hbase
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_cubed_ge8 : (8 : ℝ) ≤ (k : ℝ) ^ 3 :=
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk2 3
    have h1 : ((k : ℝ) + 1) ^ 3 ≤ 4 * (k : ℝ) ^ 3 := by
      have hexp : ((k : ℝ) + 1) ^ 3 = (k : ℝ) ^ 3 + 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1 := by ring
      have hsq : 2 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
        nlinarith [sq_nonneg (k : ℝ)]
      have hlin : 4 * (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
      linarith
    have h2 : (4 : ℝ) * (6 * lbC) ≤ 1 := by norm_num [lbC]
    have hratio : ((k : ℝ) + 1) ^ 3 * (6 * lbC) ≤ (k : ℝ) ^ 3 := by
      calc
        ((k : ℝ) + 1) ^ 3 * (6 * lbC)
          ≤ (4 * (k : ℝ) ^ 3) * (6 * lbC) :=
            mul_le_mul_of_nonneg_right h1 (by norm_num [lbC])
        _ = (k : ℝ) ^ 3 * (4 * (6 * lbC)) := by ring
        _ ≤ (k : ℝ) ^ 3 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (k : ℝ) ^ 3 := mul_one _
    have hpow0 : (0 : ℝ) ≤ (6 * lbC) ^ k := by positivity [show (0 : ℝ) ≤ lbC by norm_num [lbC]]
    calc
      (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 3 * (6 * lbC) ^ (k + 1)
        = (4 : ℝ) * (((k : ℝ) + 1) ^ 3 * (6 * lbC)) * (6 * lbC) ^ k := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ']; ring
      _ ≤ (4 : ℝ) * ((k : ℝ) ^ 3) * (6 * lbC) ^ k := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio (by norm_num)) hpow0

private lemma lb_degSum_ub {n r K m : ℕ} (hr : 2 ≤ r) (hm : m < K) (h2r_le_K : 2 * r ≤ K)
    (h6Kr_pow_mul : (6 * (K : ℝ) / r) ^ (r - 1) * (r : ℝ) ^ 2 ≤
      (n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - Real.logb 2 n / (2 * r))) :
    (lbDegSum m r : ℝ) ≤ (n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - Real.logb 2 n / (2 * r)) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hterm (t : ℕ) (ht : t ∈ Finset.range r) :
      ((r - t : ℕ) : ℝ) * (Nat.choose m t : ℝ) ≤ (r : ℝ) * (6 * (K : ℝ) / r) ^ (r - 1) := by
    have htr : t < r := Finset.mem_range.mp ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hbase1 : 1 ≤ 6 * (K : ℝ) / r := by
        have : 2 * (r : ℝ) ≤ K := by exact_mod_cast h2r_le_K
        rw [le_div_iff₀ hr_pos]; linarith
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ (n := r - 1) hbase1) hr_pos.le
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hch_mk : (Nat.choose m t : ℝ) ≤ (Nat.choose K t : ℝ) := by
        exact_mod_cast Nat.choose_le_choose t hm.le
      have hch_ub : (Nat.choose K t : ℝ) ≤ (3 * (K : ℝ) / t) ^ t :=
        choose_le_three_mul_div_pow K t ht1
      have hmono : (3 * (K : ℝ) / t) ^ t ≤ (3 * (K : ℝ) / (r - 1)) ^ (r - 1) := by
        have h := three_mul_div_pow_le_of_le ht1 (by omega : t ≤ r - 1) (by omega : r - 1 ≤ K)
        simpa only [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] using h
      have hr_half : (3 * (K : ℝ) / (r - 1)) ^ (r - 1) ≤ (6 * (K : ℝ) / r) ^ (r - 1) := by
        refine pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) ?_ (r - 1)
        have h1 : (r : ℝ) ≤ 2 * ((r : ℝ) - 1) := by linarith
        rw [div_le_div_iff₀ (by linarith) hr_pos]
        calc
          3 * (K : ℝ) * (r : ℝ) ≤ 3 * (K : ℝ) * (2 * ((r : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 6 * (K : ℝ) * ((r : ℝ) - 1) := by ring
      calc
        ((r - t : ℕ) : ℝ) * (Nat.choose m t : ℝ)
          ≤ (r : ℝ) * (Nat.choose K t : ℝ) :=
            mul_le_mul (by exact_mod_cast Nat.sub_le r t) hch_mk (by positivity) hr_pos.le
        _ ≤ (r : ℝ) * (6 * (K : ℝ) / r) ^ (r - 1) :=
            mul_le_mul_of_nonneg_left (hch_ub.trans (hmono.trans hr_half)) hr_pos.le
  have hsum : (lbDegSum m r : ℝ) ≤
      ∑ _t ∈ Finset.range r, (r : ℝ) * (6 * (K : ℝ) / r) ^ (r - 1) := by
    dsimp only [lbDegSum]
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_mul]
    exact Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have heq : (r : ℝ) * ((r : ℝ) * (6 * (K : ℝ) / r) ^ (r - 1)) =
      (6 * (K : ℝ) / r) ^ (r - 1) * (r : ℝ) ^ 2 := by ring
  exact hsum.trans (heq ▸ h6Kr_pow_mul)

private lemma lb_core_bounds {n r d : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hr_ub : (r : ℝ) ≤ lbc * Real.logb 2 n)
    (hd_ub : (d : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n)) :
    let L := Real.logb 2 n
    let K := lbDim n r d
    2 ^ 400 ≤ n ∧
    2 * r ≤ K ∧
    K ≤ n / 32 ∧
    (∀ m < K, (lbDegSum m r : ℝ) ≤ (n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - L / (2 * r))) ∧
    (6 * (K : ℝ) / r) ^ (r - 1) * (r : ℝ) ^ 2 ≤
      (n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - L / (2 * r)) ∧
    (K : ℝ) ≤ 2 * lbC * (r : ℝ) * (((d : ℝ) * n * L) ^ ((1 : ℝ) / r)) ∧
    (2 : ℝ) ^ (L / r) ≤ ((d : ℝ) * n * L) ^ ((1 : ℝ) / r) ∧
    (200 : ℝ) ≤ L / r := by
  intro L K
  have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_ub' : (r : ℝ) ≤ L / 200 := by
    have h_eq : lbc = 1 / 200 := rfl
    rw [h_eq] at hr_ub
    linarith
  have hL_ge400 : 400 ≤ L := by linarith
  have hn_pos : (0 : ℝ) < n := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by
      have : (n : ℤ) ≤ 0 := by exact_mod_cast hle
      omega
    have hL0 : L = 0 := by dsimp only [L]; rw [hn0]; simp
    linarith
  have h2_400 : 2 ^ 400 ≤ n := by
    have hpow : (2 : ℝ) ^ (400 : ℝ) ≤ n :=
      (Real.le_logb_iff_rpow_le (by norm_num) hn_pos).mp hL_ge400
    rw [show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  have hu_ge20 : 20 ≤ Real.sqrt L := by
    have h20 : (20 : ℝ) = Real.sqrt (400 : ℝ) := by
      rw [show (400 : ℝ) = (20 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h20]
    exact Real.sqrt_le_sqrt hL_ge400
  let u := Real.sqrt L
  have hu_pos : 0 < u := by linarith
  have hu_sq : u ^ 2 = L := Real.sq_sqrt (by linarith)
  have hu_le_L20 : u ≤ L / 20 := by nlinarith
  have hu_le_q : u ≤ (2 : ℝ) ^ (u / 4) := real_le_two_pow_quarter hu_ge20
  have hL_le_half : L ≤ (2 : ℝ) ^ (u / 2) := by
    calc
      L = u ^ 2 := hu_sq.symm
      _ ≤ ((2 : ℝ) ^ (u / 4)) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le_q 2
      _ = (2 : ℝ) ^ (u / 2) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (u / 4)) 2, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
  have hL_le_40 : L ≤ (2 : ℝ) ^ (L / 40) :=
    hL_le_half.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hd_le_20 : (d : ℝ) ≤ (2 : ℝ) ^ (L / 20) :=
    hd_ub.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_le_L20)
  have hn_eq_rpow : (n : ℝ) = (2 : ℝ) ^ L :=
    (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
  have hd_pos : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < r := by linarith
  let P : ℝ := ((d : ℝ) * n * L) ^ ((1 : ℝ) / r)
  have hP_ge : (2 : ℝ) ^ (L / r) ≤ P := by
    have hdnL : (n : ℝ) ≤ (d : ℝ) * n * L := by
      have h1 : (n : ℝ) ≤ (d : ℝ) * n := le_mul_of_one_le_left hn_pos.le hd_pos
      exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    have hn_rpow : (n : ℝ) ^ ((1 : ℝ) / r) ≤ P :=
      Real.rpow_le_rpow hn_pos.le hdnL (by positivity)
    refine le_trans ?_ hn_rpow
    rw [hn_eq_rpow, ← Real.rpow_mul (by norm_num), mul_one_div]
  have hLr_ge200 : 200 ≤ L / r := (le_div_iff₀ hr_pos).mpr (by linarith)
  have hP_ge_200 : (2 : ℝ) ^ (200 : ℕ) ≤ P := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hLr_ge200).trans hP_ge
  have hK_raw_ge : (2 : ℝ) ^ 180 * r ≤ lbC * r * P := by
    have hC200 : (2 : ℝ) ^ 180 ≤ lbC * (2 : ℝ) ^ (200 : ℕ) := by norm_num [lbC]
    have hmul := hC200.trans (mul_le_mul_of_nonneg_left hP_ge_200 (by norm_num [lbC]))
    nlinarith [mul_le_mul_of_nonneg_left hmul hr_pos.le]
  have hK_ge1 : (1 : ℝ) ≤ lbC * r * P := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ 180 * r := by
      nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num]
    exact this.trans hK_raw_ge
  have hK_lb : lbC * (r : ℝ) * P ≤ K := Nat.le_ceil _
  have hK_ub : (K : ℝ) ≤ 2 * lbC * (r : ℝ) * P := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ lbC * (r : ℝ) * P)
    change (K : ℝ) < lbC * (r : ℝ) * P + 1 at hlt
    linarith
  have h2r_le_K : 2 * r ≤ K := by
    have : 2 * (r : ℝ) ≤ K := by
      have h1 : 2 * (r : ℝ) ≤ (2 : ℝ) ^ 180 * r := by
        nlinarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 180 by norm_num]
      exact (h1.trans hK_raw_ge).trans hK_lb
    exact_mod_cast this
  have hdnL_ub : (d : ℝ) * n * L ≤ (2 : ℝ) ^ ((11 / 10 : ℝ) * L) := by
    have hmul : (d : ℝ) * n * L ≤ (2 : ℝ) ^ (L / 20) * (2 : ℝ) ^ L * (2 : ℝ) ^ (L / 40) := by
      rw [← hn_eq_rpow]
      exact mul_le_mul (mul_le_mul hd_le_20 le_rfl hn_pos.le (by positivity)) hL_le_40
        (by positivity) (by positivity)
    refine hmul.trans ?_
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hP_ub : P ≤ (2 : ℝ) ^ ((11 / 20 : ℝ) * L) := by
    have hr2' : (1 : ℝ) / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr_ge2
    calc
      P ≤ ((2 : ℝ) ^ ((11 / 10 : ℝ) * L)) ^ ((1 : ℝ) / r) :=
          Real.rpow_le_rpow (by positivity) hdnL_ub (by positivity)
      _ = (2 : ℝ) ^ (((11 / 10 : ℝ) * L) * ((1 : ℝ) / r)) := by
          rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (((11 / 10 : ℝ) * L) * (1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hr2' (by linarith))
      _ = (2 : ℝ) ^ ((11 / 20 : ℝ) * L) := by congr 1; ring
  have hK_le_n32_real : (K : ℝ) ≤ (n : ℝ) / 32 := by
    have hr_L40 : (r : ℝ) ≤ (2 : ℝ) ^ (L / 40) := (by linarith : (r : ℝ) ≤ L).trans hL_le_40
    have h1 : 2 * lbC * (r : ℝ) * P ≤ 2 * lbC * (2 : ℝ) ^ ((23 / 40 : ℝ) * L) := by
      have hprod : (r : ℝ) * P ≤ (2 : ℝ) ^ (L / 40) * (2 : ℝ) ^ ((11 / 20 : ℝ) * L) :=
        mul_le_mul hr_L40 hP_ub (by positivity) (by positivity)
      have hpow : (2 : ℝ) ^ (L / 40) * (2 : ℝ) ^ ((11 / 20 : ℝ) * L) =
          (2 : ℝ) ^ ((23 / 40 : ℝ) * L) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; ring
      nlinarith [show (0 : ℝ) ≤ 2 * lbC by norm_num [lbC]]
    have h2 : 2 * lbC * (2 : ℝ) ^ ((23 / 40 : ℝ) * L) ≤ (n : ℝ) / 32 := by
      rw [hn_eq_rpow]
      have hgap : (2 : ℝ) ^ ((23 / 40 : ℝ) * L) * (2 : ℝ) ^ (170 : ℝ) ≤ (2 : ℝ) ^ L := by
        rw [← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hcoeff : 32 * (2 * lbC) ≤ (2 : ℝ) ^ (170 : ℝ) := by
        rw [show (170 : ℝ) = ((170 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num [lbC]
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ ((23 / 40 : ℝ) * L) := by positivity
      have hprod : 32 * (2 * lbC * (2 : ℝ) ^ ((23 / 40 : ℝ) * L)) ≤
          (2 : ℝ) ^ ((23 / 40 : ℝ) * L) * (2 : ℝ) ^ (170 : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hcoeff hp1.le]
      linarith
    exact hK_ub.trans (h1.trans h2)
  have hK_le_n32 : K ≤ n / 32 := by
    have h32z : 32 * (K : ℤ) ≤ n := by exact_mod_cast (by linarith : 32 * (K : ℝ) ≤ n)
    omega
  have h6Kr_base : 6 * (K : ℝ) / r ≤ (2 : ℝ) ^ (-9 : ℝ) * P := by
    have : 6 * (K : ℝ) / r ≤ 12 * lbC * P := (div_le_iff₀ hr_pos).mpr (by nlinarith [hK_ub])
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num [lbC]) (by positivity)
  have h6Kr_pow_mul : (6 * (K : ℝ) / r) ^ (r - 1) * (r : ℝ) ^ 2 ≤
      (n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - L / (2 * r)) := by
    have hpow1 : (6 * (K : ℝ) / r) ^ (r - 1) ≤ ((2 : ℝ) ^ (-9 : ℝ) * P) ^ (r - 1) :=
      pow_le_pow_left₀ (by positivity) h6Kr_base (r - 1)
    have hr1_R : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpow2 : ((2 : ℝ) ^ (-9 : ℝ) * P) ^ (r - 1) =
        (2 : ℝ) ^ (-9 * ((r : ℝ) - 1)) * P ^ ((r : ℝ) - 1) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-9 : ℝ)) (r - 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast P (r - 1), hr1_R]
    have hP_pow : P ^ ((r : ℝ) - 1) = ((d : ℝ) * n * L) / P := by
      dsimp only [P]
      have hdnL_pos : 0 < (d : ℝ) * n * L := by positivity
      rw [← Real.rpow_mul hdnL_pos.le,
        show (1 : ℝ) / r * ((r : ℝ) - 1) = 1 - (1 : ℝ) / r by field_simp [hr_pos.ne'],
        Real.rpow_sub hdnL_pos, Real.rpow_one]
    have hP_pow_ub : P ^ ((r : ℝ) - 1) ≤ (d : ℝ) * (n : ℝ) * L * (2 : ℝ) ^ (-(L / r)) := by
      rw [hP_pow, div_eq_mul_inv]
      have hinv : P⁻¹ ≤ (2 : ℝ) ^ (-(L / r)) := by
        refine le_trans (inv_anti₀ (by positivity) hP_ge) ?_
        rw [Real.rpow_neg (by norm_num)]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h_rdL : (r : ℝ) ^ 2 * (d : ℝ) * L ≤ (2 : ℝ) ^ ((5 / 2 : ℝ) * u) := by
      have hr2L : (r : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hr_pos.le (by linarith) 2
      have hL3 : L ^ 3 ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * u) := by
        calc
          L ^ 3 ≤ ((2 : ℝ) ^ (u / 2)) ^ 3 := pow_le_pow_left₀ (by linarith) hL_le_half 3
          _ = (2 : ℝ) ^ ((3 / 2 : ℝ) * u) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (u / 2)) 3, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
      have h1 : (r : ℝ) ^ 2 * (d : ℝ) * L ≤ L ^ 2 * (2 : ℝ) ^ u * L := by
        have h_rd : (r : ℝ) ^ 2 * (d : ℝ) ≤ L ^ 2 * (2 : ℝ) ^ u :=
          mul_le_mul hr2L hd_ub (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h_rd (by linarith)
      have h2 : L ^ 2 * (2 : ℝ) ^ u * L ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * u) * (2 : ℝ) ^ u := by
        rw [show L ^ 2 * (2 : ℝ) ^ u * L = L ^ 3 * (2 : ℝ) ^ u by ring]
        exact mul_le_mul_of_nonneg_right hL3 (by positivity)
      exact (h1.trans h2).trans_eq (by
        rw [← Real.rpow_add (by norm_num), show (3 / 2 : ℝ) * u + u = (5 / 2 : ℝ) * u by ring])
    have hamgm : (26 / 10 : ℝ) * u ≤ (7 / 2 : ℝ) * (r : ℝ) + L / (2 * (r : ℝ)) := by
      have hsq : ((7 / 2 : ℝ) * (r : ℝ) - L / (2 * (r : ℝ))) ^ 2 ≥ 0 := sq_nonneg _
      have hprod : ((7 / 2 : ℝ) * (r : ℝ)) * (L / (2 * (r : ℝ))) = (7 / 4 : ℝ) * L := by
        field_simp [hr_pos.ne']; ring
      have hsum_sq : 7 * L ≤ ((7 / 2 : ℝ) * (r : ℝ) + L / (2 * (r : ℝ))) ^ 2 := by
        linarith
      have h26 : ((26 / 10 : ℝ) * u) ^ 2 ≤ 7 * L := by
        calc
          ((26 / 10 : ℝ) * u) ^ 2 = (676 / 100 : ℝ) * u ^ 2 := by ring
          _ = (676 / 100 : ℝ) * L := by rw [hu_sq]
          _ ≤ 7 * L := by linarith
      have hle_sq := h26.trans hsum_sq
      by_contra hlt
      push Not at hlt
      have hpos_rhs : 0 ≤ (7 / 2 : ℝ) * (r : ℝ) + L / (2 * (r : ℝ)) := by positivity
      have hcontra := pow_lt_pow_left₀ hlt hpos_rhs (n := 2) (by decide)
      linarith
    have hexp_le : -9 * ((r : ℝ) - 1) + -(L / r) + (5 / 2 : ℝ) * u ≤
        -2 - (r : ℝ) - L / (2 * (r : ℝ)) := by
      have hr2_9 : (9 / 2 : ℝ) * r ≤ 9 * ((r : ℝ) - 1) := by linarith
      have hL_split : L / r = L / (2 * r) + L / (2 * r) := by field_simp [hr_pos.ne']; ring
      linarith
    calc
      (6 * (K : ℝ) / r) ^ (r - 1) * (r : ℝ) ^ 2
        ≤ (2 : ℝ) ^ (-9 * ((r : ℝ) - 1)) * P ^ ((r : ℝ) - 1) * (r : ℝ) ^ 2 := by
          rw [← hpow2]; exact mul_le_mul_of_nonneg_right hpow1 (by positivity)
      _ ≤ (2 : ℝ) ^ (-9 * ((r : ℝ) - 1)) * ((d : ℝ) * n * L * (2 : ℝ) ^ (-(L / r))) *
          (r : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_pow_ub (by positivity))
            (by positivity)
      _ = (n : ℝ) * ((r : ℝ) ^ 2 * (d : ℝ) * L) *
          ((2 : ℝ) ^ (-9 * ((r : ℝ) - 1)) * (2 : ℝ) ^ (-(L / r))) := by ring
      _ ≤ (n : ℝ) * (2 : ℝ) ^ ((5 / 2 : ℝ) * u) *
          ((2 : ℝ) ^ (-9 * ((r : ℝ) - 1)) * (2 : ℝ) ^ (-(L / r))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_rdL hn_pos.le) (by positivity)
      _ = (n : ℝ) * (2 : ℝ) ^ (-9 * ((r : ℝ) - 1) + -(L / r) + (5 / 2 : ℝ) * u) := by
          rw [mul_assoc (n : ℝ) ((2 : ℝ) ^ ((5 / 2 : ℝ) * u)), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 2; ring
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (-2 - (r : ℝ) - L / (2 * r)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
            hn_pos.le
      _ = (n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - L / (2 * r)) := by
          rw [show -2 - (r : ℝ) - L / (2 * r) = -2 + (-(r : ℝ) - L / (2 * r)) by ring,
            Real.rpow_add (by norm_num), show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num]
          ring
  have hdegSum_ub : ∀ m < K,
      (lbDegSum m r : ℝ) ≤ (n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - L / (2 * r)) :=
    fun m hm => lb_degSum_ub hr hm h2r_le_K h6Kr_pow_mul
  exact ⟨h2_400, h2r_le_K, hK_le_n32, hdegSum_ub, h6Kr_pow_mul, hK_ub, hP_ge, hLr_ge200⟩

private lemma lb_sum_nonlin_le {n r d : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (_h2_400 : 2 ^ 400 ≤ n) (h2r_le_K : 2 * r ≤ lbDim n r d)
    (_hK_le_n32 : lbDim n r d ≤ n / 32)
    (hLr_ge200 : (200 : ℝ) ≤ Real.logb 2 n / r)
    (h6Kr_pow_mul : (6 * (lbDim n r d : ℝ) / r) ^ (r - 1) * (r : ℝ) ^ 2 ≤
      (n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - Real.logb 2 n / (2 * r))) :
    let K := lbDim n r d
    (∑ m ∈ Finset.range K, 24 * (lbNonlinDegSum m r : ℝ)) ≤ (d : ℝ) * n / 16 := by
  intro K
  have hr_pos : (0 : ℝ) < r := by positivity
  have hd_pos : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) ≤ n := by positivity
  have heq_hs : ∑ m ∈ Finset.range K, lbNonlinDegSum m r =
      ∑ t ∈ Finset.range (r - 1), (r - t) * Nat.choose K (t + 1) := by
    dsimp only [lbNonlinDegSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, hockey_stick_sum_choose]
  have hterm_ub (t : ℕ) (ht : t ∈ Finset.range (r - 1)) :
      ((r - t : ℕ) : ℝ) * (Nat.choose K (t + 1) : ℝ) ≤ (r : ℝ) * (6 * (K : ℝ) / r) ^ (r - 1) := by
    have htr : t < r - 1 := Finset.mem_range.mp ht
    have hch : (Nat.choose K (t + 1) : ℝ) ≤ (3 * (K : ℝ) / (t + 1)) ^ (t + 1) := by
      simpa using choose_le_three_mul_div_pow K (t + 1) (by omega)
    have hmono : (3 * (K : ℝ) / (t + 1)) ^ (t + 1) ≤ (3 * (K : ℝ) / (r - 1)) ^ (r - 1) := by
      have h := three_mul_div_pow_le_of_le (by omega : 1 ≤ t + 1) (by omega : t + 1 ≤ r - 1)
        (by omega : r - 1 ≤ K)
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ r)] using h
    have hr_half : (3 * (K : ℝ) / (r - 1)) ^ (r - 1) ≤ (6 * (K : ℝ) / r) ^ (r - 1) := by
      have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      refine pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) ?_ (r - 1)
      have h1 : (r : ℝ) ≤ 2 * ((r : ℝ) - 1) := by linarith
      rw [div_le_div_iff₀ (by linarith) hr_pos]
      calc
        3 * (K : ℝ) * (r : ℝ) ≤ 3 * (K : ℝ) * (2 * ((r : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * (K : ℝ) * ((r : ℝ) - 1) := by ring
    exact mul_le_mul (by exact_mod_cast Nat.sub_le r t) (hch.trans (hmono.trans hr_half))
      (by positivity) hr_pos.le
  have hsum_nat_le : ((∑ m ∈ Finset.range K, lbNonlinDegSum m r : ℕ) : ℝ) ≤
      (r : ℝ) * ((r : ℝ) * (6 * (K : ℝ) / r) ^ (r - 1)) := by
    rw [heq_hs]
    have h1 : ((∑ t ∈ Finset.range (r - 1), (r - t) * Nat.choose K (t + 1) : ℕ) : ℝ) ≤
        ((r - 1 : ℕ) : ℝ) * ((r : ℝ) * (6 * (K : ℝ) / r) ^ (r - 1)) := by
      rw [Nat.cast_sum]
      simp_rw [Nat.cast_mul]
      have h := Finset.sum_le_sum hterm_ub
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
    exact h1.trans (mul_le_mul_of_nonneg_right hr1_le (by positivity))
  have heq : (r : ℝ) * ((r : ℝ) * (6 * (K : ℝ) / r) ^ (r - 1)) =
      (6 * (K : ℝ) / r) ^ (r - 1) * (r : ℝ) ^ 2 := by ring
  have h1 : (∑ m ∈ Finset.range K, 24 * (lbNonlinDegSum m r : ℝ)) ≤
      24 * ((n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - Real.logb 2 n / (2 * r))) := by
    rw [← Finset.mul_sum]
    have hcast : (∑ m ∈ Finset.range K, (lbNonlinDegSum m r : ℝ)) =
        ((∑ m ∈ Finset.range K, lbNonlinDegSum m r : ℕ) : ℝ) := by simp [Nat.cast_sum]
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (hsum_nat_le.trans (heq ▸ h6Kr_pow_mul)) (by norm_num)
  have hexp_100 : (2 : ℝ) ^ (-(r : ℝ) - Real.logb 2 n / (2 * r)) ≤ (2 : ℝ) ^ (-100 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h_eq : Real.logb 2 n / (2 * (r : ℝ)) = (Real.logb 2 n / r) / 2 := by ring
    have : (100 : ℝ) ≤ Real.logb 2 n / (2 * r) := by linarith
    linarith [show (0 : ℝ) ≤ r by positivity]
  have h2 : 24 * ((n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - Real.logb 2 n / (2 * r))) ≤
      24 * ((n : ℝ) / 4 * (2 : ℝ) ^ (-100 : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hexp_100 hn_pos]
  have h3 : 24 * ((n : ℝ) / 4 * (2 : ℝ) ^ (-100 : ℝ)) ≤ (d : ℝ) * n / 16 := by
    have h24 : 24 * (1 / 4 : ℝ) * (2 : ℝ) ^ (-100 : ℝ) ≤ 1 / 16 := by
      rw [show (-100 : ℝ) = -((100 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_right h24 hn_pos, mul_le_mul_of_nonneg_right hd_pos hn_pos]
  exact h1.trans (h2.trans h3)

private lemma lb_sum_lin_le {n r d : ℕ} (hr : 2 ≤ r)
    (hr_ub : (r : ℝ) ≤ lbc * Real.logb 2 n)
    (_hLr_ge200 : (200 : ℝ) ≤ Real.logb 2 n / r)
    (h2r_le_K : 2 * r ≤ lbDim n r d)
    (hK_ub : (lbDim n r d : ℝ) ≤
      2 * lbC * (r : ℝ) * (((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r))) :
    let L := Real.logb 2 n
    let K := lbDim n r d
    (∑ m ∈ Finset.range K, 2 * (lbDegSum m r : ℝ) / ((r : ℝ) + L / (2 * r))) ≤
      (d : ℝ) * n / 16 := by
  intro L K
  have hr_pos : (0 : ℝ) < r := by positivity
  have hL_pos : 0 < L := by
    have h_eq : lbc = 1 / 200 := rfl
    have hr_ub' : (r : ℝ) ≤ L / 200 := by rw [h_eq] at hr_ub; linarith
    have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hden_pos : 0 < (r : ℝ) + L / (2 * r) := by positivity
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [← div_eq_mul_inv]
  have heq_hs : (∑ m ∈ Finset.range K, (lbDegSum m r : ℝ)) =
      ∑ t ∈ Finset.range r, ((r - t : ℕ) : ℝ) * (Nat.choose K (t + 1) : ℝ) := by
    have hnat : ∑ m ∈ Finset.range K, lbDegSum m r =
        ∑ t ∈ Finset.range r, (r - t) * Nat.choose K (t + 1) := by
      dsimp only [lbDegSum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, hockey_stick_sum_choose]
    exact_mod_cast hnat
  have hterm_ub (t : ℕ) (ht : t ∈ Finset.range r) :
      ((r - t : ℕ) : ℝ) * (Nat.choose K (t + 1) : ℝ) ≤ (r : ℝ) * (3 * (K : ℝ) / r) ^ r := by
    have htr : t < r := Finset.mem_range.mp ht
    have hch : (Nat.choose K (t + 1) : ℝ) ≤ (3 * (K : ℝ) / (t + 1)) ^ (t + 1) := by
      simpa using choose_le_three_mul_div_pow K (t + 1) (by omega)
    have hmono : (3 * (K : ℝ) / (t + 1)) ^ (t + 1) ≤ (3 * (K : ℝ) / r) ^ r := by
      have h := three_mul_div_pow_le_of_le (by omega : 1 ≤ t + 1) (by omega : t + 1 ≤ r)
        (by omega : r ≤ K)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    exact mul_le_mul (by exact_mod_cast Nat.sub_le r t) (hch.trans hmono)
      (by positivity) hr_pos.le
  have hsum_le : (∑ m ∈ Finset.range K, (lbDegSum m r : ℝ)) ≤
      (r : ℝ) ^ 2 * (3 * (K : ℝ) / r) ^ r := by
    rw [heq_hs]
    have h1 := (Finset.sum_le_sum hterm_ub).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    linarith [h1]
  let P : ℝ := ((d : ℝ) * n * L) ^ ((1 : ℝ) / r)
  have h3Kr : (3 * (K : ℝ) / r) ^ r ≤ (6 * lbC) ^ r * ((d : ℝ) * n * L) := by
    have hbase : 3 * (K : ℝ) / r ≤ 6 * lbC * P := (div_le_iff₀ hr_pos).mpr (by nlinarith [hK_ub])
    refine (pow_le_pow_left₀ (by positivity) hbase r).trans ?_
    rw [mul_pow, ← Real.rpow_natCast P r]
    dsimp only [P]
    rw [← Real.rpow_mul (by positivity), show ((1 : ℝ) / r) * r = 1 by field_simp [hr_pos.ne'],
      Real.rpow_one]
  have hnum_le : 2 * ∑ m ∈ Finset.range K, (lbDegSum m r : ℝ) ≤
      2 * ((r : ℝ) ^ 2 * ((6 * lbC) ^ r * ((d : ℝ) * n * L))) := by
    nlinarith [mul_le_mul_of_nonneg_left h3Kr (by positivity : 0 ≤ (r : ℝ) ^ 2)]
  have hdiv_ub : 2 * ((r : ℝ) ^ 2 * ((6 * lbC) ^ r * ((d : ℝ) * n * L))) /
      ((r : ℝ) + L / (2 * r)) ≤ (d : ℝ) * n / 16 := by
    have hL2r_le : L / (2 * r) ≤ (r : ℝ) + L / (2 * r) := by linarith
    have h1 : 2 * ((r : ℝ) ^ 2 * ((6 * lbC) ^ r * ((d : ℝ) * n * L))) /
        ((r : ℝ) + L / (2 * r)) ≤
        2 * ((r : ℝ) ^ 2 * ((6 * lbC) ^ r * ((d : ℝ) * n * L))) / (L / (2 * r)) :=
      div_le_div_of_nonneg_left (by positivity [show (0 : ℝ) ≤ lbC by norm_num [lbC]])
        (by positivity) hL2r_le
    have heq_cancel : 2 * ((r : ℝ) ^ 2 * ((6 * lbC) ^ r * ((d : ℝ) * n * L))) / (L / (2 * r)) =
        (4 * (r : ℝ) ^ 3 * (6 * lbC) ^ r) * ((d : ℝ) * n) := by
      rw [div_div_eq_mul_div,
        show 2 * ((r : ℝ) ^ 2 * ((6 * lbC) ^ r * ((d : ℝ) * n * L))) * (2 * r) =
          (4 * (r : ℝ) ^ 3 * (6 * lbC) ^ r * ((d : ℝ) * n)) * L by ring,
        mul_div_cancel_right₀ _ hL_pos.ne']
    refine h1.trans (heq_cancel ▸ ?_)
    have h4cube := four_cube_mul_ratio_le r hr
    have hmul := mul_le_mul_of_nonneg_right h4cube (by positivity : 0 ≤ (d : ℝ) * n)
    linarith
  exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans hdiv_ub

/-- All arithmetic invariants needed by `LowerBound.lean` for step-by-step extension. -/
theorem lowerBound_step_bounds {n r d : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hr_ub : (r : ℝ) ≤ lbc * Real.logb 2 n)
    (hd_ub : (d : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n)) :
    2 ^ 400 ≤ n ∧
    2 * r ≤ lbDim n r d ∧
    lbDim n r d ≤ n / 32 ∧
    (∀ m < lbDim n r d,
      (lbDegSum m r : ℝ) ≤ (n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - Real.logb 2 n / (2 * r))) ∧
    (∀ m < lbDim n r d, lbDegSum m r < n / 2) ∧
    (∀ m < lbDim n r d,
      (r : ℝ) + Real.logb 2 n / (2 * r) ≤ Real.logb 2 (((n / 2 : ℕ) : ℝ) / lbDegSum m r)) ∧
    ((∑ m ∈ Finset.range (lbDim n r d),
        (24 * (lbNonlinDegSum m r : ℝ) +
          2 * (lbDegSum m r : ℝ) / ((r : ℝ) + Real.logb 2 n / (2 * r)) + 2)) ≤
      (d : ℝ) * n / 4) := by
  let L := Real.logb 2 n
  let K := lbDim n r d
  obtain ⟨h2_400, h2r_le_K, hK_le_n32, hdegSum_ub, h6Kr_pow_mul, hK_ub, _hP_ge, hLr_ge200⟩ :=
    lb_core_bounds hd hr hr_ub hd_ub
  have hdeg_lt_half : ∀ m < K, lbDegSum m r < n / 2 := by
    intro m hm
    have h1 := hdegSum_ub m hm
    have hr_pos : (0 : ℝ) < r := by positivity
    have hL_pos : 0 < L := by
      have h_eq : lbc = 1 / 200 := rfl
      have hr_ub' : (r : ℝ) ≤ L / 200 := by rw [h_eq] at hr_ub; linarith
      have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hpow_le1 : (2 : ℝ) ^ (-(r : ℝ) - L / (2 * r)) ≤ 1 := by
      rw [← Real.rpow_zero 2]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : 0 ≤ L / (2 * r) := by positivity
      linarith
    have h2 : (lbDegSum m r : ℝ) ≤ (n : ℝ) / 4 :=
      h1.trans (mul_le_of_le_one_right (by positivity) hpow_le1)
    have h4n : 4 * lbDegSum m r ≤ n := by exact_mod_cast (by linarith : 4 * (lbDegSum m r : ℝ) ≤ n)
    omega
  have hlog_lb : ∀ m < K,
      (r : ℝ) + L / (2 * r) ≤ Real.logb 2 (((n / 2 : ℕ) : ℝ) / lbDegSum m r) := by
    intro m hm
    have hDm_pos : 0 < lbDegSum m r := by
      dsimp only [lbDegSum]
      have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      have h0_pos : 0 < (r - 0) * Nat.choose m 0 := by simp; omega
      exact lt_of_lt_of_le h0_pos
        (Finset.single_le_sum (f := fun t => (r - t) * Nat.choose m t)
          (fun _ _ => Nat.zero_le _) h0)
    have hDm_posR : (0 : ℝ) < lbDegSum m r := by exact_mod_cast hDm_pos
    have h4_n : 4 ≤ n := by
      have h4K : 4 ≤ K := by omega
      have h32K : K * 32 ≤ n := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mp hK_le_n32
      exact le_trans (by omega : 4 ≤ K * 32) h32K
    have hn2_ge : (n : ℝ) / 4 ≤ (n / 2 : ℕ) := by
      have hdiv := Nat.div_add_mod n 2
      have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
      have h1 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        have : n ≤ 2 * (n / 2) + 1 := Nat.le_trans hdiv.symm.le (Nat.add_le_add_left
          (Nat.le_of_lt_succ hmod) _)
        exact_mod_cast this
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast h4_n
      linarith
    have hratio : (2 : ℝ) ^ ((r : ℝ) + L / (2 * r)) ≤ ((n / 2 : ℕ) : ℝ) / lbDegSum m r := by
      rw [le_div_iff₀ hDm_posR]
      have hmul := mul_le_mul_of_nonneg_left (hdegSum_ub m hm)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) + L / (2 * r)))
      have hpow_cancel :
          (2 : ℝ) ^ ((r : ℝ) + L / (2 * r)) * (2 : ℝ) ^ (-(r : ℝ) - L / (2 * r)) = 1 := by
        rw [← Real.rpow_add (by norm_num),
          show ((r : ℝ) + L / (2 * r)) + (-(r : ℝ) - L / (2 * r)) = 0 by ring, Real.rpow_zero]
      have hcalc : (2 : ℝ) ^ ((r : ℝ) + L / (2 * r)) * (lbDegSum m r : ℝ) ≤ (n : ℝ) / 4 := by
        calc
          (2 : ℝ) ^ ((r : ℝ) + L / (2 * r)) * (lbDegSum m r : ℝ)
            ≤ (2 : ℝ) ^ ((r : ℝ) + L / (2 * r)) *
              ((n : ℝ) / 4 * (2 : ℝ) ^ (-(r : ℝ) - L / (2 * r))) := hmul
          _ = (n : ℝ) / 4 * ((2 : ℝ) ^ ((r : ℝ) + L / (2 * r)) *
              (2 : ℝ) ^ (-(r : ℝ) - L / (2 * r))) := by ring
          _ = (n : ℝ) / 4 := by rw [hpow_cancel, mul_one]
      exact hcalc.trans hn2_ge
    have hn2_pos : 1 ≤ n / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (le_trans (by decide : 1 * 2 ≤ 4) h4_n)
    exact (Real.le_logb_iff_rpow_le (by norm_num)
      (div_pos (by exact_mod_cast hn2_pos) hDm_posR)).mpr hratio
  have hsum_nonlin :
      (∑ m ∈ Finset.range K, 24 * (lbNonlinDegSum m r : ℝ)) ≤ (d : ℝ) * n / 16 :=
    lb_sum_nonlin_le hd hr h2_400 h2r_le_K hK_le_n32 hLr_ge200 h6Kr_pow_mul
  have hsum_lin :
      (∑ m ∈ Finset.range K, 2 * (lbDegSum m r : ℝ) / ((r : ℝ) + L / (2 * r))) ≤
        (d : ℝ) * n / 16 :=
    lb_sum_lin_le hr hr_ub hLr_ge200 h2r_le_K hK_ub
  have hsum_two : (∑ _m ∈ Finset.range K, (2 : ℝ)) ≤ (d : ℝ) * n / 16 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK32 : (K : ℝ) ≤ (n : ℝ) / 32 := by
      have : 32 * (K : ℝ) ≤ n := by exact_mod_cast (by
        calc
          32 * K ≤ 32 * (n / 32) := Nat.mul_le_mul_left 32 hK_le_n32
          _ ≤ n := Nat.mul_div_le n 32)
      linarith
    have hd_pos : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdn : (n : ℝ) ≤ (d : ℝ) * n := le_mul_of_one_le_left (by positivity) hd_pos
    linarith
  refine ⟨h2_400, h2r_le_K, hK_le_n32, hdegSum_ub, hdeg_lt_half, hlog_lb, ?_⟩
  calc
    ∑ m ∈ Finset.range K,
        (24 * (lbNonlinDegSum m r : ℝ) +
          2 * (lbDegSum m r : ℝ) / ((r : ℝ) + L / (2 * r)) + 2)
      = (∑ m ∈ Finset.range K, 24 * (lbNonlinDegSum m r : ℝ)) +
          (∑ m ∈ Finset.range K, 2 * (lbDegSum m r : ℝ) / ((r : ℝ) + L / (2 * r))) +
          (∑ _m ∈ Finset.range K, (2 : ℝ)) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ (d : ℝ) * n / 16 + (d : ℝ) * n / 16 + (d : ℝ) * n / 16 :=
        add_le_add (add_le_add hsum_nonlin hsum_lin) hsum_two
    _ ≤ (d : ℝ) * n / 4 := by
        have : (0 : ℝ) ≤ (d : ℝ) * n := by positivity
        linarith

end Papers.lipics_icalp_2022_10
