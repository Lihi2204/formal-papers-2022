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
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Logarithmic Bounds for Low-Weight Chevalley-Warning (Theorem 4)

Self-contained binomial and logarithmic inequalities used to derive `theorem_4_repaired`
from `theorem_5_2`.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Finset

theorem card_finset_card_le_eq_sum_choose (n k : ℕ) :
    #{S : Finset (Fin n) | #S ≤ k} = ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
  classical
  have huniv : Finset.univ.filter (fun S : Finset (Fin n) => #S ≤ k) =
      (Finset.range (k + 1)).biUnion
        (fun j => Finset.univ.filter fun S : Finset (Fin n) => #S = j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨#S, h, rfl⟩, fun ⟨j, hj, hS⟩ => hS ▸ hj⟩
  rw [huniv, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hpc := Finset.card_powersetCard j (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at hpc
    rw [← hpc]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  · intro i _ j _ hij
    exact Finset.disjoint_filter.mpr fun S _ h1 h2 => hij (h1.symm.trans h2)

private theorem sum_choose_le_two_mul {n s : ℕ} (hs : 3 * s ≤ n) :
    ∑ j ∈ Finset.range (s + 1), Nat.choose n j ≤ 2 * Nat.choose n s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (by omega)
    have hsucc : Nat.choose n (s + 1) * (s + 1) = Nat.choose n s * (n - s) :=
      Nat.choose_succ_right_eq n s
    have h2 : 2 * Nat.choose n s ≤ Nat.choose n (s + 1) := by
      have h2le : 2 * (s + 1) ≤ n - s := by omega
      nlinarith
    omega

private theorem choose_add_mul_choose_eq (n s t : ℕ) (hst : s ≤ t) (_htn : t ≤ n) :
    Nat.choose n t * Nat.choose t s = Nat.choose n s * Nat.choose (n - s) (t - s) := by
  have h1 := Nat.choose_mul hst (n := n)
  simpa [mul_comm] using h1

private theorem factorial_cast_eq_prod_range (k : ℕ) :
    (Nat.factorial k : ℝ) = ∏ j ∈ Finset.range k, ((k : ℝ) - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    have hstep : ∏ x ∈ Finset.range k, ((↑(k + 1) : ℝ) - ↑(x + 1)) =
        ∏ x ∈ Finset.range k, ((k : ℝ) - x) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      push_cast; ring
    rw [hstep, ← ih, Nat.factorial_succ, Nat.cast_mul]
    simp [mul_comm]

private theorem choose_ge_three_halves_mul_div_pow (N k : ℕ) (hk : 1 ≤ k) (h2k : 2 * k ≤ N) :
    (3 / 2 : ℝ) ^ (k / 2) * ((N : ℝ) / k) ^ k ≤ (Nat.choose N k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN_ge : (2 : ℝ) * k ≤ N := by exact_mod_cast h2k
  have hprod : (Nat.choose N k : ℝ) =
      ∏ j ∈ Finset.range k, (((N : ℝ) - j) / ((k : ℝ) - j)) := by
    have hnat : Nat.choose N k * Nat.factorial k = ∏ j ∈ Finset.range k, (N - j) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hfac := factorial_cast_eq_prod_range k
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hcast : (Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) =
        ∏ j ∈ Finset.range k, ((N : ℝ) - j) := by
      rw [← Nat.cast_mul, hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj_lt : j < N := (Finset.mem_range.mp hj).trans_le (by omega)
      rw [Nat.cast_sub hj_lt.le]
    have hcast' := (eq_div_iff hfac_ne).mpr hcast
    rw [hcast', hfac, Finset.prod_div_distrib]
  rw [hprod]
  let w : ℕ → ℝ := fun j => if k - k / 2 ≤ j then (3 / 2 : ℝ) * ((N : ℝ) / k) else (N : ℝ) / k
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      w j ≤ ((N : ℝ) - j) / ((k : ℝ) - j) := by
    have hjk : j < k := Finset.mem_range.mp hj
    have hkj_pos : (0 : ℝ) < (k : ℝ) - j := by
      have : (j : ℝ) < k := by exact_mod_cast hjk
      linarith
    have hkj_le : (k : ℝ) - j ≤ k := by linarith [show (0 : ℝ) ≤ j by positivity]
    have hNk_nonneg : (0 : ℝ) ≤ (N : ℝ) - k := by linarith
    have hid : ((N : ℝ) - j) / ((k : ℝ) - j) = 1 + ((N : ℝ) - k) / ((k : ℝ) - j) := by
      field_simp [hkj_pos.ne']; ring
    rw [hid]
    dsimp only [w]
    split_ifs with htop
    · have hkj_half : (k : ℝ) - j ≤ (k : ℝ) / 2 := by
        have h1 : ((k - j : ℕ) : ℝ) ≤ (k / 2 : ℕ) := by exact_mod_cast (by omega : k - j ≤ k / 2)
        have h2R : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ k := by
          exact_mod_cast Nat.mul_div_le k 2
        have hsub : (k : ℝ) - j = ((k - j : ℕ) : ℝ) := by exact_mod_cast (Nat.cast_sub hjk.le).symm
        linarith
      have hdiv_ge : ((N : ℝ) - k) / ((k : ℝ) / 2) ≤ ((N : ℝ) - k) / ((k : ℝ) - j) :=
        div_le_div_of_nonneg_left hNk_nonneg hkj_pos hkj_half
      have h2N : (3 / 2 : ℝ) * ((N : ℝ) / k) ≤ 1 + ((N : ℝ) - k) / ((k : ℝ) / 2) := by
        have hval : 1 + ((N : ℝ) - k) / ((k : ℝ) / 2) = 2 * ((N : ℝ) / k) - 1 := by
          field_simp [hk0.ne']; ring
        rw [hval]
        have h2le : 2 ≤ (N : ℝ) / k := (le_div_iff₀ hk0).mpr hN_ge
        linarith
      linarith
    · have hdiv_ge : ((N : ℝ) - k) / k ≤ ((N : ℝ) - k) / ((k : ℝ) - j) :=
        div_le_div_of_nonneg_left hNk_nonneg hkj_pos hkj_le
      have hval : 1 + ((N : ℝ) - k) / k = (N : ℝ) / k := by
        field_simp [hk0.ne']; ring
      linarith [hval]
  have hprod_le : (∏ j ∈ Finset.range k, w j) ≤
      ∏ j ∈ Finset.range k, (((N : ℝ) - j) / ((k : ℝ) - j)) :=
    Finset.prod_le_prod₀ (fun j hj => by dsimp only [w]; split_ifs <;> positivity) hterm
  refine le_trans ?_ hprod_le
  have hw_split : ∏ j ∈ Finset.range k, w j =
      (∏ j ∈ Finset.range k, (if k - k / 2 ≤ j then (3 / 2 : ℝ) else 1)) *
        ((N : ℝ) / k) ^ k := by
    have hmul : ∀ j ∈ Finset.range k,
        w j = (if k - k / 2 ≤ j then (3 / 2 : ℝ) else 1) * ((N : ℝ) / k) := fun j _ => by
      dsimp only [w]; split_ifs <;> ring
    rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hw_split]
  have hpow32 : ∏ j ∈ Finset.range k, (if k - k / 2 ≤ j then (3 / 2 : ℝ) else 1) =
      (3 / 2 : ℝ) ^ (k / 2) := by
    have hfilt : (Finset.range k).filter (fun j => k - k / 2 ≤ j) =
        Finset.Ico (k - k / 2) k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.range k)
      (p := fun j => k - k / 2 ≤ j)]
    have h1 : ∏ j ∈ (Finset.range k).filter (fun j => k - k / 2 ≤ j),
        (if k - k / 2 ≤ j then (3 / 2 : ℝ) else 1) = (3 / 2 : ℝ) ^ (k / 2) := by
      have hc : ((Finset.range k).filter (fun j => k - k / 2 ≤ j)).card = k / 2 := by
        rw [hfilt, Nat.card_Ico]; omega
      calc
        ∏ j ∈ (Finset.range k).filter (fun j => k - k / 2 ≤ j),
            (if k - k / 2 ≤ j then (3 / 2 : ℝ) else 1)
          = ∏ _j ∈ (Finset.range k).filter (fun j => k - k / 2 ≤ j), (3 / 2 : ℝ) :=
            Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        _ = (3 / 2 : ℝ) ^ (k / 2) := by rw [Finset.prod_const, hc]
    have h2 : ∏ j ∈ (Finset.range k).filter (fun j => ¬ (k - k / 2 ≤ j)),
        (if k - k / 2 ≤ j then (3 / 2 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one]
  rw [hpow32]

private theorem choose_le_sixteen_pow (t s : ℕ) (hst : s ≤ t) :
    (Nat.choose t s : ℝ) ≤ (16 : ℝ) ^ s * (16 / 15 : ℝ) ^ (t - s) := by
  have hterm : (Nat.choose t s : ℝ) * (1 / 15 : ℝ) ^ s ≤
      ∑ m ∈ Finset.range (t + 1), (Nat.choose t m : ℝ) * (1 / 15 : ℝ) ^ m := by
    have hs_mem : s ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    exact Finset.single_le_sum (f := fun m => (Nat.choose t m : ℝ) * (1 / 15 : ℝ) ^ m)
      (fun m _ => by positivity) hs_mem
  have hsum_eq : (∑ m ∈ Finset.range (t + 1), (Nat.choose t m : ℝ) * (1 / 15 : ℝ) ^ m) =
      (16 / 15 : ℝ) ^ t := by
    have h1'' : (1 / 15 + 1 : ℝ) ^ t = ∑ m ∈ Finset.range (t + 1),
        (1 / 15 : ℝ) ^ m * (1 : ℝ) ^ (t - m) * Nat.choose t m := add_pow (1 / 15 : ℝ) (1 : ℝ) t
    simp only [one_pow, mul_one] at h1''
    rw [show (1 / 15 + 1 : ℝ) = 16 / 15 by norm_num] at h1''
    rw [h1'']
    refine Finset.sum_congr rfl fun m _ => by ring
  have hle_t : (Nat.choose t s : ℝ) ≤ (15 : ℝ) ^ s * (16 / 15 : ℝ) ^ t := by
    have := hterm.trans_eq hsum_eq
    have h15 : (0 : ℝ) < (15 : ℝ) ^ s := by positivity
    rw [one_div, inv_pow, mul_inv_le_iff₀ h15] at this
    linarith [mul_comm ((15 : ℝ) ^ s) ((16 / 15 : ℝ) ^ t)]
  have hts : t = s + (t - s) := (Nat.add_sub_cancel' hst).symm
  have h16 : (15 : ℝ) ^ s * (16 / 15 : ℝ) ^ s = (16 : ℝ) ^ s := by
    rw [← mul_pow]; norm_num
  conv_rhs at hle_t => rw [hts, pow_add, ← mul_assoc, h16]
  exact hle_t

private theorem phi_concave_min {n a b u : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b)
    (hn : 0 < n) :
    min (a * Real.logb 2 (n / a)) (b * Real.logb 2 (n / b)) ≤ u * Real.logb 2 (n / u) := by
  rcases eq_or_lt_of_le hau with rfl | hau'
  · exact min_le_left _ _
  rcases eq_or_lt_of_le hub with rfl | hub'
  · exact min_le_right _ _
  have hu : 0 < u := ha.trans hau'
  have hb : 0 < b := hu.trans hub'
  have hba : 0 < b - a := by linarith
  let lam : ℝ := (u - a) / (b - a)
  have hu_eq : u = (1 - lam) * a + lam * b := by
    dsimp only [lam]; field_simp [hba.ne']; ring
  let p : ℝ := (1 - lam) * a / u
  let q : ℝ := lam * b / u
  have hp0 : 0 ≤ p := by
    have : 0 ≤ 1 - lam := by dsimp only [lam]; rw [sub_nonneg, div_le_one hba]; linarith
    positivity
  have hq0 : 0 ≤ q := by
    have : 0 ≤ lam := by dsimp only [lam]; positivity
    positivity
  have hlog_ineq : p * Real.log (u / a) + q * Real.log (u / b) ≤ 0 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu ha)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hu hb)
    have hcomb : p * (u / a - 1) + q * (u / b - 1) = 0 := by
      dsimp only [p, q, lam]
      field_simp [hu.ne', ha.ne', hb.ne', hba.ne']
      ring
    nlinarith [mul_le_mul_of_nonneg_left h1 hp0, mul_le_mul_of_nonneg_left h2 hq0]
  have hlog_split : (1 - lam) * (a * Real.log (n / a)) + lam * (b * Real.log (n / b)) ≤
      u * Real.log (n / u) := by
    have hln_a : Real.log (n / a) = Real.log (n / u) + Real.log (u / a) := by
      rw [← Real.log_mul (div_pos hn hu).ne' (div_pos hu ha).ne']
      congr 1; field_simp [hu.ne']
    have hln_b : Real.log (n / b) = Real.log (n / u) + Real.log (u / b) := by
      rw [← Real.log_mul (div_pos hn hu).ne' (div_pos hu hb).ne']
      congr 1; field_simp [hu.ne']
    have hmul := mul_le_mul_of_nonneg_left hlog_ineq hu.le
    have h0' : u * (p * Real.log (u / a) + q * Real.log (u / b)) =
        (1 - lam) * a * Real.log (u / a) + lam * b * Real.log (u / b) := by
      dsimp only [p, q]; field_simp [hu.ne']
    have hrew : (1 - lam) * (a * Real.log (n / a)) + lam * (b * Real.log (n / b)) =
        ((1 - lam) * a + lam * b) * Real.log (n / u) +
          ((1 - lam) * a * Real.log (u / a) + lam * b * Real.log (u / b)) := by
      rw [hln_a, hln_b]; ring
    rw [hrew, ← hu_eq, ← h0']
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_split : (1 - lam) * (a * Real.logb 2 (n / a)) +
      lam * (b * Real.logb 2 (n / b)) ≤ u * Real.logb 2 (n / u) := by
    simp only [Real.logb]
    have := div_le_div_of_nonneg_right hlog_split hlog2.le
    linarith [show ((1 - lam) * (a * Real.log (n / a)) +
        lam * (b * Real.log (n / b))) / Real.log 2 =
      (1 - lam) * (a * (Real.log (n / a) / Real.log 2)) +
        lam * (b * (Real.log (n / b) / Real.log 2)) by ring,
      show u * Real.log (n / u) / Real.log 2 = u * (Real.log (n / u) / Real.log 2) by ring]
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; positivity
  have hlam1 : lam ≤ 1 := by dsimp only [lam]; rw [div_le_one hba]; linarith
  have hmin : min (a * Real.logb 2 (n / a)) (b * Real.logb 2 (n / b)) ≤
      (1 - lam) * (a * Real.logb 2 (n / a)) + lam * (b * Real.logb 2 (n / b)) := by
    nlinarith [min_le_left (a * Real.logb 2 (n / a)) (b * Real.logb 2 (n / b)),
      min_le_right (a * Real.logb 2 (n / a)) (b * Real.logb 2 (n / b))]
  exact hmin.trans hlogb_split

private theorem phi_diff_third {n a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb3 : b ≤ n / 3)
    (hn : 0 < n) :
    (b - a) * (Real.logb 2 3 - 1 / Real.log 2) ≤
      b * Real.logb 2 (n / b) - a * Real.logb 2 (n / a) := by
  have hb : 0 < b := ha.trans_le hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln_ba : a * Real.log (b / a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
    have heq : a * (b / a - 1) = b - a := by field_simp [ha.ne']
    linarith [heq]
  have hln_nb : Real.log 3 ≤ Real.log (n / b) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hb).mpr (by linarith))
  have hdiff_ln : b * Real.log (n / b) - a * Real.log (n / a) =
      (b - a) * Real.log (n / b) - a * Real.log (b / a) := by
    have hna : Real.log (n / a) = Real.log (n / b) + Real.log (b / a) := by
      rw [← Real.log_mul (div_pos hn hb).ne' (div_pos hb ha).ne']
      congr 1; field_simp [hb.ne']
    rw [hna]; ring
  have hstep : (b - a) * (Real.log 3 - 1) ≤ b * Real.log (n / b) - a * Real.log (n / a) := by
    rw [hdiff_ln]
    have hba0 : 0 ≤ b - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hln_nb hba0]
  have hdiv := div_le_div_of_nonneg_right hstep hlog2.le
  simp only [Real.logb]
  linarith [show (b - a) * (Real.log 3 - 1) / Real.log 2 =
    (b - a) * (Real.log 3 / Real.log 2 - 1 / Real.log 2) by ring,
    show (b * Real.log (n / b) - a * Real.log (n / a)) / Real.log 2 =
      b * (Real.log (n / b) / Real.log 2) - a * (Real.log (n / a) / Real.log 2) by ring]

private lemma eight_d_sub_three_n_logb {D n : ℝ} (hD : 0 < D) (h2D : 2 * D < n)
    (h38 : 3 * n < 8 * D) (hlog2_gt : 0.69 < Real.log 2) :
    (8 * D - 3 * n) * Real.logb 2 (n / D) ≤ 2 * D := by
  have hn : 0 < n := by linarith
  have hy_pos : 0 < n - 2 * D := by linarith
  have hln2_pos : 0 < Real.log 2 := by linarith
  have hln_ub : Real.log (n / D) ≤ Real.log 2 + (n / (2 * D) - 1) := by
    rw [show n / D = 2 * (n / (2 * D)) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < n / (2 * D))]
  have hmul := mul_le_mul_of_nonneg_left hln_ub (by linarith : 0 ≤ 8 * D - 3 * n)
  rw [Real.logb, mul_div_assoc', div_le_iff₀ hln2_pos]
  refine hmul.trans ?_
  have hrhs : (8 * D - 3 * n) * (Real.log 2 + (n / (2 * D) - 1)) - 2 * D * Real.log 2 =
      ((8 * D - 3 * n) * (n - 2 * D) - 2 * D * (3 * n - 6 * D) * Real.log 2) / (2 * D) := by
    field_simp [hD.ne']
    ring
  suffices hnum : (8 * D - 3 * n) * (n - 2 * D) ≤ 2 * D * (3 * n - 6 * D) * Real.log 2 by
    have hdiv_le : ((8 * D - 3 * n) * (n - 2 * D) - 2 * D * (3 * n - 6 * D) * Real.log 2) /
        (2 * D) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnum) (by positivity)
    linarith
  have h1 : (8 * D - 3 * n) * (n - 2 * D) ≤ (2 * D) * (n - 2 * D) :=
    mul_le_mul_of_nonneg_right (by linarith) hy_pos.le
  have h2 : (2 * D) * (n - 2 * D) ≤ 2 * D * (3 * (n - 2 * D)) * Real.log 2 := by
    have hprod_nn : 0 ≤ (2 * D) * (n - 2 * D) := by positivity
    calc
      (2 * D) * (n - 2 * D) = (2 * D) * (n - 2 * D) * 1 := by ring
      _ ≤ (2 * D) * (n - 2 * D) * (3 * Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hprod_nn
      _ = 2 * D * (3 * (n - 2 * D)) * Real.log 2 := by ring
  exact h1.trans (h2.trans_eq (by ring))

private lemma logb_two_three_halves_ge : (0.58 : ℝ) ≤ Real.logb 2 (3 / 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  have hstep : (2 : ℝ) ^ (0.58 : ℝ) ≤ (2 : ℝ) ^ (7 / 12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine hstep.trans ?_
  rw [← Real.rpow_le_rpow_iff (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (7 / 12 : ℝ))
    (by positivity : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) < 12),
    ← Real.rpow_mul (by norm_num),
    show (7 / 12 : ℝ) * 12 = ((7 : ℕ) : ℝ) by norm_num,
    show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  norm_num

private lemma logb_two_three_ge : (1.58 : ℝ) ≤ Real.logb 2 3 := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  have hstep : (2 : ℝ) ^ (1.58 : ℝ) ≤ (2 : ℝ) ^ (19 / 12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine hstep.trans ?_
  rw [← Real.rpow_le_rpow_iff (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (19 / 12 : ℝ))
    (by positivity : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 12),
    ← Real.rpow_mul (by norm_num),
    show (19 / 12 : ℝ) * 12 = ((19 : ℕ) : ℝ) by norm_num,
    show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  norm_num

private lemma theorem_4_ineq_s0 {n D Δ t : ℕ} (hD1 : 1 ≤ D) (h2D : 2 * D < n)
    (ht_pos : (D : ℝ) / Real.logb 2 ((n : ℝ) / D) < t) (h2t : 2 * t < n)
    (hw3_lt : n = 3 → D = 1 → (3 : ℝ) ≤ 24 * Δ + 2 / Real.logb 2 ((3 : ℝ) / 1) + 2 → False) :
    2 ^ (D + 1) ≤ Nat.choose n t := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hDn_gt : (1 : ℝ) < (n : ℝ) / D :=
    (one_lt_div hD_pos).mpr (by exact_mod_cast (by omega : D < n))
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) / D) := Real.logb_pos (by norm_num) hDn_gt
  let k₀ : ℝ := (D : ℝ) / Real.logb 2 ((n : ℝ) / D)
  have hk₀_pos : 0 < k₀ := div_pos hD_pos hlog_pos
  have ht1_ge : 1 ≤ t := by
    have : (0 : ℝ) < t := hk₀_pos.trans ht_pos
    have hceil : (0 : ℤ) < t := by exact_mod_cast this
    omega
  rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t) with rfl | rfl | rfl | ht4
  · have hlog_gtD : (D : ℝ) < Real.logb 2 ((n : ℝ) / D) := by
      rw [Nat.cast_one] at ht_pos; exact (div_lt_one hlog_pos).mp ht_pos
    have hn_gt : (D : ℝ) * (2 : ℝ) ^ D < n := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast,
        lt_div_iff₀ hD_pos] at hlog_gtD
      linarith
    by_cases hD2 : 2 ≤ D
    · have : (2 : ℝ) ^ (D + 1) < n := by
        have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ D by positivity,
          show (2 : ℝ) ^ (D + 1) = 2 * (2 : ℝ) ^ D by rw [pow_succ']]
      have hn_gt' : 2 ^ (D + 1) < n := by exact_mod_cast this
      simpa [Nat.choose_one_right] using hn_gt'.le
    · have hD_eq1 : D = 1 := by omega
      have hn4 : 4 ≤ n := by
        by_contra hlt4
        have hn3 : n = 3 := by omega
        have hlog3' : Real.logb 2 ((3 : ℝ) / 1) ≤ 2 := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
        have h2d : 1 ≤ 2 / Real.logb 2 ((3 : ℝ) / 1) := by
          have hp : 0 < Real.logb 2 ((3 : ℝ) / 1) := Real.logb_pos (by norm_num) (by norm_num)
          rw [le_div_iff₀ hp]; linarith
        exact hw3_lt hn3 hD_eq1 (by linarith [show (0 : ℝ) ≤ 24 * Δ by positivity])
      rw [hD_eq1, Nat.choose_one_right]; omega
  · have hk0_lt2 : k₀ < 2 := by rw [Nat.cast_ofNat] at ht_pos; exact ht_pos
    have hn5 : 5 ≤ n := by omega
    by_cases hD2' : D ≤ 2
    · have hch : Nat.choose 5 2 ≤ Nat.choose n 2 := Nat.choose_le_choose 2 hn5
      have h52 : Nat.choose 5 2 = 10 := by decide
      have hpow_le : 2 ^ (D + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hD3 : 3 ≤ D := by omega
      have hlog_gt : (D : ℝ) / 2 < Real.logb 2 ((n : ℝ) / D) := by
        dsimp only [k₀] at hk0_lt2
        linarith [(div_lt_iff₀ hlog_pos).mp hk0_lt2]
      have hn_gt : (D : ℝ) * (2 : ℝ) ^ ((D : ℝ) / 2) < n := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), lt_div_iff₀ hD_pos] at hlog_gt
        linarith
      have hn7 : 7 ≤ n := by
        have h1le : (1 : ℝ) ≤ (D : ℝ) / 2 := by
          have : (3 : ℝ) ≤ D := by exact_mod_cast hD3
          linarith
        have hpow2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ ((D : ℝ) / 2) := by
          calc
            (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ ((D : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1le
        have hD3R : (3 : ℝ) ≤ D := by exact_mod_cast hD3
        have h6 : (6 : ℝ) < n := by nlinarith
        have h6z : (6 : ℤ) < n := by exact_mod_cast h6
        omega
      have hn_sq : (D : ℝ) ^ 2 * (2 : ℝ) ^ D < (n : ℝ) ^ 2 := by
        have hsq : ((D : ℝ) * (2 : ℝ) ^ ((D : ℝ) / 2)) ^ 2 < (n : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hn_gt (by positivity) (by norm_num)
        have hrw : ((D : ℝ) * (2 : ℝ) ^ ((D : ℝ) / 2)) ^ 2 = (D : ℝ) ^ 2 * (2 : ℝ) ^ D := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((D : ℝ) / 2)) 2,
            ← Real.rpow_mul (by norm_num), show (D : ℝ) / 2 * ((2 : ℕ) : ℝ) = D by ring,
            Real.rpow_natCast]
        linarith
      have h2D2 : (2 : ℝ) ^ (D + 2) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        have h7R : (7 : ℝ) ≤ n := by exact_mod_cast hn7
        have hn1 : (6 : ℝ) / 7 * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
        have hD2_ge : (9 : ℝ) ≤ (D : ℝ) ^ 2 := by
          have h3R : (3 : ℝ) ≤ D := by exact_mod_cast hD3
          nlinarith
        calc
          (2 : ℝ) ^ (D + 2) = 4 * (2 : ℝ) ^ D := by rw [pow_add]; norm_num; ring
          _ ≤ (6 / 7 : ℝ) * (D : ℝ) ^ 2 * (2 : ℝ) ^ D := by
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ D by positivity]
          _ ≤ (6 / 7 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
          _ = (n : ℝ) * ((6 / 7 : ℝ) * (n : ℝ)) := by ring
          _ ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_le_mul_of_nonneg_left hn1 (by positivity)
      have hnat2 : 2 ^ (D + 2) ≤ n * (n - 1) := by
        have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        exact_mod_cast h2D2.trans_eq this.symm
      have hdesc : n * (n - 1) = 2 * Nat.choose n 2 := by
        have hdf := Nat.descFactorial_eq_factorial_mul_choose n 2
        have h2 : n.descFactorial 2 = n * (n - 1) := by
          simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
        have hf2 : Nat.factorial 2 = 2 := by decide
        rw [hf2, h2] at hdf
        exact hdf
      have h2pow : 2 ^ (D + 2) = 2 * 2 ^ (D + 1) := by rw [pow_succ']
      omega
  · have hk0_lt3 : k₀ < 3 := by rw [Nat.cast_ofNat] at ht_pos; exact ht_pos
    have hn7 : 7 ≤ n := by omega
    by_cases hD2 : D ≤ 2
    · have hch : Nat.choose 7 3 ≤ Nat.choose n 3 := Nat.choose_le_choose 3 hn7
      have h73 : Nat.choose 7 3 = 35 := by decide
      have hpow_le : 2 ^ (D + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hD3 : 3 ≤ D := by omega
      have hlog_gt : (D : ℝ) / 3 < Real.logb 2 ((n : ℝ) / D) := by
        dsimp only [k₀] at hk0_lt3
        linarith [(div_lt_iff₀ hlog_pos).mp hk0_lt3]
      have hn_gt : (D : ℝ) * (2 : ℝ) ^ ((D : ℝ) / 3) < n := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), lt_div_iff₀ hD_pos] at hlog_gt
        linarith
      have hn_cube : (D : ℝ) ^ 3 * (2 : ℝ) ^ D < (n : ℝ) ^ 3 := by
        have hcub : ((D : ℝ) * (2 : ℝ) ^ ((D : ℝ) / 3)) ^ 3 < (n : ℝ) ^ 3 :=
          pow_lt_pow_left₀ hn_gt (by positivity) (by norm_num)
        have hrw : ((D : ℝ) * (2 : ℝ) ^ ((D : ℝ) / 3)) ^ 3 = (D : ℝ) ^ 3 * (2 : ℝ) ^ D := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((D : ℝ) / 3)) 3,
            ← Real.rpow_mul (by norm_num), show (D : ℝ) / 3 * ((3 : ℕ) : ℝ) = D by ring,
            Real.rpow_natCast]
        linarith
      have h6_bound : 6 * (2 : ℝ) ^ (D + 1) ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        have h7R : (7 : ℝ) ≤ n := by exact_mod_cast hn7
        have hn1 : (6 : ℝ) / 7 * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
        have hn2 : (5 : ℝ) / 7 * (n : ℝ) ≤ (n : ℝ) - 2 := by linarith
        have hD3_ge : (27 : ℝ) ≤ (D : ℝ) ^ 3 := by
          have h3R : (3 : ℝ) ≤ D := by exact_mod_cast hD3
          calc (27 : ℝ) = 3 ^ 3 := by norm_num
            _ ≤ (D : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h3R 3
        calc
          6 * (2 : ℝ) ^ (D + 1) = 12 * (2 : ℝ) ^ D := by rw [pow_succ']; ring
          _ ≤ (30 / 49 : ℝ) * (D : ℝ) ^ 3 * (2 : ℝ) ^ D := by
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ D by positivity]
          _ ≤ (30 / 49 : ℝ) * (n : ℝ) ^ 3 := by nlinarith
          _ = (n : ℝ) * ((6 : ℝ) / 7 * (n : ℝ)) * ((5 : ℝ) / 7 * (n : ℝ)) := by ring
          _ ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hn1 (by positivity)) hn2
              (by positivity) (mul_nonneg (by positivity) (by linarith))
      have hnat3 : 6 * 2 ^ (D + 1) ≤ n * (n - 1) * (n - 2) := by
        have : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          simp
        exact_mod_cast h6_bound.trans_eq this.symm
      have hdesc : n * (n - 1) * (n - 2) = 6 * Nat.choose n 3 := by
        have hdf := Nat.descFactorial_eq_factorial_mul_choose n 3
        have h3 : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
          simp [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_assoc]; ring
        have hf3 : Nat.factorial 3 = 6 := by decide
        rw [hf3, h3] at hdf
        exact hdf
      omega
  · have ht1 : 1 ≤ t := by omega
    have ht_real : (0 : ℝ) < t := by exact_mod_cast ht1
    have hNat := choose_ge_three_halves_mul_div_pow n t ht1 h2t.le
    suffices hpow : (2 : ℝ) ^ (D + 1) ≤ (3 / 2 : ℝ) ^ (t / 2) * ((n : ℝ) / t) ^ t by
      exact_mod_cast hpow.trans hNat
    have hnum_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (t / 2) * ((n : ℝ) / t) ^ t := by positivity
    rw [← Real.logb_le_logb (b := 2) (by norm_num) (by positivity) hnum_pos,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
    have hlog32 := logb_two_three_halves_ge
    have hlog3 := logb_two_three_ge
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hln2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    have h3_coeff : 0.13 ≤ Real.logb 2 3 - 1 / Real.log 2 := by
      have : 1 / Real.log 2 ≤ 1 / 0.69 := one_div_le_one_div_of_le (by norm_num) hln2_gt.le
      linarith
    have hlog_gt1 : 1 < Real.logb 2 ((n : ℝ) / D) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one, lt_div_iff₀ hD_pos]
      exact_mod_cast h2D
    have hD_le_phi0 : (D : ℝ) ≤ k₀ * Real.logb 2 ((n : ℝ) / k₀) := by
      have heq : (n : ℝ) / k₀ = ((n : ℝ) / D) * Real.logb 2 ((n : ℝ) / D) := by
        dsimp only [k₀]; field_simp [hD_pos.ne', hlog_pos.ne']
      have hphi : k₀ * Real.logb 2 ((n : ℝ) / k₀) =
          D + k₀ * Real.logb 2 (Real.logb 2 ((n : ℝ) / D)) := by
        rw [heq, Real.logb_mul (div_pos hn_pos hD_pos).ne' hlog_pos.ne', mul_add]
        have hk0D : k₀ * Real.logb 2 ((n : ℝ) / D) = D := by
          dsimp only [k₀]; exact div_mul_cancel₀ _ hlog_pos.ne'
        rw [hk0D]
      have hnn : 0 ≤ k₀ * Real.logb 2 (Real.logb 2 ((n : ℝ) / D)) :=
        mul_nonneg hk₀_pos.le (Real.logb_nonneg (by norm_num) hlog_gt1.le)
      linarith
    have hk2_ge : (2 : ℝ) ≤ (t / 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ t / 2)
    have hhalf_ge : (1.16 : ℝ) ≤ ((t / 2 : ℕ) : ℝ) * Real.logb 2 (3 / 2) := by
      nlinarith [mul_le_mul hk2_ge hlog32 (by positivity) (by positivity)]
    have hphi_k : (D : ℝ) ≤ (t : ℝ) * Real.logb 2 ((n : ℝ) / t) := by
      have hk_le_n2 : (t : ℝ) ≤ (n : ℝ) / 2 :=
        (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : t * 2 ≤ n))
      by_cases hk3 : (t : ℝ) ≤ (n : ℝ) / 3
      · have hdiff := phi_diff_third hk₀_pos ht_pos.le hk3 hn_pos
        have hnn : 0 ≤ (t - k₀) * (Real.logb 2 3 - 1 / Real.log 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      · push Not at hk3
        have hphi_3 : (n : ℝ) / 2 ≤ (n : ℝ) / 3 * Real.logb 2 ((n : ℝ) / ((n : ℝ) / 3)) := by
          have heq3 : (n : ℝ) / ((n : ℝ) / 3) = 3 := by field_simp [hn_pos.ne']
          rw [heq3]; nlinarith [hlog3]
        have hphi_2 : (n : ℝ) / 2 ≤ (n : ℝ) / 2 * Real.logb 2 ((n : ℝ) / ((n : ℝ) / 2)) := by
          have heq2 : (n : ℝ) / ((n : ℝ) / 2) = 2 := by field_simp [hn_pos.ne']
          rw [heq2, Real.logb_self_eq_one (by norm_num)]; linarith
        have hconc := phi_concave_min (by positivity) hk3.le hk_le_n2 hn_pos
        have hD_n2 : (D : ℝ) ≤ (n : ℝ) / 2 :=
          (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : D * 2 ≤ n))
        exact hD_n2.trans ((le_min hphi_3 hphi_2).trans hconc)
    push_cast
    linarith

private lemma theorem_4_ineq_spos_log {n D s k : ℕ} {N : ℝ}
    (hD1 : 1 ≤ D) (h2D : 2 * D < n) (hs1 : 1 ≤ s) (hs48 : 48 * s < n)
    (hk1 : 1 ≤ k) (h2k_n : 2 * k ≤ n)
    (hk_gt : 23 * (s : ℝ) + (D : ℝ) / Real.logb 2 ((n : ℝ) / D) < k)
    (hD_pair : 48 * (s : ℝ) + 2 * (D : ℝ) / Real.logb 2 ((n : ℝ) / D) < n)
    (hN_ge : (47 : ℝ) / 48 * n ≤ N) :
    (D : ℝ) + 2 ≤
      ((k / 2 : ℕ) : ℝ) * Real.logb 2 (3 / 2) + (k : ℝ) * Real.logb 2 (N / k) -
        ((s : ℝ) * Real.logb 2 16 + (k : ℝ) * Real.logb 2 (16 / 15)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hDn_gt : (1 : ℝ) < (n : ℝ) / D :=
    (one_lt_div hD_pos).mpr (by exact_mod_cast (by omega : D < n))
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) / D) := Real.logb_pos (by norm_num) hDn_gt
  have hlog32 := logb_two_three_halves_ge
  have hlog3 := logb_two_three_ge
  have hln2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have h3_coeff : 0.13 ≤ Real.logb 2 3 - 1 / Real.log 2 := by
    have : 1 / Real.log 2 ≤ 1 / 0.69 := one_div_le_one_div_of_le (by norm_num) hln2_gt.le
    linarith
  have hhalf_k : ((k - 1 : ℕ) : ℝ) / 2 ≤ (k / 2 : ℕ) := by
    have h1r : ((k - 1 : ℕ) : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k - 1 ≤ 2 * (k / 2))
    linarith
  let k₀ : ℝ := (D : ℝ) / Real.logb 2 ((n : ℝ) / D)
  have hk₀_pos : 0 < k₀ := div_pos hD_pos hlog_pos
  have hlog_gt1 : 1 < Real.logb 2 ((n : ℝ) / D) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one, lt_div_iff₀ hD_pos]
    exact_mod_cast h2D
  have hD_le_phi0 : (D : ℝ) ≤ k₀ * Real.logb 2 ((n : ℝ) / k₀) := by
    have heq : (n : ℝ) / k₀ = ((n : ℝ) / D) * Real.logb 2 ((n : ℝ) / D) := by
      dsimp only [k₀]; field_simp [hD_pos.ne', hlog_pos.ne']
    have hphi : k₀ * Real.logb 2 ((n : ℝ) / k₀) =
        D + k₀ * Real.logb 2 (Real.logb 2 ((n : ℝ) / D)) := by
      rw [heq, Real.logb_mul (div_pos hn_pos hD_pos).ne' hlog_pos.ne', mul_add]
      have hk0D : k₀ * Real.logb 2 ((n : ℝ) / D) = D := by
        dsimp only [k₀]; exact div_mul_cancel₀ _ hlog_pos.ne'
      rw [hk0D]
    have hnn : 0 ≤ k₀ * Real.logb 2 (Real.logb 2 ((n : ℝ) / D)) :=
      mul_nonneg hk₀_pos.le (Real.logb_nonneg (by norm_num) hlog_gt1.le)
    linarith
  have hNk_div : (47 / 48 : ℝ) * ((n : ℝ) / k) ≤ N / k := by
    have := div_le_div_of_nonneg_right hN_ge hk_pos.le
    linarith [show ((47 / 48 : ℝ) * n) / k = (47 / 48 : ℝ) * (n / k) by ring]
  have hlog_Nk : Real.logb 2 ((n : ℝ) / k) + Real.logb 2 (47 / 48) ≤ Real.logb 2 (N / k) := by
    rw [← Real.logb_mul (div_pos hn_pos hk_pos).ne' (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hlog16 : Real.logb 2 16 = 4 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlog1615 : Real.logb 2 (16 / 15) ≤ 0.1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num),
      ← Real.rpow_le_rpow_iff (by positivity : (0 : ℝ) ≤ 16 / 15)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (0.1 : ℝ)) (by norm_num : (0 : ℝ) < 10),
      ← Real.rpow_mul (by norm_num),
      show (0.1 : ℝ) * 10 = ((1 : ℕ) : ℝ) by norm_num,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hlog4748 : -0.04 ≤ Real.logb 2 (47 / 48) := by
    have hln : Real.log (48 / 47) ≤ 1 / 47 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 48 / 47)]
    have hneg : Real.logb 2 (47 / 48) = -(Real.log (48 / 47) / Real.log 2) := by
      rw [Real.logb, ← neg_div, ← Real.log_inv]; norm_num
    rw [hneg]
    have hdiv : Real.log (48 / 47) / Real.log 2 ≤ (1 / 47 : ℝ) / 0.69 :=
      div_le_div₀ (by positivity) hln (by norm_num) hln2_gt.le
    linarith
  have hcoeff_k : (0.15 : ℝ) * k - 0.29 ≤
      ((k / 2 : ℕ) : ℝ) * Real.logb 2 (3 / 2) + (k : ℝ) * Real.logb 2 (47 / 48) -
        (k : ℝ) * Real.logb 2 (16 / 15) := by
    have h1 : (((k : ℝ) - 1) / 2) * 0.58 ≤ ((k / 2 : ℕ) : ℝ) * Real.logb 2 (3 / 2) := by
      have : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [this]
      exact mul_le_mul hhalf_k hlog32 (by norm_num) (by positivity)
    have h2 : (k : ℝ) * (-0.04) ≤ (k : ℝ) * Real.logb 2 (47 / 48) :=
      mul_le_mul_of_nonneg_left hlog4748 hk_pos.le
    have h3 : (k : ℝ) * Real.logb 2 (16 / 15) ≤ (k : ℝ) * 0.1 :=
      mul_le_mul_of_nonneg_left hlog1615 hk_pos.le
    linarith
  have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hk23 : 23 * (s : ℝ) ≤ k := by linarith
  have hk_Nk : (k : ℝ) * Real.logb 2 ((n : ℝ) / k) + (k : ℝ) * Real.logb 2 (47 / 48) ≤
      (k : ℝ) * Real.logb 2 (N / k) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_Nk hk_pos.le]
  rw [hlog16]
  by_cases hk3 : (k : ℝ) ≤ (n : ℝ) / 3
  · have hdiff := phi_diff_third hk₀_pos (by linarith [show (0 : ℝ) ≤ 23 * s by positivity])
      hk3 hn_pos
    have hk_ge_k0 : 23 * (s : ℝ) ≤ (k : ℝ) - k₀ := by linarith
    have h13 : (23 * (s : ℝ)) * 0.13 ≤ ((k : ℝ) - k₀) * (Real.logb 2 3 - 1 / Real.log 2) :=
      mul_le_mul hk_ge_k0 h3_coeff (by norm_num) (by linarith)
    linarith
  · push Not at hk3
    have hD6s : (D : ℝ) + 6 * s ≤ (n : ℝ) / 2 := by
      by_cases hD4 : 4 * (D : ℝ) ≤ n
      · have h48s : 48 * (s : ℝ) < n := by exact_mod_cast hs48
        linarith
      · push Not at hD4
        by_cases h38 : 8 * (D : ℝ) ≤ 3 * n
        · have hlog_lt2 : Real.logb 2 ((n : ℝ) / D) < 2 := by
            rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), div_lt_iff₀ hD_pos]
            norm_num; exact hD4
          have h2D_gt_D : (D : ℝ) < 2 * (D : ℝ) / Real.logb 2 ((n : ℝ) / D) := by
            rw [lt_div_iff₀ hlog_pos]; nlinarith
          linarith
        · push Not at h38
          have h2Dn : 2 * (D : ℝ) < n := by exact_mod_cast h2D
          have hkey := eight_d_sub_three_n_logb hD_pos h2Dn h38 hln2_gt
          have h2D_ge : 8 * (D : ℝ) - 3 * n ≤ 2 * (D : ℝ) / Real.logb 2 ((n : ℝ) / D) :=
            (le_div_iff₀ hlog_pos).mpr hkey
          linarith
    have hk_le_n2 : (k : ℝ) ≤ (n : ℝ) / 2 :=
      (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : k * 2 ≤ n))
    have hphi_3 : (n : ℝ) / 2 ≤ (n : ℝ) / 3 * Real.logb 2 ((n : ℝ) / ((n : ℝ) / 3)) := by
      have heq3 : (n : ℝ) / ((n : ℝ) / 3) = 3 := by field_simp [hn_pos.ne']
      rw [heq3]
      nlinarith [hlog3]
    have hphi_2 : (n : ℝ) / 2 ≤ (n : ℝ) / 2 * Real.logb 2 ((n : ℝ) / ((n : ℝ) / 2)) := by
      have heq2 : (n : ℝ) / ((n : ℝ) / 2) = 2 := by field_simp [hn_pos.ne']
      rw [heq2, Real.logb_self_eq_one (by norm_num)]
      linarith
    have hconc := phi_concave_min (by positivity) hk3.le hk_le_n2 hn_pos
    have hk_phi : (D : ℝ) + 6 * s ≤ (k : ℝ) * Real.logb 2 ((n : ℝ) / k) :=
      hD6s.trans ((le_min hphi_3 hphi_2).trans hconc)
    linarith

private lemma theorem_4_ineq_spos {n D Δ s t : ℕ} (hD1 : 1 ≤ D) (h2D : 2 * D < n)
    (hs1 : 1 ≤ s) (hs48 : 48 * s < n) (hs_le_t : s ≤ t) (h2t : 2 * t < n)
    (ht_pos : 12 * (Δ : ℝ) + (D : ℝ) / Real.logb 2 ((n : ℝ) / D) < t)
    (hs_le_halfΔ : 2 * s ≤ Δ)
    (hs_pair : 48 * (s : ℝ) + 2 * (D : ℝ) / Real.logb 2 ((n : ℝ) / D) < n) :
    (2 : ℝ) ^ (D + 2) * (Nat.choose n s : ℝ) ≤ (Nat.choose n t : ℝ) := by
  let k : ℕ := t - s
  let N : ℕ := n - s
  have hk_gt : 23 * (s : ℝ) + (D : ℝ) / Real.logb 2 ((n : ℝ) / D) < k := by
    have hs2 : 2 * (s : ℝ) ≤ Δ := by exact_mod_cast hs_le_halfΔ
    have hk_eq : (k : ℝ) = (t : ℝ) - s := by dsimp only [k]; rw [Nat.cast_sub hs_le_t]
    linarith
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hDn_gt : (1 : ℝ) < (n : ℝ) / D :=
    (one_lt_div hD_pos).mpr (by exact_mod_cast (by omega : D < n))
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) / D) := Real.logb_pos (by norm_num) hDn_gt
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := by linarith [show (0 : ℝ) ≤ 23 * s by positivity, div_pos hD_pos hlog_pos]
    have hceil : (0 : ℤ) < k := by exact_mod_cast this
    omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2k_le_N : 2 * k ≤ N := by
    have : t = s + k := (Nat.add_sub_cancel' hs_le_t).symm
    omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hchoose_id : (Nat.choose n t : ℝ) * (Nat.choose t s : ℝ) =
      (Nat.choose n s : ℝ) * (Nat.choose N k : ℝ) := by
    exact_mod_cast choose_add_mul_choose_eq n s t hs_le_t (by omega)
  have hts_pos : (0 : ℝ) < Nat.choose t s := by exact_mod_cast Nat.choose_pos hs_le_t
  have hns_pos : (0 : ℝ) < Nat.choose n s := by
    exact_mod_cast Nat.choose_pos (by omega : s ≤ n)
  have hdiv_eq : (Nat.choose n t : ℝ) / (Nat.choose n s : ℝ) =
      (Nat.choose N k : ℝ) / (Nat.choose t s : ℝ) := by
    rw [div_eq_div_iff hns_pos.ne' hts_pos.ne', mul_comm (Nat.choose N k : ℝ)]
    exact hchoose_id
  rw [← le_div_iff₀ hns_pos, hdiv_eq]
  have hNk_lb := choose_ge_three_halves_mul_div_pow N k hk1 h2k_le_N
  have hts_ub := choose_le_sixteen_pow t s hs_le_t
  have hk_eq' : t - s = k := rfl
  rw [hk_eq'] at hts_ub
  have hdiv_lb : ((3 / 2 : ℝ) ^ (k / 2) * ((N : ℝ) / k) ^ k) /
      ((16 : ℝ) ^ s * (16 / 15 : ℝ) ^ k) ≤ (Nat.choose N k : ℝ) / (Nat.choose t s : ℝ) :=
    div_le_div₀ (by positivity) hNk_lb (by positivity) hts_ub
  refine le_trans ?_ hdiv_lb
  have hN_ge : (47 : ℝ) / 48 * n ≤ N := by
    have h1 : (n : ℝ) - s = N := by exact_mod_cast (Nat.cast_sub (by omega : s ≤ n)).symm
    have h2 : (48 : ℝ) * s < n := by exact_mod_cast hs48
    linarith
  have hnum_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (k / 2) * ((N : ℝ) / k) ^ k := by positivity
  have hden_pos : (0 : ℝ) < (16 : ℝ) ^ s * (16 / 15 : ℝ) ^ k := by positivity
  rw [← Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (div_pos hnum_pos hden_pos),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_div hnum_pos.ne' hden_pos.ne',
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow]
  have hlog_ineq := theorem_4_ineq_spos_log hD1 h2D hs1 hs48 hk1 (by omega) hk_gt hs_pair hN_ge
  push_cast
  exact hlog_ineq

theorem theorem_4_ineq {n D Δ w : ℕ} (hD1 : 1 ≤ D) (h2D : 2 * D < n) (hwn : w < n)
    (hw_gt : 24 * (Δ : ℝ) + 2 * (D : ℝ) / Real.logb 2 ((n : ℝ) / D) + 1 < w)
    (hw3_lt : n = 3 → D = 1 → (3 : ℝ) ≤ 24 * Δ + 2 / Real.logb 2 ((3 : ℝ) / 1) + 2 → False) :
    2 ^ (D + 1) * ∑ j ∈ Finset.range (Δ / 2 + 1), Nat.choose n j <
      ∑ j ∈ Finset.range (w / 2 + 1), Nat.choose n j := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hDn_gt : (1 : ℝ) < (n : ℝ) / D :=
    (one_lt_div hD_pos).mpr (by exact_mod_cast (by omega : D < n))
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) / D) := Real.logb_pos (by norm_num) hDn_gt
  have hwn_real : (w : ℝ) < n := by exact_mod_cast hwn
  have hdiv2 : 2 * (D : ℝ) / Real.logb 2 ((n : ℝ) / D) =
      2 * ((D : ℝ) / Real.logb 2 ((n : ℝ) / D)) := (mul_div_assoc' _ _ _).symm
  rw [hdiv2] at hw_gt
  let t : ℕ := w / 2
  let s : ℕ := Δ / 2
  have ht_pos_strict : 12 * (Δ : ℝ) + (D : ℝ) / Real.logb 2 ((n : ℝ) / D) < t := by
    have ht2 : (w : ℝ) - 1 ≤ 2 * t := by
      have : (w : ℝ) ≤ 2 * (t : ℝ) + 1 := by exact_mod_cast (by omega : w ≤ 2 * t + 1)
      linarith
    linarith
  have hs48 : 48 * s < n := by
    have h48 : (48 : ℝ) * s ≤ 24 * Δ := by exact_mod_cast (by omega : 48 * s ≤ 24 * Δ)
    have h24 : 24 * (Δ : ℝ) < n := by linarith [div_pos (by positivity : (0 : ℝ) < 2 * D) hlog_pos]
    exact_mod_cast h48.trans_lt h24
  have h2t_lt_n : 2 * t < n := by
    have : 2 * t ≤ w := by omega
    omega
  have hs_le_t : s ≤ t := by
    have h12 : 12 * (Δ : ℝ) < t := by linarith [div_pos hD_pos hlog_pos]
    have : (s : ℝ) ≤ Δ := by exact_mod_cast (by omega : s ≤ Δ)
    exact_mod_cast (by linarith : (s : ℝ) ≤ t)
  have ht1 : 1 ≤ t := by
    have : (0 : ℝ) < t := by linarith [show (0 : ℝ) ≤ 12 * Δ by positivity, div_pos hD_pos hlog_pos]
    have hceil : (0 : ℤ) < t := by exact_mod_cast this
    omega
  have ht_sum : Nat.choose n t + 1 ≤ ∑ j ∈ Finset.range (t + 1), Nat.choose n j := by
    rw [Finset.sum_range_succ, ← Nat.sub_add_cancel ht1, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right]
    omega
  by_cases hs0 : s = 0
  · change 2 ^ (D + 1) * ∑ j ∈ Finset.range (s + 1), Nat.choose n j <
      ∑ j ∈ Finset.range (t + 1), Nat.choose n j
    rw [hs0, Finset.sum_range_one, Nat.choose_zero_right, mul_one]
    have ht_lt : (D : ℝ) / Real.logb 2 ((n : ℝ) / D) < t := by
      linarith [show (0 : ℝ) ≤ 12 * Δ by positivity]
    have hle := theorem_4_ineq_s0 hD1 h2D ht_lt h2t_lt_n hw3_lt
    exact lt_of_le_of_lt hle (Nat.lt_of_succ_le ht_sum)
  · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    have hs_sum : ∑ j ∈ Finset.range (s + 1), Nat.choose n j ≤ 2 * Nat.choose n s :=
      sum_choose_le_two_mul (by omega)
    have hs_pair : 48 * (s : ℝ) + 2 * (D : ℝ) / Real.logb 2 ((n : ℝ) / D) < n := by
      have h1 : (48 : ℝ) * s ≤ 24 * Δ := by exact_mod_cast (by omega : 48 * s ≤ 24 * Δ)
      linarith [hdiv2]
    have hreal := theorem_4_ineq_spos hD1 h2D hs1 hs48 hs_le_t h2t_lt_n ht_pos_strict
      (by omega) hs_pair
    have hnat : 2 ^ (D + 2) * Nat.choose n s ≤ Nat.choose n t := by exact_mod_cast hreal
    calc
      2 ^ (D + 1) * ∑ j ∈ Finset.range (Δ / 2 + 1), Nat.choose n j
        ≤ 2 ^ (D + 1) * (2 * Nat.choose n s) := Nat.mul_le_mul_left _ hs_sum
      _ = 2 ^ (D + 2) * Nat.choose n s := by rw [pow_succ']; ring
      _ ≤ Nat.choose n t := hnat
      _ < Nat.choose n t + 1 := Nat.lt_succ_self _
      _ ≤ ∑ j ∈ Finset.range (w / 2 + 1), Nat.choose n j := ht_sum

end Papers.lipics_icalp_2022_10
