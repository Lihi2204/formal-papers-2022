module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import PaperLib.Probability.Control.AbsorbingMDP
public import Papers.arxiv_2212_00083.Perturbation
public import Papers.arxiv_2212_00083.Melekopoglou

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.3: Smoothed Lower Bound for Difference PI (`arXiv:2212.00083`)

Formalizes the difference gadget graph construction and smoothed lower bound of Section 5.3
(`melekopoglou.tex:141-217`):
* Gadget chain length `f(k)` (`diffGadgetLen`) with exact recurrence `diffGadgetLenDist_pow_le`
  and linear upper bound `diffGadgetLenDist_le_linear` (`f(k) ≤ 2020 * n`), yielding `N = O(n^2)`
  (`card_diffState_le`).
* `lemma_diffbound` (`lemma:diffbound`): base-value preservation and exact product scaling of
  action appeal differences across `g_1(f(k))` gadgets.
* `theorem_difference` (repaired `thm:difference`): exact `2^n - 1` switches (`2^n` iterations)
  for `n ≥ 3`, `p_1 ∈ (0, 1)`, `p_k ∈ (1/3, 2/3)` (`k ≥ 2`), `q, r ∈ (1/2, 1/2 + 1/n)`, `c > 0`.
* `counterexample_difference_literal`: concrete compiling 5-switch (`6 < 8` iterations)
  counterexample to the literal `p_i ∈ (0, 1)` hypothesis of `thm:difference` at `n = 3`.
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- Gadget chain length `f(d)` indexed by distance `d = n - 1 - k` from the top vertex `n`
(`melekopoglou.tex:183`): `f(0) = 0`, `f(d + 1) = ⌈log_{1/2 + 1/n}((1/2)^{f(d)} / 3)⌉`. -/
noncomputable def diffGadgetLenDist (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    Nat.ceil (Real.log ((1 / 2 : ℝ) ^ (diffGadgetLenDist n d) * (1 / 3)) /
      Real.log (1 / 2 + 1 / (n : ℝ)))

/-- Gadget chain length `f(k)` for min-vertex `k : Fin n` (`f(n - 1) = 0`). -/
@[expose] noncomputable def diffGadgetLen (n : ℕ) (k : Fin n) : ℕ :=
  diffGadgetLenDist n (n - 1 - k.val)

theorem diffGadgetLen_eq (n : ℕ) (k : Fin n) :
    diffGadgetLen n k = diffGadgetLenDist n (n - 1 - k.val) := rfl

theorem diffGadgetLen_last {n : ℕ} (hn : 1 ≤ n) :
    diffGadgetLen n ⟨n - 1, by omega⟩ = 0 := by
  simp [diffGadgetLen, diffGadgetLenDist]

/-- Key recurrence inequality of `diffGadgetLenDist` for `n ≥ 3`:
`(1/2 + 1/n)^(f(d + 1)) ≤ (1/2)^(f(d)) * (1/3)`. -/
theorem diffGadgetLenDist_pow_le {n : ℕ} (hn : 3 ≤ n) (d : ℕ) :
    (1 / 2 + 1 / (n : ℝ)) ^ (diffGadgetLenDist n (d + 1)) ≤
      (1 / 2 : ℝ) ^ (diffGadgetLenDist n d) * (1 / 3) := by
  have _hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbase_pos : (0 : ℝ) < 1 / 2 + 1 / (n : ℝ) := by positivity
  have hbase_lt1 : (1 / 2 + 1 / (n : ℝ) : ℝ) < 1 := by
    have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
    linarith
  have hlog_neg : Real.log (1 / 2 + 1 / (n : ℝ)) < 0 := Real.log_neg hbase_pos hbase_lt1
  have hrhs_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (diffGadgetLenDist n d) * (1 / 3) := by positivity
  rw [← Real.log_le_log_iff (pow_pos hbase_pos _) hrhs_pos, Real.log_pow]
  have hceil : Real.log ((1 / 2 : ℝ) ^ (diffGadgetLenDist n d) * (1 / 3)) /
      Real.log (1 / 2 + 1 / (n : ℝ)) ≤ (diffGadgetLenDist n (d + 1) : ℝ) :=
    Nat.le_ceil _
  have := mul_le_mul_of_nonpos_right hceil hlog_neg.le
  rwa [div_mul_cancel₀ _ hlog_neg.ne] at this

/-- Polynomial (linear) upper bound on `f(k)` (`melekopoglou.tex:183, 204-216`):
for every `n ≥ 3` and every `d < n`, `diffGadgetLenDist n d ≤ 2020 * n` (so `f(k) = O(n)`). -/
theorem diffGadgetLenDist_le_linear {n : ℕ} (hn : 3 ≤ n) {d : ℕ} (hd : d < n) :
    diffGadgetLenDist n d ≤ 2020 * n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbase_pos : (0 : ℝ) < 1 / 2 + 1 / (n : ℝ) := by positivity
  have hbase_lt1 : (1 / 2 + 1 / (n : ℝ) : ℝ) < 1 := by
    have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
    linarith
  have hlog_neg : Real.log (1 / 2 + 1 / (n : ℝ)) < 0 := Real.log_neg hbase_pos hbase_lt1
  have hlog2_gt : (9 : ℝ) / 13 < Real.log 2 := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpow : Real.exp 9 < (2 : ℝ) ^ 13 := by
      have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h9]
      calc (Real.exp 1) ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < (2 : ℝ) ^ 13 := by norm_num
    have hlt := Real.log_lt_log (Real.exp_pos 9) hpow
    rw [Real.log_exp, Real.log_pow] at hlt
    push_cast at hlt; linarith
  have hlog2_lt : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) this
  have hlog3_lt : Real.log 3 < 2 * Real.log 2 := by
    have : (3 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
    have := Real.log_lt_log (by norm_num) this
    rwa [Real.log_pow] at this
  have hlog_base_ub : Real.log (1 / 2 + 1 / (n : ℝ)) ≤ -Real.log 2 + 2 / (n : ℝ) := by
    have hfac : (1 / 2 + 1 / (n : ℝ) : ℝ) = (1 / 2) * (1 + 2 / (n : ℝ)) := by ring
    rw [hfac, Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 / (n : ℝ) by positivity)]
  by_cases hn6 : 6 ≤ n
  · have hratio : Real.log 2 / (-Real.log (1 / 2 + 1 / (n : ℝ))) ≤ 1 + 6 / (n : ℝ) := by
      have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn6
      have hden_pos : 0 < -Real.log (1 / 2 + 1 / (n : ℝ)) := neg_pos.mpr hlog_neg
      rw [div_le_iff₀ hden_pos]
      have h1 : Real.log 2 * (1 - 3 / (n : ℝ)) ≤ -Real.log (1 / 2 + 1 / (n : ℝ)) := by
        have h23 : 2 / (n : ℝ) ≤ 3 / (n : ℝ) * Real.log 2 := by
          rw [mul_comm, ← mul_div_assoc, div_le_div_iff_of_pos_right hn_pos]
          linarith
        linarith
      have h2 : (1 : ℝ) ≤ (1 + 6 / (n : ℝ)) * (1 - 3 / (n : ℝ)) := by
        have hsq : 18 / (n : ℝ) ^ 2 ≤ 3 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
        have hexp : (1 + 6 / (n : ℝ)) * (1 - 3 / (n : ℝ)) =
            1 + 3 / (n : ℝ) - 18 / (n : ℝ) ^ 2 := by
          field_simp; ring
        linarith
      have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2_gt
      have h3 : Real.log 2 ≤ (1 + 6 / (n : ℝ)) * (Real.log 2 * (1 - 3 / (n : ℝ))) := by
        have := mul_le_mul_of_nonneg_left h2 hlog2_pos.le
        linarith
      exact le_trans h3 (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hstep_affine : ∀ m, (diffGadgetLenDist n (m + 1) : ℝ) ≤
        (1 + 6 / (n : ℝ)) * (diffGadgetLenDist n m : ℝ) + 5 := by
      intro m
      have hden_pos : 0 < -Real.log (1 / 2 + 1 / (n : ℝ)) := neg_pos.mpr hlog_neg
      have harg : Real.log ((1 / 2 : ℝ) ^ (diffGadgetLenDist n m) * (1 / 3)) /
          Real.log (1 / 2 + 1 / (n : ℝ)) =
          ((diffGadgetLenDist n m : ℝ) * Real.log 2 + Real.log 3) /
            (-Real.log (1 / 2 + 1 / (n : ℝ))) := by
        rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow,
          Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_one, zero_sub, zero_sub]
        have hne : Real.log (1 / 2 + 1 / (n : ℝ)) ≠ 0 := hlog_neg.ne
        field_simp [hne]; ring
      have hceil_ub : (diffGadgetLenDist n (m + 1) : ℝ) ≤
          Real.log ((1 / 2 : ℝ) ^ (diffGadgetLenDist n m) * (1 / 3)) /
            Real.log (1 / 2 + 1 / (n : ℝ)) + 1 := by
        have hpos_arg : 0 ≤ Real.log ((1 / 2 : ℝ) ^ (diffGadgetLenDist n m) * (1 / 3)) /
            Real.log (1 / 2 + 1 / (n : ℝ)) := by
          rw [harg]
          have _hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2_gt
          have _hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
          positivity
        exact (Nat.ceil_lt_add_one hpos_arg).le
      rw [harg, add_div] at hceil_ub
      have hterm1 : (diffGadgetLenDist n m : ℝ) * Real.log 2 /
          (-Real.log (1 / 2 + 1 / (n : ℝ))) ≤
          (1 + 6 / (n : ℝ)) * (diffGadgetLenDist n m : ℝ) := by
        rw [mul_div_assoc, mul_comm (1 + 6 / (n : ℝ))]
        exact mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      have hterm2 : Real.log 3 / (-Real.log (1 / 2 + 1 / (n : ℝ))) ≤ 4 := by
        have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn6
        have h1 : Real.log 3 / (-Real.log (1 / 2 + 1 / (n : ℝ))) ≤
            2 * (Real.log 2 / (-Real.log (1 / 2 + 1 / (n : ℝ)))) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hlog3_lt.le hden_pos.le
        have h6 : 6 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact hnr
        linarith
      linarith
    have hunroll : ∀ m, (diffGadgetLenDist n m : ℝ) ≤ 5 * (m : ℝ) * (1 + 6 / (n : ℝ)) ^ m := by
      intro m; induction m with
      | zero => simp [diffGadgetLenDist]
      | succ m ih =>
        have hpow_ge1 : (1 : ℝ) ≤ (1 + 6 / (n : ℝ)) ^ (m + 1) :=
          one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 6 / (n : ℝ) by positivity])
        calc (diffGadgetLenDist n (m + 1) : ℝ)
            ≤ (1 + 6 / (n : ℝ)) * (diffGadgetLenDist n m : ℝ) + 5 := hstep_affine m
          _ ≤ (1 + 6 / (n : ℝ)) * (5 * (m : ℝ) * (1 + 6 / (n : ℝ)) ^ m) + 5 := by
              have : 0 ≤ 1 + 6 / (n : ℝ) := by positivity
              nlinarith
          _ = 5 * (m : ℝ) * (1 + 6 / (n : ℝ)) ^ (m + 1) + 5 := by rw [pow_succ']; ring
          _ ≤ 5 * (m : ℝ) * (1 + 6 / (n : ℝ)) ^ (m + 1) + 5 * (1 + 6 / (n : ℝ)) ^ (m + 1) := by
              nlinarith
          _ = 5 * ((m + 1 : ℕ) : ℝ) * (1 + 6 / (n : ℝ)) ^ (m + 1) := by push_cast; ring
    have hexp_d : (1 + 6 / (n : ℝ)) ^ d ≤ Real.exp 6 := by
      calc (1 + 6 / (n : ℝ)) ^ d
          ≤ (Real.exp (6 / (n : ℝ))) ^ d :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (6 / (n : ℝ))]) d
        _ = Real.exp ((d : ℝ) * (6 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 6 := by
            apply Real.exp_le_exp.mpr
            rw [← mul_div_assoc, div_le_iff₀ hn_pos]
            have hdr : (d : ℝ) ≤ n := by exact_mod_cast hd.le
            linarith
    have hexp6_lt : Real.exp 6 < 404 := by
      have he := Real.exp_one_lt_d9
      have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h6]
      calc (Real.exp 1) ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < 404 := by norm_num
    have hbound : (diffGadgetLenDist n d : ℝ) ≤ (2020 * n : ℕ) := by
      have hdr : (d : ℝ) ≤ n := by exact_mod_cast hd.le
      have h1 := hunroll d
      have h2 : 5 * (d : ℝ) * (1 + 6 / (n : ℝ)) ^ d ≤ 5 * (n : ℝ) * 404 := by
        have _hle1 : (1 + 6 / (n : ℝ)) ^ d ≤ 404 := le_trans hexp_d hexp6_lt.le
        have _hpos_pow : 0 ≤ (1 + 6 / (n : ℝ)) ^ d := by positivity
        nlinarith
      push_cast; linarith
    exact_mod_cast hbound
  · have hlog_le_neg : Real.log (1 / 2 + 1 / (n : ℝ)) ≤ -(18 / 100 : ℝ) := by
      have h56 : (1 / 2 + 1 / (n : ℝ) : ℝ) ≤ 5 / 6 := by
        have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
        linarith
      have h56_exp : (5 / 6 : ℝ) ≤ Real.exp (-(18 / 100 : ℝ)) := by
        have hpos : (0 : ℝ) < Real.exp (18 / 100 : ℝ) := Real.exp_pos _
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) hpos]
        have he := Real.exp_one_lt_d9
        have hpow : (Real.exp (18 / 100 : ℝ)) ^ 50 < (6 / 5 : ℝ) ^ 50 := by
          rw [← Real.exp_nat_mul]
          have h9 : (50 : ℕ) * (18 / 100 : ℝ) = (9 : ℕ) * (1 : ℝ) := by norm_num
          rw [h9, Real.exp_nat_mul]
          calc (Real.exp 1) ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
                pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
            _ < (6 / 5 : ℝ) ^ 50 := by norm_num
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ (5 / 6)⁻¹) (by norm_num : 50 ≠ 0)
        norm_num at this; linarith
      have := Real.log_le_log hbase_pos (le_trans h56 h56_exp)
      rwa [Real.log_exp] at this
    have hstep_small : ∀ m, (diffGadgetLenDist n (m + 1) : ℝ) ≤
        6 * (diffGadgetLenDist n m : ℝ) + 13 := by
      intro m
      have hden_ge : (18 / 100 : ℝ) ≤ -Real.log (1 / 2 + 1 / (n : ℝ)) := by linarith
      have harg : Real.log ((1 / 2 : ℝ) ^ (diffGadgetLenDist n m) * (1 / 3)) /
          Real.log (1 / 2 + 1 / (n : ℝ)) =
          ((diffGadgetLenDist n m : ℝ) * Real.log 2 + Real.log 3) /
            (-Real.log (1 / 2 + 1 / (n : ℝ))) := by
        rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow,
          Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          Real.log_one, zero_sub, zero_sub]
        have hne : Real.log (1 / 2 + 1 / (n : ℝ)) ≠ 0 := hlog_neg.ne
        field_simp [hne]; ring
      have hceil_ub : (diffGadgetLenDist n (m + 1) : ℝ) ≤
          Real.log ((1 / 2 : ℝ) ^ (diffGadgetLenDist n m) * (1 / 3)) /
            Real.log (1 / 2 + 1 / (n : ℝ)) + 1 := by
        have hpos_arg : 0 ≤ Real.log ((1 / 2 : ℝ) ^ (diffGadgetLenDist n m) * (1 / 3)) /
            Real.log (1 / 2 + 1 / (n : ℝ)) := by
          rw [harg]
          have _hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2_gt
          have _hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
          positivity
        exact (Nat.ceil_lt_add_one hpos_arg).le
      rw [harg] at hceil_ub
      have hnum : (diffGadgetLenDist n m : ℝ) * Real.log 2 + Real.log 3 ≤
          (diffGadgetLenDist n m : ℝ) * 1 + 2 := by
        have : Real.log 3 ≤ 2 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (diffGadgetLenDist n m)]
      have hdiv : ((diffGadgetLenDist n m : ℝ) * 1 + 2) / (-Real.log (1 / 2 + 1 / (n : ℝ))) ≤
          ((diffGadgetLenDist n m : ℝ) * 1 + 2) / (18 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      have hdiv2 : ((diffGadgetLenDist n m : ℝ) * Real.log 2 + Real.log 3) /
          (-Real.log (1 / 2 + 1 / (n : ℝ))) ≤
          ((diffGadgetLenDist n m : ℝ) * 1 + 2) / (-Real.log (1 / 2 + 1 / (n : ℝ))) :=
        div_le_div_of_nonneg_right hnum (by linarith)
      have _hm_nn : (0 : ℝ) ≤ (diffGadgetLenDist n m : ℝ) := Nat.cast_nonneg _
      linarith
    have h4 : ∀ m ≤ 4, (diffGadgetLenDist n m : ℝ) ≤ 6000 := by
      intro m hm
      have h0 : (diffGadgetLenDist n 0 : ℝ) = 0 := by simp [diffGadgetLenDist]
      have h1 := hstep_small 0; rw [h0] at h1
      have h2 := hstep_small 1
      have h3 := hstep_small 2
      have h4' := hstep_small 3
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> linarith
    have h6000 : (diffGadgetLenDist n d : ℝ) ≤ (2020 * n : ℕ) := by
      have : (6000 : ℝ) ≤ (2020 * n : ℕ) := by
        push_cast; linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
      exact le_trans (h4 d (by omega)) this
    exact_mod_cast h6000

/-- States of the difference gadget graph (`melekopoglou.tex:145-160`):
basic graph states plus `f(k)` intermediate `g_1` gadget nodes on each of the two edges leaving
`minV k` (`side = false` for the `k → k - 1` gadget, `side = true` for the `k → k'` gadget). -/
inductive DiffState (n : ℕ) : Type
  | base (s : BasicState n)
  | gadget (k : Fin n) (side : Bool) (idx : Fin (diffGadgetLen n k))

noncomputable instance instDecidableEqDiffState (n : ℕ) : DecidableEq (DiffState n) :=
  Classical.decEq _

/-- Equivalence packaging `DiffState n` as a finite sum type. -/
noncomputable def diffStateEquiv (n : ℕ) :
    DiffState n ≃ BasicState n ⊕ Σ k : Fin n, Bool × Fin (diffGadgetLen n k) where
  toFun | .base s => .inl s | .gadget k side idx => .inr ⟨k, side, idx⟩
  invFun | .inl s => .base s | .inr ⟨k, side, idx⟩ => .gadget k side idx
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with s | ⟨k, side, idx⟩ <;> rfl

noncomputable instance instFintypeDiffState (n : ℕ) : Fintype (DiffState n) :=
  Fintype.ofEquiv _ (diffStateEquiv n).symm

/-- Exact vertex count and `O(n^2)` upper bound for `DiffState n` (`simplex.tex:60-61`). -/
theorem card_diffState_le {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (DiffState n) = 2 * n + 3 + 2 * ∑ k : Fin n, diffGadgetLen n k ∧
    Fintype.card (DiffState n) ≤ 4040 * n ^ 2 + 2 * n + 3 := by
  have hcard : Fintype.card (DiffState n) = 2 * n + 3 + 2 * ∑ k : Fin n, diffGadgetLen n k := by
    rw [Fintype.card_congr (diffStateEquiv n), Fintype.card_sum, card_basicState,
      Fintype.card_sigma]
    have hsum : ∑ k : Fin n, Fintype.card (Bool × Fin (diffGadgetLen n k)) =
        2 * ∑ k : Fin n, diffGadgetLen n k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [hsum]
  refine ⟨hcard, ?_⟩
  rw [hcard]
  have hle : ∑ k : Fin n, diffGadgetLen n k ≤ ∑ _k : Fin n, (2020 * n) :=
    Finset.sum_le_sum fun k _ ↦ diffGadgetLenDist_le_linear hn (by have := k.isLt; omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  nlinarith

/-- Actions of `DiffState n`: `Bool` at `.base (.minV k)`, `Unit` at all other states. -/
abbrev DiffAction (n : ℕ) : DiffState n → Type
  | .base (.minV _) => Bool
  | _ => Unit

instance instDecidableEqDiffAction (n : ℕ) (s : DiffState n) : DecidableEq (DiffAction n s) := by
  cases s with
  | base b => cases b <;> dsimp [DiffAction] <;> infer_instance
  | gadget _ _ _ => dsimp [DiffAction]; infer_instance

instance instFintypeDiffAction (n : ℕ) (s : DiffState n) : Fintype (DiffAction n s) := by
  cases s with
  | base b => cases b <;> dsimp [DiffAction] <;> infer_instance
  | gadget _ _ _ => dsimp [DiffAction]; infer_instance

theorem card_diffAction_le {n : ℕ} (s : DiffState n) :
    Fintype.card (DiffAction n s) ≤ 2 := by
  cases s with
  | gadget _ _ _ => simp [DiffAction]
  | base b => cases b <;> simp [DiffAction]

/-- First node entered from `minV k` along `side` (`false` = toward `k - 1`,
`true` = toward `k'`). -/
@[expose] noncomputable def diffEntry {n : ℕ} (k : Fin n) (side : Bool) : DiffState n :=
  if h : 0 < diffGadgetLen n k then .gadget k side ⟨0, h⟩
  else if side then .base (.randV k.succ) else .base (basicChild0 k)

/-- Next node along gadget chain `(k, side)` from `idx`. -/
@[expose] noncomputable def diffChainNext {n : ℕ} (k : Fin n) (side : Bool)
    (idx : Fin (diffGadgetLen n k)) : DiffState n :=
  if h : idx.val + 1 < diffGadgetLen n k then .gadget k side ⟨idx.val + 1, h⟩
  else if side then .base (.randV k.succ) else .base (basicChild0 k)

theorem diffChainNext_ne_minV {n : ℕ} (k : Fin n) (side : Bool)
    (idx : Fin (diffGadgetLen n k)) : diffChainNext k side idx ≠ .base (.minV k) := by
  unfold diffChainNext; split_ifs
  · simp
  · simp
  · intro h; exact basicChild0_ne_minV_self k (DiffState.base.inj h)

/-- Underlying raw transition MDP of the difference gadget graph (`melekopoglou.tex:154-165`). -/
@[expose] noncomputable def differenceRawMDP (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) :
    AbsorbingMDP (DiffState n) (DiffAction n) ℝ where
  sinks := {.base .sink0, .base .sink1}
  prob s a s' :=
    match s with
    | .base (.minV k) =>
      match a with
      | false => if s' = diffEntry k false then 1 else 0
      | true => if s' = diffEntry k true then 1 else 0
    | .base .sink0 => 0
    | .base .sink1 => 0
    | .base (.randV k) =>
      match s' with
      | .base b' => (basicRawMDP n p hp0 hp1).prob (.randV k) () b'
      | .gadget _ _ _ => 0
    | .gadget k side idx =>
      let probNext := if side then r k idx else q k idx
      (if s' = diffChainNext k side idx then probNext else 0) +
        (if s' = .base (.minV k) then 1 - probNext else 0)
  reward _ _ := 0
  prob_nonneg s a s' := by
    cases s with
    | base b =>
      cases b with
      | sink0 => exact le_rfl
      | sink1 => exact le_rfl
      | minV k => cases a <;> dsimp only <;> split_ifs <;> norm_num
      | randV k =>
        cases s' with
        | base b' => exact (basicRawMDP n p hp0 hp1).prob_nonneg (.randV k) () b'
        | gadget _ _ _ => exact le_rfl
    | gadget k side idx =>
      cases side <;>
        (dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; apply add_nonneg <;> split_ifs)
      · exact hq0 k idx
      · exact le_rfl
      · linarith [hq1 k idx]
      · exact le_rfl
      · exact hr0 k idx
      · exact le_rfl
      · linarith [hr1 k idx]
      · exact le_rfl
  prob_sum s hs a := by
    cases s with
    | base b =>
      cases b with
      | sink0 => exact absurd (by simp) hs
      | sink1 => exact absurd (by simp) hs
      | minV k => cases a <;> simp
      | randV k =>
        have hsum_eq : (∑ s' : DiffState n,
            match s' with
            | .base b' => (basicRawMDP n p hp0 hp1).prob (.randV k) () b'
            | .gadget _ _ _ => 0) =
            ∑ b' : BasicState n, (basicRawMDP n p hp0 hp1).prob (.randV k) () b' := by
          rw [Fintype.sum_equiv (diffStateEquiv n) _ (fun x ↦ match x with
            | .inl b' => (basicRawMDP n p hp0 hp1).prob (.randV k) () b' | .inr _ => 0)
            (fun x ↦ by cases x <;> rfl)]
          simp
        exact hsum_eq.trans
          ((basicRawMDP n p hp0 hp1).prob_sum (.randV k) (by rw [basicRawMDP_sinks]; simp) ())
    | gadget k side idx =>
      dsimp only; rw [Finset.sum_add_distrib]; simp
  prob_sink s hs a s' := by
    rcases (by simpa using hs : s = .base .sink0 ∨ s = .base .sink1) with rfl | rfl <;>
      cases s' <;> rfl
  reward_sink _ _ _ := rfl

/-- Difference gadget graph MDP maximizing `-c * Pr[reach 1*]`. -/
@[expose] noncomputable def differenceMDP (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) (c : ℝ) :
    AbsorbingMDP (DiffState n) (DiffAction n) ℝ :=
  (differenceRawMDP n p q r hp0 hp1 hq0 hq1 hr0 hr1).withReachabilityReward (.base .sink1) (-c)

/-- All-zero policy on `DiffState n`. -/
@[expose] def diffAllZeroPolicy (n : ℕ) : AbsorbingMDP.Policy (DiffState n) (DiffAction n)
  | .base .sink0 => ()
  | .base .sink1 => ()
  | .base (.randV _) => ()
  | .base (.minV _) => false
  | .gadget _ _ _ => ()

/-- Lift a bit vector `Fin n → Bool` to a policy on `DiffState n`. -/
@[expose] def diffLiftPolicy {n : ℕ} (b : Fin n → Bool) :
    AbsorbingMDP.Policy (DiffState n) (DiffAction n)
  | .base .sink0 => ()
  | .base .sink1 => ()
  | .base (.randV _) => ()
  | .base (.minV k) => b k
  | .gadget _ _ _ => ()

/-- Project a policy on `DiffState n` to `BasicState n`. -/
@[expose] def diffProjPolicy {n : ℕ} (π : AbsorbingMDP.Policy (DiffState n) (DiffAction n)) :
    AbsorbingMDP.Policy (BasicState n) (BasicAction n) :=
  basicLiftPolicy (fun k ↦ π (.base (.minV k)))

@[simp] theorem differenceRawMDP_sinks (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) :
    (differenceRawMDP n p q r hp0 hp1 hq0 hq1 hr0 hr1).sinks = {.base .sink0, .base .sink1} := rfl

@[simp] theorem differenceRawMDP_reward (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) (s : DiffState n) (a : DiffAction n s) :
    (differenceRawMDP n p q r hp0 hp1 hq0 hq1 hr0 hr1).reward s a = 0 := rfl

theorem differenceRawMDP_prob_minV_false (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) (k : Fin n) (s' : DiffState n) :
    (differenceRawMDP n p q r hp0 hp1 hq0 hq1 hr0 hr1).prob (.base (.minV k)) false s' =
      if s' = diffEntry k false then 1 else 0 := rfl

theorem differenceRawMDP_prob_minV_true (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) (k : Fin n) (s' : DiffState n) :
    (differenceRawMDP n p q r hp0 hp1 hq0 hq1 hr0 hr1).prob (.base (.minV k)) true s' =
      if s' = diffEntry k true then 1 else 0 := rfl

theorem differenceRawMDP_prob_randV_base (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) (k : Fin (n + 1)) (b' : BasicState n) :
    (differenceRawMDP n p q r hp0 hp1 hq0 hq1 hr0 hr1).prob (.base (.randV k)) () (.base b') =
      (basicRawMDP n p hp0 hp1).prob (.randV k) () b' := rfl

theorem differenceRawMDP_prob_randV_gadget (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) (k : Fin (n + 1)) (j : Fin n)
    (side : Bool) (idx : Fin (diffGadgetLen n j)) :
    (differenceRawMDP n p q r hp0 hp1 hq0 hq1 hr0 hr1).prob (.base (.randV k)) ()
      (.gadget j side idx) = 0 := rfl

theorem differenceRawMDP_prob_gadget (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) (k : Fin n) (side : Bool)
    (idx : Fin (diffGadgetLen n k)) (s' : DiffState n) :
    (differenceRawMDP n p q r hp0 hp1 hq0 hq1 hr0 hr1).prob (.gadget k side idx) () s' =
      (if s' = diffChainNext k side idx then (if side then r k idx else q k idx) else 0) +
        (if s' = .base (.minV k) then 1 - (if side then r k idx else q k idx) else 0) := rfl

@[simp] theorem differenceMDP_sinks (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (hq0 : ∀ k i, 0 ≤ q k i) (hq1 : ∀ k i, q k i ≤ 1)
    (hr0 : ∀ k i, 0 ≤ r k i) (hr1 : ∀ k i, r k i ≤ 1) (c : ℝ) :
    (differenceMDP n p q r hp0 hp1 hq0 hq1 hr0 hr1 c).sinks = {.base .sink0, .base .sink1} := rfl

@[simp] theorem diffAllZeroPolicy_minV (n : ℕ) (k : Fin n) :
    diffAllZeroPolicy n (.base (.minV k)) = false := rfl

@[simp] theorem diffLiftPolicy_minV {n : ℕ} (b : Fin n → Bool) (k : Fin n) :
    diffLiftPolicy b (.base (.minV k)) = b k := rfl

theorem diffLiftPolicy_false (n : ℕ) :
    diffLiftPolicy (fun _ : Fin n ↦ false) = diffAllZeroPolicy n := by
  funext s; cases s with | gadget _ _ _ => rfl | base b => cases b <;> rfl

theorem diffProjPolicy_minV {n : ℕ} (π : AbsorbingMDP.Policy (DiffState n) (DiffAction n))
    (k : Fin n) : diffProjPolicy π (.minV k) = π (.base (.minV k)) := rfl

theorem diffProjPolicy_diffLiftPolicy {n : ℕ} (b : Fin n → Bool) :
    diffProjPolicy (diffLiftPolicy b) = basicLiftPolicy b := rfl

/-- Policy-independent acyclicity rank certifying properness on `differenceMDP`. -/
private noncomputable def diffRank {n : ℕ} (kmax : ℕ) : DiffState n → ℕ
  | .base b => (kmax + 2) * basicRank b
  | .gadget k _ idx => (kmax + 2) * (2 * k.val + 1) + (diffGadgetLen n k - idx.val)

theorem differenceMDP_isProper (n : ℕ) (p : Fin n → ℝ)
    (q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hq0 : ∀ k i, 0 < q k i) (hq1 : ∀ k i, q k i < 1)
    (hr0 : ∀ k i, 0 < r k i) (hr1 : ∀ k i, r k i < 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (DiffState n) (DiffAction n)) :
    (differenceMDP n p q r (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
      (fun k i ↦ (hq0 k i).le) (fun k i ↦ (hq1 k i).le)
      (fun k i ↦ (hr0 k i).le) (fun k i ↦ (hr1 k i).le) c).IsProper π := by
  let kmax := Finset.univ.sup (fun k : Fin n ↦ diffGadgetLen n k)
  have hkmax : ∀ k : Fin n, diffGadgetLen n k ≤ kmax := fun k ↦
    Finset.le_sup (f := fun k : Fin n ↦ diffGadgetLen n k) (Finset.mem_univ k)
  set M := differenceMDP n p q r (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
    (fun k i ↦ (hq0 k i).le) (fun k i ↦ (hq1 k i).le)
    (fun k i ↦ (hr0 k i).le) (fun k i ↦ (hr1 k i).le) c
  refine M.isProper_of_rank π (diffRank kmax) fun s hs ↦ ?_
  cases s with
  | gadget k side idx =>
    refine ⟨diffChainNext k side idx, ?_, .inr ?_⟩
    · simp only [M, differenceMDP, AbsorbingMDP.withReachabilityReward_prob, differenceRawMDP]
      rw [ite_eq_right (diffChainNext_ne_minV k side idx), add_zero]
      cases side <;> simp [hq0, hr0]
    · unfold diffChainNext
      by_cases h1 : idx.val + 1 < diffGadgetLen n k
      · simp only [h1, ↓reduceDIte, diffRank]; omega
      · simp only [h1, ↓reduceDIte]
        have hidx : 0 < diffGadgetLen n k - idx.val := by have := idx.isLt; omega
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte, diffRank]
          have hmul := Nat.mul_le_mul_left (kmax + 2) (basicRank_basicChild0_le k)
          omega
        · simp only [↓reduceIte, diffRank, basicRank_randV, Fin.val_succ]
          have hle : (if k.val + 1 ≤ 1 then 1 else 2 * (k.val + 1 - 1) + 1) = 2 * k.val + 1 := by
            split_ifs <;> omega
          rw [hle]; omega
  | base b =>
    cases b with
    | sink0 =>
      exact absurd (by simp [M, differenceMDP, differenceRawMDP]) hs
    | sink1 =>
      exact absurd (by simp [M, differenceMDP, differenceRawMDP]) hs
    | minV k =>
      cases hpi : π (.base (.minV k)) with
      | false =>
        refine ⟨diffEntry k false, ?_, .inr ?_⟩
        · simp [M, differenceMDP, differenceRawMDP]
        · unfold diffEntry
          by_cases h0 : 0 < diffGadgetLen n k
          · simp only [h0, ↓reduceDIte, diffRank, basicRank_minV, Nat.sub_zero]
            have hmul : (kmax + 2) * (2 * k.val + 2) =
                (kmax + 2) * (2 * k.val + 1) + (kmax + 2) := by
              rw [show 2 * k.val + 2 = (2 * k.val + 1) + 1 by omega, Nat.mul_succ]
            have := hkmax k; omega
          · simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, diffRank]
            exact Nat.mul_lt_mul_of_pos_left (basicRank_basicChild0_lt k) (by omega)
      | true =>
        refine ⟨diffEntry k true, ?_, .inr ?_⟩
        · simp [M, differenceMDP, differenceRawMDP]
        · unfold diffEntry
          by_cases h0 : 0 < diffGadgetLen n k
          · simp only [h0, ↓reduceDIte, diffRank, basicRank_minV, Nat.sub_zero]
            have hmul : (kmax + 2) * (2 * k.val + 2) =
                (kmax + 2) * (2 * k.val + 1) + (kmax + 2) := by
              rw [show 2 * k.val + 2 = (2 * k.val + 1) + 1 by omega, Nat.mul_succ]
            have := hkmax k; omega
          · simp only [h0, ↓reduceDIte, ↓reduceIte, diffRank]
            have hlt : basicRank (.randV k.succ) < basicRank (.minV k) := by
              rw [basicRank_randV, basicRank_minV, Fin.val_succ]; split_ifs <;> omega
            exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
    | randV k =>
      have hklt := k.isLt
      by_cases hk0 : k.val = 0
      · refine ⟨.base .sink1, ?_, .inl (by simp [M, differenceMDP, differenceRawMDP])⟩
        simp only [M, differenceMDP, AbsorbingMDP.withReachabilityReward_prob, differenceRawMDP]
        rw [basicRawMDP_prob_randV_zero _ _ _ _ hk0]; norm_num
      · by_cases hk1 : k.val = 1
        · refine ⟨.base .sink0, ?_, .inl (by simp [M, differenceMDP, differenceRawMDP])⟩
          simp only [M, differenceMDP, AbsorbingMDP.withReachabilityReward_prob, differenceRawMDP]
          rw [basicRawMDP_prob_randV_one _ _ _ _ hk1]; simp [hp0]
        · refine ⟨.base (.randV ⟨k.val - 1, by omega⟩), ?_, .inr ?_⟩
          · simp only [M, differenceMDP, AbsorbingMDP.withReachabilityReward_prob, differenceRawMDP]
            rw [basicRawMDP_prob_randV_gt_one _ _ _ _ hk0 hk1]
            have hne := basicChild0_ne_randV_pos (n := n) ⟨k.val - 2, by omega⟩
              (m := ⟨k.val - 1, by omega⟩) (by dsimp; omega)
            rw [ite_eq_left rfl, ite_eq_right hne, add_zero]; exact hp0 _
          · have hlt : basicRank (BasicState.randV (n := n) ⟨k.val - 1, by omega⟩) <
                basicRank (.randV k) := by
              rw [basicRank_randV, basicRank_randV]; dsimp only; split_ifs <;> omega
            exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

/-- **Lemma 4 (`lemma:diffbound`, `melekopoglou.tex:166-179`)** + base-value preservation:
on `differenceMDP`, every base state has the exact same value as in `basicMDP`, and for every
min-vertex `k`, `diff'(k) = appeal(k, false) - appeal(k, true) = (∏ q_i) * diff(k)` if `S_k = true`
and `(∏ r_i) * diff(k)` if `S_k = false`. -/
theorem lemma_diffbound {n : ℕ} {p : Fin n → ℝ}
    {q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ}
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hq0 : ∀ k i, 0 < q k i) (hq1 : ∀ k i, q k i < 1)
    (hr0 : ∀ k i, 0 < r k i) (hr1 : ∀ k i, r k i < 1)
    (c : ℝ) (π : AbsorbingMDP.Policy (DiffState n) (DiffAction n)) :
    let M := differenceMDP n p q r (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
      (fun k i ↦ (hq0 k i).le) (fun k i ↦ (hq1 k i).le)
      (fun k i ↦ (hr0 k i).le) (fun k i ↦ (hr1 k i).le) c
    let π_base : AbsorbingMDP.Policy (BasicState n) (BasicAction n) :=
      diffProjPolicy π
    (∀ b : BasicState n, M.val π (.base b) =
      (basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c).val π_base b) ∧
    (∀ k : Fin n,
      M.appeal π (.base (.minV k)) false - M.appeal π (.base (.minV k)) true =
        (if π (.base (.minV k)) then ∏ i, q k i else ∏ i, r k i) *
          basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π_base k) := by
  set M := differenceMDP n p q r (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
    (fun k i ↦ (hq0 k i).le) (fun k i ↦ (hq1 k i).le)
    (fun k i ↦ (hr0 k i).le) (fun k i ↦ (hr1 k i).le) c
  set Mb := basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
  let π_base : AbsorbingMDP.Policy (BasicState n) (BasicAction n) :=
    diffProjPolicy π
  have hπ : M.IsProper π := differenceMDP_isProper n p q r hp0 hp1 hq0 hq1 hr0 hr1 c π
  have hπb : Mb.IsProper π_base := basicMDP_isProper n p hp0 hp1 c π_base
  have hchain : ∀ (k : Fin n) (side : Bool),
      M.val π (diffEntry k side) =
        (∏ i, if side then r k i else q k i) *
          M.val π (if side then .base (.randV k.succ) else .base (basicChild0 k)) +
        (1 - ∏ i, if side then r k i else q k i) * M.val π (.base (.minV k)) := by
    intro k side
    let probF : Fin (diffGadgetLen n k) → ℝ := fun i ↦ if side then r k i else q k i
    let v : Fin (diffGadgetLen n k + 1) → ℝ := fun i ↦
      if h : i.val < diffGadgetLen n k then M.val π (.gadget k side ⟨i.val, h⟩)
      else M.val π (if side then .base (.randV k.succ) else .base (basicChild0 k))
    have hstep : ∀ i : Fin (diffGadgetLen n k),
        v i.castSucc = probF i * v i.succ + (1 - probF i) * M.val π (.base (.minV k)) := by
      intro i
      simp only [v, Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceDIte]
      have hpi : π (.gadget k side i) = () := rfl
      have hns1 : DiffState.base .sink1 ≠ diffChainNext k side i := by
        unfold diffChainNext; split_ifs
        · simp
        · simp
        · intro h; exact basicChild0_ne_sink1 k (DiffState.base.inj h)
      have hns2 : DiffState.base .sink1 ≠ .base (.minV k) := by simp
      have hr : M.reward (.gadget k side i) () = 0 := by
        simp [M, differenceMDP, differenceRawMDP, hns1, hns2]
      have hp : ∀ s', M.prob (.gadget k side i) () s' =
          (if s' = diffChainNext k side i then probF i else 0) +
            (if s' = .base (.minV k) then 1 - probF i else 0) := fun s' ↦ by
        simp [M, differenceMDP, differenceRawMDP, probF]
      rw [hπ.val_eq_bellman, hpi, hr, zero_add]
      simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      unfold diffChainNext
      split_ifs with h1 <;> rfl
    have hend : v (Fin.last (diffGadgetLen n k)) =
        M.val π (if side then .base (.randV k.succ) else .base (basicChild0 k)) := by
      simp [v]
    have hloop := chain_loop_eq probF v (M.val π (.base (.minV k)))
      (M.val π (if side then .base (.randV k.succ) else .base (basicChild0 k))) hstep hend
    unfold diffEntry
    by_cases h0 : 0 < diffGadgetLen n k
    · simp only [h0, ↓reduceDIte]
      have hv0 : v 0 = M.val π (.gadget k side ⟨0, h0⟩) := by simp [v, h0]
      rw [← hv0]; exact hloop
    · simp only [h0, ↓reduceDIte]
      have _hlen0 : diffGadgetLen n k = 0 := Nat.eq_zero_of_not_pos h0
      have hprod1 : ∏ i : Fin (diffGadgetLen n k), (if side then r k i else q k i) = 1 := by
        rw [Finset.prod_eq_one]; intro i; exact absurd i.isLt (by omega)
      rw [hprod1]; ring
  have hbase_eq : ∀ b : BasicState n, M.val π (.base b) = Mb.val π_base b := fun b ↦
    congr_fun (hπb.val_eq_of_bellman (v := fun b ↦ M.val π (.base b)) fun b ↦ by
    cases b with
    | sink0 =>
      rw [hπ.val_sink (by simp [M, differenceMDP, differenceRawMDP])]
      have hsin : (BasicState.sink0 : BasicState n) ∈ Mb.sinks := by rw [basicMDP_sinks]; simp
      simp [Mb.reward_sink _ hsin, Mb.prob_sink _ hsin]
    | sink1 =>
      rw [hπ.val_sink (by simp [M, differenceMDP, differenceRawMDP])]
      have hsin : (BasicState.sink1 : BasicState n) ∈ Mb.sinks := by rw [basicMDP_sinks]; simp
      simp [Mb.reward_sink _ hsin, Mb.prob_sink _ hsin]
    | randV k =>
      have hpi_u : π (.base (.randV k)) = () := rfl
      have hpi_b : π_base (.randV k) = () := rfl
      have hsum_eq : ∑ s' : DiffState n,
          M.prob (.base (.randV k)) () s' * M.val π s' =
          ∑ b' : BasicState n, Mb.prob (.randV k) () b' * M.val π (.base b') := by
        rw [Fintype.sum_equiv (diffStateEquiv n) _ (fun x ↦ match x with
          | .inl b' => Mb.prob (.randV k) () b' * M.val π (.base b') | .inr _ => 0)
          (fun x ↦ by
            cases x with
            | base b' => rfl
            | gadget _ _ _ => simp [M, differenceMDP, differenceRawMDP, diffStateEquiv])]
        simp
      have hr : M.reward (.base (.randV k)) () = Mb.reward (.randV k) () := by
        dsimp only [M, Mb]; rw [basicMDP_reward_randV_eq]
        simp [differenceMDP, differenceRawMDP]
      rw [hπ.val_eq_bellman, hpi_u, hpi_b, hr, hsum_eq]
    | minV k =>
      have hprod_pos : ∀ side : Bool, 0 < ∏ i : Fin (diffGadgetLen n k),
          if side then r k i else q k i := fun side ↦
        Finset.prod_pos fun i _ ↦ by cases side <;> simp [hq0, hr0]
      cases hpi : π (.base (.minV k)) with
      | false =>
        have hns1 : DiffState.base .sink1 ≠ diffEntry k false := by
          unfold diffEntry
          by_cases h0 : 0 < diffGadgetLen n k
          · simp [h0]
          · simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
            intro h; exact basicChild0_ne_sink1 k (DiffState.base.inj h)
        have hr : M.reward (.base (.minV k)) false = 0 := by
          simp [M, differenceMDP, differenceRawMDP, hns1]
        have hp : ∀ s', M.prob (.base (.minV k)) false s' =
            if s' = diffEntry k false then 1 else 0 := fun s' ↦ by
          simp [M, differenceMDP, differenceRawMDP]
        have hb : M.val π (.base (.minV k)) = M.val π (diffEntry k false) := by
          rw [hπ.val_eq_bellman, hpi, hr, zero_add]; simp [hp]
        have hch := hchain k false
        simp only [Bool.false_eq_true, ↓reduceIte] at hch
        rw [hch] at hb
        have hval_eq : M.val π (.base (.minV k)) = M.val π (.base (basicChild0 k)) := by
          have hp' := (hprod_pos false).ne'
          have h0 : (∏ i, q k i) *
              (M.val π (.base (.minV k)) - M.val π (.base (basicChild0 k))) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hp')
        rw [hval_eq]
        have hpi' : π_base (.minV k) = false := hpi
        rw [hpi', basicMDP_reward_minV_false, zero_add]
        simp [Mb, basicMDP_prob_eq, basicRawMDP_prob_minV_false]
      | true =>
        have hns1 : DiffState.base .sink1 ≠ diffEntry k true := by
          unfold diffEntry
          by_cases h0 : 0 < diffGadgetLen n k <;> simp [h0]
        have hr : M.reward (.base (.minV k)) true = 0 := by
          simp [M, differenceMDP, differenceRawMDP, hns1]
        have hp : ∀ s', M.prob (.base (.minV k)) true s' =
            if s' = diffEntry k true then 1 else 0 := fun s' ↦ by
          simp [M, differenceMDP, differenceRawMDP]
        have hb : M.val π (.base (.minV k)) = M.val π (diffEntry k true) := by
          rw [hπ.val_eq_bellman, hpi, hr, zero_add]; simp [hp]
        have hch := hchain k true
        simp only [↓reduceIte] at hch
        rw [hch] at hb
        have hval_eq : M.val π (.base (.minV k)) = M.val π (.base (.randV k.succ)) := by
          have hp' := (hprod_pos true).ne'
          have h0 : (∏ i, r k i) *
              (M.val π (.base (.minV k)) - M.val π (.base (.randV k.succ))) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hp')
        rw [hval_eq]
        have hpi' : π_base (.minV k) = true := hpi
        rw [hpi', basicMDP_reward_minV_true, zero_add]
        simp [Mb, basicMDP_prob_eq, basicRawMDP_prob_minV_true]) b
  refine ⟨hbase_eq, fun k ↦ ?_⟩
  have happ : ∀ a : Bool, M.appeal π (.base (.minV k)) a = M.val π (diffEntry k a) := by
    intro a; rw [AbsorbingMDP.appeal_eq]
    have hns1 : DiffState.base .sink1 ≠ diffEntry k a := by
      unfold diffEntry; split_ifs
      · simp
      · simp
      · intro h; exact basicChild0_ne_sink1 k (DiffState.base.inj h)
    cases a <;> simp [M, differenceMDP, differenceRawMDP, hns1]
  rw [happ false, happ true, hchain k false, hchain k true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hvm := hπb.val_eq_bellman (.minV k)
  cases hpi : π (.base (.minV k)) with
  | false =>
    have hpi' : π_base (.minV k) = false := hpi
    have hv_eq : M.val π (.base (.minV k)) = M.val π (.base (basicChild0 k)) := by
      rw [hbase_eq, hbase_eq, hvm, hpi', basicMDP_reward_minV_false, zero_add]
      simp [Mb, basicMDP_prob_eq, basicRawMDP_prob_minV_false]
    rw [hv_eq, hbase_eq, hbase_eq, basicDiff_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, Mb, π_base]; ring
  | true =>
    have hpi' : π_base (.minV k) = true := hpi
    have hv_eq : M.val π (.base (.minV k)) = M.val π (.base (.randV k.succ)) := by
      rw [hbase_eq, hbase_eq, hvm, hpi', basicMDP_reward_minV_true, zero_add]
      simp [Mb, basicMDP_prob_eq, basicRawMDP_prob_minV_true]
    rw [hv_eq, hbase_eq, hbase_eq, basicDiff_eq]
    simp only [↓reduceIte, Mb, π_base]; ring

/-- **Repaired Theorem 6 (`thm:difference`, `melekopoglou.tex:182-217`)**:
for `n ≥ 3`, `p_1 ∈ (0, 1)`, `p_k ∈ (1/3, 2/3)` for all `k ≥ 2` (so `|p_k - S_{k-1}| > 1/3`),
`q, r ∈ (1/2, 1/2 + 1/n)`, and `c > 0`, Difference PI on `differenceMDP` starting from `00…0`
takes exactly `2^n - 1` switches (`2^n` iterations) to reach the optimal policy `00…01`. -/
theorem theorem_difference {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ}
    {q r : (k : Fin n) → Fin (diffGadgetLen n k) → ℝ}
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (hp_lo : ∀ k : Fin n, 0 < k.val → (1 / 3 : ℝ) < p k)
    (hp_hi : ∀ k : Fin n, 0 < k.val → p k < 2 / 3)
    (hq_lo : ∀ k i, 1 / 2 < q k i) (hq_hi : ∀ k i, q k i < 1 / 2 + 1 / (n : ℝ))
    (hr_lo : ∀ k i, 1 / 2 < r k i) (hr_hi : ∀ k i, r k i < 1 / 2 + 1 / (n : ℝ))
    {c : ℝ} (hc : 0 < c)
    (πs : ℕ → AbsorbingMDP.Policy (DiffState n) (DiffAction n))
    (hrun : AbsorbingMDP.IsRun
      (differenceMDP n p q r (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
        (fun k i ↦ le_trans (by norm_num) (hq_lo k i).le)
        (fun k i ↦ le_trans (hq_hi k i).le (by
          have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
          linarith))
        (fun k i ↦ le_trans (by norm_num) (hr_lo k i).le)
        (fun k i ↦ le_trans (hr_hi k i).le (by
          have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
          linarith)) c).IsDifferenceStep
      (diffAllZeroPolicy n) (2 ^ n - 1) πs) :
    (∀ t < 2 ^ n - 1, ∃ s,
      (differenceMDP n p q r (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
        (fun k i ↦ le_trans (by norm_num) (hq_lo k i).le)
        (fun k i ↦ le_trans (hq_hi k i).le (by
          have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
          linarith))
        (fun k i ↦ le_trans (by norm_num) (hr_lo k i).le)
        (fun k i ↦ le_trans (hr_hi k i).le (by
          have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
          linarith)) c).Switchable (πs t) s) ∧
    (∀ k : Fin n, πs (2 ^ n - 1) (.base (.minV k)) = (k.val == 0)) ∧
    (differenceMDP n p q r (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
      (fun k i ↦ le_trans (by norm_num) (hq_lo k i).le)
      (fun k i ↦ le_trans (hq_hi k i).le (by
        have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
        linarith))
      (fun k i ↦ le_trans (by norm_num) (hr_lo k i).le)
      (fun k i ↦ le_trans (hr_hi k i).le (by
        have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
        linarith)) c).IsLocallyOptimal (πs (2 ^ n - 1)) := by
  have hq0 : ∀ k i, 0 < q k i := fun k i ↦ lt_trans (by norm_num) (hq_lo k i)
  have hq1 : ∀ k i, q k i < 1 := fun k i ↦ lt_of_lt_of_le (hq_hi k i) (by
    have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
    linarith)
  have hr0 : ∀ k i, 0 < r k i := fun k i ↦ lt_trans (by norm_num) (hr_lo k i)
  have hr1 : ∀ k i, r k i < 1 := fun k i ↦ lt_of_lt_of_le (hr_hi k i) (by
    have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
    linarith)
  set M := differenceMDP n p q r (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
    (fun k i ↦ (hq0 k i).le) (fun k i ↦ (hq1 k i).le)
    (fun k i ↦ (hr0 k i).le) (fun k i ↦ (hr1 k i).le) c
  set Mb := basicMDP n p (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) c
  have hdiff'_inc : ∀ (π : AbsorbingMDP.Policy (DiffState n) (DiffAction n)) (k : ℕ)
      (hk : k + 1 < n),
      |M.appeal π (.base (.minV ⟨k, by omega⟩)) false -
        M.appeal π (.base (.minV ⟨k, by omega⟩)) true| <
      |M.appeal π (.base (.minV ⟨k + 1, hk⟩)) false -
        M.appeal π (.base (.minV ⟨k + 1, hk⟩)) true| := by
    intro π k hk
    let π_base : AbsorbingMDP.Policy (BasicState n) (BasicAction n) :=
      diffProjPolicy π
    obtain ⟨_, hdb⟩ := lemma_diffbound hp0 hp1 hq0 hq1 hr0 hr1 c π
    rw [hdb ⟨k, by omega⟩, hdb ⟨k + 1, hk⟩, (lemma_diff_basic hp0 hp1 c π_base).2 k hk]
    have hdk_ne : basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π_base
        ⟨k, by omega⟩ ≠ 0 := by
      have h0 : ∀ h0 : 0 < n,
          basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π_base ⟨0, h0⟩ < 0 := fun h0 ↦ by
        rw [(lemma_diff_basic hp0 hp1 c π_base).1 h0]; nlinarith [hp0 ⟨0, h0⟩]
      exact @mc_diff_sign _ _ (fun i _ ↦ hp0 i) (fun i _ ↦ hp1 i)
        (fun j ↦ π_base (.minV j)) _ h0 (lemma_diff_basic hp0 hp1 c π_base).2 ⟨k, by omega⟩
    have hdk_pos : 0 < |basicDiff (fun j ↦ (hp0 j).le) (fun j ↦ (hp1 j).le) c π_base
        ⟨k, by omega⟩| := abs_pos.mpr hdk_ne
    have hp_gap : (1 / 3 : ℝ) <
        |p ⟨k + 1, hk⟩ - if π_base (.minV ⟨k, by omega⟩) then 1 else 0| := by
      cases π_base (.minV ⟨k, by omega⟩)
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, abs_of_pos (hp0 _)]
        exact hp_lo ⟨k + 1, hk⟩ (Nat.succ_pos k)
      · simp only [↓reduceIte, abs_of_neg (sub_neg.mpr (hp1 _))]
        linarith [hp_hi ⟨k + 1, hk⟩ (Nat.succ_pos k)]
    have hprod_lo : (1 / 2 : ℝ) ^ (diffGadgetLen n ⟨k + 1, hk⟩) ≤
        |if π (.base (.minV ⟨k + 1, hk⟩)) then ∏ i, q ⟨k + 1, hk⟩ i
          else ∏ i, r ⟨k + 1, hk⟩ i| := by
      have hpos : 0 < (if π (.base (.minV ⟨k + 1, hk⟩)) then ∏ i, q ⟨k + 1, hk⟩ i
          else ∏ i, r ⟨k + 1, hk⟩ i) := by
        split_ifs <;> apply Finset.prod_pos <;> intro i _ <;> simp [hq0, hr0]
      rw [abs_of_pos hpos]
      split_ifs
      · calc (1 / 2 : ℝ) ^ (diffGadgetLen n ⟨k + 1, hk⟩)
            = ∏ _i : Fin (diffGadgetLen n ⟨k + 1, hk⟩), (1 / 2 : ℝ) := by simp
          _ ≤ ∏ i : Fin (diffGadgetLen n ⟨k + 1, hk⟩), q ⟨k + 1, hk⟩ i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun i _ ↦ (hq_lo ⟨k + 1, hk⟩ i).le)
      · calc (1 / 2 : ℝ) ^ (diffGadgetLen n ⟨k + 1, hk⟩)
            = ∏ _i : Fin (diffGadgetLen n ⟨k + 1, hk⟩), (1 / 2 : ℝ) := by simp
          _ ≤ ∏ i : Fin (diffGadgetLen n ⟨k + 1, hk⟩), r ⟨k + 1, hk⟩ i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun i _ ↦ (hr_lo ⟨k + 1, hk⟩ i).le)
    have hprod_hi :
        |if π (.base (.minV ⟨k, by omega⟩)) then ∏ i, q ⟨k, by omega⟩ i
          else ∏ i, r ⟨k, by omega⟩ i| ≤
        (1 / 2 + 1 / (n : ℝ)) ^ (diffGadgetLen n ⟨k, by omega⟩) := by
      have hpos : 0 < (if π (.base (.minV ⟨k, by omega⟩)) then ∏ i, q ⟨k, by omega⟩ i
          else ∏ i, r ⟨k, by omega⟩ i) := by
        split_ifs <;> apply Finset.prod_pos <;> intro i _ <;> simp [hq0, hr0]
      rw [abs_of_pos hpos]
      split_ifs
      · calc ∏ i : Fin (diffGadgetLen n ⟨k, by omega⟩), q ⟨k, by omega⟩ i
            ≤ ∏ _i : Fin (diffGadgetLen n ⟨k, by omega⟩), (1 / 2 + 1 / (n : ℝ)) :=
              Finset.prod_le_prod₀ (fun i _ ↦ (hq0 ⟨k, by omega⟩ i).le)
                (fun i _ ↦ (hq_hi ⟨k, by omega⟩ i).le)
          _ = (1 / 2 + 1 / (n : ℝ)) ^ (diffGadgetLen n ⟨k, by omega⟩) := by simp
      · calc ∏ i : Fin (diffGadgetLen n ⟨k, by omega⟩), r ⟨k, by omega⟩ i
            ≤ ∏ _i : Fin (diffGadgetLen n ⟨k, by omega⟩), (1 / 2 + 1 / (n : ℝ)) :=
              Finset.prod_le_prod₀ (fun i _ ↦ (hr0 ⟨k, by omega⟩ i).le)
                (fun i _ ↦ (hr_hi ⟨k, by omega⟩ i).le)
          _ = (1 / 2 + 1 / (n : ℝ)) ^ (diffGadgetLen n ⟨k, by omega⟩) := by simp
    have hpow_key : (1 / 2 + 1 / (n : ℝ)) ^ (diffGadgetLen n ⟨k, by omega⟩) ≤
        (1 / 2 : ℝ) ^ (diffGadgetLen n ⟨k + 1, hk⟩) * (1 / 3) := by
      have heq : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
      simp only [diffGadgetLen, heq]
      exact diffGadgetLenDist_pow_le hn (n - 1 - (k + 1))
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : (1 / 2 + 1 / (n : ℝ)) ^ (diffGadgetLen n ⟨k, by omega⟩) <
        (1 / 2 : ℝ) ^ (diffGadgetLen n ⟨k + 1, hk⟩) *
          |p ⟨k + 1, hk⟩ - if π_base (.minV ⟨k, by omega⟩) then 1 else 0| :=
      lt_of_le_of_lt hpow_key (mul_lt_mul_of_pos_left hp_gap (by positivity))
    have h2 : |if π (.base (.minV ⟨k, by omega⟩)) then ∏ i, q ⟨k, by omega⟩ i
          else ∏ i, r ⟨k, by omega⟩ i| <
        |if π (.base (.minV ⟨k + 1, hk⟩)) then ∏ i, q ⟨k + 1, hk⟩ i
          else ∏ i, r ⟨k + 1, hk⟩ i| *
          |p ⟨k + 1, hk⟩ - if π_base (.minV ⟨k, by omega⟩) then 1 else 0| :=
      lt_of_le_of_lt hprod_hi
        (lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hprod_lo (abs_nonneg _)))
    have := mul_lt_mul_of_pos_right h2 hdk_pos
    simpa [mul_assoc] using this
  have hsw_M : ∀ (π : AbsorbingMDP.Policy (DiffState n) (DiffAction n)),
      (∀ s : DiffState n, (∀ k, s ≠ .base (.minV k)) → ¬M.Switchable π s) ∧
      (∀ k : Fin n,
        let π_base : AbsorbingMDP.Policy (BasicState n) (BasicAction n) :=
          diffProjPolicy π
        M.Switchable π (.base (.minV k)) ↔ Mb.Switchable π_base (.minV k)) ∧
      (∀ k : Fin n, M.Switchable π (.base (.minV k)) →
        M.appeal π (.base (.minV k)) (!π (.base (.minV k))) - M.val π (.base (.minV k)) =
          |M.appeal π (.base (.minV k)) false - M.appeal π (.base (.minV k)) true|) := by
    intro π
    have hπ : M.IsProper π := differenceMDP_isProper n p q r hp0 hp1 hq0 hq1 hr0 hr1 c π
    obtain ⟨_, hdb⟩ := lemma_diffbound hp0 hp1 hq0 hq1 hr0 hr1 c π
    have hprod_pos : ∀ k : Fin n,
        0 < (if π (.base (.minV k)) then ∏ i, q k i else ∏ i, r k i) :=
      fun k ↦ by split_ifs <;> apply Finset.prod_pos <;> intro i _ <;> simp [hq0, hr0]
    refine ⟨fun s hs ↦ ?_, fun k ↦ ?_, fun k hsw ↦ ?_⟩
    · rw [AbsorbingMDP.switchable_iff]; rintro ⟨hns, a, ha⟩
      cases s with
      | gadget _ _ _ =>
        have hpi : π _ = a := rfl; rw [← hpi, hπ.appeal_self] at ha; exact lt_irrefl _ ha
      | base b =>
        cases b with
        | minV k => exact hs k rfl
        | sink0 =>
          exact hns (by simp [M, differenceMDP, differenceRawMDP])
        | sink1 =>
          exact hns (by simp [M, differenceMDP, differenceRawMDP])
        | randV k =>
          have hpi : π _ = a := rfl; rw [← hpi, hπ.appeal_self] at ha; exact lt_irrefl _ ha
    · dsimp only
      have hns : DiffState.base (.minV k) ∉ M.sinks := by
        simp [M, differenceMDP, differenceRawMDP]
      rw [AbsorbingMDP.switchable_iff, (basicMDP_switchable_iff hp0 hp1 c _).2 k]
      constructor
      · rintro ⟨_, a, ha⟩
        cases hpi : π (.base (.minV k)) with
        | false =>
          cases a with
          | false => rw [← hpi, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
          | true =>
            rw [← hπ.appeal_self, hpi] at ha
            have hneg : M.appeal π (.base (.minV k)) false -
                M.appeal π (.base (.minV k)) true < 0 := by linarith
            rw [hdb k, hpi] at hneg
            exact .inl ⟨hpi, neg_of_mul_neg_right hneg (by simpa [hpi] using (hprod_pos k).le)⟩
        | true =>
          cases a with
          | true => rw [← hpi, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
          | false =>
            rw [← hπ.appeal_self, hpi] at ha
            have hpos : 0 < M.appeal π (.base (.minV k)) false -
                M.appeal π (.base (.minV k)) true := by linarith
            rw [hdb k, hpi] at hpos
            exact .inr ⟨hpi, pos_of_mul_pos_right hpos (by simpa [hpi] using (hprod_pos k).le)⟩
      · rintro (⟨hpi, hneg⟩ | ⟨hpi, hpos⟩)
        · refine ⟨hns, true, ?_⟩
          have hpi' : π (.base (.minV k)) = false := hpi
          have h1 := hdb k; rw [hpi'] at h1
          have h2 : M.appeal π (.base (.minV k)) false -
              M.appeal π (.base (.minV k)) true < 0 := by
            rw [h1]; exact mul_neg_of_pos_of_neg (by simpa [hpi'] using hprod_pos k) hneg
          rw [← hπ.appeal_self, hpi']; linarith
        · refine ⟨hns, false, ?_⟩
          have hpi' : π (.base (.minV k)) = true := hpi
          have h1 := hdb k; rw [hpi'] at h1
          have h2 : 0 < M.appeal π (.base (.minV k)) false -
              M.appeal π (.base (.minV k)) true := by
            rw [h1]; exact mul_pos (by simpa [hpi'] using hprod_pos k) hpos
          rw [← hπ.appeal_self, hpi']; linarith
    · rw [AbsorbingMDP.switchable_iff] at hsw
      obtain ⟨_, a, ha⟩ := hsw
      cases hpi : π (.base (.minV k)) with
      | false =>
        cases a with
        | false => rw [← hpi, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | true =>
          rw [← hπ.appeal_self, hpi] at ha
          rw [← hπ.appeal_self, hpi, Bool.not_false, abs_of_neg (by linarith)]; ring
      | true =>
        cases a with
        | true => rw [← hpi, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
        | false =>
          rw [← hπ.appeal_self, hpi] at ha
          rw [← hπ.appeal_self, hpi, Bool.not_true, abs_of_pos (by linarith)]
  let proj : AbsorbingMDP.Policy (DiffState n) (DiffAction n) →
      AbsorbingMDP.Policy (BasicState n) (BasicAction n) :=
    diffProjPolicy
  have hdiff_to_simple : ∀ π π', M.IsDifferenceStep π π' → Mb.IsSimpleStep (proj π) (proj π') := by
    intro π π' hds
    rw [AbsorbingMDP.isDifferenceStep_iff] at hds
    rw [AbsorbingMDP.isSimpleStep_iff]
    obtain ⟨s, hsw, himp, hmax, hfix⟩ := hds
    obtain ⟨hnon, hmin, hgap⟩ := hsw_M π
    have hs_min : ∃ k : Fin n, s = .base (.minV k) := by
      by_contra hno; push Not at hno; exact hnon s hno hsw
    obtain ⟨k, rfl⟩ := hs_min
    have hπ : M.IsProper π := differenceMDP_isProper n p q r hp0 hp1 hq0 hq1 hr0 hr1 c π
    have hflip : π' (.base (.minV k)) = !π (.base (.minV k)) := by
      cases h1 : π (.base (.minV k)) <;> cases h2 : π' (.base (.minV k)) <;> try rfl
      all_goals (rw [h2, ← h1, hπ.appeal_self] at himp; exact absurd himp (lt_irrefl _))
    refine ⟨.minV k, (hmin k).mp hsw, ?_, ?_, ?_⟩
    · intro t ht
      have ht_min : ∃ j : Fin n, t = .minV j := by
        by_contra hno; push Not at hno
        exact (basicMDP_switchable_iff hp0 hp1 c (proj π)).1 t hno ht
      obtain ⟨j, rfl⟩ := ht_min
      by_contra hlt_ord
      have hkj : k < j := not_le.mp (mt (basicState_minV_le_iff j k).mpr hlt_ord)
      have hswj : M.Switchable π (.base (.minV j)) := (hmin j).mpr ht
      have hmono : ∀ (a b : Fin n), a < b →
          |M.appeal π (.base (.minV a)) false - M.appeal π (.base (.minV a)) true| <
          |M.appeal π (.base (.minV b)) false - M.appeal π (.base (.minV b)) true| := by
        intro a b hab
        suffices h : ∀ d : ℕ, ∀ b : Fin n, b.val = a.val + 1 + d →
            |M.appeal π (.base (.minV a)) false - M.appeal π (.base (.minV a)) true| <
            |M.appeal π (.base (.minV b)) false - M.appeal π (.base (.minV b)) true| from
          h (b.val - a.val - 1) b (by have : a.val < b.val := hab; omega)
        intro d; induction d with
        | zero =>
          intro b hb
          have hlt : a.val + 1 < n := by have := b.isLt; omega
          have hbeq : b = ⟨a.val + 1, hlt⟩ := Fin.ext hb
          rw [hbeq]; exact hdiff'_inc π a.val hlt
        | succ d ih =>
          intro b hb
          have hlt1 : a.val + 1 + d < n := by have := b.isLt; omega
          have hlt2 : (a.val + 1 + d) + 1 < n := by have := b.isLt; omega
          have hbeq : b = ⟨(a.val + 1 + d) + 1, hlt2⟩ := Fin.ext hb
          rw [hbeq]
          exact lt_trans (ih ⟨a.val + 1 + d, hlt1⟩ rfl) (hdiff'_inc π (a.val + 1 + d) hlt2)
      have hgt_abs := hmono k j hkj
      have hle_max := hmax (.base (.minV j)) (!π (.base (.minV j)))
      rw [hflip, hgap k hsw, hgap j hswj] at hle_max
      linarith
    · have hsw_b := (hmin k).mp hsw
      have hsw_iff_b := (basicMDP_switchable_iff hp0 hp1 c (proj π)).2 k |>.mp hsw_b
      have hπb : Mb.IsProper (proj π) := basicMDP_isProper n p hp0 hp1 c (proj π)
      have happ_f : Mb.appeal (proj π) (.minV k) false = Mb.val (proj π) (basicChild0 k) :=
        basicMDP_appeal_minV_false ..
      have happ_t : Mb.appeal (proj π) (.minV k) true = Mb.val (proj π) (.randV k.succ) :=
        basicMDP_appeal_minV_true ..
      have hproj_eq : proj π' (.minV k) = !π (.base (.minV k)) := hflip
      rw [hproj_eq]
      rcases hsw_iff_b with ⟨hpi, hneg⟩ | ⟨hpi, hpos⟩
      · have hpi' : π (.base (.minV k)) = false := hpi
        rw [hpi', Bool.not_false, ← hπb.appeal_self, show proj π (.minV k) = false from hpi',
          happ_f, happ_t]
        rw [basicDiff_eq] at hneg; linarith
      · have hpi' : π (.base (.minV k)) = true := hpi
        rw [hpi', Bool.not_true, ← hπb.appeal_self, show proj π (.minV k) = true from hpi',
          happ_t, happ_f]
        rw [basicDiff_eq] at hpos; linarith
    · intro t ht
      cases t with
      | minV j => exact hfix (.base (.minV j)) (fun h ↦ ht (by cases h; rfl))
      | _ => rfl
  rw [AbsorbingMDP.isRun_iff] at hrun
  have hrun_b : AbsorbingMDP.IsRun Mb.IsSimpleStep
      (basicAllZeroPolicy n) (2 ^ n - 1) (fun t ↦ proj (πs t)) := by
    rw [AbsorbingMDP.isRun_iff]
    refine ⟨?_, fun t ht ↦ hdiff_to_simple _ _ (hrun.2 t ht)⟩
    rw [hrun.1, ← basicLiftPolicy_false]; rfl
  obtain ⟨hsw_b, hbits_b, hopt_b⟩ := theorem_simple (by omega : 1 ≤ n) hp0 hp1 hc _ hrun_b
  refine ⟨fun t ht ↦ ?_, fun k ↦ hbits_b k, ?_⟩
  · obtain ⟨s, hs⟩ := hsw_b t ht
    have hs_min : ∃ k : Fin n, s = .minV k := by
      by_contra hno; push Not at hno
      exact (basicMDP_switchable_iff hp0 hp1 c (proj (πs t))).1 s hno hs
    obtain ⟨k, rfl⟩ := hs_min
    exact ⟨.base (.minV k), ((hsw_M (πs t)).2.1 k).mpr hs⟩
  · rw [AbsorbingMDP.isLocallyOptimal_iff]
    rw [AbsorbingMDP.isLocallyOptimal_iff] at hopt_b
    intro s
    by_cases h : ∃ k : Fin n, s = .base (.minV k)
    · obtain ⟨k, rfl⟩ := h
      exact ((hsw_M (πs (2 ^ n - 1))).2.1 k).not.mpr (hopt_b (.minV k))
    · push Not at h
      exact (hsw_M (πs (2 ^ n - 1))).1 s h

/-! ### Case-1 Counterexample Witness for Literal `thm:difference` (`melekopoglou.tex:182-184`) -/

/-- **Counterexample to the literal `p_i ∈ (0, 1)` hypothesis of `thm:difference`**
(`melekopoglou.tex:183`): for `n = 3`, `q_j = r_j = 3/4 ∈ (1/2, 5/6)`, `p_1 = p_2 = 1/2`,
`p_3 = 2^(-20) ∈ (0, 1)`, and `c = 1`, Difference Policy Iteration from `000` switches vertex 2
first (`|diff'(2)| > |diff'(3)|`) and reaches the optimal policy `001` in just **5 switches**
(`6` iterations), strictly fewer than `2^3 = 8` iterations. -/
theorem counterexample_difference_literal :
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, (2 : ℝ)⁻¹ ^ 20]
    let q : (k : Fin 3) → Fin (diffGadgetLen 3 k) → ℝ := fun _ _ ↦ 3 / 4
    let r : (k : Fin 3) → Fin (diffGadgetLen 3 k) → ℝ := fun _ _ ↦ 3 / 4
    let hp0 : ∀ k, 0 < p k := fun k ↦ by fin_cases k <;> dsimp [p] <;> positivity
    let hp1 : ∀ k, p k < 1 := fun k ↦ by fin_cases k <;> dsimp [p] <;> norm_num
    let hq0 : ∀ k i, 0 < q k i := fun _ _ ↦ by norm_num
    let hq1 : ∀ k i, q k i < 1 := fun _ _ ↦ by norm_num
    let M := differenceMDP 3 p q r (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le)
      (fun k i ↦ (hq0 k i).le) (fun k i ↦ (hq1 k i).le)
      (fun k i ↦ (hq0 k i).le) (fun k i ↦ (hq1 k i).le) 1
    let π₀ : AbsorbingMDP.Policy (DiffState 3) (DiffAction 3) :=
      diffAllZeroPolicy 3
    (∀ k, 0 < p k ∧ p k < 1) ∧
    (∀ k i, 1 / 2 < q k i ∧ q k i < 1 / 2 + 1 / (3 : ℝ)) ∧
    ∃ πs : ℕ → AbsorbingMDP.Policy (DiffState 3) (DiffAction 3),
      AbsorbingMDP.IsRun M.IsDifferenceStep π₀ 5 πs ∧ M.IsLocallyOptimal (πs 5) := by
  intro p q r hp0 hp1 hq0 hq1 M π₀
  refine ⟨fun k ↦ ⟨hp0 k, hp1 k⟩, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  let pol : Bool → Bool → Bool → AbsorbingMDP.Policy (DiffState 3) (DiffAction 3) :=
    fun b0 b1 b2 s ↦ match s with
      | .base (.minV ⟨0, _⟩) => b0
      | .base (.minV ⟨1, _⟩) => b1
      | .base (.minV ⟨2, _⟩) => b2
      | .base .sink0 => ()
      | .base .sink1 => ()
      | .base (.randV _) => ()
      | .gadget _ _ _ => ()
  let πs : ℕ → AbsorbingMDP.Policy (DiffState 3) (DiffAction 3) := fun t ↦
    match t with
    | 0 => pol false false false
    | 1 => pol false true false
    | 2 => pol true true false
    | 3 => pol true true true
    | 4 => pol true false true
    | _ => pol true false false
  -- Compute exact gadget-length bounds: `f(2) = 0`, `1 ≤ f(1) ≤ 7`, `10 ≤ f(0)`.
  have hf2 : diffGadgetLen 3 ⟨2, by decide⟩ = 0 := diffGadgetLen_last (by decide)
  have hlog_neg : Real.log (1 / 2 + 1 / (3 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hf1_le : diffGadgetLen 3 ⟨1, by decide⟩ ≤ 7 := by
    change Nat.ceil (Real.log ((1 / 2 : ℝ) ^ 0 * (1 / 3)) / Real.log (1 / 2 + 1 / (3 : ℝ))) ≤ 7
    rw [Nat.ceil_le]
    have hle : Real.log (1 / 2 + 1 / (3 : ℝ)) * (7 : ℝ) ≤
        Real.log ((1 / 2 : ℝ) ^ 0 * (1 / 3)) := by
      have : Real.log ((1 / 2 + 1 / (3 : ℝ)) ^ 7) ≤ Real.log ((1 / 2 : ℝ) ^ 0 * (1 / 3)) :=
        Real.log_le_log (by positivity) (by norm_num)
      rw [Real.log_pow] at this; linarith
    exact (div_le_iff_of_neg hlog_neg).mpr (by linarith)
  have hf1_ge1 : 1 ≤ diffGadgetLen 3 ⟨1, by decide⟩ := by
    change 1 ≤ Nat.ceil (Real.log ((1 / 2 : ℝ) ^ 0 * (1 / 3)) / Real.log (1 / 2 + 1 / (3 : ℝ)))
    rw [Nat.one_le_iff_ne_zero]; intro hz
    have hle : Real.log ((1 / 2 : ℝ) ^ 0 * (1 / 3)) / Real.log (1 / 2 + 1 / (3 : ℝ)) ≤ 0 :=
      Nat.ceil_eq_zero.mp hz
    have hge := (div_le_iff_of_neg hlog_neg).mp hle
    have hlt : Real.log ((1 / 2 : ℝ) ^ 0 * (1 / 3)) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  have hf0_ge : 10 ≤ diffGadgetLen 3 ⟨0, by decide⟩ := by
    change 10 ≤ Nat.ceil (Real.log ((1 / 2 : ℝ) ^ (diffGadgetLen 3 ⟨1, by decide⟩) * (1 / 3)) /
      Real.log (1 / 2 + 1 / (3 : ℝ)))
    have hgt9 : (9 : ℝ) < Real.log ((1 / 2 : ℝ) ^ (diffGadgetLen 3 ⟨1, by decide⟩) * (1 / 3)) /
        Real.log (1 / 2 + 1 / (3 : ℝ)) := by
      rw [lt_div_iff_of_neg hlog_neg]
      have hpow : (1 / 2 : ℝ) ^ (diffGadgetLen 3 ⟨1, by decide⟩) * (1 / 3) ≤
          (1 / 2 : ℝ) * (1 / 3) := by
        have : (1 / 2 : ℝ) ^ (diffGadgetLen 3 ⟨1, by decide⟩) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hf1_ge1
        linarith
      have hlog_le := Real.log_le_log (by positivity) hpow
      have hlog_lt : Real.log ((1 / 2 : ℝ) * (1 / 3)) < Real.log ((1 / 2 + 1 / (3 : ℝ)) ^ 9) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hlog_lt
      linarith
    exact_mod_cast (lt_of_lt_of_le hgt9 (Nat.le_ceil _))
  -- Exact `diff'` formulas on `pol b0 b1 b2`.
  have hdiff'_eq : ∀ (b0 b1 b2 : Bool),
      let π := pol b0 b1 b2
      let d0 := M.appeal π (.base (.minV ⟨0, by decide⟩)) false -
        M.appeal π (.base (.minV ⟨0, by decide⟩)) true
      let d1 := M.appeal π (.base (.minV ⟨1, by decide⟩)) false -
        M.appeal π (.base (.minV ⟨1, by decide⟩)) true
      let d2 := M.appeal π (.base (.minV ⟨2, by decide⟩)) false -
        M.appeal π (.base (.minV ⟨2, by decide⟩)) true
      d0 = (3 / 4 : ℝ) ^ (diffGadgetLen 3 ⟨0, by decide⟩) * (-(1 / 2)) ∧
      d1 = (3 / 4 : ℝ) ^ (diffGadgetLen 3 ⟨1, by decide⟩) *
        ((1 / 2 - if b0 then 1 else 0) * (-(1 / 2))) ∧
      d2 = ((2 : ℝ)⁻¹ ^ 20 - if b1 then 1 else 0) *
        ((1 / 2 - if b0 then 1 else 0) * (-(1 / 2))) := by
    intro b0 b1 b2
    let π := pol b0 b1 b2
    let πb : AbsorbingMDP.Policy (BasicState 3) (BasicAction 3) :=
      diffProjPolicy π
    obtain ⟨_, hdb⟩ := lemma_diffbound hp0 hp1 hq0 hq1 hq0 hq1 1 π
    obtain ⟨hb0, hbstep⟩ := lemma_diff_basic hp0 hp1 1 πb
    have h0 : basicDiff (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) 1 πb ⟨0, by decide⟩ =
        -(1 / 2) := by
      rw [hb0 (by decide)]; dsimp [p]; norm_num
    have h1 : basicDiff (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) 1 πb ⟨1, by decide⟩ =
        (1 / 2 - if b0 then 1 else 0) * (-(1 / 2)) := by
      rw [hbstep 0 (by decide), h0]; dsimp only [πb]; simp only [diffProjPolicy_minV]
      dsimp [p, π, pol]; cases b0 <;> norm_num
    have h2 : basicDiff (fun k ↦ (hp0 k).le) (fun k ↦ (hp1 k).le) 1 πb ⟨2, by decide⟩ =
        ((2 : ℝ)⁻¹ ^ 20 - if b1 then 1 else 0) *
          ((1 / 2 - if b0 then 1 else 0) * (-(1 / 2))) := by
      rw [hbstep 1 (by decide), h1]; dsimp only [πb]; simp only [diffProjPolicy_minV]
      dsimp [p, π, pol]; cases b0 <;> cases b1 <;> norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [hdb ⟨0, by decide⟩, h0]
      simp only [q, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ite_self]
    · rw [hdb ⟨1, by decide⟩, h1]
      simp only [q, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ite_self]
    · rw [hdb ⟨2, by decide⟩, h2]
      simp only [q, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ite_self, hf2,
        pow_zero, one_mul]
  -- Helper packaging a single Difference PI step on `pol b0 b1 b2`.
  have hstep_helper : ∀ (b0 b1 b2 b0' b1' b2' : Bool) (k : Fin 3),
      (∀ j : Fin 3, j ≠ k → pol b0' b1' b2' (.base (.minV j)) = pol b0 b1 b2 (.base (.minV j))) →
      pol b0' b1' b2' (.base (.minV k)) = !pol b0 b1 b2 (.base (.minV k)) →
      0 < M.appeal (pol b0 b1 b2) (.base (.minV k)) (!pol b0 b1 b2 (.base (.minV k))) -
        M.val (pol b0 b1 b2) (.base (.minV k)) →
      (∀ j : Fin 3,
        M.appeal (pol b0 b1 b2) (.base (.minV j)) (!pol b0 b1 b2 (.base (.minV j))) -
          M.val (pol b0 b1 b2) (.base (.minV j)) ≤
        M.appeal (pol b0 b1 b2) (.base (.minV k)) (!pol b0 b1 b2 (.base (.minV k))) -
          M.val (pol b0 b1 b2) (.base (.minV k))) →
      M.IsDifferenceStep (pol b0 b1 b2) (pol b0' b1' b2') := by
    intro b0 b1 b2 b0' b1' b2' k hsame hflip hpos hmax
    have hπ := differenceMDP_isProper 3 p q r hp0 hp1 hq0 hq1 hq0 hq1 1 (pol b0 b1 b2)
    rw [AbsorbingMDP.isDifferenceStep_iff]
    refine ⟨.base (.minV k), ?_, ?_, ?_, ?_⟩
    · rw [AbsorbingMDP.switchable_iff]
      refine ⟨by simp [M, differenceMDP, differenceRawMDP],
        !pol b0 b1 b2 (.base (.minV k)), by linarith⟩
    · rw [hflip]; linarith
    · intro t a
      rw [hflip]
      cases t with
      | gadget _ _ _ =>
        have ha : a = pol b0 b1 b2 _ := rfl
        rw [ha, hπ.appeal_self, sub_self]; exact hpos.le
      | base b =>
        cases b with
        | sink0 =>
          have ha : a = pol b0 b1 b2 _ := rfl
          rw [ha, hπ.appeal_self, sub_self]; exact hpos.le
        | sink1 =>
          have ha : a = pol b0 b1 b2 _ := rfl
          rw [ha, hπ.appeal_self, sub_self]; exact hpos.le
        | randV _ =>
          have ha : a = pol b0 b1 b2 _ := rfl
          rw [ha, hπ.appeal_self, sub_self]; exact hpos.le
        | minV j =>
          by_cases hact : a = pol b0 b1 b2 (.base (.minV j))
          · rw [hact, hπ.appeal_self, sub_self]; exact hpos.le
          · have ha_eq : a = !pol b0 b1 b2 (.base (.minV j)) := by
              cases h1 : pol b0 b1 b2 (.base (.minV j)) <;> cases a <;> simp_all
            rw [ha_eq]; exact hmax j
    · intro t ht
      cases t with
      | gadget _ _ _ => rfl
      | base b =>
        cases b with
        | minV j => exact hsame j (fun h ↦ ht (by rw [h]))
        | _ => rfl
  -- Helper expressing `appeal(!b) - val` directly in terms of `d_k`.
  have hgap_val : ∀ (b0 b1 b2 : Bool) (k : Fin 3),
      M.appeal (pol b0 b1 b2) (.base (.minV k)) (!pol b0 b1 b2 (.base (.minV k))) -
        M.val (pol b0 b1 b2) (.base (.minV k)) =
      (if pol b0 b1 b2 (.base (.minV k)) then 1 else -1) *
        (M.appeal (pol b0 b1 b2) (.base (.minV k)) false -
          M.appeal (pol b0 b1 b2) (.base (.minV k)) true) := by
    intro b0 b1 b2 k
    have hπ := differenceMDP_isProper 3 p q r hp0 hp1 hq0 hq1 hq0 hq1 1 (pol b0 b1 b2)
    cases hpi : pol b0 b1 b2 (.base (.minV k)) <;>
      rw [← hπ.appeal_self, hpi] <;> simp <;> ring
  have hpow10 : (3 / 4 : ℝ) ^ (diffGadgetLen 3 ⟨0, by decide⟩) ≤ (3 / 4 : ℝ) ^ 10 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hf0_ge
  have _hpow10_num : (3 / 4 : ℝ) ^ (diffGadgetLen 3 ⟨0, by decide⟩) ≤ 60000 / 1048576 :=
    le_trans hpow10 (by norm_num)
  have hpow7 : (3 / 4 : ℝ) ^ 7 ≤ (3 / 4 : ℝ) ^ (diffGadgetLen 3 ⟨1, by decide⟩) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hf1_le
  have _hpow7_num : (2187 / 16384 : ℝ) ≤ (3 / 4 : ℝ) ^ (diffGadgetLen 3 ⟨1, by decide⟩) :=
    le_trans (by norm_num) hpow7
  have hpow1 : (3 / 4 : ℝ) ^ (diffGadgetLen 3 ⟨1, by decide⟩) ≤ 3 / 4 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) hf1_ge1
  have hpow0_pos : (0 : ℝ) < (3 / 4 : ℝ) ^ (diffGadgetLen 3 ⟨0, by decide⟩) := by positivity
  have _hpow1_pos : (0 : ℝ) < (3 / 4 : ℝ) ^ (diffGadgetLen 3 ⟨1, by decide⟩) := by positivity
  have h2m20 : (2 : ℝ)⁻¹ ^ 20 = 1 / 1048576 := by norm_num
  refine ⟨πs, ?_, ?_⟩
  · rw [AbsorbingMDP.isRun_iff]
    refine ⟨?_, ?_⟩
    · funext s; cases s with
      | base b => cases b with
        | minV k => fin_cases k <;> rfl
        | _ => rfl
      | gadget _ _ _ => rfl
    · intro t ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · -- `t = 0`: `000 → 010` (switches `k = 1`).
        obtain ⟨hd0, hd1, hd2⟩ := hdiff'_eq false false false
        refine hstep_helper false false false false true false ⟨1, by decide⟩
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl) rfl ?_ (fun j ↦ ?_)
        · rw [hgap_val, hd1]; simp only [pol, Bool.false_eq_true, ↓reduceIte]; linarith
        · fin_cases j <;> dsimp only
          · rw [hgap_val, hgap_val, hd0, hd1]; simp only [pol, Bool.false_eq_true, ↓reduceIte]
            linarith
          · exact le_rfl
          · rw [hgap_val, hgap_val, hd2, hd1, h2m20]; simp only [pol, Bool.false_eq_true,
            ↓reduceIte]
            linarith
      · -- `t = 1`: `010 → 110` (switches `k = 0`, the ONLY switchable vertex).
        obtain ⟨hd0, hd1, hd2⟩ := hdiff'_eq false true false
        refine hstep_helper false true false true true false ⟨0, by decide⟩
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl) rfl ?_ (fun j ↦ ?_)
        · rw [hgap_val, hd0]; simp only [pol, Bool.false_eq_true, ↓reduceIte]; linarith
        · fin_cases j <;> dsimp only
          · exact le_rfl
          · rw [hgap_val, hgap_val, hd0, hd1]; simp only [pol, Bool.false_eq_true, ↓reduceIte]
            linarith
          · rw [hgap_val, hgap_val, hd0, hd2, h2m20]; simp only [pol, Bool.false_eq_true,
            ↓reduceIte]
            linarith
      · -- `t = 2`: `110 → 111` (switches `k = 2`, since `|d'(2)| ≈ 1/4 > 3/16 ≥ |d'(1)|`).
        obtain ⟨hd0, hd1, hd2⟩ := hdiff'_eq true true false
        refine hstep_helper true true false true true true ⟨2, by decide⟩
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl) rfl ?_ (fun j ↦ ?_)
        · rw [hgap_val, hd2, h2m20]; simp only [pol, Bool.false_eq_true, ↓reduceIte]; norm_num
        · fin_cases j <;> dsimp only
          · rw [hgap_val, hgap_val, hd0, hd2, h2m20]; simp only [pol, Bool.false_eq_true,
            ↓reduceIte]
            linarith
          · rw [hgap_val, hgap_val, hd1, hd2, h2m20]; simp only [pol, Bool.false_eq_true,
            ↓reduceIte]
            linarith
          · exact le_rfl
      · -- `t = 3`: `111 → 101` (switches `k = 1`, the ONLY switchable vertex).
        obtain ⟨hd0, hd1, hd2⟩ := hdiff'_eq true true true
        refine hstep_helper true true true true false true ⟨1, by decide⟩
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl) rfl ?_ (fun j ↦ ?_)
        · rw [hgap_val, hd1]; simp only [pol, ↓reduceIte]; linarith
        · fin_cases j <;> dsimp only
          · rw [hgap_val, hgap_val, hd0, hd1]; simp only [pol, ↓reduceIte]; linarith
          · exact le_rfl
          · rw [hgap_val, hgap_val, hd2, hd1, h2m20]; simp only [pol, ↓reduceIte]; linarith
      · -- `t = 4`: `101 → 100` (switches `k = 2`, the ONLY switchable vertex).
        obtain ⟨hd0, hd1, hd2⟩ := hdiff'_eq true false true
        refine hstep_helper true false true true false false ⟨2, by decide⟩
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl) rfl ?_ (fun j ↦ ?_)
        · rw [hgap_val, hd2, h2m20]; simp only [pol, Bool.false_eq_true, ↓reduceIte]; norm_num
        · fin_cases j <;> dsimp only
          · rw [hgap_val, hgap_val, hd0, hd2, h2m20]; simp only [pol, Bool.false_eq_true,
            ↓reduceIte]
            linarith
          · rw [hgap_val, hgap_val, hd1, hd2, h2m20]; simp only [pol, Bool.false_eq_true,
            ↓reduceIte]
            linarith
          · exact le_rfl
  · -- `t = 5`: `100` is locally optimal!
    have hπ : M.IsProper (pol true false false) :=
      differenceMDP_isProper 3 p q r hp0 hp1 hq0 hq1 hq0 hq1 1 (pol true false false)
    obtain ⟨hd0, hd1, hd2⟩ := hdiff'_eq true false false
    rw [AbsorbingMDP.isLocallyOptimal_iff]
    intro s
    rw [AbsorbingMDP.switchable_iff]
    rintro ⟨hns, a, ha⟩
    change M.val (pol true false false) s < M.appeal (pol true false false) s a at ha
    cases s with
    | gadget _ _ _ =>
      have h1 : pol true false false _ = a := rfl
      rw [← h1, hπ.appeal_self] at ha; exact lt_irrefl _ ha
    | base b =>
      cases b with
      | sink0 =>
        exact hns (by simp [M, differenceMDP, differenceRawMDP])
      | sink1 =>
        exact hns (by simp [M, differenceMDP, differenceRawMDP])
      | randV _ =>
        have h1 : pol true false false _ = a := rfl
        rw [← h1, hπ.appeal_self] at ha; exact lt_irrefl _ ha
      | minV k =>
        have hlt : 0 < M.appeal (pol true false false) (.base (.minV k))
            (!pol true false false (.base (.minV k))) -
            M.val (pol true false false) (.base (.minV k)) := by
          by_cases hact : a = pol true false false (.base (.minV k))
          · rw [hact, hπ.appeal_self] at ha; exact absurd ha (lt_irrefl _)
          · have ha_eq : a = !pol true false false (.base (.minV k)) := by
              cases h1 : pol true false false (.base (.minV k)) <;> cases a <;>
                first | exact absurd h1.symm hact | rfl
            rw [← ha_eq]; linarith
        rw [hgap_val] at hlt
        fin_cases k
        · rw [hd0] at hlt; simp only [pol, ↓reduceIte] at hlt; linarith
        · rw [hd1] at hlt; simp only [pol, Bool.false_eq_true, ↓reduceIte] at hlt; linarith
        · rw [hd2, h2m20] at hlt; simp only [pol, Bool.false_eq_true, ↓reduceIte] at hlt
          linarith

end Papers.arxiv_2212_00083
