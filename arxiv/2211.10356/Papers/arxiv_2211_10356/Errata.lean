module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingliang Zhu and Antal Joós, "Packing 1.35·10^{11} rectangles into a unit square",
arXiv:2211.10356 (v1), https://arxiv.org/abs/2211.10356. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Errata for Meir–Moser Rectangle Packing Area Estimate

Formalizes a proof-step index discrepancy in
`packing_rectangles02.3.tex` (`arXiv:2211.10356v1`,
Subsection 2.3, line 211), together with concrete counterexamples at `i = 1` and `i = 2`
(including `n = 1000`) and the sharp repaired upper bound for all `n ≥ 1` and `i ≥ 1`.

## Main declarations

- `row_length_bound_typo_counterexample_at_one`
- `not_row_length_bound_typo_at_one_1000`
- `row_length_bound_typo_eq_at_two`
- `not_row_length_bound_typo_at_two_1000`
- `row_length_strictly_lt_claimed`
- `row_length_lt_log_two_add_inv_pow_two_mul`

## Source correspondence

Corresponds to `packing_rectangles02.3.tex` (`arXiv:2211.10356v1`),
Subsection 2.3 ("Theorem for estimating the area"), lines 204–211.

## Formalization Notes

In `arXiv:2211.10356v1` Subsection 2.3 (line 211), the proof states:
"The length of the $i$-th row is $\ln 2+\frac{1}{2^{i-1}n}<\ln 2+\frac{1}{2n}$ for $i=1,2,\ldots$."
This mixes an exponent typo (`2^{i-1} n` instead of `2^i n`) with calling an upper bound the
length of row `i`:
- For `i = 1` and every `n ≥ 1` (in particular `n = 1000`), `ln 2 + 1 / (2^(1 - 1) * n)` exceeds
  `ln 2 + 1 / (2 * n)` strictly.
- For `i = 2` and every `n ≥ 1` (in particular `n = 1000`), `ln 2 + 1 / (2^(2 - 1) * n)` equals
  `ln 2 + 1 / (2 * n)`, so strict inequality fails.
- The actual length `∑ k ∈ [2^(i - 1) * n, 2^i * n), 1 / k` of row `i` is strictly less than
  `ln 2 + 1 / (2^i * n) ≤ ln 2 + 1 / (2 * n)` for all `n ≥ 1` and `i ≥ 1` (which also makes the
  actual row-1 length at `n = 1000` strictly less than `ln 2 + 1 / (2^(1 - 1) * 1000)`).
-/

public section

namespace Papers.arxiv_2211_10356

/-- At `i = 1` and every `n ≥ 1`, the expression `log 2 + 1 / (2 ^ (1 - 1) * n)` from the
line-211 proof step exceeds `log 2 + 1 / (2 * n)` strictly. -/
theorem row_length_bound_typo_counterexample_at_one {n : ℕ} (hn : 1 ≤ n) :
    Real.log 2 + 1 / (2 * (n : ℝ)) < Real.log 2 + 1 / ((2 ^ (1 - 1) * n : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : ((2 ^ (1 - 1) * n : ℕ) : ℝ) = (n : ℝ) := by norm_num
  rw [hpow]
  have hlt : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) :=
    one_div_lt_one_div_of_lt hn_pos (by linarith)
  linarith

/-- Under the standing assumption `1000 ≤ n` at `n = 1000` and `i = 1`, the claimed strict
inequality `log 2 + 1 / (2 ^ (1 - 1) * 1000) < log 2 + 1 / (2 * 1000)` is false. -/
theorem not_row_length_bound_typo_at_one_1000 :
    ¬ (Real.log 2 + 1 / ((2 ^ (1 - 1) * 1000 : ℕ) : ℝ) <
      Real.log 2 + 1 / (2 * (1000 : ℝ))) :=
  not_lt_of_gt (row_length_bound_typo_counterexample_at_one (by decide : 1 ≤ 1000))

/-- At `i = 2` and every `n ≥ 1`, the expression `log 2 + 1 / (2 ^ (2 - 1) * n)` equals
`log 2 + 1 / (2 * n)`, so strict inequality fails by equality. -/
theorem row_length_bound_typo_eq_at_two {n : ℕ} (hn : 1 ≤ n) :
    Real.log 2 + 1 / ((2 ^ (2 - 1) * n : ℕ) : ℝ) = Real.log 2 + 1 / (2 * (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have h2n0 : 2 * (n : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hn0
  have hpow_ne : ((2 ^ (2 - 1) * n : ℕ) : ℝ) ≠ 0 := by
    simpa using h2n0
  congr 1
  rw [div_eq_div_iff hpow_ne h2n0]
  push_cast
  ring

/-- At `n = 1000` and `i = 2`, the claimed strict inequality
`log 2 + 1 / (2 ^ (2 - 1) * 1000) < log 2 + 1 / (2 * 1000)` is false. -/
theorem not_row_length_bound_typo_at_two_1000 :
    ¬ (Real.log 2 + 1 / ((2 ^ (2 - 1) * 1000 : ℕ) : ℝ) <
      Real.log 2 + 1 / (2 * (1000 : ℝ))) := by
  rw [row_length_bound_typo_eq_at_two (by decide : 1 ≤ 1000)]
  exact lt_irrefl _

private lemma inv_succ_lt_log_succ_sub_log {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hne : -(1 / ((j + 1 : ℕ) : ℝ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hexp := Real.add_one_lt_exp hne
  have hid : -(1 / ((j + 1 : ℕ) : ℝ)) + 1 = (j : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add_one]
    field_simp
    ring
  rw [hid] at hexp
  have hlog := (Real.log_lt_iff_lt_exp (div_pos hj_pos hj1_pos)).mpr hexp
  rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog
  linarith

/-- Sharp repaired proof-step bound for all `n ≥ 1` and `i ≥ 1`: the length
`∑ k ∈ [2 ^ (i - 1) * n, 2 ^ i * n), 1 / k` of the `i`-th row is strictly less than
`log 2 + 1 / (2 ^ i * n)`, which is at most `log 2 + 1 / (2 * n)`. -/
theorem row_length_lt_log_two_add_inv_pow_two_mul {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    ∑ k ∈ Finset.Ico (2 ^ (i - 1) * n) (2 ^ i * n), (1 : ℝ) / (k : ℝ) <
        Real.log 2 + 1 / ((2 ^ i * n : ℕ) : ℝ) ∧
      Real.log 2 + 1 / ((2 ^ i * n : ℕ) : ℝ) ≤ Real.log 2 + 1 / (2 * (n : ℝ)) := by
  let m : ℕ := 2 ^ (i - 1) * n
  have hm_pos : 1 ≤ m := Nat.mul_pos (pow_pos (by decide) _) hn
  have h2m : 2 ^ i * n = 2 * m := by
    have hi1 : i = (i - 1) + 1 := (Nat.sub_add_cancel hi).symm
    conv_lhs => rw [hi1, pow_succ', mul_assoc]
  have hm_lt : m < 2 * m := by omega
  have hm1_le : m + 1 ≤ 2 * m := by omega
  have hsplit1 :
      ∑ k ∈ Finset.Ico m (2 * m), (1 : ℝ) / (k : ℝ) =
        1 / (m : ℝ) + ∑ k ∈ Finset.Ico (m + 1) (2 * m), (1 : ℝ) / (k : ℝ) :=
    Finset.sum_eq_sum_Ico_succ_bot hm_lt _
  have hsplit2 :
      ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), (1 : ℝ) / (k : ℝ) =
        (∑ k ∈ Finset.Ico (m + 1) (2 * m), (1 : ℝ) / (k : ℝ)) + 1 / ((2 * m : ℕ) : ℝ) :=
    Finset.sum_Ico_succ_top hm1_le _
  have hshift :
      ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), (1 : ℝ) / (k : ℝ) =
        ∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    simpa using (Finset.sum_Ico_add' (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) m (2 * m) 1).symm
  have hne_Ico : (Finset.Ico m (2 * m)).Nonempty := Finset.nonempty_Ico.mpr hm_lt
  have hlt_tel :
      ∑ j ∈ Finset.Ico m (2 * m), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) <
        ∑ j ∈ Finset.Ico m (2 * m), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty hne_Ico fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact inv_succ_lt_log_succ_sub_log (hm_pos.trans hj.1)
  have htel :
      ∑ j ∈ Finset.Ico m (2 * m), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
        Real.log 2 := by
    rw [Finset.sum_Ico_sub (fun j ↦ Real.log (j : ℝ)) hm_lt.le]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
    rw [h2m_cast, Real.log_mul two_ne_zero hm_ne]
    ring
  have hsum_tail_lt : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), (1 : ℝ) / (k : ℝ) < Real.log 2 := by
    rw [hshift, ← htel]
    exact hlt_tel
  have h_row_eq :
      ∑ k ∈ Finset.Ico m (2 * m), (1 : ℝ) / (k : ℝ) =
        1 / (m : ℝ) + (∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), (1 : ℝ) / (k : ℝ)) -
          1 / ((2 * m : ℕ) : ℝ) := by
    linarith [hsplit1, hsplit2]
  have h_inv_diff :
      1 / (m : ℝ) - 1 / ((2 * m : ℕ) : ℝ) = 1 / ((2 * m : ℕ) : ℝ) := by
    have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h2m_cast]
    field_simp
    ring
  constructor
  · change ∑ k ∈ Finset.Ico m (2 ^ i * n), (1 : ℝ) / (k : ℝ) < _
    rw [h2m]
    linarith [h_row_eq, hsum_tail_lt, h_inv_diff]
  · have hpow_le : 2 ≤ 2 ^ i := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi
    have hmul_le : 2 * (n : ℝ) ≤ ((2 ^ i * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right n hpow_le
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      linarith
    have hdiv_le : 1 / ((2 ^ i * n : ℕ) : ℝ) ≤ 1 / (2 * (n : ℝ)) :=
      one_div_le_one_div_of_le h2n_pos hmul_le
    linarith

/-- Concrete row-1 length comparison: for every `n ≥ 1`, the actual row-1 length
`∑ k ∈ Finset.Ico (2 ^ (1 - 1) * n) (2 ^ 1 * n), 1 / k` is strictly less than the expression
`log 2 + 1 / (2 ^ (1 - 1) * n)` claimed on line 211. -/
theorem row_length_strictly_lt_claimed {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico (2 ^ (1 - 1) * n : ℕ) (2 ^ 1 * n), (1 : ℝ) / (k : ℝ) <
      Real.log 2 + 1 / ((2 ^ (1 - 1) * n : ℕ) : ℝ) := by
  have h1 := (row_length_lt_log_two_add_inv_pow_two_mul hn le_rfl).1
  have h2 := row_length_bound_typo_counterexample_at_one hn
  have h2_eq : ((2 ^ 1 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by
    push_cast
    ring
  rw [h2_eq] at h1
  exact h1.trans h2

end Papers.arxiv_2211_10356
