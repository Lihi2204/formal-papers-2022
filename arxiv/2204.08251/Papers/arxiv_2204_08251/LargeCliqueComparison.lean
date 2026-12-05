module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro, "Extremal
   entropy for graphs with given size", arXiv:2204.08251, https://arxiv.org/abs/2204.08251.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08251.ColexAndCalculus

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Monotonicity of `h(\C(m, k))` in Clique Number `k`

This module proves that the degree-entropy sum of the adapted colex graph is strictly increasing
in the clique parameter `k`: for every `k ≥ 3` and `m ≥ \binom{k}{2}`,
`h(\C(m, k - 1)) < h(\C(m, k))`, with equality at the boundary `m = \binom{k}{2} - 1`.

## Main declarations

* `Papers.arxiv_2204_08251.degreeEntropySum_adaptedColex_succ_sub`,
  `Papers.arxiv_2204_08251.adaptedColex_pred_params`: one-step difference formula and parameter
  transition between `(k, a, b)` and `(k - 1, a', b')`.
* `Papers.arxiv_2204_08251.adaptedColex_step_diff_le_of_rem_le`,
  `Papers.arxiv_2204_08251.adaptedColex_step_diff_gt_of_rem_gt`: forward and backward remainder
  reduction steps to `b' = 0`.
* `Papers.arxiv_2204_08251.adaptedColex_step_multiple_mono`: monotonicity of
  `h(\C(m, k)) - h(\C(m, k - 1))` under shifts by `(k - 1)(k - 2)` when `b' = 0`.
* `Papers.arxiv_2204_08251.adaptedColex_base_range`: base-range inequality for
  `2 ≤ a' ≤ k` and `b' = 0`, together with the `k = 4`, `m = 9` witnesses
  `Papers.arxiv_2204_08251.not_claim2_upper_bound_k_sub_one_witness` and
  `Papers.arxiv_2204_08251.not_sufficient_upper_bound_pred_witness`.
* `Papers.arxiv_2204_08251.degreeEntropySum_adaptedColex_lt`,
  `Papers.arxiv_2204_08251.degreeEntropySum_adaptedColex_pred_le`,
  `Papers.arxiv_2204_08251.adaptedColex_iso_at_pred_choose`: strict and non-strict clique-order
  monotonicity and boundary isomorphism at `m = \binom{k}{2} - 1`.

## Source correspondence

* Section 3 (, `arXiv:2204.08251`): Lemma 11.
* Section 4 (, `arXiv:2204.08251`): Claim 13 (`b' = 0` reduction),
  Claim 14 (`(k - 1)(k - 2)` step reduction), and Claim 15 (`2 ≤ a' ≤ k`, `b' = 0` base range).

## Formalization Notes

* In Claim 14 (`EntropyPaper1_update.tex`, line 338, `arXiv:2204.08251`), the displayed upper
  bound is written `2 ≤ a' ≤ k - 1` rather than `2 ≤ a' ≤ k` (which appears in both Section 4.2
  item 2, line 290, and Claim 15, line 378). Because the step size in `a'` is `k - 1`, at `a' = k`
  subtracting `(k - 1)(k - 2)` drops below `\binom{k}{2} - 1` (`a' = 1`); this is witnessed at
  `k = 4`, `m = 9` (`a' = 4`, `b' = 0`) by `not_claim2_upper_bound_k_sub_one_witness` and
  `not_sufficient_upper_bound_pred_witness`, and resolved by using the `2 ≤ a' ≤ k` range of
  Claim 15 (`adaptedColex_base_range`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2204_08251

section LargeCliqueComparison

private lemma nat_cast_add_nat {p q r : ℕ} (h : p + q = r) :
    ((p : ℕ) : ℝ) + (q : ℝ) = ((r : ℕ) : ℝ) := by
  rw [← Nat.cast_add, h]

private lemma choose_two_pred_sub {k : ℕ} (hk : 2 ≤ k) :
    k.choose 2 = (k - 1).choose 2 + (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  simp only [show n + 2 - 1 = n + 1 by omega]
  ring

private lemma degreeEntropySum_adaptedColex_of_eq {m k a b : ℕ} (hk : 2 ≤ k)
    (ha : adaptedColexQuot m k = a) (hb : adaptedColexRem m k = b) :
    degreeEntropySum (adaptedColex m k) =
      (b : ℝ) * entropyTerm ((k - 1 + a : ℕ) : ℝ) +
        ((k - 1 - b : ℕ) : ℝ) * entropyTerm ((k - 2 + a : ℕ) : ℝ) +
        (a : ℝ) * entropyTerm ((k - 1 : ℕ) : ℝ) + entropyTerm (b : ℝ) := by
  rw [degreeEntropySum_adaptedColex m k hk, ha, hb]

private lemma adaptedColex_rem_add_one {m k : ℕ} (hk : 2 ≤ k)
    (hm : (k - 1).choose 2 ≤ m) :
    adaptedColexRem (m + 1) k =
      if adaptedColexRem m k < k - 2 then adaptedColexRem m k + 1 else 0 := by
  have hm_eq := choose_two_add_adaptedColex_eq hk hm
  have hb := adaptedColexRem_le (m := m) hk
  split_ifs with hlt
  · exact (adaptedColex_unique_decomp hk (by omega)
      (show m + 1 = (k - 1).choose 2 + adaptedColexQuot m k * (k - 1) +
        (adaptedColexRem m k + 1) by omega)).2
  · exact (adaptedColex_unique_decomp hk (by omega)
      (show m + 1 = (k - 1).choose 2 + (adaptedColexQuot m k + 1) * (k - 1) + 0 by
        rw [add_mul, one_mul]; omega)).2

private lemma adaptedColex_rem_sub_one {m k : ℕ} (hk : 2 ≤ k)
    (hm : (k - 1).choose 2 ≤ m) (hb_pos : 0 < adaptedColexRem m k) :
    adaptedColexRem (m - 1) k = adaptedColexRem m k - 1 := by
  have hm_eq := choose_two_add_adaptedColex_eq hk hm
  have hb := adaptedColexRem_le (m := m) hk
  exact (adaptedColex_unique_decomp hk (by omega)
    (show m - 1 = (k - 1).choose 2 + adaptedColexQuot m k * (k - 1) +
      (adaptedColexRem m k - 1) by omega)).2

/-- One-step difference `h(\C(m + 1, k)) - h(\C(m, k))` for `k ≥ 2` and `m ≥ \binom{k-1}{2}`. -/
theorem degreeEntropySum_adaptedColex_succ_sub {m k : ℕ} (hk : 2 ≤ k)
    (hm : (k - 1).choose 2 ≤ m) :
    degreeEntropySum (adaptedColex (m + 1) k) - degreeEntropySum (adaptedColex m k) =
      (entropyTerm ((k - 1 + adaptedColexQuot m k : ℕ) : ℝ) -
        entropyTerm ((k - 2 + adaptedColexQuot m k : ℕ) : ℝ)) +
      (entropyTerm ((adaptedColexRem m k + 1 : ℕ) : ℝ) -
        entropyTerm ((adaptedColexRem m k : ℕ) : ℝ)) := by
  set a := adaptedColexQuot m k
  set b := adaptedColexRem m k
  have hm_eq := choose_two_add_adaptedColex_eq hk hm
  have hb := adaptedColexRem_le (m := m) hk
  rw [degreeEntropySum_adaptedColex_of_eq hk (rfl : adaptedColexQuot m k = a) rfl]
  by_cases hb_lt : b < k - 2
  · obtain ⟨hq', hr'⟩ := adaptedColex_unique_decomp hk (by omega : b + 1 ≤ k - 2)
      (show m + 1 = (k - 1).choose 2 + a * (k - 1) + (b + 1) by
        change (k - 1).choose 2 + a * (k - 1) + b = m at hm_eq; omega)
    rw [degreeEntropySum_adaptedColex_of_eq hk hq' hr',
      show k - 1 - b = k - 1 - (b + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
    push_cast; ring
  · have hb_eq : b = k - 2 := by omega
    obtain ⟨hq', hr'⟩ := adaptedColex_unique_decomp hk (by omega : 0 ≤ k - 2)
      (show m + 1 = (k - 1).choose 2 + (a + 1) * (k - 1) + 0 by
        change (k - 1).choose 2 + a * (k - 1) + b = m at hm_eq
        rw [add_mul, one_mul]; omega)
    rw [degreeEntropySum_adaptedColex_of_eq hk hq' hr',
      show adaptedColexRem m k = b from rfl, hb_eq,
      show k - 2 + (a + 1) = k - 1 + a by omega, show k - 2 + 1 = k - 1 by omega,
      show k - 1 - (k - 2) = 1 by omega, show k - 1 - 0 = k - 1 by omega]
    simp only [CharP.cast_eq_zero, zero_mul, entropyTerm_zero, add_zero, Nat.cast_one, one_mul]
    rw [← nat_cast_add_nat (by omega : k - 2 + 1 = k - 1)]
    push_cast; ring

/-- Parameter transition identities relating
`(adaptedColexQuot m (k - 1), adaptedColexRem m (k - 1))` and
`(adaptedColexQuot m k, adaptedColexRem m k)` for `k ≥ 3` and `m ≥ \binom{k - 1}{2}`. -/
theorem adaptedColex_pred_params {m k : ℕ} (hk : 3 ≤ k)
    (hm : (k - 1).choose 2 ≤ m) :
    adaptedColexQuot m (k - 1) =
      adaptedColexQuot m k + 1 + (adaptedColexQuot m k + adaptedColexRem m k) / (k - 2) ∧
    adaptedColexRem m (k - 1) = (adaptedColexQuot m k + adaptedColexRem m k) % (k - 2) := by
  set a := adaptedColexQuot m k
  set b := adaptedColexRem m k
  have hm_eq := choose_two_add_adaptedColex_eq (by omega : 2 ≤ k) hm
  have hch := choose_two_pred_sub (by omega : 2 ≤ k - 1)
  have hdiv := Nat.div_add_mod (a + b) (k - 2)
  have hm' : m = ((k - 1) - 1).choose 2 + (a + 1 + (a + b) / (k - 2)) * ((k - 1) - 1) +
      (a + b) % (k - 2) := by
    have hk2 : (k - 1) - 1 = k - 2 := by omega
    rw [hk2] at hch ⊢
    have h1 : (a + 1 + (a + b) / (k - 2)) * (k - 2) =
        a * (k - 2) + (k - 2) + (k - 2) * ((a + b) / (k - 2)) := by ring
    have h2 : a * (k - 1) = a * (k - 2) + a := by
      zify [show 1 ≤ k by omega, show 2 ≤ k by omega]; ring
    change (k - 1).choose 2 + a * (k - 1) + b = m at hm_eq
    linarith
  exact adaptedColex_unique_decomp (by omega : 2 ≤ k - 1)
    (by have := Nat.mod_lt (a + b) (by omega : 0 < k - 2); omega) hm'

/-- Forward remainder step: for `k ≥ 3` and `m ≥ \binom{k-1}{2}` with
`adaptedColexRem m k ≤ adaptedColexRem m (k - 1)`, the one-step entropy increment from `m` to
`m + 1` at clique parameter `k` is at most that at `k - 1`. -/
theorem adaptedColex_step_diff_le_of_rem_le {m k : ℕ} (hk : 3 ≤ k)
    (hm : (k - 1).choose 2 ≤ m) (hbb' : adaptedColexRem m k ≤ adaptedColexRem m (k - 1)) :
    degreeEntropySum (adaptedColex (m + 1) k) - degreeEntropySum (adaptedColex m k) ≤
      degreeEntropySum (adaptedColex (m + 1) (k - 1)) -
        degreeEntropySum (adaptedColex m (k - 1)) := by
  have hm' : ((k - 1) - 1).choose 2 ≤ m :=
    (Nat.choose_le_choose 2 (by omega : (k - 1) - 1 ≤ k - 1)).trans hm
  obtain ⟨ha', _⟩ := adaptedColex_pred_params hk hm
  rw [degreeEntropySum_adaptedColex_succ_sub (by omega : 2 ≤ k) hm,
    degreeEntropySum_adaptedColex_succ_sub (by omega : 2 ≤ k - 1) hm',
    ← nat_cast_add_nat
      (by omega : (k - 2 + adaptedColexQuot m k) + 1 = k - 1 + adaptedColexQuot m k),
    ← nat_cast_add_nat (by omega : ((k - 1) - 2 + adaptedColexQuot m (k - 1)) + 1 =
      (k - 1) - 1 + adaptedColexQuot m (k - 1)),
    ← nat_cast_add_nat (rfl : adaptedColexRem m k + 1 = adaptedColexRem m k + 1),
    ← nat_cast_add_nat (rfl : adaptedColexRem m (k - 1) + 1 = adaptedColexRem m (k - 1) + 1),
    Nat.cast_one]
  have hle_quot : k - 2 + adaptedColexQuot m k ≤ (k - 1) - 2 + adaptedColexQuot m (k - 1) := by
    rw [ha']
    rcases eq_or_lt_of_le hk with rfl | hk4
    · simp; omega
    · have : 0 ≤ (adaptedColexQuot m k + adaptedColexRem m k) / (k - 2) := Nat.zero_le _
      omega
  have h1 := (strictMonoOn_entropyTerm_add zero_lt_one).monotoneOn
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.mpr hle_quot)
  have h2 := (strictMonoOn_entropyTerm_add zero_lt_one).monotoneOn
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.mpr hbb')
  linarith

/-- Backward remainder step: for `k ≥ 3` and `m ≥ \binom{k}{2}` with
`0 < adaptedColexRem m (k - 1) < adaptedColexRem m k`, the one-step entropy increment from `m - 1`
to `m` at clique parameter `k` strictly exceeds that at `k - 1`. -/
theorem adaptedColex_step_diff_gt_of_rem_gt {m k : ℕ} (hk : 3 ≤ k)
    (hm : k.choose 2 ≤ m) (hb'_pos : 0 < adaptedColexRem m (k - 1))
    (hbb' : adaptedColexRem m (k - 1) < adaptedColexRem m k) :
    degreeEntropySum (adaptedColex m (k - 1)) -
        degreeEntropySum (adaptedColex (m - 1) (k - 1)) <
      degreeEntropySum (adaptedColex m k) - degreeEntropySum (adaptedColex (m - 1) k) := by
  have hch_le : (k - 1).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
  have hch_le' : ((k - 1) - 1).choose 2 ≤ (k - 1).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  set a := adaptedColexQuot m k
  set b := adaptedColexRem m k
  set a' := adaptedColexQuot m (k - 1)
  set b' := adaptedColexRem m (k - 1)
  have hb := adaptedColexRem_le (m := m) (by omega : 2 ≤ k)
  have hb' := adaptedColexRem_le (m := m) (by omega : 2 ≤ k - 1)
  have hk4 : 4 ≤ k := by omega
  have hm_k : (k - 1).choose 2 ≤ m := hch_le.trans hm
  have hm_k1 : ((k - 1) - 1).choose 2 ≤ m := hch_le'.trans hm_k
  have hm_eq := choose_two_add_adaptedColex_eq (by omega : 2 ≤ k) hm_k
  change (k - 1).choose 2 + a * (k - 1) + b = m at hm_eq
  have hm'_eq := choose_two_add_adaptedColex_eq (by omega : 2 ≤ k - 1) hm_k1
  change ((k - 1) - 1).choose 2 + a' * ((k - 1) - 1) + b' = m at hm'_eq
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨hq_prev, hr_prev⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k)
    (by omega : b - 1 ≤ k - 2)
    (show m - 1 = (k - 1).choose 2 + a * (k - 1) + (b - 1) by omega)
  obtain ⟨hq'_prev, hr'_prev⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k - 1)
    (by omega : b' - 1 ≤ (k - 1) - 2)
    (show m - 1 = ((k - 1) - 1).choose 2 + a' * ((k - 1) - 1) + (b' - 1) by omega)
  obtain ⟨ha', _⟩ := adaptedColex_pred_params hk hm_k
  change a' = a + 1 + (a + b) / (k - 2) at ha'
  have hlog_b := entropyTerm_unit_diff_sub_gt_log (Nat.cast_nonneg (b' - 1))
    (Nat.cast_lt.mpr (by omega : b' - 1 < b - 1))
  have hdiv_b : ((k - 2 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ) ≤ (b : ℝ) / (b' : ℝ) :=
    nat_div_ge_of_lt_le hk4 hb'_pos hbb' hb
  have hb_ineq : Real.log (((k - 2 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ)) <
      (entropyTerm (b : ℝ) - entropyTerm ((b - 1 : ℕ) : ℝ)) -
        (entropyTerm (b' : ℝ) - entropyTerm ((b' - 1 : ℕ) : ℝ)) := by
    have hb1 : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast (by omega : (b - 1) + 1 = b)
    have hb'1 : ((b' - 1 : ℕ) : ℝ) + 1 = (b' : ℝ) := by
      exact_mod_cast (by omega : (b' - 1) + 1 = b')
    rw [hb1, hb'1] at hlog_b
    exact (Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      hdiv_b).trans_lt hlog_b
  set u := k - 2 + a
  set v := (k - 1) - 2 + a'
  have ha'_ge1 : a + 1 ≤ a' := by rw [ha']; exact Nat.le_add_right _ _
  have huv_le : u ≤ v := by omega
  have ha_ineq : (entropyTerm ((v : ℝ) + 1) - entropyTerm (v : ℝ)) -
      (entropyTerm ((u : ℝ) + 1) - entropyTerm (u : ℝ)) <
      Real.log (((k - 2 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ)) := by
    have hlog_k_pos : 0 < Real.log (((k - 2 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ)) := by
      refine Real.log_pos ?_
      rw [one_lt_div (Nat.cast_pos.mpr (by omega))]
      exact Nat.cast_lt.mpr (by omega)
    rcases eq_or_lt_of_le huv_le with huv_eq | huv_lt
    · simp only [huv_eq, sub_self]; exact hlog_k_pos
    · have hlt_u := entropyTerm_unit_diff_sub_lt_log (Nat.cast_pos.mpr (by omega : 0 < u))
        (Nat.cast_lt.mpr huv_lt)
      have hdiv_a : (v : ℝ) / (u : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / ((k - 2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
        have hmul_nat : v * (k - 2) ≤ (k - 1) * u := by
          have hv_eq : v = (k - 2 + a) + (a + b) / (k - 2) := by omega
          have hmul1 : v * (k - 2) = (k - 2) * (k - 2 + a) +
              (k - 2) * ((a + b) / (k - 2)) := by rw [hv_eq]; ring
          have hdiv_le := Nat.mul_div_le (a + b) (k - 2)
          have hmul2 : (k - 1) * u = (k - 2) * (k - 2 + a) + (k - 2 + a) := by
            rw [show k - 1 = (k - 2) + 1 by omega]; ring
          omega
        rw [← Nat.cast_mul, ← Nat.cast_mul]; exact Nat.cast_le.mpr hmul_nat
      have hlog_vu := Real.log_le_log
        (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) hdiv_a
      have hlog_kk := Real.log_lt_log
        (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        (nat_succ_div_lt_self_div hk4)
      linarith
  have hstep_k := degreeEntropySum_adaptedColex_succ_sub (by omega : 2 ≤ k)
    (by omega : (k - 1).choose 2 ≤ m - 1)
  have hstep_k1 := degreeEntropySum_adaptedColex_succ_sub (by omega : 2 ≤ k - 1)
    (by omega : ((k - 1) - 1).choose 2 ≤ m - 1)
  rw [Nat.sub_add_cancel hm_pos] at hstep_k hstep_k1
  have hstep_k_eq :
      degreeEntropySum (adaptedColex m k) - degreeEntropySum (adaptedColex (m - 1) k) =
      (entropyTerm ((u : ℝ) + 1) - entropyTerm (u : ℝ)) +
        (entropyTerm (b : ℝ) - entropyTerm ((b - 1 : ℕ) : ℝ)) := by
    rw [hstep_k, hq_prev, hr_prev, show k - 1 + a = u + 1 by omega,
      show (b - 1) + 1 = b by omega]
    simp only [u, Nat.cast_add, Nat.cast_one]
  have hstep_k1_eq :
      degreeEntropySum (adaptedColex m (k - 1)) -
        degreeEntropySum (adaptedColex (m - 1) (k - 1)) =
      (entropyTerm ((v : ℝ) + 1) - entropyTerm (v : ℝ)) +
        (entropyTerm (b' : ℝ) - entropyTerm ((b' - 1 : ℕ) : ℝ)) := by
    rw [hstep_k1, hq'_prev, hr'_prev, show (k - 1) - 1 + a' = v + 1 by omega,
      show (b' - 1) + 1 = b' by omega]
    simp only [v, Nat.cast_add, Nat.cast_one]
  linarith

private lemma exists_adaptedColex_rem_zero_counterexample {k m : ℕ} (hk : 3 ≤ k)
    (hm : k.choose 2 ≤ m)
    (hbad : degreeEntropySum (adaptedColex m k) ≤ degreeEntropySum (adaptedColex m (k - 1))) :
    ∃ m₀, k.choose 2 ≤ m₀ ∧ adaptedColexRem m₀ (k - 1) = 0 ∧
      degreeEntropySum (adaptedColex m₀ k) ≤ degreeEntropySum (adaptedColex m₀ (k - 1)) := by
  have hch_le : (k - 1).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
  have hch_le' : ((k - 1) - 1).choose 2 ≤ (k - 1).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  by_cases hle : adaptedColexRem m k ≤ adaptedColexRem m (k - 1)
  · have hfwd : ∀ d m₁, k.choose 2 ≤ m₁ → adaptedColexRem m₁ k ≤ adaptedColexRem m₁ (k - 1) →
        (k - 3) - adaptedColexRem m₁ (k - 1) = d →
        degreeEntropySum (adaptedColex m₁ k) ≤ degreeEntropySum (adaptedColex m₁ (k - 1)) →
        ∃ m₀, k.choose 2 ≤ m₀ ∧ adaptedColexRem m₀ (k - 1) = 0 ∧
          degreeEntropySum (adaptedColex m₀ k) ≤ degreeEntropySum (adaptedColex m₀ (k - 1)) := by
      intro d; induction d with
      | zero =>
        intro m₁ hm₁ hrem hd hle₁
        have hb'1 := adaptedColexRem_le (m := m₁) (by omega : 2 ≤ k - 1)
        rcases eq_or_lt_of_le hk with rfl | hk4
        · exact ⟨m₁, hm₁, by omega, hle₁⟩
        · have hstep := adaptedColex_step_diff_le_of_rem_le hk (hch_le.trans hm₁) hrem
          have hr' := adaptedColex_rem_add_one (by omega : 2 ≤ k - 1)
            (hch_le'.trans (hch_le.trans hm₁))
          have hnot : ¬ adaptedColexRem m₁ (k - 1) < (k - 1) - 2 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hr'
          exact ⟨m₁ + 1, by omega, hr', by linarith⟩
      | succ d ih =>
        intro m₁ hm₁ hrem hd hle₁
        have hb'1 := adaptedColexRem_le (m := m₁) (by omega : 2 ≤ k - 1)
        have hstep := adaptedColex_step_diff_le_of_rem_le hk (hch_le.trans hm₁) hrem
        have hr' := adaptedColex_rem_add_one (by omega : 2 ≤ k - 1)
          (hch_le'.trans (hch_le.trans hm₁))
        have hlt1 : adaptedColexRem m₁ (k - 1) < (k - 1) - 2 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt1)] at hr'
        have hrk := adaptedColex_rem_add_one (by omega : 2 ≤ k) (hch_le.trans hm₁)
        by_cases hlt2 : adaptedColexRem m₁ k < k - 2
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt2)] at hrk
          exact ih (m₁ + 1) (by omega) (by omega) (by omega) (by linarith)
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlt2 h)] at hrk
          exact ih (m₁ + 1) (by omega) (by omega) (by omega) (by linarith)
    exact hfwd ((k - 3) - adaptedColexRem m (k - 1)) m hm hle rfl hbad
  · have hbwd : ∀ b' m₁, k.choose 2 ≤ m₁ → adaptedColexRem m₁ (k - 1) = b' →
        b' < adaptedColexRem m₁ k →
        degreeEntropySum (adaptedColex m₁ k) ≤ degreeEntropySum (adaptedColex m₁ (k - 1)) →
        ∃ m₀, k.choose 2 ≤ m₀ ∧ adaptedColexRem m₀ (k - 1) = 0 ∧
          degreeEntropySum (adaptedColex m₀ k) ≤ degreeEntropySum (adaptedColex m₀ (k - 1)) := by
      intro b'; induction b' with
      | zero => intro m₁ hm₁ hb'0 _ hle₁; exact ⟨m₁, hm₁, hb'0, hle₁⟩
      | succ b' ih =>
        intro m₁ hm₁ hb's hlt₁ hle₁
        have hm₁_gt : k.choose 2 < m₁ := by
          rcases eq_or_lt_of_le hm₁ with rfl | hgt
          · have hch := choose_two_pred_sub (by omega : 2 ≤ k)
            obtain ⟨_, hr0⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k) (by omega)
              (show k.choose 2 = (k - 1).choose 2 + 1 * (k - 1) + 0 by omega)
            omega
          · exact hgt
        have hr' := adaptedColex_rem_sub_one (by omega : 2 ≤ k - 1)
          (hch_le'.trans (hch_le.trans hm₁)) (by omega)
        have hrk := adaptedColex_rem_sub_one (by omega : 2 ≤ k)
          (hch_le.trans hm₁) (by omega)
        have hstep := adaptedColex_step_diff_gt_of_rem_gt hk hm₁
          (by omega : 0 < adaptedColexRem m₁ (k - 1))
          (by omega : adaptedColexRem m₁ (k - 1) < adaptedColexRem m₁ k)
        exact ih (m₁ - 1) (by omega) (by omega) (by omega) (by linarith)
    exact hbwd (adaptedColexRem m (k - 1)) m hm rfl (by omega) hbad

/-- Step-multiple monotonicity: for `k ≥ 3` and `m ≥ \binom{k}{2} - 1` with
`adaptedColexRem m (k - 1) = 0`, adding `(k - 1)(k - 2)` to `m` preserves zero remainder at
`k - 1`, does not decrease `h(\C(m, k)) - h(\C(m, k - 1))`, and strictly increases it when
`0 < adaptedColexRem m k`. -/
theorem adaptedColex_step_multiple_mono {m k : ℕ} (hk : 3 ≤ k)
    (hm : k.choose 2 - 1 ≤ m) (hb' : adaptedColexRem m (k - 1) = 0) :
    adaptedColexRem (m + (k - 1) * (k - 2)) (k - 1) = 0 ∧
      degreeEntropySum (adaptedColex m k) - degreeEntropySum (adaptedColex m (k - 1)) ≤
        degreeEntropySum (adaptedColex (m + (k - 1) * (k - 2)) k) -
          degreeEntropySum (adaptedColex (m + (k - 1) * (k - 2)) (k - 1)) ∧
      (0 < adaptedColexRem m k →
        degreeEntropySum (adaptedColex m k) - degreeEntropySum (adaptedColex m (k - 1)) <
          degreeEntropySum (adaptedColex (m + (k - 1) * (k - 2)) k) -
            degreeEntropySum (adaptedColex (m + (k - 1) * (k - 2)) (k - 1))) := by
  have hch1 := choose_two_pred_sub (by omega : 2 ≤ k)
  have hch2 := choose_two_pred_sub (by omega : 2 ≤ k - 1)
  have hk2 : (k - 1) - 1 = k - 2 := by omega
  have hm_k : (k - 1).choose 2 ≤ m := by omega
  have hm_k1 : ((k - 1) - 1).choose 2 ≤ m := by omega
  set a := adaptedColexQuot m k
  set b := adaptedColexRem m k
  set a' := adaptedColexQuot m (k - 1)
  have hb := adaptedColexRem_le (m := m) (by omega : 2 ≤ k)
  have hm_eq := choose_two_add_adaptedColex_eq (by omega : 2 ≤ k) hm_k
  change (k - 1).choose 2 + a * (k - 1) + b = m at hm_eq
  have hm'_eq := choose_two_add_adaptedColex_eq (by omega : 2 ≤ k - 1) hm_k1
  change ((k - 1) - 1).choose 2 + a' * ((k - 1) - 1) + adaptedColexRem m (k - 1) = m at hm'_eq
  rw [hb', add_zero] at hm'_eq
  have ha'_ge : 2 ≤ a' := by
    rw [hk2] at hm'_eq hch2
    exact Nat.le_of_mul_le_mul_right (by omega : 2 * (k - 2) ≤ a' * (k - 2)) (by omega)
  set m' := m + (k - 1) * (k - 2)
  obtain ⟨hqk, hrk⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k) hb
    (show m' = (k - 1).choose 2 + (a + (k - 2)) * (k - 1) + b by
      have : (a + (k - 2)) * (k - 1) = a * (k - 1) + (k - 1) * (k - 2) := by ring
      omega)
  obtain ⟨hqk1, hrk1⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k - 1) (by omega)
    (show m' = ((k - 1) - 1).choose 2 + (a' + (k - 1)) * ((k - 1) - 1) + 0 by
      have : (a' + (k - 1)) * ((k - 1) - 1) = a' * ((k - 1) - 1) + (k - 1) * (k - 2) := by
        rw [hk2]; ring
      omega)
  have hp_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : (0 : ℝ) < ((k - 2 + a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_pos : (0 : ℝ) < (((k - 1) - 2 + a' : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvu : (((k - 1) - 2 + a' : ℕ) : ℝ) ≤
      (((k - 1 : ℕ) : ℝ) / ((k - 2 : ℕ) : ℝ)) * ((k - 2 + a : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos]
    have hmul : ((k - 1) - 2 + a') * (k - 2) ≤ (k - 1) * (k - 2 + a) := by
      have h1 : ((k - 1) - 2 + a') * (k - 2) = (k - 2) * (k - 3) + a' * (k - 2) := by
        rw [show (k - 1) - 2 = k - 3 by omega]; ring
      have h2 : (k - 1) * (k - 2 + a) = (k - 2) * (k - 3) + (k - 2) + a * (k - 1) + (k - 2) := by
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega]; ring
      rw [hk2] at hm'_eq hch2
      omega
    rw [← Nat.cast_mul, ← Nat.cast_mul]; exact Nat.cast_le.mpr hmul
  have hscale := entropyTerm_scaled_step_le hp_pos hq_pos hu_pos hv_pos hvu
  have hmono_a := (strictMonoOn_entropyTerm_add hp_pos).monotoneOn
    (Nat.cast_nonneg (k - 2 + a)) (Nat.cast_nonneg (k - 1 + a))
    (Nat.cast_le.mpr (by omega : k - 2 + a ≤ k - 1 + a))
  have hlt_a := strictMonoOn_entropyTerm_add hp_pos
    (Nat.cast_nonneg (k - 2 + a)) (Nat.cast_nonneg (k - 1 + a))
    (Nat.cast_lt.mpr (by omega : k - 2 + a < k - 1 + a))
  dsimp only at hmono_a hlt_a
  have hdiff_k : degreeEntropySum (adaptedColex m' k) - degreeEntropySum (adaptedColex m k) =
      (b : ℝ) * (entropyTerm (((k - 1 + a : ℕ) : ℝ) + ((k - 2 : ℕ) : ℝ)) -
        entropyTerm ((k - 1 + a : ℕ) : ℝ)) +
      ((k - 1 - b : ℕ) : ℝ) * (entropyTerm (((k - 2 + a : ℕ) : ℝ) + ((k - 2 : ℕ) : ℝ)) -
        entropyTerm ((k - 2 + a : ℕ) : ℝ)) +
      ((k - 2 : ℕ) : ℝ) * entropyTerm ((k - 1 : ℕ) : ℝ) := by
    rw [degreeEntropySum_adaptedColex_of_eq (by omega : 2 ≤ k) hqk hrk,
      degreeEntropySum_adaptedColex_of_eq (by omega : 2 ≤ k)
        (rfl : adaptedColexQuot m k = a) (rfl : adaptedColexRem m k = b),
      ← nat_cast_add_nat (show k - 1 + a + (k - 2) = k - 1 + (a + (k - 2)) by omega),
      ← nat_cast_add_nat (show k - 2 + a + (k - 2) = k - 2 + (a + (k - 2)) by omega)]
    push_cast; ring
  have hdiff_k1 : degreeEntropySum (adaptedColex m' (k - 1)) -
      degreeEntropySum (adaptedColex m (k - 1)) =
      ((k - 2 : ℕ) : ℝ) * (entropyTerm ((((k - 1) - 2 + a' : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ)) -
        entropyTerm (((k - 1) - 2 + a' : ℕ) : ℝ)) +
      ((k - 1 : ℕ) : ℝ) * entropyTerm ((k - 2 : ℕ) : ℝ) := by
    rw [degreeEntropySum_adaptedColex_of_eq (by omega : 2 ≤ k - 1) hqk1 hrk1,
      degreeEntropySum_adaptedColex_of_eq (by omega : 2 ≤ k - 1)
        (rfl : adaptedColexQuot m (k - 1) = a') hb',
      show (k - 1) - 1 - 0 = k - 2 by omega, hk2,
      ← nat_cast_add_nat (show (k - 1) - 2 + a' + (k - 1) =
        (k - 1) - 2 + (a' + (k - 1)) by omega)]
    simp only [CharP.cast_eq_zero, zero_mul, entropyTerm_zero, add_zero]
    push_cast; ring
  have hsum_b : (b : ℝ) + ((k - 1 - b : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) :=
    nat_cast_add_nat (by omega)
  have hstep_eq : degreeEntropySum (adaptedColex m' k) - degreeEntropySum (adaptedColex m k) =
      ((k - 1 : ℕ) : ℝ) *
        (entropyTerm (((k - 2 + a : ℕ) : ℝ) + ((k - 2 : ℕ) : ℝ)) -
          entropyTerm ((k - 2 + a : ℕ) : ℝ)) +
      ((k - 2 : ℕ) : ℝ) * entropyTerm ((k - 1 : ℕ) : ℝ) +
      (b : ℝ) * ((entropyTerm (((k - 1 + a : ℕ) : ℝ) + ((k - 2 : ℕ) : ℝ)) -
          entropyTerm ((k - 1 + a : ℕ) : ℝ)) -
        (entropyTerm (((k - 2 + a : ℕ) : ℝ) + ((k - 2 : ℕ) : ℝ)) -
          entropyTerm ((k - 2 + a : ℕ) : ℝ))) := by
    rw [hdiff_k, ← hsum_b]; ring
  refine ⟨hrk1, ?_, ?_⟩
  · have hnonneg := mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hmono_a)
    linarith
  · intro hb_pos
    have hpos := mul_pos (Nat.cast_pos.mpr hb_pos) (sub_pos.mpr hlt_a)
    linarith

/-- Base-range clique-order comparison: for `k ≥ 3`,
`\binom{k}{2} - 1 ≤ m ≤ \binom{k-2}{2} + k(k - 2)`, and `adaptedColexRem m (k - 1) = 0`, we have
`h(\C(m, k - 1)) ≤ h(\C(m, k))`, with strict inequality when `\binom{k}{2} ≤ m`. -/
theorem adaptedColex_base_range {m k : ℕ} (hk : 3 ≤ k) (hm1 : k.choose 2 - 1 ≤ m)
    (hm2 : m ≤ (k - 2).choose 2 + k * (k - 2)) (hb' : adaptedColexRem m (k - 1) = 0) :
    degreeEntropySum (adaptedColex m (k - 1)) ≤ degreeEntropySum (adaptedColex m k) ∧
      (k.choose 2 ≤ m →
        degreeEntropySum (adaptedColex m (k - 1)) < degreeEntropySum (adaptedColex m k)) := by
  have hch1 := choose_two_pred_sub (by omega : 2 ≤ k)
  have hch2 := choose_two_pred_sub (by omega : 2 ≤ k - 1)
  have hk2 : (k - 1) - 1 = k - 2 := by omega
  have hm_k1 : ((k - 1) - 1).choose 2 ≤ m := by omega
  have hm'_eq := choose_two_add_adaptedColex_eq (by omega : 2 ≤ k - 1) hm_k1
  set a' := adaptedColexQuot m (k - 1)
  change ((k - 1) - 1).choose 2 + a' * ((k - 1) - 1) + adaptedColexRem m (k - 1) = m at hm'_eq
  rw [hb', add_zero, hk2] at hm'_eq
  rw [hk2] at hch2
  have ha'_ge : 2 ≤ a' :=
    Nat.le_of_mul_le_mul_right (by omega : 2 * (k - 2) ≤ a' * (k - 2)) (by omega)
  have ha'_le : a' ≤ k :=
    Nat.le_of_mul_le_mul_right (by omega : a' * (k - 2) ≤ k * (k - 2)) (by omega)
  set a := a' - 2
  have ha_le : a ≤ k - 2 := by omega
  have ha'_eq : adaptedColexQuot m (k - 1) = a + 2 := by
    change a' = a + 2; omega
  have hdecomp_k : m = (k - 1).choose 2 + a * (k - 1) + (k - 2 - a) := by
    calc m = (k - 2).choose 2 + a' * (k - 2) := hm'_eq.symm
      _ = ((k - 1).choose 2 - (k - 2)) + (a + 2) * (k - 2) := by
        rw [hch2, show a' = a + 2 by omega]; omega
      _ = (k - 1).choose 2 + a * (k - 1) + (k - 2 - a) := by
        have hle_ch : k - 2 ≤ (k - 1).choose 2 := by
          have : (k - 2).choose 2 + (k - 2) = (k - 1).choose 2 := hch2.symm
          omega
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega, ha_le, hle_ch]; ring
  obtain ⟨hqk, hrk⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k) (by omega : k - 2 - a ≤ k - 2)
    hdecomp_k
  have hdiff : degreeEntropySum (adaptedColex m k) - degreeEntropySum (adaptedColex m (k - 1)) =
      (entropyTerm ((k - 2 + a : ℕ) : ℝ) + entropyTerm ((k - 2 - a : ℕ) : ℝ) -
        2 * entropyTerm ((k - 2 : ℕ) : ℝ)) -
      (a : ℝ) * (entropyTerm ((k + a - 1 : ℕ) : ℝ) - entropyTerm ((k + a - 2 : ℕ) : ℝ) -
        entropyTerm ((k - 1 : ℕ) : ℝ) + entropyTerm ((k - 2 : ℕ) : ℝ)) := by
    rw [degreeEntropySum_adaptedColex_of_eq (by omega : 2 ≤ k) hqk hrk,
      degreeEntropySum_adaptedColex_of_eq (by omega : 2 ≤ k - 1) ha'_eq hb',
      show (k - 1) - (k - 2 - a) = a + 1 by omega, show (k - 1) - 1 - 0 = k - 2 by omega,
      hk2, show (k - 1) - 2 + (a + 2) = k + a - 1 by omega,
      show k - 1 + a = k + a - 1 by omega, show k - 2 + a = k + a - 2 by omega]
    simp only [CharP.cast_eq_zero, zero_mul, entropyTerm_zero, add_zero]
    rw [Nat.cast_sub (by omega : a ≤ k - 2), Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast; ring
  refine ⟨?_, ?_⟩
  · have htel := entropyTerm_telescoping_ineq hk ha_le; linarith
  · intro hm_ge
    have ha'_gt : 2 < a' :=
      Nat.lt_of_mul_lt_mul_right (by omega : 2 * (k - 2) < a' * (k - 2))
    have htel := entropyTerm_telescoping_ineq_strict hk (by omega : 0 < a) ha_le; linarith

/-- At `k = 4` and `m = 9`, `adaptedColexQuot 9 3 = 4` and `adaptedColexRem 9 3 = 0`, so
subtracting `(k - 1)(k - 2) = 6` leaves the domain `m ≥ \binom{4}{2} - 1 = 5`, even though
`h(\C(9, 3)) < h(\C(9, 4))` holds. -/
theorem not_claim2_upper_bound_k_sub_one_witness :
    adaptedColexQuot 9 (4 - 1) = 4 ∧ adaptedColexRem 9 (4 - 1) = 0 ∧
      9 < (4 - 1) * (4 - 2) + ((4 : ℕ).choose 2 - 1) ∧
      degreeEntropySum (adaptedColex 9 (4 - 1)) < degreeEntropySum (adaptedColex 9 4) := by
  have hq : adaptedColexQuot 9 (4 - 1) = 4 := by decide
  have hr : adaptedColexRem 9 (4 - 1) = 0 := by decide
  refine ⟨hq, hr, by decide, ?_⟩
  exact (adaptedColex_base_range (by decide) (by decide) (by decide) hr).2 (by decide)

/-- At `k = 4`, the step-multiple induction hypotheses on `{m | adaptedColexRem m 3 = 0}` with
base-range upper endpoint `a' ≤ 4 - 1` do not force positivity at `m = 9`: there exists `Δ : ℕ → ℝ`
vanishing at `\binom{4}{2} - 1 = 5`, strictly positive for `2 < a' ≤ 3`, nondecreasing under shifts
by `(4 - 1)(4 - 2) = 6` from `m ≥ 5` (and strictly increasing at `m = 5`), yet satisfying `Δ 9 < 0`
at `m = 9 ≥ \binom{4}{2}` where `adaptedColexRem 9 3 = 0`. -/
theorem not_sufficient_upper_bound_pred_witness :
    ∃ Δ : ℕ → ℝ, Δ ((4 : ℕ).choose 2 - 1) = 0 ∧
      (∀ m, adaptedColexRem m (4 - 1) = 0 → 2 < adaptedColexQuot m (4 - 1) →
        adaptedColexQuot m (4 - 1) ≤ 4 - 1 → 0 < Δ m) ∧
      (∀ m, (4 : ℕ).choose 2 - 1 ≤ m → adaptedColexRem m (4 - 1) = 0 →
        Δ m ≤ Δ (m + (4 - 1) * (4 - 2))) ∧
      Δ ((4 : ℕ).choose 2 - 1) < Δ (((4 : ℕ).choose 2 - 1) + (4 - 1) * (4 - 2)) ∧
      (4 : ℕ).choose 2 ≤ 9 ∧ adaptedColexRem 9 (4 - 1) = 0 ∧ Δ 9 < 0 := by
  let Δ : ℕ → ℝ := fun m ↦
    if adaptedColexQuot m 3 % 3 = 1 then -1 else (adaptedColexQuot m 3 : ℝ) - 2
  have hch4 : (4 : ℕ).choose 2 = 6 := by decide
  have hch2 : (3 - 1).choose 2 = 1 := by decide
  refine ⟨Δ, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · have hq5 : adaptedColexQuot 5 3 = 2 := by decide
    simp [Δ, hch4, hq5]
  · intro m _ hgt hle
    simp only [show 4 - 1 = 3 by rfl] at hgt hle
    have hq3 : adaptedColexQuot m 3 = 3 := by omega
    simp only [Δ, hq3]
    norm_num
  · intro m hm hb'
    simp only [hch4, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl] at hm hb' ⊢
    have hm_eq := choose_two_add_adaptedColex_eq (by decide : 2 ≤ 3)
      (by omega : (3 - 1).choose 2 ≤ m)
    obtain ⟨hq_shift, _⟩ := adaptedColex_unique_decomp (by decide : 2 ≤ 3)
      (by decide : 0 ≤ 3 - 2)
      (show m + 3 * 2 = (3 - 1).choose 2 + (adaptedColexQuot m 3 + 3) * (3 - 1) + 0 by
        rw [hb', add_zero] at hm_eq
        omega)
    have hmod : adaptedColexQuot (m + 3 * 2) 3 % 3 = adaptedColexQuot m 3 % 3 := by
      rw [hq_shift, Nat.add_mod_right]
    dsimp only [Δ]
    rw [hmod, hq_shift]
    split_ifs
    · exact le_rfl
    · push_cast; linarith
  · have hq5 : adaptedColexQuot 5 3 = 2 := by decide
    have hq11 : adaptedColexQuot 11 3 = 5 := by decide
    simp only [Δ, hch4, show 6 - 1 = 5 by rfl, show 5 + (4 - 1) * (4 - 2) = 11 by rfl, hq5, hq11]
    norm_num
  · have hq9 : adaptedColexQuot 9 3 = 4 := by decide
    simp [Δ, hq9]

private lemma degreeEntropySum_adaptedColex_lt_of_rem_zero {k : ℕ} (hk : 3 ≤ k) :
    ∀ m, k.choose 2 ≤ m → adaptedColexRem m (k - 1) = 0 →
      degreeEntropySum (adaptedColex m (k - 1)) < degreeEntropySum (adaptedColex m k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hb'
    by_cases hm_base : m ≤ (k - 2).choose 2 + k * (k - 2)
    · exact (adaptedColex_base_range hk (by omega) hm_base hb').2 hm
    · have hch1 := choose_two_pred_sub (by omega : 2 ≤ k)
      have hch2 := choose_two_pred_sub (by omega : 2 ≤ k - 1)
      have hk2 : (k - 1) - 1 = k - 2 := by omega
      have hm_k1 : ((k - 1) - 1).choose 2 ≤ m := by omega
      have hm'_eq := choose_two_add_adaptedColex_eq (by omega : 2 ≤ k - 1) hm_k1
      rw [hb', add_zero] at hm'_eq
      rw [hk2] at hch2 hm'_eq
      have ha'_gt : k < adaptedColexQuot m (k - 1) := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_right (k - 2) hle; omega
      set m₀ := m - (k - 1) * (k - 2)
      have h1 : (k + 1) * (k - 2) ≤ adaptedColexQuot m (k - 1) * (k - 2) :=
        Nat.mul_le_mul_right (k - 2) ha'_gt
      have h2 : (k + 1) * (k - 2) = (k - 1) * (k - 2) + 2 * (k - 2) := by
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega]; ring
      have hm_eq_add : m₀ + (k - 1) * (k - 2) = m := by omega
      have hmul2 : 2 * (k - 2) = (k - 2) + (k - 2) := by ring
      have hm₀_ge : k.choose 2 - 1 ≤ m₀ := by omega
      obtain ⟨_, hr0'⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k - 1) (by omega)
        (show m₀ = ((k - 1) - 1).choose 2 +
          (adaptedColexQuot m (k - 1) - (k - 1)) * ((k - 1) - 1) + 0 by
          have : (adaptedColexQuot m (k - 1) - (k - 1)) * (k - 2) +
              (k - 1) * (k - 2) = adaptedColexQuot m (k - 1) * (k - 2) := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          rw [hk2]; omega)
      obtain ⟨_, hmono, hstrict⟩ := adaptedColex_step_multiple_mono hk hm₀_ge hr0'
      rw [hm_eq_add] at hmono hstrict
      rcases eq_or_lt_of_le hm₀_ge with hm₀_eq | hm₀_gt
      · obtain ⟨_, hrk0⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k) (by omega)
          (show m₀ = (k - 1).choose 2 + 0 * (k - 1) + (k - 2) by omega)
        have hm₀_upper : m₀ ≤ (k - 2).choose 2 + k * (k - 2) := by
          have hmul_k : 2 * (k - 2) ≤ k * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
          omega
        have hbase := (adaptedColex_base_range hk hm₀_ge hm₀_upper hr0').1
        have hrk0_pos : 0 < adaptedColexRem m₀ k := by rw [hrk0]; omega
        have hst := hstrict hrk0_pos
        linarith
      · have hpos_prod : 0 < (k - 1) * (k - 2) := Nat.mul_pos (by omega) (by omega)
        have hlt_m₀ : m₀ < m := by omega
        have hih := ih m₀ hlt_m₀ (by omega) hr0'
        linarith

/-- Strict monotonicity of the adapted colex degree-entropy sum in the clique parameter: for
`k ≥ 3` and `m ≥ \binom{k}{2}`, `h(\C(m, k - 1)) < h(\C(m, k))`. -/
theorem degreeEntropySum_adaptedColex_lt {m k : ℕ} (hk : 3 ≤ k) (hm : k.choose 2 ≤ m) :
    degreeEntropySum (adaptedColex m (k - 1)) < degreeEntropySum (adaptedColex m k) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨m₀, hm₀, hb'0, hle₀⟩ := exists_adaptedColex_rem_zero_counterexample hk hm hnot
  exact (degreeEntropySum_adaptedColex_lt_of_rem_zero hk m₀ hm₀ hb'0).not_ge hle₀

/-- Non-strict clique-order monotonicity: for `k ≥ 3` and `m ≥ \binom{k}{2} - 1`,
`h(\C(m, k - 1)) ≤ h(\C(m, k))`. -/
theorem degreeEntropySum_adaptedColex_pred_le {m k : ℕ} (hk : 3 ≤ k)
    (hm : k.choose 2 - 1 ≤ m) :
    degreeEntropySum (adaptedColex m (k - 1)) ≤ degreeEntropySum (adaptedColex m k) := by
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · have hch1 := choose_two_pred_sub (by omega : 2 ≤ k)
    have hch2 := choose_two_pred_sub (by omega : 2 ≤ k - 1)
    have hk2 : (k - 1) - 1 = k - 2 := by omega
    have hch_eq : ((k - 1) - 1).choose 2 = (k - 2).choose 2 := by rw [hk2]
    have hpos_ch : 1 ≤ k.choose 2 := Nat.choose_pos (by omega)
    have hdecomp : k.choose 2 - 1 = ((k - 1) - 1).choose 2 + 2 * ((k - 1) - 1) + 0 := by
      have hmul2 : 2 * (k - 2) = (k - 2) + (k - 2) := by ring
      rw [hk2, hmul2]; omega
    obtain ⟨_, hr0'⟩ := adaptedColex_unique_decomp (by omega : 2 ≤ k - 1) (by omega) hdecomp
    have hbase_le : k.choose 2 - 1 ≤ (k - 2).choose 2 + k * (k - 2) := by
      have hmul_k : 2 * (k - 2) ≤ k * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
      omega
    exact (adaptedColex_base_range hk le_rfl hbase_le hr0').1
  · exact (degreeEntropySum_adaptedColex_lt hk (by omega)).le

private lemma pred_choose_bounds {k : ℕ} (hk : 3 ≤ k) :
    (k - 1).choose 2 ≤ k.choose 2 - 1 ∧
      k.choose 2 - 1 < (k + 1).choose 2 ∧
      ((k - 1) - 1).choose 2 ≤ k.choose 2 - 1 ∧
      k.choose 2 - 1 < ((k - 1) + 1).choose 2 := by
  have hch_k := choose_two_pred_sub (by omega : 2 ≤ k)
  have hch_pred := choose_two_pred_sub (by omega : 2 ≤ k - 1)
  have hch_succ : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hsub1 : (k - 1) - 1 = k - 2 := by omega
  have hadd1 : (k - 1) + 1 = k := by omega
  rw [hsub1] at hch_pred ⊢
  rw [hadd1]
  omega

/-- At `m = \binom{k}{2} - 1` (`k ≥ 3`), the adapted colex graphs `\C(m, k)` and `\C(m, k - 1)`
are isomorphic. -/
theorem adaptedColex_iso_at_pred_choose {k : ℕ} (hk : 3 ≤ k) :
    Nonempty (adaptedColex (k.choose 2 - 1) k ≃g adaptedColex (k.choose 2 - 1) (k - 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := pred_choose_bounds hk
  obtain ⟨e1⟩ := adaptedColex_iso_colexGraph (by omega : 2 ≤ k) h1 h2
  obtain ⟨e2⟩ := adaptedColex_iso_colexGraph (by omega : 2 ≤ k - 1) h3 h4
  exact ⟨e1.trans e2.symm⟩

/-- Equality of degree-entropy sums `h(\C(m, k)) = h(\C(m, k - 1))` at `m = \binom{k}{2} - 1`
for `k ≥ 3`. -/
theorem adaptedColex_eq_at_pred_choose {k : ℕ} (hk : 3 ≤ k) :
    degreeEntropySum (adaptedColex (k.choose 2 - 1) k) =
      degreeEntropySum (adaptedColex (k.choose 2 - 1) (k - 1)) := by
  obtain ⟨e⟩ := adaptedColex_iso_at_pred_choose hk
  exact degreeEntropySum_congr_iso e

end LargeCliqueComparison

end Papers.arxiv_2204_08251
